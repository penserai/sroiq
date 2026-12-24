/* Bounded, synchronous PicoSAT adapter. No longjmp crosses a Rust frame.
 * All solver allocations, including its manager, use this allocation ledger.
 * On exhaustion we leave PicoSAT immediately, free the entire ledger and
 * return UNKNOWN. No partially initialized solver is passed to reset().
 */
#include "picosat.h"
#include <setjmp.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef union Block Block;
union Block {
    struct { Block *prev, *next; size_t size; } link;
#if defined(_MSC_VER)
    struct { size_t a, b, c, d; } alignment;
#else
    max_align_t alignment;
#endif
};
typedef struct {
    jmp_buf escape;
    Block *head;
    size_t bytes, limit;
    unsigned polls;
    PicoSAT *solver;
    void *context;
    int (*interrupted)(void *);
} Arena;

void sroiq_candidate_stop(void *state) { longjmp(((Arena *)state)->escape, 2); }
void sroiq_candidate_poll(void *state) {
    Arena *a = state;
    if (!(++a->polls & 255) && a->interrupted(a->context)) sroiq_candidate_stop(a);
}

static void *allocate(void *state, size_t size) {
    Arena *a = state;
    sroiq_candidate_poll(a);
    if (size > SIZE_MAX - sizeof(Block) ||
        size + sizeof(Block) > a->limit - a->bytes)
        longjmp(a->escape, 1);
    Block *b = malloc(sizeof(Block) + size);
    if (!b) longjmp(a->escape, 1);
    b->link.size = size;
    b->link.prev = NULL;
    b->link.next = a->head;
    if (a->head) a->head->link.prev = b;
    a->head = b;
    a->bytes += sizeof(Block) + size;
    return b + 1;
}
static void release(void *state, void *ptr, size_t ignored) {
    (void)ignored;
    if (!ptr) return;
    Arena *a = state;
    Block *b = (Block *)ptr - 1;
    if (b->link.prev) b->link.prev->link.next = b->link.next;
    else a->head = b->link.next;
    if (b->link.next) b->link.next->link.prev = b->link.prev;
    a->bytes -= sizeof(Block) + b->link.size;
    free(b);
}
static void *resize(void *state, void *ptr, size_t old, size_t size) {
    if (!size) { release(state, ptr, old); return NULL; }
    /* Keep the old block live until allocation succeeds; the arena can then
     * reclaim both on any early exit. Account for peak, not net, memory. */
    void *next = allocate(state, size);
    if (ptr) memcpy(next, ptr, old < size ? old : size);
    release(state, ptr, old);
    return next;
}

/* Return 10 SAT, 20 bounded UNSAT, 0 interruption, -1 memory exhaustion.
 * clauses is a flat sequence of zero-terminated clauses, validated in Rust.
 * assignment has variables+1 bytes. Index zero is unused. */
int sroiq_candidate_sat(const int *clauses, size_t count, int variables,
                        unsigned long long propagations, size_t memory,
                        void *context, int (*interrupted)(void *),
                        signed char *assignment,
                        void (*phase)(void *, int),
                        unsigned long long *used) {
    *used = propagations; /* conservative on any partially initialized exit */
    Arena *a = memory >= sizeof(Arena) ? calloc(1, sizeof *a) : NULL;
    if (!a) { phase(context, 3); phase(context, 4); return -1; }
    a->bytes = sizeof *a;
    a->limit = memory;
    a->context = context;
    a->interrupted = interrupted;
    volatile int result = -1;
    /* a is unchanged across setjmp; its pointee is not an automatic object. */
    switch (setjmp(a->escape)) {
    case 0: {
        PicoSAT *solver = picosat_minit(a, allocate, resize, release);
        picosat_set_global_default_phase(solver, 1);
        picosat_set_interrupt(solver, context, interrupted);
        picosat_set_propagation_limit(solver, propagations);
        picosat_adjust(solver, variables);
        size_t i;
        for (i = 0; i < count; ++i) {
            if ((i & 1023) == 0 && interrupted(context)) break;
            picosat_add(solver, clauses[i]);
        }
        if (i == count) {
            phase(context, 1);
            result = picosat_sat(solver, -1);
        } else result = 0;
        if (result == 10) {
            phase(context, 2);
            for (int v = 1; v <= variables; ++v) {
                if ((v & 1023) == 0 && interrupted(context)) { result = 0; break; }
                assignment[v] = (signed char)picosat_deref(solver, v);
            }
        }
        *used = picosat_propagations(solver);
        /* Ledger teardown is also valid on normal exit; it avoids work on a
         * solver state that was interrupted during clause insertion. */
        break;
    }
    case 2: result = 0; break;
    default: result = -1; break;
    }
    phase(context, 3);
    while (a->head) release(a, a->head + 1, 0);
    free(a);
    phase(context, 4);
    return result;
}

/* An inactive retained owner has no borrowed callbacks. Every allocating or
 * polling PicoSAT operation is confined to this live setjmp entry. Failure
 * destroys the complete ledger, including a partial constructor, and clears
 * the caller's pointer; it never calls reset on damaged solver state. */
static void destroy_arena(Arena *a) {
    while (a->head) release(a, a->head + 1, 0);
    free(a);
}
void sroiq_candidate_destroy(void *owner) {
    if (owner) destroy_arena(owner); /* only nonallocating ledger releases */
}
int sroiq_candidate_reuse(void **owner,
                         const int *clauses, size_t count, int variables,
                         const int *assumptions, size_t assumption_count,
                         const int *overlay, size_t overlay_count,
                         unsigned long long allowance, size_t memory,
                         void *context, int (*interrupted)(void *),
                         signed char *assignment, void (*phase)(void *, int),
                         unsigned long long *used, int fault) {
    *used = allowance; /* aborted calls consume their complete reservation */
    Arena *a = *owner;
    if (!a) {
        a = memory >= sizeof(Arena) ? calloc(1, sizeof *a) : NULL;
        if (!a) { phase(context, 3); phase(context, 4); return -1; }
        a->bytes = sizeof *a;
        a->limit = memory;
    }
    *owner = NULL;
    a->context = context;
    a->interrupted = interrupted;
    volatile int result = -1;
    switch (setjmp(a->escape)) {
    case 0: {
        if (interrupted(context)) { result = 0; break; }
        unsigned long long start = a->solver ? picosat_propagations(a->solver) : 0;
        if (fault == 7) start = UINT64_MAX;
        if (UINT64_MAX - start < allowance || a->limit != memory) { result = 0; break; }
        if (!a->solver) {
            if (fault == 1) longjmp(a->escape, 1);
            a->solver = picosat_minit(a, allocate, resize, release);
            picosat_set_global_default_phase(a->solver, 1);
            picosat_set_interrupt(a->solver, context, interrupted);
            picosat_set_propagation_limit(a->solver, start + allowance);
            picosat_adjust(a->solver, variables);
            for (size_t i = 0; i < count; ++i) {
                if ((i & 1023) == 0 && interrupted(context)) { result = 0; goto done; }
                if (fault == 2 && i == count / 2) longjmp(a->escape, 1);
                picosat_add(a->solver, clauses[i]);
            }
        }
        picosat_set_interrupt(a->solver, context, interrupted);
        picosat_set_propagation_limit(a->solver, start + allowance);
        picosat_adjust(a->solver, variables);
        for (size_t i = 0; i < overlay_count; ++i) {
            if ((i & 1023) == 0 && interrupted(context)) { result = 0; goto done; }
            if (fault == 2 && i == overlay_count / 2) longjmp(a->escape, 1);
            picosat_add(a->solver, overlay[i]);
        }
        phase(context, 1);
        for (size_t i = 0; i < assumption_count; ++i) {
            if (fault == 3) longjmp(a->escape, 1);
            if (interrupted(context)) { result = 0; goto done; }
            picosat_assume(a->solver, assumptions[i]);
        }
        if (fault == 4) longjmp(a->escape, 2);
        result = picosat_sat(a->solver, -1);
        if (result == 10) {
            phase(context, 2);
            for (int v = 1; v <= variables; ++v) {
                if ((v & 1023) == 0 && interrupted(context)) { result = 0; goto done; }
                if (fault == 5 && v == variables / 2 + 1) longjmp(a->escape, 1);
                assignment[v] = (signed char)picosat_deref(a->solver, v);
            }
        }
        *used = picosat_propagations(a->solver) - start;
        if (fault == 6) longjmp(a->escape, 2);
        break;
    }
    case 2: result = 0; break;
    default: result = -1; break;
    }
done:
    phase(context, 3);
    if (result == 10 || result == 20) {
        /* Clear BOTH callback owners. The saved jump buffer is never used
         * between calls; the next entry replaces it before any solver call. */
        picosat_set_interrupt(a->solver, NULL, NULL);
        a->context = NULL;
        a->interrupted = NULL;
        *owner = a;
    } else destroy_arena(a);
    phase(context, 4);
    return result;
}
#ifdef SROIQ_SAT_SANITIZER
int sroiq_candidate_callbacks_clear(void *owner) {
    Arena *a = owner;
    return a && !a->context && !a->interrupted;
}
size_t sroiq_candidate_owned_bytes(void *owner) {
    return ((Arena *)owner)->bytes;
}
#endif
