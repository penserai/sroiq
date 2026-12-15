
#include <stddef.h>
#undef NDEBUG
#include <assert.h>
#include <stdint.h>
int sroiq_candidate_sat(const int*,size_t,int,unsigned long long,size_t,void*,int(*)(void*),signed char*,void(*)(void*,int),unsigned long long*);
typedef struct { int checks, stage; } Trace;
static void phase(void *context, int stage) {
 Trace *t = context;
 assert((stage == 1 && t->stage == 0) || (stage == 2 && t->stage == 1) ||
        (stage == 3 && t->stage >= 0 && t->stage <= 2) || (stage == 4 && t->stage == 3));
 t->stage = stage;
}
static int interrupted(void *context) { Trace *t = context; return --t->checks <= 0; }
int main(void) {
 int clauses[]={1,0,2,3,0,-2,3,0,2,-3,0}; signed char model[4];
 for (int repeat=0; repeat<100; ++repeat) {
  for (size_t limit=0; limit<32768; limit+=37) {
   unsigned long long used; Trace trace={100000,0}; int r=sroiq_candidate_sat(clauses,11,3,100000,limit,&trace,interrupted,model,phase,&used);
   assert(r == -1 || r == 10); assert(trace.stage == 4);
  }
  for (int stop=1; stop<30; ++stop) {
   unsigned long long used; Trace trace={stop,0}; int r=sroiq_candidate_sat(clauses,11,3,100000,1<<20,&trace,interrupted,model,phase,&used);
   assert(r == 0 || r == 10); assert(trace.stage == 4);
  }
 }
 return 0;
}
