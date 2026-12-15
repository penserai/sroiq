/* Compile with address+undefined sanitizers and SROIQ_SAT_SANITIZER. */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#undef NDEBUG
#include <assert.h>
int sroiq_candidate_reuse(void**,const int*,size_t,int,const int*,size_t,const int*,size_t,
 unsigned long long,size_t,void*,int(*)(void*),signed char*,void(*)(void*,int),unsigned long long*,int);
void sroiq_candidate_destroy(void*);
int sroiq_candidate_callbacks_clear(void*);
size_t sroiq_candidate_owned_bytes(void*);
typedef struct { int checks,stage; } Trace;
static int interrupted(void *p) {return --((Trace*)p)->checks<=0;}
static void phase(void *p,int stage) {
 Trace *t=p;
 assert((stage==1 && t->stage==0)||(stage==2 && t->stage==1)||
        (stage==3 && t->stage>=0 && t->stage<=2)||(stage==4 && t->stage==3));
 t->stage=stage;
}
static int query(void **owner,const int *assumptions,size_t n,size_t limit,int checks,int fault) {
 int clauses[]={1,0,2,3,0};signed char assignment[4]={0};unsigned long long used;
 Trace *trace=malloc(sizeof *trace);assert(trace);trace->checks=checks;trace->stage=0;
 int r=sroiq_candidate_reuse(owner,clauses,5,3,assumptions,n,NULL,0,100000,limit,trace,interrupted,assignment,phase,&used,fault);
 assert(trace->stage==4);free(trace);
 if (r==10||r==20) {assert(*owner);assert(sroiq_candidate_callbacks_clear(*owner));assert(sroiq_candidate_owned_bytes(*owner)<=limit);}
 else assert(!*owner);
 if (r==10) {
  assert(assignment[1]>0);assert(assignment[2]>0||assignment[3]>0);
  for (size_t i=0;i<n;++i)assert((assignment[abs(assumptions[i])]>0)==(assumptions[i]>0));
 }
 return r;
}
static void guarded(void) {
 int base[]={1,0};
 for(int repeat=0;repeat<100;++repeat) {
  void *owner=NULL;int assumptions[64]={0};signed char assignment[68]={0};
  for(int slot=0;slot<64;++slot) {
   int g=4+slot;int overlay[]={-g,(slot%3==2)?0:((slot&1)?-2:2),0};size_t count=(slot%3==2)?2:3;
   for(int k=0;k<slot;++k)assumptions[k]=-(4+k);assumptions[slot]=g;
   Trace *trace=malloc(sizeof *trace);assert(trace);trace->checks=100000;trace->stage=0;unsigned long long used;
   int r=sroiq_candidate_reuse(&owner,base,2,g,assumptions,(size_t)slot+1,overlay,count,100000,1<<20,trace,interrupted,assignment,phase,&used,0);
   assert(r==((slot%3==2)?20:10));assert(trace->stage==4);assert(sroiq_candidate_callbacks_clear(owner));free(trace);
   if(r==10)assert((assignment[2]>0)==!(slot&1));
  }
  sroiq_candidate_destroy(owner);
 }
 // Abort during an appended, unterminated clause, then retry in a fresh owner.
 for(int fault=2;fault<=6;++fault) {
  void *owner=NULL;int a[]={2};assert(query(&owner,a,1,1<<20,100000,0)==10);
  int overlay[]={-4,2,0},assumption[]={4};signed char assignment[5];Trace trace={100000,0};unsigned long long used;
  int r=sroiq_candidate_reuse(&owner,base,2,4,assumption,1,overlay,3,100000,1<<20,&trace,interrupted,assignment,phase,&used,fault);
  assert(r==0||r==-1);assert(!owner);assert(trace.stage==4);
  assert(query(&owner,a,1,1<<20,100000,0)==10);sroiq_candidate_destroy(owner);
 }
}
int main(void) {
 guarded();
 int a[]={-2},bad[]={-2,-3},b[]={2,-3};
 for (int repeat=0;repeat<30;++repeat) {
  void *owner=NULL;
  for (int k=0;k<100;++k) {
   assert(query(&owner,a,1,1<<20,100000,0)==10);
   assert(query(&owner,bad,2,1<<20,100000,0)==20);
   assert(query(&owner,b,2,1<<20,100000,0)==10);
  }
  sroiq_candidate_destroy(owner);
  for (int fault=1;fault<=7;++fault) {
   for (int warm=0;warm<=1;++warm) {
    if (warm && fault<=2)continue;
    owner=NULL;if(warm)assert(query(&owner,a,1,1<<20,100000,0)==10);
    int r=query(&owner,b,2,1<<20,100000,fault);assert(r==0||r==-1);
    assert(!owner);assert(query(&owner,a,1,1<<20,100000,0)==10);
    sroiq_candidate_destroy(owner);
   }
  }
  for(size_t limit=0;limit<32768;limit+=37) {
   owner=NULL;int r=query(&owner,a,1,limit,100000,0);assert(r==10||r==-1);sroiq_candidate_destroy(owner);
  }
  for(int stop=1;stop<30;++stop) {
   owner=NULL;assert(query(&owner,a,1,1<<20,100000,0)==10);
   int r=query(&owner,b,2,1<<20,stop,0);assert(r==0||r==10);sroiq_candidate_destroy(owner);
  }
 }
 sroiq_candidate_destroy(NULL);
 return 0;
}
