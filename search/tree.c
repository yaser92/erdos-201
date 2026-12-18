// Case tree: every N increasing reals contain T+1 of them with no 3-AP.
// State = open cone of gap vectors, kept by its extreme rays (exact integers).  usage: tree N T K nodelimit
#include "hdr.h"
typedef unsigned long long u64; typedef long long i64;
void*malloc(unsigned long long); void free(void*);
#define W 6
#define MAXR 4000
static int N,T,M,K; static int A[400],B[400],C[400];
static u64 (*SUB)[W]; static int NS;
typedef struct{int n; int x[MAXR][14];} Rays;
static i64 gcd(i64 a,i64 b){if(a<0)a=-a;if(b<0)b=-b;while(b){i64 t=a%b;a=b;b=t;}return a;}
static inline int f(const int*x,int t){return 2*x[B[t]]-x[A[t]]-x[C[t]];}
static int maxr=0;
// r' = rays of cone(r) with f_t = 0 (mode 0), <=0 (mode -1), >=0 (mode 1)
static u64 zset(const int*x){u64 z=0;for(int j=0;j<N-1;j++)if(x[j]==x[j+1])z|=1ull<<j;return z;}
static void cut(const Rays*r,int t,int mode,Rays*o,const int*eqs,int neq){
  static __thread u64 z[MAXR]; static __thread int v[MAXR];
  for(int i=0;i<r->n;i++){z[i]=zset(r->x[i]);v[i]=f(r->x[i],t);}
  o->n=0;
  #define ADD(src) {for(int q=0;q<N;q++)o->x[o->n][q]=(src)[q]; o->n++; if(o->n>=MAXR){printf("ray overflow\n");_flushall();__builtin_trap();}}
  for(int i=0;i<r->n;i++) if(v[i]==0||(mode<0&&v[i]<0)||(mode>0&&v[i]>0)) ADD(r->x[i]);
  for(int i=0;i<r->n;i++)if(v[i]>0)for(int j=0;j<r->n;j++)if(v[j]<0){
    u64 c=z[i]&z[j]; int adj=1;
    for(int k=0;k<r->n;k++) if(k!=i&&k!=j&&(z[k]&c)==c){
      adj=0;break;}
    if(!adj) continue;
    i64 y[14],g=0; for(int q=0;q<N;q++){y[q]=(i64)v[i]*r->x[j][q]-(i64)v[j]*r->x[i][q]; g=gcd(g,y[q]);}
    int yy[14]; for(int q=0;q<N;q++){i64 w=y[q]/g; if(w>1000000000||w<-1000000000){printf("big\n");__builtin_trap();} yy[q]=(int)w;}
    ADD(yy);
  }
  if(o->n>maxr)maxr=o->n;
}
typedef struct{u64 non[W],eq[W],und[W]; int minc,best; int dead;} Info;
static void info(const Rays*r,const u64*ex,Info*I){
  for(int w=0;w<W;w++)I->non[w]=I->eq[w]=I->und[w]=0;
  I->dead=0; I->best=-1; I->minc=999;
  if(!r->n){I->dead=1;I->minc=0;return;}
  for(int t=0;t<M;t++){int p=0,n=0; for(int i=0;i<r->n&&!(p&&n);i++){int v=f(r->x[i],t); if(v>0)p=1; else if(v<0)n=1;}
    u64 b=1ull<<(t&63); int w=t>>6; if(p&&n)I->und[w]|=b; else if(p||n)I->non[w]|=b; else I->eq[w]|=b;}
  for(int w=0;w<W;w++){if(I->eq[w]&ex[w]){I->dead=1;I->minc=0;} I->und[w]&=~ex[w];}
  // an interior point needs every gap positive somewhere
  for(int j=0;j<N-1;j++){int p=0;for(int i=0;i<r->n;i++)if(r->x[i][j+1]>r->x[i][j]){p=1;break;} if(!p){I->dead=1;I->minc=0;}}
  if(I->dead) return;
  for(int s=0;s<NS;s++){int h=0,c=0; for(int w=0;w<W;w++){if(SUB[s][w]&I->eq[w]){h=1;break;} c+=__builtin_popcountll(SUB[s][w]&I->und[w]);}
    if(h)continue; if(c<I->minc){I->minc=c;I->best=s;if(!c)return;}}
}
static i64 nodes=0,leaves=0,lim; static int found=0; static i64 depthc[40];
static double PW[400];
static void rec(const Rays*r,const u64*ex,int d,const Info*I0){
  if(found||nodes>lim)return; nodes++; depthc[d]++;
  if(I0->minc==0){leaves++;return;}
  if(I0->best<0){found=1;printf("CONFIGURATION with no free subset: ");for(int q=0;q<N;q++){i64 s=0;for(int i=0;i<r->n;i++)s+=r->x[i][q];printf(" %lld",s);}printf("\n");return;}
  // candidate subsets: distinct undetermined sets of small size
  int cand[64],nc=0; u64 seen[64][W];
  for(int c=I0->minc;c<=I0->minc+1&&nc<K;c++)for(int s=0;s<NS&&nc<K;s++){int h=0,k=0;u64 u[W];for(int w=0;w<W;w++){if(SUB[s][w]&I0->eq[w]){h=1;break;}u[w]=SUB[s][w]&I0->und[w];k+=__builtin_popcountll(u[w]);}
    if(h||k!=c)continue; int dup=0;for(int a=0;a<nc&&!dup;a++){int e=1;for(int w=0;w<W;w++)if(seen[a][w]!=u[w])e=0;dup=e;} if(dup)continue;
    for(int w=0;w<W;w++)seen[nc][w]=u[w]; cand[nc++]=s;}
  // one-step lookahead for every triple that occurs
  Rays*R=malloc(sizeof(Rays)); static __thread double val[40][400]; double*vl=val[d]; for(int t=0;t<M;t++)vl[t]=-1;
  double bs=1e300;int bi=0;
  for(int a=0;a<nc;a++){double s=0;for(int w=0;w<W;w++)for(u64 m=seen[a][w];m;m&=m-1){int t=w*64+__builtin_ctzll(m);
      if(vl[t]<0){Info J;cut(r,t,0,R,0,0);info(R,ex,&J);vl[t]=J.minc==0?0.02:PW[J.minc];} s+=vl[t]; if(s>=bs)break;}
    if(s<bs){bs=s;bi=a;}}
  // children, easiest first; later children may assume the earlier triples are not progressions
  int ts[40],nt=0; for(int w=0;w<W;w++)for(u64 m=seen[bi][w];m;m&=m-1)ts[nt++]=w*64+__builtin_ctzll(m);
  for(int i=0;i<nt;i++)for(int j=i+1;j<nt;j++)if(vl[ts[j]]<vl[ts[i]]){int q=ts[i];ts[i]=ts[j];ts[j]=q;}
  double vv[40]; for(int i=0;i<nt;i++)vv[i]=vl[ts[i]];
  u64 e2[W];for(int w=0;w<W;w++)e2[w]=ex[w];
  for(int i=0;i<nt;i++){Info J;cut(r,ts[i],0,R,0,0);info(R,e2,&J);rec(R,e2,d+1,&J);e2[ts[i]>>6]|=1ull<<(ts[i]&63);}
  free(R);
}
double pow(double,double);
int main(int c,char**v){
  N=atoi(v[1]);T=atoi(v[2]);K=atoi(v[3]);lim=atoi(v[4]); double base=c>5?atof(v[5]):1.6;
  for(int i=0;i<400;i++)PW[i]=pow(base,i);
  static int id[14][14][14]; for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){A[M]=i;B[M]=j;C[M]=k;id[i][j][k]=M++;}
  SUB=malloc(4000*sizeof(*SUB));
  for(int s=0;s<(1<<N);s++)if(__builtin_popcount(s)==T+1){for(int w=0;w<W;w++)SUB[NS][w]=0;for(int t=0;t<M;t++)if((s>>A[t]&1)&&(s>>B[t]&1)&&(s>>C[t]&1))SUB[NS][t>>6]|=1ull<<(t&63);NS++;}
  Rays*R=malloc(sizeof(Rays)); R->n=N-1; for(int i=0;i<N-1;i++)for(int q=0;q<N;q++)R->x[i][q]=q>i;
  u64 ex[W]={0}; Info I; info(R,ex,&I); time_t t0=time(0); rec(R,ex,0,&I);
  printf("N=%d T=%d K=%d base=%.2f nodes=%lld leaves=%lld %s maxrays=%d time=%.0f\n depths:",N,T,K,base,nodes,leaves,nodes>lim?"LIMIT":"complete",maxr,difftime(time(0),t0));
  for(int i=0;i<16;i++)printf(" %lld",depthc[i]);printf("\n");
}
