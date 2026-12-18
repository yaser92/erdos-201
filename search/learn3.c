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

// ---- exact core of a theory conflict, by deletion, double LP (certificates are re-checked exactly later)
#define MR 20
static double TT[MR+1][16];
static int feas(const int*ts,int m,int skip){
  int q=N-1,r=0; static int Bs[MR];
  for(int e=0;e<m;e++) if(e!=skip&&ts[e]>=0){int a=A[ts[e]],b=B[ts[e]],c=C[ts[e]]; double s=0;
    for(int j=0;j<q;j++){double v=(j>=a&&j<b)?1:(j>=b&&j<c)?-1:0; TT[r][j]=v; s+=v;}
    double rhs=-s; if(rhs<0){rhs=-rhs; for(int j=0;j<q;j++)TT[r][j]=-TT[r][j];} TT[r][q]=rhs; Bs[r]=-1; r++; }
  double*z=TT[MR]; for(int j=0;j<=q;j++){z[j]=0; for(int i=0;i<r;i++) z[j]+=TT[i][j];}
  for(;;){ if(z[q]<1e-7) return 1; int p=-1; for(int j=0;j<q;j++) if(z[j]>1e-9){p=j;break;} if(p<0) return 0;
    int w=-1; double best=0; for(int i=0;i<r;i++) if(TT[i][p]>1e-9){double x=TT[i][q]/TT[i][p]; if(w<0||x<best-1e-12||(x<best+1e-12&&Bs[i]<Bs[w])){w=i;best=x;}}
    if(w<0){printf("lp\n");__builtin_trap();}
    double pv=TT[w][p]; for(int j=0;j<=q;j++)TT[w][j]/=pv;
    for(int i=0;i<r;i++) if(i!=w&&TT[i][p]!=0){double f=TT[i][p]; for(int j=0;j<=q;j++){TT[i][j]-=f*TT[w][j]; if(TT[i][j]<1e-12&&TT[i][j]>-1e-12)TT[i][j]=0;}}
    double f=z[p]; for(int j=0;j<=q;j++){z[j]-=f*TT[w][j]; if(z[j]<1e-11&&z[j]>-1e-11)z[j]=0;} Bs[w]=p; }
}
typedef struct{u64 w[W];} Mask;
static inline int has(const Mask*m,int t){return m->w[t>>6]>>(t&63)&1;}
static inline void set(Mask*m,int t){m->w[t>>6]|=1ull<<(t&63);}
static inline void clr(Mask*m,int t){m->w[t>>6]&=~(1ull<<(t&63));}
static inline int cnt(const Mask*m){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(m->w[i]);return c;}
static inline int newbits(const Mask*a,const Mask*b){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]&~b->w[i]);return c;}
// clause database: every entry is a set of triples that cannot all be progressions
#define MAXC 4000000
static Mask*DB; static int ndb=0; static int nth=0,nln=0; static int mir[400];
static int*HT; 
static unsigned hsh(const Mask*m){u64 h=1469598103934665603ull;for(int i=0;i<W;i++){h^=m->w[i];h*=1099511628211ull;h^=h>>29;}return (unsigned)(h>>7);}
static int find(const Mask*m){for(unsigned h=hsh(m)&0xffffff;;h=(h+1)&0xffffff){int k=HT[h];if(!k)return -1;int e=1;for(int i=0;i<W;i++)if(DB[k-1].w[i]!=m->w[i])e=0;if(e)return k-1;}}
static int add(const Mask*m){int k=find(m); if(k>=0)return k; if(ndb>=MAXC){printf("db full\n");_flushall();__builtin_trap();} DB[ndb]=*m; unsigned h=hsh(m)&0xffffff; while(HT[h])h=(h+1)&0xffffff; HT[h]=++ndb; return ndb-1;}
static void mirror(const Mask*m,Mask*o){Mask r={{0}};for(int w=0;w<W;w++)for(u64 b=m->w[w];b;b&=b-1)set(&r,mir[w*64+__builtin_ctzll(b)]);*o=r;}
typedef struct{int*p;int n,m;}Vec; static Vec PI[400][400]; static int SM[100000],nsm=0; void*realloc(void*,unsigned long long);
static void push(Vec*v,int k){if(v->n==v->m){v->m=v->m?2*v->m:4;v->p=realloc(v->p,v->m*sizeof(int));}v->p[v->n++]=k;}
static int lits(const Mask*m,int*o){int c=0;for(int w=0;w<W;w++)for(u64 b=m->w[w];b;b&=b-1)o[c++]=w*64+__builtin_ctzll(b);return c;}
static i64 szsum=0;
static int addl(const Mask*m){int o=ndb,k=add(m); if(ndb==o)return k; int q[64],n=lits(m,q); szsum+=n; if(n<3)SM[nsm++]=k; else for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)push(&PI[q[i]][q[j]],k); return k;}
static int REM[40];
static int theory(const Mask*dec,int t,const Mask*have,Mask*out){ // smallest extension of have, few tries
  int ts[24],m=0; for(int w=0;w<W;w++)for(u64 b=dec->w[w];b;b&=b-1)ts[m++]=w*64+__builtin_ctzll(b);
  int d=m; ts[m++]=t; if(feas(ts,m,-1)) return 0;
  // delete literals not already in have first
  for(int pass=0;pass<2;pass++)for(int i=0;i<d;i++)if(ts[i]>=0&&has(have,ts[i])==pass&&!feas(ts,m,i))ts[i]=-1;
  Mask r={{0}};for(int i=0;i<m;i++)if(ts[i]>=0)set(&r,ts[i]); *out=r; return 1;}
typedef struct{int s,n;int*q;}Rec; static Rec*RC; static int*MB; // record per clause; MB = id of the clause it mirrors, or -1
typedef struct FILE FILE; FILE*fopen(const char*,const char*); unsigned long long fwrite(const void*,unsigned long long,unsigned long long,FILE*); int fclose(FILE*);
static i64 nodes=0,steps=0,hits=0; static int found=0; static i64 depthc[40]; static time_t T0,TL;
static double PW[400];
// returns in ng a subset of dec that is refuted
static void rec(const Rays*r,const Mask*dec,int d,Mask*ng){
  nodes++; depthc[d]++; Mask zero={{0}};
  if(time(0)-TL>=20){TL=time(0);printf("%.0fs nodes %lld learned %d theory %d size %.2f rem",difftime(TL,T0),nodes,nln,nth,(double)szsum/(nln+1)/2);for(int i=0;i<d&&i<5;i++)printf(" %d",REM[i]);printf("\n");_flushall();}
  Info I; info(r,zero.w,&I);
  Rays*R=malloc(sizeof(Rays));
  static __thread double val[40][400]; double*vl=val[d]; for(int t=0;t<M;t++)vl[t]=-1;
  for(;;){
    // literals closed by a learned clause in this state (decisions only)
    Mask blk={{0}}; static int whyb[40][400]; 
    int dl[40],nd=lits(dec,dl);
    for(int pi=-1;pi<nd;pi++)for(int pj=pi<0?0:pi+1;pj<(pi<0?1:nd);pj++){ int*lst=pi<0?SM:PI[dl[pi]][dl[pj]].p; int ln=pi<0?nsm:PI[dl[pi]][dl[pj]].n;
     for(int q=0;q<ln;q++){int k=lst[q],c=0,lw=0;u64 lb=0;for(int w=0;w<W;w++){u64 x=DB[k].w[w]&~dec->w[w]; if(x){ if(lb||x&(x-1)){c=2;break;} lb=x;lw=w;c=1;}}
      if(c==0){hits++;*ng=DB[k];free(R);return;}
      if(c==1){int t=lw*64+__builtin_ctzll(lb); if(!has(&blk,t)||cnt(&DB[k])<cnt(&DB[whyb[d][t]])){set(&blk,t);whyb[d][t]=k;}}}}
    int bs=-1; double bv=1e300; int minc=999;
    static int cnd[40][4000]; int nc=0;
    for(int s=0;s<NS;s++){int h=0,c=0;for(int w=0;w<W;w++){if(SUB[s][w]&I.eq[w]){h=1;break;}c+=__builtin_popcountll(SUB[s][w]&I.und[w]&~blk.w[w]);} if(h){cnd[d][s]=999;continue;} cnd[d][s]=c; if(c<minc)minc=c;}
    if(minc==999){found=1;printf("CONFIGURATION: ");for(int q=0;q<N;q++){i64 s=0;for(int i=0;i<r->n;i++)s+=r->x[i][q];printf(" %lld",s);}printf("\n");_flushall();__builtin_trap();}
    REM[d]=minc; if(minc==0){ // close: choose the subset and reasons with the smallest union
      Mask best={{0}}; int bsub=-1; static Mask core[400]; static char got[400]; for(int q=0;q<M;q++)got[q]=0;
      int top[6],tc[6],nt=0,tried=0; Mask z0={{0}};
      for(int s=0;s<NS&&tried<K;s++)if(cnd[d][s]==0){tried++; Mask u={{0}}; int bad=0; int lim2=nt==6?tc[5]:999;
        for(int w=0;w<W&&!bad;w++)for(u64 b=SUB[s][w];b;b&=b-1){int t=w*64+__builtin_ctzll(b);
          if(!got[t]){got[t]=1; if(has(&blk,t))core[t]=DB[whyb[d][t]]; else if(!theory(dec,t,&z0,&core[t])){printf("theory mismatch\n");_flushall();__builtin_trap();} clr(&core[t],t);}
          for(int i=0;i<W;i++)u.w[i]|=core[t].w[i]; if(cnt(&u)>=lim2){bad=1;break;}}
        if(bad)continue; int c=cnt(&u),p=nt<6?nt++:5; while(p>0&&tc[p-1]>c){tc[p]=tc[p-1];top[p]=top[p-1];p--;} tc[p]=c;top[p]=s;}
      int bc=999; for(int g=0;g<nt;g++){Mask u={{0}};int s=top[g];
        for(int pass=0;pass<2;pass++)for(int w=0;w<W;w++)for(u64 b=SUB[s][w];b;b&=b-1){int t=w*64+__builtin_ctzll(b); Mask q; int b2=has(&blk,t); if(!pass!=b2)continue;
          if(b2)q=DB[whyb[d][t]]; else theory(dec,t,&u,&q); clr(&q,t); for(int i=0;i<W;i++)u.w[i]|=q.w[i];}
        if(cnt(&u)<bc){bc=cnt(&u);best=u;bsub=s;}}
      int tmpq[80],tn=0;
      {Mask u={{0}};int s=bsub; for(int pass=0;pass<2;pass++)for(int w=0;w<W;w++)for(u64 b=SUB[s][w];b;b&=b-1){int t=w*64+__builtin_ctzll(b); Mask q; int b2=has(&blk,t); if(!pass!=b2)continue;
        if(!b2)continue; tmpq[tn++]=t; tmpq[tn++]=whyb[d][t]; steps++;}}
      int o=ndb; addl(&best); if(ndb>o){nln++; MB[o]=-1; RC[o].s=bsub; RC[o].n=tn/2; RC[o].q=malloc(tn*4+4); for(int i=0;i<tn;i++)RC[o].q[i]=tmpq[i]; Mask mm; mirror(&best,&mm); int o2=ndb; addl(&mm); if(ndb>o2)MB[o2]=o;} *ng=best; free(R); return; }
    // branch
    static int cl[40][4000]; int n2=0; for(int c=minc;c<=minc+1;c++)for(int s=0;s<NS&&n2<K;s++)if(cnd[d][s]==c)cl[d][n2++]=s;
    for(int a=0;a<n2;a++){double s=0;for(int w=0;w<W;w++)for(u64 m=SUB[cl[d][a]][w]&I.und[w]&~blk.w[w];m;m&=m-1){int t=w*64+__builtin_ctzll(m);
        if(vl[t]<0){Info J;cut(r,t,0,R,0,0);info(R,zero.w,&J);vl[t]=J.minc==0?0.02:PW[J.minc];} s+=vl[t]; if(s>=bv)break;}
      if(s<bv){bv=s;bs=cl[d][a];}}
    int bt=-1; for(int w=0;w<W;w++)for(u64 m=SUB[bs][w]&I.und[w]&~blk.w[w];m;m&=m-1){int t=w*64+__builtin_ctzll(m); if(bt<0||vl[t]<vl[bt])bt=t;}
    cut(r,bt,0,R,0,0); Mask d2=*dec; set(&d2,bt); Mask n; rec(R,&d2,d+1,&n);
    if(!has(&n,bt)){*ng=n;free(R);return;}
  }
}
double pow(double,double);
int main(int c,char**v){
  N=atoi(v[1]);T=atoi(v[2]);K=atoi(v[3]); double base=c>4?atof(v[4]):1.6;
  for(int i=0;i<400;i++)PW[i]=pow(base,i);
  static int id[14][14][14]; for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){A[M]=i;B[M]=j;C[M]=k;id[i][j][k]=M++;}
  for(int t=0;t<M;t++)mir[t]=id[N-1-C[t]][N-1-B[t]][N-1-A[t]];
  DB=malloc(MAXC*sizeof(Mask)); HT=malloc((1<<24)*sizeof(int)); for(int i=0;i<(1<<24);i++)HT[i]=0;
  SUB=malloc(4000*sizeof(*SUB));
  for(int s=0;s<(1<<N);s++)if(__builtin_popcount(s)==T+1){for(int w=0;w<W;w++)SUB[NS][w]=0;for(int t=0;t<M;t++)if((s>>A[t]&1)&&(s>>B[t]&1)&&(s>>C[t]&1))SUB[NS][t>>6]|=1ull<<(t&63);NS++;}
  RC=malloc(MAXC*sizeof(Rec)); MB=malloc(MAXC*4);
  Rays*R=malloc(sizeof(Rays)); R->n=N-1; for(int i=0;i<N-1;i++)for(int q=0;q<N;q++)R->x[i][q]=q>i;
  Mask z={{0}},n; T0=TL=time(0); rec(R,&z,0,&n);
  printf("N=%d T=%d K=%d base=%.2f REFUTED(%d) nodes=%lld clauses=%d theory=%d learned=%d steps=%lld time=%.0f\n",N,T,K,base,cnt(&n),nodes,ndb,nth,nln,steps,difftime(time(0),T0));
  FILE*f=fopen(v[5],"wb"); int root=find(&n); fwrite(&ndb,4,1,f); fwrite(&root,4,1,f); fwrite(DB,sizeof(Mask),ndb,f); fwrite(MB,4,ndb,f);
  for(int k=0;k<ndb;k++)if(MB[k]<0){fwrite(&RC[k].s,4,1,f);fwrite(&RC[k].n,4,1,f);fwrite(RC[k].q,8,RC[k].n,f);} fclose(f);
}
