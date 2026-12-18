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

typedef struct FILE FILE; FILE*fopen(const char*,const char*); unsigned long long fread(void*,unsigned long long,unsigned long long,FILE*); unsigned long long fwrite(const void*,unsigned long long,unsigned long long,FILE*); int fclose(FILE*); int fprintf(FILE*,const char*,...); int sprintf(char*,const char*,...);
void*memcpy(void*,const void*,unsigned long long);
typedef struct{u64 w[W];} Mask; typedef struct{int s,n;int*q;}Rec;
static inline int has(const Mask*m,int t){return m->w[t>>6]>>(t&63)&1;}
static inline void set(Mask*m,int t){m->w[t>>6]|=1ull<<(t&63);}
static inline int cnt(const Mask*m){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(m->w[i]);return c;}
static int ndb,root; static Mask*DB; static int*MB; static Rec*RC; static int mir[400],smir[4000]; static Mask UP[400],DN[400],SM[400]; static int*refs; static char*cst;
static FILE*out; static int dry=1; static i64 nL=0,nU=0,nB=0,nF=0,nC=0,cl=0,fails=0; static int maxy=0;
// ---- certificate
#define MR 20
static double TT[MR+1][40];
static int feas(const int*ts,int m,double*y){ // rows ts[e]>=0; returns 1 if increasing reals satisfy all of them; else y = multipliers
  int q=N-1,r=0; int Bs[MR],own[MR]; double sg[MR];
  for(int e=0;e<m;e++) if(ts[e]>=0){own[r++]=e;}
  int nc=q+r;
  for(int i=0;i<r;i++){int t=ts[own[i]],a=A[t],b=B[t],c=C[t]; double s=0; for(int j=0;j<q;j++){double v=(j>=a&&j<b)?1:(j>=b&&j<c)?-1:0; TT[i][j]=v; s+=v;}
    sg[i]=1; if(-s<0){sg[i]=-1; for(int j=0;j<q;j++)TT[i][j]=-TT[i][j];} for(int k=0;k<r;k++)TT[i][q+k]=k==i; TT[i][nc]=sg[i]*-s; Bs[i]=q+i;}
  double*z=TT[MR]; for(int j=0;j<=nc;j++){z[j]=0; for(int i=0;i<r;i++) z[j]+=TT[i][j];} for(int k=0;k<r;k++)z[q+k]=0;
  for(;;){ if(z[nc]<1e-7) return 1; int p=-1; for(int j=0;j<q;j++) if(z[j]>1e-9){p=j;break;} if(p<0) break;
    int w=-1; double best=0; for(int i=0;i<r;i++) if(TT[i][p]>1e-9){double x=TT[i][nc]/TT[i][p]; if(w<0||x<best-1e-12||(x<best+1e-12&&Bs[i]<Bs[w])){w=i;best=x;}}
    if(w<0){printf("lp\n");__builtin_trap();}
    double pv=TT[w][p]; for(int j=0;j<=nc;j++)TT[w][j]/=pv;
    for(int i=0;i<r;i++) if(i!=w&&TT[i][p]!=0){double f=TT[i][p]; for(int j=0;j<=nc;j++){TT[i][j]-=f*TT[w][j]; if(TT[i][j]<1e-12&&TT[i][j]>-1e-12)TT[i][j]=0;}}
    double f=z[p]; for(int j=0;j<=nc;j++){z[j]-=f*TT[w][j]; if(z[j]<1e-11&&z[j]>-1e-11)z[j]=0;} Bs[w]=p; }
  if(y){for(int e=0;e<m;e++)y[e]=0; for(int k=0;k<r;k++)y[own[k]]=-(z[q+k]+1)*sg[k];}
  return 0;
}
static double fab(double x){return x<0?-x:x;}
static int retries=0,maxtot=0;
static int cert(const int*ctx,int n,int t,int sig,char*o){ // multipliers for t, ctx[n-1], ctx[n-2], ...
  static unsigned sd=1;
  for(int tr=0;tr<400;tr++){
  int ts[24],m=1,od[24]; ts[0]=t; for(int i=n-1;i>=0;i--)ts[m++]=ctx[i];
  if(!tr&&feas(ts,m,0)){printf("no certificate\n");_flushall();__builtin_trap();}
  for(int i=1;i<m;i++)od[i]=m-i; if(tr)for(int i=m-1;i>1;i--){sd=sd*1103515245u+12345u;int j=1+(sd>>8)%i,k=od[i];od[i]=od[j];od[j]=k;}
  for(int q=1;q<m;q++){int i=od[q],k=ts[i];ts[i]=-1;if(feas(ts,m,0))ts[i]=k;}
  double y[24]; feas(ts,m,y); double s=fab(y[0]); int v[24],d;
  for(d=1;d<=400;d++){int ok=1;for(int i=0;i<m;i++){double x=y[i]/s*d; int k=(int)(x<0?x-0.5:x+0.5); if(fab(x-k)>1e-6)ok=0; v[i]=k;} if(ok)break;}
  int g=0; for(int i=0;i<m;i++)g=(int)gcd(g,v[i]); int L[14]={0},tot=0,nz=0,mx=0; for(int i=0;i<m;i++){v[i]/=g; if(v[i]){int e=ts[i]; int av=v[i]<0?-v[i]:v[i]; tot+=av; if(av>mx)mx=av; for(int j=0;j<N-1;j++)L[j]+=v[i]*((j>=A[e]&&j<B[e])?1:(j>=B[e]&&j<C[e])?-1:0);}}
  if(d>400||tot>16000){retries++;continue;}
  for(int j=0;j<N-1;j++){if(L[j]<0){printf("bad certificate\n");_flushall();__builtin_trap();} nz|=L[j];}
  if(!nz||(v[0]>0)!=(sig>0)){printf("bad certificate %d %d %d\n",d,tot,v[0]);_flushall();__builtin_trap();}
  if(mx>maxy)maxy=mx; if(tot>maxtot)maxtot=tot;
  int l=0,z=0; char*p=o; p+=sprintf(p,"%d.",v[0]<0?-v[0]:v[0]); for(int i=1;i<m;i++){if(!v[i]){z++;continue;} while(z){*p++='0';z--;} p+=sprintf(p,v[i]>0?"(%d)":"[%d]",v[i]>0?v[i]:-v[i]); l=i;} *p=0; return l; }
  printf("no small certificate\n");_flushall();__builtin_trap();
}
typedef struct{int n,ctx[20]; Mask lit,X,st; signed char sg[400]; Rays*r;} St;
static void look(St*s){ for(int w=0;w<W;w++)s->st.w[w]=0; for(int t=0;t<M;t++){int p=0,n=0; for(int i=0;i<s->r->n&&!(p&&n);i++){int v=f(s->r->x[i],t); if(v>0)p=1; else if(v<0)n=1;} s->sg[t]=p&&n?0:p?1:n?-1:2; if(p!=n)set(&s->st,t);} }
static int cover(const St*s,Mask Q,int*o){int n=0; while(cnt(&Q)){int b=-1,bc=0; for(int t=0;t<M;t++)if(has(&s->st,t)){const Mask*m=s->sg[t]>0?&UP[t]:&DN[t]; int c=0; for(int w=0;w<W;w++)c+=__builtin_popcountll(m->w[w]&Q.w[w]); if(c>bc||(c==bc&&c&&has(&Q,t)&&!has(&Q,b))){bc=c;b=t;}}
   if(b<0){printf("cover\n");_flushall();__builtin_trap();} o[n++]=b; const Mask*m=s->sg[b]>0?&UP[b]:&DN[b]; for(int w=0;w<W;w++)Q.w[w]&=~m->w[w];} return n;}
static void lemmas(St*s,const int*o,int n){ for(int i=0;i<n;i++){int t=o[i]; nL++; if(!dry){char c[200]; cl+=cert(s->ctx,s->n,t,s->sg[t],c); fprintf(out,"%c%d.%s ",s->sg[t]>0?'p':'n',t,c);} const Mask*m=s->sg[t]>0?&UP[t]:&DN[t]; for(int w=0;w<W;w++)s->X.w[w]|=m->w[w];}}
static Rays*pool[40]; 
static void assume(const St*s,int t,St*o,int d){ o->n=s->n; for(int i=0;i<s->n;i++)o->ctx[i]=s->ctx[i]; o->ctx[o->n++]=t; o->lit=s->lit; set(&o->lit,t); for(int w=0;w<W;w++)o->X.w[w]=s->X.w[w]|SM[t].w[w]; o->r=pool[d]; cut(s->r,t,0,o->r,0,0); look(o);}
static int emit(int k,int m,St*s,int d){
  int best=999,bo[40],o[40];
  { int top[6],tc[6],nt=0; for(int q=0;q<NS;q++){int bad=0,c=0; for(int w=0;w<W;w++){u64 x=SUB[q][w]&~s->X.w[w]; if(x&~s->st.w[w]){bad=1;break;} c+=__builtin_popcountll(x);} if(bad)continue; if(nt==6&&c>=tc[5])continue; int p=nt<6?nt++:5; while(p>0&&tc[p-1]>c){tc[p]=tc[p-1];top[p]=top[p-1];p--;} tc[p]=c;top[p]=q;}
    int bs=-1; for(int g=0;g<nt;g++){Mask Q; for(int w=0;w<W;w++)Q.w[w]=SUB[top[g]][w]&~s->X.w[w]; int c=cover(s,Q,o); if(c<best){best=c;bs=top[g];for(int i=0;i<c;i++)bo[i]=o[i];}}
    if(bs>=0){lemmas(s,bo,best); nF++; if(!dry)fprintf(out,"l%d ",bs); return 1;} }
  const Rec*r=&RC[k]; int S=m?smir[r->s]:r->s; Mask Q; 
  for(int w=0;w<W;w++){Q.w[w]=SUB[S][w]&~s->X.w[w]&s->st.w[w]; for(u64 b=SUB[S][w];b;b&=b-1)if(s->sg[w*64+__builtin_ctzll(b)]==2)return 0;}
  int c=cover(s,Q,o); lemmas(s,o,c);
  for(int pass=0;pass<2;pass++)for(int i=0;i<r->n;i++){int t=m?mir[r->q[2*i]]:r->q[2*i], id=r->q[2*i+1]; if(has(&s->X,t))continue; int mm=m; if(MB[id]>=0){id=MB[id];mm^=1;}
    if(cst[id]!=(pass==0))continue;
    if(pass==0){nU++; if(!dry)fprintf(out,"%c%d.%d ",mm?'v':'u',t,id);}
    else{ nB++; if(!dry)fprintf(out,"b%d ",t); St*c2=malloc(sizeof(St)); assume(s,t,c2,d+1); int ok=emit(id,mm,c2,d+1); free(c2); if(!ok){cst[id]=1;fails++;if(!dry){printf("late failure\n");_flushall();__builtin_trap();}}}
    set(&s->X,t);}
  for(int w=0;w<W;w++)if(SUB[S][w]&~s->X.w[w]){printf("not closed\n");_flushall();__builtin_trap();}
  nF++; if(!dry)fprintf(out,"l%d ",S); return 1;
}
static void home(int k){ St s; s.n=0; Mask z={{0}}; s.lit=z; s.X=z; s.r=pool[0]; Rays*R=s.r; R->n=N-1; for(int i=0;i<N-1;i++)for(int q=0;q<N;q++)R->x[i][q]=q>i; look(&s); static St u; int d=0;
  if(!dry)fprintf(out,"C%d ",k); for(int w=0;w<W;w++)for(u64 b=DB[k].w[w];b;b&=b-1){int t=w*64+__builtin_ctzll(b); if(!dry)fprintf(out,"t%d ",t); assume(&s,t,&u,++d); s=u;} if(!dry)fprintf(out,"; "); nC++; if(!emit(k,0,&s,d)){printf("root fail\n");_flushall();__builtin_trap();} if(!dry)fprintf(out,"\n"); }
int main(int c,char**v){
  N=atoi(v[1]);T=atoi(v[2]); int INL=atoi(v[5]);
  static int id[14][14][14]; for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){A[M]=i;B[M]=j;C[M]=k;id[i][j][k]=M++;}
  for(int t=0;t<M;t++){mir[t]=id[N-1-C[t]][N-1-B[t]][N-1-A[t]]; for(int u=0;u<M;u++){int up=A[u]<=A[t]&&B[u]>=B[t]&&C[u]<=C[t],dn=A[u]>=A[t]&&B[u]<=B[t]&&C[u]>=C[t]; if(up)set(&UP[t],u); if(dn)set(&DN[t],u); if((up||dn)&&u!=t)set(&SM[t],u);}}
  static int sid[1<<14],sm[4000]; SUB=malloc(4000*sizeof(*SUB));
  for(int s=0;s<(1<<N);s++)if(__builtin_popcount(s)==T+1){sid[s]=NS; sm[NS]=s; for(int w=0;w<W;w++)SUB[NS][w]=0;for(int t=0;t<M;t++)if((s>>A[t]&1)&&(s>>B[t]&1)&&(s>>C[t]&1))SUB[NS][t>>6]|=1ull<<(t&63);NS++;}
  for(int s=0;s<NS;s++){int x=0;for(int i=0;i<N;i++)if(sm[s]>>i&1)x|=1<<(N-1-i);smir[s]=sid[x];}
  FILE*f=fopen(v[3],"rb"); fread(&ndb,4,1,f);fread(&root,4,1,f); DB=malloc(ndb*sizeof(Mask)+8);MB=malloc(ndb*4+8);RC=malloc(ndb*sizeof(Rec)+8);fread(DB,sizeof(Mask),ndb,f);fread(MB,4,ndb,f);
  for(int k=0;k<ndb;k++)if(MB[k]<0){fread(&RC[k].s,4,1,f);fread(&RC[k].n,4,1,f);RC[k].q=malloc(8*RC[k].n+8);fread(RC[k].q,8,RC[k].n,f);} fclose(f);
  refs=malloc(ndb*4+8);cst=malloc(ndb+8);for(int k=0;k<ndb;k++){refs[k]=0;cst[k]=0;} refs[root]=1; int reach=0;
  for(int k=root;k>=0;k--)if(refs[k]&&MB[k]<0){reach++; for(int i=0;i<RC[k].n;i++){int x=RC[k].q[2*i+1]; if(MB[x]>=0)x=MB[x]; if(x>=k){printf("order\n");__builtin_trap();} refs[x]++;}}
  for(int k=0;k<=root;k++)cst[k]=refs[k]>1&&!(RC[k].n==0&&refs[k]<=INL); cst[root]=1;
  for(int i=0;i<40;i++)pool[i]=malloc(sizeof(Rays));
  printf("clauses %d reachable %d\n",ndb,reach);
  for(int it=0;;it++){ i64 f0=fails; nL=nU=nB=nF=nC=0; for(int k=0;k<=root;k++)if(refs[k]&&MB[k]<0&&cst[k])home(k); printf("plan %d: constants %lld lemmas %lld uses %lld branches %lld leaves %lld failures %lld\n",it,nC,nL,nU,nB,nF,fails-f0); _flushall(); if(fails==f0)break; }
  if(c>6){ dry=0; nL=nU=nB=nF=nC=0; out=fopen(v[4],"wb"); fprintf(out,"N%d T%d R%d\n",N,T,root); for(int k=0;k<=root;k++)if(refs[k]&&MB[k]<0&&cst[k])home(k); fclose(out); printf("written: cert length %.2f, largest multiplier %d, largest sum %d, retries %d\n",(double)cl/nL,maxy,maxtot,retries); }
}
