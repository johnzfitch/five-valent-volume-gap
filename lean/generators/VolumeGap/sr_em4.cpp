// exact emulation. args: s v DM  -> per (S,a) group: mask of e that work
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <vector>
#include <map>
using namespace std; typedef long long ll; typedef __int128 LL;
static bool cl1(int p,int q,int r,int u,int S){int mm=min(p,q)+min(r,u);if(mm%2==0)return false;int m1=abs(p-q),m2=abs(r-u);return (r+u<=m1+S&&((p+q)%2||m1+m2>=S))||(p+q<=m2+S&&((p+q)%2==0||m1+m2>=S));}
static ll isq(LL n){ if(n<=0)return 0; ll r=(ll)sqrtl((long double)n); while((LL)r*r>n)r--; while((LL)(r+1)*(r+1)<=n)r++; return r;}
const int PH=30; // fraction bits of tables
struct HT{ll h[90],r[90];};
static HT mk(int u,int v){HT t;memset(&t,0,sizeof t);int N=u+v+2,M=abs(u-v);for(int x=M;x<=N+6&&x<90;x+=2){if(x<=1||x>=N||x<=M)continue;LL A=(LL)(N*N-x*x)*(x*x-M*M);int B=x*x-1;t.h[x]=(ll)((A<<36)/B);t.r[x]=isq((A<<(2*PH))/B);}return t;}
int main(int c_,char**v_){int s=atoi(v_[1]),vb=atoi(v_[2]);ll DM=atoll(v_[3]);int S0=atoi(v_[4]),S1=atoi(v_[5]);int verbose=c_>6;
 static HT H[40][40];for(int u=1;u<=38;u++)for(int v=u;v<=38;v++)H[u][v]=mk(u,v);
 for(int S=S0;S<=S1;S++){int ES=S<=8?4:S<=12?5:S<=19?6:S<=28?7:8;
  int SS=(S+1)*(S+1);auto F=[&](int j)->ll{return max(0,SS-j*j);};auto G=[&](int j)->ll{return max(0,j*j-SS);};
  static ll ff[200],gg[200];for(int j=-S-6;j<=S+6;j++)ff[j+100]=isq(((LL)F(j+1)*F(j+3))<<(2*PH));for(int r=S;r<170;r++)gg[r]=isq(((LL)G(r+3)*G(r+5))<<(2*PH));
  for(int a=2;a<=38;a++){long runs=0;unsigned okm=~0u;map<int,long> hist;ll mind=1LL<<60,maxv=0;
  for(int b=a;b<=38;b++)for(int c=max(b,7);c<=38;c++)for(int d=c;d<=min(38,a+b+c+S);d++){
   if((S+a+b+c+d)%2||S>a+b+c+d)continue; if(S%2==0&&((a^b)&1||(a^c)&1||(a^d)&1))continue;
   if(S%2&&(cl1(a,b,c,d,S)||cl1(a,c,b,d,S)||cl1(a,d,b,c,S)))continue;
   int z,u,v; if(S%2==0||(a+b)%2==0){z=b;u=c;v=d;}else if((a+c)%2==0){z=c;u=b;v=d;}else{z=d;u=b;v=c;}
   int e0=(a+z)%2?0:1; int cl=((S-e0)%2+2)%2; int My=z-a,Ny=z+a,Mx=v-u,Nx=u+v;
   int nd=0;for(int dl=-S;dl<=S;dl+=2)if((((dl+S)/2)&1)==cl)nd++;
   int w=(S+1)/2,W=w+2;(void)nd; const HT&X=H[u][v];const HT&Y=H[a][z];
   static short px[4000],py[4000];static bool re[4000];int kmin=1<<30,kmax=-1;
   memset(re,0,sizeof re);
   for(int x=Mx;x<=Nx;x+=2)for(int y=My;y<=Ny;y+=2){if(abs(x-y)>S||x+y<S)continue;if((((x-y+S)/2)&1)!=cl)continue;
     int di=(x-y+S-2*cl)/4,ri=(x+y+S-2*cl-2*(y%2))/4,k=di+w*ri;px[k]=x;py[k]=y;re[k]=1;kmin=min(kmin,k);kmax=max(kmax,k);}
   if(kmax<0){continue;}
   runs++;unsigned good=0;
   
   static LL C[4000][6];
   for(int k=kmin;k<=kmax;k++)if(re[k]){int x=px[k],y=py[k];LL i=(x-y+S)/2,c=(x+y-S)/2;
     auto f=[&](LL i)->LL{return i<=0||i>S?0:i*(S+1-i);};auto g=[&](LL c)->LL{return c*(c+S+1);};
     static map<LL,ll> sm;auto q=[&](LL m)->LL{auto it=sm.find(m);if(it!=sm.end())return it->second;return sm[m]=isq(m<<60);};
     LL ff=q(f(i+1)*f(i+2)),ff0=q(f(i-1)*f(i)),gg=q(g(c+1)*g(c+2));
     auto H=[&](const HT&T,int x){return T.h[x];};auto R=[&](const HT&T,int x)->LL{return T.r[x];};
     LL rx=(R(X,x+2)*R(X,x+4))>>40,ry=(R(Y,y+2)*R(Y,y+4))>>40;
     C[k][0]=(LL)H(X,x)*f(i)*g(c)+(LL)H(X,x+2)*f(i+1)*g(c+1);C[k][1]=(LL)H(Y,y)*f(i+1)*g(c)+(LL)H(Y,y+2)*f(i)*g(c+1);
     C[k][2]=rx*((ff*gg)>>44);C[k][3]=ry*((ff0*gg)>>44);
     C[k][4]=R(X,x+2)*((R(Y,y+2)*(((f(i)+f(i+1))*gg)>>10))>>44);C[k][5]=R(X,x+2)*((R(Y,y)*(((g(c)+g(c+1))*ff)>>10))>>44);}
   for(int e=ES;e<=ES;e++){ll lamp=(84>>e)+1+W*W+60;static ll E[24][24];for(int i=0;i<W;i++)for(int j=0;j<W;j++)E[i][j]=0;bool ok=true;ll md=1LL<<60,mv=0;
     for(int k=kmin;k<=kmax&&ok;k++){ll r[24];
       if(!re[k]){for(int i=1;i<W;i++)for(int j=1;j<W;j++)E[i-1][j-1]=E[i][j];for(int i=0;i<W;i++)E[i][W-1]=E[W-1][i]=0;continue;}
       for(int i=0;i<W;i++)r[i]=E[0][i];
       int ph=36+e;r[0]+=(ll)(C[k][0]>>ph)+(ll)(C[k][1]>>ph);r[w+1]+=(ll)(C[k][2]>>ph);r[w-1]+=(ll)(C[k][3]>>ph);r[w]+=(ll)(C[k][4]>>ph);r[1]+=(ll)(C[k][5]>>ph);
for(int i=0;i<W;i++){if(r[i]>=(1LL<<vb)||r[i]<-(1LL<<vb)){ok=false;}mv=max(mv,llabs(r[i]));}
       r[0]-=lamp; if(r[0]<DM||!ok){ok=false;break;} md=min(md,r[0]);
       LL q=((LL)1<<s)/r[0]+1;
       for(int i=1;i<W;i++)for(int j=1;j<W;j++)E[i-1][j-1]=E[i][j]-(ll)((q*r[i]*r[j]+(((LL)1<<s)-1))>>s);
       for(int i=0;i<W;i++)E[i][W-1]=E[W-1][i]=0;}
     if(ok)good|=1u<<e;}
   if(!good&&verbose)printf("  none %d %d %d %d %d W%d\n",S,a,b,c,d,W);
   okm&=good;hist[good]++;}
  if(!runs)continue;
  printf("G %d %d runs %ld ok",S,a,runs);for(int e=0;e<15;e++)if(okm>>e&1)printf(" %d",e);
  if(!okm){printf(" !!");int n=0;for(auto&h:hist)if(n++<6)printf(" %x:%ld",h.first,h.second);}
  puts("");fflush(stdout);}}
}
