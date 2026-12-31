#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <map>
#include <cstring>
#include <vector>
using namespace std;
static bool cl1(int p,int q,int r,int u,int S){int mm=min(p,q)+min(r,u);if(mm%2==0)return false;int m1=abs(p-q),m2=abs(r-u);return (r+u<=m1+S&&((p+q)%2||m1+m2>=S))||(p+q<=m2+S&&((p+q)%2==0||m1+m2>=S));}
int main(){FILE*fo=fopen("cells.txt","w");double real=0,dum=0,cost=0;long runs=0;map<int,double> pw,dw;map<int,long> rw;long groups=0;
for(int S=6;S<=38;S++){static double AR[2][40][40][3];memset(AR,0,sizeof AR);double sr=0,sd=0;for(int a=2;a<=38;a++){long g=0;for(int b=a;b<=38;b++)for(int c=max(b,7);c<=38;c++)for(int d=c;d<=min(38,a+b+c+S);d++){
 if((S+a+b+c+d)%2||S>a+b+c+d)continue; if(S%2==0&&((a^b)&1||(a^c)&1||(a^d)&1))continue;
 if(S%2&&(cl1(a,b,c,d,S)||cl1(a,c,b,d,S)||cl1(a,d,b,c,S)))continue;
 int z,u,v; if(S%2==0||(a+b)%2==0){z=b;u=c;v=d;}else if((a+c)%2==0){z=c;u=b;v=d;}else{z=d;u=b;v=c;}
 // y-pair = (a,z), x-pair=(u,v). class: old e for pair(p,q)=x-pair=(a,z): 1-(a+z)%2; swap cl->(S-cl)%2
 int e=(a+z)%2?0:1; int cl=((S-e)%2+2)%2; // class with x=(u,v)
 int My=z-a,Ny=z+a,Mx=v-u,Nx=u+v;
 // delta = x-y, (delta+S)/2 = cl mod 2
 int nd=0;for(int dl=-S;dl<=S;dl+=2)if((((dl+S)/2)&1)==cl)nd++;
 int w=(S+1)/2; // y layout n_y=a+1,w=a
 static char occ[20000];int kmin=1<<30,kmax=-1;int cnt=0;
 vector<int> ks;
 for(int x=Mx;x<=Nx;x+=2)for(int y=My;y<=Ny;y+=2){if(abs(x-y)>S||x+y<S)continue;if((((x-y+S)/2)&1)!=cl)continue;
   int di=(x-y+S-2*cl)/4, ri=(x+y+S-2*cl-2*(y%2))/4; if((x+y+S-2*cl-2*(y%2))%4||(x-y+S-2*cl)%4){printf("bad\n");return 1;} int k=di+w*ri;ks.push_back(k);kmin=min(kmin,k);kmax=max(kmax,k);cnt++;}
 sort(ks.begin(),ks.end());for(size_t i=1;i<ks.size();i++)if(ks[i]==ks[i-1]){printf("coll %d %d %d %d %d w%d\n",S,a,b,c,d,w);return 1;}
 int D=cnt?kmax-kmin+1-cnt:0;real+=cnt;dum+=D;runs++;g++;AR[(a+z)&1][a][u][0]++;AR[(a+z)&1][a][u][1]+=cnt;AR[(a+z)&1][a][u][2]+=D;int W=w+2;cost+=cnt*(20+0.107*W*W)+D*(5+0.03*W*W);pw[W]+=cnt;dw[W]+=D;rw[W]++;sr+=cnt;sd+=D;}
 groups+=g>0;}
 for(int t=0;t<2;t++)for(int a=2;a<39;a++)for(int u=0;u<39;u++)if(AR[t][a][u][0])fprintf(fo,"%d %d %d %d %.0f %.0f %.0f\n",S,t,a,u,AR[t][a][u][0],AR[t][a][u][1],AR[t][a][u][2]);}
printf("runs %ld groups %ld real %.0f dum %.0f cost %.1f min\n",runs,groups,real,dum,cost/60e6);for(auto&k:pw)printf("W%d:%.0f+%.0f(%ld) ",k.first,k.second,dw[k.first],rw[k.first]);}
