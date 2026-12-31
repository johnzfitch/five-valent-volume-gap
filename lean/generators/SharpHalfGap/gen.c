#include <stdio.h>
#include <math.h>
typedef long double D;
#define PI 3.141592653589793238462643383279502884L
static long steps; static long c;
static D lg;
static inline long lmin(long a,long b){return a<b?a:b;}
int up(long a,long b){ D w=PI*a/(2*(a+1)*lg)*(1+1e-13L),T=0,p=a+1,P=b+1; steps=0;
  for(long i=0;i<a;){ long L=lmin(i+1,a-i)/c; if(L<1)L=1; D s=i+1,e=i+L,h=w*L*(s+e)/(2*s*e),r=h+w*L*(2*p-s-e)/(2*(p-s)*(p-e)),m=h-2*w*L/(2*P+s+e);
    D T1=T+r,x=m*T1; if(x>=1)return 0; T=T1/(1-x)*(1+1e-16L); i+=L; steps++; }
  D d=b-a; return (T+w*d*(a+1)/a)*(w*d*(b+1)/((a+1)*(a+b+2.0L)))<0.9999999L; }
int dn(long a,long b){ D w=PI*b/(2*(b+1)*lg)*(1-1e-13L),T=0,p=a+1,P=b+1; steps=0;
  for(long i=0;i<a;){ long L=lmin(i+1,a-i)/c; if(L<1)L=1; D s=i+1,e=i+L,h=2*w*L/(s+e),r=h+2*w*L/(2*P-s-e),m=h-w*L*(2*p+s+e)/(2*(p+s)*(p+e));
    steps++;
    if(L==1){T+=r; D x=m*T; if(x>=1.0000001L)return 1; if(x>=1)return 0; T/=1-x;}
    else {D x=m*T; if(x>=1.0000001L)return 1; if(x>=1)return 0; T=T/(1-x)+r;}
    i+=L; }
  return 0;}
int main(){ long cs[]={100000,30000,10000,5000,2000,1000,500,250,125,64,32,16,8};
  for(int side=1;side>=0;side--){ long m=side?10844:10843; lg=logl((D)m); long tot=0,nb=0; FILE*f=fopen(side?"up.txt":"dn.txt","w");
    while(side?m<50000:m>=2){ double br=1e30; long bw=0,bc=0;
      for(int q=0;q<13;q++){ c=cs[q];
        #define OK(k) (side?up(m,m+(k)):dn(m-(k),m))
        if(!OK(0))continue; long lo=0,hi=1,cap=side?49999-m:m-2;
        while(hi<=cap&&OK(hi)){lo=hi;hi*=2;} if(hi>cap+1)hi=cap+1;
        while(hi-lo>1){long k=(lo+hi)/2; if(OK(k))lo=k;else hi=k;}
        OK(lo); double rate=(double)steps/(lo+1); if(rate<br){br=rate;bw=lo;bc=c;} }
      if(br>1e29){printf("fail side %d m %ld\n",side,m);break;}
      fprintf(f,"%ld %ld\n",bw,bc); nb++; tot+=(long)(br*(bw+1)+.5);
      long m2=side?m+bw+1:m-bw-1; D dl=2.0L*(bw+1)/(m+m2); lg+=side?dl:-dl; m=m2; }
    printf("side %d blocks %ld sites %ld end %ld logerr %Lg\n",side,nb,tot,m,lg-logl((D)m)); fclose(f);
  }}
