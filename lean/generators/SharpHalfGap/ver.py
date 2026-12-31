from math import comb
import mpmath as mp
mp.mp.dps=40
S0=2**50; Q=S0*S0
PIH=31415926535897932385; PIL=31415926535897932384  # /10^19
def fup(a,b,c,l):
    W=PIH*a*Q//(2*(a+1)*l*10**19)+1
    p=a+1;P=b+1;i=0;T=0;n=0
    while i<a:
        n+=1
        s=i+1;L=max(1,min(s,a-i)//c);e=i+L;WL=W*L
        h=WL*(s+e)//(2*s*e)+1
        r=h+WL*(2*p-s-e)//(2*(p-s)*(p-e))+1
        m=max(0,h-2*WL//(2*P+s+e))
        T1=T+r;x=m*T1
        if x>=Q: return False,n
        T=T1*Q//(Q-x)+1;i=e
    d=b-a
    return (T+W*d*(a+1)//a+1)*(W*d*(b+1)//((a+1)*(a+b+2))+1)<Q,n
def fdn(a,b,c,u):
    W=PIL*b*Q//(2*(b+1)*u*10**19)
    p=a+1;P=b+1;i=0;T=0;n=0
    while i<a:
        n+=1
        s=i+1;L=max(1,min(s,a-i)//c);e=i+L;WL=W*L
        h=2*WL//(s+e)
        r=h+2*WL//(2*P-s-e)
        m=max(0,h-(WL*(2*p+s+e)//(2*(p+s)*(p+e))+1))
        if L==1:
            T1=T+r;x=m*T1
            if x>=Q:return True,n
            T=T1*Q//(Q-x)
        else:
            x=m*T
            if x>=Q:return True,n
            T=T*Q//(Q-x)+r
        i=e
    return False,n
if __name__=='__main__':
    # base logs with only log2 in [0.6931471803,0.6931471808]
    def base(m,up):
        x=mp.mpf(m-8192)/(m+8192); v=2*mp.atanh(x)
        return 13*mp.mpf('0.6931471808' if up else '0.6931471803')+v
    for side in (1,0):
        m=10844 if side else 10843
        l=int(mp.floor(base(m,not side)*S0)) + (0 if side else 1) + (-3 if side else 3)
        print(side,'base',l); tot=0;bad=0;out=[]
        for ln in open('up.txt' if side else 'dn.txt'):
            w,c=map(int,ln.split())
            ok,n=fup(m,m+w,c,l) if side else fdn(m-w,m,c,l)
            if not ok: bad+=1; print('bad',m,w,c)
            tot+=n; m2=m+w+1 if side else m-w-1
            l+= (1 if side else -1)*(2*S0*(w+1)//(m+m2)); m=m2
        print('end',m,l,'steps',tot,'bad',bad)
