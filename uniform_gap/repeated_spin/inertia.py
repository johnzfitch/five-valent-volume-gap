"""Counting eigenvalues with integers, as in Proposition 5.4 of "The Sharp Gap with a Repeated Outer Spin".
The spins (first pair, second pair, J) are doubled. Used by corner.py."""
from math import isqrt
from fractions import Fraction as F

def count(p,threshold,sign,bits=72,caps=None):
    a,b,c,d,j=p
    assert a<=b and c<=d and sum(p)%2==0
    scale=1<<bits
    R=F(threshold)*scale
    assert sign in (-1,1)
    diagonal=-(((-sign)*R)//1)*sign+sign*5
    rows=[]
    sites={}
    sources=first=0
    def edge(s,u,v,r,z):
        num=((u+v+2)**2-s*s)*(s*s-(v-u)**2)*r*(r+j+1)*z*(j+1-z)
        den=4*(s*s-1)
        assert num>0 and den>0
        return isqrt((num*scale**2)//den)
    top_l,top_k=(a+b,c+d) if caps is None else caps
    assert top_l<=a+b and top_k<=c+d
    for l in range(b-a,top_l+1,2):
        for k in range(d-c,top_k+1,2):
            r=(l+k-j)//2
            z=(l-k+j)//2
            if r<0 or z<0 or z>j:continue
            if r%2:
                sources+=1
                first+=int(l==b-a)
            i=len(rows)
            sites[l,k]=i
            rows.append({i:diagonal})
            if (l-2,k) in sites:rows[sites[l-2,k]][i]=edge(l,a,b,r,z)
            if (l,k-2) in sites:rows[sites[l,k-2]][i]=edge(k,c,d,r,j-z)
    neg=0
    for i,row in enumerate(rows):
        pivot=row.pop(i)
        assert pivot!=0
        neg+=pivot<0
        cols=sorted(row)
        for h,u in enumerate(cols):
            arow=rows[u]
            t=row[u]
            arow[u]+=sign*(len(cols)-1-(sign*t*t//pivot))
            for v in cols[h+1:]:
                arow[v]=arow.get(v,0)+((-t*row[v])//pivot)
    return neg,sources-first,len(rows)

if __name__=='__main__':
    # the least value 4.5579607... at J = 1/2 and the outer spins 1/2, 1, 1, 1
    p=(2,2,1,2,1)
    print('levels above 4.5579:',count(p,'4.5579',1)[:2],' above 4.5580:',count(p,'4.5580',-1)[:2])
