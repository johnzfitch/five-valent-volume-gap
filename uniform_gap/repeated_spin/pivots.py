"""Proposition 5.4 of "The Sharp Gap with a Repeated Outer Spin".
Exact one-sided inertia checks of the remaining grids. No floating-point operations.
Columns: 2A, vertices, vertices with half-odd J and B+C-n>J, sites, largest grid."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from range_count import cells, region, x2, Counter, isqrt, R
from functools import lru_cache
from sys import argv

if not __debug__: raise RuntimeError("Enable assertions.")

# All spins and labels doubled except m, i and t (ordinary steps along the two axes).
@lru_cache(None)
def s2(b,m):
    return [(int(v.numerator),int(v.denominator)) for v in x2(b,m)]

def test(a,b,m,n,j,scale=1<<18):
    X,Y=s2(b,2*m),s2(a,n)
    index={}
    mat=[]
    bound=(456*scale+99)//100+5
    rank=0
    for i in range(b+1):
        for t in range(a+1):
            l,k=2*m+2*i,n+2*t
            r=(l+k-j)//2
            d=(j+l-k)//2
            if r<0 or d<0 or d>j:continue
            rank+=int(i>0 and r%2==1)
            h=len(mat)
            index[i,t]=h
            mat.append({h:bound})
            for key,axis,side in (((i-1,t),X[i],d),((i,t-1),Y[t],j-d)):
                if key not in index:continue
                p,q=axis
                g=4*p*r*(r+j+1)*side*(j+1-side)
                assert g>0
                mat[index[key]][h]=isqrt(g*scale*scale//q)
    count=0
    # Upper triangle only. Each Schur complement rounds off-diagonals down
    # and puts enough extra mass on the diagonal to dominate the rounding error.
    for h,row in enumerate(mat):
        p=row.pop(h)
        assert p!=0
        count+=int(p<0)
        cols=sorted(row)
        delta=len(cols)-1
        for k,i in enumerate(cols):
            target=mat[i]
            x=row[i]
            target[i]+=delta-x*x//p
            for r in cols[k+1:]:
                target[r]=target.get(r,0)+((-x*row[r])//p)
    assert count==rank,(a,b,m,n,j,count,rank)
    return len(mat)

def main(first,last):
    total=0
    for a in range(first,last+1):
        counts=Counter()
        for b in region(a):
            for m,n,j in cells(a,b):
                size=test(a,b,m,n,j)
                counts["sites"]+=size
                counts["grids"]+=1
                counts["largest"]=max(counts["largest"],size)
                counts["open"]+=int(j%2 and 2*m+2*b-n>j)
        print(a,counts["grids"],counts["open"],counts["sites"],counts["largest"],flush=True)
        total+=counts["grids"]
    print("All",total,"residual grids passed.",flush=True)
if __name__=="__main__":
    main(*map(int,argv[1:])) if len(argv)>1 else main(2,14)
