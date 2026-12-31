import sys,pickle
sys.path.insert(0,'R:/five-valent-volume-gap/uniform_gap/chirality')
from shells import first_row
S={}
for b in range(3,43):
    w=[1]*(b+1)
    for m in range(1,b):
        c=b+2*m; w=[z*(c*c-x*x) for z,x in zip(w,range(-b,b+1,2))]
        if m<2: continue
        for a in range(b-2,0,-2): S[a,b,m]=first_row(a,b,m,w)
pickle.dump(S,open('small.pkl','wb'))
ext=[k for k in S if not S[k]]
print(len(S),len(ext))
print('down closed',all(S[a-2,b,m] for (a,b,m) in S if S[a,b,m] and a>2))
ab={}
for a,b,m in ext: ab.setdefault((a,b),[]).append(m)
print('interval to b-1',all(v==list(range(min(v),b)) for (a,b),v in ab.items()),len(ab))
import collections
print(collections.Counter(a for a,b,m in ext))
