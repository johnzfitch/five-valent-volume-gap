import pickle
row,sh=pickle.load(open('trip.pkl','rb'))
def wedgeall(a,b):
    w0=wa=1
    for m in range(1,800):
        c=b+2*m; w0*=c*c; wa*=c*c-a*a
        if m>=3 and not 2*w0<=3*m*wa: return False
    return True
b0=[]
for a in range(1,41):
    b=a+2
    while not wedgeall(a,b): b+=2
    b0.append(b)
print(b0, sum((b-a)//2*b for a,b in zip(range(1,41),b0)))
bm={}
for a,b,m in row: bm[b,m]=max(a,bm.get((b,m),0))
B=max(b for b,m in bm)
rt=[]
for b in range(12,B+1):
    ms=[m for bb,m in bm if bb==b]
    rt.append([bm.get((b,m),0) for m in range(3,max(ms)+1)] if ms else [])
print(rt[:5],rt[-1])
st=[]
for a in range(20,41):
    l=[]
    b=a+2
    while any(x[0]==a and x[1]==b for x in sh):
        ms=[m for x,y,m in sh if (x,y)==(a,b)]; l.append((min(ms),max(ms))); b+=2
    st.append(l)
assert sum(h-l+1 for s in st for l,h in s)==908
# check
S=set(sh);R=set(row)
for a,b,m in row:
    assert rt[b-12][m-3]>=a and (rt[b-12][m-3]-a)%2==0
pickle.dump((b0,rt,st),open('tab.pkl','wb'))
print(st[0],st[-1], sum(len(x) for x in rt))
