import pickle,collections,textwrap
S=pickle.load(open('small.pkl','rb')); b0,rt,st=pickle.load(open('tab.pkl','rb'))
def iv(a,k):
    if 20<=a<=40 and k<len(st[a-20]): return st[a-20][k]
    return (1,0)
rows=[[max([a for a in range(b-2,0,-2) if S[a,b,m]],default=0) for m in range(2,b)] for b in range(3,43)]
ex={}
for (a,b,m),v in S.items():
    if v: continue
    l,h=iv(a,(b-a-2)//2)
    if not l<=m<=h: ex.setdefault((a,(b-a-2)//2),[]).append(m)
print(sum(map(len,ex.values())),all(sorted(v)==list(range(min(v),max(v)+1)) for v in ex.values()))
tab=[[ (min(ex[a,k]),max(ex[a,k])) if (a,k) in ex else (1,0) for k in range((40-a)//2+1)] for a in range(19,41)]
for l in tab:
    while l and l[-1]==(1,0): l.pop()
print(tab, [sum(h-l+1 for l,h in t) for t in tab], max(h-l+1 for t in tab for l,h in t))
print(sum(map(len,rows)))
pickle.dump((rows,tab),open('small_tab.pkl','wb'))
