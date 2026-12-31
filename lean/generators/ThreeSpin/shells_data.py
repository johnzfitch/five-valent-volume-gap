import sys,pickle
from math import lcm
sys.path.insert(0,'R:/five-valent-volume-gap/uniform_gap/chirality')
from shells import first_row
row=[];sh=[]
import collections
pairs=set()
for a in range(1,41):
  for b in range(a+2,(a*a+1)//2,2):
    weights=[1]*(b+1);center=1;x=list(range(-b,b+1,2))
    for m in range(1,b):
      c=b+2*m;center*=c*c
      gap=c*(c+2)-2*a*(a+2)-2*b*(b+2)
      if m>=3 and gap*(5*(b-a)-2)>=4*c*c: break
      weights=[t*(c*c-i*i) for t,i in zip(weights,x)]
      if m<3: continue
      if 2*center<=3*m*weights[(b-a)//2]: continue
      (row if first_row(a,b,m,weights) else sh).append((a,b,m))
pickle.dump((row,sh),open('trip.pkl','wb'))
print(len(row),len(sh))
