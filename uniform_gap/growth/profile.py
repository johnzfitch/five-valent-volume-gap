"""Draw the two finite-grid comparisons in the reader guide, using finite.txt."""
from math import log2
from pathlib import Path

root=Path(__file__).parent
full=(root/"finite.txt").read_text(encoding="utf-8")
one,two=full.split("Nearby ratios.")
data=[list(map(float,s.split())) for s in one.split("defect\n")[-1].strip().splitlines()]
profile=[list(map(float,s.split())) for s in two.split("defect\n")[-1].strip().splitlines()]
assert len(data)==11 and len(profile)==26
ink,sub,teal,orange="#123942","#47616a","#00796e","#ac491c"
rows=['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="460" viewBox="0 0 1080 460">',
      '<title>Two comparisons on the finite half-step family</title>',
      '<rect width="1080" height="460" rx="14" fill="#f7f9f6"/>',
      '<g font-family="Segoe UI, Helvetica, Arial, sans-serif">']
def label(x,y,s,anchor="start",c=ink,fs=15,weight=400):
    rows.append(f'<text x="{x}" y="{y}" font-size="{fs}" fill="{c}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')
def line(x1,y1,x2,y2,c="#cfdad9"):
    rows.append(f'<path d="M{x1} {y1} L{x2} {y2}" stroke="{c}" fill="none"/>')
def points(ps,c):
    rows.append('<polyline points="'+' '.join(f'{x:.2f},{y:.2f}' for x,y,_ in ps)+
                f'" fill="none" stroke="{c}" stroke-width="2.5"/>')
    for x,y,s in ps:
        rows.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4" fill="{c}" stroke="#fff"><title>{s}</title></circle>')
label(35,37,"The half-step family on finite grids",fs=24,weight=650)
label(1046,36,"K = J + ½      a = 2j + 1",anchor="end",c=sub,fs=16)
line(35,55,1046,55)
label(35,87,"How the normalisation changes the drift",fs=18,weight=600)
label(570,87,"How the ratio varies at K = 48",fs=18,weight=600)
label(35,112,"K² = 2a",c=sub)
label(570,112,"q / (K √(a/2))",c=sub)
label(295,112,"q / (J √j)",c=orange,fs=16,weight=600)
label(429,112,"q / a",c=teal,fs=16,weight=600)
X=lambda k:85+410*log2(k/6)/4
Y=lambda y:354-212*(y-3.04)/.38
for i in (3.05,3.15,3.25,3.35):
    line(85,Y(i),495,Y(i))
    label(75,Y(i)+5,f"{i:.2f}","end",sub,14)
for k in (6,12,24,48,96):
    label(X(k),381,str(k),"middle",sub)
for i,c in ((3,orange),(4,teal)):
    points([(X(row[1]+.5),Y(row[i]),f"K = {row[1]+.5:g}, ratio {row[i]:.7f}") for row in data],c)
label(290,405,"K, logarithmic scale","middle")
X=lambda x:625+410*(x-1)/3
Y=lambda y:354-212*(y-3.05)/.12
for i in (3.05,3.08,3.11,3.14,3.17):
    line(625,Y(i),1035,Y(i))
    label(615,Y(i)+5,f"{i:.2f}","end",sub,14)
for s in (1,1.5,2,2.5,3,3.5,4):
    label(X(s),381,str(s),"middle",sub)
points([(X(x),Y(y),f"a = {a:g}, ratio {y:.7f}") for k,a,x,y,_ in profile if k==48],teal)
label(830,405,"K² / a","middle")
label(35,441,"Finite-matrix estimates. Lines join sampled values. Hover over a point in the SVG for its numerical value.",c=sub,fs=14)
rows.append("</g></svg>")
(root/"profile.svg").write_text("\n".join(rows)+"\n",encoding="utf-8")
