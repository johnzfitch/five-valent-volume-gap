"""Typeset the two phase predictions against L for hearing/plot.tex."""
from pathlib import Path
from runpy import run_path
record = run_path(str(Path(__file__).with_name("levels.py")))["record"]
ds = (1.5, .5, 1.5)
def x(L):
    return 34+26*(L-8)
def y(a):
    return 21+172*(a-3.25)
def curve(L, r):
    _,_,a,b = record(r,1,L,ds)
    return y((a+b)*L)
out = [r"\setlength{\unitlength}{1pt}",
       r"\begin{picture}(414,186)",r"\sffamily\small",
       r"\color{deep}\put(33,174){\makebox(0,0)[l]{$L\sigma$}}"]
for i in range(33,42,2):
    v = y(i/10)
    out += [fr"\put(26,{v:.2f}){{\makebox(0,0)[r]{{{i/10:.1f}}}}}",
            fr"{{\color{{deep!17}}\put(34,{v:.2f}){{\line(1,0){{312}}}}}}"]
for L in range(8,21,2):
    out.append(fr"\put({x(L)},8){{\makebox(0,0){{{L}}}}}")
out.append(r"\put(360,8){\makebox(0,0)[l]{$L$}}")
for r,color in [(.5,"lagoon"),(1.5,"rust")]:
    out.append(fr"\color{{{color}}}\linethickness{{1.35pt}}")
    for i in range(24):
        a,b,c=8+i/2,8+i/2+.25,8+i/2+.5
        u,w = curve(a,r),curve(c,r)
        v = 2*curve(b,r)-(u+w)/2
        out.append(fr"\qbezier({x(a)},{u:.3f})({x(b)},{v:.3f})({x(c)},{w:.3f})")
    out.append(fr"\put(355,{curve(20,r):.2f}){{\makebox(0,0)[l]{{$r={int(2*r)}/2$}}}}")
L0 = 11.35253539877367
s0 = .3219267833970523
u,w = x(L0), y(L0*s0)
out += [r"\color{deep}",
        fr"\put({u:.2f},{w:.2f}){{\circle*{{6}}}}",
        fr"\put({u:.2f},{w+6:.2f}){{\line(0,1){{34}}}}",
        fr"\put({u:.2f},{w+51:.2f}){{\makebox(0,0){{$L_* = 11.352535\ldots$}}}}",
        r"\end{picture}"]
print("\n".join(out))
