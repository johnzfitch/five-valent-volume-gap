"""Data of Figure 1: the eigenvalues of A(s) for A = B = C = 2, kappa = 0. Writes the curves as TikZ coordinates."""
import numpy as np
exec(open(__file__.replace("figure.py", "moves.py")).read().split("worst = axes = 0")[0].split("# 1. one level")[0])
src = open(__file__.replace("figure.py", "moves.py")).read(); i = src.index("def between"); exec(src[i:src.index("worst = axes = 0")])
from math import sqrt
root = 4.7197
S = np.unique(np.concatenate([np.linspace(4.02, 8, 80), 4+np.linspace(0, 1, 9)**2*.1, root+np.sign(np.linspace(-1, 1, 41))*np.linspace(-1, 1, 41)**2*.12])); Q = []
for s in S:
    H, site = between(2, 2, 2, 0, s+1e-9); o = [i for (l, g), i in site.items() if round(l+g) % 2]; e = [i for (l, g), i in site.items() if round(l+g) % 2 == 0]
    M = H[np.ix_(o, e)]@H[np.ix_(e, o)]; Q.append(np.sort(np.linalg.eigvals(M).real))
Q = np.array(Q); y = np.sign(Q)*np.sqrt(abs(Q))
for j in range(8):
    print("% curve", j+1, "from", round(y[0, j], 2), "to", round(y[-1, j], 2))
    print("\\addplot[draw=esPlotInk,line width=.7pt] coordinates {"+" ".join("(%.3f,%.2f)" % (a, b) for a, b in zip(S, y[:, j]) if b <= 215)+"};")
