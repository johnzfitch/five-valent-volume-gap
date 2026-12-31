"""The block of 4T/(2B+1) between the two colours of the grid of pair spins.

All input spins and offsets are doubled integers. Used by measure.py.
"""
import numpy as np
from scipy import sparse as sp


def block(J2, b2, offsets):
    """Rectangular 4T / (2B+1), computed directly from the grid links."""
    s, t, v, w = [b2 + k for k in offsets]
    J = J2/2
    a, b = (s+t+2)/2, (v+w+2)/2
    m, n = abs(s-t)/2, abs(v-w)/2
    assert sorted(offsets)[1] == 0 and (s+t+v+w+J2)%2 == 0
    assert m%1 == 0 and (n-J)%1 == 0 and (J%1 or m<=n)
    l = np.arange(m,a)[:,None]
    d = (np.arange(J2+1)-J)[None,:]
    c = l-d
    use = (c >= n) & (c < b) & (l+c >= J)
    ids = np.full(use.shape,-1,dtype=int)
    side = (np.arange(J2+1)%2)[None,:]
    shape = []
    for color in range(2):
        sel = use & (side==color)
        shape.append(sel.sum())
        ids[sel] = np.arange(shape[-1])
    i,h = np.where(use & (side == 0))
    row, col, data = [], [], []
    for di,dh in [(1,1),(-1,-1),(0,-1),(0,1)]:
        ii,hh = i+di,h+dh
        mask = (ii>=0)&(ii<len(l))&(hh>=0)&(hh<=J2)
        at = np.flatnonzero(mask)
        at = at[ids[ii[at],hh[at]]>=0]
        row.append(ids[i[at],h[at]])
        col.append(ids[ii[at],hh[at]])
        L = l[i[at],0] + max(0,di)
        C = c[i[at],h[at]] + max(0,di-dh)
        x, m0, a0, d0 = (L,m,a,L-C) if di else (C,n,b,C-L)
        Z = (a0*a0-x*x)*(x*x-m0*m0)/(4*x*x-1)
        G = (L+C-J)*(L+C+J+1)*(J+d0)*(J-d0+1)
        data.append(np.sqrt(G*Z)/(b2+1))
    return sp.csr_matrix((np.concatenate(data),
                         (np.concatenate(row),np.concatenate(col))),
                         shape=tuple(shape))
