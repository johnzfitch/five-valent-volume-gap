"""Optional numerical search for the two disk witnesses.

Writes new dyadic integers in build/. The saved inputs next to disk.py
are left alone. Rounding may vary slightly with numerical libraries.
The verifier uses only the selected integers, never the linear solves.
"""
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from scipy.linalg import solve


def coefficients(limit):
    return np.cumprod(np.r_[1., 1+.5/np.arange(1, limit+1)])


def upper(H):
    """Optimize on the triangle i+l <= H, keeping the reference tail."""
    d = coefficients(H)
    X = np.zeros((H+1, H+1))
    X[0, 0] = 1
    for h in range(1, H+1):
        X[h, 0] = 4.5/(h+.5)
        X[0, h] = -.8/h**2
        if h > 1:
            i = np.arange(1, h)
            U = -18*(i*i+3*i-1)/((2*i+1)*(2*i+5))
            V = (3*i**3+6*i*i-10*i+4)/(2*i+1)
            X[i, h-i] = 2*(U/h**2+V*(2*h-1)/((h-1)*h)**2)
    gram = np.zeros_like(X)
    unshifted = np.zeros_like(X)
    target = np.zeros(H+1)
    for i in range(H+1):
        row = d[:i+1]*d[i::-1]/(2*(i+1)*(i+2))
        target += np.convolve(row, X[i, :H+1-i])
        # Increasing the triangular cutoff by one adds the unshifted
        # rows through that cutoff to a copy of the old Gram shifted by one.
        unshifted[:i+1, :i+1] += (2*i+3)*np.outer(row, row)
        gram[1:i+1, 1:i+1] = gram[:i, :i]+unshifted[1:i+1, 1:i+1]
        gram[0, :i+1] = unshifted[0, :i+1]
        gram[:i+1, 0] = unshifted[:i+1, 0]
    return solve(gram, target, assume_a="pos")


def lower(b, I):
    """Optimize the dual through order b, initially ignoring i > I."""
    d = coefficients(I)
    i = np.arange(I+1)
    rows = np.zeros((I+1, b+1))
    for j in range(b+1):
        u = i[j:]
        rows[j:, j] = d[j]*d[:I+1-j]/(2*(u+1)*(u+2))
    gram = rows.T@(rows*(2*i[:, None]+3))
    # Include all shifts by cumulative summation along each diagonal.
    for j in range(1, b+1):
        gram[j, j:] += gram[j-1, j-1:b]
        gram[j+1:, j] += gram[j:b, j-1]
    return solve(gram, np.ones(b+1), assume_a="pos")


if __name__ == "__main__":
    out = Path(__file__).with_name("build")
    out.mkdir(exist_ok=True)
    for name, t in [("lower", lower(192, 8192)), ("upper", upper(1280))]:
        values = [str(round(v*2**48)) for v in t]
        dest = out/(name+".txt")
        dest.write_text("".join(s+"\n" for s in values), encoding="ascii")
        print(dest.name, len(t), "integers")
