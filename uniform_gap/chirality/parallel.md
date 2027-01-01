# Can one move away from resonance one line at a time?

The witness programs are in [`witness/`](witness). The other working notes mentioned below are not published.

A record of a failed shortcut in [Section 8](../archive/chirality.pdf). The three examples below test particular polynomial extensions. The question of finding a good extension remains open. The [proof for the finite range](shells.py) uses a different test.

## Why expect contraction?

In the notation of Section 6, write $e_h$ for the part of a spectral vector on $u-v=h$. The full inverse of $Z$ multiplies $e_h$ by $1/(2h)$ away from $h=0$. Suppose that, for one of the two triangular exterior regions, we can extend data $e_0$ to an exterior vector satisfying
\[
 \frac{\|e_h\|^2+\|e_{-h}\|^2}{2}\le m\|e_0\|^2\qquad(h\ge1).
\]
This would suffice for the sharp chirality bound if available on both regions.

To see why, take a source $s$ perpendicular to the source kernel of $Z_{PS}$ in the ordinary Euclidean metric. Extend it by zero. The diagonal part $s_0$ lies in the sum of the diagonal ranges of the two exterior regions. Indeed a source-coloured diagonal vector perpendicular to both ranges is a full kernel vector supported on the retained source. The ranges are orthogonal as in the proof of Lemma 6.2.

An extra cancellation persists on lines $|h|\le C-A$. The opposite exterior regions are orthogonal on each such line. The proof by alternating sums is unchanged, with $w(v+h)$ in place of $w(v)$. Extra terms with $B<|v+h|\le C$ vanish at the integer-spaced roots of $w$. The degree in the alternating sum is at most $2A-2$ as before. On more distant lines the squared cost of adding two vectors is at most twice the sum of their squared costs.

Extend the two parts of $s_0$ and add the extensions to get $e$. With $\tau=4/(5m)$, the proposed estimate gives
\[
 \sum_{h\ne0}\frac{\|e_h\|^2}{4h^2-\tau}
 \le m\|s_0\|^2\left(1+\frac1{2(C-A)+1}\right)
 \le\frac65m\|s_0\|^2 .
\]
Here $\sum_{h\ge1}2/(4h^2-1)=1$ by telescoping. Since $s$ is orthogonal to $e$, Cauchy–Schwarz gives
\[
 \|s_0\|^4\le\frac65 m\|s_0\|^2\sum_{h\ne0}(4h^2-\tau)\|s_h\|^2 .
\]
Consequently $\|Zs\|^2\ge\tau\|s\|^2$, including the case $s_0=0$. Multiplying by the diagonal factors gives a squared singular-value bound of $2m\tau=8/5$. For this last step use the minimum squared weights on both colours, whose product is at least $2m$, and the singular-value inequality for multiplying a matrix on either side by an invertible matrix.

## First failure, with a qualification

At $(A,B,C)=(3,4,5)$ start with $1-2v+v^2-63/47$ on the diagonal. The constant, linear and centred quadratic are the first three monic orthogonal polynomials for the diagonal measure. Apply one step of the earlier transfer, moving $1-x^2/25$ from the vertical to the horizontal measure. Its three extensions are
\[
 1,\quad (9u+101v)/110,\quad (25u^2+275uv+1768v^2-2772)/2068.
\]
For the stated linear combination the squared norm on the first positive line is $876117267/863203880$ times the norm squared on the diagonal, greater than one. The average of the two opposite lines gives $806310987/863203880$, less than one. [The rational check](parallel.py) derives all 63 entries from the transfer and sums the three lines. The example mixes parities. It refutes an unrestricted single-line contraction for that map. Physical data for a single corner have fixed parity, so this first example leaves the relevant question intact.

## Second failure, with the right parity

A different construction extends the diagonal by using powers of the spinor polynomial
\[
 C(1+x)(1-y)-m(1-x)(1+y).
\]
Its degree-$k$ member uses the remaining factors $(1+x)^{2B-k}(1+y)^{2A-k}$. Extract the coefficient at $x^{B+u}y^{A-v}$ and divide by $\binom{2B}{B+u}\binom{2A}{A-v}$. Binomial symmetry makes this a polynomial of total degree $k$ and parity $k$. On the diagonal the leading terms all have the same sign, so the extension for a specified polynomial is unique in this basis.

Two exact witnesses rule out bounds for this map.

* At $(A,B,C,M)=(12,13,19,11)$, even degrees through 16 are admissible. The [first witness](witness/witness.py) has a squared norm ratio above $1.0001$ for $h=1$. Reflection gives exactly the same value on $h=-1$.
* At $(25,26,31,19)$, even degrees through 38 are admissible. The [second witness](witness/witness-relaxed.py) has a ratio above $m=5$ at $h=\pm6$. This defeats even the looser factor sufficient above.

The scripts use direct polynomial products and a second coefficient calculation. They eliminate the Gram matrices over the rationals, then test the resulting vector in the original forms. Run both from their own directory with Python and assertions enabled. The failures leave room for the inverse-square weighted sum itself, and for a different choice of extension in the same space.

## A different open route

The weighted transfer calculation studies the exact energy in Lemma 6.2. Its local identity (7) propagates a nonconstant weight using the two channels of a single factor transfer. It gives a sufficient set of three scalar tests, with the first three substitutions treated separately. Those tests remain conditional. No step of the paper relies on them.
