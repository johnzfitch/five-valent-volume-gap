# The density of the test functions at infinity

For papers 8 and 11. A pair `(F, G)` of the domain (`InDomain`) that vanishes for `s < s₁`, `s₁ > 0`, is a graph limit of test functions.

## Variables

`U = c cosh s`, `v = -c cos t`, `w = √(c² - v²) = c sin t`, `f(U, v) = F(s, t)`. Then `ds = dU / √(U² - c²)`, `dt = dv / w` and

    ℒ F = (c² sinh s sin t / 2) (Z f) + W F,      Z = 4 ∂_U ∂_v - U v + λ,
    W = (sinh s sin t / 2) ((1 - 4m²)/(cosh s - cos t)² + (4n² - 1)/(cosh s + cos t)²),

where `W` is bounded for `s ≥ s₁`, so it can be moved to the other side: replace `(m, n)` by `(1/2, 1/2)` and `G` by `G - W F`.
Write `G - W F = (c² sinh s sin t / 2) k`; then `Z f = k`.

## Step 1. Bounded bands

`h = F_{st} = (G - V F)/2` is square integrable on bounded bands. Approximate it by smooth functions with compact support in the open strip; if the
wall `t = π` is closed, subtract `β(t) ∫ h dt`, `∫ β = 1`, which keeps `∫₀^π h dt = 0`. The double primitives times a cutoff in `s` are test
functions, and they converge with their images, since `V` is bounded on the band.

## Step 2. Cut at large s

`χ_R(s) = 1` for `s ≤ R` and `0` for `s ≥ R + 1`. Then `ℒ(χ_R F) = χ_R G + 2 χ_R' F_t`. If `∫_{R ≤ s ≤ R+1} F_t²` stays bounded along a sequence
`R → ∞`, the pairs `(χ_R F, ℒ(χ_R F))` are bounded and converge weakly to `(F, G)`. The closed graph is weakly closed.

## Step 3. Both walls closed

Let `φ ≥ 0` be smooth and radial on the plane, with support in the disk of radius `ε` and integral `1`, and

    Φ(U, x) = ∫ φ(√(p² + x²)) cos(p U / 2) dp,      (T f)(U, v) = ∫ Φ(U, v - v') f(U, v') dv'.

(a) `4 Φ_{Ux} = U x Φ`: integrate by parts in `p`. Hence `Z T f = T Z f` for `f` that vanishes at `v = ± c`: the operator acts at fixed `U`, all
derivatives of the kernel in `v'` go to `f`, and the boundary term `4 Φ(U, v ∓ c) f_U(U, ± c)` is zero. So `f`, extended by zero, solves the
equation on the whole plane.
(b) `|Φ(U, x)| ≤ Φ(0, x)`, `∫ Φ(0, x) dx = 1`, and `∫ Φ(U, x) dx → 1` for `ε → 0` at fixed `U`.
(c) The approximants must vanish near both walls, so the smoothing is combined with a dilation: for `0 < r < 1`, `ε = (1 - r) c / 2`,

    (S f)(U, v) = r ∫ Φ(U, v - r v') f(r U, v') dv',

with `f(r U, ·) = 0` for `r U < c`. `(U, v) ↦ (r U, v / r)` commutes with `Z`, so `Z S f = S Z f`, and `S f = 0` for `|v| ≥ r c + ε`.
(d) `S` is bounded uniformly in `r`, by Schur's test at fixed `U`. On the inputs, in `L²(dt)`, the kernel is `r Φ(U, v - r v') w(v')`; on the outputs `w k`
it is `r Φ(U, v - r v') w(v)`, the transposed form. The integrals are at most `1` and `r w(v) ∫ Φ(0, v - r v') dv' / w(v') ≤ C`: `v` is within `ε` of
`r v'`, so `w(v)` is at most a constant times `√ε` or `w(v')`. The change `U → r U` costs a constant, because `U ≥ c cosh s₁ > c` on the support.
The dilation alone is NOT bounded on the outputs (`w(v) / w(v / r)` is unbounded at `|v| = r c`): never estimate the two maps separately.
(e) `(S f)_v = r ∫ Φ_x(U, v - r v') f(r U, v') dv'` with `|Φ_x| ≤ C_ε`, so `S f` satisfies the condition of Step 2.
(f) For `r → 1` the pairs are bounded in the closed graph, and the functions converge pointwise. So a subsequence converges weakly, to a pair `(F, G')`
of the closed graph. `(F, G)` and `(F, G')` are both in the domain, and the output is determined by the function: `G' = G`.

The parity of `λ` plays no role.

## The free wall

For half-odd common spin `f(U, c)` is not zero, and `T` produces the boundary term. `FREETAIL.md` treats this case.

## Remarks from the formalization

The proof in `Tail*.lean` is shorter in some places. Steps 1 and 2 are one step: for a fixed cutoff the map from the mixed derivative to the pair is bounded on `L²`, and products
are dense. The commutation in Step 3 is checked for smooth products only, and (e) is not needed. Two bounds in (d) need a reason that is not given above. On the inputs, `sin t' ≤ sin t / r`
on the support of the kernel, because the shift is at most `ε = c (1 - r) / 2`. On the outputs, `sin t ≤ sin t' + 3 √(ε/c)`, and the set where `|cos t' - y| ≤ η` has measure at most `π √η`.
The change of `U` on the outputs costs the factor `sinh s / sinh σ ≤ 2 (1 + 1 / sinh(s₁/2))`, `cosh σ = r cosh s`. So the constant grows as `s₁ → 0`.
