# Plan for Theorem 1.1 of `ends.tex`

Notation: `ρ = c²`, `L = log (1/ρ)`, `U = ρ cosh s`, `n = dn/2`, `V = V₀ + W` with `W = (sinh s sin t / 2)(λρ + ρ² cosh s cos t)`,
`H F = 2 F_{st} + V₀ F`, `ℒ F = H F + W F`, `b = 3 log L`, `T = L - b`. Frequencies are doubled: `R = 2r`.
The theorem of `modes.tex` (paper 9) is the case `m = 0`, `dn = 1`.

The statements are in `Main.lean` (`form_limit`, `nullity`, `low_levels`) and `Parts.lean` (the two ends). The proof differs from the paper in
three places: the limit on the long rectangle needs only pointwise convergence and dominated convergence (`Lower*`), so no compactness of the modes in norm is needed; the mass at the right end follows from the
compactness at `c = 1`, which `HalfStrip/Levels.lean` proves; and the right traces are excluded by duality for both parities of `λ`.

## 1. The left end (`left_estimate`, `left_exists`, `left_unique`)

* **Estimate.** `(s, t)` sees only the box `(0, s) × (0, t)`. On a small square at `(0, 0)` replace `H F` by zero outside the square and use the
  estimate for the pure corner potential, with the remainder as a perturbation: in `τ = log √(st)`, `x = log √(t/s)` the equation is
  `F_ττ - F_xx - (m² - 1/4) sech² x F = f`; the part orthogonal to the `m` bound states has a positive energy, and each bound state gives one
  number `a_j`. So `F = F' + ∑_{j<m} a_j P_j` on the square, where the slices of `F'_t` are controlled by `‖H F‖`. On rectangles away from the
  corners `V₀` is bounded and the Volterra series converges. At the corner `(0, π)`: for a free wall the operator with the kernel `Q` of
  `HalfStrip/FreeCorner*.lean`; for a zero wall use the first corner again, from the wall `t = π`, with `n` in place of `m`. In the end the slices
  of `F_t` for `s ≤ 2` are bounded by `‖H F‖` and by finitely many numbers. These numbers belong to linearly independent functions on
  `1 < s < 2` (on each half of the strip), so `‖F‖_{1<s<2}` and `‖H F‖` control them. Beyond `s = 2` use `|V₀| ≤ C e^{-s}` and Gronwall.
* **Existence.** With `α = -log tanh(s/2)`, `β = log tan(t/2)`, `x = α + β`, `y = α - β` the equation is
  `(H_m^x - H_n^y) P = 0`, `H_d = -∂² - (d² - 1/4) sech²`. For `κ = j + 1/2`, `j < m`, start with `sech^κ x` and raise by
  `u_d = (-∂ + (d - 1/2) tanh) u_{d-1}` from `j + 1` to `m`; for integral `n` the same for `v_n(y)`; for half-odd `n` start with `e^{-κy}` at
  `d = 1/2`. At `α = 0` the product is a combination of the sines of `𝒜`; the `m` traces are independent. Tested for `m ≤ 3`, `dn ≤ 7`.
* **Uniqueness.** The `m` numbers of the first corner determine a solution: if they vanish the solution vanishes near the corner, then for
  `t < π` by the Volterra equation on rectangles, then everywhere by continuity.

## 2. The right end (`right_exists`, `right_dual`, `right_mass`)

The first two are proved in `FreeEnd/RightWave*.lean`. Every solution is `Re ∫_a^b G(U,t,x) dx` with smooth `G` over a fixed interval; the equation applied to `G`
is a derivative in `x`, whose primitive has equal values at both ends. The papers use half integrals for odd `λ` (paper 9) and an integral
over a chord of the disk for even `λ` (paper 12).
* **Sines, one formula for both parities.** Take `λ = 2 - 2κ` and
  `A_j = ∫_{-t}^{t} e^{-U(e^{iθ} - cos t)/2} e^{i(κ+j)θ} (cos θ - cos t)^j dθ`. At `U = 0` it is `sin((κ+2j)t)` with a nonzero coefficient plus lower frequencies.
  It decays because `cos θ - cos t ≥ 2((t-|θ|)/π)²`. For even `λ ≤ 0` it is zero at `t = π` by Cauchy's theorem; even `λ > 0` follows by `t → π - t`.
* **Dual, odd `λ`.** Reflect the solution for `-λ`: the complement of `ℬ(λ)` lies in `ℬ(-λ)`.
* **Dual, even `λ = 2D ≥ 0`,** `v = -cos t`; negative `λ` follows by reflection.
  - `Im[(v+ih)^D e^{-iUh/2}]/h`, `h = √(Q-v²)`, integrated over `2 < Q < K`, gives the powers `v^p` with `p < D`, `p ≢ D` mod 2.
  - `∫ (v - ih sin φ)^D e^{iUh sin φ/2} (h cos φ)^{2N} dφ` over `|φ| < π/2`, `h = √(K-v²)`, `N ≥ 1`, gives all `v^p` with `p ≡ D` mod 2.
  - The coefficients of each power of `K` have one sign, and varying `K` separates the powers of `v`.
* **Mass.** Let `ℒ'` be the operator for `c = 1` without `V₀` on `s ≥ s₁ > 0`. `V₀` is bounded there, so the compactness of the domain for `c = 1`
  gives compactness for functions with support in `s ≥ s₁`, and a function of the kernel with this support is zero (Volterra). Hence
  `‖f‖ ≤ C ‖ℒ' f‖`. The substitution `U = cosh s'` carries `f = χ(U) F` from any small `c` to `c = 1`; for `U ≥ 5` the weights `√(U² - ρ²)` and
  `√(U² - 1)` are comparable and `|V₀| ≤ C ρ / U`, which is absorbed.

## 3. The limit of the min-max values (`form_limit`)

**Lower bound.** Let `W_k` be spaces of dimension `i + 1` in the span of the test functions with `‖ℒ F‖ ≤ (x/L) ‖F‖`, `x < formLevel i`, `c_k → 0`.
Take an orthogonal basis with `‖F‖ = √L`.
1. On `s ≤ T`, `|W| ≤ C L^{-3}`, so `‖H F‖_{s ≤ T} ≤ C/√L`.
2. `‖F‖_{1<s<2}` is bounded. Otherwise divide by it; by `left_estimate` a subsequence converges locally uniformly to a solution `P` of
   `IsLeft` with norm one on `1 < s < 2`. By `left_unique` it has a limit at infinity. If this is not zero, the mass on `s ≤ T` is of the order `T`
   after the division, against `‖F‖ = √L`; if it is zero, Gronwall from infinity gives `P = 0` for `s ≥ 1`, against the norm one.
3. So the slices of `F_t` are bounded for `s ≤ T`, and by `|V| ≤ C (e^{-s} + e^{s-L} + e^{2s-2L})` and Gronwall for `s ≤ L + 4`. With
   `right_mass` the squared mass outside `b < s < T` is `O(1 + b)`.
4. `u(x, t) = F(b + (T - b) x, t)` satisfies `|u(x,t) - u(x',t')| ≤ C (√|x-x'| + √|t-t'|) + o(1)`: Arzelà-Ascoli gives a uniform limit.
5. At `x = 0` the limit has only frequencies of `𝒜` (locally uniform limit of `F`, `left_unique`). At `x = 1` it has only frequencies of `ℬ`:
   for `R ∉ ℬ` take `A` of `right_dual`; Green on `s ≥ T` gives `2 ⟨F_t(T), A(T)⟩ = ⟨F, V₀ A⟩ - ⟨ℒ F, A⟩ = o(1)`.
6. For a record `q` with the scalar mode `φ_q(x) sin rt` test `ℒ F` with `φ_q'` normalized times `cos rt` on `b < s < T`. Bessel's inequality and the
   completeness of the scalar bases on `(0, 1)` give the lower bound by a dimension count.

**Upper bound.** For a record take `φ_q((s - b)/(T - b)) sin rt` on the rectangle. At an end with the value zero extend by zero; otherwise extend with
`P` of `left_exists` or `A` of `right_exists`, with a smooth interpolation over a unit interval. The function lies in the domain by
`InDomain.mem_stripGraph` (`HalfStrip/Domain.lean`). The two extensions have the squared mass `O(1 + b)` and images of norm `O(e^{-b} + e^{b-L})`.

## 4. The nullity and the positive list

* One permitted pairing has `𝒜 ⊆ ℬ` (half-odd `J`: pair the two smaller spins of the like residue; integral `J`, one residue: the middle two) or
  disjoint lists (integral `J`, two residues). There the grids have the nullity `m` or `0` by the free first row (`UniformGap/FreeRow.lean`), and
  `HalfStrip/Levels.lean` carries this to the strip.
* For every other pairing the positive list is the same (`FixedDifferences.pairing_independent`), so `form_limit` for both pairings gives the nullity.
* `low_levels` follows by deleting the zeros. The nullity `|𝒜 ∩ ℬ|` was tested on 284 grids.
