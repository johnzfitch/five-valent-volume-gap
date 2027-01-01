# The corner with two zero traces, for all integers m

This note proves `corner_closed` in `Corner.lean` from `exists_bound_states` in `BoundStates.lean`. It replaces the spectral theory
in Lemma 3.1 of `patterns.tex` by energy identities.

## 1. The one-dimensional operator

`H_m = -d²/dx² - (m² - 1/4) sech² x`, `μ = m - 1/2`, `A = d/dx + μ tanh x`, `A* = -d/dx + μ tanh x`. Then
`A* A = H_m + μ²` and `A A* = H_{m-1} + μ²`; the kernel of `A` is spanned by `sech^μ`.

Bound states, by induction: `u^{(m)}_{m-1} = sech^μ / ‖sech^μ‖` and `u^{(m)}_j = A* u^{(m-1)}_j / √(μ² - (j+1/2)²)` for `j < m - 1`. They are
smooth, orthonormal, and `u_j` with its derivatives is `O(sech^{j+1/2} x)`, so `O(sech^{1/2} x)`.

Positivity, by induction, for the class `𝒟` of the smooth `f` for which `f`, `f'`, `f''` are `O(sech^{1/2} x)`. It contains `C_c^∞` and the
`u_j`. The claim is `⟨H_m f, f⟩ + ∑_{j<m} (j+1/2)² ⟨f, u_j⟩² ≥ 0`.
- `m = 0`: `H_0 = -d²/dx² + sech²/4 ≥ 0`.
- Step: subtract the component along `u_{m-1}`; both sides split. So let `∫ f sech^μ = 0`. Put
  `g(x) = -cosh^μ x ∫_{-∞}^x sech^μ f = cosh^μ x ∫_x^∞ sech^μ f`. Then `f = A* g`, and `g` is in `𝒟`: for `x ≥ 0` use the second form,
  for `x ≤ 0` the first. With `b_j = ⟨g, u^{(m-1)}_j⟩` and `μ_j = j + 1/2`:
  `⟨H_m f, f⟩ = ‖H_{m-1} g‖² + μ² ⟨H_{m-1} g, g⟩` and `⟨f, u^{(m)}_j⟩² = (μ² - μ_j²) b_j²`.
  Bessel gives `‖H_{m-1} g‖² ≥ ∑ μ_j⁴ b_j²`, the induction gives `⟨H_{m-1} g, g⟩ ≥ -∑ μ_j² b_j²`, and
  `μ_j⁴ - μ² μ_j² + μ_j² (μ² - μ_j²) = 0`.

## 2. The wave equation

For `s, t > 0` let `y = -log(st)`, `x = log(t/s)`. Then `ds dt = (st/2) dx dy`, `s∂_s = -(∂_y + ∂_x)`, `t∂_t = ∂_x - ∂_y`,
`st F_st = F_yy - F_xx`, and `st W₀ = sech² x / 4` for `W₀ = st/(s²+t²)²`. With `κ = 4m² - 1` and `I h(s,t) = ∫_0^s ∫_0^t h`:
`F = I h` and `h - κ W₀ F = g` is the wave equation `F_yy + H_m F = st g`. The corner is at `y → ∞`.

The weights are `e^{φ(y)}` with `φ` a `C¹` function and `γ₁ ≤ φ' ≤ γ₂`, `0 < γ₁`, `γ₂ < 1/2`. Let `‖k‖_φ² = ∫∫ e^{2φ} k² dx dy`.

**A priori estimate.** For smooth `F` on the plane with support in `{y ≤ y₀, |x| ≤ |y| + C}` and with `F` and its first and second derivatives
bounded, let `k = F_yy + H_m F`. Then `‖F‖_φ ≤ C(m, γ₁) (1/2 - γ₂)⁻¹ ‖k‖_φ`.

*Proof.* Let `a_j(y) = ∫ F u_j dx`, `k_j(y) = ∫ k u_j dx`. Then `a_j'' - μ_j² a_j = k_j`, since `u_j` is smooth and `F(·, y)` has
compact support. Put `b = a_j' + μ_j a_j`, so `b' - μ_j b = k_j`. All of these vanish for `y > y₀` and grow at most like a power of `|y|`
as `y → -∞`, where `e^{2φ}` decays exponentially. Integrating `(e^{2φ} b²)'` and `(e^{2φ} a_j²)'` gives
`μ_j ‖b‖ ≤ ‖k_j‖` and `(μ_j - γ₂) ‖a_j‖ ≤ ‖b‖`, in `L²(e^{2φ} dy)`.
For the rest let `E(y) = ½ (‖F_y‖² + ‖F_x‖² - (m² - 1/4) ∫ sech² F²) - ½ ∑ (a_j'² - μ_j² a_j²)`. By section 1,
`E ≥ ½ (‖F_y‖² - ∑ a_j'²) = ½ ‖F_{+,y}‖²`, where `F_+ = F - ∑ a_j u_j`. And
`E' = ∫ k F_y - ∑ k_j a_j' = ∫ k F_{+,y}`. Integrating `(e^{2φ} E)'` gives
`2 γ₁ ∫ e^{2φ} E ≤ ‖k‖_φ ‖F_{+,y}‖_φ`, so `‖F_{+,y}‖_φ ≤ γ₁⁻¹ ‖k‖_φ`. The one-dimensional Hardy inequality in `y` gives
`‖F_+‖_φ ≤ γ₁⁻¹ ‖F_{+,y}‖_φ`. ∎

**The same for `h`.** On the quadrant let `|h|_φ = ‖st h‖_φ`, so `|h|_φ² = 2 ∫∫ e^{2φ} st h² ds dt`. The operators `h ↦ I h`, `h ↦ s ∂_s I h`,
`h ↦ t ∂_t I h` are bounded from `|·|_φ` to `‖·‖_φ` with constants that depend on `γ₁` only: in the coordinates `log s`, `log t` they are
convolutions, and the weight costs at most `(ab/(st))^{γ₁}` for `a < s`, `b < t`. For smooth `h` with compact support in the open quadrant
`F = I h` is in the class of the a priori estimate: `F = 0` unless `s, t > δ`, and `F`, `s F_s`, `t F_t` and so on are bounded. Since
`h = κ W₀ I h + g`, we get
`|h|_φ ≤ C(m, γ₁) (1/2 - γ₂)⁻¹ |h - κ W₀ I h|_φ`,
first for those `h` and then by density for all `h` with `|h|_φ < ∞`.

## 3. A pair of the domain

Let `F` be the continuous function of `InDomain` and `h = (G - V F)/2`, integrable on boxes, `F = I h`. Near the corner
`V/2 = -κ W₀ + (bounded)`; compare the function `potential_half_bound` in `LocalPot.lean` for `m = 0`. So `h - κ W₀ F = g` is in `L²` of a box
`B = (0, ρ₀)²`, `ρ₀ ≤ 1`. We know `|F| ≤ C r^α`. Take `0 < γ₁ < min(α/2, 1/4)`. Let `ĥ = h 1_B` and `q̂ = ĥ - κ W₀ I ĥ`. On `B` it is `g`; off `B` it is
`-κ W₀ I ĥ`, and `|I ĥ| ≤ ‖h‖_{L¹(B)}`.

- For `φ_R` with `φ_R(0) = 0`, `φ_R' = γ₂` for `y < R` and `γ₁` for `y > R + 1`: `|ĥ|_{φ_R} < ∞`, because
  `h = O(st r^{α-4}) + L²` and `2α - 4γ₁ > 0`.
- `|q̂|_{φ_R}` is bounded by a constant independent of `R` and of `γ₂ ∈ [1/4, 1/2)`, because `e^{φ_R} ≤ e^{γ₂ y}`: on `B` use `g ∈ L²`; off `B` use
  `W₀ = st/r⁴`. (For `γ₂` close to `1/2`; one may start with `γ₂ ≥ 3/8`.)

Let `R → ∞`. With `γ₂ = 1/2 - 1/N`: `∫_B (st)^{2/N} h² ≤ C N²` with `C` independent of `N`.  (*)

**Slices.** Use (*) for one fixed `γ₂` with `1/4 < γ₂ < 1/2`. By Cauchy-Schwarz `|F| ≤ C (st)^{γ₂}` on `B`. Hence
`∫_0^{t} W₀ |F| db = O(s^{2γ₂ - 1})`, which is in `L²(ds)`; so `‖F_s(·, t)‖_{L²(ds)}` is bounded uniformly for `t` in compact subsets of `(0, ρ₀]`, and
`F_t(s, ·)` in the same way. Here `F_s(s,t) = ∫_0^t h(s,b) db` for almost every `s`. So multiplication by a smooth `θ(s) θ(t)` with support in `B`,
equal to one near the corner, preserves the domain: the commutator `2 (θ_s F_t + θ_t F_s + θ_st F)` is in `L²`. This gives
`q = q₁ + q₂`, and `q₂` vanishes near the corner. For `q₂` in `InDomain` see `dprim_cutoff` in `LocalSlice.lean` and `InDomain.sub`.

**`q₁` is in the closed graph.** Let `F₁ = θθF`, and `χ_N = χ(y/N)`, `χ = 1` on `(-∞, 1]` and `0` on `[2, ∞)`. Then `χ_N F₁` has compact support in
the open quadrant, and its mixed derivative is in `L²`. So `(χ_N F₁, ℒ(χ_N F₁))` is in the closed graph (approximate by convolution, or see
`ae_eq_zero_of_products` in `LocalDense.lean` for a way without convolution). The commutator `2 (χ_{N,s} F_{1,t} + χ_{N,t} F_{1,s} + χ_{N,st} F₁)` has
`L²(ds dt)` norm at most `C N⁻¹ ‖e^{y/2} s F_{1,s}‖ + C N⁻¹ ‖e^{y/2} t F_{1,t}‖ + C N⁻² ‖e^{y/2} F₁‖` over `N ≤ y ≤ 2N`. There
`e^{y/2} ≤ e² e^{γ₂ y}` with `γ₂ = 1/2 - 1/N`. By (*) and the bounds of section 2 this is bounded, uniformly in `N`. The first
components converge in `L²`. A closed subspace is weakly closed, so a bounded sequence of its elements with convergent first components and
second components that converge weakly (test on compact subsets) has its limit in the subspace: `(F₁, ℒF₁)` is in the closed graph. Compare
`good_density` in `Tail.lean` and `weak_sub` in `CompactAbs.lean`. ∎

The bound is of the order of the gain and not smaller because `F ~ e^{-y/2} u₀(x)` is the critical homogeneous solution `st/r`.
