# The free corner, n = h + 1/2

This note proves `corner_free` in `FreeCorner.lean`. It follows Lemma 4.1 and "Localising in the right order" of `patterns.tex`.

Put `y = π - t` and `W₀ = sy/(s²+y²)²`, `κ = 4n² - 1 = 4h(h+1)`. Near the corner `V/2 = κ W₀ + (bounded)` in the variables `(s, y)`, and
`F_st = -F_sy`. So `F_st = (G - V F)/2` becomes `F_sy = κ W₀ F + (bounded) F - G/2`.

**The kernel.** `Q(z) = ∑_k (-1)^k C(h,k) C(h+k,k) z^k`. Its coefficients satisfy `(k+1)² c_{k+1} = (k(k+1) - h(h+1)) c_k`, which is
`z(1-z) Q'' + (1-2z) Q' + h(h+1) Q = 0`, and `Q(0) = 1`. With `z = (s²-a²)(b²-y²)/((s²+y²)(a²+b²))`, `0 < a < s`, `y < b`, one has `0 ≤ z ≤ 1` and
`∂_s ∂_y Q(z) = κ W₀(s,y) Q(z)`, because `z_s z_y = -4sy z(1-z)/(s²+y²)²` and `z_sy = -4sy (1-2z)/(s²+y²)²`. Also `z = 0` for `a = s` and for `b = y`.

**Localisation in y.** `F` vanishes near `(0,0)`, so `h = F_st` is in `L²` of `(0,S) × (0, π-ε)` for each `ε > 0`, and `F_s = ∫_0^t h(s, ·)` is in `L²` there.
Let `θ(y)` be smooth, one near `y = 0` and zero for `y ≥ Y₀`, `Y₀ < π`. Then `F₁ = θF` satisfies `F₁,sy = κ W₀ F₁ + f` with
`f = θ(…) + θ' F_s ∈ L²((0,S) × (0,Y₀))`, `F₁ = 0` for `s = 0` and for `y ≥ Y₀`, and `F₁` is bounded.

**The formula.** `F₁(s,y) = -∫_0^s ∫_y^{Y₀} Q(z) f(a,b) db da`.
The right side `F₂` satisfies the same integral equation: expand `Q(z)` as a finite sum of products `p_k(s,y) q_k(a,b)`, or use Fubini and the two
characteristic values. The difference `D = F₁ - F₂` is bounded and satisfies `D(s,y) = -∫_0^s ∫_y^{Y₀} κ W₀ D`. On `y ≥ ε` the coefficient is bounded, so
iteration gives `D = 0` there, and `ε` is arbitrary.

**Estimates.** `|F₁| ≤ C ‖f‖₂`. For the derivative,
`F₁,y(s,y) = ∫_0^s f(a,y) da - ∫_0^s ∫_y^{Y₀} Q'(z) z_y f db da`, and `|z_y| ≤ 2y/(s²+y²) + 2y/(a²+b²)`. The first term has `L²(dy)` norm at most `√s ‖f‖₂`. In the
second use Cauchy-Schwarz in `(a,b)`; the squared kernel integrals are at most `π Y₀` and `π Y₀/3`. So `sup_s ‖F₁,y(s,·)‖₂ ≤ C ‖f‖₂`.

**Approximation.** Let `f_j → f` in `L²` be smooth with compact support in `(0,S) × (0,Y₀)`. The functions `F_j = -∫∫ Q(z) f_j` are smooth on the closed strip: with the
expansion of `Q(z)` they are finite sums of `p_k(s,y)` times the double primitive of `q_k f_j`; the `p_k` are smooth away from the corner, and `F_j = 0` for small
`s` and for `y` near `Y₀`. Let `χ(s)` be a smooth cutoff, one for `s ≤ S/3` and zero for `s ≥ S/2`. Then `χF_j` (extended by zero) is in `IsCore False`, and
`ℒ(χF_j) → ℒ(χF₁)` in `L²`, since the commutator is `2χ' F_{j,t}`, and since `V F_j - V F₁` is controlled through the equation `F_sy = κ W₀ F + f` and the bounded
part of `V`. So `q₁ = (χF₁, ℒ(χF₁))` is in the closed graph. The rest `q₂ = q - q₁` vanishes near both corners: near `(0, π)` because `χθ = 1` there, near `(0,0)`
because `F` does. It is in `InDomain` by the product rule.
