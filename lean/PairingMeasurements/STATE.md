# The state in the sectors: plan for `order_one` and what follows

Input: one wave (`TwoReflections.Count.fixed_wave`), in one pairing of a good order. Everything else comes from the operators.

1. **The good order.** The four cyclic orders of `2,3,4,5` have the same `T` and the same `Q`. Exchanging two neighbours replaces `ψ` by `S ψ`, `S = (-1)^l` for that pair.
   So `ψ`, `S₂₃ ψ`, `S₃₄ ψ` are eigenvectors for the three undirected cyclic orders, and `D₀, D₁, D₂` are the operator `D₀` of these orders. All these signs commute with the sectors.
2. **From the grid to the sectors.** `A` is the pair of the wave that does not contain the edge `5`. At a fixed `l = l_A` the operator `J₁·J₅` is tridiagonal in the other pair spin, and the two columns of the
   wave are its eigenvectors up to `O(1/l + l/M)`. The phases of the frames of the sectors for different `l` agree because all operators have real matrices in the grid basis
   (`Q = -½{V_A,V_B} + …` gives the links of `V_B`).
3. **Local energy.** On the invariant space, with `V_A = (J₂+J₃)²`, `V_B = (J₃+J₄)²`,
   `Q = const - ¼ {V_A,V_B} + corrections`, where the corrections are `J₁·L_B V_A + J₁·L_A V_B` up to `O(M²)`. For an eigenvector of `Q` and a cutoff `χ` in `log l_A` at the scale `R` this gives
   `‖l_B χ ψ‖ ≤ C (M/R) ‖χ' ψ‖` (Caccioppoli). The same with `A` and `B` exchanged.
4. **Errors.** `ψ_H = φ_H + e`, `φ_H` an exact wave `ew`, `‖e_R‖ ≤ ε_R / √L` with summable `ε_R` for the bands `l_A ~ R`. With 3 and the overlap estimate, `‖D e‖ ≤ C / √L`, and the same bounds hold in the
   coordinate `l_B`. So the three operators follow one after the other.
5. **The waves.** `D ew = m ew + O(1)` (`ground_complex`), and `W(s) ew = a_h(s) ew + O(1)` from `transform_complex`.

## Settled by numbers (S = 1, 2, 3, 4; spins up to about 480)
* `order_one` holds for the three pairings in the given order; `√L ‖(D_k - τ) ψ‖`, `√L ‖(W_k - a) ψ‖` and `L |mass - 1/2|` do not grow.
* `√L (2^k / M) ‖l_B χ_k(l_A) ψ‖ ≤ 1.1` for `{A, B} = {23, 34}`, in every band `k`; the same for `{23, 24}` on `S₂₃ ψ` and `{34, 24}` on `S₃₄ ψ`. Without the sign it grows like `2^k`.

## Reduction
* `order_one` follows from its part `k = 0` for all orders `d`: `S₂₃ ψ` and `S₃₄ ψ` are states of the orders with two neighbours exchanged.
* Part `k = 0` needs a wave in `l₂₃` or in `l₃₄`. If the wave is in `l₂₄`, it is carried to `l₂₃` on the order `{23, 24}` first.
* `W(s)` is unitary, so its errors need no energy; the energy enters only for `D`.

## Finished

`d_zero_state` (`StateZero`), `order_one_state` (`StateOne`), `box_probability_state` and `first_vectors` (`StateBox`), `same_levels` (`StateSame`) are proved. The proof of `box_probability`:
* **Phase.** `ph_all` (`StatePhB`): in the sectors `H = ±r` the state is `c ew(t)` up to `C / √L`, with `2 |t| L → ϑ = π (j + 1 - δ_r / 2)`, for every order.
* **Eigenvectors.** `first_vectors`: in every sector, for every order, a unit eigenvector of `D₀` at the level `s` tends to the normalized sine `∑ (1 + i)^(-1/2) sin (π (s + 1) log (1 + i) / L) eᵢ` (`sinePhys`), up to a phase.
  It comes from `vec_limit` (expansion of the standing wave in the eigenvectors), `wav_sine` (the standing wave is a sine up to a bounded error) and `Spec.box` (the level).
* **Integral.** `state_plane` replaces `ew(t)` by a plane wave, and `ang_lim` gives the limit of the overlap of the sine and the plane wave by `sum_int`.

`same_levels`: for the pairings `0, 1` the exchange of the edges 1 and 2 carries `D₁` into `D₀` of the new order and the basis of the pair `(1, 2)` into the basis of the new order up to one phase (`exists_swp_D`, `carry_basis`),
so both eigenvectors are near the same sine; the pairings `0, 2` follow by the exchange of the edges 1 and 3 (`exists_rev_D`), and the other pairs through an eigenvector of `D₀`.

## Open: Theorem 9.1, the correction to the mean for every common spin

Not proved. Only the case of Theorem 1.3 (`J = 1`, four equal spins) is, by another argument. A weaker form than the paper's, without the formulas for the limits:

```lean
/-- **Two profiles for the correction**, for the sectors `H = ±r`: on the normalised part of the state in the sector, `L (⟨D⟩ - τ_h)` and `L Var D` have positive limits. They depend only on the
common spin, the differences, `r` and `h`: they are the same for every index `j` of the record and for both signs of the level. -/
theorem two_profiles {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {R : ℕ} (hR : 0 < R) (hRS : R ≤ S) (hR2 : R % 2 = S % 2) {H : ℤ} (hH : H = R ∨ H = -R) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ i j, IsRecordOf S d m dn lam i (R, j) → ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      let v := act (sector (spins S d b) H) ψ
      let μ := (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re / ‖v‖ ^ 2
      |bigL d b * (μ - tau d 0 H) - C| < ε ∧ |bigL d b * (‖act (opD (spins S d b) (bigL d b) 0) v‖ ^ 2 / ‖v‖ ^ 2 - μ ^ 2) - V| < ε 

/-- The same theorem for the other sectors: their weight on the state, times `L`, has a limit that does not depend on `j` and the sign of the level. -/
theorem missing_weight {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {R : ℕ} (hR : 0 < R) (hRS : R ≤ S) (hR2 : R % 2 = S % 2) {H : ℤ} (hS : H ∈ sectors S)
    (hH : H ≠ R ∧ H ≠ -R) : ∃ N : ℝ, 0 ≤ N ∧ ∀ i j, IsRecordOf S d m dn lam i (R, j) → ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      |bigL d b * ‖act (sector (spins S d b) H) ψ‖ ^ 2 - N| < ε
```

**Numbers.** Computed up to `L = 8.7` for patterns with `S = 1, 2, 3`, among them `d = (1, 0, 2, 0)`, `(0, 1, 0, 1)` and `(0, 0, 1, 1)`, for several `j` and positive levels. They do not speak against the statement. After subtracting `c_h p² L`, which is of order `1 / L`,
the values for different `j` approach each other. In the sector with the largest `c_h` they are still far from a limit, so this is not a confirmation there.

**What is missing.** For each sector and each fixed label of the pair `(1, 2)`, and of the pair `(2, 3)`, the coordinate of `√(2L) P_H ψ` must converge, with one phase for all labels and a limit that does
not depend on `j`. The project has such limits only from the left solution of `TwoReflections` (`HasPattern`: the difference within the first pair is even in doubled spins), and it passes to the limit
`p → 0` only for four equal spins (`ShareLim`, `ShareCol`, `ShareWave`). For even `S` an end can have an odd difference in both orders, for example `d = (0, 1, 0, 1)`. Needed is the left solution
for half-integral labels and odd differences, and its limit `p → 0`.

**The remaining steps** look accessible, but nothing of them is checked: the tails (`ground_complex` gives `(D - τ) ew` as two end terms, `Near` and `Energy` bound the rest), the limits of the columns of
`D - τ`, and the separation of the two ends (`State.step_low`). The missing weight of the other sectors also needs that the coefficient of the wave there is `o(1 / L)`.
