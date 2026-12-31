/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.7 (shifted Stark windows) with its proof in
Appendix B: the window `[0, N - 2]` from the criterion (`N ≠ 3`) and by hand (`N = 3`), and the
reduction of every window to it.
-/
import VolumeGap.StarkWindowsCriterion

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The window `[0, N - 2]` -/

/-- Partial fractions: `∑ 1 / (P'(λ) (z - λ)) = 1 / P(z)`. -/
lemma sum_partial {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : ∀ k : Fin N, z ≠ starkNode N k) :
    ∑ k : Fin N, 1 / (∏ l ∈ univ.erase k, (starkNode N k - starkNode N l)) * (1 / (z - starkNode N k))
      = 1 / nodeP N z := by
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  have h := Lagrange.eval_interpolate_not_at_node (s := univ) (v := fun k : Fin N => starkNode N k) 1
    (x := z) fun k _ => hz k
  rw [Lagrange.interpolate_one (starkNode_injective N).injOn hne, Polynomial.eval_one,
    Lagrange.eval_nodal] at h
  have h0 : ∏ k : Fin N, (z - starkNode N k) = nodeP N z :=
    Fin.prod_univ_eq_prod_range (fun k : ℕ => z - starkNode N k) N
  rw [h0] at h
  have hP : nodeP N z ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  rw [eq_div_iff hP, mul_comm]
  refine Eq.trans ?_ h.symm
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Lagrange.nodalWeight, prod_inv_distrib, Pi.one_apply, mul_one, one_div, one_div]

/-- The shifted node `λ - 1` is an integer, so it is not `±13/14`, and it is not smaller in modulus
unless it is `0`. -/
lemma node_shift {N : ℕ} (k : ℕ) : ∃ z : ℤ, starkNode N k - 1 = z :=
  ⟨2 * k - N, by rw [starkNode]; push_cast; ring⟩

lemma shift_sq_pos {N : ℕ} (k : ℕ) (h : starkNode N k ≠ 1) :
    0 < (starkNode N k - 1) ^ 2 - 169 / 196 := by
  obtain ⟨z, hz⟩ := node_shift (N := N) k
  have hz0 : z ≠ 0 := fun h0 => h (by rw [h0] at hz; push_cast at hz; linarith)
  have : (1 : ℝ) ≤ z ^ 2 := by
    have : (1 : ℤ) ≤ z ^ 2 := by have : 0 < z ^ 2 := by positivity
                                 omega
    exact_mod_cast this
  rw [hz]; linarith

/-- The cross resolvent of the two ends. -/
lemma cross_eq {N : ℕ} (hN : 0 < N) :
    ∑ k : Fin N, 1 / (∏ l ∈ univ.erase k, (starkNode N k - starkNode N l)) *
      ((starkNode N k - 1) / ((starkNode N k - 1) ^ 2 - 169 / 196)) = crossZ N := by
  have hn : ∀ (k : Fin N) (t : ℝ), t ^ 2 = 169 / 196 → 1 + t - starkNode N k ≠ 0 := fun k t ht h => by
    obtain ⟨z, hz⟩ := node_shift (N := N) k
    have h1 : t = z := by linarith
    rw [h1] at ht
    have : (196 * z ^ 2 : ℤ) = 169 := by
      have : (196 : ℝ) * z ^ 2 = 169 := by linarith
      exact_mod_cast this
    omega
  have h1 := sum_partial hN (z := 1 + 13 / 14) fun k h => hn k (13 / 14) (by norm_num) (by linarith)
  have h2 := sum_partial hN (z := 1 + -(13 / 14)) fun k h =>
    hn k (-(13 / 14)) (by norm_num) (by linarith)
  rw [crossZ, ← h1, ← h2, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have a1 := hn k (13 / 14) (by norm_num)
  have a2 := hn k (-(13 / 14)) (by norm_num)
  rw [← mul_add, mul_left_comm]
  congr 1
  generalize starkNode N k = y at *
  have e : (y - 1) ^ 2 - 169 / 196 = (1 + 13 / 14 - y) * (1 + -(13 / 14) - y) := by ring
  rw [e, div_eq_iff (mul_ne_zero a1 a2), show -(1 / 2) * (1 / (1 + 13 / 14 - y) +
    1 / (1 + -(13 / 14) - y)) * ((1 + 13 / 14 - y) * (1 + -(13 / 14) - y)) =
    -(1 / 2) * ((1 + 13 / 14 - y) / (1 + 13 / 14 - y) * (1 + -(13 / 14) - y) +
      (1 + -(13 / 14) - y) / (1 + -(13 / 14) - y) * (1 + 13 / 14 - y)) by ring,
    div_self a1, div_self a2]
  ring

/-- Chebyshev's sum inequality with weights. -/
lemma chebyshev_weighted {ι : Type*} [Fintype ι] {ρ u v : ι → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (h : ∀ k l, 0 ≤ (u k - u l) * (v k - v l)) :
    (∑ k, ρ k * u k) * ∑ k, ρ k * v k ≤ (∑ k, ρ k) * ∑ k, ρ k * (u k * v k) := by
  have h1 : 0 ≤ ∑ k, ∑ l, ρ k * ρ l * ((u k - u l) * (v k - v l)) :=
    sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hρ k) (hρ l)) (h k l)
  have h2 : ∑ k, ∑ l, ρ k * ρ l * ((u k - u l) * (v k - v l)) =
      2 * ((∑ k, ρ k) * ∑ k, ρ k * (u k * v k)) - 2 * ((∑ k, ρ k * u k) * ∑ k, ρ k * v k) := by
    have e : ∀ k l, ρ k * ρ l * ((u k - u l) * (v k - v l)) = ρ k * (u k * v k) * ρ l +
        ρ k * (ρ l * (u l * v l)) - ρ k * u k * (ρ l * v l) - ρ k * v k * (ρ l * u l) :=
      fun k l => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

/-- The window `[0, N - 2]` in terms of the form `(λ - 1)² - θ²`. -/
theorem full_window {N : ℕ} (hN : 0 < N) (hN1 : N ≠ 1) (hN3 : N ≠ 3) {m : ℝ} (hm : 0 ≤ m)
    {x : Fin N → ℝ} (hx : x ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ = 0) :
    169 / 196 * (x ⬝ᵥ x) + ((stark N m *ᵥ x) ⟨0, hN⟩ - x ⟨0, hN⟩) ^ 2 ≤
      ∑ i, ((stark N m *ᵥ x) i - x i) ^ 2 := by
  obtain ⟨ψ, h1, h2, hpos, hmono⟩ := stark_basis hN hm
  have hM : (stark N m).IsHermitian := jacobi_isHermitian _ _
  set e : Fin N := ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ with he
  set o : Fin N := ⟨0, hN⟩ with ho
  have htot : ∑ i, ((stark N m *ᵥ x) i - x i) ^ 2 =
      ∑ k : Fin N, ((starkNode N k - 1) * (ψ k ⬝ᵥ x)) ^ 2 := by
    have := parseval_shift hM h1 h2 (-1) x
    rw [← sum_sq_eq_dotProduct] at this
    rw [show ∑ k : Fin N, ((starkNode N k - 1) * (ψ k ⬝ᵥ x)) ^ 2 =
      ∑ k : Fin N, ((starkNode N k + -1) * (ψ k ⬝ᵥ x)) ^ 2 from rfl, ← this]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrow : (stark N m *ᵥ x) o - x o =
      ∑ k : Fin N, (ψ k ⬝ᵥ x) * ((starkNode N k - 1) * ψ k o) := by
    rw [expand_of_complete h2 (stark N m *ᵥ x) o, expand_of_complete h2 x o, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_mulVec hM h1]; ring
  rw [htot, hrow, parseval_of_complete h2, ← le_sub_iff_add_le', mul_sum, ← sum_sub_distrib]
  suffices H : (∑ k : Fin N, (ψ k ⬝ᵥ x) * ((starkNode N k - 1) * ψ k o)) ^ 2 ≤
      ∑ k : Fin N, ((starkNode N k - 1) ^ 2 - 169 / 196) * (ψ k ⬝ᵥ x) ^ 2 from
    H.trans_eq (sum_congr rfl fun k _ => by ring)
  have hc : ∑ k : Fin N, (ψ k ⬝ᵥ x) * ψ k e = 0 := by rw [← expand_of_complete h2 x e, hx]
  -- the cross sum
  set G := linkProd (starkLink N m) (N - 1) with hG
  have hG0 : G ≠ 0 := linkProd_ne_zero (starkLink_ne_zero hm) (by omega)
  have hend : ∀ k : Fin N, ψ k o * ψ k e *
      ∏ l ∈ univ.erase k, (starkNode N k - starkNode N l) = G := jacobi_end_product hN h1 h2
  have hPi : ∀ k : Fin N, ∏ l ∈ univ.erase k, (starkNode N k - starkNode N l) ≠ 0 := fun k h => by
    have := hend k
    rw [h, mul_zero] at this
    exact hG0 this.symm
  have hC : ∑ k : Fin N, (starkNode N k - 1) * ψ k o * ψ k e / ((starkNode N k - 1) ^ 2 - 169 / 196) =
      G * crossZ N := by
    rw [← cross_eq hN, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h3 := hPi k
    rw [show (starkNode N k - 1) * ψ k o * ψ k e = (ψ k o * ψ k e) * (starkNode N k - 1) by ring,
      eq_div_of_mul_eq h3 (hend k)]
    ring
  -- the sum at the bottom end
  have hne : ∀ k : Fin N, (starkNode N k - 1) ^ 2 - 169 / 196 ≠ 0 := fun k => by
    by_cases h : starkNode N k = 1
    · rw [h]; norm_num
    · exact (shift_sq_pos k h).ne'
  have hA : ∑ k : Fin N, ((starkNode N k - 1) * ψ k o) ^ 2 / ((starkNode N k - 1) ^ 2 - 169 / 196) =
      1 + 169 / 196 * ∑ k : Fin N, rho (starkNode N k) * ψ k o ^ 2 := by
    have h3 : ∑ k : Fin N, ψ k o ^ 2 = 1 := by
      have := h2 o o
      rw [ite_eq_left rfl] at this
      rw [← this]; exact sum_congr rfl fun k _ => sq _
    refine Eq.trans ?_ (congrArg (· + 169 / 196 * ∑ k : Fin N, rho (starkNode N k) * ψ k o ^ 2) h3)
    -- both sides are sums over the nodes
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := hne k
    rw [rho]
    generalize hy : (starkNode N k - 1) ^ 2 - 169 / 196 = y at *
    rw [mul_pow, show (starkNode N k - 1) ^ 2 = y + 169 / 196 by linarith]
    field_simp
  have hB : ∑ k : Fin N, ψ k e ^ 2 / ((starkNode N k - 1) ^ 2 - 169 / 196) =
      ∑ k : Fin N, rho (starkNode N k) * ψ k e ^ 2 :=
    sum_congr rfl fun k _ => by rw [rho]; ring
  have hww : ∀ k : Fin N, ψ k o ^ 2 * ψ k e ^ 2 = G ^ 2 / (4 ^ (N - 1) * starkDq N k ^ 2) := fun k => by
    rw [← prod_starkNode_sq k, ← hend k]
    have := hPi k
    field_simp
  rcases Nat.even_or_odd N with hE | hO
  · -- even dimension
    obtain ⟨K, rfl⟩ : ∃ K, N = 2 * K + 2 := by
      obtain ⟨r, hr⟩ := hE; exact ⟨r - 1, by omega⟩
    set k₀ : Fin (2 * K + 2) := ⟨K + 1, by omega⟩ with hk₀
    have hn0 : starkNode (2 * K + 2) k₀ = 1 := by
      change starkNode (2 * K + 2) (K + 1) = 1
      rw [starkNode]; push_cast; ring
    have hne1 : ∀ k : Fin (2 * K + 2), k ≠ k₀ → starkNode (2 * K + 2) k ≠ 1 := fun k hk h =>
      hk (starkNode_injective _ (h.trans hn0.symm))
    have hmid : ∀ k : Fin (2 * K + 2), |starkNode (2 * K + 2) k₀| ≤ |starkNode (2 * K + 2) k| := by
      intro k
      rw [hn0, abs_one, show starkNode (2 * K + 2) k = ((2 * (k : ℤ) - 2 * K - 1 : ℤ) : ℝ) by
        rw [starkNode]; push_cast; ring]
      have : (2 * (k : ℤ) - 2 * K - 1) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    have hR : ∀ f : Fin (2 * K + 2), (∀ k, ψ k f ^ 2 ≤ ψ k₀ f ^ 2) →
        evenR K * ψ k₀ f ^ 2 ≤ -∑ k : Fin (2 * K + 2), rho (starkNode (2 * K + 2) k) * ψ k f ^ 2 := by
      intro f hf
      have h3 := Fin.sum_univ_eq_sum_range (fun k : ℕ => rho (starkNode (2 * K + 2) k)) (2 * K + 2)
      rw [sum_rho_even] at h3
      rw [← neg_eq_iff_eq_neg.2 h3, neg_mul, neg_le_neg_iff, sum_mul]
      refine sum_le_sum fun k _ => ?_
      by_cases hk : k = k₀
      · rw [hk]
      · exact mul_le_mul_of_nonneg_left (hf k)
          (one_div_nonneg.2 (shift_sq_pos k (hne1 k hk)).le)
    have r0 := hR o fun k => (hmono k₀ k (hmid k)).1
    have re := hR e fun k => (hmono k₀ k (hmid k)).2
    obtain ⟨c1, c2⟩ := evenCrit K
    have p0 := (hpos k₀).1
    have pe := (hpos k₀).2
    refine cut_neg k₀ (by rw [hn0]; norm_num) (fun k hk => shift_sq_pos k (hne1 k hk))
      (by rw [hn0]; ring) (fun h => by rw [h] at pe; norm_num at pe) hc ?_ ?_ ?_
    · rw [hA]; nlinarith [mul_nonneg c1 p0.le]
    · rw [hB]; nlinarith [mul_nonneg c1 pe.le]
    · rw [hA, hB, hC]
      have h4 := hww k₀
      have h5 := crossZ_even K
      have hDq : starkDq (2 * K + 2) k₀ = ((K + 1).factorial * K.factorial : ℝ) := by
        rw [starkDq]; congr 3; simp only [hk₀]; omega
      have h6 : (4 : ℝ) ^ (2 * K + 2 - 1) = (2 ^ (2 * K + 1)) ^ 2 := by
        rw [show 2 * K + 2 - 1 = 2 * K + 1 by omega, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          ← pow_mul, mul_comm]
      rw [hDq, h6, ← mul_pow (2 ^ (2 * K + 1))] at h4
      set D := (2 : ℝ) ^ (2 * K + 1) * ((K + 1).factorial * K.factorial : ℝ) with hD
      have hD0 : 0 < D := by positivity
      have h7 : G ^ 2 = ψ k₀ o ^ 2 * ψ k₀ e ^ 2 * D ^ 2 := by rw [h4]; field_simp
      calc (G * crossZ (2 * K + 2)) ^ 2
          = ψ k₀ o ^ 2 * ψ k₀ e ^ 2 * (D * crossZ (2 * K + 2)) ^ 2 := by rw [mul_pow, h7]; ring
        _ = ψ k₀ o ^ 2 * ψ k₀ e ^ 2 * evenV K ^ 2 := by rw [h5]
        _ ≤ ψ k₀ o ^ 2 * ψ k₀ e ^ 2 * (169 / 196 * evenR K ^ 2) :=
          mul_le_mul_of_nonneg_left c2 (by positivity)
        _ = 169 / 196 * ((evenR K * ψ k₀ o ^ 2) * (evenR K * ψ k₀ e ^ 2)) := by ring
        _ ≤ 169 / 196 * ((-∑ k : Fin (2 * K + 2), rho (starkNode (2 * K + 2) k) * ψ k o ^ 2) *
              -∑ k : Fin (2 * K + 2), rho (starkNode (2 * K + 2) k) * ψ k e ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul r0 re (mul_nonneg c1 pe.le) ((mul_nonneg c1 p0.le).trans r0)
        _ = _ := by ring
  · -- odd dimension
    obtain ⟨J, rfl⟩ := hO
    have hn1 : ∀ k : Fin (2 * J + 1), starkNode (2 * J + 1) k ≠ 1 := fun k h => by
      have h3 : ((2 * (k : ℤ) - 2 * J : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        rw [starkNode] at h; push_cast at h ⊢; linarith
      have := Int.cast_injective h3
      omega
    have hρ : ∀ k : Fin (2 * J + 1), 0 < rho (starkNode (2 * J + 1) k) := fun k =>
      one_div_pos.2 (shift_sq_pos k (hn1 k))
    refine cut_pos (fun k => shift_sq_pos k (hn1 k)) hc ?_ ?_
    · rw [hB]; exact sum_pos (fun k _ => mul_pos (hρ k) (hpos k).2) ⟨o, mem_univ _⟩
    · rw [hA, hB, hC]
      have ch := chebyshev_weighted (fun k => (hρ k).le)
        (u := fun k => ψ k o ^ 2) (v := fun k => ψ k e ^ 2) fun k l => by
          rcases le_total |starkNode (2 * J + 1) k| |starkNode (2 * J + 1) l| with h | h
          · exact mul_nonneg (sub_nonneg.2 (hmono k l h).1) (sub_nonneg.2 (hmono k l h).2)
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hmono l k h).1)
              (sub_nonpos.2 (hmono l k h).2)
      have s1 := Fin.sum_univ_eq_sum_range (fun k : ℕ => rho (starkNode (2 * J + 1) k)) (2 * J + 1)
      rw [sum_rho_odd] at s1
      have s2 := Fin.sum_univ_eq_sum_range (fun k : ℕ => rho (starkNode (2 * J + 1) k) *
        (((J.factorial : ℝ) ^ 2) ^ 2 / starkDq (2 * J + 1) k ^ 2)) (2 * J + 1)
      rw [sum_rho_dq] at s2
      set D := (4 : ℝ) ^ J * (J.factorial : ℝ) ^ 2 with hD
      have hD0 : 0 < D := by positivity
      have s3 : ∑ k : Fin (2 * J + 1), rho (starkNode (2 * J + 1) k) * (ψ k o ^ 2 * ψ k e ^ 2) =
          G ^ 2 / D ^ 2 * (oddB ℝ J J).2 := by
        rw [← s2, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [hww k, hD, show 2 * J + 1 - 1 = J * 2 by omega, pow_mul]
        have := (starkDq_pos (2 * J + 1) k).ne'
        have : (J.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      rw [s1, s3] at ch
      have cr := oddCrit J (by omega)
      have h5 : (D * crossZ (2 * J + 1)) ^ 2 = oddU ℝ J ^ 2 := crossZ_odd J
      calc _ = 169 / 196 * ((∑ k : Fin (2 * J + 1), rho (starkNode (2 * J + 1) k) * ψ k o ^ 2) *
              ∑ k : Fin (2 * J + 1), rho (starkNode (2 * J + 1) k) * ψ k e ^ 2) := by ring
        _ ≤ 169 / 196 * (oddS ℝ J * (G ^ 2 / D ^ 2 * (oddB ℝ J J).2)) :=
          mul_le_mul_of_nonneg_left ch (by norm_num)
        _ = G ^ 2 / D ^ 2 * (169 / 196 * (oddS ℝ J * (oddB ℝ J J).2)) := by ring
        _ ≤ G ^ 2 / D ^ 2 * oddU ℝ J ^ 2 := mul_le_mul_of_nonneg_left cr (by positivity)
        _ = (G * crossZ (2 * J + 1)) ^ 2 := by clear_value D; rw [← h5, mul_pow, mul_pow]; field_simp

/-! ### `N = 3` -/

lemma sqrt97_bounds : (9.8 : ℝ) < √97 ∧ √97 < 9.85 ∧ √97 ^ 2 = 97 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    Real.sq_sqrt (by norm_num)⟩

lemma cStar_le : (15 - √97) / 6 ≤ (169 / 196 : ℝ) := by
  have : (1445 / 147 + 1 / 200 : ℝ) ≤ √97 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma cStar_nonneg : 0 ≤ (15 - √97) / 6 := by have := sqrt97_bounds; linarith

/-- The `2 × 2` window of `N = 3`: `p + q = 4` and `p q ≥ 32/9`. -/
lemma three_form {g h x y : ℝ} (hs : g ^ 2 + h ^ 2 = 4) (hp : 32 / 9 ≤ g ^ 2 * h ^ 2)
    (hg : 2 ≤ g ^ 2) : (15 - √97) / 6 * (x ^ 2 + y ^ 2) ≤ (g * x - y) ^ 2 + (h * y) ^ 2 := by
  obtain ⟨b1, b2, b3⟩ := sqrt97_bounds
  set T := (15 - √97) / 6 with hT
  have hT2 : T ^ 2 - 5 * T + 32 / 9 = 0 := by rw [hT]; linear_combination (1 / 36) * b3
  have hT1 : T < 1 := by rw [hT]; linarith
  have hd : 0 < g ^ 2 - T := by linarith
  have h1 : g ^ 2 ≤ (g ^ 2 - T) * (1 + h ^ 2 - T) := by nlinarith
  have h2 : 0 ≤ (g ^ 2 - T) * ((g ^ 2 - T) * x ^ 2 - 2 * g * x * y + (1 + h ^ 2 - T) * y ^ 2) := by
    nlinarith [sq_nonneg ((g ^ 2 - T) * x - g * y), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg y)]
  have := nonneg_of_mul_nonneg_right h2 hd
  linarith

lemma starkSq_three {m : ℝ} (hm : 0 ≤ m) :
    starkSq (m + (3 : ℕ)) m (m + (1 : ℕ)) = 2 + 2 / (2 * m + 3) ∧
      starkSq (m + (3 : ℕ)) m (m + (2 : ℕ)) = 2 - 2 / (2 * m + 3) := by
  have h1 : 2 * m + 3 ≠ 0 := by positivity
  have h2 : 2 * m + 1 ≠ 0 := by positivity
  have h3 : 2 * m + 5 ≠ 0 := by positivity
  constructor
  · rw [starkSq, show 4 * (m + (1 : ℕ)) ^ 2 - 1 = (2 * m + 1) * (2 * m + 3) by push_cast; ring]
    push_cast; field_simp; ring
  · rw [starkSq, show 4 * (m + (2 : ℕ)) ^ 2 - 1 = (2 * m + 3) * (2 * m + 5) by push_cast; ring]
    push_cast; field_simp; ring

/-! ### Rows as sequences, and the reduction to one window -/

/-- Row `i` of `(H - 1) X`. -/
noncomputable def winRow (N : ℕ) (m : ℝ) (X : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 0 else starkLink N m i * X (i - 1)) + starkLink N m (i + 1) * X (i + 1) - X i

lemma winRow_eq {N : ℕ} {m : ℝ} {X : ℕ → ℝ} (hX : ∀ k, N ≤ k → X k = 0) (i : Fin N) :
    (stark N m *ᵥ fun j : Fin N => X j) i - X i = winRow N m X i := by
  rw [stark_eq_jacobi, jacobi_mulVec_apply _ hX, winRow]

lemma window_zero {N : ℕ} (hN : 2 ≤ N) {m : ℝ} (hm : 0 ≤ m) {X : ℕ → ℝ}
    (hX : ∀ k, N ≤ k + 1 → X k = 0) :
    (15 - √97) / 6 * ∑ i ∈ range N, X i ^ 2 ≤
      ∑ i ∈ range N, if 1 ≤ i then winRow N m X i ^ 2 else 0 := by
  by_cases h3 : N = 3
  · subst h3
    have h32 : X 2 = 0 := hX 2 (by omega)
    have h33 : X 3 = 0 := hX 3 (by omega)
    obtain ⟨e1, e2⟩ := starkSq_three hm
    have g1 : starkLink 3 m 1 ^ 2 = 2 + 2 / (2 * m + 3) := by
      rw [starkLink, Real.sq_sqrt (starkSq_pos hm le_rfl (by norm_num)).le, e1]
    have g2 : starkLink 3 m 2 ^ 2 = 2 - 2 / (2 * m + 3) := by
      rw [starkLink, Real.sq_sqrt (starkSq_pos hm (by norm_num) (by norm_num)).le, e2]
    have he : 2 / (2 * m + 3) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have he0 : 0 ≤ 2 / (2 * m + 3) := by positivity
    have := three_form (g := starkLink 3 m 1) (h := starkLink 3 m 2) (x := X 0) (y := X 1)
      (by rw [g1, g2]; ring) (by rw [g1, g2]; nlinarith) (by rw [g1]; linarith)
    simp only [sum_range_succ, sum_range_zero, winRow]
    norm_num
    rw [h32, h33]
    linarith
  · have hN0 : 0 < N := by omega
    have h := full_window hN0 (by omega) h3 hm (x := fun j : Fin N => X j) (hX (N - 1) (by omega))
    have hX1 : ∀ k, N ≤ k → X k = 0 := fun k hk => hX k (by omega)
    simp only [winRow_eq hX1] at h
    rw [← sum_sq_eq_dotProduct, Fin.sum_univ_eq_sum_range (fun i => X i ^ 2) N,
      Fin.sum_univ_eq_sum_range (fun i => winRow N m X i ^ 2) N] at h
    have hp : 0 ≤ ∑ i ∈ range N, X i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h4 : ∑ i ∈ range N, winRow N m X i ^ 2 = winRow N m X 0 ^ 2 +
        ∑ i ∈ range N, if 1 ≤ i then winRow N m X i ^ 2 else 0 := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [sum_range_succ', sum_range_succ' (fun i => if 1 ≤ i then winRow (M + 1) m X i ^ 2 else 0)]
      simp [add_comm]
    have := mul_le_mul_of_nonneg_right cStar_le hp
    linarith

/-- The windows `[a, N - 2]`: the entries below `a` can be chosen so that the rows `1, …, a`
vanish. -/
lemma window_from {N : ℕ} {m : ℝ} (hm : 0 ≤ m) (a : ℕ) (ha : a + 2 ≤ N) :
    ∀ X : ℕ → ℝ, (∀ k, N ≤ k + 1 → X k = 0) →
      (15 - √97) / 6 * ∑ i ∈ range N, (if a ≤ i then X i ^ 2 else 0) ≤
        ∑ i ∈ range N, if a + 1 ≤ i then winRow N m X i ^ 2 else 0 := by
  induction a with
  | zero => intro X hX; simpa using window_zero ha hm hX
  | succ a ih =>
    intro X hX
    have hc : starkLink N m (a + 1) ≠ 0 := starkLink_ne_zero hm _ (by omega) (by omega)
    set Y : ℕ → ℝ := fun k => if k = a then
      (X (a + 1) - starkLink N m (a + 2) * X (a + 2)) / starkLink N m (a + 1) else X k with hY
    have hYX : ∀ k, k ≠ a → Y k = X k := fun k hk => by simp [hY, hk]
    have hYa : starkLink N m (a + 1) * Y a = X (a + 1) - starkLink N m (a + 2) * X (a + 2) := by
      simp only [hY, ite_true]; field_simp
    have h := ih (by omega) Y fun k hk => by rw [hYX k (by omega)]; exact hX k hk
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) cStar_nonneg)
      (h.trans (sum_le_sum fun i _ => ?_))
    · by_cases h1 : a + 1 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega), hYX i (by omega)]
      · rw [ite_eq_right h1]; split_ifs <;> positivity
    · by_cases h1 : a + 1 + 1 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega), winRow, winRow, hYX i (by omega),
          hYX (i + 1) (by omega), hYX (i - 1) (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : a + 1 ≤ i
        · obtain rfl : i = a + 1 := by omega
          have : winRow N m Y (a + 1) = 0 := by
            rw [winRow, ite_eq_right (by omega), Nat.add_sub_cancel, hYa, hYX _ (by omega),
              hYX _ (by omega)]
            ring
          rw [this]; simp
        · rw [ite_eq_right h2]

/-- **Theorem 6.7 (shifted Stark windows).** -/
theorem stark_window_aux {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) (hb : b + 2 ≤ N)
    {x : Fin N → ℝ} (hx : ∀ i : Fin N, ((i : ℕ) < a ∨ b < i) → x i = 0) :
    (15 - √97) / 6 * (x ⬝ᵥ x) ≤
      ∑ i : Fin N, if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ b + 1 then ((stark N m *ᵥ x) i - x i) ^ 2 else 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  have hX' : ∀ k, (k < a ∨ b < k) → X k = 0 := fun k hk => by
    rcases Nat.lt_or_ge k N with h | h
    · exact hx ⟨k, h⟩ hk
    · exact hX k h
  have h := window_from hm a (by omega) X fun k (hk : N ≤ k + 1) => hX' k (Or.inr (by omega))
  simp only [winRow_eq hX]
  rw [← sum_sq_eq_dotProduct, Fin.sum_univ_eq_sum_range (fun i => X i ^ 2) N,
    Fin.sum_univ_eq_sum_range
      (fun i => if a + 1 ≤ i ∧ i ≤ b + 1 then winRow N m X i ^ 2 else 0) N]
  convert h using 1
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h1
    · rfl
    · rw [hX' i (Or.inl (by omega))]; ring
  · refine sum_congr rfl fun i _ => ?_
    by_cases h1 : a + 1 ≤ i
    · by_cases h2 : i ≤ b + 1
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_left h1, winRow, ite_eq_right (by omega),
          hX' i (Or.inr (by omega)), hX' (i + 1) (Or.inr (by omega)),
          hX' (i - 1) (Or.inr (by omega))]
        ring
    · rw [ite_eq_right (by omega), ite_eq_right h1]

/-- **Theorem 6.7**, the equality at `N = 3`, `m = 0`. -/
theorem stark_window_sharp_aux : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x 2 = 0 ∧
    ∑ i : Fin 3, (if 1 ≤ (i : ℕ) then ((stark 3 0 *ᵥ x) i - x i) ^ 2 else 0) =
      (15 - √97) / 6 * (x ⬝ᵥ x) := by
  obtain ⟨b1, b2, b3⟩ := sqrt97_bounds
  obtain ⟨e1, e2⟩ := starkSq_three (le_refl (0 : ℝ))
  have g1 : starkLink 3 0 1 ^ 2 = 8 / 3 := by
    rw [starkLink, Real.sq_sqrt (starkSq_pos le_rfl le_rfl (by norm_num)).le, e1]; norm_num
  have g2 : starkLink 3 0 2 ^ 2 = 4 / 3 := by
    rw [starkLink, Real.sq_sqrt (starkSq_pos le_rfl (by norm_num) (by norm_num)).le, e2]; norm_num
  set T := (15 - √97) / 6 with hT
  have hT2 : T ^ 2 - 5 * T + 32 / 9 = 0 := by rw [hT]; linear_combination (1 / 36) * b3
  set X : ℕ → ℝ := fun k => if k = 0 then starkLink 3 0 1 else if k = 1 then 8 / 3 - T else 0 with hX
  have hX0 : ∀ k, 3 ≤ k → X k = 0 := fun k hk => by
    simp only [hX]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun j => X j, fun h => ?_, by simp [hX], ?_⟩
  · have h1 : 8 / 3 - T = 0 := by simpa [hX] using congrFun h 1
    rw [hT] at h1; linarith
  · simp only [winRow_eq hX0]
    rw [← sum_sq_eq_dotProduct, Fin.sum_univ_eq_sum_range (fun i => X i ^ 2) 3,
      Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i then winRow 3 0 X i ^ 2 else 0) 3]
    have x0 : X 0 = starkLink 3 0 1 := by simp [hX]
    have x1 : X 1 = 8 / 3 - T := by simp [hX]
    have x2 : X 2 = 0 := by simp [hX]
    have x3 : X 3 = 0 := by simp [hX]
    simp only [sum_range_succ, sum_range_zero, winRow]
    norm_num
    rw [x0, x1, x2, x3]
    generalize starkLink 3 0 1 = g at *
    generalize starkLink 3 0 2 = k at *
    linear_combination (g ^ 2 + 8 / 3 - 2 * (8 / 3 - T) - T) * g1 + (8 / 3 - T) ^ 2 * g2 +
      (8 / 3 - T) * hT2

end VolumeGap
