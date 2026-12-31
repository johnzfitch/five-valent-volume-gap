/-
Section 9, algebra: the monic links of the binomial weight, the polynomials beyond the grid through the
continued fractions, and the invariance of the values beyond the grid.
-/
import SharpSlope.ExtLink

namespace SharpSlope

open Finset Polynomial ThreeSpin

/-! ### The binomial links -/

theorem link_rayZ (a : ℕ) {j : ℕ} (hj : j ≤ a) :
    normOP (nodes a) (rayZ a) (j + 1) / normOP (nodes a) (rayZ a) j = (j + 1) * ((a : ℚ) - j) := by
  have hW : restWeight (a + 2) 0 a 0 = rayZ a := by
    funext y; simp [restWeight]
  have hab : a + 2 ≤ a + 2 := le_rfl
  have e1 := rat_nu (k := 0) hab (le_refl 0) (j := j) (by omega)
  have e2 := rat_nu (k := 0) hab (le_refl 0) (j := j + 1) (by omega)
  have g := gSeq_succ (k := 0) hab 0 (j := j) (by omega)
  have p1 := nu_pos (k := 0) hab 0 0 (j + 1)
  have p0 := nu_pos (k := 0) hab 0 0 j
  rw [hW] at e1 e2 p0 p1
  simp only [hSeq] at g
  have hr := rat_succ (N := nodes a) (W := rayZ a) p1.ne'
  have hpos : 0 < rat (nodes a) (rayZ a) (((a + 2 : ℕ) : ℚ) + 2 * (0 : ℕ)) j := div_pos p1 p0
  rw [e2] at hr
  rw [e1] at hr hpos
  set G := gSeq a (a + 2) 0 0 j
  push_cast at *
  simp only [mul_zero, add_zero, sub_zero] at *
  have hd : (a : ℚ) + 2 + 1 + G - (j + 1) ≠ 0 := by
    have : (a : ℚ) + 2 + 1 + G - (j + 1) = a + 2 - j + G := by ring
    rw [this]; exact hpos.ne'
  rw [g] at hr
  have h3 : normOP (nodes a) (rayZ a) (j + 1) / normOP (nodes a) (rayZ a) j =
      (a + 2 - j + G) * (j + 1 - (a + 2 + 1 - (a + 1) + G) * (j + 1) / (a + 2 + 1 + G - (j + 1))) := by
    have h4 : normOP (nodes a) (rayZ a) (j + 1) / normOP (nodes a) (rayZ a) j / (a + 2 - j + G) =
        (j + 1 - (a + 2 + 1 - (a + 1) + G) * (j + 1) / (a + 2 + 1 + G - (j + 1))) := by
      linear_combination hr
    rw [← h4]; field_simp
  rw [h3]
  field_simp; ring

/-! ### The continued fractions -/

/-- `R_0 = 1 + θ`, `R_n = 1 + θ - h_n θ/R_{n-1}`: the monic ratios beyond the grid, rescaled. -/
noncomputable def cf (h : ℕ → ℝ) (θ : ℝ) : ℕ → ℝ
  | 0 => 1 + θ
  | n + 1 => 1 + θ - h (n + 1) * θ / cf h θ n

theorem cf_bounds {h : ℕ → ℝ} {θ : ℝ} (h0 : 0 ≤ θ) {n : ℕ}
    (hh : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ h k ∧ h k ≤ 1) : 1 ≤ cf h θ n ∧ cf h θ n ≤ 1 + θ := by
  induction n with
  | zero => simp only [cf]; exact ⟨by linarith, le_rfl⟩
  | succ n ih =>
    obtain ⟨i1, -⟩ := ih fun k hk hk' => hh k hk (by omega)
    obtain ⟨a0, a1⟩ := hh (n + 1) (by omega) le_rfl
    have hR : 0 < cf h θ n := by linarith
    simp only [cf]
    have b1 : h (n + 1) * θ / cf h θ n ≤ θ := by
      rw [div_le_iff₀ hR]
      have := mul_le_mul_of_nonneg_right a1 h0
      nlinarith
    have b0 : 0 ≤ h (n + 1) * θ / cf h θ n := by positivity
    constructor <;> linarith

theorem cf_cont {h : ℕ → ℝ} {n : ℕ} (hh : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ h k ∧ h k ≤ 1) :
    ContinuousOn (fun θ => cf h θ n) (Set.Ici 0) := by
  induction n with
  | zero => simp only [cf]; fun_prop
  | succ n ih =>
    have hh' : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ h k ∧ h k ≤ 1 := fun k hk hk' => hh k hk (by omega)
    simp only [cf]
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (ih hh') fun θ hθ => ?_)
    have := (cf_bounds (Set.mem_Ici.1 hθ) hh').1
    linarith

/-- The rescaled monic polynomial. -/
noncomputable def cp (h : ℕ → ℝ) (θ : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, cf h θ k

theorem cp_rec {h : ℕ → ℝ} {θ : ℝ} {n : ℕ} (hR : cf h θ n ≠ 0) :
    cp h θ (n + 2) = (1 + θ) * cp h θ (n + 1) - h (n + 1) * θ * cp h θ n := by
  unfold cp
  rw [prod_range_succ, prod_range_succ]
  simp only [cf]; field_simp

theorem cp_eval {N : Finset ℤ} {W : ℤ → ℚ} {h : ℕ → ℝ} {L s : ℝ} (hL : 0 < L) (hs : 0 < s) {M : ℕ}
    (hh : ∀ k, 1 ≤ k → k ≤ M → 0 ≤ h k ∧ h k ≤ 1)
    (hl : ∀ k < M, ((normOP N W (k + 1) / normOP N W k : ℚ) : ℝ) = h (k + 1) * (L / 2) ^ 2) :
    ∀ n ≤ M + 1, (2 * s / L) ^ n * aeval (L / 2 * (s + 1 / s)) (opPoly N W n) = cp h (s ^ 2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro _; simp [opPoly, cp]
    | 1 =>
      intro _
      simp only [opPoly, cp, prod_range_one, cf, aeval_X, pow_one]
      field_simp; ring
    | n + 2 =>
      intro hn
      have i0 := ih n (by omega) (by omega)
      have i1 := ih (n + 1) (by omega) (by omega)
      have hR := (cf_bounds (θ := s ^ 2) (sq_nonneg s) (n := n)
        fun k hk hk' => hh k hk (by omega)).1
      rw [cp_rec (by linarith), ← i0, ← i1, opPoly_succ, map_sub, map_mul, map_mul, aeval_X, aeval_C]
      have := hl n (by omega)
      rw [show (algebraMap ℚ ℝ) (normOP N W (n + 1) / normOP N W n) =
        ((normOP N W (n + 1) / normOP N W n : ℚ) : ℝ) from rfl, this]
      generalize aeval (L / 2 * (s + 1 / s)) (opPoly N W (n + 1)) = X1
      generalize aeval (L / 2 * (s + 1 / s)) (opPoly N W n) = X0
      rw [pow_succ, pow_succ]
      generalize (2 * s / L) ^ n = q
      field_simp; ring

/-- The norms in terms of the links. -/
theorem norm_prod {N : Finset ℤ} {W : ℤ → ℚ} {h : ℕ → ℝ} {L : ℝ} {M : ℕ}
    (h0 : ∀ k < M, normOP N W k ≠ 0)
    (hl : ∀ k < M, ((normOP N W (k + 1) / normOP N W k : ℚ) : ℝ) = h (k + 1) * (L / 2) ^ 2) :
    ∀ n ≤ M, ((normOP N W n : ℚ) : ℝ) = ((normOP N W 0 : ℚ) : ℝ) * ((L / 2) ^ n) ^ 2 *
      ∏ k ∈ range n, h (k + 1) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have a := hl n (by omega)
    have b : ((normOP N W n : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h0 n (by omega)
    push_cast at a
    rw [div_eq_iff b] at a
    rw [a, ih (by omega), prod_range_succ]; ring

/-! ### The values beyond the grid -/

theorem aeval_cast (p : ℚ[X]) (y : ℤ) : aeval (y : ℝ) p = ((p.eval (y : ℚ) : ℚ) : ℝ) := by
  have := aeval_algebraMap_apply ℝ (y : ℚ) p
  simpa using this

/-- Two representations have the same values at every real point. -/
theorem represents_values {b m a r : ℕ} (hr : r ≤ a) {x y : ℕ → ℝ} (hx : Represents b m a r x)
    (hy : Represents b m a r y) (ξ : ℝ) :
    ∑ i ∈ range (r + 1), (x i - y i) *
      (aeval ξ (opPoly (nodes b) (rayW b m) i) / √((normOP (nodes b) (rayW b m) i : ℚ) : ℝ)) *
      (aeval ξ (opPoly (nodes a) (rayZ a) (r - i)) / √((normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ)) =
      0 := by
  set P := fun i => (opPoly (nodes b) (rayW b m) i).map (algebraMap ℚ ℝ) with hP
  set Q := fun i => (opPoly (nodes a) (rayZ a) i).map (algebraMap ℚ ℝ) with hQ
  set p : ℝ[X] := ∑ i ∈ range (r + 1), C ((x i - y i) /
    √((normOP (nodes b) (rayW b m) i : ℚ) : ℝ) / √((normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ)) *
      (P i * Q (r - i)) with hp
  have ev : ∀ ξ : ℝ, p.eval ξ = ∑ i ∈ range (r + 1), (x i - y i) *
      (aeval ξ (opPoly (nodes b) (rayW b m) i) / √((normOP (nodes b) (rayW b m) i : ℚ) : ℝ)) *
      (aeval ξ (opPoly (nodes a) (rayZ a) (r - i)) /
        √((normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ)) := fun ξ => by
    rw [hp, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_mul, eval_C, hP, hQ]
    simp only [eval_map_algebraMap]
    ring
  rw [← ev]
  suffices p = 0 by rw [this, eval_zero]
  have hd : p.degree < ((a + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    have hi' : i ≤ r := by rw [mem_range] at hi; omega
    refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le (degree_mul_le _ _)).trans_lt ?_)
    rw [zero_add, hP, hQ]
    simp only [degree_map, opPoly_degree]
    exact_mod_cast (by omega : i + (r - i) < a + 1)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
    ((nodes a).map ⟨fun y : ℤ => (y : ℝ), Int.cast_injective⟩)
    (by rwa [card_map, card_nodes]) fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
  change p.eval (w : ℝ) = 0
  have e := (hx w hw).symm.trans (hy w hw)
  rw [ev]
  have hb : √((b : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine mul_left_cancel₀ hb ?_
  rw [mul_zero, ← sub_eq_zero.2 e, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_cast, aeval_cast, monicOP_eq_eval, monicOP_eq_eval]
  ring

end SharpSlope
