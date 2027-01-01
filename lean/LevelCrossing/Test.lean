/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 3.1: two real equations for the ordinary eigenvalue `E` give the singular value `4 Im E`.
-/
import LevelCrossing.Grow

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser Filter Topology HalfStrip

/-- A real root `s` of `s - 1/s = k` with `0 < |s| < 1`. -/
theorem exists_root {k : ℝ} (hk : k ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ |s| < 1 ∧ s * s - 1 = k * s := by
  set r := √(k ^ 2 + 4) with hr
  have h1 : r * r = k ^ 2 + 4 := Real.mul_self_sqrt (by positivity)
  have h2 : 2 < r := by rw [hr]; exact Real.lt_sqrt_of_sq_lt (by have := sq_pos_of_ne_zero hk; linarith)
  rcases lt_or_gt_of_ne hk with h | h
  · refine ⟨(k + r) / 2, ?_, ?_, ?_⟩
    · intro h3; nlinarith
    · rw [abs_lt]; constructor <;> nlinarith
    · linear_combination h1 / 4
  · refine ⟨(k - r) / 2, ?_, ?_, ?_⟩
    · intro h3; nlinarith
    · rw [abs_lt]; constructor <;> nlinarith
    · linear_combination h1 / 4

/-- The multipliers `± i e^(-πp)` in the form of the linear test. -/
theorem exists_mult {s : ℝ} (h0 : s ≠ 0) (h1 : |s| < 1) : ∃ (R : ℕ) (p : ℝ), 0 < R ∧ R % 2 = 1 ∧ 0 < p ∧ exp (Real.pi * I * (R / 2 + p * I)) = I * s := by
  have hpi := Real.pi_pos
  have ha : 0 < |s| := abs_pos.2 h0
  have hp : 0 < -Real.log |s| / Real.pi := div_pos (neg_pos.2 (Real.log_neg ha h1)) hpi
  have key : ∀ R : ℕ, exp (Real.pi * I * (R / 2 + (-Real.log |s| / Real.pi : ℝ) * I)) = exp (R * (Real.pi / 2 * I)) * |s| := fun R => by
    have hc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have h2 : ((|s| : ℝ) : ℂ) = exp (Real.log |s| : ℝ) := by rw [← ofReal_exp, Real.exp_log ha]
    rw [h2, ← exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination -2 * (Real.log |s| : ℂ) * I_sq
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨3, _, by norm_num, by norm_num, hp, ?_⟩
    rw [key, exp_nat_mul, exp_pi_div_two_mul_I, abs_of_neg h]
    push_cast; linear_combination -(s : ℂ) * I * I_sq
  · refine ⟨1, _, by norm_num, by norm_num, hp, ?_⟩
    rw [key, exp_nat_mul, exp_pi_div_two_mul_I, abs_of_pos h, pow_one]

theorem real_of_re {z : ℂ} (h : z.re = 0) : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [h]

/-- **The criterion**: two real equations give a singular value. -/
theorem singular_of {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {E A B C F L : ℂ} (hE : 0 < E.im)
    (ha : ‖pA E ((c ^ 2 : ℝ) : ℂ)‖ ≤ 1) (hD : ‖pD ((c ^ 2 : ℝ) : ℂ)‖ ≤ 1) (hH : ‖pH ((c ^ 2 : ℝ) : ℂ)‖ ≤ 1) (ha0 : pA E ((c ^ 2 : ℝ) : ℂ) ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    {U V : ℂ → ℂ} (hU : Sol P0 (cf E ((c ^ 2 : ℝ) : ℂ)) U) (hV : Sol P0 (cf E ((c ^ 2 : ℝ) : ℂ)) V)
    (eU : Set.EqOn U (fun w => pw w * fU (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ)) w) (Bx (7 / 5) 0 (1 / 10)))
    (eV : Set.EqOn V (fun w => pw w * fV (pA E ((c ^ 2 : ℝ) : ℂ)) (pD ((c ^ 2 : ℝ) : ℂ)) (pH ((c ^ 2 : ℝ) : ℂ)) w) (Bx (7 / 5) 0 (1 / 10)))
    (hm : ∀ x μ : ℂ, -I * (C - Real.pi * I * pA E ((c ^ 2 : ℝ) : ℂ) * A + x * A) = μ * (C + Real.pi * I * pA E ((c ^ 2 : ℝ) : ℂ) * A + x * A) →
        I * (F - Real.pi * I * pA E ((c ^ 2 : ℝ) : ℂ) * B + x * B) = μ * (F + Real.pi * I * pA E ((c ^ 2 : ℝ) : ℂ) * B + x * B) →
          ∀ w ∈ P0, V (w + 2 * Real.pi * I) + x * U (w + 2 * Real.pi * I) = μ * (V w + x * U w))
    (hW : wr U V 2 ≠ 0) (hL : Tendsto (fun x : ℝ => V x / U x) atTop (𝓝 L)) (hne : ∀ᶠ x : ℝ in atTop, U x ≠ 0)
    (e1 : ((F / B - C / A) / pA E ((c ^ 2 : ℝ) : ℂ)).re = 0) (e1' : F / B ≠ C / A) (e2 : ((L - C / A) / pA E ((c ^ 2 : ℝ) : ℂ)).re = 0) :
    IsSingular (stripGraph (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) c (Even 1)) (4 * E.im) := by
  set ρ : ℝ := c ^ 2 with hρ
  set a := pA E (ρ : ℂ) with haa
  obtain ⟨β, hβ0, gU, gV⟩ := grows (by positivity) (by rw [hρ]; exact pow_le_one₀ hc.le hc1) hU hV hW hL hne
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, F / B - C / A = I * τ * a := ⟨_, by rw [← real_of_re e1, div_mul_cancel₀ _ ha0]⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, L - C / A = I * ν * a := ⟨_, by rw [← real_of_re e2, div_mul_cancel₀ _ ha0]⟩
  have hτ0 : τ ≠ 0 := fun h => e1' (sub_eq_zero.1 (by rw [hτ, h]; simp))
  have hpi := Real.pi_pos
  obtain ⟨s, hs0, hs1, hs⟩ := exists_root (k := -(4 * Real.pi / τ)) (neg_ne_zero.2 (div_ne_zero (by positivity) hτ0))
  obtain ⟨R, p, hR0, hR, hp, hexp⟩ := exists_mult hs0 hs1
  have hs' : τ * (s * s - 1) = -(4 * Real.pi) * s := by rw [hs]; field_simp
  -- the solution for a root `s`
  let ξ : ℝ → ℂ := fun s => Real.pi * I * a * ((1 - s) / (1 + s) : ℝ)
  have sol : ∀ s : ℝ, s ≠ 1 → s ≠ -1 → τ * (s * s - 1) = -(4 * Real.pi) * s →
      ∀ w ∈ P0, V (w + 2 * Real.pi * I) + (ξ s - C / A) * U (w + 2 * Real.pi * I) = I * s * (V w + (ξ s - C / A) * U w) := by
    intro s h1 h2 h3
    have k1 : (1 + s : ℂ) ≠ 0 := by
      have : 1 + s ≠ 0 := fun h => h2 (by linarith)
      exact_mod_cast this
    have k2 : (1 - s : ℂ) ≠ 0 := by
      have : 1 - s ≠ 0 := fun h => h1 (by linarith)
      exact_mod_cast this
    have k3 : (τ : ℂ) * (s * s - 1) = -(4 * Real.pi) * s := by exact_mod_cast h3
    have eC : C = C / A * A := (div_mul_cancel₀ _ hA).symm
    have eF : F = (I * τ * a + C / A) * B := by rw [← hτ, sub_add_cancel, div_mul_cancel₀ _ hB]
    have eξ : ξ s * (1 + s) = Real.pi * I * a * (1 - s) := by simp only [ξ]; push_cast; field_simp
    refine hm _ _ ?_ ?_
    · linear_combination (-I * A) * eξ + (-I - I * s) * eC
    · rw [eF]
      refine mul_right_cancel₀ k1 ?_
      linear_combination (I * B * (1 - s)) * eξ - (I * I * a * B) * k3
  have hsq : s * s < 1 := by nlinarith [abs_mul_abs_self s, abs_nonneg s]
  have n1 : s ≠ 1 := by rintro rfl; norm_num at hsq
  have n2 : s ≠ -1 := by rintro rfl; norm_num at hsq
  have t1 : -1 / s ≠ 1 := fun h => n2 (by field_simp at h; linarith)
  have t2 : -1 / s ≠ -1 := fun h => n1 (by field_simp at h; linarith)
  have t3 : τ * (-1 / s * (-1 / s) - 1) = -(4 * Real.pi) * (-1 / s) := by field_simp; linear_combination -hs'
  have S1 := sol s n1 n2 hs'
  have S2 := sol _ t1 t2 t3
  set κ : ℂ := -(√2 / 2 : ℝ) with hκ
  have mk : ∀ x : ℂ, IsSol (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) (c ^ 2) E fun w => κ * (V w + x * U w) := fun x => by
    have h := (hV.comb hU isOpen_P0 κ (κ * x)).congr_coeff fun w _ => (cf_coeff E ρ w).symm
    have h2 := h.congr isOpen_P0 (g := fun w => κ * (V w + x * U w)) fun w _ => by ring
    refine ⟨h2.1, fun w hw => ?_⟩
    rw [h2.2 w hw]; push_cast; rfl
  have gr : ∀ x : ℂ, GrowsLike (3 : ℤ) (c ^ 2) (fun w => κ * (V w + x * U w)) (κ * (L * β + x * β)) := fun x => by
    have h := ((gV.add (gU.const_mul x)).const_mul κ)
    unfold GrowsLike
    refine h.congr fun y => ?_
    rw [← hρ, show (((3 : ℤ) : ℝ)) = 3 by norm_num]
    ring
  have mult : ∀ (s : ℝ) (μ x : ℂ), μ = I * s → (∀ w ∈ P0, V (w + 2 * Real.pi * I) + x * U (w + 2 * Real.pi * I) = I * s * (V w + x * U w)) →
      HasMultiplier μ fun w => κ * (V w + x * U w) := fun s μ x h1 h2 w hw => by
    change κ * _ = _
    rw [h2 w hw, h1]; ring
  have hexp' : exp (-(Real.pi * I * (R / 2 + p * I))) = I * ((-1 / s : ℝ) : ℂ) := by
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
    rw [exp_neg, hexp]
    rw [inv_eq_iff_eq_inv]
    push_cast
    field_simp
    linear_combination I_sq
  have sg1 := singular (E := E) (ρ := (ρ : ℂ)) ha hD hH eU eV (ξ s - C / A)
  have sg2 := singular (E := E) (ρ := (ρ : ℂ)) ha hD hH eU eV (ξ (-1 / s) - C / A)
  refine linear_test (m := 1) (dn := 1) (lam := 3) (by norm_num) hc hR0 hR hp hE (mk _) (mk _) (mult s _ _ hexp S1) (mult _ _ _ hexp' S2)
    sg1 sg2 (gr _) (gr _) ?_
  have hB : ∀ s : ℝ, κ * (L * β + (ξ s - C / A) * β) = I * (κ * a * β) * ((ν + Real.pi * ((1 - s) / (1 + s)) : ℝ) : ℂ) := fun s => by
    simp only [ξ]; push_cast; linear_combination (κ * β) * hν
  rw [hB, hB, map_mul, conj_ofReal]
  have : ∀ (z : ℂ) (x y : ℝ), (z * x * (starRingEnd ℂ z * y)).im = 0 := fun z x y => by
    rw [show z * x * (starRingEnd ℂ z * y) = ((normSq z * x * y : ℝ) : ℂ) by push_cast; rw [← mul_conj]; ring, ofReal_im]
  exact this _ _ _

end LevelCrossing.Loc
