/-
The energy on the span of finitely many approximate eigenvectors with small overlaps.
-/
import PairingMeasurements.SpecNear

namespace PairingMeasurements.Spec

open Finset Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} {S : ℕ} {u : Fin S → V}

lemma coord_le (a : EuclideanSpace ℂ (Fin S)) (s : Fin S) : ‖a s‖ ≤ ‖a‖ := PiLp.norm_apply_le a s

/-- One row of the matrix of overlaps. -/
lemma comb_row {C : ℝ} (hg : ∀ s s', s ≠ s' → ‖inner ℂ (u s) (u s')‖ ≤ C) (hC : 0 ≤ C) (a : EuclideanSpace ℂ (Fin S)) (s : Fin S) : ‖inner ℂ (u s) (comb u a) - ((‖u s‖ ^ 2 : ℝ) : ℂ) * a s‖ ≤ S * (C * ‖a‖) := by
  rw [comb_apply, inner_sum, ← add_sum_erase _ _ (mem_univ s)]
  have e1 : inner ℂ (u s) (a s • u s) = ((‖u s‖ ^ 2 : ℝ) : ℂ) * a s := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]; push_cast; rfl
  rw [e1, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ s' ∈ univ.erase s, ‖inner ℂ (u s) (a s' • u s')‖ ≤ C * ‖a‖ := fun s' hs' => by
    rw [inner_smul_right, norm_mul, mul_comm]
    exact mul_le_mul (hg s s' (ne_of_mem_erase hs').symm) (coord_le a s') (norm_nonneg _) hC
  refine (sum_le_sum this).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := card_le_univ (univ.erase s)
  rw [Fintype.card_fin] at this; exact_mod_cast this

/-- The inner product with a combination. -/
lemma comb_inner (a : EuclideanSpace ℂ (Fin S)) (x : V) : (inner ℂ (comb u a) x).re = ∑ s, (star (a s) * inner ℂ (u s) x).re := by
  rw [comb_apply, sum_inner, Complex.re_sum]
  exact sum_congr rfl fun s _ => by rw [inner_smul_left]; rfl

lemma sum_coord (a : EuclideanSpace ℂ (Fin S)) {X : ℝ} {f : Fin S → ℂ} (hf : ∀ s, ‖f s‖ ≤ X) : |∑ s, (star (a s) * f s).re| ≤ S * (‖a‖ * X) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ s ∈ (univ : Finset (Fin S)), |(star (a s) * f s).re| ≤ ‖a‖ * X := fun s _ => (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, norm_star]; exact mul_le_mul (coord_le a s) (hf s) (norm_nonneg _) (norm_nonneg _))
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma comb_norm {C g : ℝ} (hg : ∀ s s', s ≠ s' → ‖inner ℂ (u s) (u s')‖ ≤ C) (hC : 0 ≤ C) (h1 : ∀ s, g ≤ ‖u s‖ ^ 2) (a : EuclideanSpace ℂ (Fin S)) : (g - S * (S * C)) * ‖a‖ ^ 2 ≤ ‖comb u a‖ ^ 2 := by
  have e : ‖comb u a‖ ^ 2 = ∑ s, ‖u s‖ ^ 2 * ‖a s‖ ^ 2 + ∑ s, (star (a s) * (inner ℂ (u s) (comb u a) - ((‖u s‖ ^ 2 : ℝ) : ℂ) * a s)).re := by
    have h := comb_inner (u := u) a (comb u a)
    have h2 : (inner ℂ (comb u a) (comb u a)).re = ‖comb u a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← h2, h, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have h3 : (star (a s) * (((‖u s‖ ^ 2 : ℝ) : ℂ) * a s)).re = ‖u s‖ ^ 2 * ‖a s‖ ^ 2 := by
      rw [show star (a s) * (((‖u s‖ ^ 2 : ℝ) : ℂ) * a s) = ((‖u s‖ ^ 2 : ℝ) : ℂ) * (a s * star (a s)) by ring, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [mul_sub, Complex.sub_re, h3]; ring
  have h4 := (abs_le.1 (sum_coord a (comb_row hg hC a))).1
  have h5 : g * ‖a‖ ^ 2 ≤ ∑ s, ‖u s‖ ^ 2 * ‖a s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]; exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h1 s) (sq_nonneg _)
  rw [e]; nlinarith

/-- **The energy on the span.** -/
theorem comb_form {C M X R : ℝ} {m : Fin S → ℝ} (hg : ∀ s s', s ≠ s' → ‖inner ℂ (u s) (u s')‖ ≤ C) (hC : 0 ≤ C) (hm : ∀ s, m s ≤ M) (hX : ∀ s, M - m s ≤ X) (hX0 : 0 ≤ X) (a : EuclideanSpace ℂ (Fin S))
    (hr : ∀ s, ‖inner ℂ (u s) (T (comb u a)) - m s * inner ℂ (u s) (comb u a)‖ ≤ R) :
    (inner ℂ (comb u a) (T (comb u a))).re - M * ‖comb u a‖ ^ 2 ≤ S * (‖a‖ * (R + X * (S * (C * ‖a‖)))) := by
  let f : Fin S → ℂ := fun s => (inner ℂ (u s) (T (comb u a)) - m s * inner ℂ (u s) (comb u a)) + ((m s - M : ℝ) : ℂ) * (inner ℂ (u s) (comb u a) - ((‖u s‖ ^ 2 : ℝ) : ℂ) * a s)
  have hf : ∀ s, ‖f s‖ ≤ R + X * (S * (C * ‖a‖)) := fun s => by
    refine (norm_add_le _ _).trans (add_le_add (hr s) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hm s])]
    exact mul_le_mul (hX s) (comb_row hg hC a s) (norm_nonneg _) hX0
  have h2 : (inner ℂ (comb u a) (comb u a)).re = ‖comb u a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h2, comb_inner, comb_inner, mul_sum, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun s _ => ?_) ((le_abs_self _).trans (sum_coord a hf))
  have h3 : (star (a s) * f s).re = (star (a s) * inner ℂ (u s) (T (comb u a))).re - M * (star (a s) * inner ℂ (u s) (comb u a)).re + (M - m s) * ‖u s‖ ^ 2 * ‖a s‖ ^ 2 := by
    have e : star (a s) * f s = star (a s) * inner ℂ (u s) (T (comb u a)) - (M : ℂ) * (star (a s) * inner ℂ (u s) (comb u a)) + (((M - m s) * ‖u s‖ ^ 2 : ℝ) : ℂ) * (a s * star (a s)) := by
      simp only [f]; push_cast; ring
    rw [e, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h3]
  have : 0 ≤ (M - m s) * ‖u s‖ ^ 2 * ‖a s‖ ^ 2 := mul_nonneg (mul_nonneg (by linarith [hm s]) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- The span has the full dimension. -/
lemma comb_dim (h : ∀ a, comb u a = 0 → a = 0) : finrank ℂ (LinearMap.range (comb u)) = S := by
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 h)), finrank_euclideanSpace_fin]

end PairingMeasurements.Spec
