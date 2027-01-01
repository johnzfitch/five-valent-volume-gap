/-
The forward half of "Completeness of Separation", infinity: the coefficients `B` and `A₊` exist, and their columns are null for a square integrable form.
-/
import Separation.InfTail

namespace Separation.InfZ

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Rep ComplexConjugate Matrix

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The two recessive solutions. -/
structure Two (m n lam ρ : ℝ) (E : ℂ) (U V : ℂ → ℂ) : Prop where
  sU : Sol Hp (fun w => coeff m n lam ρ w + E) U
  sV : Sol Hp (fun w => coeff m n lam ρ w + E) V
  tU : Tail ρ (1 : ℝ) {w | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} U fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ))
  tV : Tail ρ (-1 : ℝ) {w | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} V fun w => outFactor (-(lam / 2)) (w + (Real.log ρ - Real.pi * I : ℂ))
  wr : ∃ w ∈ Hp, LinearTest.wr V U w ≠ 0

lemma e1 (hρ : 0 < ρ) : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [← ofReal_exp, Real.exp_log hρ]; simp
lemma e2 (hρ : 0 < ρ) : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by
  rw [exp_sub, ← ofReal_exp, Real.exp_log hρ, exp_pi_mul_I]; push_cast; ring
lemma r1 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
lemma r2 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp

theorem exists_two (hρ : 0 < ρ) (m n lam : ℝ) (E : ℂ) : ∃ U V, Two m n lam ρ E U V := by
  obtain ⟨U, hU, tU⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := lam / 2) (r1 (ρ := ρ)) (e1 hρ) (by norm_num) (by ring)
  obtain ⟨V, hV, tV⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := -(lam / 2)) (r2 (ρ := ρ)) (e2 hρ) (by norm_num) (by ring)
  refine ⟨U, V, hU, hV, tU, tV, ?_⟩
  obtain ⟨w, hw, h⟩ := tU.wr_ne hρ tV (t := 0) fun w hw => ⟨by
    rw [mem_ofPred_eq, add_im, ofReal_im, add_zero, hw, abs_zero]; exact Real.pi_pos.le, by
    rw [mem_ofPred_eq, show (w + (Real.log ρ - Real.pi * I : ℂ)).im = w.im - Real.pi by simp; ring, hw, zero_sub, abs_neg, abs_of_pos Real.pi_pos]⟩
  refine ⟨w, hw, fun h2 => h ?_⟩
  unfold LinearTest.wr at *; linear_combination -h2

/-- The factor of `V` on the real axis. -/
noncomputable def kv (lam : ℝ) : ℂ := exp ((-(lam / 2 : ℝ) + 1) / 2 * (Real.pi * I))
lemma kv_ne (lam : ℝ) : kv lam ≠ 0 := exp_ne_zero _

lemma grow_eq (hρ : 0 < ρ) (lam x : ℝ) : ((Real.exp (ρ * Real.exp x / 8) * (ρ * Real.exp x / 4) ^ ((lam / 2 - 1) / 2) : ℝ) : ℂ) =
    exp (ρ * Real.exp x / 8 + (lam / 2 - 1) / 2 * (x + Real.log ρ - Real.log 4)) := by
  have hx := Real.exp_pos x
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by norm_num), Real.log_mul hρ.ne' hx.ne', Real.log_exp, ← Real.exp_add, ofReal_exp]
  congr 1; push_cast; ring

lemma out_U (hρ : 0 < ρ) (lam : ℝ) (w : ℂ) : outFactor (lam / 2) (w + (Real.log ρ : ℂ)) = exp (ρ * exp w / 8 + (lam / 2 + 1) / 2 * (w + Real.log ρ - Real.log 4)) := by
  unfold outFactor; rw [show exp (w + (Real.log ρ : ℂ)) = ρ * exp w by rw [exp_add, e1 hρ]; push_cast; ring]; congr 1; push_cast; ring
lemma out_V (hρ : 0 < ρ) (lam : ℝ) (w : ℂ) : outFactor (-(lam / 2)) (w + (Real.log ρ - Real.pi * I : ℂ)) =
    exp (-(ρ * exp w / 8) + (-(lam / 2) + 1) / 2 * (w + Real.log ρ - Real.pi * I - Real.log 4)) := by
  unfold outFactor; rw [show exp (w + (Real.log ρ - Real.pi * I : ℂ)) = -(ρ * exp w) by rw [exp_add, e2 hρ]; push_cast; ring]; congr 1; push_cast; ring

variable {U V : ℂ → ℂ} (T : Two m n lam ρ E U V)
include T

/-- The coefficients of the growing solution at `t = 0`. -/
theorem grows (hρ : 0 < ρ) : GrowsLike lam ρ V (kv lam) ∧ GrowsLike lam ρ U 0 := by
  constructor
  · have h := (tail_lim T.tV (p := 0) fun x => by simp [abs_of_pos Real.pi_pos]).mul_const (kv lam)
    rw [one_mul] at h
    refine h.congr fun x => ?_
    rw [add_zero, out_V hρ, grow_eq hρ, kv, div_eq_mul_inv (V x), ← Complex.exp_neg, mul_assoc, ← exp_add]
    congr 2
    rw [ofReal_exp]; push_cast; ring
  · have h := (tail_lim T.tU (p := 0) fun x => by simp [Real.pi_pos.le]).mul (exp_zero_lim (by positivity : 0 < ρ / 4) (-(lam / 2)) (-(lam / 2) * (Real.log ρ - Real.log 4)))
    rw [one_mul] at h
    refine h.congr fun x => ?_
    rw [add_zero, out_U hρ, grow_eq hρ, div_eq_mul_inv (U x), ← Complex.exp_neg, mul_assoc, ← exp_add]
    congr 2
    push_cast; ring

/-- The coefficients of the growing solution at `t = π`. -/
theorem uppers (hρ : 0 < ρ) : UpperCoeff lam ρ U 1 ∧ UpperCoeff lam ρ V 0 := by
  have hl : ((Real.log (ρ / 4) : ℝ) : ℂ) = Real.log ρ - Real.log 4 := by rw [Real.log_div hρ.ne' (by norm_num)]; push_cast; ring
  have hx : ∀ x : ℝ, exp (x + Real.pi * I) = -(Real.exp x : ℂ) := fun x => by rw [exp_add, exp_pi_mul_I, ofReal_exp]; ring
  constructor
  · have h := tail_lim T.tU (p := Real.pi * I) fun x => by simp [abs_of_pos Real.pi_pos]
    refine h.congr fun x => ?_
    rw [out_U hρ, div_eq_mul_inv (U _), ← Complex.exp_neg, hx, hl]
    congr 2
    ring
  · have h := (tail_lim T.tV (p := Real.pi * I) fun x => by simp [Real.pi_pos.le]).mul (exp_zero_lim (by positivity : 0 < ρ / 4) (lam / 2) (lam / 2 * (Real.log ρ - Real.log 4) + (lam / 2 + 1) / 2 * (Real.pi * I)))
    rw [one_mul] at h
    refine h.congr fun x => ?_
    rw [out_V hρ, div_eq_mul_inv (V _), ← Complex.exp_neg, hx, hl, mul_assoc, ← exp_add]
    congr 2
    push_cast; ring

omit T in
/-- A form in a large and a small solution is bounded below. -/
lemma low {P Q : Fin 2 → ℂ} (hP : bf C P P ≠ 0) : ∃ R : ℝ, ∀ x y : ℂ, R ≤ ‖x‖ → y ≠ 0 → ‖y‖ ≤ 1 → ‖bf C P P‖ / 2 ≤ ‖bf C (fun a => P a * x + Q a * y) fun a => P a * x + Q a * y‖ := by
  have hP0 : 0 < ‖bf C P P‖ := norm_pos_iff.2 hP
  set M := ‖bf C P Q‖ + ‖bf C Q P‖ + ‖bf C Q Q‖ with hM
  refine ⟨max 1 (2 * M / ‖bf C P P‖), fun x y h1 h2 h3 => ?_⟩
  have hy : 0 < ‖y‖ := norm_pos_iff.2 h2
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans h1
  have hz : ‖x‖ ≤ ‖x / y‖ := by rw [norm_div, le_div_iff₀ hy]; exact mul_le_of_le_one_right (norm_nonneg _) h3
  have g2 : 2 * M ≤ ‖x / y‖ * ‖bf C P P‖ := by rw [← div_le_iff₀ hP0]; exact ((le_max_right _ _).trans h1).trans hz
  have hfl := CornerZ.form_low (A := bf C P P) hM (hx1.trans hz) g2
  have e : bf C (fun a => P a * x + Q a * y) (fun a => P a * x + Q a * y) =
      conj y * y * (conj (x / y) * (x / y) * bf C P P + conj (x / y) * bf C P Q + x / y * bf C Q P + bf C Q Q) := by
    obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
    rw [mul_div_cancel_right₀ _ h2]
    simp only [bf_eq, map_add, map_mul]; ring
  rw [e, norm_mul, norm_mul, RCLike.norm_conj]
  calc ‖bf C P P‖ / 2 ≤ ‖x‖ ^ 2 * ‖bf C P P‖ / 2 := by have : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx1; nlinarith
    _ = ‖y‖ * ‖y‖ * (‖x / y‖ ^ 2 * ‖bf C P P‖ / 2) := by rw [norm_div]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfl (by positivity)

/-- **Nullity at infinity.** -/
theorem null_inf (hρ : 0 < ρ) {P Q : Fin 2 → ℂ} (hF : ∀ a, ∀ w ∈ Hp, F a w = P a * V w + Q a * U w) {X : ℝ}
    (hi : IntegrableOn (fun p : ℝ × ℝ => ‖fm C F (p.1 + p.2 * I)‖ ^ 2) (Ioi X ×ˢ Ioo 0 Real.pi)) : bf C P P = 0 ∧ bf C Q Q = 0 := by
  have hpi := Real.pi_pos
  have him : ∀ s t : ℝ, (s + t * I : ℂ).im = t ∧ (s + t * I : ℂ).re = s := fun s t => by simp
  have mU : ∀ s t : ℝ, 0 < t → t < Real.pi → (s + t * I : ℂ) ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} := fun s t a b => by
    rw [mem_ofPred_eq, add_im, ofReal_im, add_zero, (him s t).1, abs_of_pos a]; exact b.le
  have mV : ∀ s t : ℝ, 0 < t → t < Real.pi → (s + t * I : ℂ) ∈ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} := fun s t a b => by
    rw [mem_ofPred_eq, show ((s + t * I : ℂ) + (Real.log ρ - Real.pi * I : ℂ)).im = t - Real.pi by simp; ring, abs_le]; constructor <;> linarith
  constructor
  · by_contra hP
    obtain ⟨R, hR⟩ := low (Q := Q) hP
    obtain ⟨X₁, h1⟩ := big hρ r2 (e2 hρ) T.tV R
    obtain ⟨X₂, h2⟩ := small hρ r1 (e1 hρ) T.tU
    have hP0 : 0 < ‖bf C P P‖ := norm_pos_iff.2 hP
    refine NonInt.strip (X := max (max X 1) (max X₁ X₂)) (t₁ := 0) (t₂ := Real.pi / 3) (κ := (‖bf C P P‖ / 2) ^ 2) (by positivity) (by positivity)
      (hi.mono_set (prod_mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _))) (Ioo_subset_Ioo_right (by linarith)))) fun s t a1 a2 a3 => ?_
    have b1 : 1 < s := ((le_max_right X 1).trans (le_max_left _ _)).trans_lt a1
    have b2 : X₁ < s := ((le_max_left X₁ X₂).trans (le_max_right _ _)).trans_lt a1
    have b3 : X₂ < s := ((le_max_right X₁ X₂).trans (le_max_right _ _)).trans_lt a1
    have hc : 1 / 2 ≤ Real.cos t := by rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi a2.le (by linarith) a3.le
    have k1 := h1 _ (mV s t a2 (by linarith)) (by rw [(him s t).2]; exact b2.le) (by rw [(him s t).1]; linarith)
    obtain ⟨k2, k3⟩ := h2 _ (mU s t a2 (by linarith)) (by rw [(him s t).2]; exact b3.le) (by rw [(him s t).1]; linarith)
    have hm : (s + t * I : ℂ) ∈ Hp := by simpa [Hp] using b1
    have := hR _ _ k1 k2 k3
    unfold fm
    simp only [hF _ _ hm]
    gcongr
  · by_contra hP
    obtain ⟨R, hR⟩ := low (Q := P) hP
    obtain ⟨X₁, h1⟩ := big hρ r1 (e1 hρ) T.tU R
    obtain ⟨X₂, h2⟩ := small hρ r2 (e2 hρ) T.tV
    have hP0 : 0 < ‖bf C Q Q‖ := norm_pos_iff.2 hP
    refine NonInt.strip (X := max (max X 1) (max X₁ X₂)) (t₁ := Real.pi - Real.pi / 3) (t₂ := Real.pi) (κ := (‖bf C Q Q‖ / 2) ^ 2) (by linarith) (by positivity)
      (hi.mono_set (prod_mono (Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _))) (Ioo_subset_Ioo_left (by linarith)))) fun s t a1 a2 a3 => ?_
    have b1 : 1 < s := ((le_max_right X 1).trans (le_max_left _ _)).trans_lt a1
    have b2 : X₁ < s := ((le_max_left X₁ X₂).trans (le_max_right _ _)).trans_lt a1
    have b3 : X₂ < s := ((le_max_right X₁ X₂).trans (le_max_right _ _)).trans_lt a1
    have hc : Real.cos t ≤ -(1 / 2) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) a3.le a2.le
    have k1 := h1 _ (mU s t (by linarith) a3) (by rw [(him s t).2]; exact b2.le) (by rw [(him s t).1]; linarith)
    obtain ⟨k2, k3⟩ := h2 _ (mV s t (by linarith) a3) (by rw [(him s t).2]; exact b3.le) (by rw [(him s t).1]; linarith)
    have hm : (s + t * I : ℂ) ∈ Hp := by simpa [Hp] using b1
    have := hR _ _ k1 k2 k3
    unfold fm
    simp only [hF _ _ hm, add_comm (P _ * _)]
    gcongr

end Separation.InfZ
