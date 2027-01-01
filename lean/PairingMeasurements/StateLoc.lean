/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy of a vector in one band (`loc_energy`), from the energy of `(1 + V) v` and the masses of the bands. The
cut-off is a function of `V`, and `W` is tridiagonal in the basis of `V`.
-/
import PairingMeasurements.StateMass

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings SectorRow Radial SectorDat PairingMeasurements.State HalfStrip Form

/-- A cut-off in the form of a positive tridiagonal matrix. -/
theorem cut_form {n : ℕ} {T : ℕ → ℕ → ℝ} (hT : ∀ i j, T i j = T j i) (hp : ∀ u : ℕ → ℂ, 0 ≤ (∑ i ∈ range n, star (u i) * ∑ j ∈ range n, (T i j : ℂ) * u j).re) {f : ℕ → ℝ} {F : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hF : ∀ i, 2 * f i ^ 2 ≤ F ^ 2) (w : ℕ → ℂ) :
    (∑ i ∈ range n, star ((f i : ℂ) * w i) * ∑ j ∈ range n, (T i j : ℂ) * ((f j : ℂ) * w j)).re ≤
      F ^ 2 * (∑ i ∈ range n, star (w i) * ∑ j ∈ range n, (T i j : ℂ) * w j).re + ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun i => √(F ^ 2 - f i ^ 2) := ⟨_, rfl⟩
  have h0 : ∀ i, 0 ≤ h i := fun i => by rw [hh]; exact Real.sqrt_nonneg _
  have h2 : ∀ i, h i ^ 2 = F ^ 2 - f i ^ 2 := fun i => by rw [hh]; exact Real.sq_sqrt (by nlinarith [hF i, sq_nonneg (f i)])
  have hfh : ∀ i, f i ≤ h i := fun i => by
    refine le_of_sq_le_sq ?_ (h0 i)
    rw [h2]; linarith [hF i]
  have hd : ∀ i j, (h i - h j) ^ 2 ≤ (f i - f j) ^ 2 := fun i j => by
    rcases eq_or_lt_of_le (add_nonneg (h0 i) (h0 j)) with e | e
    · have e1 : h i = 0 := by linarith [h0 i, h0 j]
      have e2 : h j = 0 := by linarith [h0 i, h0 j]
      rw [e1, e2, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · have e1 : (h i - h j) * (h i + h j) = -((f i - f j) * (f i + f j)) := by linear_combination h2 i - h2 j
      have e2 : (h i - h j) ^ 2 * (h i + h j) ^ 2 = (f i - f j) ^ 2 * (f i + f j) ^ 2 := by rw [← mul_pow, e1, neg_sq, mul_pow]
      have e3 : (f i + f j) ^ 2 ≤ (h i + h j) ^ 2 := pow_le_pow_left₀ (add_nonneg (hf i) (hf j)) (add_le_add (hfh i) (hfh j)) 2
      refine le_of_mul_le_mul_right ?_ (pow_pos e 2)
      rw [e2]; exact mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
  set X : ℕ → ℕ → ℝ := fun i j => (star (w i) * w j).re with hX
  have ex : ∀ g : ℕ → ℝ, (∑ i ∈ range n, star ((g i : ℂ) * w i) * ∑ j ∈ range n, (T i j : ℂ) * ((g j : ℂ) * w j)).re = ∑ i ∈ range n, ∑ j ∈ range n, T i j * (g i * g j) * X i j := fun g => by
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
    congr 1; push_cast; rw [Complex.star_def]; ring
  have e1 : (∑ i ∈ range n, star (w i) * ∑ j ∈ range n, (T i j : ℂ) * w j).re = ∑ i ∈ range n, ∑ j ∈ range n, T i j * X i j := by
    have := ex fun _ => 1
    simp only [Complex.ofReal_one, one_mul, mul_one] at this
    exact this
  have e2 := hp fun i => (h i : ℂ) * w i
  rw [ex] at e2
  rw [ex, e1]
  have hXb : ∀ i j, |X i j| ≤ (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2 := fun i j => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
  have h3 : ∀ i j, T i j * (f i * f j) * X i j ≤ F ^ 2 * (T i j * X i j) - T i j * (h i * h j) * X i j + (|T i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 + |T i j| * (f i - f j) ^ 2 * ‖w j‖ ^ 2) / 2 := fun i j => by
    have q1 : T i j * (f i * f j) * X i j = F ^ 2 * (T i j * X i j) - T i j * (h i * h j) * X i j - T i j * X i j * (((f i - f j) ^ 2 + (h i - h j) ^ 2) / 2) := by
      linear_combination (T i j * X i j / 2) * (h2 i + h2 j)
    have q2 : -(T i j * X i j * (((f i - f j) ^ 2 + (h i - h j) ^ 2) / 2)) ≤ |T i j| * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) * (f i - f j) ^ 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((f i - f j) ^ 2 + (h i - h j) ^ 2) / 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hXb i j) (abs_nonneg _)) (by linarith [hd i j]) (by positivity) (by positivity)
    rw [q1]; linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h3 i j).trans ?_
  have h4 : ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (f i - f j) ^ 2 * ‖w j‖ ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hT j i]; ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
  rw [h4]
  linarith

/-- `l (l + 1) + 1`. -/
def gl (l : ℝ) : ℝ := l * (l + 1) + 1

lemma gl_pos {l : ℝ} (hl : 0 ≤ l) : 0 < gl l := by unfold gl; positivity

/-- The cut-off at neighbouring labels. -/
lemma cut_step (k : ℕ) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (h : l' = l + 1 ∨ l = l' + 1) :
    ((hat k l / gl l - hat k l' / gl l') * gl l) ^ 2 ≤ if |Real.log (1 + l) - k| < 2 then 136 / (1 + l) ^ 2 else 0 := by
  have h1 := hat_step k hl hl' h
  have g1 := gl_pos hl
  have g2 := gl_pos hl'
  have e : (hat k l / gl l - hat k l' / gl l') * gl l = (hat k l - hat k l') + hat k l' * ((gl l' - gl l) / gl l') := by field_simp; ring
  have h2 : |(gl l' - gl l) / gl l'| ≤ 8 / (1 + l) := by
    rw [abs_div, abs_of_pos g2, div_le_div_iff₀ g2 (by linarith)]
    unfold gl
    rcases h with h | h
    · subst h
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · subst h
      rw [abs_of_nonpos (by nlinarith)]; nlinarith [sq_nonneg (l' - 1)]
  have hl2 : |Real.log (1 + l) - Real.log (1 + l')| ≤ 1 := by
    rcases h with h | h
    · have h2 := log_step (x := 1 + l) (by linarith)
      rw [h, abs_sub_comm, ← add_assoc, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith)))]
      exact h2.trans (by rw [div_le_one (by linarith)]; linarith)
    · have h2 := log_step (x := 1 + l') (by linarith)
      rw [h, ← add_assoc, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith)))]
      exact h2.trans (by rw [div_le_one (by linarith)]; linarith)
  rw [e]
  split_ifs at h1 ⊢ with hc
  · have h3 : (hat k l' * ((gl l' - gl l) / gl l')) ^ 2 ≤ 64 / (1 + l) ^ 2 := by
      rw [show (64 : ℝ) / (1 + l) ^ 2 = (8 / (1 + l)) ^ 2 by rw [div_pow]; norm_num]
      refine sq_le_sq' ?_ ?_ <;> [refine neg_le_of_abs_le ?_; refine le_of_abs_le ?_] <;>
      · rw [abs_mul, abs_of_nonneg (hat_nonneg _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _ _)).trans h2
    have h4 : 136 / (1 + l) ^ 2 = 2 * (4 / (1 + l) ^ 2) + 2 * (64 / (1 + l) ^ 2) := by ring
    rw [h4]
    nlinarith [sq_nonneg ((hat k l - hat k l') - hat k l' * ((gl l' - gl l) / gl l'))]
  · have h3 : hat k l' = 0 := by
      by_contra h0
      have h5 := abs_lt.1 (hat_supp h0)
      have h6 := abs_le.1 hl2
      exact hc (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h4 : hat k l = 0 := by
      by_contra h0
      exact hc ((hat_supp h0).trans one_lt_two)
    rw [h3, h4]; norm_num

lemma cas_op {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (pairCas a I K) v = op a I K (fun l => l * (l + 1)) v := by
  unfold op fn
  rw [show (fun l : ℝ => ((l * (l + 1) : ℝ) : ℂ)) = fun l : ℝ => (l : ℂ) * (l + 1) by funext l; push_cast; ring]
  exact congrArg (fun B => toEuclideanLin B v) (pairFun_cas a hIK).symm

/-- The form of the Casimir operator is a square. -/
lemma cas_form {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) (v : EuclideanSpace ℂ (SpinIndex a)) : (inner ℂ v (toEuclideanLin (pairCas a I K) v) : ℂ).re = ‖op a I K (fun l => √(l * (l + 1))) v‖ ^ 2 := by
  rw [cas_op hIK]
  change form a I K _ v = _
  unfold op
  rw [← form_sq]
  unfold form
  rw [fn_congr hIK (f := fun l => l * (l + 1)) (g := fun l => √(l * (l + 1)) * √(l * (l + 1))) fun x _ _ _ => (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (x : ℝ) / 2 * ((x : ℝ) / 2 + 1))).symm]

end PairingMeasurements.StateSite
