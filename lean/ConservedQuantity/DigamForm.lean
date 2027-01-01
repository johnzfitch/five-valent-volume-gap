/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 2: the form of `ψ(1 + l) + ψ(1 + k) - τ` in one sector: bounds for its bilinear form, the exact waves
(`form_wave`), and the far part (`form_far`).
-/
import ConservedQuantity.DigamKernel
import PairingMeasurements.WaveEst

namespace ConservedQuantity.Digam

open Finset PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave SectorRow

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

/-- The bilinear form of `ψ(1 + l) + ψ(1 + k) - τ`. -/
noncomputable def Bd (D : Dat) (P : ℕ → ℕ → ℝ) (τ : ℝ) (v z : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range D.n, (dg (1 + D.ell i) : ℂ) * (v i * z i) + ∑ κ ∈ range D.n, (dg (1 + D.kay κ) : ℂ) * (tv D P v κ * tv D P z κ) - τ * ∑ i ∈ range D.n, v i * z i

/-- The norm. -/
noncomputable def nr (D : Dat) (v : ℕ → ℂ) : ℝ := √(∑ i ∈ range D.n, ‖v i‖ ^ 2)

lemma nr_nonneg (v : ℕ → ℂ) : 0 ≤ nr D v := Real.sqrt_nonneg _

lemma nr_tv (h : D.Sys (wgt D) P) (v : ℕ → ℂ) : nr D (tv D P v) = nr D v := by
  unfold nr; congr 1; exact om_isometry h v

/-- Cauchy's inequality with a bounded factor. -/
lemma cs {a v z : ℕ → ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i < D.n, v i ≠ 0 → z i ≠ 0 → ‖a i‖ ≤ K) : ‖∑ i ∈ range D.n, a i * (v i * z i)‖ ≤ K * (nr D v * nr D z) := by
  have h1 : ∀ i ∈ range D.n, ‖a i * (v i * z i)‖ ≤ K * (‖v i‖ * ‖z i‖) := fun i hi => by
    rw [norm_mul, norm_mul]
    by_cases h0 : v i = 0
    · rw [h0, norm_zero, zero_mul, mul_zero, mul_zero]
    by_cases h2 : z i = 0
    · rw [h2, norm_zero, mul_zero, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (h i (mem_range.1 hi) h0 h2) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hK

lemma cs_one (v z : ℕ → ℂ) : ‖∑ i ∈ range D.n, v i * z i‖ ≤ nr D v * nr D z := by
  have := cs (D := D) (a := fun _ => 1) (v := v) (z := z) zero_le_one fun i _ _ _ => by simp
  simpa using this

lemma Bd_add (τ : ℝ) (v x y : ℕ → ℂ) : Bd D P τ v (fun i => x i + y i) = Bd D P τ v x + Bd D P τ v y := by
  unfold Bd
  simp only [tv_add, mul_add, sum_add_distrib]; ring

lemma Bd_smul (τ : ℝ) (c : ℂ) (v x : ℕ → ℂ) : Bd D P τ v (fun i => c * x i) = c * Bd D P τ v x := by
  have e : ∀ (a u w : ℂ), a * (u * (c * w)) = c * (a * (u * w)) := fun a u w => by ring
  have e' : ∀ u w : ℂ, u * (c * w) = c * (u * w) := fun u w => by ring
  unfold Bd
  simp only [tv_smul, e', ← mul_sum]; ring

/-- `0 ≤ log (1 + x) - ψ(1 + x) ≤ 1 / (1 + x)`. -/
lemma gap_bounds {x : ℝ} (hx : 0 ≤ x) : |Real.log (1 + x) - dg (1 + x)| ≤ 1 / (1 + x) := by
  obtain ⟨h1, h2⟩ := lg_bounds (x := 1 + x) (by linarith)
  have : 0 ≤ 1 / (2 * (1 + x)) := by positivity
  rw [abs_le]; constructor
  · have : 0 ≤ 1 / (1 + x) := by positivity
    linarith
  · linarith

lemma dg_abs {x N : ℝ} (hx : 0 ≤ x) (hN : 1 + x ≤ N) : |dg (1 + x)| ≤ Real.log N + 1 := by
  have h := gap_bounds hx
  have h1 : 1 / (1 + x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h3 := Real.log_le_log (by linarith) hN
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The crude bound. -/
lemma form_crude (h : D.Sys (wgt D) P) {τ N : ℝ} (hN : ∀ i < D.n, 0 ≤ D.ell i ∧ 1 + D.ell i ≤ N) (hN' : ∀ κ < D.n, 0 ≤ D.kay κ ∧ 1 + D.kay κ ≤ N) (v z : ℕ → ℂ) :
    ‖Bd D P τ v z‖ ≤ (2 * (Real.log N + 1) + |τ|) * (nr D v * nr D z) := by
  have hl : 0 ≤ Real.log N + 1 := (abs_nonneg _).trans (dg_abs (hN 0 D.hn).1 (hN 0 D.hn).2)
  have h1 := cs (D := D) (a := fun i => (dg (1 + D.ell i) : ℂ)) (v := v) (z := z) hl fun i hi _ _ => by
    rw [Complex.norm_real]; exact dg_abs (hN i hi).1 (hN i hi).2
  have h2 := cs (D := D) (a := fun κ => (dg (1 + D.kay κ) : ℂ)) (v := tv D P v) (z := tv D P z) hl fun i hi _ _ => by
    rw [Complex.norm_real]; exact dg_abs (hN' i hi).1 (hN' i hi).2
  rw [nr_tv h, nr_tv h] at h2
  have h3 := mul_le_mul_of_nonneg_left (cs_one (D := D) v z) (abs_nonneg τ)
  unfold Bd
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) (le_of_eq_of_le (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]) h3)).trans (le_of_eq (by ring)))

/-- The second part of the form by the matrix. -/
lemma second_mat (v z : ℕ → ℂ) : ∑ κ ∈ range D.n, (dg (1 + D.kay κ) : ℂ) * (tv D P v κ * tv D P z κ) = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (mat D P i j : ℂ) * (v i * z j) := by
  have h1 : ∀ κ, (dg (1 + D.kay κ) : ℂ) * (tv D P v κ * tv D P z κ) = ∑ i ∈ range D.n, ∑ j ∈ range D.n, ((om D P i κ * dg (1 + D.kay κ) * om D P j κ : ℝ) : ℂ) * (v i * z j) := fun κ => by
    unfold tv
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by push_cast; ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold mat
  rw [← sum_mul]; push_cast; rfl

lemma harm (n : ℕ) (hn : 0 < n) : ∑ i ∈ range n, 1 / (1 + (i : ℝ)) ≤ 2 + Real.log n := by
  refine (harmonic_bounds n).2.trans ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (1 + n) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul two_ne_zero (by positivity)] at h1
  have := Real.log_two_lt_d9
  linarith

/-- **The far part.** -/
theorem form_far {al : ℝ} (hal : D.al = al) (h : D.Sys (wgt D) P) (hs : D.sig = D.al + 1) {τ Λ : ℝ} (hΛ : 2 ≤ Λ) {v z : ℕ → ℂ}
    (hf : ∀ i < D.n, ∀ j < D.n, v i ≠ 0 → z j ≠ 0 → Λ * (1 + j) ≤ 1 + (i : ℝ) ∨ Λ * (1 + i) ≤ 1 + (j : ℝ)) :
    ‖Bd D P τ v z‖ ≤ 4 * (2 * al + 1) / Λ * (2 + Real.log D.n) * (nr D v * nr D z) := by
  have ha : 0 ≤ al := by rw [← hal]; exact D.al_nonneg
  have hvz : ∀ i < D.n, v i * z i = 0 := fun i hi => by
    by_contra h0
    have h1 := hf i hi i hi (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    have : (0 : ℝ) < 1 + i := by positivity
    rcases h1 with h1 | h1 <;> nlinarith
  have e : Bd D P τ v z = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (mat D P i j : ℂ) * (v i * z j) := by
    unfold Bd
    rw [second_mat, sum_eq_zero fun i hi => by rw [hvz i (mem_range.1 hi), mul_zero], sum_eq_zero fun i hi => hvz i (mem_range.1 hi)]; ring
  have h1 : ∀ i ∈ range D.n, ∀ j ∈ range D.n, ‖(mat D P i j : ℂ) * (v i * z j)‖ ≤ 4 * (2 * al + 1) / Λ * ((√(1 / (1 + (i : ℝ))) * ‖v i‖) * (√(1 / (1 + (j : ℝ))) * ‖z j‖)) := fun i hi j hj => by
    by_cases hv : v i = 0
    · rw [hv, zero_mul, mul_zero, norm_zero, mul_zero, zero_mul, mul_zero]
    by_cases hz : z j = 0
    · rw [hz, mul_zero, mul_zero, norm_zero, mul_zero, mul_zero, mul_zero]
    have h2 := mat_far hal h hs hΛ (mem_range.1 hi) (mem_range.1 hj) (hf i (mem_range.1 hi) j (mem_range.1 hj) hv hz)
    have h3 : |mat D P i j| ≤ 4 * (2 * al + 1) / Λ * (√(1 / (1 + (i : ℝ))) * √(1 / (1 + (j : ℝ)))) := by
      refine abs_le_of_sq_le_sq (h2.trans (le_of_eq ?_)) (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq (by ring))
  have hS : ∀ w : ℕ → ℂ, ∑ i ∈ range D.n, √(1 / (1 + (i : ℝ))) * ‖w i‖ ≤ √(2 + Real.log D.n) * nr D w := fun w => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (nr_nonneg _))
    exact le_of_eq_of_le (sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)) (harm _ D.hn)
  have hl : 0 ≤ 2 + Real.log D.n := by have := Real.log_nonneg (show (1 : ℝ) ≤ D.n by exact_mod_cast D.hn); linarith
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => h1 i hi j hj)).trans ?_)
  simp only [← mul_sum]
  rw [← sum_mul]
  have h4 := mul_le_mul (hS v) (hS z) (sum_nonneg fun _ _ => by positivity) (by have := nr_nonneg (D := D) v; positivity)
  calc _ ≤ 4 * (2 * al + 1) / Λ * (√(2 + Real.log D.n) * nr D v * (√(2 + Real.log D.n) * nr D z)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 * (2 * al + 1) / Λ * (√(2 + Real.log D.n) ^ 2) * (nr D v * nr D z) := by ring
    _ = _ := by rw [Real.sq_sqrt hl]

end ConservedQuantity.Digam
