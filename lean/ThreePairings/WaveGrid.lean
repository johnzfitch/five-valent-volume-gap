/-
"The Three Pairings on One State" (`pairings.tex`), the wave: the scalar products of two explicit waves on the sites with `1 + l₂₃ ≤ Y` (`grid_cut`).
The columns are orthogonal, so only one of the two parts of the product remains.
-/
import ThreePairings.WaveRow
import ConservedQuantity.MiddleFlat

namespace ThreePairings.Wave

open HalfStrip ConservedQuantity ConservedQuantity.Middle TwoReflections.Mode Finset
open VolumeGap hiding ph ph_mul

variable {S : ℕ}

lemma ph_term (p t : ℝ) : ph p t = Complex.exp (((-p) * t : ℝ) * Complex.I) := by unfold ph; congr 1; push_cast; ring

/-- The product of two waves as a function of the row. -/
noncomputable def prodN (p p' : ℝ) (α β α' β' : ℂ) (e t : ℝ) : ℂ :=
  (starRingEnd ℂ) α * α' * term (p - p') t + (starRingEnd ℂ) β * β' * term (-(p - p')) t +
    e * ((starRingEnd ℂ) α * β' * term (p + p') t + (starRingEnd ℂ) β * α' * term (-(p + p')) t)

/-- Its integral. -/
noncomputable def prodI (p p' : ℝ) (α β α' β' : ℂ) (e t : ℝ) : ℂ :=
  (starRingEnd ℂ) α * α' * lint (p - p') t + (starRingEnd ℂ) β * β' * lint (-(p - p')) t +
    e * ((starRingEnd ℂ) α * β' * lint (p + p') t + (starRingEnd ℂ) β * α' * lint (-(p + p')) t)

lemma wave_prod (hS : 0 < S) {x y z w : ℕ} (R R' : ℕ) (p p' : ℝ) (α β α' β' : ℂ) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    (starRingEnd ℂ) (wave S R p α β q) * wave S R' p' α' β' q = ((colN S R (dia S q) * colN S R' (dia S q) : ℝ) : ℂ) * prodN p p' α β α' β' ((-1) ^ dia S q) (nu q) := by
  have hN : 0 < nu q := by linarith [site_pos hS hq]
  rw [wave_conj hS R p α β hq]
  unfold wave prodN
  rw [site_col hS hq, site_col hS hq, site_col hS hq, site_col hS hq]
  have h1 := nu_sq hN
  have sq : (((-1 : ℝ) ^ dia S q : ℝ) : ℂ) * (((-1 : ℝ) ^ dia S q : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_pow]; norm_num
  have e1 : ph (-p) (Real.log (nu q)) * ph p' (Real.log (nu q)) = Complex.exp (((p - p') * Real.log (nu q) : ℝ) * Complex.I) := by
    rw [ph_mul, ph_term]; congr 3; ring
  have e2 : ph p (Real.log (nu q)) * ph (-p') (Real.log (nu q)) = Complex.exp (((-(p - p')) * Real.log (nu q) : ℝ) * Complex.I) := by
    rw [ph_mul, ph_term]; congr 3
  have e3 : ph (-p) (Real.log (nu q)) * ph (-p') (Real.log (nu q)) = Complex.exp (((p + p') * Real.log (nu q) : ℝ) * Complex.I) := by
    rw [ph_mul, ph_term]; congr 3; ring
  have e4 : ph p (Real.log (nu q)) * ph p' (Real.log (nu q)) = Complex.exp (((-(p + p')) * Real.log (nu q) : ℝ) * Complex.I) := by
    rw [ph_mul, ph_term]
  unfold term
  rw [← e1, ← e2, ← e3, ← e4, ← h1, neg_neg]
  generalize ((nu q ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = v
  simp only [one_pow, one_mul, Complex.ofReal_mul]
  generalize (((-1 : ℝ) ^ dia S q : ℝ) : ℂ) = e at sq ⊢
  generalize ph p (Real.log (nu q)) = a
  generalize ph (-p) (Real.log (nu q)) = a'
  generalize ph p' (Real.log (nu q)) = c
  generalize ph (-p') (Real.log (nu q)) = c'
  linear_combination (v * v * (colN S R (dia S q) : ℂ) * (colN S R' (dia S q) : ℂ) * (starRingEnd ℂ) β * β' * a * c') * sq

/-- The condition `1 + l₂₃ ≤ Y` in terms of the row. -/
lemma cut_iff {x y z w : ℕ} {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) (Y : ℝ) :
    1 + (q.1 : ℝ) / 2 ≤ Y ↔ nu q ≤ Y - (2 * (dia S q : ℝ) - S + 2) / 4 := by
  have h1 := mem_gridSite.1 hq
  have h2 : (2 * (dia S q : ℤ) - S : ℤ) = q.1 - q.2 := by unfold dia; omega
  have h3 : 2 * (dia S q : ℝ) - S = q.1 - q.2 := by exact_mod_cast h2
  rw [h3]; unfold nu
  constructor <;> intro h <;> linarith

lemma norm_coef {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖(starRingEnd ℂ) a * b‖ = 1 := by rw [norm_mul, RCLike.norm_conj, ha, hb, one_mul]

/-- **The scalar products of two waves with a cut.** -/
theorem grid_cut {m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (R R' : ℕ) : ∃ C C₁ : ℝ, 0 ≤ C ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
    ∀ (p p' : ℝ) (α β α' β' : ℂ) (s Y : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 → p' ∈ Set.Ioo (0 : ℝ) 1 → ‖α‖ = 1 → ‖β‖ = 1 → ‖α'‖ = 1 → ‖β'‖ = 1 → |s| = 1 → 1 ≤ Y →
      Y + C₁ ≤ secondSmallest x y z w + 1 →
        ‖∑ q ∈ gridSite S x y z w, (if 1 + (q.1 : ℝ) / 2 ≤ Y then ((s ^ dia S q : ℝ) : ℂ) * ((starRingEnd ℂ) (wave S R p α β q) * wave S R' p' α' β' q) else 0) -
          ∑ n ∈ range (S + 1), ((s ^ n * (colN S R n * colN S R' n) : ℝ) : ℂ) * prodI p p' α β α' β' ((-1) ^ n) Y‖ ≤ C := by
  obtain ⟨C₀, hC₀, h⟩ := rows (m := m) (lam := lam) hS hn
  obtain ⟨C, hC, hcut⟩ := row_cut (C₀ := C₀) (D := (S : ℝ) + 2) (by positivity)
  refine ⟨∑ n ∈ range (S + 1), |colN S R n * colN S R' n| * (4 * C), C₀ + (S + 2) + 1, sum_nonneg fun _ _ => by positivity, ?_⟩
  intro x y z w hp p p' α β α' β' s Y p1 p2 a1 a2 a3 a4 hs hY hM
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  rw [← sum_fiberwise_of_maps_to (t := range (S + 1)) (g := dia S) fun q hq => mem_range.2 (Nat.lt_succ_of_le (dia_le hq)), ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n hn' => ?_
  have hnS := Nat.lt_succ_iff.1 (mem_range.1 hn')
  obtain ⟨N₀, k, k1, k2, k3, k4⟩ := h x y z w hp (by linarith) n hnS
  set Z : ℝ := Y - (2 * (n : ℝ) - S + 2) / 4 with hZ
  set G : ℝ → ℂ := fun t => if t ≤ Z then ((s ^ n * (colN S R n * colN S R' n) : ℝ) : ℂ) * prodN p p' α β α' β' ((-1) ^ n) t else 0 with hG
  have e1 : ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n),
      (if 1 + (q.1 : ℝ) / 2 ≤ Y then ((s ^ dia S q : ℝ) : ℂ) * ((starRingEnd ℂ) (wave S R p α β q) * wave S R' p' α' β' q) else 0) =
        ∑ q ∈ (gridSite S x y z w).filter (fun q => dia S q = n), G (nu q) := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    simp only [cut_iff h1, wave_prod hS R R' p p' α β α' β' h1, h2, hG, hZ]
    split_ifs
    · push_cast; ring
    · rfl
  rw [e1, k4 G]
  have hnS' : (n : ℝ) ≤ S := by exact_mod_cast hnS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : |Z - Y| ≤ S + 2 := by rw [hZ, abs_le]; constructor <;> linarith
  have cut := fun ω (hω : |ω| ≤ 2) => hcut ω N₀ Y Z k hω k1 k2 hY hd (by linarith)
  have w1 : |p - p'| ≤ 2 := abs_le.2 ⟨by linarith [p1.1, p2.2], by linarith [p1.2, p2.1]⟩
  have w2 : |p + p'| ≤ 2 := abs_le.2 ⟨by linarith [p1.1, p2.1], by linarith [p1.2, p2.2]⟩
  have c1 := cut _ w1
  have c2 := cut _ ((abs_neg (p - p')).trans_le w1)
  have c3 := cut _ w2
  have c4 := cut _ ((abs_neg (p + p')).trans_le w2)
  set E : ℝ → ℂ := fun ω => ∑ i ∈ range k, (if N₀ + i ≤ Z then term ω (N₀ + i) else 0) with hE
  have e2 : ∑ i ∈ range k, G (N₀ + i) = ((s ^ n * (colN S R n * colN S R' n) : ℝ) : ℂ) * ((starRingEnd ℂ) α * α' * E (p - p') + (starRingEnd ℂ) β * β' * E (-(p - p')) +
      ((-1 : ℝ) ^ n : ℝ) * ((starRingEnd ℂ) α * β' * E (p + p') + (starRingEnd ℂ) β * α' * E (-(p + p')))) := by
    simp only [hE, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hG]
    split_ifs
    · unfold prodN; ring
    · simp
  have hsn : |s ^ n| = 1 := by rw [abs_pow, hs, one_pow]
  have he : ‖(((-1 : ℝ) ^ n : ℝ) : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  rw [e2]
  unfold prodI
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsn, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have key : ∀ (a u v : ℂ), ‖a‖ = 1 → ‖u - v‖ ≤ C → ‖a * (u - v)‖ ≤ C := fun a u v ha hu => by rw [norm_mul, ha, one_mul]; exact hu
  have t1 := key _ _ _ (norm_coef a1 a3) c1
  have t2 := key _ _ _ (norm_coef a2 a4) c2
  have t3 := key _ _ _ (norm_coef a1 a4) c3
  have t4 := key _ _ _ (norm_coef a2 a3) c4
  have t5 : ‖(((-1 : ℝ) ^ n : ℝ) : ℂ) * ((starRingEnd ℂ) α * β' * (E (p + p') - lint (p + p') Y) + (starRingEnd ℂ) β * α' * (E (-(p + p')) - lint (-(p + p')) Y))‖ ≤ 2 * C := by
    rw [norm_mul, he, one_mul]; exact (norm_add_le _ _).trans (by linarith)
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t5) |>.trans (by linarith))
  ring

end ThreePairings.Wave
