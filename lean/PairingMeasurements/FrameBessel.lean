/-
Sine sums over the points `log (1 + i)`, compared with the discrete sine transform of block sums.
-/
import PairingMeasurements.FrameDft

namespace PairingMeasurements.Frame

open Finset

/-- The block with the width `η` that contains `log (1 + i)`. -/
noncomputable def blk (η : ℝ) (i : ℕ) : ℕ := ⌊Real.log (1 + i) / η⌋₊

lemma u_nonneg (i : ℕ) : 0 ≤ Real.log (1 + (i : ℝ)) := Real.log_nonneg (by linarith [i.cast_nonneg (α := ℝ)])

/-- The position in the block, between zero and one. -/
noncomputable def pos (η : ℝ) (i : ℕ) : ℝ := Real.log (1 + i) / η - blk η i

lemma pos_mem {η : ℝ} (hη : 0 < η) (i : ℕ) : 0 ≤ pos η i ∧ pos η i ≤ 1 := by
  have h := div_nonneg (u_nonneg i) hη.le
  unfold pos blk
  exact ⟨sub_nonneg.2 (Nat.floor_le h), by linarith [Nat.lt_floor_add_one (Real.log (1 + (i : ℝ)) / η)]⟩

/-- The block sums, with a power of the position. -/
noncomputable def ysum (I : Finset ℕ) (η : ℝ) (g : ℕ → ℂ) (k r : ℕ) : ℂ := ∑ i ∈ I with blk η i = r, (pos η i : ℂ) ^ k * g i

lemma ysum_bound {I : Finset ℕ} {η M : ℝ} (hη : 0 < η) {R : ℕ} (hb : ∀ i ∈ I, blk η i < R) {w : ℕ → ℝ} (hM : ∀ r, ∑ i ∈ I with blk η i = r, w i ^ 2 ≤ M) (v : ℕ → ℂ) (k : ℕ) :
    ∑ r ∈ range R, ‖ysum I η (fun i => w i * v i) k r‖ ^ 2 ≤ M * ∑ i ∈ I, ‖v i‖ ^ 2 := by
  have h : ∀ r ∈ range R, ‖ysum I η (fun i => w i * v i) k r‖ ^ 2 ≤ M * ∑ i ∈ I with blk η i = r, ‖v i‖ ^ 2 := fun r _ => by
    have h1 : ‖ysum I η (fun i => w i * v i) k r‖ ≤ ∑ i ∈ I with blk η i = r, |w i| * ‖v i‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pos_mem hη i).1]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (pos_mem hη i).1 (pos_mem hη i).2))
    have h2 := sum_mul_sq_le_sq_mul_sq (I.filter fun i => blk η i = r) (fun i => |w i|) fun i => ‖v i‖
    simp only [sq_abs] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans (mul_le_mul_of_nonneg_right (hM r) (sum_nonneg fun _ _ => sq_nonneg _)))
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [← mul_sum, sum_fiberwise_of_maps_to fun i hi => mem_range.2 (hb i hi)]

/-- One sign. -/
lemma expo {I : Finset ℕ} {η L θ M : ℝ} {R S : ℕ} (hR : 0 < R) (hη : 0 < η) (hL : L = η * R) (hS : S ≤ R) (hθ : (S : ℝ) ≤ θ * R) (hθ0 : 0 ≤ θ) (hM0 : 0 ≤ M)
    (hb : ∀ i ∈ I, blk η i < R) {w : ℕ → ℝ} (hM : ∀ r, ∑ i ∈ I with blk η i = r, w i ^ 2 ≤ M) (v : ℕ → ℂ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∑ s ∈ range S, ‖∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * (w i * v i) - E R ε (ysum I η (fun i => w i * v i) 0) s‖ ^ 2 ≤
      (Real.exp (Real.pi * θ) - 1) ^ 2 * (2 * R * M * ∑ i ∈ I, ‖v i‖ ^ 2) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set g : ℕ → ℂ := fun i => w i * v i
  set G : ℝ := √(2 * R * M * ∑ i ∈ I, ‖v i‖ ^ 2) with hG
  have hsq : 0 ≤ 2 * R * M * ∑ i ∈ I, ‖v i‖ ^ 2 := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have habs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> simp
  let c : ℕ → ℂ := fun s => Complex.I * ((ε * (Real.pi * s / R) : ℝ) : ℂ)
  have hc : ∀ s < S, ‖c s‖ ≤ Real.pi * θ := fun s hs => by
    simp only [c]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, habs, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ hR0]
    have : (s : ℝ) ≤ S := by exact_mod_cast hs.le
    calc Real.pi * s ≤ Real.pi * (θ * R) := mul_le_mul_of_nonneg_left (this.trans hθ) Real.pi_pos.le
      _ = _ := by ring
  let V : ℕ → EuclideanSpace ℂ (Fin S) := fun k => WithLp.toLp 2 fun s => c s ^ k / (k.factorial : ℂ) * E R ε (ysum I η g k) s
  have hV : ∀ k, ‖V k‖ ≤ (Real.pi * θ) ^ k / k.factorial * G := fun k => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : ∀ s : Fin S, ‖V k s‖ ^ 2 ≤ ((Real.pi * θ) ^ k / k.factorial) ^ 2 * ‖E R ε (ysum I η g k) s‖ ^ 2 := fun s => by
      change ‖c s ^ k / (k.factorial : ℂ) * E R ε (ysum I η g k) s‖ ^ 2 ≤ _
      rw [norm_mul, mul_pow, norm_div, norm_pow, Complex.norm_natCast]
      have := hc s s.2
      gcongr
    refine (sum_le_sum fun s _ => h1 s).trans ?_
    rw [← mul_sum, mul_pow (_ / _) G, hG, Real.sq_sqrt hsq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Fin.sum_univ_eq_sum_range fun s => ‖E R ε (ysum I η g k) s‖ ^ 2]
    refine (bessel hR (by omega) hε _).trans ?_
    rw [mul_assoc (2 * (R : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact ysum_bound hη (fun i hi => (hb i hi).trans_le (by omega)) hM v k
  have hexp : HasSum (fun k => (Real.pi * θ) ^ (k + 1) / (k + 1).factorial * G) ((Real.exp (Real.pi * θ) - 1) * G) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (Real.pi * θ)
    rw [← Real.exp_eq_exp_ℝ] at h1
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    exact h2.mul_right G
  have hsum : Summable fun k => V (k + 1) := Summable.of_norm_bounded hexp.summable fun k => hV (k + 1)
  have hW : ‖∑' k, V (k + 1)‖ ≤ (Real.exp (Real.pi * θ) - 1) * G := tsum_of_norm_bounded hexp fun k => hV (k + 1)
  have hcoord : ∀ s : Fin S, (∑' k, V (k + 1)) s = ∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i - E R ε (ysum I η g 0) s := fun s => by
    have h1 : (∑' k, V (k + 1)) s = ∑' k, V (k + 1) s := (EuclideanSpace.proj (𝕜 := ℂ) s).map_tsum hsum
    rw [h1]
    refine HasSum.tsum_eq ?_
    have h2 : HasSum (fun k => V k s) (∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i) := by
      have h3 : ∀ k, V k s = ∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s * blk η i / R) : ℝ) : ℂ)) * g i * ((c s * pos η i) ^ k / (k.factorial : ℂ)) := fun k => by
        change c s ^ k / (k.factorial : ℂ) * E R ε (ysum I η g k) s = _
        unfold E ysum
        simp only [mul_sum]
        rw [← sum_fiberwise_of_maps_to (s := I) (t := range (2 * R)) (g := blk η) fun i hi => mem_range.2 (by have := hb i hi; omega)]
        refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => ?_
        rw [(mem_filter.1 hi).2, mul_pow]; ring
      simp only [h3]
      refine hasSum_sum fun i _ => ?_
      have h4 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (c s * pos η i)
      rw [← Complex.exp_eq_exp_ℂ] at h4
      have h5 := h4.mul_left (Complex.exp (Complex.I * ((ε * (Real.pi * s * blk η i / R) : ℝ) : ℂ)) * g i)
      convert h5 using 1
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      simp only [c]
      have h6 : Real.log (1 + (i : ℝ)) = η * (blk η i + pos η i) := by unfold pos; field_simp; ring
      rw [h6, hL]
      have : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
      push_cast; field_simp
    have h3 := (hasSum_nat_add_iff' 1).2 h2
    simp only [range_one, sum_singleton] at h3
    have h4 : V 0 s = E R ε (ysum I η g 0) s := by
      change c s ^ 0 / ((0 : ℕ).factorial : ℂ) * E R ε (ysum I η g 0) s = _; simp
    rwa [h4] at h3
  have h1 : ∑ s ∈ range S, ‖∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i - E R ε (ysum I η g 0) s‖ ^ 2 = ‖∑' k, V (k + 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range fun s => ‖∑ i ∈ I, Complex.exp (Complex.I * ((ε * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i - E R ε (ysum I η g 0) s‖ ^ 2]
    exact sum_congr rfl fun s _ => by rw [hcoord]
  rw [h1]
  refine (pow_le_pow_left₀ (norm_nonneg _) hW 2).trans (le_of_eq ?_)
  rw [mul_pow, hG, Real.sq_sqrt hsq]

/-- **Sine sums against the discrete sine transform of the block sums.** -/
theorem compare {I : Finset ℕ} {η L θ M : ℝ} {R S : ℕ} (hR : 0 < R) (hη : 0 < η) (hL : L = η * R) (hS : S ≤ R) (hθ : (S : ℝ) ≤ θ * R) (hθ0 : 0 ≤ θ) (hM0 : 0 ≤ M)
    (hb : ∀ i ∈ I, blk η i < R) {w : ℕ → ℝ} (hM : ∀ r, ∑ i ∈ I with blk η i = r, w i ^ 2 ≤ M) (v : ℕ → ℂ) :
    ∑ s ∈ range S, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + i)) : ℂ) * (w i * v i) - Sn R (ysum I η (fun i => w i * v i) 0) s‖ ^ 2 ≤
      (Real.exp (Real.pi * θ) - 1) ^ 2 * (2 * R * M * ∑ i ∈ I, ‖v i‖ ^ 2) := by
  have a1 := expo hR hη hL hS hθ hθ0 hM0 hb hM v (Or.inl rfl)
  have a2 := expo hR hη hL hS hθ hθ0 hM0 hb hM v (Or.inr rfl)
  set g : ℕ → ℂ := fun i => w i * v i
  have hsin : ∀ t : ℝ, (Real.sin t : ℂ) = (Complex.exp (Complex.I * ((1 * t : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-1 * t : ℝ) : ℂ))) / (2 * Complex.I) := fun t => by
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp
    rw [eq_div_iff hI, one_mul, mul_comm Complex.I (t : ℂ), show Complex.I * ((-1 * t : ℝ) : ℂ) = -(t : ℂ) * Complex.I by push_cast; ring, Complex.ofReal_sin, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hy : ∀ r, R ≤ r → ysum I η g 0 r = 0 := fun r hr => sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (by have := hb i (mem_filter.1 hi).1; omega)
  have key : ∀ s : ℕ, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + i)) : ℂ) * g i - Sn R (ysum I η g 0) s‖ ^ 2 ≤
      1 / 2 * ‖∑ i ∈ I, Complex.exp (Complex.I * ((1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i - E R 1 (ysum I η g 0) s‖ ^ 2 +
      1 / 2 * ‖∑ i ∈ I, Complex.exp (Complex.I * ((-1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i - E R (-1) (ysum I η g 0) s‖ ^ 2 := fun s => by
    have e1 : Sn R (ysum I η g 0) s = (E R 1 (ysum I η g 0) s - E R (-1) (ysum I η g 0) s) / (2 * Complex.I) := by
      unfold Sn E
      rw [← sum_sub_distrib, sum_div]
      have : ∑ r ∈ range (2 * R), (Real.sin (Real.pi * s * r / R) : ℂ) * ysum I η g 0 r = ∑ r ∈ range R, (Real.sin (Real.pi * s * r / R) : ℂ) * ysum I η g 0 r := by
        rw [sum_double, sum_add_distrib, sum_eq_zero (s := range R) (f := fun r => (Real.sin (Real.pi * s * (R + r : ℕ) / R) : ℂ) * ysum I η g 0 (R + r)) fun r _ => by rw [hy _ (by omega), mul_zero], add_zero]
      rw [← this]
      exact sum_congr rfl fun r _ => by rw [hsin]; ring
    have e2 : ∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + i)) : ℂ) * g i = (∑ i ∈ I, Complex.exp (Complex.I * ((1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i -
        ∑ i ∈ I, Complex.exp (Complex.I * ((-1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i) / (2 * Complex.I) := by
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by rw [hsin]; ring
    rw [e1, e2, ← sub_div, norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one, div_pow]
    generalize ∑ i ∈ I, Complex.exp (Complex.I * ((1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i = a
    generalize ∑ i ∈ I, Complex.exp (Complex.I * ((-1 * (Real.pi * s / L * Real.log (1 + i)) : ℝ) : ℂ)) * g i = b
    generalize E R 1 (ysum I η g 0) s = a'
    generalize E R (-1) (ysum I η g 0) s = b'
    have h := norm_sub_le (a - a') (b - b')
    rw [show a - b - (a' - b') = a - a' - (b - b') by ring]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖a - a'‖ - ‖b - b'‖)]
  refine (sum_le_sum fun s _ => key s).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

end PairingMeasurements.Frame
