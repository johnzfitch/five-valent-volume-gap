/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem "The probabilities": the mean of an operator in one sector from finitely many levels (`mean_sector`).
-/
import PairingMeasurements.JointVec
import PairingMeasurements.BoxProb

namespace PairingMeasurements.JointP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The mean of an operator that is almost a scalar on the vectors of an orthonormal family. -/
lemma mean_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} {φ : Fin N → E} (hφ : Orthonormal ℂ φ) {A : E →ₗ[ℂ] E} {K η : ℝ} (hA : ∀ v, ‖A v‖ ≤ K * ‖v‖)
    {z : Fin N → ℂ} (hz : ∀ s, ‖A (φ s) - z s • φ s‖ ≤ η) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖(inner ℂ v (A v) : ℂ) - ∑ s, ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 : ℝ) : ℂ) * z s‖ ≤ N * η + K * √(‖v‖ ^ 2 - ∑ s, ‖(inner ℂ (φ s) v : ℂ)‖ ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin N → ℂ, a = fun s => inner ℂ (φ s) v := ⟨_, rfl⟩
  have ha' : ∀ s, (inner ℂ (φ s) v : ℂ) = a s := fun s => by rw [ha]
  have hav : ∀ s, (inner ℂ v (φ s) : ℂ) = star (a s) := fun s => by rw [← ha', ← inner_conj_symm]; rfl
  simp only [ha']
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ s, a s • φ s := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = v - p := ⟨_, rfl⟩
  have hps : ∀ s, (inner ℂ (φ s) p : ℂ) = a s := fun s => by rw [hp]; exact hφ.inner_right_fintype a s
  have h1 : (inner ℂ p u : ℂ) = 0 := by
    have h2 : ∀ s, (inner ℂ (φ s) u : ℂ) = 0 := fun s => by rw [hu, inner_sub_right, ha', hps, sub_self]
    conv_lhs => rw [hp, sum_inner]
    exact sum_eq_zero fun s _ => by rw [inner_smul_left, h2, mul_zero]
  have h3 : ‖p‖ ^ 2 = ∑ s, ‖a s‖ ^ 2 := by
    have h4 : ((‖p‖ ^ 2 : ℝ) : ℂ) = ((∑ s, ‖a s‖ ^ 2 : ℝ) : ℂ) := by
      have h5 : (inner ℂ p p : ℂ) = ((‖p‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← h5]
      conv_lhs => rw [hp, sum_inner, ← hp]
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [inner_smul_left, hps, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h4
  have h6 : v = p + u := by rw [hu]; abel
  have h7 : ‖u‖ ^ 2 = ‖v‖ ^ 2 - ∑ s, ‖a s‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) p u
    rw [← h6, h1, h3] at this
    simp at this
    linarith
  have h8 : (inner ℂ v (A v) : ℂ) - ∑ s, ((‖a s‖ ^ 2 : ℝ) : ℂ) * z s = ∑ s, a s * inner ℂ v (A (φ s) - z s • φ s) + inner ℂ v (A u) := by
    have h9 : A v = ∑ s, a s • A (φ s) + A u := by
      conv_lhs => rw [h6, map_add, hp, map_sum]
      simp only [map_smul]
    rw [h9, inner_add_right, inner_sum]
    have h10 : ∑ s, ((‖a s‖ ^ 2 : ℝ) : ℂ) * z s = ∑ s, a s * (z s * star (a s)) := sum_congr rfl fun s _ => by
      have : ((‖a s‖ ^ 2 : ℝ) : ℂ) = a s * star (a s) := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this]; ring
    have h11 : ∑ s, a s * (inner ℂ v (A (φ s) - z s • φ s) : ℂ) = ∑ s, (inner ℂ v (a s • A (φ s)) : ℂ) - ∑ s, a s * (z s * star (a s)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hav]; ring
    rw [h10, h11]; ring
  rw [h8]
  have h12 : ∀ s, ‖a s‖ ≤ 1 := fun s => by
    have := norm_inner_le_norm (𝕜 := ℂ) (φ s) v
    rw [ha', hφ.1 s, one_mul] at this
    exact this.trans hv
  have h13 : ‖∑ s, a s * (inner ℂ v (A (φ s) - z s • φ s) : ℂ)‖ ≤ N * η := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul univ _ η fun s _ => ?_).trans_eq (by simp))
    rw [norm_mul]
    have h14 := (norm_inner_le_norm (𝕜 := ℂ) v (A (φ s) - z s • φ s)).trans (mul_le_mul hv (hz s) (norm_nonneg _) zero_le_one)
    rw [one_mul] at h14
    exact (mul_le_mul (h12 s) h14 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h15 : ‖(inner ℂ v (A u) : ℂ)‖ ≤ K * √(‖v‖ ^ 2 - ∑ s, ‖a s‖ ^ 2) := by
    rw [← h7, Real.sqrt_sq (norm_nonneg _)]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul hv (hA u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (norm_add_le _ _).trans (add_le_add h13 h15)

lemma boxProb_nonneg (θ : ℝ) (s : ℕ) : 0 ≤ boxProb θ s := by unfold boxProb; positivity

/-- The series of the values from finitely many terms. -/
lemma series_near {p : ℕ → ℝ} (h0 : ∀ s, 0 ≤ p s) (hp : HasSum p 1) {z : ℕ → ℂ} {K : ℝ} (hz : ∀ s, ‖z s‖ ≤ K) (N : ℕ) :
    ‖∑ s ∈ range N, (p s : ℂ) * z s - ∑' s, (p s : ℂ) * z s‖ ≤ K * (1 - ∑ s ∈ range N, p s) := by
  have hb : ∀ s, ‖(p s : ℂ) * z s‖ ≤ K * p s := fun s => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 s), mul_comm]; exact mul_le_mul_of_nonneg_right (hz s) (h0 s)
  have hs : Summable fun s => (p s : ℂ) * z s := Summable.of_norm_bounded (hp.summable.mul_left K) hb
  have e1 := hs.sum_add_tsum_nat_add N
  have e2 := hp.summable.sum_add_tsum_nat_add N
  rw [hp.tsum_eq] at e2
  have e3 : ∑ s ∈ range N, (p s : ℂ) * z s - ∑' s, (p s : ℂ) * z s = -∑' s, (p (s + N) : ℂ) * z (s + N) := by rw [← e1]; ring
  have e4 : 1 - ∑ s ∈ range N, p s = ∑' s, p (s + N) := by rw [← e2]; ring
  rw [e3, norm_neg, e4, ← tsum_mul_left]
  exact tsum_of_norm_bounded (((summable_nat_add_iff N).2 hp.summable).mul_left K).hasSum fun s => hb _

/-- The mean in one sector, from the masses and the scalars of the first levels. -/
lemma mean_sector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ} {φ : Fin N → E} (hφ : Orthonormal ℂ φ) {A : E →ₗ[ℂ] E} {K η ρ : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hA : ∀ v, ‖A v‖ ≤ K * ‖v‖)
    {z : ℕ → ℂ} (hzK : ∀ s, ‖z s‖ ≤ K) (hz : ∀ s : Fin N, ‖A (φ s) - z s • φ s‖ ≤ η) {v : E} (hv : ‖v‖ ≤ 1) {p : ℕ → ℝ} (h0 : ∀ s, 0 ≤ p s) (hp : HasSum p 1)
    (hm : |‖v‖ ^ 2 - 1 / 2| ≤ η) (hq : ∀ s : Fin N, |‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 - 1 / 2 * p s| ≤ η) (hN : 1 - ρ ≤ ∑ s ∈ range N, p s) (hηN : (N + 1) * η ≤ ρ / 2) :
    ‖(inner ℂ v (A v) : ℂ) - 1 / 2 * ∑' s, (p s : ℂ) * z s‖ ≤ ρ + K * √ρ + K * ρ := by
  have h1 := mean_family (z := fun s => z s) hφ hA hz hv
  have h2 := series_near h0 hp hzK N
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h3 : ‖∑ s : Fin N, ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 : ℝ) : ℂ) * z s - 1 / 2 * ∑ s ∈ range N, (p s : ℂ) * z s‖ ≤ K * (N * η) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => (p s : ℂ) * z s), mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul univ _ (K * η) fun s _ => ?_).trans_eq (by simp; ring))
    have e : ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 : ℝ) : ℂ) * z s - 1 / 2 * ((p s : ℂ) * z s) = ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 - 1 / 2 * p s : ℝ) : ℂ) * z s := by push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (hzK s) (hq s) (abs_nonneg _) hK
  have h4 : ‖v‖ ^ 2 - ∑ s, ‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 ≤ ρ := by
    have h5 : 1 / 2 * ∑ s ∈ range N, p s - ∑ s, ‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 ≤ N * η := by
      rw [← Fin.sum_univ_eq_sum_range p, mul_sum, ← sum_sub_distrib]
      refine (sum_le_card_nsmul univ _ η fun s _ => ?_).trans_eq (by simp)
      linarith [(abs_le.1 (hq s)).1]
    linarith [(abs_le.1 hm).2]
  have h6 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) hK
  have hρ : N * η ≤ ρ / 2 := by linarith
  have h7 := mul_le_mul_of_nonneg_left hρ hK
  have h8 : ‖1 / 2 * (∑ s ∈ range N, (p s : ℂ) * z s - ∑' s, (p s : ℂ) * z s)‖ ≤ K * (ρ / 2) := by
    rw [norm_mul]
    have h9 := h2.trans (mul_le_mul_of_nonneg_left (show 1 - ∑ s ∈ range N, p s ≤ ρ by linarith) hK)
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; linarith
  have e : (inner ℂ v (A v) : ℂ) - 1 / 2 * ∑' s, (p s : ℂ) * z s = (inner ℂ v (A v) - ∑ s : Fin N, ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 : ℝ) : ℂ) * z s) +
      (∑ s : Fin N, ((‖(inner ℂ (φ s) v : ℂ)‖ ^ 2 : ℝ) : ℂ) * z s - 1 / 2 * ∑ s ∈ range N, (p s : ℂ) * z s) + 1 / 2 * (∑ s ∈ range N, (p s : ℂ) * z s - ∑' s, (p s : ℂ) * z s) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  have hη0 : 0 ≤ N * η := by positivity
  linarith

end PairingMeasurements.JointP
