/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: min-max with trial vectors that are orthogonal
after a projection. The part of the trial vectors outside the long rectangle only enlarges their norm, so it needs no estimate.
-/
import HalfStrip.Abstract

namespace FreeEnd.Upper

open HalfStrip

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

theorem inner_sum_orth {p : ι → E} (h : ∀ k l, k ≠ l → inner ℝ (p k) (p l) = 0) (a : ι → ℝ) (l : ι) :
    inner ℝ (∑ k, a k • p k) (p l) = a l * ‖p l‖ ^ 2 := by
  rw [sum_inner, Finset.sum_eq_single l (fun k _ hk => by rw [inner_smul_left, h k l hk, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    inner_smul_left, real_inner_self_eq_norm_sq]
  rfl

theorem norm_sum_orth {p : ι → E} (h : ∀ k l, k ≠ l → inner ℝ (p k) (p l) = 0) (a : ι → ℝ) :
    ‖∑ k, a k • p k‖ ^ 2 = ∑ k, a k ^ 2 * ‖p k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right, inner_sum_orth h]; ring

/-- Min-max with trial vectors `e k`, whose projections `p k` are orthogonal, and images `g k` near the orthogonal vectors `v k`. -/
theorem minMax_le {G : Submodule ℝ (E × F)} {i : ℕ} (hcard : Fintype.card ι = i + 1) {e p : ι → E} {g v : ι → F}
    (hG : ∀ k, (e k, g k) ∈ G) (h1 : ∀ k l, inner ℝ (e k) (p l) = inner ℝ (p k) (p l)) (h2 : ∀ k l, k ≠ l → inner ℝ (p k) (p l) = 0)
    (h3 : ∀ k l, k ≠ l → inner ℝ (v k) (v l) = 0) {y ν δ : ℝ} (hy : 0 ≤ y) (hν : 0 < ν) (hp : ∀ k, ν ≤ ‖p k‖)
    (hv : ∀ k, ‖v k‖ ≤ y * ‖p k‖) (hr : ∀ k, ‖g k - v k‖ ≤ δ) : minMaxValue G i ≤ y + (i + 1) * δ / ν := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hr hne.some)
  -- the projection does not enlarge the norm
  have a1 : ∀ a : ι → ℝ, ‖∑ k, a k • p k‖ ≤ ‖∑ k, a k • e k‖ := fun a => by
    have e1 : inner ℝ (∑ k, a k • e k) (∑ l, a l • p l) = ‖∑ k, a k • p k‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_right, inner_smul_right, sum_inner, sum_inner]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, inner_smul_left, h1]
    have e2 := real_inner_le_norm (∑ k, a k • e k) (∑ l, a l • p l)
    rw [e1, sq] at e2
    rcases (norm_nonneg (∑ k, a k • p k)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right e2 h
  have a2 : ∀ (a : ι → ℝ) (k : ι), |a k| * ν ≤ ‖∑ k, a k • p k‖ := fun a k => by
    refine (mul_le_mul_of_nonneg_left (hp k) (abs_nonneg _)).trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [norm_sum_orth h2, mul_pow, sq_abs]
    exact Finset.single_le_sum (f := fun k => a k ^ 2 * ‖p k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ k)
  have hli : LinearIndependent ℝ fun k => (e k, g k) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have h4 : ∑ k, a k • e k = 0 := by
      have := congrArg Prod.fst ha
      rwa [Prod.fst_sum] at this
    have h5 := (a2 a k).trans (a1 a)
    rw [h4, norm_zero] at h5
    exact abs_nonpos_iff.1 (nonpos_of_mul_nonpos_left h5 hν)
  refine minMaxValue_le (by positivity) (W := Submodule.span ℝ (Set.range fun k => (e k, g k))) (Submodule.span_le.2 ?_) ?_ fun q hq => ?_
  · rintro _ ⟨k, rfl⟩; exact hG k
  · rw [finrank_span_eq_card hli, hcard]
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hq
  have e1 : (∑ k, a k • (e k, g k)).1 = ∑ k, a k • e k := by rw [Prod.fst_sum]; rfl
  have e2 : (∑ k, a k • (e k, g k)).2 = ∑ k, a k • v k + ∑ k, a k • (g k - v k) := by
    rw [Prod.snd_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← smul_add, add_sub_cancel]; rfl
  rw [e1, e2]
  set N := ‖∑ k, a k • p k‖ with hN
  have b1 : ‖∑ k, a k • v k‖ ≤ y * N := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, hN, norm_sum_orth h3, norm_sum_orth h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc a k ^ 2 * ‖v k‖ ^ 2 ≤ a k ^ 2 * (y * ‖p k‖) ^ 2 := by gcongr; exact hv k
      _ = _ := by ring
  have b2 : ‖∑ k, a k • (g k - v k)‖ ≤ (i + 1) * δ / ν * N := by
    calc _ ≤ ∑ k : ι, N / ν * δ := by
          refine norm_sum_le_of_le _ fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((le_div_iff₀ hν).2 (a2 a k)) (hr k) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ y * N + (i + 1) * δ / ν * N := (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = (y + (i + 1) * δ / ν) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (a1 a) (by positivity)

end FreeEnd.Upper
