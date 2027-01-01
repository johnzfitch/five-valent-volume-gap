/-
"What the Three Pairings Measure" (`digammas.tex`), Proposition 8.1: two operators with nearby eigenvectors at the first levels and small values above them are near each other (`near_ops`).
-/
import PairingMeasurements.JointVec

namespace PairingMeasurements.ModeP

open Finset Module PairingMeasurements.JointP PairingMeasurements.Spec

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

/-- The levels are in increasing order. -/
theorem low_mono [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {W : Submodule ℂ E} (hW : ∀ v ∈ W, A v ∈ W) {i j : ℕ} (hij : i ≤ j) (hj : j < finrank ℂ W) : lowest A W i ≤ lowest A W j := by
  obtain ⟨n, hn⟩ : ∃ n, finrank ℂ W = n := ⟨_, rfl⟩
  have hT : (A.restrict hW).IsSymmetric := hA.restrict_invariant hW
  have hd : Dia (A.restrict hW) (hT.eigenvectorBasis hn) (hT.eigenvalues hn) := ⟨hT, fun j => hT.apply_eigenvectorBasis hn j⟩
  have hi : Iso (A.restrict hW) A W W.subtype := ⟨fun _ => rfl, fun v => v.2, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun _ => rfl⟩
  have hanti := hT.eigenvalues_antitone hn
  have key : ∀ j : Fin n, lowest A W j = hT.eigenvalues hn j.rev := fun j => by
    refine le_antisymm (hi.lowest_le hd ⟨Spec.spec (hT.eigenvectorBasis hn) (Finset.Ici j.rev), ?_, fun v hv => hd.spec_le (fun i hi => hanti (mem_Ici.1 hi)) hv⟩) (hi.le_lowest hd (by omega) fun x hx => ?_)
    · rw [finrank_spec, Fin.card_Ici, Fin.val_rev]; omega
    · refine (card_le_card (t := Finset.Ioi j.rev) fun i hi => mem_Ioi.2 (not_le.1 fun h => ?_)).trans ?_
      · exact absurd ((hanti h).trans (mem_filter.1 hi).2) (not_le.2 hx)
      · rw [Fin.card_Ioi, Fin.val_rev]; omega
  rw [hn] at hj
  have h1 := key ⟨i, by omega⟩
  have h2 := key ⟨j, hj⟩
  change lowest A W i = _ at h1
  change lowest A W j = _ at h2
  rw [h1, h2]
  exact hanti (Fin.rev_le_rev.2 (Fin.mk_le_mk.2 hij))

/-- The expansion in an orthonormal family of full size. -/
lemma expand {W : Submodule ℂ E} [FiniteDimensional ℂ W] {φ : Fin (finrank ℂ W) → E} (hφ : Orthonormal ℂ φ) (hW : ∀ j, φ j ∈ W) {v : E} (hv : v ∈ W) : v = ∑ j, (inner ℂ (φ j) v : ℂ) • φ j := by
  have h1 : Submodule.span ℂ (Set.range φ) = W :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hW j)) ((finrank_span_eq_card hφ.linearIndependent).trans (Fintype.card_fin _))
  rw [← h1] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  rw [← hc]
  exact sum_congr rfl fun j _ => by rw [hφ.inner_right_fintype c j]

lemma norm_fam {φ : Fin n → E} (hφ : Orthonormal ℂ φ) (c : Fin n → ℂ) : ‖∑ j, c j • φ j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  have h1 := hφ.inner_sum c c univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∑ i, (starRingEnd ℂ) (c i) * c i = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2] at h1
  exact Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)

/-- An operator with small values on the vectors that occur. -/
lemma small_on {φ : Fin n → E} (hφ : Orthonormal ℂ φ) {T : E →ₗ[ℂ] E} {z : Fin n → ℂ} (hT : ∀ j, T (φ j) = z j • φ j) {η : ℝ} (hη : 0 ≤ η) (c : Fin n → ℂ) (hc : ∀ j, c j = 0 ∨ ‖z j‖ ≤ η) :
    ‖T (∑ j, c j • φ j)‖ ≤ η * ‖∑ j, c j • φ j‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : T (∑ j, c j • φ j) = ∑ j, (c j * z j) • φ j := by rw [map_sum]; exact sum_congr rfl fun j _ => by rw [map_smul, hT, smul_smul]
  rw [e, mul_pow, norm_fam hφ, norm_fam hφ, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  rcases hc j with h | h
  · rw [h]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

omit [InnerProductSpace ℂ E] in
lemma first_sum (N : ℕ) {g : Fin n → E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j : Fin n, (j : ℕ) < N → ‖g j‖ ≤ C) : ‖∑ j : Fin n, if (j : ℕ) < N then g j else 0‖ ≤ N * C := by
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C fun j hj => h j (mem_filter.1 hj).2).trans ?_)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hC
  have h1 : (univ.filter fun j : Fin n => (j : ℕ) < N).card ≤ (range N).card := card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => by simpa using hj) fun a _ b _ hab => Fin.ext hab
  rw [card_range] at h1
  exact_mod_cast h1

/-- **Two operators with nearby eigenvectors.** -/
theorem near_ops {φ χ : Fin n → E} (hφ : Orthonormal ℂ φ) (hχ : Orthonormal ℂ χ) {T T' : E →ₗ[ℂ] E} {z z' : Fin n → ℂ} (hT : ∀ j, T (φ j) = z j • φ j) (hT' : ∀ j, T' (χ j) = z' j • χ j)
    {N : ℕ} {η δ K : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hz : ∀ j : Fin n, N ≤ j → ‖z j‖ ≤ η) (hz' : ∀ j : Fin n, N ≤ j → ‖z' j‖ ≤ η) (hzK : ∀ j, ‖z' j‖ ≤ K)
    (hd : ∀ j : Fin n, (j : ℕ) < N → ‖T (φ j) - T' (φ j)‖ ≤ 2 * δ) (hs : ∀ j : Fin n, (j : ℕ) < N → 1 - δ ^ 2 < ‖(inner ℂ (φ j) (χ j) : ℂ)‖ ^ 2)
    (h1 : ∀ v ∈ Submodule.span ℂ (Set.range φ), v = ∑ j, (inner ℂ (χ j) v : ℂ) • χ j) {v : E} (hv : v = ∑ j, (inner ℂ (φ j) v : ℂ) • φ j) :
    ‖T v - T' v‖ ≤ (N * (2 * δ) + N * (δ * K) + 2 * η) * ‖v‖ := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℂ, c = fun j => inner ℂ (φ j) v := ⟨_, rfl⟩
  have hc' : v = ∑ j, c j • φ j := by rw [hc]; exact hv
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ j : Fin n, (if (j : ℕ) < N then 0 else c j) • φ j := ⟨_, rfl⟩
  have hvu : v = (∑ j : Fin n, if (j : ℕ) < N then c j • φ j else 0) + u := by
    conv_lhs => rw [hc']
    rw [hu, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hun : ‖u‖ ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    conv_rhs => rw [hc']
    rw [hu, norm_fam hφ, norm_fam hφ]
    exact sum_le_sum fun j _ => by split_ifs <;> simp
  have hcv : ∀ j, ‖c j‖ ≤ ‖v‖ := fun j => by
    have := norm_inner_le_norm (𝕜 := ℂ) (φ j) v
    rw [hφ.1 j, one_mul] at this
    rw [hc]; exact this
  have huφ : ∀ j : Fin n, (j : ℕ) < N → (inner ℂ u (φ j) : ℂ) = 0 := fun j hj => by
    have h2 : (inner ℂ (φ j) u : ℂ) = 0 := by rw [hu, hφ.inner_right_fintype, ite_eq_left hj]
    rw [← inner_conj_symm, h2, map_zero]
  have a1 : ‖T u‖ ≤ η * ‖u‖ := by
    rw [hu]
    refine small_on hφ hT hη _ fun j => ?_
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr (hz j (not_lt.1 h))
  -- the other operator on the rest
  have hue : u = ∑ j, (inner ℂ (χ j) u : ℂ) • χ j := h1 u (by
    rw [hu]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℂ, a = fun j => inner ℂ (χ j) u := ⟨_, rfl⟩
  have hue' : u = ∑ j, a j • χ j := by rw [ha]; exact hue
  have haN : ∀ j : Fin n, (j : ℕ) < N → ‖a j‖ ≤ δ * ‖u‖ := fun j hj => by
    have h2 := near_line (hχ.1 j) (hφ.1 j)
    rw [norm_inner_symm (χ j)] at h2
    have h3 : ‖χ j - (inner ℂ (φ j) (χ j) : ℂ) • φ j‖ ≤ δ := le_of_sq_le_sq (by linarith [hs j hj]) hδ
    have h4 : (inner ℂ u (χ j) : ℂ) = inner ℂ u (χ j - (inner ℂ (φ j) (χ j) : ℂ) • φ j) := by rw [inner_sub_right, inner_smul_right, huφ j hj, mul_zero, sub_zero]
    rw [ha]
    change ‖(inner ℂ (χ j) u : ℂ)‖ ≤ _
    rw [norm_inner_symm, h4, mul_comm]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have a2 : ‖T' u‖ ≤ N * (δ * ‖u‖ * K) + η * ‖u‖ := by
    obtain ⟨w, hw⟩ : ∃ w, w = ∑ j : Fin n, (if (j : ℕ) < N then 0 else a j) • χ j := ⟨_, rfl⟩
    have h2 : T' u = (∑ j : Fin n, if (j : ℕ) < N then a j • T' (χ j) else 0) + T' w := by
      conv_lhs => rw [hue']
      rw [hw, map_sum, map_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by split_ifs <;> simp
    have h3 : ‖w‖ ≤ ‖u‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      conv_rhs => rw [hue']
      rw [hw, norm_fam hχ, norm_fam hχ]
      exact sum_le_sum fun j _ => by split_ifs <;> simp
    have h4 : ‖T' w‖ ≤ η * ‖w‖ := by
      rw [hw]
      refine small_on hχ hT' hη _ fun j => ?_
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr (hz' j (not_lt.1 h))
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add (first_sum N (by positivity) fun j hj => ?_) (h4.trans (mul_le_mul_of_nonneg_left h3 hη)))
    rw [hT', norm_smul, norm_smul, hχ.1 j, mul_one]
    exact mul_le_mul (haN j hj) (hzK j) (norm_nonneg _) (by positivity)
  have e : T v - T' v = (∑ j : Fin n, if (j : ℕ) < N then c j • (T (φ j) - T' (φ j)) else 0) + (T u - T' u) := by
    conv_lhs => rw [hvu]
    rw [map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [smul_sub]
  have a3 : ‖∑ j : Fin n, if (j : ℕ) < N then c j • (T (φ j) - T' (φ j)) else 0‖ ≤ N * (‖v‖ * (2 * δ)) := first_sum N (by positivity) fun j hj => by
    rw [norm_smul]; exact mul_le_mul (hcv j) (hd j hj) (norm_nonneg _) (norm_nonneg _)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add a3 ((norm_sub_le _ _).trans (add_le_add a1 a2))).trans ?_)
  have b1 := mul_le_mul_of_nonneg_left hun hη
  have b2 := mul_le_mul_of_nonneg_left hun (show 0 ≤ N * (δ * K) by positivity)
  nlinarith

end

end PairingMeasurements.ModeP
