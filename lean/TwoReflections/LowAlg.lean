/-
"Two Reflections at Fixed Common Spin", the low levels, part 9: linear algebra. The levels up to `C` of a symmetric matrix that joins two colours, and its kernel on
one colour, give orthonormal vectors `F` on that colour with `M² F = σ² F`, `0 ≤ σ ≤ C`.
-/
import HalfStrip.OperatorMatrix

namespace TwoReflections.Low

open Matrix Finset SquareRootGrowth SquareRootGrowth.Diam HalfStrip.Op

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- An orthonormal basis of a space of vectors. -/
lemma exists_onb (V : Submodule ℝ (ι → ℝ)) : ∃ b : Fin (Module.finrank ℝ V) → ι → ℝ, (∀ a, b a ∈ V) ∧ ∀ a a', b a ⬝ᵥ b a' = if a = a' then 1 else 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let V' : Submodule ℝ (EuclideanSpace ℝ ι) := V.map e.toLinearMap
  have hd : Module.finrank ℝ V' = Module.finrank ℝ V := LinearEquiv.finrank_map_eq e V
  let b := (stdOrthonormalBasis ℝ V').reindex (finCongr hd)
  refine ⟨fun a => WithLp.ofLp (b a : EuclideanSpace ℝ ι), fun a => ?_, fun a a' => ?_⟩
  · obtain ⟨v, hv, h⟩ := Submodule.mem_map.1 (b a).2
    have h' : v = WithLp.ofLp (b a : EuclideanSpace ℝ ι) := congrArg WithLp.ofLp h
    dsimp only
    rw [← h']; exact hv
  · have h := orthonormal_iff_ite.1 b.orthonormal a a'
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h

/-- **The vectors of the low levels.** -/
theorem exists_family (hM : M.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : n ≤ levelCount M C) :
    ∃ (F : Fin (Module.finrank ℝ (srcKer M col) + n) → ι → ℝ) (σ : Fin (Module.finrank ℝ (srcKer M col) + n) → ℝ), (∀ a, F a ∈ srcVec col) ∧
      (∀ a a', F a ⬝ᵥ F a' = if a = a' then 1 else 0) ∧ (∀ a, 0 ≤ σ a ∧ σ a ≤ C) ∧ ∀ a, M *ᵥ (M *ᵥ F a) = (σ a ^ 2) • F a := by
  classical
  unfold levelCount at hn
  rw [dite_eq_left hM] at hn
  obtain ⟨v, hv, -, ho⟩ := eigenbasis hM
  set P := univ.filter fun i => 0 < hM.eigenvalues i ∧ hM.eigenvalues i ≤ C with hPdef
  have hn' : n ≤ P.card := by convert hn
  obtain ⟨g⟩ : Nonempty (Fin n ↪ P) := Function.Embedding.nonempty_of_card_le (by simpa using hn')
  have hpos : ∀ k : P, 0 < hM.eigenvalues k ∧ hM.eigenvalues k ≤ C := fun k => (mem_filter.1 k.2).2
  have hfe : ∀ k, M *ᵥ flip col (v k) = (-hM.eigenvalues k) • flip col (v k) := fun k => by
    rw [mulVec_flip hcol, hv]
    funext i; unfold SquareRootGrowth.flip; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hff : ∀ x y : ι → ℝ, flip col x ⬝ᵥ flip col y = x ⬝ᵥ y := fun x y => sum_congr rfl fun i _ => by
    unfold SquareRootGrowth.flip; split_ifs <;> ring
  let s : ι → ι → ℝ := fun k => (√2)⁻¹ • (v k + flip col (v k))
  have hs : ∀ k, s k ∈ srcVec col := fun k i hi => by simp [s, SquareRootGrowth.flip, hi]
  have hvf : ∀ j k : P, v j ⬝ᵥ flip col (v k) = 0 := fun j k => eigen_orth hM (hv j) (hfe k) (by have := (hpos j).1; have := (hpos k).1; linarith)
  have hss : ∀ j k : P, s j ⬝ᵥ s k = if j = k then 1 else 0 := fun j k => by
    simp only [s]
    rw [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add, hff, hvf, dotProduct_comm (flip col _), hvf, ho, smul_smul, ← mul_inv,
      Real.mul_self_sqrt zero_le_two]
    by_cases h : j = k
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]; norm_num
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]; norm_num
  have hMs : ∀ k, M *ᵥ (M *ᵥ s k) = (hM.eigenvalues k ^ 2) • s k := fun k => by
    have h1 : M *ᵥ (v k + flip col (v k)) = hM.eigenvalues k • (v k - flip col (v k)) := by
      rw [mulVec_add, hfe, hv, smul_sub, neg_smul, sub_eq_add_neg]
    have h2 : M *ᵥ (v k - flip col (v k)) = hM.eigenvalues k • (v k + flip col (v k)) := by
      rw [mulVec_sub, hfe, hv, smul_add, neg_smul, sub_neg_eq_add]
    simp only [s]
    rw [mulVec_smul, h1, mulVec_smul, mulVec_smul, h2, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  obtain ⟨b, hb, hbo⟩ := exists_onb (srcKer M col)
  have hbs : ∀ a (k : P), b a ⬝ᵥ s k = 0 := fun a k => by
    have h1 : M *ᵥ b a = (0 : ℝ) • b a := by rw [zero_smul]; exact (hb a).2
    simp only [s]
    rw [dotProduct_smul, dotProduct_add, eigen_orth hM h1 (hv k) (hpos k).1.ne, eigen_orth hM h1 (hfe k) (by have := (hpos k).1; linarith)]
    simp
  refine ⟨Fin.append b fun j => s (g j), Fin.append (fun _ => 0) fun j => hM.eigenvalues (g j : P), fun a => ?_, fun a a' => ?_, fun a => ?_, fun a => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · rw [Fin.append_left]; exact (hb a).1
    · rw [Fin.append_right]; exact hs _
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> refine Fin.addCases (fun a' => ?_) (fun a' => ?_) a'
    · rw [Fin.append_left, Fin.append_left, hbo]
      simp
    · rw [Fin.append_left, Fin.append_right, hbs, ite_eq_right]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · rw [Fin.append_left, Fin.append_right, dotProduct_comm, hbs, ite_eq_right]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · rw [Fin.append_right, Fin.append_right, hss]
      simp [g.injective.eq_iff]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · rw [Fin.append_left]; exact ⟨le_rfl, hC⟩
    · rw [Fin.append_right]; exact ⟨(hpos _).1.le, (hpos _).2⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · rw [Fin.append_left, Fin.append_left, (hb a).2, mulVec_zero]; simp
    · rw [Fin.append_right, Fin.append_right]; exact hMs _

end TwoReflections.Low
