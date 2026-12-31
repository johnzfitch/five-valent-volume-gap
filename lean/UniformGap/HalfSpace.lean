/-
"A Uniform Volume Gap at Equal Weights", Corollary 1.2 (five-valent classification) in its geometric form:
for five tangents in general position the nonzero volumes accumulate at zero exactly if the tangents lie in no
closed half-space through the origin.

The combinatorial form, with a reduced sign `±4`, is `vertex_gap_iff` in `Vertex.lean`. Here the two conditions
are compared. A reduced sign `±4` gives four vectors with a strictly positive linear relation, and these lie in
no closed half-space. Without a reduced sign `±4` two of the vectors span a plane that has the other three on one
side; this is a property of all `1024` sign vectors, checked in the kernel.
-/
import UniformGap.Vertex

namespace UniformGap

open Matrix VolumeGap

/-! ### A reduced sign `±4` excludes a half-space -/

/-- The linear relation of four vectors in space, applied to `n`. -/
lemma relation_four (n a b c d : Fin 3 → ℝ) :
    det ![b, c, d] * (n ⬝ᵥ a) - det ![a, c, d] * (n ⬝ᵥ b) + det ![a, b, d] * (n ⬝ᵥ c) -
      det ![a, b, c] * (n ⬝ᵥ d) = 0 := by
  simp only [det_rows, dotProduct, Fin.sum_univ_three]
  ring

/-- A vector orthogonal to three independent vectors is zero. -/
lemma eq_zero_of_orthogonal {n a b c : Fin 3 → ℝ} (h : det ![a, b, c] ≠ 0) (ha : n ⬝ᵥ a = 0)
    (hb : n ⬝ᵥ b = 0) (hc : n ⬝ᵥ c = 0) : n = 0 := by
  rw [det_rows] at h
  simp only [dotProduct, Fin.sum_univ_three] at ha hb hc
  funext i
  refine (mul_eq_zero.1 (?_ : _ * n i = 0)).resolve_left h
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (b 1 * c 2 - b 2 * c 1) * ha - (a 1 * c 2 - a 2 * c 1) * hb +
      (a 1 * b 2 - a 2 * b 1) * hc
  · linear_combination -(b 0 * c 2 - b 2 * c 0) * ha + (a 0 * c 2 - a 2 * c 0) * hb -
      (a 0 * b 2 - a 2 * b 0) * hc
  · linear_combination (b 0 * c 1 - b 1 * c 0) * ha - (a 0 * c 1 - a 1 * c 0) * hb +
      (a 0 * b 1 - a 1 * b 0) * hc

lemma sign_cases (x : ℝ) : ((SignType.sign x : ℤ) = 1 ∧ 0 < x) ∨ ((SignType.sign x : ℤ) = 0 ∧ x = 0) ∨
    ((SignType.sign x : ℤ) = -1 ∧ x < 0) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr (Or.inr ⟨by simp [sign_neg h], h⟩)
  · exact Or.inr (Or.inl ⟨by simp [h], h⟩)
  · exact Or.inl ⟨by simp [sign_pos h], h⟩

/-- Four vectors with the alternating sum of the signs of the minors equal to `±4` lie in no closed
half-space. -/
lemma eq_zero_of_four {n a b c d : Fin 3 → ℝ}
    (h : |(SignType.sign (det ![a, b, c]) : ℤ) - SignType.sign (det ![a, b, d]) +
      SignType.sign (det ![a, c, d]) - SignType.sign (det ![b, c, d])| = 4)
    (ha : 0 ≤ n ⬝ᵥ a) (hb : 0 ≤ n ⬝ᵥ b) (hc : 0 ≤ n ⬝ᵥ c) (hd : 0 ≤ n ⬝ᵥ d) : n = 0 := by
  have hrel := relation_four n a b c d
  have key : (0 < det ![a, b, c] ∧ det ![a, b, d] < 0 ∧ 0 < det ![a, c, d] ∧ det ![b, c, d] < 0) ∨
      (det ![a, b, c] < 0 ∧ 0 < det ![a, b, d] ∧ det ![a, c, d] < 0 ∧ 0 < det ![b, c, d]) := by
    rcases sign_cases (det ![a, b, c]) with ⟨e1, h1⟩ | ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
    rcases sign_cases (det ![a, b, d]) with ⟨e2, h2⟩ | ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
    rcases sign_cases (det ![a, c, d]) with ⟨e3, h3⟩ | ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
    rcases sign_cases (det ![b, c, d]) with ⟨e4, h4⟩ | ⟨e4, h4⟩ | ⟨e4, h4⟩ <;>
    rw [e1, e2, e3, e4] at h <;>
    first
      | exact Or.inl ⟨h1, h2, h3, h4⟩
      | exact Or.inr ⟨h1, h2, h3, h4⟩
      | exact absurd h (by decide)
  rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have p1 := mul_nonneg (neg_pos.2 h4).le ha
    have p2 := mul_nonneg h3.le hb
    have p3 := mul_nonneg (neg_pos.2 h2).le hc
    have p4 := mul_nonneg h1.le hd
    refine eq_zero_of_orthogonal h1.ne' ?_ ?_ ?_
    · exact (mul_eq_zero.1 (by linarith : det ![b, c, d] * (n ⬝ᵥ a) = 0)).resolve_left h4.ne
    · exact (mul_eq_zero.1 (by linarith : det ![a, c, d] * (n ⬝ᵥ b) = 0)).resolve_left h3.ne'
    · exact (mul_eq_zero.1 (by linarith : det ![a, b, d] * (n ⬝ᵥ c) = 0)).resolve_left h2.ne
  · have p1 := mul_nonneg h4.le ha
    have p2 := mul_nonneg (neg_pos.2 h3).le hb
    have p3 := mul_nonneg h2.le hc
    have p4 := mul_nonneg (neg_pos.2 h1).le hd
    refine eq_zero_of_orthogonal h1.ne ?_ ?_ ?_
    · exact (mul_eq_zero.1 (by linarith : det ![b, c, d] * (n ⬝ᵥ a) = 0)).resolve_left h4.ne'
    · exact (mul_eq_zero.1 (by linarith : det ![a, c, d] * (n ⬝ᵥ b) = 0)).resolve_left h3.ne
    · exact (mul_eq_zero.1 (by linarith : det ![a, b, d] * (n ⬝ᵥ c) = 0)).resolve_left h2.ne'

/-! ### Without a reduced sign `±4` there is a half-space -/

/-- For each of the `1024` sign vectors a reduced sign is `±4`, or two edges have the three others on one
side. The entries `0`, `1`, `2` of `chiVal` stand for the signs `-1`, `0`, `1`. -/
lemma sign_table : ∀ n < 1024,
    (∃ T ∈ ([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] : List (Fin 5 × Fin 5 × Fin 5)),
      (SignCode.chiVal n T.1 T.2.1 T.2.2 = 2 ∧ SignCode.chiVal n T.1 T.2.1 (4 : Fin 5) = 0 ∧
        SignCode.chiVal n T.1 T.2.2 (4 : Fin 5) = 2 ∧ SignCode.chiVal n T.2.1 T.2.2 (4 : Fin 5) = 0) ∨
      (SignCode.chiVal n T.1 T.2.1 T.2.2 = 0 ∧ SignCode.chiVal n T.1 T.2.1 (4 : Fin 5) = 2 ∧
        SignCode.chiVal n T.1 T.2.2 (4 : Fin 5) = 0 ∧ SignCode.chiVal n T.2.1 T.2.2 (4 : Fin 5) = 2)) ∨
    ∃ I K : Fin 5, I ≠ K ∧ ∀ L : Fin 5, 1 ≤ SignCode.chiVal n I K L := by
  decide +kernel

/-- **The geometric lemma.** For five vectors in general position a reduced sign is `±4` if and only if the
vectors lie in no closed half-space through the origin. -/
theorem reducedSign_four_iff {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∃ k, |reducedSign (signOfVectors v) k| = 4) ↔
      ¬∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, 0 ≤ n ⬝ᵥ v i := by
  constructor
  · rintro ⟨k, hk⟩ ⟨n, hn, h⟩
    refine hn ?_
    simp only [reducedSign, chi_signOfVectors hv] at hk
    fin_cases k
    · exact eq_zero_of_four hk (h 0) (h 1) (h 2) (h 4)
    · exact eq_zero_of_four hk (h 0) (h 1) (h 3) (h 4)
    · exact eq_zero_of_four hk (h 0) (h 2) (h 3) (h 4)
    · exact eq_zero_of_four hk (h 1) (h 2) (h 3) (h 4)
  · intro h
    obtain ⟨m, hm, he⟩ := exists_code (signOfVectors v)
    rcases sign_table m hm with ⟨T, hT, h4⟩ | ⟨I, K, hIK, hL⟩
    · have key : |chi (signOfVectors v) T.1 T.2.1 T.2.2 - chi (signOfVectors v) T.1 T.2.1 4 +
          chi (signOfVectors v) T.1 T.2.2 4 - chi (signOfVectors v) T.2.1 T.2.2 4| = 4 := by
        simp only [← he, chi_ofCode]
        rcases h4 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rw [h1, h2, h3, h4] <;> decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact ⟨0, key⟩
      · exact ⟨1, key⟩
      · exact ⟨2, key⟩
      · exact ⟨3, key⟩
    · refine absurd ⟨![v I 1 * v K 2 - v I 2 * v K 1, v I 2 * v K 0 - v I 0 * v K 2,
        v I 0 * v K 1 - v I 1 * v K 0], fun h0 => ?_, fun L => ?_⟩ h
      · -- a third edge is not coplanar with the two
        obtain ⟨L, h1, h2⟩ : ∃ L : Fin 5, I ≠ L ∧ K ≠ L := by
          clear h0 hL; revert I K; decide
        have hc : chi (signOfVectors v) I K L ≠ 0 := by
          rcases chi_cases (signOfVectors v) I K L with ⟨h, -⟩ | ⟨t, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
          · exact absurd h (by tauto)
          · rw [h, signVal]; split_ifs <;> decide
          · rw [h, signVal]; split_ifs <;> decide
        rw [chi_signOfVectors hv] at hc
        have e0 := congrFun h0 0
        have e1 := congrFun h0 1
        have e2 := congrFun h0 2
        simp at e0 e1 e2
        refine hc ?_
        have : det ![v I, v K, v L] = 0 := by
          rw [det_rows]; linear_combination v L 0 * e0 + v L 1 * e1 + v L 2 * e2
        simp [this]
      · have hc : 0 ≤ chi (signOfVectors v) I K L := by
          rw [← he, chi_ofCode]; have := hL L; omega
        rw [chi_signOfVectors hv] at hc
        have e : ![v I 1 * v K 2 - v I 2 * v K 1, v I 2 * v K 0 - v I 0 * v K 2,
            v I 0 * v K 1 - v I 1 * v K 0] ⬝ᵥ v L = det ![v I, v K, v L] := by
          rw [det_rows]; simp [dotProduct, Fin.sum_univ_three]; ring
        rw [e]
        rcases sign_cases (det ![v I, v K, v L]) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact h.le
        · exact h.ge
        · rw [h] at hc; exact absurd hc (by decide)

/-- **Corollary 1.2**, the gap: the nonzero eigenvalues of the operator of a vertex with five tangents in general
position are bounded away from zero, uniformly in the positive spins, if and only if the tangents lie in a closed
half-space through the origin. -/
theorem vertex_gap_iff_halfspace {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∃ g : ℝ, 0 < g ∧ ∀ (a : Fin 5 → ℕ) (μ : ℂ), (∀ i, 1 ≤ a i) →
        IsInvEigenvalue a (volumeQ a (tangentSign v)) μ → μ ≠ 0 → g ≤ ‖μ‖) ↔
      ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, 0 ≤ n ⬝ᵥ v i := by
  rw [vertex_gap_iff hv, reducedSign_four_iff hv, not_not]

/-- **Corollary 1.2 (five-valent classification)**, as in the paper: for five tangents in general position the
nonzero volumes `√|μ|`, `μ` an eigenvalue of the operator on the invariant space, accumulate at zero over the
positive spins if and only if the tangents lie in no closed half-space through the origin. -/
theorem volumes_accumulate_iff_halfspace {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∀ ε : ℝ, 0 < ε → ∃ (a : Fin 5 → ℕ) (μ : ℂ), (∀ i, 1 ≤ a i) ∧
        IsInvEigenvalue a (volumeQ a (tangentSign v)) μ ∧ 0 < √‖μ‖ ∧ √‖μ‖ < ε) ↔
      ¬∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∀ i, 0 ≤ n ⬝ᵥ v i := by
  rw [← vertex_gap_iff_halfspace hv]
  constructor
  · rintro h ⟨g, hg, hgap⟩
    obtain ⟨a, μ, ha, hμ, h0, hlt⟩ := h (√g) (Real.sqrt_pos.2 hg)
    have h1 := hgap a μ ha hμ (norm_pos_iff.1 (Real.sqrt_pos.1 h0))
    exact absurd hlt (not_lt.2 (Real.sqrt_le_sqrt h1))
  · intro h ε hε
    by_contra hcon
    refine h ⟨ε ^ 2, by positivity, fun a μ ha hμ h0 => ?_⟩
    by_contra hlt
    exact hcon ⟨a, μ, ha, hμ, Real.sqrt_pos.2 (norm_pos_iff.2 h0),
      (Real.sqrt_lt' hε).2 (not_le.1 hlt)⟩

end UniformGap
