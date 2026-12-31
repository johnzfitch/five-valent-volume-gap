/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 2.1: the chain of the pairing
`(a, M | b, c)`, its links, and the vector on the odd sites that belongs to `q_min`.
-/
import SharpHalfGap.Kernel

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-- The vector on the odd sites of a nonzero chain for the eigenvalue modulus `q_min`. -/
lemma exists_odd_vector {n : ℕ} {c : ℕ → ℝ} (h : jacobi n c ≠ 0) :
    ∃ z : ℕ → ℝ, z 0 = 0 ∧ (∀ i, n < 2 * i → z i = 0) ∧ 0 < ∑ i ∈ range (n / 2 + 1), z i ^ 2 ∧
      ∑ i ∈ range ((n + 1) / 2), (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2 =
        qmin (jacobi n c) ^ 2 * ∑ i ∈ range (n / 2 + 1), z i ^ 2 := by
  have hH := jacobi_isHermitian n c
  obtain ⟨μ, hμ, h0, hq⟩ := (qmin_isLeast h hH).1
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (jacobi_bipartite' n c) hμ h0
  obtain ⟨z, hz0, hz, rfl⟩ := exists_oddVec (x := x) fun i hi => hx i (by
    simpa [oddSite] using hi)
  refine ⟨z, hz0, hz, ?_, ?_⟩
  · rw [← sum_sq_oddVec n z hz0, sum_sq_eq_dotProduct]
    exact dotProduct_self_pos hx0
  · rw [← sum_sq_jacobi_oddVec c hz0 hz, ← sum_sq_oddVec n z hz0, sum_sq_eq_dotProduct,
      sum_sq_eq_dotProduct, ← dotProduct_mulVec_symm hH, hxx, dotProduct_smul, smul_eq_mul, hq,
      sq_abs]

/-- The grid is a chain with `n` sites, for a prescribed form of the number of sites and of the
lowest label. -/
lemma grid_chain {a b c M n d : ℕ} (hpar : (1 + a + M + b + c) % 2 = 0)
    (hlow : halfLow a M b c = d) (hn : halfHigh a M b c - halfLow a M b c = n) :
    qmin (gridMatrix 2 2 1 a M b c) = qmin (jacobi n fun k => halfLink 2 2 a M b c (d + k)) ∧
      (gridMatrix 2 2 1 a M b c ≠ 0 → jacobi n (fun k => halfLink 2 2 a M b c (d + k)) ≠ 0) := by
  have h := halfGrid_eq_jacobi (a₂ := a) (a₃ := M) (a₄ := b) (a₅ := c) 2 2 hpar
  subst hlow hn
  rw [← h]
  refine ⟨(qmin_submatrix _ _).symm, fun h1 h2 => h1 ?_⟩
  ext i j
  have := congrFun (congrFun h2 ((halfEquiv hpar).symm i)) ((halfEquiv hpar).symm j)
  simpa using this

/-- A link with weight `2`. -/
lemma two_mul_halfPairLink {a b l : ℕ} {Y : ℝ}
    (h : (((a : ℝ) + b + 2) ^ 2 - (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 - ((a : ℝ) - b) ^ 2) = 16 * Y) :
    |(2 : ℝ)| * halfPairLink a b l = 2 * √Y := by
  rw [halfPairLink, h, Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The links of the pair `(a, a + d)`, at the even places. -/
lemma link_even (a b c d i : ℕ) : halfLink 2 2 a (a + d) b c (d + 2 * i) =
    2 * √((i * (d + i)) * ((a + 1 - i) * (a + d + 1 + i))) := by
  rw [halfLink, ite_eq_left (by omega)]
  refine two_mul_halfPairLink ?_
  push_cast
  ring

/-- The links of the pair `(b, c)`, at the odd places. -/
lemma link_odd (a b c d i : ℕ) : halfLink 2 2 a (a + d) b c (d + (2 * i + 1)) =
    2 * √((((b : ℝ) + c + 2) ^ 2 - (d + (2 * i + 1)) ^ 2) *
      ((d + (2 * i + 1)) ^ 2 - ((b : ℝ) - c) ^ 2) / 16) := by
  rw [halfLink, ite_eq_right (by omega)]
  refine two_mul_halfPairLink ?_
  push_cast
  ring

end SharpHalfGap
