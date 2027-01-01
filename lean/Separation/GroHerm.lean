/-
The Hermitian matrices that a matrix `M` with determinant one and two different multipliers preserves up to a sign, with one null vector, have real dimension one.
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Separation.Hrm

open Matrix Complex ComplexConjugate

variable {C C₁ C₂ M : Matrix (Fin 2) (Fin 2) ℂ} {u v w b : Fin 2 → ℂ}

/-- The sesquilinear form. -/
noncomputable def hh (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : ℂ := star u ⬝ᵥ C.mulVec v

/-- The determinant of two vectors. -/
def dt (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

lemma hh_eq (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : hh C u v = conj (u 0) * (C 0 0 * v 0 + C 0 1 * v 1) + conj (u 1) * (C 1 0 * v 0 + C 1 1 * v 1) := by
  simp [hh, dotProduct, mulVec, Fin.sum_univ_two]

lemma mv_eq (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : M.mulVec v 0 = M 0 0 * v 0 + M 0 1 * v 1 ∧ M.mulVec v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

lemma hh_conj (hC : C.IsHermitian) (u v : Fin 2 → ℂ) : conj (hh C u v) = hh C v u := by
  have h : ∀ i j, conj (C i j) = C j i := fun i j => hC.apply j i
  rw [hh_eq, hh_eq]; simp only [map_add, map_mul, conj_conj, h]; ring

lemma hh_map (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) : hh (M.conjTranspose * C * M) u v = hh C (M.mulVec u) (M.mulVec v) := by
  unfold hh
  rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc]

lemma hh_smul (C : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (u v : Fin 2 → ℂ) : hh (a • C) u v = a * hh C u v := by
  rw [hh_eq, hh_eq]; simp only [Matrix.smul_apply, smul_eq_mul]; ring

lemma hh_comb (C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) (a c : ℂ) (u v : Fin 2 → ℂ) : hh (a • C₁ + c • C₂) u v = a * hh C₁ u v + c * hh C₂ u v := by
  simp only [hh_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- The conjugate of the trace. -/
theorem trace_conj (hC : C.IsHermitian) (h0 : C ≠ 0) {ε : ℝ} (hε : ε ^ 2 = 1) (hM : M.conjTranspose * C * M = (ε : ℂ) • C) (hd : M.det = 1) : conj M.trace = ε * M.trace := by
  have e1 : (ε : ℂ) * ε = 1 := by rw [← ofReal_mul, ← pow_two, hε, ofReal_one]
  have h1 : M.conjTranspose * C = (ε : ℂ) • (C * M.adjugate) := by
    calc M.conjTranspose * C = M.conjTranspose * C * (M * M.adjugate) := by rw [mul_adjugate, hd, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hM, Matrix.smul_mul]
  have h2 : M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]
  have h3 : M.conjTranspose * C = ((ε : ℂ) * M.trace) • C - (ε : ℂ) • (C * M) := by
    rw [h1, h2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
  have h4 := congrArg conjTranspose h3
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hC.eq, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_mul, hC.eq, h3] at h4
  have h5 : (conj M.trace - ε * M.trace) • C = 0 := by
    have se : star (ε : ℂ) = ε := conj_ofReal ε
    have h6 := congrArg (fun X => (ε : ℂ) • X) h4
    simp only [star_mul', se, smul_sub, smul_smul, e1, ← mul_assoc, one_mul, one_smul] at h6
    have h7 : star M.trace • C = ((ε : ℂ) * M.trace) • C := by linear_combination (norm := module) (-1 : ℂ) • h6
    rw [sub_smul, sub_eq_zero]; exact h7
  exact sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0)

/-- Two eigenvectors with different multipliers. -/
lemma exists_eigen (hd : M.det = 1) (hT : M.trace ^ 2 ≠ 4) : ∃ (ν₁ ν₂ : ℂ) (v₁ v₂ : Fin 2 → ℂ), ν₁ * ν₂ = 1 ∧ ν₁ ≠ ν₂ ∧ ν₁ + ν₂ = M.trace ∧ M.mulVec v₁ = ν₁ • v₁ ∧ M.mulVec v₂ = ν₂ • v₂ ∧ dt v₁ v₂ ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace ^ 2 - 4) two_pos
  have s0 : s ≠ 0 := by rintro rfl; apply hT; linear_combination -hs
  have ex : ∀ ν : ℂ, ν ^ 2 - M.trace * ν + 1 = 0 → ∃ v, v ≠ 0 ∧ M.mulVec v = ν • v := fun ν hν => by
    have h1 : (M - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [det_fin_two] at hd ⊢
      rw [trace_fin_two] at hν
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero]
      linear_combination hν + hd
    obtain ⟨v, h2, h3⟩ := exists_mulVec_eq_zero_iff.2 h1
    refine ⟨v, h2, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h3
    exact h3
  obtain ⟨v₁, a0, a1⟩ := ex ((M.trace + s) / 2) (by linear_combination hs / 4)
  obtain ⟨v₂, b0, b1⟩ := ex ((M.trace - s) / 2) (by linear_combination hs / 4)
  have ne : (M.trace + s) / 2 ≠ (M.trace - s) / 2 := fun h => s0 (by linear_combination h)
  refine ⟨_, _, v₁, v₂, by linear_combination -hs / 4, ne, by ring, a1, b1, fun h => ?_⟩
  -- proportional eigenvectors have the same eigenvalue
  unfold dt at h
  obtain ⟨a2, a3⟩ := mv_eq M v₁
  obtain ⟨b2, b3⟩ := mv_eq M v₂
  rw [a1] at a2 a3
  rw [b1] at b2 b3
  simp only [Pi.smul_apply, smul_eq_mul] at a2 a3 b2 b3
  have k : ∀ i j, ((M.trace + s) / 2 - (M.trace - s) / 2) * (v₁ i * v₂ j) = 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination v₂ 0 * a2 - v₁ 0 * b2 + M 0 1 * h * (-1)
    · linear_combination v₂ 1 * a2 - v₁ 1 * b2 + (M 0 0 - (M.trace - s) / 2) * h
    · linear_combination v₂ 0 * a3 - v₁ 0 * b3 + ((M.trace - s) / 2 - M 1 1) * h
    · linear_combination v₂ 1 * a3 - v₁ 1 * b3 + M 1 0 * h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b0
  exact (mul_ne_zero (sub_ne_zero.2 ne) (mul_ne_zero hi hj)) (k i j)

/-- A Hermitian form that vanishes on a basis is zero. -/
lemma zero_of (hC : C.IsHermitian) (hd : dt u v ≠ 0) (h1 : hh C u u = 0) (h2 : hh C v v = 0) (h3 : hh C u v = 0) : C = 0 := by
  have h4 : hh C v u = 0 := by rw [← hh_conj hC, h3, map_zero]
  have key : ∀ x y, hh C x y = 0 := fun x y => by
    have e : ∀ x : Fin 2 → ℂ, ∀ i, x i = (dt x v * u i + dt u x * v i) / dt u v := fun x i => by
      rw [eq_div_iff hd]; unfold dt; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
    have e2 : hh C x y = (conj (dt x v) * dt y v * hh C u u + conj (dt x v) * dt u y * hh C u v + conj (dt u x) * dt y v * hh C v u + conj (dt u x) * dt u y * hh C v v) / (conj (dt u v) * dt u v) := by
      rw [hh_eq C x y, e x 0, e x 1, e y 0, e y 1, hh_eq, hh_eq, hh_eq, hh_eq]
      have := (map_ne_zero (starRingEnd ℂ)).2 hd
      simp only [map_div₀, map_add, map_mul]
      field_simp
      ring
    rw [e2, h1, h2, h3, h4]; simp
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  rw [hh_eq] at this
  fin_cases i <;> fin_cases j <;> simpa using this

/-- **Real dimension one.** -/
theorem dim_one (h₁ : C₁.IsHermitian) (h₂ : C₂.IsHermitian) {ε : ℝ} (hε : ε ^ 2 = 1) (m₁ : M.conjTranspose * C₁ * M = (ε : ℂ) • C₁) (m₂ : M.conjTranspose * C₂ * M = (ε : ℂ) • C₂)
    (hd : M.det = 1) (hT : M.trace ^ 2 ≠ 4) (n₁ : hh C₁ b b = 0) (n₂ : hh C₂ b b = 0) (hb : ∀ (ν : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M.mulVec v = ν • v → dt v b ≠ 0) :
    ∃ r t : ℝ, (r, t) ≠ 0 ∧ (r : ℂ) • C₁ + (t : ℂ) • C₂ = 0 := by
  obtain ⟨ν₁, ν₂, v₁, v₂, a1, a2, -, a4, a5, a6⟩ := exists_eigen hd hT
  have v1 : v₁ ≠ 0 := by rintro rfl; apply a6; simp [dt]
  have v2 : v₂ ≠ 0 := by rintro rfl; apply a6; simp [dt]
  have b1 := hb _ _ v1 a4
  have b2 := hb _ _ v2 a5
  have ν1 : ν₁ ≠ 0 := left_ne_zero_of_mul_eq_one a1
  have ν2 : ν₂ ≠ 0 := right_ne_zero_of_mul_eq_one a1
  -- the class of matrices
  let Q : Matrix (Fin 2) (Fin 2) ℂ → Prop := fun C => C.IsHermitian ∧ M.conjTranspose * C * M = (ε : ℂ) • C ∧ hh C b b = 0
  have rel : ∀ C, Q C → (conj ν₁ * ν₁ * hh C v₁ v₁ = ε * hh C v₁ v₁) ∧ (conj ν₂ * ν₂ * hh C v₂ v₂ = ε * hh C v₂ v₂) ∧ conj ν₁ * ν₂ * hh C v₁ v₂ = ε * hh C v₁ v₂ := fun C hC => by
    have g : ∀ (a c : ℂ) (u v : Fin 2 → ℂ), hh C (a • u) (c • v) = conj a * c * hh C u v := fun a c u v => by
      rw [hh_eq, hh_eq]; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
    refine ⟨?_, ?_, ?_⟩ <;> rw [← hh_smul C (ε : ℂ), ← hC.2.1, hh_map]
    · rw [a4, g]
    · rw [a5, g]
    · rw [a4, a5, g]
  have eb : ∀ C, hh C b b * (conj (dt v₁ v₂) * dt v₁ v₂) = conj (dt b v₂) * dt b v₂ * hh C v₁ v₁ + conj (dt b v₂) * dt v₁ b * hh C v₁ v₂ + conj (dt v₁ b) * dt b v₂ * hh C v₂ v₁ + conj (dt v₁ b) * dt v₁ b * hh C v₂ v₂ := fun C => by
    simp only [hh_eq]; unfold dt; simp only [map_sub, map_mul]; ring
  have b2' : dt b v₂ ≠ 0 := by
    have : dt b v₂ = -dt v₂ b := by unfold dt; ring
    rw [this]; exact neg_ne_zero.2 b2
  have comb : ∀ C₁ C₂, Q C₁ → Q C₂ → ∀ r t : ℝ, Q ((r : ℂ) • C₁ + (t : ℂ) • C₂) := fun C₁ C₂ h h' r t => by
    refine ⟨?_, ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h.1.eq, h'.1.eq]
      rw [show star (r : ℂ) = r from conj_ofReal r, show star (t : ℂ) = t from conj_ofReal t]
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, h.2.1, h'.2.1, smul_add, smul_comm, smul_comm (t : ℂ)]
    · rw [hh_comb, h.2.2, h'.2.2]; ring
  -- a real functional that determines the matrix
  obtain ⟨φ, hφ, hφ0⟩ : ∃ φ : Matrix (Fin 2) (Fin 2) ℂ → ℝ, (∀ C₁ C₂ (r t : ℝ), φ ((r : ℂ) • C₁ + (t : ℂ) • C₂) = r * φ C₁ + t * φ C₂) ∧ ∀ C, Q C → φ C = 0 → C = 0 := by
    by_cases hc : conj ν₁ * ν₁ = ε
    · refine ⟨fun C => (hh C v₁ v₁).re, fun C₁ C₂ r t => by simp only [hh_comb]; simp, fun C hC h0 => ?_⟩
      obtain ⟨-, -, r3⟩ := rel C hC
      have x0 : hh C v₁ v₂ = 0 := by
        have : (conj ν₁ * ν₂ - ε) * hh C v₁ v₂ = 0 := by rw [sub_mul, r3, sub_self]
        refine (mul_eq_zero.1 this).resolve_left fun h => a2 ?_
        rw [← hc, ← mul_sub] at h
        exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ((map_ne_zero _).2 ν1))).symm
      have y0 : hh C v₁ v₁ = 0 := Complex.ext h0 (Complex.conj_eq_iff_im.1 (hh_conj hC.1 _ _))
      have z0 := eb C
      rw [hC.2.2, y0, x0, ← hh_conj hC.1, x0] at z0
      have z1 : conj (dt v₁ b) * dt v₁ b * hh C v₂ v₂ = 0 := by linear_combination (norm := (simp; try ring)) -z0
      exact zero_of hC.1 a6 y0 ((mul_eq_zero.1 z1).resolve_left (mul_ne_zero ((map_ne_zero _).2 b1) b1)) x0
    · have hc2 : conj ν₂ * ν₂ ≠ ε := fun h => hc (by
        have e1 : (ε : ℂ) * ε = 1 := by rw [← ofReal_mul, ← pow_two, hε, ofReal_one]
        have e2 : (conj ν₁ * ν₁) * (conj ν₂ * ν₂) = 1 := by
          rw [show (conj ν₁ * ν₁) * (conj ν₂ * ν₂) = conj (ν₁ * ν₂) * (ν₁ * ν₂) by rw [map_mul]; ring, a1]; simp
        rw [h] at e2
        linear_combination ε * e2 - (conj ν₁ * ν₁) * e1)
      refine ⟨fun C => (conj (dt b v₂) * dt v₁ b * hh C v₁ v₂).im, fun C₁ C₂ r t => ?_, fun C hC h0 => ?_⟩
      · simp only [hh_comb]
        rw [show conj (dt b v₂) * dt v₁ b * (r * hh C₁ v₁ v₂ + t * hh C₂ v₁ v₂) = r * (conj (dt b v₂) * dt v₁ b * hh C₁ v₁ v₂) + t * (conj (dt b v₂) * dt v₁ b * hh C₂ v₁ v₂) by ring,
          add_im, im_ofReal_mul, im_ofReal_mul]
      · obtain ⟨r1, r2, -⟩ := rel C hC
        have x1 : hh C v₁ v₁ = 0 := (mul_eq_zero.1 (by rw [sub_mul, r1, sub_self] : (conj ν₁ * ν₁ - ε) * hh C v₁ v₁ = 0)).resolve_left (sub_ne_zero.2 hc)
        have x2 : hh C v₂ v₂ = 0 := (mul_eq_zero.1 (by rw [sub_mul, r2, sub_self] : (conj ν₂ * ν₂ - ε) * hh C v₂ v₂ = 0)).resolve_left (sub_ne_zero.2 hc2)
        have z0 := eb C
        rw [hC.2.2, x1, x2, ← hh_conj hC.1 v₁ v₂] at z0
        set X := conj (dt b v₂) * dt v₁ b * hh C v₁ v₂ with hX
        have z1 : X + conj X = 0 := by
          rw [hX]; simp only [map_mul, conj_conj]
          linear_combination -z0
        have z2 : X = 0 := by
          refine Complex.ext ?_ h0
          have := congrArg Complex.re z1
          simp only [add_re, conj_re, zero_re] at this ⊢
          linarith
        exact zero_of hC.1 a6 x1 x2 ((mul_eq_zero.1 z2).resolve_left (mul_ne_zero ((map_ne_zero _).2 b2') b1))
  have q1 : Q C₁ := ⟨h₁, m₁, n₁⟩
  have q2 : Q C₂ := ⟨h₂, m₂, n₂⟩
  by_cases h0 : φ C₂ = 0 ∧ φ C₁ = 0
  · refine ⟨1, 0, by simp, ?_⟩
    rw [hφ0 C₁ q1 h0.2]; simp
  · refine ⟨φ C₂, -φ C₁, fun h => h0 ?_, hφ0 _ (comb C₁ C₂ q1 q2 _ _) (by rw [hφ]; ring)⟩
    obtain ⟨p1, p2⟩ := Prod.ext_iff.1 h
    exact ⟨p1, neg_eq_zero.1 p2⟩

end Separation.Hrm
