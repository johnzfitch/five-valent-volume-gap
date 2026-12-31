/-
One triple product with a spin-1/2 edge ("The Volume Gap at Five-Valent Vertices", Section 9). By the Pauli
relations `A = 2 s·x + 1/2` and `B = 2 s·y + 1/2` have the scalar squares `(j + 1/2)²`, the triple product
is their commutator and their anticommutator is the Casimir of `s + x + y` up to a scalar. So `|q̂|²` is a
polynomial in this Casimir, 16 times Heron's formula for the squared area.
-/
import VolumeGap.OperatorGrid
import VolumeGap.NormalFormRelabel

namespace VolumeGap

open Matrix Finset Racah

section Pauli

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relations of the spin matrices of spin `1/2`. -/
structure IsPauli (s : Fin 3 → A) : Prop where
  sq : ∀ k, s k * s k = (1 / 4 : ℂ) • 1
  up : ∀ k, s k * s (k + 1) = (Complex.I / 2) • s (k + 2)
  down : ∀ k, s (k + 1) * s k = (-(Complex.I / 2)) • s (k + 2)

variable {s x y : Fin 3 → A}

lemma pauli_mul (hs : IsPauli s) (hx : Comm s x) :
    dot s x * dot s y = (1 / 4 : ℂ) • dot x y + (Complex.I / 2) • dot s (cross x y) := by
  have t : ∀ k l, s k * x k * (s l * y l) = s k * s l * (x k * y l) := by
    intro k l
    rw [mul_assoc, ← mul_assoc (x k), ← hx l k, mul_assoc (s l), ← mul_assoc]
  have h00 := hs.sq 0
  have h11 := hs.sq 1
  have h22 := hs.sq 2
  have h01 : s 0 * s 1 = _ := hs.up 0
  have h12 : s 1 * s 2 = _ := hs.up 1
  have h20 : s 2 * s 0 = _ := hs.up 2
  have h10 : s 1 * s 0 = _ := hs.down 0
  have h21 : s 2 * s 1 = _ := hs.down 1
  have h02 : s 0 * s 2 = _ := hs.down 2
  have e2 : (0 + 2 : Fin 3) = 2 := rfl
  have e0 : (1 + 2 : Fin 3) = 0 := rfl
  have e1 : (2 + 2 : Fin 3) = 1 := rfl
  rw [e2] at h01 h10
  rw [e0] at h12 h21
  rw [e1] at h20 h02
  simp only [dot_eq, cross_zero, cross_one, cross_two, mul_add, add_mul, t, h00, h11, h22, h01, h12, h20,
    h10, h21, h02, smul_mul_assoc, one_mul, mul_sub]
  module

lemma cross_self_of_isAng (hx : IsAng x) (k : Fin 3) : cross x x k = Complex.I • x k := by
  have := hx (k + 1)
  have e1 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
  have e2 : k + 1 + 2 = k := by rw [add_assoc]; exact add_zero k
  rw [e1, e2] at this
  exact this

theorem half_triple (hs : IsPauli s) (hx : IsAng x) (hy : IsAng y) (hsx : Comm s x) (hsy : Comm s y)
    (hxy : Comm x y) {ca cb : ℂ} (hca : dot x x = ca • 1) (hcb : dot y y = cb • 1) :
    (16 : ℂ) • (dot s (cross x y) * dot s (cross x y)) =
      (4 * (ca + 1 / 4) * (cb + 1 / 4)) • 1 -
        (dot (s + x + y) (s + x + y) - (ca + cb + 1 / 4) • 1) *
          (dot (s + x + y) (s + x + y) - (ca + cb + 1 / 4) • 1) := by
  set T := dot s (cross x y) with hT
  set X := dot s x with hX
  set Y := dot s y with hY
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hXY : X * Y = (1 / 4 : ℂ) • dot x y + (Complex.I / 2) • T := pauli_mul hs hsx
  have hYX : Y * X = (1 / 4 : ℂ) • dot x y - (Complex.I / 2) • T := by
    have h := pauli_mul (x := y) (y := x) hs hsy
    have e1 : dot y x = dot x y := (dot_comm hxy).symm
    have e2 : dot s (cross y x) = -T := by
      rw [hT, dot, dot, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_neg]
      congr 1
      simp only [cross, neg_sub]
      rw [hxy (k + 2) (k + 1), hxy (k + 1) (k + 2)]
    rw [h, e1, e2]; module
  have sqr : ∀ {z : Fin 3 → A} {c : ℂ}, IsAng z → Comm s z → dot z z = c • 1 →
      dot s z * dot s z = (c / 4) • 1 - (1 / 2 : ℂ) • dot s z := by
    intro z c hz hsz hc
    have h := pauli_mul (x := z) (y := z) hs hsz
    have e : dot s (cross z z) = Complex.I • dot s z := by
      simp only [dot, cross_self_of_isAng hz, mul_smul_comm, smul_sum]
    rw [h, hc, e, smul_smul, smul_smul, show Complex.I / 2 * Complex.I = -(1 / 2) by linear_combination hII / 2]
    module
  have hXX := sqr hx hsx hca
  have hYY := sqr hy hsy hcb
  rw [← hX] at hXX
  rw [← hY] at hYY
  have hss : dot s s = (3 / 4 : ℂ) • 1 := by
    simp only [dot_eq, hs.sq]; module
  have hC : dot (s + x + y) (s + x + y) =
      (3 / 4 + ca + cb : ℂ) • 1 + (2 : ℂ) • X + (2 : ℂ) • Y + (4 : ℂ) • (X * Y + Y * X) := by
    have h1 : X * Y + Y * X = (1 / 2 : ℂ) • dot x y := by rw [hXY, hYX]; module
    have e : dot (s + x + y) (s + x + y) = dot s s + dot x x + dot y y + (2 : ℂ) • X + (2 : ℂ) • Y +
        (2 : ℂ) • dot x y := by
      rw [hX, hY]
      simp only [dot_eq, Pi.add_apply, mul_add, add_mul, ← hsx _ _, ← hsy _ _, ← hxy _ _]
      module
    rw [e, h1, hss, hca, hcb]; module
  -- the two reflections
  set P : A := (2 : ℂ) • X + (1 / 2 : ℂ) • 1 with hP
  set Q : A := (2 : ℂ) • Y + (1 / 2 : ℂ) • 1 with hQ
  have hPP : P * P = (ca + 1 / 4) • 1 := by
    simp only [hP, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hXX]; module
  have hQQ : Q * Q = (cb + 1 / 4) • 1 := by
    simp only [hQ, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hYY]; module
  have h1 : dot (s + x + y) (s + x + y) - (ca + cb + 1 / 4) • 1 = P * Q + Q * P := by
    rw [hC]
    simp only [hP, hQ, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have h2 : (4 * Complex.I) • T = P * Q - Q * P := by
    simp only [hP, hQ, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hXY, hYX]
    module
  have h3 : (16 : ℂ) • (T * T) = -((P * Q - Q * P) * (P * Q - Q * P)) := by
    rw [← h2, smul_mul_smul_comm, ← neg_smul]
    congr 1
    linear_combination 16 * hII
  have a1 : P * Q * (Q * P) = ((ca + 1 / 4) * (cb + 1 / 4)) • 1 := by
    rw [mul_assoc, ← mul_assoc Q, hQQ, smul_mul_assoc, one_mul, mul_smul_comm, hPP, smul_smul, mul_comm]
  have a2 : Q * P * (P * Q) = ((ca + 1 / 4) * (cb + 1 / 4)) • 1 := by
    rw [mul_assoc, ← mul_assoc P, hPP, smul_mul_assoc, one_mul, mul_smul_comm, hQQ, smul_smul]
  rw [h3, h1]
  simp only [sub_mul, mul_sub, add_mul, mul_add, a1, a2]
  module

end Pauli

/-! ### The spin-1/2 edge of a vertex -/

lemma spinMat_half {b : ℕ} (hb : b = 1) (k : Fin 3) :
    spinMat b k * spinMat b k = (1 / 4 : ℂ) • 1 ∧
      spinMat b k * spinMat b (k + 1) = (Complex.I / 2) • spinMat b (k + 2) ∧
      spinMat b (k + 1) * spinMat b k = (-(Complex.I / 2)) • spinMat b (k + 2) := by
  subst hb
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e0 : spinMat 1 0 = !![0, 1 / 2; 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinMat_zero, spinPlus, conjTranspose_apply]
  have e1 : spinMat 1 1 = !![0, -Complex.I / 2; Complex.I / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinMat_one, spinPlus, conjTranspose_apply] <;> ring
  have e2 : spinMat 1 2 = !![1 / 2, 0; 0, -1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinMat_two, spinWeight] <;> norm_num
  have f1 : (0 + 1 : Fin 3) = 1 := rfl
  have f2 : (0 + 2 : Fin 3) = 2 := rfl
  have f3 : (1 + 1 : Fin 3) = 2 := rfl
  have f4 : (1 + 2 : Fin 3) = 0 := rfl
  have f5 : (2 + 1 : Fin 3) = 0 := rfl
  have f6 : (2 + 2 : Fin 3) = 1 := rfl
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, f1, f2, f3, f4, f5, f6, e0, e1, e2] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

variable {n : ℕ} (a : Fin n → ℕ)

lemma spinOn_isPauli {I : Fin n} (h : a I = 1) : IsPauli (spinOn a I) where
  sq k := by
    rw [spinOn_eq_onEdge, onEdge_mul, (spinMat_half h k).1, onEdge_smul, onEdge_one]
  up k := by
    rw [spinOn_eq_onEdge, spinOn_eq_onEdge, spinOn_eq_onEdge, onEdge_mul, (spinMat_half h k).2.1, onEdge_smul]
  down k := by
    rw [spinOn_eq_onEdge, spinOn_eq_onEdge, spinOn_eq_onEdge, onEdge_mul, (spinMat_half h k).2.2, onEdge_smul]

lemma tripleProduct_isHermitian {I K L : Fin n} (h1 : I ≠ K) (h2 : I ≠ L) (h3 : K ≠ L) :
    (tripleProduct a I K L)ᴴ = tripleProduct a I K L := by
  unfold tripleProduct
  rw [conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  have c : ∀ i j, spinOn a L i * spinOn a K j * spinOn a I k = spinOn a I k * (spinOn a L i * spinOn a K j) := by
    intro i j
    rw [mul_assoc, ← spinOn_commute a h1, ← mul_assoc, ← spinOn_commute a h2, mul_assoc]
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    (spinOn_isHermitian a I _).eq, (spinOn_isHermitian a K _).eq, (spinOn_isHermitian a L _).eq,
    (spinOn_isHermitian a K _).eq, (spinOn_isHermitian a L _).eq, sub_mul, c, c,
    spinOn_commute a h3 (k + 1) (k + 2), spinOn_commute a h3 (k + 2) (k + 1), mul_sub]

/-- `|q̂_{IKL}|²` for a spin-1/2 edge `I`, on an eigenvector of `(J_I + J_K + J_L)²`. -/
theorem triple_sq_mulVec {I K L : Fin n} (h1 : I ≠ K) (h2 : I ≠ L) (h3 : K ≠ L) (hI : a I = 1)
    {φ : SpinIndex a → ℂ} {ℓ : ℂ} (hφ : casimir (spinOn a I + spinOn a K + spinOn a L) *ᵥ φ = ℓ • φ) :
    (((-4 * Complex.I) • tripleProduct a I K L)ᴴ * ((-4 * Complex.I) • tripleProduct a I K L)) *ᵥ φ =
      (4 * (cas (a K) + 1 / 4) * (cas (a L) + 1 / 4) - (ℓ - (cas (a K) + cas (a L) + 1 / 4)) ^ 2) • φ := by
  have key := half_triple (spinOn_isPauli a hI) (spinOn_comm a K) (spinOn_comm a L)
    (fun k l => spinOn_commute a h1 k l) (fun k l => spinOn_commute a h2 k l)
    (fun k l => spinOn_commute a h3 k l) (ca := cas (a K)) (cb := cas (a L))
    (spinOn_casimir a K) (spinOn_casimir a L)
  have e1 : ((-4 * Complex.I) • tripleProduct a I K L)ᴴ * ((-4 * Complex.I) • tripleProduct a I K L) =
      (16 : ℂ) • (dot (spinOn a I) (cross (spinOn a K) (spinOn a L)) *
        dot (spinOn a I) (cross (spinOn a K) (spinOn a L))) := by
    rw [conjTranspose_smul, tripleProduct_isHermitian a h1 h2 h3, smul_mul_smul_comm]
    congr 1
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, map_ofNat]
    linear_combination -16 * Complex.I_mul_I
  have hC : dot (spinOn a I + spinOn a K + spinOn a L) (spinOn a I + spinOn a K + spinOn a L) *ᵥ φ = ℓ • φ :=
    hφ
  have hD : (dot (spinOn a I + spinOn a K + spinOn a L) (spinOn a I + spinOn a K + spinOn a L) -
      (cas (a K) + cas (a L) + 1 / 4) • 1) *ᵥ φ = (ℓ - (cas (a K) + cas (a L) + 1 / 4)) • φ := by
    rw [sub_mulVec, hC, smul_mulVec, one_mulVec, ← sub_smul]
  rw [e1, key, sub_mulVec, ← mulVec_mulVec, hD, mulVec_smul, hD, smul_mulVec, one_mulVec, smul_smul,
    ← sub_smul, sq]

/-! ### Heron's formula at a site -/

/-- The value of `|q̂|²` for the doubled spins `b`, `c` and the doubled spin `y` of the other pair. -/
lemma heron_value (b c : ℕ) (y : ℤ) :
    4 * (cas b + 1 / 4) * (cas c + 1 / 4) - (casZ y - (cas b + cas c + 1 / 4)) ^ 2 =
      (((((((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) : ℤ) : ℝ) / 16 : ℝ) : ℂ) := by
  unfold cas casZ
  push_cast
  ring

lemma heron_nonneg {b c : ℕ} {y : ℤ} (h1 : y ≤ b + c + 1) (h2 : (b : ℤ) - c ≤ y + 1) (h3 : (c : ℤ) - b ≤ y + 1)
    (hy : 0 ≤ y) :
    0 ≤ (((((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) : ℤ) : ℝ) / 16 := by
  have : 0 ≤ (((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) := by
    refine mul_nonneg ?_ ?_
    · nlinarith
    · nlinarith
  positivity

/-- Away from the degenerate triangles `|q̂|² ≥ 3`. -/
lemma heron_ge {b c : ℕ} {y : ℤ} (hb : 1 ≤ b) (hc : 1 ≤ c) (h1 : y + 1 ≤ b + c) (h2 : (b : ℤ) - c + 2 ≤ y + 1)
    (h3 : (c : ℤ) - b + 2 ≤ y + 1) :
    3 ≤ (((((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) : ℤ) : ℝ) / 16 := by
  have k1 : 4 * (y + 1) + 4 ≤ ((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2 := by nlinarith
  have k2 : 4 ≤ (y + 1) ^ 2 - ((b : ℤ) - c) ^ 2 := by
    rcases le_total (b : ℤ) c with h | h <;> nlinarith
  have k3 : (48 : ℤ) ≤ (((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) := by
    have : 2 ≤ y + 1 := by omega
    nlinarith
  have k4 : (48 : ℝ) ≤ (((((b : ℤ) + c + 2) ^ 2 - (y + 1) ^ 2) * ((y + 1) ^ 2 - ((b : ℤ) - c) ^ 2) : ℤ) : ℝ) := by
    exact_mod_cast k3
  linarith

end VolumeGap
