/-
Helpers for `ThreeSpin.PencilForm`: the action of `ℒ(H)` on the scaled states `e x k m` (`lM_state`).
-/
import ThreeSpin.PencilFormFrame

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped Kronecker

local notation "op" => toEuclideanLin

set_option linter.unusedSimpArgs false

section Pair

variable {b c : ℕ}

/-- The relations of the frame of the pair. -/
structure IsFrame (F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ) : Prop where
  left : Fᴴ * F = 1
  right : F * Fᴴ = 1
  z : pairJ b c 2 * F = F * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2)
  plus : jPlus (pairJ b c) * F = F * plusMat b c
  minus : (jPlus (pairJ b c))ᴴ * F = F * (plusMat b c)ᴴ
  cr : ((2 : ℂ) • cross (jB b c) (jC b c) 2) * F = F * of (fun p q : pairSite b c =>
        ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ))

lemma exists_isFrame (b c : ℕ) : ∃ F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ, IsFrame F := by
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := exists_pair_frame b c
  refine ⟨F, f1, f2, f3, f4, ?_, f5⟩
  have h := congrArg (fun X => Fᴴ * X * Fᴴ) f4
  rw [Matrix.mul_assoc Fᴴ (_ * F), Matrix.mul_assoc _ F, f2, Matrix.mul_one, ← Matrix.mul_assoc Fᴴ F,
    f1, Matrix.one_mul] at h
  have h := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h
  exact h

variable {F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ} (hF : IsFrame F) {x k : ℤ}
  (hp : (x, k) ∈ pairSite b c)

include hF hp

lemma pair_plus_minus : jPlus (pairJ b c) *ᵥ ((jPlus (pairJ b c))ᴴ *ᵥ phi F x k) =
    (((x : ℂ) + k) / 2 * (((x : ℂ) - k) / 2 + 1)) • phi F x k := by
  have hp' := mem_pairSite.1 hp
  dsimp only at hp'
  rw [phi_minus hF.minus (by omega), mulVec_smul]
  by_cases h0 : k = -x
  · have : ((x : ℂ) + k) / 2 = 0 := by rw [h0]; push_cast; ring
    rw [this]; simp
  · rw [phi_plus hF.plus (by omega), smul_smul, sub_add_cancel]
    congr 1; push_cast; ring

/-- The raising component of the cross product. -/
lemma pair_V : ((2 : ℂ) • jPlus (cross (jB b c) (jC b c))) *ᵥ phi F x k =
    (-(xl b c (x + 2) : ℂ)) • phi F (x + 2) (k + 2) +
      ((xl b c x : ℂ) * (((x : ℂ) - k) / 2 * (((x : ℂ) - k) / 2 - 1))) • phi F (x - 2) (k + 2) := by
  have hp' := mem_pairSite.1 hp
  dsimp only at hp'
  have e : (2 : ℂ) • jPlus (cross (jB b c) (jC b c)) = ((2 : ℂ) • cross (jB b c) (jC b c) 2) * jPlus (pairJ b c) -
      jPlus (pairJ b c) * ((2 : ℂ) • cross (jB b c) (jC b c) 2) := by
    have hv := ThreeSpin.isVec_cross (jB_isAng b c) (jC_isAng b c) (jB_jC b c)
    obtain ⟨-, -, h3, -, -, -, h7⟩ := vec_rules hv
    rw [pairJ_eq]
    simp only [jPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h3, h7]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  rw [e, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, phi_plus hF.plus (by omega), phi_cross hF.cr hp,
    mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, phi_plus hF.plus (by omega)]
  have h1 : (((x : ℂ) - k) / 2) • (((2 : ℂ) • cross (jB b c) (jC b c) 2) *ᵥ phi F x (k + 2)) =
      (((x : ℂ) - k) / 2) • ((xl b c (x + 2) : ℂ) • phi F (x + 2) (k + 2) +
      ((xl b c x : ℂ) * ((((x : ℂ) + k) / 2 + 1) * (((x : ℂ) - k) / 2 - 1))) • phi F (x - 2) (k + 2)) := by
    by_cases h0 : k = x
    · rw [h0]; simp
    · rw [phi_cross hF.cr (mem_pairSite.2 (by dsimp only; omega))]
      congr 4; push_cast; ring
  have h2 : ((xl b c x : ℂ) * (((x : ℂ) + k) / 2 * (((x : ℂ) - k) / 2))) •
      (jPlus (pairJ b c) *ᵥ phi F (x - 2) k) = ((xl b c x : ℂ) * (((x : ℂ) + k) / 2 * (((x : ℂ) - k) / 2))) •
        ((((x : ℂ) - k) / 2 - 1) • phi F (x - 2) (k + 2)) := by
    by_cases h0 : k = -x
    · rw [h0]; simp
    · rw [phi_plus hF.plus (by omega)]
      congr 2; push_cast; ring
  rw [h1, h2]
  push_cast
  module

lemma pair_V_minus : ((2 : ℂ) • jPlus (cross (jB b c) (jC b c))) *ᵥ ((jPlus (pairJ b c))ᴴ *ᵥ phi F x k) =
    (((x : ℂ) + k) / 2) • ((-(xl b c (x + 2) : ℂ)) • phi F (x + 2) k +
      ((xl b c x : ℂ) * (((x : ℂ) - k) / 2 * (((x : ℂ) - k) / 2 + 1))) • phi F (x - 2) k) := by
  have hp' := mem_pairSite.1 hp
  dsimp only at hp'
  rw [phi_minus hF.minus (by omega), mulVec_smul]
  by_cases h0 : k = -x
  · rw [h0]; simp
  · rw [pair_V hF (mem_pairSite.2 (by dsimp only; omega)), sub_add_cancel]
    congr 3; push_cast; ring

end Pair

section Single

variable {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m ∧ m ≤ n)

include hm

lemma single_plus_minus : spinPlus n *ᵥ ((spinPlus n)ᴴ *ᵥ eta n m) =
    (((n : ℂ) + m) / 2 * (((n : ℂ) - m) / 2 + 1)) • eta n m := by
  rw [eta_minus (by omega), mulVec_smul]
  by_cases h0 : m = -n
  · rw [h0]; simp
  · rw [eta_plus (by omega), smul_smul, sub_add_cancel]
    congr 1; push_cast; ring

lemma single_z_minus : spinMat n 2 *ᵥ ((spinPlus n)ᴴ *ᵥ eta n m) =
    (((n : ℂ) + m) / 2 * ((m : ℂ) / 2 - 1)) • eta n (m - 2) := by
  rw [eta_minus (by omega), mulVec_smul, eta_z, smul_smul]
  congr 1; push_cast; ring

end Single

/-! ### The three spins -/

variable {a : Fin 3 → ℕ}

/-- The product of a state of the pair and a state of the third spin. -/
noncomputable def tens (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g : Fin (a 2 + 1) → ℂ) : E a :=
  WithLp.toLp 2 fun p => f (p 0, p 1) * g (p 2)

lemma op_kron (P : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ)
    (Q : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ)
    (g : Fin (a 2 + 1) → ℂ) : op ((P ⊗ₖ Q).submatrix (threeEquiv a) (threeEquiv a)) (tens f g) =
      tens (P *ᵥ f) (Q *ᵥ g) := by
  ext p
  change ∑ q, (P ⊗ₖ Q) (threeEquiv a p) (threeEquiv a q) * (f (q 0, q 1) * g (q 2)) = _
  refine ((threeEquiv a).sum_comp fun r => (P ⊗ₖ Q) (threeEquiv a p) r * (f r.1 * g r.2)).trans ?_
  rw [Fintype.sum_prod_type]
  change _ = (∑ i, P (p 0, p 1) i * f i) * ∑ j, Q (p 2) j * g j
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change P (p 0, p 1) i * Q (p 2) j * (f i * g j) = _
  ring

lemma tens_smul_left (t : ℂ) (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g : Fin (a 2 + 1) → ℂ) :
    tens (a := a) (t • f) g = t • tens f g := by
  ext p; simp only [tens, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma tens_smul_right (t : ℂ) (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g : Fin (a 2 + 1) → ℂ) :
    tens (a := a) f (t • g) = t • tens f g := by
  ext p; simp only [tens, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma tens_add_left (f f' : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g : Fin (a 2 + 1) → ℂ) :
    tens (a := a) (f + f') g = tens f g + tens f' g := by
  ext p; simp only [tens, PiLp.add_apply, Pi.add_apply]; ring
lemma tens_zero_left (g : Fin (a 2 + 1) → ℂ) : tens (a := a) 0 g = 0 := by
  ext p; simp [tens]
lemma tens_zero_right (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) : tens (a := a) f 0 = 0 := by
  ext p; simp [tens]

/-- A product operator. -/
noncomputable abbrev kr (P : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ)
    (Q : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  (P ⊗ₖ Q).submatrix (threeEquiv a) (threeEquiv a)

lemma kr_mul (P P' : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ)
    (Q Q' : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) :
    kr (a := a) P Q * kr P' Q' = kr (P * P') (Q * Q') := by
  rw [kr, kr, submatrix_mul_equiv, ← mul_kronecker_mul]

lemma spin0 (k : Fin 3) : spinOn a 0 k = kr (jB (a 0) (a 1) k) 1 := spinOn_zero_eq a k
lemma spin1 (k : Fin 3) : spinOn a 1 k = kr (jC (a 0) (a 1) k) 1 := spinOn_one_eq a k
lemma spin2 (k : Fin 3) : spinOn a 2 k = kr 1 (spinMat (a 2) k) := spinOn_two_eq a k

lemma op_kr (P : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (Fin (a 0 + 1) × Fin (a 1 + 1)) ℂ)
    (Q : Matrix (Fin (a 2 + 1)) (Fin (a 2 + 1)) ℂ) (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ)
    (g : Fin (a 2 + 1) → ℂ) : op (kr P Q) (tens f g) = tens (P *ᵥ f) (Q *ᵥ g) := op_kron P Q f g

lemma gT_kr (k : Fin 3) : gT a k = kr (pairJ (a 0) (a 1) k) 1 + kr 1 (spinMat (a 2) k) := by
  rw [gT_eq, Pi.add_apply, Pi.add_apply, spin0, spin1, spin2, pairJ_eq, Pi.add_apply, kr, kr, kr, kr,
    add_kronecker]
  rfl

lemma uT_kr (k : Fin 3) : uT a k = kr (cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) k) 1 +
    (kr (pairJ (a 0) (a 1) (k + 1)) (spinMat (a 2) (k + 2)) -
      kr (pairJ (a 0) (a 1) (k + 2)) (spinMat (a 2) (k + 1))) := by
  rw [uT, Pi.add_apply, Pi.add_apply]
  simp only [cross, spin0, spin1, spin2, kr_mul, Matrix.mul_one, Matrix.one_mul, pairJ_eq, Pi.add_apply]
  ext p q
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply]
  ring

lemma gMinus_kr : jMinus (gT a) = kr (jPlus (pairJ (a 0) (a 1)))ᴴ 1 + kr 1 (spinPlus (a 2))ᴴ := by
  have hrep : IsRep (pairJ (a 0) (a 1)) := (spinMat_isRep _).tens (spinMat_isRep _)
  rw [hrep.plus_conj, ← jPlus_spinMat, (spinMat_isRep _).plus_conj, jMinus, jMinus, jMinus, gT_kr, gT_kr]
  ext p q
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

lemma uz_kr : (2 : ℂ) • uT a 2 = kr ((2 : ℂ) • cross (jB (a 0) (a 1)) (jC (a 0) (a 1)) 2) 1 +
    Complex.I • (kr (jPlus (pairJ (a 0) (a 1))) (spinPlus (a 2))ᴴ -
      kr (jPlus (pairJ (a 0) (a 1)))ᴴ (spinPlus (a 2))) := by
  have h : uT a 2 = uz a := rfl
  rw [h, uz_eq]; rfl

lemma uPlus_kr : (2 : ℂ) • jPlus (uT a) = kr ((2 : ℂ) • jPlus (cross (jB (a 0) (a 1)) (jC (a 0) (a 1)))) 1 +
    (2 * Complex.I) • (kr (pairJ (a 0) (a 1) 2) (spinPlus (a 2)) -
      kr (jPlus (pairJ (a 0) (a 1))) (spinMat (a 2) 2)) := by
  rw [← jPlus_spinMat, jPlus, jPlus, jPlus, jPlus, uT_kr, uT_kr]
  change (2 : ℂ) • ((kr _ 1 + (kr (pairJ (a 0) (a 1) 1) (spinMat (a 2) 2) -
    kr (pairJ (a 0) (a 1) 2) (spinMat (a 2) 1))) + Complex.I • (kr _ 1 + (kr (pairJ (a 0) (a 1) 2)
      (spinMat (a 2) 0) - kr (pairJ (a 0) (a 1) 0) (spinMat (a 2) 2)))) = _
  ext p q
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, submatrix_apply, kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma uPlus_tens (f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g : Fin (a 2 + 1) → ℂ) :
    op ((2 : ℂ) • jPlus (uT a)) (tens f g) =
      tens (((2 : ℂ) • jPlus (cross (jB (a 0) (a 1)) (jC (a 0) (a 1)))) *ᵥ f) g +
        (2 * Complex.I) • (tens (pairJ (a 0) (a 1) 2 *ᵥ f) (spinPlus (a 2) *ᵥ g) -
          tens (jPlus (pairJ (a 0) (a 1)) *ᵥ f) (spinMat (a 2) 2 *ᵥ g)) := by
  rw [uPlus_kr, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    op_kr, op_kr, op_kr, one_mulVec]

/-- The state with the labels `(2ℓ, 2k, 2m)`. -/
noncomputable def st (F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ) (x k m : ℤ) : E a :=
  tens (phi F x k) (eta (a 2) m)

variable {F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ}

lemma st_gz (hF : IsFrame F) (x k m : ℤ) : op (gT a 2) (st F x k m) = (((k : ℂ) + m) / 2) • st F x k m := by
  rw [gT_kr, map_add, LinearMap.add_apply, st, op_kr, op_kr, phi_z hF.z, eta_z, one_mulVec, one_mulVec,
    tens_smul_left, tens_smul_right]
  module

/-- **`ℒ(H)` on the states.** With `u = ℓ + k`, `v = ℓ - k`, `p = A + m`, `q = A - m`, `σ = H + M - 1`. -/
theorem lM_state (hF : IsFrame F) (H : ℂ) {x k m : ℤ} (hp : (x, k) ∈ pairSite (a 0) (a 1))
    (hm : -(a 2 : ℤ) ≤ m ∧ m ≤ a 2) {u v p q σ : ℂ} (hu : u = ((x : ℂ) + k) / 2) (hv : v = ((x : ℂ) - k) / 2)
    (hp' : p = ((a 2 : ℂ) + m) / 2) (hq : q = ((a 2 : ℂ) - m) / 2) (hσ : σ = H + ((k : ℂ) + m) / 2 - 1) :
    (2 : ℂ) • op (lM a H) (st F x k m) =
      ((xl (a 0) (a 1) (x + 2) : ℂ) * (σ - u)) • st F (x + 2) k m -
      ((xl (a 0) (a 1) (x + 2) : ℂ) * p) • st F (x + 2) (k + 2) (m - 2) +
      ((xl (a 0) (a 1) x : ℂ) * (u * v * (v + σ + 1))) • st F (x - 2) k m +
      ((xl (a 0) (a 1) x : ℂ) * (p * (v * (v - 1)))) • st F (x - 2) (k + 2) (m - 2) +
      (Complex.I * (p * v * (σ - m + 2))) • st F x (k + 2) (m - 2) -
      (Complex.I * (q * u * (σ - k + 2))) • st F x (k - 2) (m + 2) +
      (Complex.I * (k * (p * (q + 1)) - m * (u * (v + 1)))) • st F x k m := by
  have hv0 : st F x k m ∈ V a (k + m) := mem_V.2 (by rw [st_gz hF]; push_cast; rfl)
  have hpk := mem_pairSite.1 hp
  dsimp only at hpk
  have hσ' : H + ((k + m : ℤ) : ℂ) / 2 - 1 = σ := by rw [hσ]; push_cast; ring
  have h1 : op ((2 : ℂ) • uT a 2) (st F x k m) =
      (xl (a 0) (a 1) (x + 2) : ℂ) • st F (x + 2) k m + ((xl (a 0) (a 1) x : ℂ) * (u * v)) • st F (x - 2) k m +
      Complex.I • ((v * p) • st F x (k + 2) (m - 2) - (u * q) • st F x (k - 2) (m + 2)) := by
    rw [uz_kr, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, st,
      op_kr, op_kr, op_kr, phi_cross hF.cr hp, phi_plus hF.plus (by omega), phi_minus hF.minus (by omega),
      eta_plus (by omega), eta_minus (by omega), one_mulVec, ← hu, ← hv, ← hp', ← hq]
    simp only [tens_add_left, tens_smul_left, tens_smul_right, st]
    module
  have h2 : op (jMinus (gT a)) (st F x k m) = tens ((jPlus (pairJ (a 0) (a 1)))ᴴ *ᵥ phi F x k) (eta (a 2) m) +
      tens (phi F x k) ((spinPlus (a 2))ᴴ *ᵥ eta (a 2) m) := by
    rw [gMinus_kr, map_add, LinearMap.add_apply, st, op_kr, op_kr, one_mulVec, one_mulVec]
  have h3 : op ((2 : ℂ) • jPlus (uT a)) (op (jMinus (gT a)) (st F x k m)) =
      (-((xl (a 0) (a 1) (x + 2) : ℂ) * u)) • st F (x + 2) k m +
      ((xl (a 0) (a 1) x : ℂ) * (u * (v * (v + 1)))) • st F (x - 2) k m -
      ((xl (a 0) (a 1) (x + 2) : ℂ) * p) • st F (x + 2) (k + 2) (m - 2) +
      ((xl (a 0) (a 1) x : ℂ) * (p * (v * (v - 1)))) • st F (x - 2) (k + 2) (m - 2) +
      (2 * Complex.I) • ((u * (((k : ℂ) - 2) / 2) * q) • st F x (k - 2) (m + 2) -
        (u * (v + 1) * ((m : ℂ) / 2)) • st F x k m + ((k : ℂ) / 2 * (p * (q + 1))) • st F x k m -
        (v * (p * ((m : ℂ) / 2 - 1))) • st F x (k + 2) (m - 2)) := by
    have e1 : pairJ (a 0) (a 1) 2 *ᵥ ((jPlus (pairJ (a 0) (a 1)))ᴴ *ᵥ phi F x k) =
        (u * (((k : ℂ) - 2) / 2)) • phi F x (k - 2) := by
      rw [phi_minus hF.minus (by omega), mulVec_smul, phi_z hF.z, smul_smul, ← hu]; push_cast; rfl
    rw [h2, map_add, uPlus_tens, uPlus_tens, pair_V_minus hF hp, pair_V hF hp, e1, pair_plus_minus hF hp, eta_z, phi_z hF.z, single_plus_minus hm,
      single_z_minus hm, phi_plus hF.plus (by omega), eta_plus (by omega),
      eta_minus (by omega), ← hu, ← hv, ← hp', ← hq]
    simp only [tens_add_left, tens_smul_left, tens_smul_right, st]
    module
  have h4 : (2 : ℂ) • op (lM a H) (st F x k m) = σ • op ((2 : ℂ) • uT a 2) (st F x k m) +
      op ((2 : ℂ) • jPlus (uT a)) (op (jMinus (gT a)) (st F x k m)) := by
    rw [lM_ladder H hv0, hσ', map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    module
  rw [h4, h1, h3]
  module

end PForm

end ThreeSpin
