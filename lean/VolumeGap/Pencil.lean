/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.1 and Appendix G: the three-spin pencil. The five
doubled spins are `(S, a 0, a 1, a 2, a₅)`, `s = S/2 = j₁`.
-/
import VolumeGap.PencilVertex
import Mathlib.Analysis.Matrix.PosDef

namespace VolumeGap

open Matrix Finset Module

/-! ### FROZEN definitions and statements -/

section

variable (S a₅ : ℕ) (a : Fin 3 → ℕ)

/-- The components of the total spin `G` of three spins. -/
noncomputable def gTot (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ I, spinOn a I k

/-- The components of `U = J₂ × J₃ + J₂ × J₄ + J₃ × J₄`. -/
noncomputable def uTot (k : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  ∑ I, ∑ K, if I < K then spinOn a I (k + 1) * spinOn a K (k + 2) -
    spinOn a I (k + 2) * spinOn a K (k + 1) else 0

/-- `X₊ = X_x + i X_y` and `X₋ = X_x - i X_y`. -/
noncomputable def rais (X : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := X 0 + Complex.I • X 1
noncomputable def lowr (X : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := X 0 - Complex.I • X 1

/-- `∑_k (-1)^k / (k! (c)_k) G₋^k G₊^k`; the sum ends since `G₊` is nilpotent. -/
noncomputable def pencilSeries (c : ℝ) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  ∑ k ∈ range (a 0 + a 1 + a 2 + 1),
    (((-1) ^ k / ((k.factorial : ℝ) * ∏ i ∈ range k, (c + i)) : ℝ) : ℂ) •
      (lowr a (gTot a) ^ k * rais a (gTot a) ^ k)

/-- `B` of Theorem 7.1, with `χ_k = (-1)^k / (k! (2s + 2)_k)`. -/
noncomputable def pencilB : Matrix (SpinIndex a) (SpinIndex a) ℂ := pencilSeries a (S + 2)

/-- `X = s U_z + (U₊ G₋ + U₋ G₊)/2`. -/
noncomputable def pencilX : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  ((S : ℂ) / 2) • uTot a 2 + (1 / 2 : ℂ) •
    (rais a (uTot a) * lowr a (gTot a) + lowr a (uTot a) * rais a (gTot a))

/-- `A = X* B - (j₅ / (2s + 2)) U₋ B' G₊`, `B'` with `χ'_k = (-1)^k / (k! (2s + 3)_k)`. -/
noncomputable def pencilA : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  (pencilX S a)ᴴ * pencilB S a - (((a₅ : ℂ) / 2) / ((S : ℂ) + 2)) •
    (lowr a (uTot a) * pencilSeries a (S + 3) * rais a (gTot a))

/-- `V[M₀]`, the vectors of weight `M₀ = s - j₅`. -/
noncomputable def pencilSpace : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  LinearMap.ker (toEuclideanLin (gTot a 2) - (((S : ℂ) - a₅) / 2) • LinearMap.id)

/-- `T = J₁·(J₂ × J₃) + J₁·(J₄ × J₅)` at the spins `(S, a 0, a 1, a 2, a₅)`. -/
noncomputable def pencilSpins : Fin 5 → ℕ := ![S, a 0, a 1, a 2, a₅]

end

variable {S a₅ : ℕ} {a : Fin 3 → ℕ}

/-! ### Helpers -/

section Helpers

open PencilAux

lemma gTot_eq (a : Fin 3 → ℕ) : gTot a = gT a := rfl

lemma uTot_eq (a : Fin 3 → ℕ) : uTot a = uT a := by
  ext1 k
  simp [uTot, uT, Racah.cross, Fin.sum_univ_three]

lemma rais_eq (a : Fin 3 → ℕ) (X : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) : rais a X = jPlus X := rfl
lemma lowr_eq (a : Fin 3 → ℕ) (X : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) : lowr a X = jMinus X := rfl

lemma pencilSeries_apply (a : Fin 3 → ℕ) (c : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    toEuclideanLin (pencilSeries a c) v = ser (toEuclideanLin (jPlus (gT a)))
      (toEuclideanLin (jMinus (gT a))) c (a 0 + a 1 + a 2 + 1) v := by
  rw [pencilSeries, map_sum, LinearMap.sum_apply, ser]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, op_mul, op_pow, op_pow]
  rfl

lemma mem_pencilSpace (S a₅ : ℕ) (a : Fin 3 → ℕ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    v ∈ pencilSpace S a₅ a ↔ Core.wt S a₅ (toEuclideanLin (gT a 2)) v := by
  rw [pencilSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- `X` is Hermitian. -/
lemma pencilX_star (S : ℕ) (a : Fin 3 → ℕ) : (pencilX S a)ᴴ = pencilX S a := by
  have hg := (gT_isRep a).herm
  have hu := uT_herm a
  have e : jPlus (gT a) * jMinus (uT a) + jMinus (gT a) * jPlus (uT a) =
      jPlus (uT a) * jMinus (gT a) + jMinus (uT a) * jPlus (gT a) := by
    have h0 := (uT_isVec a 0).1
    have h1 := (uT_isVec a 1).1
    simp only [jPlus, jMinus, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h0, h1]
    module
  have c1 : star ((S : ℂ) / 2) = (S : ℂ) / 2 := by simp
  have c2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [pencilX, uTot_eq, gTot_eq]
  simp only [rais_eq, lowr_eq]
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, jPlus_star hg, jPlus_star hu, jMinus_star hg, jMinus_star hu, (hu 2).eq, c1, c2, e]

/-- `A = (s U_z + U₊ G₋ / 2) B` on `V[M₀]`. -/
lemma pencilA_apply {S a₅ : ℕ} {a : Fin 3 → ℕ} {v : EuclideanSpace ℂ (SpinIndex a)}
    (hv : v ∈ pencilSpace S a₅ a) : toEuclideanLin (pencilA S a₅ a) v =
      ((S : ℂ) / 2) • toEuclideanLin (uT a 2) (toEuclideanLin (pencilB S a) v) +
        (1 / 2 : ℂ) • toEuclideanLin (jPlus (uT a))
          (toEuclideanLin (jMinus (gT a)) (toEuclideanLin (pencilB S a) v)) := by
  have h := (core_three a S a₅).printed ((mem_pencilSpace S a₅ a v).1 hv)
  rw [pencilA, pencilX_star, pencilX, uTot_eq, gTot_eq]
  simp only [rais_eq, lowr_eq, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, op_mul, pencilB, pencilSeries_apply]
  exact h

end Helpers

/-- **Theorem 7.1**, the matrices: on `V[M₀]` the form of `A` is Hermitian, that of `B` is positive
semidefinite, and `A = (s U_z + U₊ G₋ / 2) B`. -/
theorem pencil_forms :
    (∀ v ∈ pencilSpace S a₅ a, ∀ w ∈ pencilSpace S a₅ a,
      inner ℂ v (toEuclideanLin (pencilA S a₅ a) w) = inner ℂ (toEuclideanLin (pencilA S a₅ a) v) w) ∧
    (∀ v ∈ pencilSpace S a₅ a, 0 ≤ (inner ℂ v (toEuclideanLin (pencilB S a) v)).re) ∧
    ∀ v ∈ pencilSpace S a₅ a, toEuclideanLin (pencilA S a₅ a) v =
      toEuclideanLin ((((S : ℂ) / 2) • uTot a 2 + (1 / 2 : ℂ) •
        (rais a (uTot a) * lowr a (gTot a))) * pencilB S a) v := by
  have C := PencilAux.core_three a S a₅
  have hw := mem_pencilSpace S a₅ a
  refine ⟨fun v hv w hw' => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [pencilA_apply hv, pencilA_apply hw', pencilB, pencilSeries_apply, pencilSeries_apply]
    exact C.form_symm ((hw v).1 hv) ((hw w).1 hw')
  · rw [pencilB, pencilSeries_apply, C.gram ((hw v).1 hv)]
    exact inner_self_nonneg (𝕜 := ℂ)
  · rw [pencilA_apply hv, uTot_eq, gTot_eq, rais_eq, lowr_eq, PencilAux.op_mul, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, PencilAux.op_mul]

/-- **Theorem 7.1**, the scalar `β_g` of `B` on the total spin `g = γ/2`:
`β_g = (s + j₅ + 1 - g)_{g - M₀} / (2s + 2)_{g - M₀}`. -/
theorem pencilB_scalar {γ : ℕ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ pencilSpace S a₅ a)
    (hγ : toEuclideanLin (∑ k, gTot a k * gTot a k) v =
      (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v) (h0 : v ≠ 0) :
    ∃ r : ℕ, (γ : ℤ) = S - a₅ + 2 * r ∧ toEuclideanLin (pencilB S a) v =
      (((∏ i ∈ range r, (((S : ℝ) + a₅ - γ) / 2 + 1 + i)) / ∏ i ∈ range r, ((S : ℝ) + 2 + i) : ℝ) : ℂ) •
        v := by
  have C := PencilAux.core_three a S a₅
  have hw := (mem_pencilSpace S a₅ a v).1 hv
  have hrep := PencilAux.gT_isRep a
  have hC : toEuclideanLin (jMinus (PencilAux.gT a)) (toEuclideanLin (jPlus (PencilAux.gT a)) v) =
      ((((γ : ℝ) / 2 : ℝ) : ℂ) * ((((γ : ℝ) / 2 : ℝ) : ℂ) + 1) -
        ((((S : ℝ) - a₅) / 2 : ℝ) : ℂ) * ((((S : ℝ) - a₅) / 2 : ℝ) + 1)) • v := by
    have e : jMinus (PencilAux.gT a) * jPlus (PencilAux.gT a) = (∑ k, gTot a k * gTot a k) -
        PencilAux.gT a 2 * PencilAux.gT a 2 - PencilAux.gT a 2 := by
      have h1 := hrep.ang.r10
      rw [Fin.sum_univ_three, gTot_eq]
      simp only [jMinus, jPlus, mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, h1]
      match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
    have hz : toEuclideanLin (PencilAux.gT a 2) v = (((S : ℂ) - a₅) / 2) • v := hw
    rw [← PencilAux.op_mul, e, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hγ,
      PencilAux.op_mul, hz, map_smul, hz]
    push_cast; module
  obtain ⟨r, h1, h2⟩ := C.hG.ser_scalar (PencilAux.op_adj' (PencilAux.jPlus_star hrep.herm))
    (m := ((S : ℝ) - a₅) / 2) (g := (γ : ℝ) / 2) (by positivity) (by push_cast; exact hw) h0 hC
    (c := (S : ℝ) + 2) (by positivity) (C.nil v)
  refine ⟨r, ?_, ?_⟩
  · have : (γ : ℝ) = S - a₅ + 2 * r := by linarith
    exact_mod_cast this
  · have e : ∏ i ∈ range r, ((S : ℝ) + 2 - (2 * (((S : ℝ) - a₅) / 2) + r + 1) + i) =
        ∏ i ∈ range r, (((S : ℝ) + a₅ - γ) / 2 + 1 + i) := prod_congr rfl fun i _ => by linarith
    rw [pencilB, pencilSeries_apply, h2, e]

/-- **Theorem 7.1 (three-spin pencil)**, the spectrum with multiplicities: the solutions of
`A v = -μ B v` in `V[M₀]` are the kernel of `B` plus a space of the dimension of the `μ`-eigenspace of
`T` on the invariant space. -/
theorem pencil_spectrum (μ : ℝ) :
    finrank ℂ ↥(pencilSpace S a₅ a ⊓
        LinearMap.ker (toEuclideanLin (pencilA S a₅ a + (μ : ℂ) • pencilB S a))) =
      finrank ℂ ↥(pencilSpace S a₅ a ⊓ LinearMap.ker (toEuclideanLin (pencilB S a))) +
      finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
        LinearMap.ker (toEuclideanLin (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
          tripleProduct (pencilSpins S a₅ a) 0 3 4) - (μ : ℂ) • LinearMap.id)) := by
  have C := PencilAux.core_three a S a₅
  let f : Module.End ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (a₅ + 1))) :=
    toEuclideanLin (jPlus (PencilAux.four a₅ (PencilAux.gT a)))
  let g : Module.End ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (a₅ + 1))) :=
    toEuclideanLin (PencilAux.four a₅ (PencilAux.gT a) 2)
  let d : Module.End ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (a₅ + 1))) :=
    toEuclideanLin (Racah.dot (fun k => PencilAux.up3 a₅ (PencilAux.uT a k))
      (PencilAux.four a₅ (PencilAux.gT a)))
  let Hz : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a × Fin (a₅ + 1))) := LinearMap.ker f ⊓
    (LinearMap.ker (g - ((S : ℂ) / 2) • LinearMap.id) ⊓ LinearMap.ker (d + (μ : ℂ) • LinearMap.id))
  have hHz : ∀ h, h ∈ Hz ↔ f h = 0 ∧ g h = ((S : ℂ) / 2) • h ∧ d h = -((μ : ℂ) • h) := by
    intro h
    simp only [Hz, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, eq_neg_iff_add_eq_zero]
  have h1 := C.finrank_pencil (μ : ℂ) (B := toEuclideanLin (pencilB S a))
    (A := toEuclideanLin (pencilA S a₅ a)) (Vz := pencilSpace S a₅ a) (Hz := Hz)
    (fun v => pencilSeries_apply a _ v)
    (fun v hv => by
      rw [pencilA_apply ((mem_pencilSpace S a₅ a v).2 hv), pencilB, pencilSeries_apply])
    (mem_pencilSpace S a₅ a) hHz
  rw [map_add, map_smul, h1]
  congr 1
  exact (PencilAux.finrank_vertex S a₅ a (μ : ℂ) hHz).symm

end VolumeGap
