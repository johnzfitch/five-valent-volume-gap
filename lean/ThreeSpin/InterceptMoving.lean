/-
Helpers for `ThreeSpin.Intercept`, "A bound for moving triples": `q ≥ 8 s ν - 12 R₀³`, and sequences of triples.
-/
import ThreeSpin.InterceptNorm
import ThreeSpin.InterceptZero
import ThreeSpin.Small

namespace ThreeSpin

open Matrix Finset Module Module.End VolumeGap VolumeGap.PencilAux Filter Topology

/-- `q` is a nonzero eigenvalue of `8T` on the invariant space at the doubled spins `(S, 2B, 2C, 2A, a₅)`. -/
def IsLevel8T (S a₅ : ℕ) (a : Fin 3 → ℕ) (q : ℝ) : Prop :=
  q ≠ 0 ∧ ∃ ψ ∈ invariantSpace (pencilSpins S a₅ a), ψ ≠ 0 ∧ eightT S a₅ a ψ = (q : ℂ) • ψ

namespace Icpt

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

lemma level8_iff {S a₅ : ℕ} {q : ℝ} : IsLevel8T S a₅ a q ↔ q ≠ 0 ∧
    0 < finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - (q : ℂ) • LinearMap.id)) := by
  refine and_congr_right fun _ => ?_
  rw [finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    refine ⟨⟨ψ, h1, ?_⟩, fun h => h2 (congrArg Subtype.val h)⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact h3
  · rintro ⟨⟨ψ, h1, h2⟩, h3⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    exact ⟨ψ, h1, fun h => h3 (Subtype.ext h), h2⟩

/-- The weight of a level occurs in the triple. -/
lemma weight_le {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M) {q : ℝ} (hq : IsLevel8T S a₅ a q) :
    |M| ≤ (a 0 + a 1 + a 2 : ℕ) := by
  obtain ⟨X, -, -, -, h4, -⟩ := symmetric_pencil (a := a) hM
  have h5 := h4 (-(q / 4))
  have e : invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (op ((-2 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
      tripleProduct (pencilSpins S a₅ a) 0 3 4)) - ((-(q / 4) : ℝ) : ℂ) • LinearMap.id) =
      invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - (q : ℂ) • LinearMap.id) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, eightT, map_smul]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := congrArg (fun y => (-4 : ℂ) • y) h
      simp only [smul_smul] at h3
      convert h3 using 2 <;> push_cast <;> ring
    · have h3 := congrArg (fun y => (-(1 / 4) : ℂ) • y) h
      simp only [smul_smul] at h3
      convert h3 using 2 <;> push_cast <;> ring
  have h6 := (level8_iff.1 hq).2
  rw [← e, ← h5, finrank_pos_iff_exists_ne_zero] at h6
  obtain ⟨⟨v, h7, h7'⟩, h8⟩ := h6
  have h9 : v ∈ PForm.V a M := PForm.PB_le h7
  obtain ⟨p, hp⟩ := PForm.exists_ne (v := v) fun h => h8 (Subtype.ext h)
  have h10 := PForm.wt_of_ne h9 hp
  have h11 : ∑ I, (p I : ℕ) ≤ ∑ I, a I := sum_le_sum fun I _ => Nat.lt_succ_iff.1 (p I).2
  rw [Fin.sum_univ_three a] at h11
  rw [abs_le]
  constructor <;> omega

/-- The nullity of `8T` is that of `U_z` on the weight space, if `H_s > R₀`. -/
lemma nullity_eq (ha : ∀ i, 1 ≤ a i) {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M)
    (hH : ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 < hParam S M) :
    finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - ((4 * 0 : ℝ) : ℂ) • LinearMap.id)) =
      finrank ℂ ↥(eigenspace (uV a M) ((0 : ℝ) : ℂ)) := by
  have hPB : PForm.PB a M (2 * S - M) = PForm.V a M := by
    obtain ⟨X, -, -, -, -, h5⟩ := symmetric_pencil (a := a) hM
    exact (h5 hH).1
  have h1 := PForm.finrank_pencil_blocks (a := a) hM 0
  rw [hPB] at h1
  have e1 : invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (op (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
      tripleProduct (pencilSpins S a₅ a) 0 3 4) - ((0 : ℝ) : ℂ) • LinearMap.id) =
      invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - ((4 * 0 : ℝ) : ℂ) • LinearMap.id) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, eightT, map_smul]
    refine and_congr_right fun _ => ?_
    rw [mul_zero, Complex.ofReal_zero, zero_smul, smul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left (by norm_num)⟩
  rw [e1] at h1
  rw [← h1, eigen_finrank uV_coe]
  have h2 := rank_eq_any (a := a) (M := M) ha (PForm.hParam' S M) (by
    rintro ⟨k, hk, h⟩
    have h3 : hParam S M = -((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 + k := by
      apply Complex.ofReal_injective
      unfold hParam PForm.hParam' at *
      push_cast at h ⊢
      exact h
    have h4 : (k : ℝ) ≤ ((a 0 + a 1 + a 2 : ℕ) : ℝ) := by exact_mod_cast hk
    linarith)
  have h3 := PForm.finrank_map_ker (op (PForm.lM a (PForm.hParam' S M))) (PForm.V a M)
  have h4 := PForm.finrank_map_ker (op (uT a 2)) (PForm.V a M)
  have z : ∀ X : PForm.E a →ₗ[ℂ] PForm.E a, X - ((-2 : ℂ) * ((0 : ℝ) : ℂ)) • LinearMap.id = X := fun X => by simp
  have z' : ∀ X : PForm.E a →ₗ[ℂ] PForm.E a, X - ((0 : ℝ) : ℂ) • LinearMap.id = X := fun X => by simp
  rw [z, z']
  exact Nat.add_left_cancel ((h3.trans h4.symm).trans (congrArg (· + _) h2.symm))

lemma sym_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (P : Submodule ℂ E) {T : P →ₗ[ℂ] P}
    (h : LinearMap.IsSymmetric (𝕜 := ℂ) (E := P) T) (r : ℝ) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := P) ((r : ℂ) • T) := fun v w => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h]

/-- **A bound for moving triples**: `q ≥ 8 s ν - 12 R₀³`. -/
theorem moving_bound_aux (ha : ∀ i, 1 ≤ a i) {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M)
    (h1 : ((a 0 + a 1 + a 2 : ℕ) : ℤ) ≤ 2 * S - M) {ν : ℝ}
    (hν : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ 0 → ν ≤ |μ|) {q : ℝ} (hq : IsLevel8T S a₅ a q) :
    8 * ((S : ℝ) / 2) * ν - 12 * (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2) ^ 3 ≤ |q| := by
  set R : ℝ := ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 with hR
  have a0 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
  have a1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha 1
  have a2 : (1 : ℝ) ≤ a 2 := by exact_mod_cast ha 2
  have hRs : R = (a 0 : ℝ) / 2 + a 1 / 2 + a 2 / 2 := by rw [hR]; push_cast; ring
  have hR1 : 3 / 2 ≤ R := by linarith
  by_cases hS0 : S = 0
  · subst hS0
    have : 0 ≤ R ^ 3 := by positivity
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul]
    linarith [abs_nonneg q]
  have hSp : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero hS0
  have hH : R < hParam S M := by
    have h2 : ((a 0 + a 1 + a 2 : ℕ) : ℝ) ≤ 2 * S - M := by exact_mod_cast h1
    rw [hR, hParam]; linarith
  have hw : |(M : ℝ)| ≤ 2 * R := by
    have := weight_le hM hq
    have h2 : |(M : ℝ)| ≤ ((a 0 + a 1 + a 2 : ℕ) : ℝ) := by exact_mod_cast this
    rw [hR]; linarith
  obtain ⟨T, t1, t2, t3⟩ := exists_sym hM hH
  have hx : HasEigenvalue T ((q / 4 : ℝ) : ℂ) := by
    have h2 := (level8_iff.1 hq).2
    rw [show q = 4 * (q / 4) by ring, ← t2, finrank_pos_iff_exists_ne_zero] at h2
    obtain ⟨v, hv⟩ := h2
    exact hasEigenvalue_of_hasEigenvector (x := v.1) ⟨v.2, fun h => hv (Subtype.ext h)⟩
  have hSU : SymV (((S : ℝ) : ℂ) • uV a M) := sym_smul _ uV_symm _
  have hSc : ((S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hSp.ne'
  have hker : finrank ℂ ↥(eigenspace T ((0 : ℝ) : ℂ)) = finrank ℂ ↥(eigenspace (((S : ℝ) : ℂ) • uV a M) ((0 : ℝ) : ℂ)) := by
    rw [t2, nullity_eq ha hM hH]
    refine congrArg (fun P : Submodule ℂ (PForm.V a M) => finrank ℂ ↥P) ?_
    ext v
    rw [mem_eigenspace_iff, mem_eigenspace_iff, LinearMap.smul_apply, Complex.ofReal_zero, zero_smul, smul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hSc⟩
  have hU : ∀ v : PForm.E a, ‖op (uTot a 2) v‖ ≤ R ^ 2 * ‖v‖ := fun v => by
    rw [uTot_eq]
    refine (uz_norm a v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [hRs]
    nlinarith [sq_nonneg ((a 0 : ℝ) / 2), sq_nonneg ((a 1 : ℝ) / 2), sq_nonneg ((a 2 : ℝ) / 2)]
  have hK : ∀ v : PForm.E a, ‖op (tripleProduct a 0 1 2) v‖ ≤ 2 * R ^ 3 / 9 * ‖v‖ := fun v => by
    refine (triple_norm 0 1 2 v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [hRs]
    have x0 : (0 : ℝ) ≤ (a 0 : ℝ) / 2 := by linarith
    have x1 : (0 : ℝ) ≤ (a 1 : ℝ) / 2 := by linarith
    have x2 : (0 : ℝ) ≤ (a 2 : ℝ) / 2 := by linarith
    generalize (a 0 : ℝ) / 2 = x at *
    generalize (a 1 : ℝ) / 2 = y at *
    generalize (a 2 : ℝ) / 2 = z at *
    nlinarith [mul_nonneg x0 (sq_nonneg (y - z)), mul_nonneg x1 (sq_nonneg (x - z)), mul_nonneg x2 (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg x0 x1) x2) (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg x0 x1) x2) (sq_nonneg (x - z)),
      mul_nonneg (add_nonneg (add_nonneg x0 x1) x2) (sq_nonneg (y - z))]
  have hc : ∀ v, ‖T v - (((S : ℝ) : ℂ) • uV a M) v‖ ≤ 3 * R ^ 3 * ‖v‖ := by
    intro v
    have k1 := t3 (R ^ 2) (fun w _ => hU w) v
    have k2 : ‖uV a M v‖ ≤ R ^ 2 * ‖v‖ := by have := hU v; rw [uTot_eq] at this; exact this
    have k3 : ‖kV a M v‖ ≤ 2 * R ^ 3 / 9 * ‖v‖ := hK v
    have k4 : |1 - (M : ℝ) / 2| ≤ 5 * R / 3 := by
      rw [abs_le] at hw ⊢; constructor <;> linarith
    have e : T v - (((S : ℝ) : ℂ) • uV a M) v = (T v - (hParam S M : ℂ) • uV a M v - kV a M v) +
        (((1 - (M : ℝ) / 2 : ℝ) : ℂ) • uV a M v + kV a M v) := by
      have : ((hParam S M : ℝ) : ℂ) = ((S : ℝ) : ℂ) + ((1 - (M : ℝ) / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add]; congr 1; unfold hParam; ring
      rw [this, LinearMap.smul_apply]; module
    have hv := norm_nonneg v
    have hR3 : 0 ≤ R ^ 3 * ‖v‖ := by positivity
    have k5 : (hParam S M - √(hParam S M ^ 2 - R ^ 2)) * R ^ 2 * ‖v‖ ≤ R * R ^ 2 * ‖v‖ := by
      have := (sqrt_err (by linarith : (0 : ℝ) ≤ R) hH).2.2
      gcongr
    have k6 : ‖((1 - (M : ℝ) / 2 : ℝ) : ℂ) • uV a M v‖ ≤ 5 * R / 3 * (R ^ 2 * ‖v‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul k4 k2 (norm_nonneg _) (by linarith)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have k7 := norm_add_le (((1 - (M : ℝ) / 2 : ℝ) : ℂ) • uV a M v) (kV a M v)
    nlinarith
  have hg : ∀ (μ : ℝ) (v : PForm.V a M), v ≠ 0 → (((S : ℝ) : ℂ) • uV a M) v = (μ : ℂ) • v → μ ≠ 0 → S * ν ≤ |μ| := by
    intro μ v hv h hμ
    have h2 : uV a M v = ((μ / S : ℝ) : ℂ) • v := by
      rw [LinearMap.smul_apply] at h
      have h3 := congrArg (fun y => ((S : ℝ) : ℂ)⁻¹ • y) h
      simp only [smul_smul] at h3
      rw [inv_mul_cancel₀ hSc, one_smul] at h3
      rw [h3]; congr 1; push_cast; ring
    have h3 := hν (μ / S) (isUz_iff.2 (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 h2, hv⟩))
      (div_ne_zero hμ hSp.ne')
    rw [abs_div, abs_of_pos hSp, le_div_iff₀ hSp] at h3
    linarith
  have key := modulus_ge (V := ↥(PForm.V a M)) t1 hSU hker hc hg hx (div_ne_zero hq.1 (by norm_num))
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at key
  linarith

end Icpt

end ThreeSpin
