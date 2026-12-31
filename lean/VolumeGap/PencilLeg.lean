/-
Helpers for `VolumeGap.Pencil`: the removal of the leg `1`. An invariant vector of `S/2 ⊗ H`, given by
its slices `ψ i`, is determined by the last slice, any highest-weight vector of weight `S/2` of `H`.
Appendix G, Step 1.
-/
import VolumeGap.PencilLadder
import VolumeGap.SpinAlgebra

namespace VolumeGap

namespace PencilAux

open Finset Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The link `√(i (S + 1 - i))` of `J₊`. -/
noncomputable def lk (S i : ℕ) : ℂ := ((√((i : ℝ) * ((S : ℝ) + 1 - i)) : ℝ) : ℂ)

lemma lk_sq {S i : ℕ} (hi : i ≤ S + 1) : lk S i * lk S i = (i : ℂ) * ((S : ℂ) + 1 - i) :=
  sqrt_mul_self_link hi

lemma lk_ne {S i : ℕ} (h0 : 0 < i) (hi : i ≤ S) : lk S i ≠ 0 := by
  intro h
  have h1 := lk_sq (S := S) (i := i) (by omega)
  rw [h, mul_zero, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact h0.ne' (by exact_mod_cast h1)
  · have : (S : ℂ) + 1 = i := sub_eq_zero.1 h1
    have : S + 1 = i := by exact_mod_cast this
    omega

/-- A matrix acting on the slices. -/
def act {S : ℕ} (A : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) (ψ : Fin (S + 1) → H) (i : Fin (S + 1)) : H :=
  ∑ j, A i j • ψ j

lemma act_plus_lt {S : ℕ} (ψ : Fin (S + 1) → H) (i : ℕ) (hi : i + 1 < S + 1) :
    act (spinPlus S) ψ ⟨i, by omega⟩ = lk S (i + 1) • ψ ⟨i + 1, hi⟩ := by
  rw [act, sum_eq_single ⟨i + 1, hi⟩]
  · rw [spinPlus_apply, ite_eq_left rfl]; rfl
  · intro j _ hj
    rw [spinPlus_apply, ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]
  · simp

lemma act_plus_last {S : ℕ} (ψ : Fin (S + 1) → H) : act (spinPlus S) ψ (Fin.last S) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have := j.2
  rw [spinPlus_apply, ite_eq_right (by simp only [Fin.val_last]; omega), zero_smul]

lemma act_minus_succ {S : ℕ} (ψ : Fin (S + 1) → H) (i : ℕ) (hi : i + 1 < S + 1) :
    act (spinPlus S).conjTranspose ψ ⟨i + 1, hi⟩ = lk S (i + 1) • ψ ⟨i, by omega⟩ := by
  rw [act, sum_eq_single ⟨i, by omega⟩]
  · rw [spinPlus_conjTranspose_apply, ite_eq_left rfl]; rfl
  · intro j _ hj
    rw [spinPlus_conjTranspose_apply, ite_eq_right fun h => hj (Fin.ext (Nat.succ.inj h)), zero_smul]
  · simp

lemma act_minus_zero {S : ℕ} (ψ : Fin (S + 1) → H) :
    act (spinPlus S).conjTranspose ψ ⟨0, by omega⟩ = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [spinPlus_conjTranspose_apply, ite_eq_right (by simp), zero_smul]

lemma act_two {S : ℕ} (ψ : Fin (S + 1) → H) (i : Fin (S + 1)) :
    act (spinMat S 2) ψ i = ((S : ℂ) / 2 - (i : ℕ)) • ψ i := by
  rw [act, sum_eq_single i]
  · rw [spinMat_two, Matrix.diagonal_apply_eq]; rfl
  · intro j _ hj
    rw [spinMat_two, Matrix.diagonal_apply_ne _ hj.symm, zero_smul]
  · simp

lemma act_zero {S : ℕ} (ψ : Fin (S + 1) → H) (i : Fin (S + 1)) : act (spinMat S 0) ψ i =
    (1 / 2 : ℂ) • (act (spinPlus S) ψ i + act (spinPlus S).conjTranspose ψ i) := by
  rw [spinMat_zero, act, act, act, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; module

lemma act_one {S : ℕ} (ψ : Fin (S + 1) → H) (i : Fin (S + 1)) : act (spinMat S 1) ψ i =
    (1 / (2 * Complex.I) : ℂ) • (act (spinPlus S) ψ i - act (spinPlus S).conjTranspose ψ i) := by
  rw [spinMat_one, act, act, act, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; module

/-- The invariance in the ladder components. -/
lemma inv_iff {S : ℕ} {L : Fin 3 → Module.End ℂ H} {Z P M : Module.End ℂ H} (hZ : Z = L 2)
    (hP : P = L 0 + Complex.I • L 1) (hM : M = L 0 - Complex.I • L 1) (ψ : Fin (S + 1) → H) :
    (∀ k i, act (spinMat S k) ψ i + L k (ψ i) = 0) ↔
      ∀ i, act (spinPlus S) ψ i + P (ψ i) = 0 ∧ act (spinPlus S).conjTranspose ψ i + M (ψ i) = 0 ∧
        ((S : ℂ) / 2 - (i : ℕ)) • ψ i + Z (ψ i) = 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e : (1 / (2 * Complex.I) : ℂ) = -(Complex.I / 2) := by
    rw [div_eq_iff (by simp)]; linear_combination hI
  constructor
  · intro h i
    have h0 := h 0 i
    have h1 := h 1 i
    have h2 := h 2 i
    rw [act_zero] at h0
    rw [act_one, e] at h1
    rw [act_two] at h2
    refine ⟨?_, ?_, by rw [hZ]; exact h2⟩
    · rw [hP, LinearMap.add_apply, LinearMap.smul_apply]
      linear_combination (norm := skip) h0 + Complex.I • h1
      match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
    · rw [hM, LinearMap.sub_apply, LinearMap.smul_apply]
      linear_combination (norm := skip) h0 - Complex.I • h1
      match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  · intro h k i
    obtain ⟨h1, h2, h3⟩ := h i
    rw [hP, LinearMap.add_apply, LinearMap.smul_apply] at h1
    rw [hM, LinearMap.sub_apply, LinearMap.smul_apply] at h2
    rw [hZ] at h3
    fin_cases k
    · change act (spinMat S 0) ψ i + L 0 (ψ i) = 0
      rw [act_zero]
      linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
    · change act (spinMat S 1) ψ i + L 1 (ψ i) = 0
      rw [act_one, e]
      linear_combination (norm := skip) (-(Complex.I / 2)) • h1 + (Complex.I / 2) • h2
      match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
    · change act (spinMat S 2) ψ i + L 2 (ψ i) = 0
      rw [act_two]; exact h3

/-- The coefficients of the lift. -/
noncomputable def dl (S i : ℕ) : ℂ := ∏ j ∈ Ico i S, (-(lk S (j + 1))⁻¹)

lemma dl_succ {S i : ℕ} (hi : i < S) : lk S (i + 1) * dl S i = -dl S (i + 1) := by
  have := lk_ne (S := S) (i := i + 1) (by omega) (by omega)
  rw [dl, prod_eq_prod_Ico_succ_bot hi, ← dl]
  field_simp

/-- **Step 1**: the invariant vectors with `D ψ = -μ ψ` and their last slices. -/
theorem finrank_leg [FiniteDimensional ℂ H] {S : ℕ} {L : Fin 3 → Module.End ℂ H}
    {Z P M D : Module.End ℂ H} (hZ : Z = L 2)
    (hP : P = L 0 + Complex.I • L 1) (hM : M = L 0 - Complex.I • L 1) (hL : Sl2 Z P M)
    (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) (DM : ∀ h, D (M h) = M (D h)) (μ : ℂ)
    {W : Submodule ℂ (Fin (S + 1) → H)}
    (hW : ∀ ψ, ψ ∈ W ↔ (∀ k i, act (spinMat S k) ψ i + L k (ψ i) = 0) ∧ ∀ i, D (ψ i) = -(μ • ψ i))
    {Hz : Submodule ℂ H} (hHz : ∀ h, h ∈ Hz ↔ P h = 0 ∧ Z h = ((S : ℂ) / 2) • h ∧ D h = -(μ • h)) :
    finrank ℂ ↥W = finrank ℂ ↥Hz := by
  set f : W →ₗ[ℂ] H := (LinearMap.proj (Fin.last S)).domRestrict W with hf
  have fa : ∀ w : W, f w = (w : Fin (S + 1) → H) (Fin.last S) := fun w => rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ψ, hψ⟩ h0
    rw [fa] at h0
    have h1 := (inv_iff hZ hP hM ψ).1 ((hW ψ).1 hψ).1
    have h2 : ∀ k, ∀ i (hi : i < S + 1), i + k = S → ψ ⟨i, hi⟩ = 0 := by
      intro k
      induction k with
      | zero => intro i hi h; obtain rfl : i = S := by omega
                exact h0
      | succ k ih =>
        intro i hi h
        have h3 := (h1 ⟨i + 1, by omega⟩).2.1
        rw [act_minus_succ, ih (i + 1) (by omega) (by omega), map_zero, add_zero, smul_eq_zero] at h3
        exact h3.resolve_left (lk_ne (by omega) (by omega))
    refine Subtype.ext (funext fun i => ?_)
    exact h2 (S - i) i i.2 (by have := i.2; omega)
  have hrange : LinearMap.range f = Hz := by
    ext h
    rw [hHz]
    constructor
    · rintro ⟨w, rfl⟩
      rw [fa]
      obtain ⟨h1, h2⟩ := (hW _).1 w.2
      obtain ⟨h3, -, h5⟩ := (inv_iff hZ hP hM _).1 h1 (Fin.last S)
      rw [act_plus_last, zero_add] at h3
      refine ⟨h3, ?_, h2 _⟩
      rw [eq_neg_of_add_eq_zero_right h5, Fin.val_last]; module
    · rintro ⟨h1, h2, h3⟩
      have hv := hL.lower_pow_eq_zero hadj h2 h1
      have hD : ∀ k, D ((M ^ k) h) = -(μ • (M ^ k) h) := by
        intro k
        induction k with
        | zero => simpa using h3
        | succ k ih => rw [psucc, DM, ih, map_neg, map_smul]
      refine ⟨⟨fun i => dl S i • (M ^ (S - i)) h, (hW _).2 ⟨(inv_iff hZ hP hM _).2 ?_, ?_⟩⟩, ?_⟩
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · rcases Nat.lt_or_ge i S with hi | hi
          · have e1 := act_plus_lt (fun i : Fin (S + 1) => dl S i • (M ^ (S - i)) h) i (by omega)
            rw [Fin.eta] at e1
            rw [e1]
            obtain ⟨k, hk⟩ : ∃ k, S - i = k + 1 := ⟨S - i - 1, by omega⟩
            have hk' : S - ((i : ℕ) + 1) = k := by omega
            have hS : (S : ℂ) = (i : ℕ) + k + 1 := by
              have : S = i + k + 1 := by omega
              exact_mod_cast this
            dsimp only
            rw [hk, hk', map_smul, hL.raise_pow h2, h1, map_zero, zero_add, smul_smul, smul_smul,
              ← add_smul]
            have e2 := dl_succ hi
            have e3 := lk_sq (S := S) (i := i + 1) (by omega)
            rw [show lk S (i + 1) * dl S (i + 1) + dl S i * ((k + 1) * (2 * (S / 2) - k)) = 0 from ?_,
              zero_smul]
            rw [show dl S (i + 1) = -(lk S (i + 1) * dl S i) by rw [e2, neg_neg]]
            push_cast at e3
            linear_combination (-dl S i) * e3 + dl S i * ((k : ℂ) - (i : ℕ)) * hS
          · obtain rfl : i = Fin.last S := Fin.ext (by have := i.2; simp; omega)
            rw [act_plus_last, Fin.val_last, Nat.sub_self, pow_zero, Module.End.one_apply, map_smul, h1,
              smul_zero, add_zero]
        · obtain ⟨i, hi⟩ := i
          cases i with
          | zero =>
            rw [act_minus_zero]
            dsimp only
            rw [map_smul, ← psucc, Nat.sub_zero, hv, smul_zero, add_zero]
          | succ i =>
            rw [act_minus_succ]
            dsimp only
            rw [map_smul, ← psucc, show S - (i + 1) + 1 = S - i by omega, smul_smul, dl_succ (by omega)]
            module
        · rw [map_smul, hL.weight_down h2, Nat.cast_sub (by have := i.2; omega)]
          module
      · intro i
        rw [map_smul, hD]; module
      · rw [fa]
        simp [dl]
  rw [← hrange]
  exact (LinearMap.finrank_range_of_inj hinj).symm

end PencilAux

end VolumeGap
