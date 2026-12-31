/-
Helpers for `ThreeSpin.Intercept`: `8T` as four times a symmetric operator on the weight space of the three
small spins (Theorem 7.1), and the intercepts from the perturbation of a cluster.
-/
import ThreeSpin.InterceptLevel

namespace ThreeSpin

open Matrix Finset Module Module.End VolumeGap VolumeGap.PencilAux

namespace Icpt

local notation "op" => toEuclideanLin

/-- `cluster` for operators on a subspace. -/
lemma cluster_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Submodule ℂ E) {U K : P →ₗ[ℂ] P} (hU : LinearMap.IsSymmetric (𝕜 := ℂ) (E := P) U)
    (hK : LinearMap.IsSymmetric (𝕜 := ℂ) (E := P) K) {ν δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, HasEigenvalue U (μ : ℂ) → μ ≠ ν → δ < |μ - ν|) {m : ℕ} {κ : Fin m → ℝ} (hκ : Monotone κ)
    (hκc : ∀ x : ℝ, #{i | κ i = x} = finrank ℂ ↥(formS (E := P) K (eigenspace U (ν : ℂ)) (x : ℂ)))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, H₀ ≤ H → ∀ h : P →ₗ[ℂ] P,
      LinearMap.IsSymmetric (𝕜 := ℂ) (E := P) h →
      (∀ v, ‖h v - (H : ℂ) • U v - K v‖ ≤ C₀ / H * ‖v‖) → ∃ q : Fin m → ℝ, Monotone q ∧
        (∀ i, |q i - H * ν| ≤ δ * H) ∧
        (∀ x : ℝ, |x - H * ν| ≤ δ * H → #{i | q i = x} = finrank ℂ ↥(eigenspace h (x : ℂ))) ∧
        ∀ i, |q i - H * ν - κ i| ≤ C / H :=
  cluster (V := P) hU hK hδ hiso hκ (fun x => by rw [hκc, formS_eq]) hC₀

variable {a : Fin 3 → ℕ} {M : ℤ} {ν : ℝ}

/-- `U_z` on the weight space. -/
noncomputable def uV (a : Fin 3 → ℕ) (M : ℤ) : PForm.V a M →ₗ[ℂ] PForm.V a M :=
  (op (uT a 2)).restrict fun _ hv => PForm.U_mem hv

/-- `K` on the weight space. -/
noncomputable def kV (a : Fin 3 → ℕ) (M : ℤ) : PForm.V a M →ₗ[ℂ] PForm.V a M :=
  (op (tripleProduct a 0 1 2)).restrict fun _ hv => PForm.K_mem hv

lemma uV_coe (v : PForm.V a M) : ((uV a M v : PForm.V a M) : PForm.E a) = op (uT a 2) v := rfl
lemma kV_coe (v : PForm.V a M) : ((kV a M v : PForm.V a M) : PForm.E a) = op (tripleProduct a 0 1 2) v := rfl

/-- `T` is symmetric on the weight space. -/
abbrev SymV (T : PForm.V a M →ₗ[ℂ] PForm.V a M) : Prop := LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(PForm.V a M)) T

lemma uV_symm : SymV (uV a M) := fun v w => PForm.U_symm (v : PForm.E a) w
lemma kV_symm : SymV (kV a M) := fun v w => op_adj' PForm.K_herm (v : PForm.E a) w

/-- An eigenspace on the weight space. -/
lemma eigen_map {X : PForm.E a →ₗ[ℂ] PForm.E a} {x : PForm.V a M →ₗ[ℂ] PForm.V a M}
    (hx : ∀ v, ((x v : PForm.V a M) : PForm.E a) = X v) (z : ℂ) :
    (eigenspace x z).map (PForm.V a M).subtype = PForm.V a M ⊓ LinearMap.ker (X - z • LinearMap.id) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.2, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact (hx w).symm.trans (congrArg Subtype.val (mem_eigenspace_iff.1 hw))
  · rintro ⟨h1, h2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    exact ⟨⟨v, h1⟩, mem_eigenspace_iff.2 (Subtype.ext ((hx _).trans h2)), rfl⟩

lemma eigen_finrank {X : PForm.E a →ₗ[ℂ] PForm.E a} {x : PForm.V a M →ₗ[ℂ] PForm.V a M}
    (hx : ∀ v, ((x v : PForm.V a M) : PForm.E a) = X v) (z : ℂ) : finrank ℂ ↥(eigenspace x z) =
      finrank ℂ ↥(PForm.V a M ⊓ LinearMap.ker (X - z • LinearMap.id)) := by
  rw [← eigen_map hx]
  exact (Submodule.equivMapOfInjective _ (PForm.V a M).injective_subtype _).finrank_eq

lemma uV_level : (eigenspace (uV a M) (ν : ℂ)).map (PForm.V a M).subtype = uzLevel a M ν := by
  rw [eigen_map uV_coe, uzLevel, uTot_eq]; rfl

lemma weightSpace_eq : weightSpace a M = PForm.V a M := rfl
lemma uz_eq : uz a = uT a 2 := rfl

lemma isUz_iff : IsUzEigenvalue a M ν ↔ HasEigenvalue (uV a M) (ν : ℂ) := by
  constructor
  · rintro ⟨v, hv, h0, h⟩
    refine hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩) ⟨mem_eigenspace_iff.2 (Subtype.ext h), fun h' => h0 ?_⟩
    exact congrArg Subtype.val h'
  · intro h
    obtain ⟨v, hv, h0⟩ := h.exists_hasEigenvector
    exact ⟨v, v.2, fun h' => h0 (Subtype.ext h'), congrArg Subtype.val (mem_eigenspace_iff.1 hv)⟩

lemma isUz_iff_level : IsUzEigenvalue a M ν ↔ uzLevel a M ν ≠ ⊥ := by
  rw [isUz_iff, hasEigenvalue_iff, ← uV_level]
  exact ((Submodule.map_injective_of_injective (PForm.V a M).injective_subtype).ne_iff' (Submodule.map_bot _)).symm

/-- The levels of `U_z` are finitely many. -/
lemma uz_finite (a : Fin 3 → ℕ) (M : ℤ) : {μ : ℝ | IsUzEigenvalue a M μ}.Finite := by
  obtain ⟨f, d, -, -, h⟩ := exists_list (uV_symm (a := a) (M := M))
  refine (Set.finite_range f).subset fun μ hμ => ?_
  have h1 : 0 < #{i | f i = μ} := by
    rw [h, finrank_pos_iff_exists_ne_zero]
    obtain ⟨v, hv, h0⟩ := (isUz_iff.1 hμ).exists_hasEigenvector
    exact ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩
  obtain ⟨i, hi⟩ := card_pos.1 h1
  exact ⟨i, (mem_filter.1 hi).2⟩

/-- Theorem 7.1 with `H_s > R₀`: `8T` has the spectrum of `4h` with multiplicities, and `h` is near `H_s U_z + K`. -/
theorem exists_sym {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M) (hH : ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 < hParam S M) :
    ∃ h : PForm.V a M →ₗ[ℂ] PForm.V a M, SymV h ∧
      (∀ x : ℝ, finrank ℂ ↥(eigenspace h (x : ℂ)) = finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
        LinearMap.ker (eightT S a₅ a - ((4 * x : ℝ) : ℂ) • LinearMap.id))) ∧
      ∀ u : ℝ, (∀ w ∈ wSpace a M, ‖op (uTot a 2) w‖ ≤ u * ‖w‖) → ∀ v,
        ‖h v - (hParam S M : ℂ) • uV a M v - kV a M v‖ ≤
          (hParam S M - √(hParam S M ^ 2 - (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2) ^ 2)) * u * ‖v‖ := by
  obtain ⟨X, h1, h2, -, h4, h5⟩ := symmetric_pencil (a := a) hM
  obtain ⟨h6, h7⟩ := h5 hH
  rw [h6] at h2 h4
  replace h2 : ∀ v ∈ PForm.V a M, op X v ∈ PForm.V a M := h2
  have hx : ∀ v : PForm.V a M, (((op X).restrict h2 v : PForm.V a M) : PForm.E a) = op X v := fun _ => rfl
  refine ⟨(op X).restrict h2, fun v w => op_adj' h1 (v : PForm.E a) w, fun x => ?_, fun u hu v => ?_⟩
  · rw [eigen_finrank hx]
    refine (h4 x).trans ?_
    rw [← eightT_neg]
    refine congrArg (fun P : Submodule ℂ (EuclideanSpace ℂ (SpinIndex (pencilSpins S a₅ a))) => finrank ℂ ↥P) ?_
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
  · have h8 := h7 u hu v v.2
    have e : op (X - (hParam S M : ℂ) • uTot a 2 - kTriple a) (v : PForm.E a) =
        (((op X).restrict h2 v - (hParam S M : ℂ) • uV a M v - kV a M v : PForm.V a M) : PForm.E a) := by
      rw [map_sub, map_sub, map_smul, uTot_eq]; rfl
    rw [e] at h8
    exact h8

lemma sqrt_err {H R : ℝ} (hR : 0 ≤ R) (hH : R < H) :
    0 ≤ H - √(H ^ 2 - R ^ 2) ∧ H - √(H ^ 2 - R ^ 2) ≤ R ^ 2 / H ∧ H - √(H ^ 2 - R ^ 2) ≤ R := by
  have h0 : 0 < H := by linarith
  have h1 : 0 ≤ H ^ 2 - R ^ 2 := by nlinarith
  have h2 := Real.sq_sqrt h1
  have h3 := Real.sqrt_nonneg (H ^ 2 - R ^ 2)
  have h4 : √(H ^ 2 - R ^ 2) ≤ H := Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩
  have h5 : H - √(H ^ 2 - R ^ 2) ≤ R ^ 2 / H := by
    rw [le_div_iff₀ h0]; nlinarith
  refine ⟨by linarith, h5, h5.trans ?_⟩
  rw [div_le_iff₀ h0]; nlinarith

/-- The perturbation of the cluster on the weight space. -/
lemma cluster_ray {δ : ℝ} (hδ : 0 < δ) (hiso : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ ν → δ < |μ - ν|) {m : ℕ}
    {κ : Fin m → ℝ} (hκ : ListsKappa a M ν κ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
      ∀ H, H₀ ≤ H → ∀ h : PForm.V a M →ₗ[ℂ] PForm.V a M, SymV h →
        (∀ v, ‖h v - (H : ℂ) • uV a M v - kV a M v‖ ≤ C₀ / H * ‖v‖) → ∃ q : Fin m → ℝ, Monotone q ∧
          (∀ i, |q i - H * ν| ≤ δ * H) ∧
          (∀ x : ℝ, |x - H * ν| ≤ δ * H → #{i | q i = x} = finrank ℂ ↥(eigenspace h (x : ℂ))) ∧
          ∀ i, |q i - H * ν - κ i| ≤ C / H := by
  refine cluster_sub (PForm.V a M) uV_symm kV_symm hδ (fun μ hμ => hiso μ (isUz_iff.2 hμ)) hκ.1 (fun x => ?_) hC₀
  rw [lists_level hκ x, formS_sub (PForm.V a M) kV_coe, uV_level]

/-- **The intercepts** at one level. -/
theorem intercepts_level {δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ ν → δ < |μ - ν|) {m : ℕ} {κ : Fin m → ℝ}
    (hκ : ListsKappa a M ν κ) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S →
      ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 < hParam S M ∧ ∃ q : Fin m → ℝ,
        ListsEigenvalues (eightT S a₅ a) (invariantSpace (pencilSpins S a₅ a))
          {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q ∧
        ∀ i, 0 < q i ∧ |q i - (4 * hParam S M * ν + 4 * κ i)| ≤ C / hParam S M := by
  set R : ℝ := ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 with hR
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨N, hN0, hN⟩ := exists_bound (op (uTot a 2))
  obtain ⟨C, H₀, hC, hH₀, h⟩ := cluster_ray hδ hiso hκ (C₀ := R ^ 2 * N) (by positivity)
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ j, |κ j| ≤ B := 
    ⟨∑ j, |κ j|, sum_nonneg fun _ _ => abs_nonneg _,
      fun j => single_le_sum (f := fun j => |κ j|) (fun _ _ => abs_nonneg _) (mem_univ j)⟩
  obtain ⟨S₀, hS₀⟩ := exists_nat_ge (R + H₀ + 1 + (B + C) / ν + |(M : ℝ)|)
  refine ⟨4 * C, S₀, by positivity, fun S a₅ hM hS => ?_⟩
  have hS' : (S₀ : ℝ) ≤ S := by exact_mod_cast hS
  set H := hParam S M with hHdef
  have p1 : 0 ≤ (B + C) / ν := by positivity
  have hHb : R + H₀ + 1 + (B + C) / ν ≤ H := by
    have h1 := le_abs_self (M : ℝ)
    have h2 := abs_nonneg (M : ℝ)
    rw [hHdef, hParam]; linarith
  have hRH : R < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  obtain ⟨T, t1, t2, t3⟩ := exists_sym hM hRH
  obtain ⟨q, q1, q2, q3, q4⟩ := h H (by linarith) T t1 fun v => by
    refine (t3 N (fun w _ => hN w) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    calc _ ≤ R ^ 2 / H * N := mul_le_mul_of_nonneg_right (sqrt_err hR0 hRH).2.1 hN0
      _ = _ := by ring
  refine ⟨hRH, fun i => 4 * q i, ⟨fun i j hij => by have := q1 hij; dsimp only; linarith, fun i => ?_, fun x hx => ?_⟩,
    fun i => ⟨?_, ?_⟩⟩
  · change |4 * q i - 4 * H * ν| ≤ 4 * H * δ
    rw [show 4 * q i - 4 * H * ν = 4 * (q i - H * ν) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [q2 i]
  · have hx' : |x - 4 * H * ν| ≤ 4 * H * δ := hx
    have e : x = 4 * (x / 4) := by ring
    rw [e, show 4 * (x / 4) - 4 * H * ν = 4 * (x / 4 - H * ν) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hx'
    have h1 := q3 (x / 4) (by linarith)
    rw [t2, ← e] at h1
    rw [← h1]
    refine congrArg card (filter_congr fun i _ => ?_)
    constructor <;> intro h <;> linarith
  · have h1 := (abs_le.1 (q4 i)).1
    have h2 := (abs_le.1 (hB i)).1
    have h3 : C / H ≤ C := div_le_self hC.le hH1
    have h4 : B + C < H * ν := by
      have : (B + C) / ν < H := by linarith
      rwa [div_lt_iff₀ hν] at this
    linarith
  · rw [show 4 * q i - (4 * H * ν + 4 * κ i) = 4 * (q i - H * ν - κ i) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_div_assoc]
    linarith [q4 i]

end Icpt

end ThreeSpin
