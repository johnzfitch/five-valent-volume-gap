/-
Helpers for `ThreeSpin.PencilForm`: the kernel of `ℒ(H_s) + 2 μ` on the blocks of the pencil has the
dimension of the `μ`-eigenspace of `T` on the invariant space.
-/
import ThreeSpin.PencilFormSymm

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

/-- Rank and nullity on a subspace. -/
lemma finrank_map_ker {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (P : Submodule ℂ E) :
    finrank ℂ ↥(P.map f) + finrank ℂ ↥(P ⊓ LinearMap.ker f) = finrank ℂ ↥P := by
  have h := (f.domRestrict P).finrank_range_add_finrank_ker
  have e1 : LinearMap.range (f.domRestrict P) = P.map f := by
    ext x; simp
  have e2 : finrank ℂ ↥(LinearMap.ker (f.domRestrict P)) = finrank ℂ ↥(P ⊓ LinearMap.ker f) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [e1, e2] at h
  exact h

variable {a : Fin 3 → ℕ} {M : ℤ} {S a₅ : ℕ}

/-- `H_s = 2s + 1 - M`. -/
noncomputable def hParam' (S : ℕ) (M : ℤ) : ℂ := (S : ℂ) + 1 - (M : ℂ) / 2

lemma pencilSpace_eq (hM : (a₅ : ℤ) = S - M) : pencilSpace S a₅ a = V a M := by
  have : ((S : ℂ) - a₅) = M := by
    have h : (S : ℤ) - a₅ = M := by omega
    exact_mod_cast h
  rw [pencilSpace, this]; rfl

/-- The scalars of the second matrix. -/
lemma exists_beta (hM : (a₅ : ℤ) = S - M) : ∃ β : ℕ → ℂ,
    (∀ γ : ℕ, (γ : ℤ) ≤ 2 * S - M → β γ ≠ 0) ∧ (∀ γ : ℕ, 2 * (S : ℤ) - M < γ → β γ = 0) ∧
      ∀ γ, ∀ v ∈ W a M γ, op (pencilB S a) v = β γ • v := by
  have key : ∀ γ : ℕ, ∃ b : ℂ, ((γ : ℤ) ≤ 2 * S - M → b ≠ 0) ∧ (2 * (S : ℤ) - M < γ → b = 0) ∧
      ∀ v ∈ W a M γ, op (pencilB S a) v = b • v := by
    intro γ
    by_cases hW : ∃ v ∈ W a M γ, v ≠ 0
    swap
    · push Not at hW
      by_cases hγ : (γ : ℤ) ≤ 2 * S - M
      · exact ⟨1, fun _ => one_ne_zero, fun h => by omega, fun v hv => by simp [hW v hv]⟩
      · exact ⟨0, fun h => absurd h hγ, fun _ => rfl, fun v hv => by simp [hW v hv]⟩
    set r := ((γ - M) / 2).toNat with hr
    refine ⟨((∏ i ∈ range r, (((S : ℝ) + a₅ - γ) / 2 + 1 + i)) / ∏ i ∈ range r, ((S : ℝ) + 2 + i) : ℝ), ?_⟩
    have hden : (∏ i ∈ range r, ((S : ℝ) + 2 + i)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by positivity
    · obtain ⟨v, hv, h0⟩ := hW
      obtain ⟨r', hr'⟩ := W_parity hv h0
      have hrr : r = r' := by omega
      refine ⟨fun h => ?_, fun h => ?_, fun w hw => ?_⟩
      · rw [Complex.ofReal_ne_zero]
        refine div_ne_zero (prod_ne_zero_iff.2 fun i _ => ?_) hden
        have : (γ : ℝ) ≤ S + a₅ := by
          have : (γ : ℤ) ≤ S + a₅ := by omega
          exact_mod_cast this
        have hi : (0 : ℝ) ≤ i := i.cast_nonneg
        intro h0; linarith
      · rw [Complex.ofReal_eq_zero, div_eq_zero_iff]
        left
        refine prod_eq_zero (i := ((γ - (S + a₅ : ℤ)) / 2 - 1).toNat) (mem_range.2 (by omega)) ?_
        have h2 : ((S : ℤ) + a₅ - γ) + 2 + 2 * (((γ - (S + a₅ : ℤ)) / 2 - 1).toNat : ℤ) = 0 := by omega
        have h3 : ((S : ℝ) + a₅ - γ) + 2 + 2 * (((γ - (S + a₅ : ℤ)) / 2 - 1).toNat : ℝ) = 0 := by exact_mod_cast h2
        linarith
      · by_cases hw0 : w = 0
        · simp [hw0]
        obtain ⟨r1, h1, h2⟩ := pencilB_scalar (S := S) (a₅ := a₅) (by rw [pencilSpace_eq hM]; exact W_le hw)
          (mem_W.1 hw).2 hw0
        have : r = r1 := by omega
        rw [this]; exact h2
  choose β h using key
  exact ⟨β, fun γ => (h γ).1, fun γ => (h γ).2.1, fun γ => (h γ).2.2⟩

/-- `A + μ B = (ℒ(H_s) + 2 μ) B / 2` on the weight space. -/
lemma pencil_factor (hM : (a₅ : ℤ) = S - M) (μ : ℂ) {v : E a} (hv : v ∈ V a M) :
    op (pencilA S a₅ a + μ • pencilB S a) v = (1 / 2 : ℂ) • (op (lM a (hParam' S M)) (op (pencilB S a) v) +
      (2 * μ) • op (pencilB S a) v) := by
  obtain ⟨β, -, -, h⟩ := exists_beta (a := a) hM
  have hB : op (pencilB S a) v ∈ V a M := by
    have : op (pencilB S a) v = dg a M β v := by
      rw [← iSup_W] at hv
      refine Submodule.iSup_induction _ (motive := fun v => op (pencilB S a) v = dg a M β v) hv
        (fun γ x hx => ?_) (by simp) (fun x y h1 h2 => by rw [map_add, map_add, h1, h2])
      rw [h γ x hx, dg_block _ hx]
    rw [this]; exact dg_mem _ _
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    pencilA_apply (by rw [pencilSpace_eq hM]; exact hv), lM_ladder _ hB, hParam']
  module

/-- The spectrum of `T` in the blocks of the pencil. -/
theorem finrank_pencil_blocks (hM : (a₅ : ℤ) = S - M) (μ : ℝ) :
    finrank ℂ ↥(PB a M (2 * S - M) ⊓
        LinearMap.ker (op (lM a (hParam' S M)) - (-2 * μ : ℂ) • LinearMap.id)) =
      finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
        LinearMap.ker (op (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
          tripleProduct (pencilSpins S a₅ a) 0 3 4) - (μ : ℂ) • LinearMap.id)) := by
  obtain ⟨β, b1, b2, hβ⟩ := exists_beta (a := a) hM
  set Bo : Module.End ℂ (E a) := op (pencilB S a) with hBo
  have h := pencil_spectrum (S := S) (a₅ := a₅) (a := a) μ
  rw [pencilSpace_eq hM, ← finrank_map_ker Bo] at h
  have e1 : V a M ⊓ LinearMap.ker (op (pencilA S a₅ a + (μ : ℂ) • pencilB S a)) ⊓ LinearMap.ker Bo =
      V a M ⊓ LinearMap.ker Bo := by
    refine le_antisymm (fun v hv => ⟨hv.1.1, hv.2⟩) fun v hv => ⟨⟨hv.1, ?_⟩, hv.2⟩
    have h0 : Bo v = 0 := hv.2
    change op (pencilA S a₅ a + (μ : ℂ) • pencilB S a) v = 0
    rw [pencil_factor hM _ hv.1, ← hBo, h0]; simp
  have e2 : (V a M ⊓ LinearMap.ker (op (pencilA S a₅ a + (μ : ℂ) • pencilB S a))).map Bo =
      PB a M (2 * S - M) ⊓ LinearMap.ker (op (lM a (hParam' S M)) - (-2 * μ : ℂ) • LinearMap.id) := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
      constructor
      · have hv2 : v ∈ ⨆ γ, W a M γ := by rw [iSup_W]; exact hv
        refine Submodule.iSup_induction _ (motive := fun v => Bo v ∈ PB a M (2 * S - M)) hv2
          (fun γ x hx => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun x y h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        rw [hBo, hβ γ x hx]
        by_cases hγ : (γ : ℤ) ≤ 2 * S - M
        · exact Submodule.smul_mem _ _ (W_le_PB hγ hx)
        · rw [b2 γ (by omega), zero_smul]; exact Submodule.zero_mem _
      · have h1 : op (pencilA S a₅ a + (μ : ℂ) • pencilB S a) v = 0 := hv'
        rw [pencil_factor hM _ hv, smul_eq_zero, ← hBo] at h1
        have h2 := h1.resolve_left (by norm_num)
        change op (lM a (hParam' S M)) (Bo v) - (-2 * μ : ℂ) • Bo v = 0
        rw [← h2]; module
    · rintro ⟨h1, h2⟩
      have h3 : op (lM a (hParam' S M)) w - (-2 * μ : ℂ) • w = 0 := h2
      have h4 : Bo (dg a M (fun γ => (β γ)⁻¹) w) = w := by
        refine PB_induction (p := fun w => Bo (dg a M (fun γ => (β γ)⁻¹) w) = w) (fun γ hγ x hx => ?_)
          (by simp) (fun x y h1 h2 => by rw [map_add, map_add, h1, h2]) h1
        rw [dg_block _ hx, map_smul, hBo, hβ γ x hx, smul_smul, inv_mul_cancel₀ (b1 γ hγ), one_smul]
      refine ⟨dg a M (fun γ => (β γ)⁻¹) w, ⟨dg_mem _ _, ?_⟩, h4⟩
      change op (pencilA S a₅ a + (μ : ℂ) • pencilB S a) _ = 0
      rw [pencil_factor hM _ (dg_mem _ _), ← hBo, h4]
      have : op (lM a (hParam' S M)) w = (-2 * μ : ℂ) • w := sub_eq_zero.1 h3
      rw [this]; module
  rw [e1, e2] at h
  exact Nat.add_right_cancel (h.trans (Nat.add_comm _ _))

end PForm

end ThreeSpin
