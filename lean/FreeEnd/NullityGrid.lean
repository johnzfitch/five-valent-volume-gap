/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the source nullity of a grid in three cases: `m` for the pairing
of the free first row, zero for two residues, zero for `m = 0` (`HalfStrip/Kernel.lean`).
-/
import HalfStrip.Kernel
import UniformGap.FreeRow
import UniformGap.ReductionDirect

namespace FreeEnd.Nullity

open Finset HalfStrip VolumeGap Matrix UniformGap SquareRootGrowth.Diam

variable (c : Spins)

/-- The kernel on the sources of a grid. -/
noncomputable abbrev gridKer (S o₂ o₃ o₄ o₅ : ℕ) := srcKer (gridMatrix 2 2 S o₂ o₃ o₄ o₅) (Op.siteCol S o₂ o₃ o₄ o₅)

/-- The array `√D² x` on the lattice. -/
noncomputable def toArr : (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun x p := if h : p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ then √(c.Dsq p) * x ⟨p, h⟩ else 0
  map_add' x y := by funext p; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

variable {c}

theorem toArr_coe (x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) (p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) :
    toArr c x p = √(c.Dsq p) * x p := by simp [toArr]

theorem toArr_off (x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) {p : ℤ × ℤ} (hp : p ∉ c.sites) : toArr c x p = 0 := by
  have h : p ∉ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ := hp
  simp [toArr, h]

theorem sqrt_pos (p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) : 0 < √(c.Dsq p) := Real.sqrt_pos.2 (Dsq_pos p.2)

theorem mulVec_eq (x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) (p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) :
    (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ x) p = 2 * √(c.Dsq p) * c.Z (toArr c x) p := by
  have h1 : c.Z (toArr c x) p = ∑ q ∈ c.sites, linkKernel c.linkX c.linkY p q * toArr c x q :=
    (red_kernel_sum (fun q hq => toArr_off x hq) p).symm
  rw [h1, mul_sum]
  change _ = ∑ q ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, _
  rw [← Finset.sum_coe_sort]
  refine sum_congr rfl fun q _ => ?_
  change gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ p q * x q = _
  rw [gridMatrix_eq_DZD, toArr_coe]
  have h2 : linkKernel (fun r => |(2 : ℝ)| * c.linkX r) (fun r => |(2 : ℝ)| * c.linkY r) p q = 2 * linkKernel c.linkX c.linkY p q := by
    rw [abs_two]; unfold linkKernel; split_ifs <;> ring
  rw [h2]; ring

theorem siteCol_iff (p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) : Op.siteCol c.S c.a₂ c.a₃ c.a₄ c.a₅ p = true ↔ (p : ℤ × ℤ) ∉ c.src := by
  have h : (p : ℤ × ℤ) ∈ c.sites := p.2
  rw [c.row_mem_src]
  simp [Op.siteCol, isSource, h]

/-- The kernel in the units of `Z`. -/
theorem mem_gridKer {x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ} : x ∈ gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅ ↔
    (∀ p ∉ c.src, toArr c x p = 0) ∧ ∀ q ∈ c.tgt, c.Z (toArr c x) q = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun q hq => ?_⟩
    · by_cases hs : p ∈ c.sites
      · rw [toArr_coe x ⟨p, hs⟩, h1 ⟨p, hs⟩ ((siteCol_iff ⟨p, hs⟩).2 hp), mul_zero]
      · exact toArr_off x hs
    · have hs := (c.row_mem_tgt.1 hq).1
      have h3 := congrFun h2 ⟨q, hs⟩
      rw [mulVec_eq] at h3
      exact (mul_eq_zero.1 h3).resolve_left (mul_pos two_pos (sqrt_pos ⟨q, hs⟩)).ne'
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, Op.siteCol c.S c.a₂ c.a₃ c.a₄ c.a₅ i = true → x i = 0 := fun i hi => by
      have h4 := h1 i ((siteCol_iff i).1 hi)
      rw [toArr_coe] at h4
      exact (mul_eq_zero.1 h4).resolve_left (sqrt_pos i).ne'
    refine ⟨h3, funext fun i => ?_⟩
    by_cases hi : (i : ℤ × ℤ) ∈ c.src
    · refine sum_eq_zero fun j _ => ?_
      change gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ i j * x j = 0
      by_cases hj : (j : ℤ × ℤ) ∈ c.src
      · rw [Op.grid_colour i j, zero_mul]
        have h4 : ¬ Op.siteCol c.S c.a₂ c.a₃ c.a₄ c.a₅ i = true := fun h => (siteCol_iff i).1 h hi
        have h5 : ¬ Op.siteCol c.S c.a₂ c.a₃ c.a₄ c.a₅ j = true := fun h => (siteCol_iff j).1 h hj
        rw [Bool.eq_false_of_not_eq_true h4, Bool.eq_false_of_not_eq_true h5]
      · rw [h3 j ((siteCol_iff j).2 hj), mul_zero]
    · have hs : (i : ℤ × ℤ) ∈ c.sites := i.2
      have : (i : ℤ × ℤ) ∈ c.tgt := c.row_mem_tgt.2 ⟨hs, by
        have h5 : ¬ _ := fun h => hi (c.row_mem_src.2 ⟨hs, h⟩)
        omega⟩
      rw [mulVec_eq, h2 _ this, mul_zero]; rfl

theorem toArr_injective {x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ} (h : toArr c x = 0) : x = 0 := by
  funext p
  have h1 := toArr_coe x p
  rw [h] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (sqrt_pos p).ne'

/-- Two residues: the two chains have no common node, so the sources have no kernel. -/
theorem gridKer_mixed (hS2 : Even c.S) (h2 : Even (c.a₂ + c.a₃)) (h4 : Even (c.a₄ + c.a₅)) (h24 : (c.a₂ + c.a₄) % 2 = 1) :
    Module.finrank ℝ (gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅) = 0 := by
  have : gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 := (mem_gridKer.1 hx).1
    have h3 := red_mixed hS2 h2 h4 h24 h1
    have h5 : ∑ q ∈ c.sites, c.Z (toArr c x) q ^ 2 = 0 := sum_eq_zero fun q hq => by
      have h6 := congrFun hx.2 ⟨q, hq⟩
      rw [mulVec_eq] at h6
      rw [(mul_eq_zero.1 h6).resolve_left (mul_pos two_pos (sqrt_pos ⟨q, hq⟩)).ne']; ring
    rw [h5] at h3
    have h7 := (sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (toArr c x p)).1 (le_antisymm h3 (sum_nonneg fun p _ => sq_nonneg _))
    refine toArr_injective (funext fun p => ?_)
    by_cases hp : p ∈ c.sites
    · exact pow_eq_zero_iff two_ne_zero |>.1 (h7 p hp)
    · exact toArr_off x hp
  rw [this, finrank_bot]

/-- The sources of the first row. -/
def rowSrc (c : Spins) (m i : ℕ) : ℤ × ℤ := (2 * m, (c.S : ℤ) - 2 * m + 2 + 4 * i)

/-- The free first row: the kernel has the dimension `m`. -/
theorem gridKer_pairing (hc : c.Pairing) {m : ℕ} (hm : (c.a₃ : ℤ) - c.a₂ = 2 * m)
    (hl : 2 * (m : ℤ) + |(c.a₄ : ℤ) - c.a₅| ≤ c.S) (hh : (c.S : ℤ) + 2 * m ≤ c.a₄ + c.a₅) (hpar : (c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅) % 2 = 0) :
    Module.finrank ℝ (gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅) = m := by
  have hB := abs_cases ((c.a₄ : ℤ) - c.a₅)
  have hm' : c.m = m := by
    have h1 : (c.a₃ : ℝ) - c.a₂ = 2 * m := by exact_mod_cast hm
    unfold Spins.m
    rw [abs_sub_comm, h1, abs_of_nonneg (by positivity)]; ring
  have hel : ∀ p : ℤ × ℤ, el p = c.m ↔ p.1 = 2 * m := fun p => by
    rw [hm', el, div_eq_iff two_ne_zero, mul_comm]; exact_mod_cast Iff.rfl
  have hsrc : ∀ i < m, rowSrc c m i ∈ c.src := fun i hi => by
    rw [c.row_mem_src, c.row_mem_sites]; unfold rowSrc; dsimp only
    omega
  have hrow : ∀ p ∈ c.src, el p = c.m → ∃ i < m, p = rowSrc c m i := fun p hp he => by
    rw [hel] at he
    rw [c.row_mem_src, c.row_mem_sites] at hp
    refine ⟨((p.2 - c.S + 2 * m - 2) / 4).toNat, by omega, Prod.ext he ?_⟩
    unfold rowSrc; dsimp only; omega
  let f : gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅ →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => toArr c x (rowSrc c m i)
      map_add' := fun x y => by funext i; simp
      map_smul' := fun r x => by funext i; simp }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨h1, h2⟩ := mem_gridKer.1 x.2
      refine Subtype.ext (toArr_injective (free_row_unique hc h1 h2 fun p hp he => ?_))
      obtain ⟨i, hi, rfl⟩ := hrow p hp he
      exact congrFun hx ⟨i, hi⟩
    · intro g
      obtain ⟨ψ, h1, h2, h3⟩ := free_row_exists hc fun p => if h : ((p.2 - c.S + 2 * m - 2) / 4).toNat < m then g ⟨_, h⟩ else 0
      let x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ := fun p => ψ p / √(c.Dsq p)
      have hx : toArr c x = ψ := funext fun p => by
        by_cases hp : p ∈ c.sites
        · rw [toArr_coe x ⟨p, hp⟩]; exact mul_div_cancel₀ _ (sqrt_pos ⟨p, hp⟩).ne'
        · rw [toArr_off x hp, h1 p fun h => hp (c.row_mem_src.1 h).1]
      refine ⟨⟨x, mem_gridKer.2 (by rw [hx]; exact ⟨h1, h2⟩)⟩, funext fun i => ?_⟩
      change toArr c x (rowSrc c m i) = _
      rw [hx, h3 _ (hsrc i i.2) ((hel _).2 rfl)]
      have h4 : (((rowSrc c m i).2 - c.S + 2 * m - 2) / 4).toNat = i := by unfold rowSrc; dsimp only; omega
      simp only [h4, i.2, dite_true]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end FreeEnd.Nullity
