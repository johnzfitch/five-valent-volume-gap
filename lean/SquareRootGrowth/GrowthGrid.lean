/-
"Square-root growth on the half-step family", Section 2: the grid of the family in the coordinates `(i, l)`.
A source array is a function `w : ℕ → ℕ → ℝ`; the source of the paper with the indices `(i, l)` is `w (i + 1) (l + 1)`,
and `w` vanishes for `i = 0` and for `l = 0`. The output `(i, l)` uses the four corners of its unit cell.
-/
import SquareRootGrowth.GrowthCount
import UniformGap.Diagonal
import UniformGap.ReductionChain

namespace SquareRootGrowth

open Matrix Finset VolumeGap UniformGap

/-- The link `x_n` between `ℓ = n - 1` and `ℓ = n`. -/
noncomputable def lx (a n : ℕ) : ℝ := √(((a : ℝ) ^ 2 - n ^ 2) * n ^ 2 / (4 * n ^ 2 - 1))
/-- The link `y_t` between `k = t - 1` and `k = t`, with `b = a - 1/2`. -/
noncomputable def ly (a : ℕ) (t : ℝ) : ℝ := √(((a : ℝ) - 1 / 2) ^ 2 - t ^ 2) / 2
/-- `k` at the output `(i, l)`. -/
noncomputable def kk (K i l : ℕ) : ℝ := K - 1 / 2 + i - l

/-- `Z w` at the output `(i, l)`: a mixed difference with the links as coefficients. -/
noncomputable def cellZ (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  lx a (i + l + 1) * w (i + 1) (l + 1) + lx a (i + l) * w i l
    - ly a (kk K i l) * w i (l + 1) - ly a (kk K i l + 1) * w (i + 1) l

/-- The sources. -/
def nodes (K a : ℕ) : Finset (ℕ × ℕ) :=
  (range (a + 1) ×ˢ range (K + 1)).filter fun p =>
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ a ∧ K + p.1 + 1 ≤ a + p.2
/-- The outputs. -/
def cells (K a : ℕ) : Finset (ℕ × ℕ) :=
  (range (a + 1) ×ˢ range K).filter fun p => p.1 + p.2 + 1 ≤ a ∧ K + p.1 + 1 ≤ a + p.2

lemma mem_nodes {K a i l : ℕ} :
    (i, l) ∈ nodes K a ↔ 1 ≤ i ∧ 1 ≤ l ∧ l ≤ K ∧ i + l ≤ a ∧ K + i + 1 ≤ a + l := by
  simp only [nodes, mem_filter, mem_product, mem_range]; omega

lemma mem_cells {K a i l : ℕ} : (i, l) ∈ cells K a ↔ l < K ∧ i + l + 1 ≤ a ∧ K + i + 1 ≤ a + l := by
  simp only [cells, mem_filter, mem_product, mem_range]; omega

/-- `D²` at a source. -/
noncomputable def Dn (K i l : ℕ) : ℝ := dd (2 * i - 1) (2 * K - 2 * l) (2 * l - 1)
/-- `D²` at an output. -/
noncomputable def Dc (K i l : ℕ) : ℝ := dd (2 * i) (2 * K - 1 - 2 * l) (2 * l)

lemma Dn_pos (K i l : ℕ) : 0 < Dn K i l := dd_pos _ _ _
lemma Dc_pos (K i l : ℕ) : 0 < Dc K i l := dd_pos _ _ _

/-- The array vanishes off the sources. -/
def OnNodes (K a : ℕ) (w : ℕ → ℕ → ℝ) : Prop := ∀ i l, (i, l) ∉ nodes K a → w i l = 0

/-- `‖D⁻¹ w‖²`. -/
noncomputable def massN (K a : ℕ) (w : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ nodes K a, w p.1 p.2 ^ 2 / Dn K p.1 p.2
/-- `‖D Z w‖²`. -/
noncomputable def forceN (K a : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ cells K a, Dc K p.1 p.2 * cellZ K a w p.1 p.2 ^ 2

/-- The spins of the family. -/
def fam (K a : ℕ) : Spins := ⟨2 * K - 1, a - 2, a - 1, a - 1, a - 1⟩

/-- The site of a source. -/
def nsite (K : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (2 * K - 1 + 2 * p.1 - 2 * p.2, 2 * p.1 + 2 * p.2 - 2)
/-- The site of an output. -/
def csite (K : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (2 * K - 1 + 2 * p.1 - 2 * p.2, 2 * p.1 + 2 * p.2)

lemma col_false {S : ℕ} {p : ℤ × ℤ} : gridColour S p = false ↔ (p.1 + p.2 - S) / 2 % 2 ≠ 0 := by
  simp [gridColour]
lemma col_true {S : ℕ} {p : ℤ × ℤ} : gridColour S p = true ↔ (p.1 + p.2 - S) / 2 % 2 = 0 := by
  simp [gridColour]

lemma nsite_mem {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {p : ℕ × ℕ} :
    nsite K p ∈ (fam K a).src ↔ p ∈ nodes K a := by
  obtain ⟨i, l⟩ := p
  rw [mem_nodes]
  unfold Spins.src Spins.sites
  rw [mem_filter, mem_gridSite, col_false]
  simp only [fam, nsite]
  omega

lemma csite_mem {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {p : ℕ × ℕ} :
    csite K p ∈ (fam K a).tgt ↔ p ∈ cells K a := by
  obtain ⟨i, l⟩ := p
  rw [mem_cells]
  unfold Spins.tgt Spins.sites
  rw [mem_filter, mem_gridSite, col_true]
  simp only [fam, csite]
  omega

lemma nsite_inj {K : ℕ} {p q : ℕ × ℕ} (h : nsite K p = nsite K q) : p = q := by
  simp only [nsite, Prod.mk.injEq] at h; ext <;> omega
lemma csite_inj {K : ℕ} {p q : ℕ × ℕ} (h : csite K p = csite K q) : p = q := by
  simp only [csite, Prod.mk.injEq] at h; ext <;> omega

lemma nsite_surj {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {q : ℤ × ℤ} (hq : q ∈ (fam K a).src) :
    ∃ p ∈ nodes K a, nsite K p = q := by
  have h : ∃ p : ℕ × ℕ, nsite K p = q := by
    unfold Spins.src Spins.sites at hq
    rw [mem_filter, mem_gridSite, col_false] at hq
    simp only [fam] at hq
    refine ⟨(((q.1 + q.2 + 3 - 2 * K) / 4).toNat, ((q.2 - q.1 + 1 + 2 * K) / 4).toNat), ?_⟩
    ext <;> simp only [nsite] <;> omega
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, (nsite_mem hK ha).1 hq, rfl⟩

lemma csite_surj {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {q : ℤ × ℤ} (hq : q ∈ (fam K a).tgt) :
    ∃ p ∈ cells K a, csite K p = q := by
  have h : ∃ p : ℕ × ℕ, csite K p = q := by
    unfold Spins.tgt Spins.sites at hq
    rw [mem_filter, mem_gridSite, col_true] at hq
    simp only [fam] at hq
    refine ⟨(((q.1 + q.2 + 1 - 2 * K) / 4).toNat, ((q.2 - q.1 - 1 + 2 * K) / 4).toNat), ?_⟩
    ext <;> simp only [csite] <;> omega
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, (csite_mem hK ha).1 hq, rfl⟩

lemma sum_src {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (f : ℤ × ℤ → ℝ) :
    ∑ q ∈ (fam K a).src, f q = ∑ p ∈ nodes K a, f (nsite K p) :=
  (sum_bij (fun p _ => nsite K p) (fun _ hp => (nsite_mem hK ha).2 hp) (fun _ _ _ _ h => nsite_inj h)
    (fun q hq => by obtain ⟨p, hp, h⟩ := nsite_surj hK ha hq; exact ⟨p, hp, h⟩) fun _ _ => rfl).symm

lemma sum_tgt {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (f : ℤ × ℤ → ℝ) :
    ∑ q ∈ (fam K a).tgt, f q = ∑ p ∈ cells K a, f (csite K p) :=
  (sum_bij (fun p _ => csite K p) (fun _ hp => (csite_mem hK ha).2 hp) (fun _ _ _ _ h => csite_inj h)
    (fun q hq => by obtain ⟨p, hp, h⟩ := csite_surj hK ha hq; exact ⟨p, hp, h⟩) fun _ _ => rfl).symm

lemma Dsq_nsite {K a i l : ℕ} (h : (i, l) ∈ nodes K a) : (fam K a).Dsq (nsite K (i, l)) = Dn K i l := by
  rw [mem_nodes] at h
  refine Dsq_of_coords ?_ ?_ ?_ <;> simp only [fam, nsite] <;> omega

lemma Dsq_csite {K a i l : ℕ} (h : (i, l) ∈ cells K a) : (fam K a).Dsq (csite K (i, l)) = Dc K i l := by
  rw [mem_cells] at h
  refine Dsq_of_coords ?_ ?_ ?_ <;> simp only [fam, csite] <;> omega

/-! ### The links -/

lemma linkX_eq {K a : ℕ} (ha : 2 ≤ a) {p : ℤ × ℤ} (hp : 3 ≤ p.1) :
    (fam K a).linkX p = ly a (p.1 / 2) := by
  have h : (3 : ℝ) ≤ p.1 := by exact_mod_cast hp
  have e1 : ((a - 2 : ℕ) : ℝ) = a - 2 := by push_cast [ha]; ring
  have e2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by push_cast [show 1 ≤ a by omega]; ring
  have hA : (fam K a).a = a - 1 / 2 := by simp only [Spins.a, fam, e1, e2]; ring
  have hm : (fam K a).m = 1 / 2 := by
    simp only [Spins.m, fam, e1, e2]
    rw [show (a : ℝ) - 2 - (a - 1) = -1 by ring]; norm_num
  unfold Spins.linkX ly linkSq el
  rw [hA, hm]
  have h4 : (4 * ((p.1 : ℝ) / 2) ^ 2 - 1) ≠ 0 := by nlinarith
  rw [show (((a : ℝ) - 1 / 2) ^ 2 - (p.1 / 2 : ℝ) ^ 2) * ((p.1 / 2 : ℝ) ^ 2 - (1 / 2) ^ 2) /
      (4 * (p.1 / 2 : ℝ) ^ 2 - 1) = (((a : ℝ) - 1 / 2) ^ 2 - (p.1 / 2 : ℝ) ^ 2) / 2 ^ 2 by
    rw [div_eq_div_iff h4 (by norm_num)]; ring, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]

lemma linkY_eq {K a n : ℕ} (ha : 2 ≤ a) {p : ℤ × ℤ} (hp : p.2 = 2 * n) :
    (fam K a).linkY p = lx a n := by
  have e2 : ((a - 1 : ℕ) : ℝ) = a - 1 := by push_cast [show 1 ≤ a by omega]; ring
  have hA : (fam K a).b = a := by simp only [Spins.b, fam, e2]; ring
  have hm : (fam K a).n = 0 := by simp [Spins.n, fam]
  unfold Spins.linkY lx linkSq ek
  rw [hA, hm, hp]
  congr 1; push_cast; ring

/-- The function on the lattice of an array, with the alternating sign. -/
noncomputable def lift (K a : ℕ) (w : ℕ → ℕ → ℝ) (q : ℤ × ℤ) : ℝ :=
  ∑ p ∈ nodes K a, if nsite K p = q then (-1) ^ (p.1 + p.2) * w p.1 p.2 else 0

lemma lift_nsite {K a : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) (i l : ℕ) :
    lift K a w (nsite K (i, l)) = (-1) ^ (i + l) * w i l := by
  unfold lift
  by_cases h : (i, l) ∈ nodes K a
  · rw [sum_eq_single_of_mem _ h fun p _ hp => ite_eq_right fun e => hp (nsite_inj e)]
    simp
  · rw [hw i l h, mul_zero]
    exact sum_eq_zero fun p hp => ite_eq_right fun e => h (by rw [← nsite_inj e]; exact hp)

lemma lift_off {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {w : ℕ → ℕ → ℝ} {q : ℤ × ℤ} (hq : q ∉ (fam K a).src) :
    lift K a w q = 0 :=
  sum_eq_zero fun p hp => ite_eq_right fun e => hq (by rw [← e]; exact (nsite_mem hK ha).2 hp)

/-- `Z` on the lattice at an output is the mixed difference. -/
lemma Z_lift {K a : ℕ} (ha : 2 ≤ a) {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) {i l : ℕ}
    (h : (i, l) ∈ cells K a) :
    (fam K a).Z (lift K a w) (csite K (i, l)) = (-1) ^ (i + l) * cellZ K a w i l := by
  rw [mem_cells] at h
  unfold Spins.Z linkOp
  have e1 : ((csite K (i, l)).1 + 2, (csite K (i, l)).2) = nsite K (i + 1, l) := by
    ext <;> simp only [csite, nsite] <;> push_cast <;> ring
  have e2 : ((csite K (i, l)).1 - 2, (csite K (i, l)).2) = nsite K (i, l + 1) := by
    ext <;> simp only [csite, nsite] <;> push_cast <;> ring
  have e3 : ((csite K (i, l)).1, (csite K (i, l)).2 + 2) = nsite K (i + 1, l + 1) := by
    ext <;> simp only [csite, nsite] <;> push_cast <;> ring
  have e4 : ((csite K (i, l)).1, (csite K (i, l)).2 - 2) = nsite K (i, l) := by
    ext <;> simp only [csite, nsite]
  rw [e1, e2, e3, e4]
  simp only [lift_nsite hw]
  rw [linkX_eq ha (p := nsite K (i + 1, l)) (by simp only [nsite]; push_cast; omega),
    linkY_eq (n := i + l + 1) ha (p := nsite K (i + 1, l + 1)) (by simp only [nsite]; push_cast; ring),
    linkY_eq (n := i + l) ha (p := csite K (i, l)) (by simp only [csite]; push_cast; ring)]
  have f1 : (((nsite K (i + 1, l)).1 : ℤ) : ℝ) / 2 = kk K i l + 1 := by
    simp only [nsite, kk]; push_cast; ring
  have f2 : (fam K a).linkX (csite K (i, l)) * ((-1) ^ (i + (l + 1)) * w i (l + 1)) =
      ly a (kk K i l) * ((-1) ^ (i + (l + 1)) * w i (l + 1)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hw 0 (l + 1) (by rw [mem_nodes]; omega)]; ring
    · rw [linkX_eq ha (by simp only [csite]; omega)]
      congr 2; simp only [csite, kk]; push_cast; ring
  rw [f1, f2]
  unfold cellZ
  ring

/-! ### The matrix, for any five spins -/

section General

variable {c : Spins}

lemma sites_split (c : Spins) (f : ℤ × ℤ → ℝ) :
    ∑ q ∈ c.sites, f q = ∑ q ∈ c.src, f q + ∑ q ∈ c.tgt, f q := by
  rw [Spins.src, Spins.tgt, ← sum_filter_add_sum_filter_not c.sites (fun p => gridColour c.S p = false)]
  congr 2; ext p; simp

/-- `8T` on the vector `D⁻¹ f` is `2 D Z f`. -/
lemma two_mulVec {f : ℤ × ℤ → ℝ} (hf : ∀ q ∉ c.sites, f q = 0) (q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) :
    (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ fun r => f r / √(c.Dsq r)) q =
      2 * (√(c.Dsq q) * c.Z f q) := by
  unfold Spins.Z
  rw [← red_kernel_sum hf, mul_sum, mul_sum]
  refine Eq.trans ?_ (Finset.sum_coe_sort (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅)
    fun r => 2 * (√(c.Dsq q) * (linkKernel c.linkX c.linkY q r * f r)))
  refine sum_congr rfl fun r _ => ?_
  have e : gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ q r = 2 * gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅ q r := by
    simp only [gridMatrix, gridEntry, linkKernel]
    split_ifs <;> norm_num
  change gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ q r * (f r / √(c.Dsq r)) = _
  rw [e, gridMatrix_eq_DZD c 1 1 q r]
  have hr : 0 < √(c.Dsq r) := Real.sqrt_pos.2 (Dsq_pos r.2)
  simp only [abs_one, one_mul]
  field_simp

lemma vec_mass' {f : ℤ × ℤ → ℝ} (hf : ∀ q ∉ c.src, f q = 0) :
    (fun r : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ => f r / √(c.Dsq r)) ⬝ᵥ (fun r => f r / √(c.Dsq r)) =
      ∑ q ∈ c.src, f q ^ 2 / c.Dsq q := by
  have h1 : (fun r : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ => f r / √(c.Dsq r)) ⬝ᵥ (fun r => f r / √(c.Dsq r)) =
      ∑ q ∈ c.sites, f q ^ 2 / c.Dsq q := by
    change _ = ∑ q ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, _
    rw [← Finset.sum_coe_sort]
    refine sum_congr rfl fun q _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Dsq_pos q.2).le, sq]
  suffices h0 : ∑ q ∈ c.tgt, f q ^ 2 / c.Dsq q = 0 by rw [h1, sites_split, h0, add_zero]
  refine sum_eq_zero fun q hq => ?_
  rw [hf q fun h => ?_]; · simp
  have h1 := (mem_filter.1 h).2
  rw [(mem_filter.1 hq).2] at h1
  exact absurd h1 (by simp)

lemma vec_force' {f : ℤ × ℤ → ℝ} (hf : ∀ q ∉ c.src, f q = 0) :
    (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ fun r => f r / √(c.Dsq r)) ⬝ᵥ
        (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ fun r => f r / √(c.Dsq r)) =
      4 * ∑ q ∈ c.tgt, c.Dsq q * c.Z f q ^ 2 := by
  have h1 : (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ fun r => f r / √(c.Dsq r)) ⬝ᵥ
        (gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅ *ᵥ fun r => f r / √(c.Dsq r)) =
      ∑ q ∈ c.sites, 4 * (c.Dsq q * c.Z f q ^ 2) := by
    change _ = ∑ q ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, _
    rw [← Finset.sum_coe_sort]
    refine sum_congr rfl fun q _ => ?_
    rw [two_mulVec fun r hr => hf r fun h => hr (mem_filter.1 h).1]
    linear_combination 4 * c.Z f q ^ 2 * Real.mul_self_sqrt (Dsq_pos q.2).le
  suffices h0 : ∑ q ∈ c.src, c.Dsq q * c.Z f q ^ 2 = 0 by rw [h1, ← mul_sum, sites_split, h0, zero_add]
  refine sum_eq_zero fun q hq => ?_
  have hq2 := (mem_filter.1 hq).2
  have : ∀ r : ℤ × ℤ, ((r.1 = q.1 + 2 ∨ r.1 = q.1 - 2) ∧ r.2 = q.2 ∨
      r.1 = q.1 ∧ (r.2 = q.2 + 2 ∨ r.2 = q.2 - 2)) → f r = 0 := by
    intro r hr
    refine hf r fun h => ?_
    have h1 := (mem_filter.1 h).2
    have h3 := (mem_gridSite.1 (mem_filter.1 h).1).2.2.2.2.2
    have h4 := (mem_gridSite.1 (mem_filter.1 hq).1).2.2.2.2.2
    rw [col_false] at h1 hq2
    omega
  unfold Spins.Z linkOp
  rw [this (_, _) (by dsimp only; omega), this (_, _) (by dsimp only; omega),
    this (_, _) (by dsimp only; omega), this (_, _) (by dsimp only; omega)]
  ring

end General

/-! ### The matrix of the family -/

/-- The sites of the family. -/
abbrev Ix (K a : ℕ) := gridSite (2 * K - 1) (a - 2) (a - 1) (a - 1) (a - 1)

/-- The vector on the sites of an array. -/
noncomputable def vec (K a : ℕ) (w : ℕ → ℕ → ℝ) : Ix K a → ℝ :=
  fun q => lift K a w q / √((fam K a).Dsq q)

lemma sign_sq (n : ℕ) (x : ℝ) : ((-1) ^ n * x) ^ 2 = x ^ 2 := by
  rw [mul_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, one_mul]

lemma vec_mass {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) :
    vec K a w ⬝ᵥ vec K a w = massN K a w := by
  refine (vec_mass' (c := fam K a) fun q hq => lift_off hK ha hq).trans ?_
  rw [sum_src hK ha]
  refine sum_congr rfl fun p hp => ?_
  rw [lift_nsite hw, Dsq_nsite hp, sign_sq]

lemma vec_force {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) :
    (familyMatrix K a *ᵥ vec K a w) ⬝ᵥ (familyMatrix K a *ᵥ vec K a w) = 4 * forceN K a w := by
  refine (vec_force' (c := fam K a) fun q hq => lift_off hK ha hq).trans ?_
  rw [sum_tgt hK ha]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [Z_lift ha hw hp, Dsq_csite hp, sign_sq]

/-- The colour of the sources. -/
def fcol (K a : ℕ) : Ix K a → Bool :=
  fun q => gridColour (2 * K - 1) q

/-- Every vector on the sources comes from an array. -/
lemma vec_surj {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a)
    (x : Ix K a → ℝ) (hx : ∀ q, fcol K a q = true → x q = 0) :
    ∃ w, OnNodes K a w ∧ vec K a w = x ∧ ∀ p ∈ nodes K a, ∀ q : Ix K a, (q : ℤ × ℤ) = nsite K p →
      w p.1 p.2 = (-1) ^ (p.1 + p.2) * √(Dn K p.1 p.2) * x q := by
  classical
  let w : ℕ → ℕ → ℝ := fun i l =>
    if h : nsite K (i, l) ∈ (fam K a).src then
      (-1) ^ (i + l) * √(Dn K i l) * x ⟨nsite K (i, l), (mem_filter.1 h).1⟩ else 0
  have hw : OnNodes K a w := fun i l h => dite_eq_right (mt (nsite_mem hK ha).1 h)
  have hwp : ∀ p ∈ nodes K a, ∀ q : Ix K a, (q : ℤ × ℤ) = nsite K p →
      w p.1 p.2 = (-1) ^ (p.1 + p.2) * √(Dn K p.1 p.2) * x q := by
    intro p hp q hq
    have h := (nsite_mem hK ha).2 hp
    simp only [w, h, dite_true]
    congr 2; exact Subtype.ext hq.symm
  refine ⟨w, hw, ?_, hwp⟩
  funext q
  unfold vec
  by_cases hq : (q : ℤ × ℤ) ∈ (fam K a).src
  · obtain ⟨p, hp, e⟩ := nsite_surj hK ha hq
    have hD : 0 < √(Dn K p.1 p.2) := Real.sqrt_pos.2 (Dn_pos _ _ _)
    rw [← e, lift_nsite hw, Dsq_nsite hp, hwp p hp q e.symm, ← mul_assoc, ← mul_assoc, ← mul_pow]
    field_simp; norm_num
  · rw [lift_off hK ha hq, zero_div, hx]
    by_contra h
    exact hq (mem_filter.2 ⟨q.2, Bool.eq_false_iff.2 h⟩)

lemma vec_src {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (w : ℕ → ℕ → ℝ)
    (q : Ix K a) (hq : fcol K a q = true) : vec K a w q = 0 := by
  unfold vec
  rw [lift_off hK ha fun h => ?_, zero_div]
  have h1 : gridColour (2 * K - 1) q = false := (mem_filter.1 h).2
  unfold fcol at hq
  rw [hq] at h1
  exact absurd h1 (by simp)

lemma fcol_link (K a : ℕ) (p q : Ix K a)
    (h : fcol K a p = fcol K a q) : familyMatrix K a p q = 0 := gridMatrix_eq_zero_of_colour p q h

lemma vec_sum (K a : ℕ) {n : ℕ} (c : Fin n → ℝ) (W : Fin n → ℕ → ℕ → ℝ) :
    ∑ m, c m • vec K a (W m) = vec K a fun i l => ∑ m, c m * W m i l := by
  funext q
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, vec, lift]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · exact sum_congr rfl fun m _ => by ring
  · simp

/-! ### The three reductions -/

/-- **Reduction for the gap.** -/
theorem gap_of_arrays {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ w, OnNodes K a w → g ^ 2 * massN K a w ≤ 4 * forceN K a w) : GapAtLeast (familyMatrix K a) g := by
  refine gap_of_class gridMatrix_isHermitian (col := fcol K a) (fcol_link K a) (fun x hx => ?_) hg
  obtain ⟨w, hw, rfl, -⟩ := vec_surj hK ha x hx
  rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, vec_mass hK ha hw]
  exact (h w hw).trans (vec_force hK ha hw).symm.le

/-- **Reduction for the count.** `P` is a set of evaluation points. -/
theorem count_of_arrays {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {C : ℝ} (P : Finset (ℕ × ℕ))
    (h : ∀ w, OnNodes K a w → (∀ p ∈ P, w p.1 p.2 = 0) → 0 < massN K a w →
      C ^ 2 * massN K a w < 4 * forceN K a w) : levelCount (familyMatrix K a) C ≤ P.card := by
  classical
  let e := P.equivFin
  let L : (Ix K a → ℝ) →ₗ[ℝ] (Fin P.card → ℝ) := LinearMap.pi fun j =>
    if hj : nsite K (e.symm j) ∈ gridSite (2 * K - 1) (a - 2) (a - 1) (a - 1) (a - 1) then LinearMap.proj (⟨nsite K (e.symm j), hj⟩ : Ix K a) else 0
  refine levelCount_le (fcol_link K a) L fun x hx hx0 hL => ?_
  obtain ⟨w, hw, rfl, hwx⟩ := vec_surj hK ha x hx
  rw [vec_mass hK ha hw, vec_force hK ha hw]
  refine h w hw (fun p hp => ?_) ?_
  · by_cases hpn : p ∈ nodes K a
    · have hs : nsite K p ∈ gridSite (2 * K - 1) (a - 2) (a - 1) (a - 1) (a - 1) := (mem_filter.1 ((nsite_mem hK ha).2 hpn)).1
      rw [hwx p hpn ⟨nsite K p, hs⟩ rfl]
      have := congrFun hL (e ⟨p, hp⟩)
      simp only [L, LinearMap.pi_apply, Equiv.symm_apply_apply, hs, dite_true, LinearMap.proj_apply,
        Pi.zero_apply] at this
      rw [this, mul_zero]
    · exact hw p.1 p.2 hpn
  · rw [← vec_mass hK ha hw]; exact dotProduct_self_pos hx0

lemma lx_pos {a n : ℕ} (h1 : 1 ≤ n) (h2 : n < a) : 0 < lx a n := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) < a := by exact_mod_cast h2
  exact Real.sqrt_pos.2 (div_pos (mul_pos (by nlinarith) (by positivity)) (by nlinarith))

/-- The rows form a triangular minor: `Z` is injective on the arrays. -/
lemma cellZ_injective {K a : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w)
    (h : ∀ p ∈ cells K a, cellZ K a w p.1 p.2 = 0) : ∀ n i l, i + l = n → w i l = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i l hn
  by_cases hp : (i, l) ∈ nodes K a
  swap
  · exact hw i l hp
  rw [mem_nodes] at hp
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have h1 := h (i, l) (mem_cells.2 (by omega))
  simp only [cellZ] at h1
  rw [ih (i + l) (by omega) i l rfl, ih (i + (l + 1)) (by omega) i (l + 1) rfl,
    ih (i + 1 + l) (by omega) (i + 1) l rfl] at h1
  simp only [mul_zero, add_zero, sub_zero, mul_eq_zero] at h1
  exact h1.resolve_left (lx_pos (by omega) (by omega)).ne'

/-- **Reduction for the levels.** -/
theorem levels_of_arrays {K a n : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {C : ℝ} (hC : 0 ≤ C) (W : Fin n → ℕ → ℕ → ℝ)
    (hW : ∀ m, OnNodes K a (W m))
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → 0 < massN K a (fun i l => ∑ m, c m * W m i l) ∧
      4 * forceN K a (fun i l => ∑ m, c m * W m i l) ≤ C ^ 2 * massN K a (fun i l => ∑ m, c m * W m i l)) :
    n ≤ levelCount (familyMatrix K a) C := by
  refine le_levelCount gridMatrix_isHermitian (fcol_link K a) (fun x hx h0 => ?_) hC
    (fun m => vec K a (W m)) (fun m => vec_src hK ha (W m)) fun c hc => ?_
  · obtain ⟨w, hw, rfl, -⟩ := vec_surj hK ha x hx
    have h1 := vec_force hK ha hw
    have h2 : familyMatrix K a *ᵥ vec K a w = 0 := h0
    rw [h2, zero_dotProduct] at h1
    have h3 : ∀ p ∈ cells K a, cellZ K a w p.1 p.2 = 0 := fun p hp => by
      have := (sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (Dc_pos K p.1 p.2).le (sq_nonneg _)).1
        (show forceN K a w = 0 by linarith) p hp
      simpa [(Dc_pos K p.1 p.2).ne'] using this
    funext q
    simp only [vec, lift, Pi.zero_apply]
    rw [sum_eq_zero, zero_div]
    intro p _
    rw [cellZ_injective hw h3 _ p.1 p.2 rfl]; simp
  · have hw : OnNodes K a fun i l => ∑ m, c m * W m i l := fun i l hp =>
      sum_eq_zero fun m _ => by rw [hW m i l hp, mul_zero]
    obtain ⟨h1, h2⟩ := h c hc
    rw [vec_sum]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [← vec_mass hK ha hw, h0, zero_dotProduct] at h1; exact lt_irrefl _ h1
    · rw [vec_mass hK ha hw]
      exact (vec_force hK ha hw).le.trans h2

end SquareRootGrowth
