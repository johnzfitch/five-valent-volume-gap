/-
"Square-root growth for four outer spins of bounded diameter", Section 1: the grid in the coordinates `(i, l)`, for
any five spins whose last two outer spins have an integral sum. A source array is a function `w : ℕ → ℕ → ℝ`; the
source `(i, l)` of the array has `u - J = 2 i - 1` and `J - d = 2 l - 1`, the output `(i, l)` has `u - J = 2 i` and
`J - d = 2 l` and uses the four corners of its unit cell.
-/
import SquareRootGrowth.DiamCount
import SquareRootGrowth.GrowthGrid

namespace SquareRootGrowth.Diam

open Matrix Finset VolumeGap UniformGap

/-- The pair `(a₄, a₅)` has an integral sum, so `k` is an integer; the total is integral. -/
structure Fit (c : Spins) : Prop where
  pos : 1 ≤ c.S
  k_even : (c.a₄ + c.a₅) % 2 = 0
  l_mod : (c.S + c.a₂ + c.a₃) % 2 = 0

/-- The link of the pair `(a₄, a₅)`. -/
noncomputable def xk (c : Spins) (t : ℝ) : ℝ := √(linkSq c.b c.n t)
/-- The link of the pair `(a₂, a₃)`. -/
noncomputable def yl (c : Spins) (t : ℝ) : ℝ := √(linkSq c.a c.m t)
/-- `ℓ` at the output `(i, l)`. -/
noncomputable def ll (S i l : ℕ) : ℝ := (S : ℝ) / 2 + i - l

/-- `Z w` at the output `(i, l)`. -/
noncomputable def czZ (c : Spins) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  xk c ((i : ℝ) + l + 1) * w (i + 1) (l + 1) + xk c ((i : ℝ) + l) * w i l
    - yl c (ll c.S i l) * w i (l + 1) - yl c (ll c.S i l + 1) * w (i + 1) l

/-- The site of a source. -/
def nst (S : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (S + 2 * p.1 - 2 * p.2, 2 * p.1 + 2 * p.2 - 2)
/-- The site of an output. -/
def cst (S : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (S + 2 * p.1 - 2 * p.2, 2 * p.1 + 2 * p.2)

/-- A range that contains all indices. -/
def box (c : Spins) : Finset (ℕ × ℕ) :=
  range (c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅ + 2) ×ˢ range (c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅ + 2)

/-- The sources. -/
def nds (c : Spins) : Finset (ℕ × ℕ) := (box c).filter fun p => nst c.S p ∈ c.src
/-- The outputs. -/
def cls (c : Spins) : Finset (ℕ × ℕ) := (box c).filter fun p => cst c.S p ∈ c.tgt

variable {c : Spins}

lemma nst_mem (hc : Fit c) {i l : ℕ} : nst c.S (i, l) ∈ c.src ↔
    1 ≤ i ∧ 1 ≤ l ∧ 2 * l ≤ c.S + 1 ∧ (c.a₂ : ℤ) - c.a₃ ≤ c.S + 2 * i - 2 * l ∧ (c.a₃ : ℤ) - c.a₂ ≤ c.S + 2 * i - 2 * l ∧
      (c.S : ℤ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ ∧ (c.a₄ : ℤ) - c.a₅ ≤ 2 * i + 2 * l - 2 ∧
      (c.a₅ : ℤ) - c.a₄ ≤ 2 * i + 2 * l - 2 ∧ (2 : ℤ) * i + 2 * l - 2 ≤ c.a₄ + c.a₅ := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold Spins.src Spins.sites
  rw [mem_filter, mem_gridSite, col_false]
  simp only [nst]
  constructor
  · rintro ⟨h, h'⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h; refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

lemma cst_mem (hc : Fit c) {i l : ℕ} : cst c.S (i, l) ∈ c.tgt ↔
    2 * l ≤ c.S ∧ (c.a₂ : ℤ) - c.a₃ ≤ c.S + 2 * i - 2 * l ∧ (c.a₃ : ℤ) - c.a₂ ≤ c.S + 2 * i - 2 * l ∧
      (c.S : ℤ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ ∧ (c.a₄ : ℤ) - c.a₅ ≤ 2 * i + 2 * l ∧
      (c.a₅ : ℤ) - c.a₄ ≤ 2 * i + 2 * l ∧ (2 : ℤ) * i + 2 * l ≤ c.a₄ + c.a₅ := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold Spins.tgt Spins.sites
  rw [mem_filter, mem_gridSite, col_true]
  simp only [cst]
  constructor
  · rintro ⟨h, h'⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h; refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

lemma mem_nds (hc : Fit c) {i l : ℕ} : (i, l) ∈ nds c ↔
    1 ≤ i ∧ 1 ≤ l ∧ 2 * l ≤ c.S + 1 ∧ (c.a₂ : ℤ) - c.a₃ ≤ c.S + 2 * i - 2 * l ∧ (c.a₃ : ℤ) - c.a₂ ≤ c.S + 2 * i - 2 * l ∧
      (c.S : ℤ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ ∧ (c.a₄ : ℤ) - c.a₅ ≤ 2 * i + 2 * l - 2 ∧
      (c.a₅ : ℤ) - c.a₄ ≤ 2 * i + 2 * l - 2 ∧ (2 : ℤ) * i + 2 * l - 2 ≤ c.a₄ + c.a₅ := by
  unfold nds
  rw [mem_filter, nst_mem hc, box, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨?_, ?_⟩, h⟩ <;> dsimp only <;> omega

lemma mem_cls (hc : Fit c) {i l : ℕ} : (i, l) ∈ cls c ↔
    2 * l ≤ c.S ∧ (c.a₂ : ℤ) - c.a₃ ≤ c.S + 2 * i - 2 * l ∧ (c.a₃ : ℤ) - c.a₂ ≤ c.S + 2 * i - 2 * l ∧
      (c.S : ℤ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ ∧ (c.a₄ : ℤ) - c.a₅ ≤ 2 * i + 2 * l ∧
      (c.a₅ : ℤ) - c.a₄ ≤ 2 * i + 2 * l ∧ (2 : ℤ) * i + 2 * l ≤ c.a₄ + c.a₅ := by
  unfold cls
  rw [mem_filter, cst_mem hc, box, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨?_, ?_⟩, h⟩ <;> dsimp only <;> omega

lemma nds_src {p : ℕ × ℕ} (h : p ∈ nds c) : nst c.S p ∈ c.src := (mem_filter.1 h).2
lemma src_nds (hc : Fit c) {p : ℕ × ℕ} (h : nst c.S p ∈ c.src) : p ∈ nds c :=
  (mem_nds hc).2 ((nst_mem hc).1 h)

lemma nst_inj {S : ℕ} {p q : ℕ × ℕ} (h : nst S p = nst S q) : p = q := by
  simp only [nst, Prod.mk.injEq] at h; ext <;> omega
lemma cst_inj {S : ℕ} {p q : ℕ × ℕ} (h : cst S p = cst S q) : p = q := by
  simp only [cst, Prod.mk.injEq] at h; ext <;> omega

lemma nst_surj (hc : Fit c) {q : ℤ × ℤ} (hq : q ∈ c.src) : ∃ p ∈ nds c, nst c.S p = q := by
  have h : ∃ p : ℕ × ℕ, nst c.S p = q := by
    obtain ⟨h1, h2, h3⟩ := hc
    unfold Spins.src Spins.sites at hq
    rw [mem_filter, mem_gridSite, col_false] at hq
    refine ⟨(((q.1 + q.2 + 2 - c.S) / 4).toNat, ((q.2 - q.1 + 2 + c.S) / 4).toNat), ?_⟩
    ext <;> simp only [nst] <;> omega
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, src_nds hc hq, rfl⟩

lemma cst_surj (hc : Fit c) {q : ℤ × ℤ} (hq : q ∈ c.tgt) : ∃ p ∈ cls c, cst c.S p = q := by
  have h : ∃ p : ℕ × ℕ, cst c.S p = q := by
    obtain ⟨h1, h2, h3⟩ := hc
    unfold Spins.tgt Spins.sites at hq
    rw [mem_filter, mem_gridSite, col_true] at hq
    refine ⟨(((q.1 + q.2 - c.S) / 4).toNat, ((q.2 - q.1 + c.S) / 4).toNat), ?_⟩
    ext <;> simp only [cst] <;> omega
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, (mem_cls hc).2 ((cst_mem hc).1 hq), rfl⟩

lemma sum_srcs (hc : Fit c) (f : ℤ × ℤ → ℝ) : ∑ q ∈ c.src, f q = ∑ p ∈ nds c, f (nst c.S p) :=
  (sum_bij (fun p _ => nst c.S p) (fun _ hp => nds_src hp) (fun _ _ _ _ h => nst_inj h)
    (fun q hq => by obtain ⟨p, hp, h⟩ := nst_surj hc hq; exact ⟨p, hp, h⟩) fun _ _ => rfl).symm

lemma sum_tgts (hc : Fit c) (f : ℤ × ℤ → ℝ) : ∑ q ∈ c.tgt, f q = ∑ p ∈ cls c, f (cst c.S p) :=
  (sum_bij (fun p _ => cst c.S p) (fun _ hp => (mem_filter.1 hp).2) (fun _ _ _ _ h => cst_inj h)
    (fun q hq => by obtain ⟨p, hp, h⟩ := cst_surj hc hq; exact ⟨p, hp, h⟩) fun _ _ => rfl).symm

/-- `D²` at a source. -/
noncomputable def Ds (S i l : ℕ) : ℝ := dd (2 * i - 1) (S + 1 - 2 * l) (2 * l - 1)
/-- `D²` at an output. -/
noncomputable def Do (S i l : ℕ) : ℝ := dd (2 * i) (S - 2 * l) (2 * l)

lemma Ds_pos (S i l : ℕ) : 0 < Ds S i l := dd_pos _ _ _
lemma Do_pos (S i l : ℕ) : 0 < Do S i l := dd_pos _ _ _

lemma Dsq_nst (hc : Fit c) {i l : ℕ} (h : (i, l) ∈ nds c) : c.Dsq (nst c.S (i, l)) = Ds c.S i l := by
  rw [mem_nds hc] at h
  refine Dsq_of_coords ?_ ?_ ?_ <;> (try simp only [nst]) <;> omega

lemma Dsq_cst (hc : Fit c) {i l : ℕ} (h : (i, l) ∈ cls c) : c.Dsq (cst c.S (i, l)) = Do c.S i l := by
  rw [mem_cls hc] at h
  refine Dsq_of_coords ?_ ?_ ?_ <;> (try simp only [cst]) <;> omega

/-! ### Arrays -/

/-- The array vanishes off the sources. -/
def OnNds (c : Spins) (w : ℕ → ℕ → ℝ) : Prop := ∀ i l, (i, l) ∉ nds c → w i l = 0

/-- `‖D⁻¹ w‖²`. -/
noncomputable def massD (c : Spins) (w : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ nds c, w p.1 p.2 ^ 2 / Ds c.S p.1 p.2
/-- `‖D Z w‖²`. -/
noncomputable def forceD (c : Spins) (w : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ cls c, Do c.S p.1 p.2 * czZ c w p.1 p.2 ^ 2

/-- The function on the lattice of an array, with the alternating sign. -/
noncomputable def lft (c : Spins) (w : ℕ → ℕ → ℝ) (q : ℤ × ℤ) : ℝ :=
  ∑ p ∈ nds c, if nst c.S p = q then (-1) ^ (p.1 + p.2) * w p.1 p.2 else 0

lemma lft_nst {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (i l : ℕ) :
    lft c w (nst c.S (i, l)) = (-1) ^ (i + l) * w i l := by
  unfold lft
  by_cases h : (i, l) ∈ nds c
  · rw [sum_eq_single_of_mem _ h fun p _ hp => ite_eq_right fun e => hp (nst_inj e)]
    simp
  · rw [hw i l h, mul_zero]
    exact sum_eq_zero fun p hp => ite_eq_right fun e => h (by rw [← nst_inj e]; exact hp)

lemma lft_off {w : ℕ → ℕ → ℝ} {q : ℤ × ℤ} (hq : q ∉ c.src) : lft c w q = 0 :=
  sum_eq_zero fun p hp => ite_eq_right fun e => hq (by rw [← e]; exact nds_src hp)

/-- `Z` on the lattice at an output is the mixed difference. -/
lemma Z_lft {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (i l : ℕ) :
    c.Z (lft c w) (cst c.S (i, l)) = (-1) ^ (i + l) * czZ c w i l := by
  unfold Spins.Z linkOp
  have e1 : ((cst c.S (i, l)).1 + 2, (cst c.S (i, l)).2) = nst c.S (i + 1, l) := by
    ext <;> simp only [cst, nst] <;> push_cast <;> ring
  have e2 : ((cst c.S (i, l)).1 - 2, (cst c.S (i, l)).2) = nst c.S (i, l + 1) := by
    ext <;> simp only [cst, nst] <;> push_cast <;> ring
  have e3 : ((cst c.S (i, l)).1, (cst c.S (i, l)).2 + 2) = nst c.S (i + 1, l + 1) := by
    ext <;> simp only [cst, nst] <;> push_cast <;> ring
  have e4 : ((cst c.S (i, l)).1, (cst c.S (i, l)).2 - 2) = nst c.S (i, l) := by
    ext <;> simp only [cst, nst]
  rw [e1, e2, e3, e4]
  simp only [lft_nst hw]
  have f1 : c.linkX (nst c.S (i + 1, l)) = yl c (ll c.S i l + 1) := by
    unfold Spins.linkX yl ll el; congr 2; simp only [nst]; push_cast; ring
  have f2 : c.linkX (cst c.S (i, l)) = yl c (ll c.S i l) := by
    unfold Spins.linkX yl ll el; congr 2; simp only [cst]; push_cast; ring
  have f3 : c.linkY (nst c.S (i + 1, l + 1)) = xk c ((i : ℝ) + l + 1) := by
    unfold Spins.linkY xk ek; congr 2; simp only [nst]; push_cast; ring
  have f4 : c.linkY (cst c.S (i, l)) = xk c ((i : ℝ) + l) := by
    unfold Spins.linkY xk ek; congr 2; simp only [cst]; push_cast; ring
  rw [f1, f2, f3, f4]
  unfold czZ
  ring

/-- `8T` of the five spins. -/
noncomputable def mtx (c : Spins) := gridMatrix 2 2 c.S c.a₂ c.a₃ c.a₄ c.a₅

/-- The vector on the sites of an array. -/
noncomputable def vct (c : Spins) (w : ℕ → ℕ → ℝ) : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ :=
  fun q => lft c w q / √(c.Dsq q)

lemma vct_mass (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) : vct c w ⬝ᵥ vct c w = massD c w := by
  refine (vec_mass' (c := c) fun q hq => lft_off hq).trans ?_
  rw [sum_srcs hc]
  refine sum_congr rfl fun p hp => ?_
  rw [lft_nst hw, Dsq_nst hc hp, sign_sq]

lemma vct_force (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) :
    (mtx c *ᵥ vct c w) ⬝ᵥ (mtx c *ᵥ vct c w) = 4 * forceD c w := by
  refine (vec_force' (c := c) fun q hq => lft_off hq).trans ?_
  rw [sum_tgts hc]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [Z_lft hw, Dsq_cst hc hp, sign_sq]

/-- The colour of the sources. -/
def dcol (c : Spins) : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → Bool := fun q => gridColour c.S q

/-- Every vector on the sources comes from an array. -/
lemma vct_surj (hc : Fit c) (x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) (hx : ∀ q, dcol c q = true → x q = 0) :
    ∃ w, OnNds c w ∧ vct c w = x ∧ ∀ p ∈ nds c, ∀ q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅,
      (q : ℤ × ℤ) = nst c.S p → w p.1 p.2 = (-1) ^ (p.1 + p.2) * √(Ds c.S p.1 p.2) * x q := by
  classical
  let w : ℕ → ℕ → ℝ := fun i l =>
    if h : nst c.S (i, l) ∈ c.src then
      (-1) ^ (i + l) * √(Ds c.S i l) * x ⟨nst c.S (i, l), (mem_filter.1 h).1⟩ else 0
  have hw : OnNds c w := fun i l h => dite_eq_right (mt (src_nds hc) h)
  have hwp : ∀ p ∈ nds c, ∀ q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, (q : ℤ × ℤ) = nst c.S p →
      w p.1 p.2 = (-1) ^ (p.1 + p.2) * √(Ds c.S p.1 p.2) * x q := by
    intro p hp q hq
    have h := nds_src hp
    simp only [w, h, dite_true]
    congr 2; exact Subtype.ext hq.symm
  refine ⟨w, hw, ?_, hwp⟩
  funext q
  unfold vct
  by_cases hq : (q : ℤ × ℤ) ∈ c.src
  · obtain ⟨p, hp, e⟩ := nst_surj hc hq
    have hD : 0 < √(Ds c.S p.1 p.2) := Real.sqrt_pos.2 (Ds_pos _ _ _)
    rw [← e, lft_nst hw, Dsq_nst hc hp, hwp p hp q e.symm, ← mul_assoc, ← mul_assoc, ← mul_pow]
    field_simp; norm_num
  · rw [lft_off hq, zero_div, hx]
    by_contra h
    exact hq (mem_filter.2 ⟨q.2, Bool.eq_false_iff.2 h⟩)

lemma vct_src (w : ℕ → ℕ → ℝ) (q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) (hq : dcol c q = true) : vct c w q = 0 := by
  unfold vct
  rw [lft_off fun h => ?_, zero_div]
  have h1 : gridColour c.S q = false := (mem_filter.1 h).2
  unfold dcol at hq
  rw [hq] at h1
  exact absurd h1 (by simp)

lemma dcol_link (p q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) (h : dcol c p = dcol c q) : mtx c p q = 0 :=
  gridMatrix_eq_zero_of_colour p q h

lemma vct_sum {n : ℕ} (r : Fin n → ℝ) (W : Fin n → ℕ → ℕ → ℝ) :
    ∑ m, r m • vct c (W m) = vct c fun i l => ∑ m, r m * W m i l := by
  funext q
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, vct, lft]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  split_ifs
  · exact sum_congr rfl fun m _ => by ring
  · simp

end SquareRootGrowth.Diam
