/-
Helper for `FreeRow`: the sites of a pairing in the indices of the two chains, and the marching
uniqueness (used for Lemma 3.2 and for the matching (18) of Section 4).
-/
import UniformGap.Defs
import UniformGap.FreeRowMarch

namespace UniformGap

open VolumeGap Finset FreeRowAux

namespace Spins

variable (c : Spins)

/-- The number of sites of the first and of the second chain. -/
def rowN₁ : ℕ := min c.a₂ c.a₃ + 1
/-- The number of sites of the second chain. -/
def rowN₂ : ℕ := min c.a₄ c.a₅ + 1

/-- The site with the indices `i`, `j` in the two chains. -/
def rowPt (i j : ℕ) : ℤ × ℤ := (|(c.a₂ : ℤ) - c.a₃| + 2 * i, |(c.a₄ : ℤ) - c.a₅| + 2 * j)

lemma row_m_nonneg : 0 ≤ c.m := by unfold m; positivity
lemma row_n_nonneg : 0 ≤ c.n := by unfold n; positivity

private lemma add_min_abs (x y : ℕ) :
    ((x : ℝ) + y) / 2 + 1 = |(x : ℝ) - y| / 2 + (min x y + 1 : ℕ) := by
  rcases le_total x y with h | h
  · have h' : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [min_eq_left h, abs_of_nonpos (by linarith)]; push_cast; ring
  · have h' : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [min_eq_right h, abs_of_nonneg (by linarith)]; push_cast; ring

lemma row_a_eq : c.a = c.m + c.rowN₁ := add_min_abs _ _
lemma row_b_eq : c.b = c.n + c.rowN₂ := add_min_abs _ _

lemma row_linkX_pt (i : ℕ) (y : ℤ) : c.linkX ((|(c.a₂ : ℤ) - c.a₃| + 2 * i), y) = starkLink c.rowN₁ c.m i := by
  unfold linkX starkLink linkSq starkSq el
  have : (((|(c.a₂ : ℤ) - c.a₃| + 2 * i : ℤ)) : ℝ) / 2 = c.m + i := by
    unfold m; push_cast; ring
  simp only [this, row_a_eq]

lemma row_linkY_pt (j : ℕ) (x : ℤ) : c.linkY (x, (|(c.a₄ : ℤ) - c.a₅| + 2 * j)) = starkLink c.rowN₂ c.n j := by
  unfold linkY starkLink linkSq starkSq ek
  have : (((|(c.a₄ : ℤ) - c.a₅| + 2 * j : ℤ)) : ℝ) / 2 = c.n + j := by
    unfold n; push_cast; ring
  simp only [this, row_b_eq]

lemma row_starkLink_zero (N : ℕ) (m : ℝ) : starkLink N m 0 = 0 := by
  unfold starkLink; rw [Nat.cast_zero, add_zero, starkSq_self, Real.sqrt_zero]

/-- `Z` in the indices of the chains. -/
lemma row_Z_pt (v : ℤ × ℤ → ℝ) (i j : ℕ) :
    c.Z v (c.rowPt i j) = chainOp (starkLink c.rowN₁ c.m) (fun i => v (c.rowPt i j)) i +
      chainOp (starkLink c.rowN₂ c.n) (fun j => v (c.rowPt i j)) j := by
  have h : ∀ t : ℤ, ∀ i : ℕ, t + 2 * (i : ℤ) + 2 = t + 2 * (i + 1 : ℕ) := fun t i => by
    push_cast; ring
  have hx : c.linkX (c.rowPt i j) * v ((c.rowPt i j).1 - 2, (c.rowPt i j).2) =
      if i = 0 then 0 else starkLink c.rowN₁ c.m i * v (c.rowPt (i - 1) j) := by
    unfold rowPt; rw [row_linkX_pt]
    rcases i with _ | i
    · rw [row_starkLink_zero]; simp
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      congr 3; push_cast; ring
  have hy : c.linkY (c.rowPt i j) * v ((c.rowPt i j).1, (c.rowPt i j).2 - 2) =
      if j = 0 then 0 else starkLink c.rowN₂ c.n j * v (c.rowPt i (j - 1)) := by
    unfold rowPt; rw [row_linkY_pt]
    rcases j with _ | j
    · rw [row_starkLink_zero]; simp
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      congr 3; push_cast; ring
  have hx' : c.linkX ((c.rowPt i j).1 + 2, (c.rowPt i j).2) * v ((c.rowPt i j).1 + 2, (c.rowPt i j).2) =
      starkLink c.rowN₁ c.m (i + 1) * v (c.rowPt (i + 1) j) := by
    unfold rowPt; simp only; rw [h, row_linkX_pt]
  have hy' : c.linkY ((c.rowPt i j).1, (c.rowPt i j).2 + 2) * v ((c.rowPt i j).1, (c.rowPt i j).2 + 2) =
      starkLink c.rowN₂ c.n (j + 1) * v (c.rowPt i (j + 1)) := by
    unfold rowPt; simp only; rw [h, row_linkY_pt]
  unfold Z linkOp chainOp
  rw [hx, hy, hx', hy']; ring

lemma row_mem_sites {p : ℤ × ℤ} : p ∈ c.sites ↔
    ((c.a₂ : ℤ) - c.a₃ ≤ p.1 ∧ (c.a₃ : ℤ) - c.a₂ ≤ p.1 ∧ p.1 ≤ c.a₂ + c.a₃ ∧
      (p.1 - c.a₂ - c.a₃) % 2 = 0) ∧
    ((c.a₄ : ℤ) - c.a₅ ≤ p.2 ∧ (c.a₅ : ℤ) - c.a₄ ≤ p.2 ∧ p.2 ≤ c.a₄ + c.a₅ ∧
      (p.2 - c.a₄ - c.a₅) % 2 = 0) ∧
    p.1 - p.2 ≤ c.S ∧ p.2 - p.1 ≤ c.S ∧ (c.S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - c.S) % 2 = 0 :=
  mem_gridSite

lemma row_sites_eq_pt {p : ℤ × ℤ} (hp : p ∈ c.sites) : ∃ i < c.rowN₁, ∃ j < c.rowN₂, p = c.rowPt i j := by
  rw [row_mem_sites] at hp
  have hA := abs_cases ((c.a₂ : ℤ) - c.a₃)
  have hB := abs_cases ((c.a₄ : ℤ) - c.a₅)
  unfold rowN₁ rowN₂ rowPt
  refine ⟨((p.1 - |(c.a₂ : ℤ) - c.a₃|) / 2).toNat, by omega,
    ((p.2 - |(c.a₄ : ℤ) - c.a₅|) / 2).toNat, by omega, Prod.ext ?_ ?_⟩ <;> simp only <;> omega

lemma row_pt_injective {i j i' j' : ℕ} (h : c.rowPt i j = c.rowPt i' j') : i = i' ∧ j = j' := by
  unfold rowPt at h; rw [Prod.mk.injEq] at h; constructor <;> omega

lemma row_mem_src {p : ℤ × ℤ} : p ∈ c.src ↔ p ∈ c.sites ∧ (p.1 + p.2 - c.S) / 2 % 2 = 1 := by
  unfold src gridColour; rw [mem_filter]
  refine and_congr_right fun _ => ?_
  simp

lemma row_mem_tgt {p : ℤ × ℤ} : p ∈ c.tgt ↔ p ∈ c.sites ∧ (p.1 + p.2 - c.S) / 2 % 2 = 0 := by
  unfold tgt gridColour; rw [mem_filter]
  refine and_congr_right fun _ => ?_
  simp

lemma row_sum_sites_eq {g : ℤ × ℤ → ℝ} (hg : ∀ p ∉ c.sites, g p = 0) :
    ∑ p ∈ c.sites, g p = ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, g (c.rowPt i j) := by
  rw [← sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ => c.rowPt x.1 x.2) (range c.rowN₁ ×ˢ range c.rowN₂ : Finset _) :=
    fun x _ y _ h => Prod.ext (c.row_pt_injective h).1 (c.row_pt_injective h).2
  rw [← sum_image (f := g) hinj]
  refine sum_subset (fun p hp => ?_) fun p _ hp => hg p hp
  obtain ⟨i, hi, j, hj, rfl⟩ := c.row_sites_eq_pt hp
  exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, rfl⟩

lemma row_sum_sites_le {g : ℤ × ℤ → ℝ} (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ c.sites, g p ≤ ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, g (c.rowPt i j) := by
  classical
  calc _ = ∑ p ∈ c.sites, (if p ∈ c.sites then g p else 0) :=
        sum_congr rfl fun p hp => (ite_eq_left hp).symm
    _ = ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, (if c.rowPt i j ∈ c.sites then g (c.rowPt i j) else 0) :=
        c.row_sum_sites_eq fun p hp => ite_eq_right hp
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => by split_ifs <;> simp [hg]

end Spins

variable {c : Spins}

/-- **The march determines a source vector from its first row**: if the equations hold at the
outputs with `z ≤ t`, `d ≤ J - 1`, the vector vanishes at `z ≤ t + 1`. -/
theorem FreeRowAux.march_unique (h2 : (c.a₂ + c.a₃) % 2 = 0) {ψ : ℤ × ℤ → ℝ}
    (hψ : ∀ p ∉ c.src, ψ p = 0) (t : ℝ)
    (hker : ∀ q ∈ c.tgt, ez q ≤ t → ed q ≤ c.J - 1 → c.Z ψ q = 0)
    (h0 : ∀ p ∈ c.src, el p = c.m → ψ p = 0) : ∀ p, ez p ≤ t + 1 → ψ p = 0 := by
  have key : ∀ i : ℕ, ∀ j : ℕ, ez (c.rowPt i j) ≤ t + 1 → ψ (c.rowPt i j) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro j hz
    by_cases hp : c.rowPt i j ∈ c.src
    swap
    · exact hψ _ hp
    rcases i with _ | i
    · refine h0 _ hp ?_
      unfold Spins.rowPt el Spins.m; push_cast; ring
    have hz' : ez (c.rowPt i j) ≤ t := by
      unfold ez el Spins.rowPt at hz ⊢; push_cast at hz ⊢; linarith
    have hq : c.rowPt i j ∈ c.tgt := by
      rw [Spins.row_mem_src, Spins.row_mem_sites] at hp
      rw [Spins.row_mem_tgt, Spins.row_mem_sites]
      unfold Spins.rowPt at *
      push_cast at *
      have hA := abs_cases ((c.a₂ : ℤ) - c.a₃)
      have hB := abs_cases ((c.a₄ : ℤ) - c.a₅)
      omega
    have hd : ed (c.rowPt i j) ≤ c.J - 1 := by
      have h : (c.rowPt i j).1 - (c.rowPt i j).2 + 2 ≤ c.S := by
        rw [Spins.row_mem_src, Spins.row_mem_sites] at hp
        unfold Spins.rowPt at *
        push_cast at *
        have hA := abs_cases ((c.a₂ : ℤ) - c.a₃)
        have hB := abs_cases ((c.a₄ : ℤ) - c.a₅)
        omega
      have h' : ((c.rowPt i j).1 : ℝ) - (c.rowPt i j).2 + 2 ≤ c.S := by exact_mod_cast h
      unfold ed el ek Spins.J; linarith
    have hle : ∀ i' j', i' ≤ i → ψ (c.rowPt i' j') = 0 := fun i' j' hi => by
      refine ih i' (by omega) j' ?_
      have : (i' : ℝ) ≤ i := by exact_mod_cast hi
      unfold ez el Spins.rowPt at hz ⊢; push_cast at hz ⊢; linarith
    have e := hker _ hq hz' hd
    rw [Spins.row_Z_pt] at e
    unfold chainOp at e
    beta_reduce at e
    rw [hle i (j + 1) le_rfl, hle i (j - 1) le_rfl, hle (i - 1) j (by omega)] at e
    simp only [mul_zero, ite_self, zero_add, add_zero, mul_eq_zero] at e
    refine e.resolve_left (starkLink_ne_zero c.row_m_nonneg _ (by omega) ?_)
    rw [Spins.row_mem_src, Spins.row_mem_sites] at hp
    unfold Spins.rowPt at hp
    unfold Spins.rowN₁
    push_cast at hp
    have hA := abs_cases ((c.a₂ : ℤ) - c.a₃)
    have hB := abs_cases ((c.a₄ : ℤ) - c.a₅)
    omega
  intro p hz
  by_cases hp : p ∈ c.src
  · obtain ⟨i, -, j, -, rfl⟩ := c.row_sites_eq_pt (c.row_mem_src.1 hp).1
    exact key i j hz
  · exact hψ p hp

end UniformGap
