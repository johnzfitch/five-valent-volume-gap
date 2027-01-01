/-
"Four Outer Spins at Fixed Differences", Section 2: the samples `ξ = D⁻¹ u`, `u_{il} = 2 F(s_i, t_l)`, and the operator `A_a` on them. At an
output it is the signed sum of the four links times the values of `F` at the four corners of the cell.
-/
import HalfStrip.SamplingStep
import UniformGap.Diagonal

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth.Trial VolumeGap UniformGap

/-- The five spins. -/
def sp (S o₂ o₃ o₄ o₅ : ℕ) : Spins := ⟨S, o₂, o₃, o₄, o₅⟩

/-- The value of `F` at a corner of the mesh. -/
noncomputable def cv (F : ℝ × ℝ → ℝ) (S i l : ℕ) : ℝ := F (rs (kk S) i, mt (mm S) l)

/-- The samples. -/
noncomputable def xi (F : ℝ × ℝ → ℝ) (c : Spins) (p : ℤ × ℤ) : ℝ :=
  2 * cv F c.S (rowIndex c.S p + 1) (colIndex c.S p + 1) / √(c.Dsq p)

/-- The source that is sampled at the corner `(i, l)`. -/
def csrc (S i l : ℕ) : ℤ × ℤ := (2 * i + 2 * l - 2, S + 2 * i - 2 * l)

/-- The signed sum of the four links at an output. -/
noncomputable def zc (F : ℝ × ℝ → ℝ) (c : Spins) (i l : ℕ) : ℝ :=
  √(linkSq c.a c.m ((i : ℝ) + l + 1)) * cv F c.S (i + 1) (l + 1) + √(linkSq c.a c.m ((i : ℝ) + l)) * cv F c.S i l
    - √(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l)) * cv F c.S i (l + 1)
    - √(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l + 1)) * cv F c.S (i + 1) l

variable {F : ℝ × ℝ → ℝ} {c : Spins}

lemma csrc_mem {i l : ℕ} (h : csrc c.S i l ∈ c.sites) : isSource c.S (csrc c.S i l) = true ∧
    xi F c (csrc c.S i l) = 2 * cv F c.S i l / √(c.Dsq (csrc c.S i l)) := by
  have h' := mem_gridSite.1 h
  simp only [csrc] at h'
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have e : csrc c.S (i + 1) (l + 1) = sit c.S 1 i l := by
    unfold csrc sit; ext <;> dsimp only <;> push_cast <;> ring
  obtain ⟨h1, h2, h3⟩ := sit_index (S := c.S) (i := i) (l := l) (le_refl 1)
  rw [e]
  refine ⟨by rw [h3]; rfl, ?_⟩
  unfold xi; rw [h1, h2]

lemma sign_kernel (x y : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) :
    (if p.2 = q.2 then (1 : ℝ) else -1) * linkKernel x y p q = linkKernel x (fun p => -y p) p q := by
  unfold linkKernel
  split_ifs <;> first | omega | ring

/-- The operator `A_a` at an output is the sum over the four neighbours. -/
lemma finiteOp_nbr (ξ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : finiteOp c.S c.a₂ c.a₃ c.a₄ c.a₅ ξ p =
    linkOp (fun p => |(2 : ℝ)| * gridX c.S c.a₂ c.a₃ p) (fun p => -(|(2 : ℝ)| * gridD c.S c.a₄ c.a₅ p))
      (fun q => if q ∈ c.sites ∧ isSource c.S q = true then ξ q else 0) p / (2 * c.a) := by
  classical
  set v : ℤ × ℤ → ℝ := fun q => if q ∈ c.sites ∧ isSource c.S q = true then ξ q else 0 with hv
  set A : Finset (ℤ × ℤ) := c.sites ∪ {(p.1 + 2, p.2), (p.1 - 2, p.2), (p.1, p.2 + 2), (p.1, p.2 - 2)} with hA
  have hout : ∀ q, q ∉ A → linkKernel (fun p => |(2 : ℝ)| * gridX c.S c.a₂ c.a₃ p)
      (fun p => -(|(2 : ℝ)| * gridD c.S c.a₄ c.a₅ p)) p q = 0 := by
    intro q hq
    simp only [hA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff] at hq
    unfold linkKernel
    split_ifs <;> first | rfl | omega
  rw [← sum_linkKernel_mul hout v, Finset.sum_div]
  unfold finiteOp
  refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.filter (fun q => isSource c.S q = true) c.sites) (s₂ := A) ?_ ?_ ?_)
  · exact fun q hq => Finset.mem_union_left _ (Finset.mem_filter.1 hq).1
  · intro q hq
    have h : ¬ (q ∈ c.sites ∧ isSource c.S q = true) := fun h => (Finset.mem_sdiff.1 hq).2 (Finset.mem_filter.2 h)
    simp only [hv, ite_eq_right h, mul_zero, zero_div]
  · intro q hq
    have h : q ∈ c.sites ∧ isSource c.S q = true := Finset.mem_filter.1 hq
    simp only [hv, ite_eq_left h]
    rw [← sign_kernel]
    unfold gridEntry Spins.a pairSum
    ring

/-- The operator `A_a` on the samples. The hypothesis says that the corners that carry a nonzero value of `F` have their source in the grid. -/
lemma finiteOp_xi {i l : ℕ} (hp : sit c.S 0 i l ∈ c.sites)
    (h : ∀ i' l', i ≤ i' → i' ≤ i + 1 → l ≤ l' → l' ≤ l + 1 → cv F c.S i' l' ≠ 0 → csrc c.S i' l' ∈ c.sites) :
    finiteOp c.S c.a₂ c.a₃ c.a₄ c.a₅ (xi F c) (sit c.S 0 i l) = 2 * √(c.Dsq (sit c.S 0 i l)) * zc F c i l / c.a := by
  rw [finiteOp_nbr]
  set p := sit c.S 0 i l with hpdef
  have e1 : (p.1 + 2, p.2) = csrc c.S (i + 1) (l + 1) := by
    simp only [hpdef, sit, csrc]; ext <;> dsimp only <;> push_cast <;> ring
  have e2 : (p.1 - 2, p.2) = csrc c.S i l := by
    simp only [hpdef, sit, csrc]; ext <;> dsimp only; ring
  have e3 : (p.1, p.2 + 2) = csrc c.S (i + 1) l := by
    simp only [hpdef, sit, csrc]; ext <;> dsimp only <;> push_cast <;> ring
  have e4 : (p.1, p.2 - 2) = csrc c.S i (l + 1) := by
    simp only [hpdef, sit, csrc]; ext <;> dsimp only <;> push_cast <;> ring
  -- one link times one sample
  have key : ∀ i' l' : ℕ, i ≤ i' → i' ≤ i + 1 → l ≤ l' → l' ≤ l + 1 → ∀ g x : ℝ,
      (csrc c.S i' l' ∈ c.sites → g = √(c.Dsq p) * x * √(c.Dsq (csrc c.S i' l'))) →
      g * (if csrc c.S i' l' ∈ c.sites ∧ isSource c.S (csrc c.S i' l') = true then xi F c (csrc c.S i' l') else 0) =
        √(c.Dsq p) * (x * (2 * cv F c.S i' l')) := by
    intro i' l' h1 h2 h3 h4 g x hg
    by_cases hq : csrc c.S i' l' ∈ c.sites
    · obtain ⟨a1, a2⟩ := csrc_mem (F := F) hq
      have hD := Real.sqrt_pos.2 (Dsq_pos hq)
      rw [ite_eq_left ⟨hq, a1⟩, a2, hg hq]
      field_simp
    · rw [ite_eq_right fun h' => hq h'.1]
      by_cases h0 : cv F c.S i' l' = 0
      · rw [h0]; ring
      · exact absurd (h i' l' h1 h2 h3 h4 h0) hq
  have p1 : (p.1 : ℝ) = 2 * i + 2 * l := by simp only [hpdef, sit]; push_cast; ring
  have p2 : (p.2 : ℝ) = c.S + 2 * i - 2 * l := by simp only [hpdef, sit]; push_cast; ring
  have k1 := key (i + 1) (l + 1) (by omega) le_rfl (by omega) le_rfl (gridX c.S c.a₂ c.a₃ (p.1 + 2, p.2))
    (√(linkSq c.a c.m ((i : ℝ) + l + 1))) (fun hq => by
      rw [← e1] at hq ⊢
      rw [gridX_eq_DZD hq hp rfl rfl]
      unfold Spins.linkX el; dsimp only; push_cast
      rw [p1, show (2 * (i : ℝ) + 2 * l + 2) / 2 = i + l + 1 by ring]; ring)
  have k2 := key i l le_rfl (by omega) le_rfl (by omega) (gridX c.S c.a₂ c.a₃ p)
    (√(linkSq c.a c.m ((i : ℝ) + l))) (fun hq => by
      rw [← e2] at hq ⊢
      rw [gridX_eq_DZD hp hq (by dsimp only; ring) rfl]
      unfold Spins.linkX el
      rw [p1, show (2 * (i : ℝ) + 2 * l) / 2 = i + l by ring])
  have k3 := key (i + 1) l (by omega) le_rfl le_rfl (by omega) (gridD c.S c.a₄ c.a₅ (p.1, p.2 + 2))
    (√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l + 1))) (fun hq => by
      rw [← e3] at hq ⊢
      rw [gridD_eq_DZD hq hp rfl rfl]
      unfold Spins.linkY ek; dsimp only; push_cast
      rw [p2, show ((c.S : ℝ) + 2 * i - 2 * l + 2) / 2 = c.S / 2 + i - l + 1 by ring]; ring)
  have k4 := key i (l + 1) le_rfl (by omega) (by omega) le_rfl (gridD c.S c.a₄ c.a₅ p)
    (√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l))) (fun hq => by
      rw [← e4] at hq ⊢
      rw [gridD_eq_DZD hp hq rfl (by dsimp only; ring)]
      unfold Spins.linkY ek
      rw [p2, show ((c.S : ℝ) + 2 * i - 2 * l) / 2 = c.S / 2 + i - l by ring])
  unfold linkOp
  rw [e1, e2, e3, e4]
  rw [e1] at k1; rw [e3] at k3
  have ha : c.a ≠ 0 := by unfold Spins.a; positivity
  rw [abs_two, div_eq_div_iff (by positivity) ha]
  unfold zc
  linear_combination (2 * c.a) * k1 + (2 * c.a) * k2 - (2 * c.a) * k3 - (2 * c.a) * k4

end HalfStrip.Sampling
