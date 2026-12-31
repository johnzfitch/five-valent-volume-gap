/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.3: the transfer spread over `L` layers, and
its feasibility.
-/
import LowerDegrees.FirstCut
import LowerDegrees.FirstOutside
import LowerDegrees.SimCoef

namespace LowerDegrees

open Finset ThreeSpin SharpSlope

/-- `C_h = - ∑_{h < u ≤ H} b_u`. -/
noncomputable def fsC (b m a r h : ℕ) : ℝ := -∑ u ∈ Ioc h (r / 2), transfer b m a r m u

/-- The multiples of the null vectors. -/
noncomputable def fsA (b m a r L : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | i + 1, l => fsC b m a r (i + l) * fcΦ L ((i + l : ℕ) + 1) (l + 1)

/-- The spread array. -/
noncomputable def fsx (b m a r L i l : ℕ) : ℝ := (if l = 0 then transfer b m a r m i else 0) +
  (simP b m i * fsA b m a r L i l - linkV (rayZ a) b m a (r - i - 2 * l) * fsA b m a r L (i + 1) l +
    if 1 ≤ l then simP b m (i + 1) * fsA b m a r L (i + 2) (l - 1) -
      linkV (rayZ a) b m a (r - i - 2 * l + 1) * fsA b m a r L (i + 1) (l - 1) else 0)

section
variable {b m a r L : ℕ}

theorem fsA_succ (i l : ℕ) :
    fsA b m a r L (i + 1) l = fsC b m a r (i + l) * fcΦ L ((i + l : ℕ) + 1) (l + 1) := rfl

theorem fsC_zero {h : ℕ} (hh : r / 2 ≤ h) : fsC b m a r h = 0 := by
  unfold fsC; rw [Ioc_eq_empty (by omega), sum_empty, neg_zero]

theorem fsC_step {h : ℕ} (hh : h + 1 ≤ r / 2) : fsC b m a r (h + 1) - fsC b m a r h = transfer b m a r m (h + 1) := by
  unfold fsC
  rw [← insert_Ioc_add_one_left_eq_Ioc (a := h) (b := r / 2) (by omega), sum_insert (by simp)]
  ring

theorem fsA_layers (hL : 1 ≤ L) (i : ℕ) {l : ℕ} (hl : L ≤ l + 1) : fsA b m a r L i l = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have L0 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [fsA_succ, fcΦ_layers L0 (by positivity) (by exact_mod_cast hl), mul_zero]

theorem fsA_cone (hL : 1 ≤ L) {i l : ℕ} (hl : i ≤ 3 * l + 3) : fsA b m a r L (i + 1) l = 0 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [fsA_succ, fcΦ_cone L0 (by positivity) (by exact_mod_cast (by omega : i + l + 1 ≤ 4 * (l + 1))), mul_zero]

theorem fsA_end (hL : 1 ≤ L) {i l : ℕ} (h : r ≤ i + 2 * l) : fsA b m a r L (i + 1) l = 0 := by
  rcases Nat.lt_or_ge (3 * l + 3) i with h1 | h1
  · rw [fsA_succ, fsC_zero (by omega), zero_mul]
  · exact fsA_cone hL h1

theorem fsx_layers (hL : 1 ≤ L) (i : ℕ) {l : ℕ} (hl : L ≤ l) : fsx b m a r L i l = 0 := by
  unfold fsx
  rw [fsA_layers hL i (by omega), fsA_layers hL (i + 1) (by omega), fsA_layers hL (i + 2) (by omega : L ≤ l - 1 + 1),
    fsA_layers hL (i + 1) (by omega : L ≤ l - 1 + 1), ite_eq_right (by omega)]
  split_ifs <;> ring

/-- The array solves the problem with `L` layers. -/
theorem fsx_feasible (hab : a + 2 ≤ b) (hpar : a % 2 = b % 2) (hr : r ≤ a) (hL : 1 ≤ L) :
    LayerFeasible b m a r L (fsx b m a r L) := by
  intro y hy
  rw [first_feasible (m := m) hab hpar hr hL y hy]
  have R0 : (((b : ℝ) + m + 1) / 2) ≠ 0 := by positivity
  have hnull := sim_null (r := r) (M := r + 1 + L) (by omega) ((y : ℝ) / (((b : ℝ) + m + 1) / 2)) (simP b m)
    (linkV (rayZ a) b m a) (fun i => orthoOP (nodes b) (rayW b m) i y) (fun i => orthoOP (nodes a) (rayZ a) i y)
    (fsA b m a r L) (fun i hi => ?_) (fun i hi => ?_) (fun l => rfl) (fun i l h => fsA_end hL h)
  · rw [sum_comm] at hnull
    have e : ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
        (fsx b m a r L i l - if l = 0 then transfer b m a r m i else 0) *
          (orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y) = 0 := by
      refine Eq.trans ?_ hnull
      have e1 : ∀ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
          (fsx b m a r L i l - if l = 0 then transfer b m a r m i else 0) *
            (orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y) =
          ∑ i ∈ range (r + 1 + L), if i + 2 * l ≤ r then
            (fsx b m a r L i l - if l = 0 then transfer b m a r m i else 0) *
              (orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y) else 0 := by
        intro l hl
        have := (mem_filter.1 hl).2
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp only [mem_filter, mem_range]; omega
      rw [sum_congr rfl e1]
      have sub : (range L).filter (fun l => 2 * l ≤ r) ⊆ range (r + 1 + L) := fun l hl => by
        have := mem_range.1 (mem_filter.1 hl).1; exact mem_range.2 (by omega)
      rw [sum_subset sub]
      · refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
        congr 1
        unfold fsx; ring
      · intro l _ hl
        refine sum_eq_zero fun i _ => ?_
        by_cases h : i + 2 * l ≤ r
        · have : L ≤ l := by
            by_contra h2; exact hl (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
          rw [fsx_layers hL i this, ite_eq_right (by omega : ¬ l = 0)]; simp
        · exact ite_eq_right h
    have e3 := congrArg (√((b : ℝ) + 1) * ·) e
    simp only [mul_zero] at e3
    rw [mul_sum] at e3
    symm
    rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans ?_ e3
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · have := sim_rec (evenW_rayW b m) (j := i) (by rw [card_nodes]; omega) y
    rw [div_mul_eq_mul_div, this, add_div]
    congr 1
    · unfold simP; rw [Nat.add_sub_cancel]; ring
    · split_ifs
      · unfold simP; ring
      · simp
  · have := sim_rec (fst_evenW_rayZ a) (j := i) (by rw [card_nodes]; omega) y
    rw [div_mul_eq_mul_div, this, add_div]
    congr 1
    · unfold linkV; rw [Nat.add_sub_cancel]; ring
    · split_ifs
      · unfold linkV; ring
      · simp

/-- Outside the main region only the transfer itself remains. -/
theorem fsx_rest (hL : 1 ≤ L) {i l : ℕ} (h : i + l < 4 * l ∨ i + l = 0 ∨ r / 2 < i + l) :
    fsx b m a r L i l = if l = 0 then transfer b m a r m i else 0 := by
  have z1 : fsA b m a r L i l = 0 := by
    cases i with
    | zero => rfl
    | succ i =>
      rcases h with h | h | h
      · exact fsA_cone hL (by omega)
      · omega
      · rw [fsA_succ, fsC_zero (by omega), zero_mul]
  have z2 : fsA b m a r L (i + 1) l = 0 := by
    rcases h with h | h | h
    · exact fsA_cone hL (by omega)
    · exact fsA_cone hL (by omega)
    · rw [fsA_succ, fsC_zero (by omega), zero_mul]
  unfold fsx
  rw [z1, z2]
  split_ifs with h1 h2 h2
  · omega
  · ring
  · have z3 : fsA b m a r L (i + 2) (l - 1) = 0 := by
      rcases h with h | h | h
      · exact fsA_cone hL (by omega)
      · omega
      · rw [fsA_succ, fsC_zero (by omega), zero_mul]
    have z4 : fsA b m a r L (i + 1) (l - 1) = 0 := by
      rcases h with h | h | h
      · exact fsA_cone hL (by omega)
      · omega
      · rw [fsA_succ, fsC_zero (by omega), zero_mul]
    rw [z3, z4]; ring
  · ring

/-- The main region: the frozen part and the errors of the links. Here `h + 1 = i + l`. -/
theorem fsx_main {i l h : ℕ} (hi : 1 ≤ i) (hh : h + 1 = i + l) (hH : h + 1 ≤ r / 2) :
    fsx b m a r L i l = (fsC b m a r (h + 1) * fcρ L ((h : ℝ) + 1 + 1) l - fsC b m a r h * fcρ L ((h : ℝ) + 1) l) +
      ((simP b m i - 1) * (fsC b m a r h * fcΦ L ((h : ℝ) + 1) (l + 1)) -
        (linkV (rayZ a) b m a (r - i - 2 * l) - 1) * (fsC b m a r (h + 1) * fcΦ L ((h : ℝ) + 1 + 1) (l + 1)) +
        if 1 ≤ l then (simP b m (i + 1) - 1) * (fsC b m a r (h + 1) * fcΦ L ((h : ℝ) + 1 + 1) l) -
          (linkV (rayZ a) b m a (r - i - 2 * l + 1) - 1) * (fsC b m a r h * fcΦ L ((h : ℝ) + 1) l) else 0) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have e1 : fsA b m a r L (i + 1) l = fsC b m a r h * fcΦ L ((h : ℝ) + 1) (l + 1) := by
    rw [fsA_succ, show i + l = h by omega]
  have e2 : fsA b m a r L (i + 1 + 1) l = fsC b m a r (h + 1) * fcΦ L ((h : ℝ) + 1 + 1) (l + 1) := by
    rw [fsA_succ, show i + 1 + l = h + 1 by omega]; push_cast; rfl
  have st := fsC_step (b := b) (m := m) (a := a) hH
  unfold fsx fcρ
  rw [e1, e2]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), show i + 1 = h + 1 by omega, ← st]
    simp only [Nat.cast_zero, fcΦ_zero]
    ring
  · have e3 : fsA b m a r L (i + 1 + 2) (l - 1) = fsC b m a r (h + 1) * fcΦ L ((h : ℝ) + 1 + 1) l := by
      rw [fsA_succ, show i + 1 + 1 + (l - 1) = h + 1 by omega, Nat.cast_sub hl]; push_cast; rw [sub_add_cancel]
    have e4 : fsA b m a r L (i + 1 + 1) (l - 1) = fsC b m a r h * fcΦ L ((h : ℝ) + 1) l := by
      rw [fsA_succ, show i + 1 + (l - 1) = h by omega, Nat.cast_sub hl]; push_cast; rw [sub_add_cancel]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), e3, e4]
    ring

end

end LowerDegrees
