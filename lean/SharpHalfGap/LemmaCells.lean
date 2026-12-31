/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.2: the coefficient `D(x)` of the angle
equation as a function on `(0, L)`, and the integrals of functions given cell by cell. The values at the
jump points, which the paper leaves open, are zero here.
-/
import SharpHalfGap.PhaseCoef

namespace SharpHalfGap

open Finset MeasureTheory

/-- The function that is `c i x` on the open cell `(v_i, v_{i+1})`, `i < M`, and zero elsewhere. -/
noncomputable def cellFn (v : ℕ → ℝ) (M : ℕ) (c : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range M, (Set.Ioo (v i) (v (i + 1))).indicator (c i) x

/-- `u_i = h + ∑_{j ≤ i} μ_j`, `u_0 = h`, with `h = 0` for `d = 1` and `h = 1/2` for `d = 2`. -/
noncomputable def uF (d M n : ℕ) : ℝ := (if d = 1 then 0 else 1 / 2) + ∑ i ∈ range n, phMu d M i

/-- The length `L = u_M`. -/
noncomputable def lenL (d M : ℕ) : ℝ := uF d M M

/-- The coefficient `D`: `D(x) = ∑_{j ≤ i} ρ_j - x` on `I_i = (u_{i-1}, u_i)` and `D(x) = -x` on `(0, h)`. -/
noncomputable def coefD (d M : ℕ) (x : ℝ) : ℝ :=
  (Set.Ioo 0 (uF d M 0)).indicator (fun x => -x) x +
    cellFn (uF d M) M (fun i x => ∑ j ∈ range (i + 1), phRho d M j - x) x

section Cells

variable {v : ℕ → ℝ} {M : ℕ} {c : ℕ → ℝ → ℝ}

lemma cellFn_eq (hv : Monotone v) {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Ioo (v i) (v (i + 1))) :
    cellFn v M c x = c i x := by
  unfold cellFn
  rw [sum_eq_single_of_mem i (mem_range.2 hi), Set.indicator_of_mem hx]
  intro j _ hj
  refine Set.indicator_of_notMem (fun hx' => ?_) _
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · have := hv (show j + 1 ≤ i by omega)
    linarith [hx.1, hx'.2]
  · have := hv (show i + 1 ≤ j by omega)
    linarith [hx.2, hx'.1]

lemma cellFn_zero {x : ℝ} (hx : ∀ i < M, x ∉ Set.Ioo (v i) (v (i + 1))) : cellFn v M c x = 0 :=
  sum_eq_zero fun i hi => Set.indicator_of_notMem (hx i (mem_range.1 hi)) _

lemma cellFn_measurable (hc : ∀ i, Measurable (c i)) : Measurable (cellFn v M c) := by
  unfold cellFn
  exact Finset.measurable_sum _ fun i _ => (hc i).indicator measurableSet_Ioo

/-- A function that is continuous on each cell, up to the ends. -/
lemma cells_integral (hv : Monotone v) {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hG : ∀ i, m ≤ i → i < n → Continuous (G i))
    (h : ∀ i, m ≤ i → i < n → ∀ x ∈ Set.Ioo (v i) (v (i + 1)), g x = G i x) :
    IntervalIntegrable g volume (v m) (v n) ∧
      ∫ x in v m..v n, g x = ∑ i ∈ Ico m n, ∫ x in v i..v (i + 1), G i x := by
  have hc : ∀ k ∈ Set.Ico m n, IntervalIntegrable g volume (v k) (v (k + 1)) := fun k hk =>
    ((hG k hk.1 hk.2).intervalIntegrable _ _).congr_uIoo (by
      rw [Set.uIoo_of_le (hv k.le_succ)]
      exact fun x hx => (h k hk.1 hk.2 x hx).symm)
  refine ⟨IntervalIntegrable.trans_iterate_Ico hmn hc, ?_⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hmn hc]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.1 hk
  exact intervalIntegral.integral_congr_Ioo_of_le (hv k.le_succ) (h k h1 h2)

/-- Every point is a jump point or lies in a cell. -/
lemma exists_cell {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (h1 : v m ≤ x) (h2 : x ≤ v n) :
    (∃ i, m ≤ i ∧ i < n ∧ x ∈ Set.Ioo (v i) (v (i + 1))) ∨ ∃ i, m ≤ i ∧ i ≤ n ∧ x = v i := by
  induction n, hmn using Nat.le_induction with
  | base => exact Or.inr ⟨m, le_rfl, le_rfl, le_antisymm h2 h1⟩
  | succ n hn ih =>
    rcases le_or_gt x (v n) with h | h
    · rcases ih h with ⟨i, a, b, c⟩ | ⟨i, a, b, c⟩
      · exact Or.inl ⟨i, a, by omega, c⟩
      · exact Or.inr ⟨i, a, by omega, c⟩
    · rcases h2.eq_or_lt with h' | h'
      · exact Or.inr ⟨n + 1, by omega, le_rfl, h'⟩
      · exact Or.inl ⟨n, hn, by omega, h, h'⟩

end Cells

section Coef

variable {d M : ℕ}

lemma uF_succ (d M n : ℕ) : uF d M (n + 1) = uF d M n + phMu d M n := by
  unfold uF; rw [sum_range_succ]; ring

lemma uF_strictMono (d M : ℕ) : StrictMono (uF d M) :=
  strictMono_nat_of_lt_succ fun n => by rw [uF_succ]; linarith [phMu_pos d M n]

lemma uF_mono (d M : ℕ) : Monotone (uF d M) := (uF_strictMono d M).monotone

lemma uF_zero_nonneg (d M : ℕ) : 0 ≤ uF d M 0 ∧ uF d M 0 ≤ 1 / 2 := by
  unfold uF; split_ifs <;> norm_num

lemma uF_nonneg (d M n : ℕ) : 0 ≤ uF d M n := (uF_zero_nonneg d M).1.trans (uF_mono d M n.zero_le)

lemma uF_first (M n : ℕ) : uF 1 M n = fU M n := by unfold uF fU; simp

/-- The value of `D` on the cell `(u_i, u_{i+1})`. -/
lemma coefD_cell {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Ioo (uF d M i) (uF d M (i + 1))) :
    coefD d M x = ∑ j ∈ range (i + 1), phRho d M j - x := by
  unfold coefD
  rw [cellFn_eq (uF_mono d M) hi hx, Set.indicator_of_notMem, zero_add]
  exact fun h => by linarith [h.2, hx.1, uF_mono d M i.zero_le]

/-- `∑_{j ≤ i} ρ_j = D_{i} + u_i`. -/
lemma sum_rho_eq (d M n : ℕ) : ∑ j ∈ range n, phRho d M j = dF d M n + uF d M n := by
  unfold dF uF dh
  rw [sum_sub_distrib]
  split_ifs <;> ring

lemma coefD_cell' {i : ℕ} (hi : i < M) {x : ℝ} (hx : x ∈ Set.Ioo (uF d M i) (uF d M (i + 1))) :
    coefD d M x = dF d M (i + 1) + (uF d M (i + 1) - x) := by
  rw [coefD_cell hi hx, sum_rho_eq]; ring

/-- The value of `D` before the first cell. -/
lemma coefD_first {x : ℝ} (hx : x ∈ Set.Ioo 0 (uF d M 0)) : coefD d M x = -x := by
  unfold coefD
  rw [Set.indicator_of_mem hx, cellFn_zero, add_zero]
  exact fun i _ h => by linarith [h.1, hx.2, uF_mono d M i.zero_le]

lemma coefD_measurable (d M : ℕ) : Measurable (coefD d M) := by
  unfold coefD
  refine Measurable.add (Measurable.indicator (by fun_prop) measurableSet_Ioo) ?_
  exact cellFn_measurable fun i => by fun_prop

lemma coefD_outside {x : ℝ} (hx : x ≤ 0 ∨ lenL d M ≤ x) : coefD d M x = 0 := by
  unfold coefD
  have h0 := (uF_zero_nonneg d M).1
  rw [cellFn_zero, Set.indicator_of_notMem, zero_add]
  · rintro ⟨h1, h2⟩
    have := uF_mono d M M.zero_le
    unfold lenL at hx
    rcases hx with hx | hx <;> linarith
  · rintro i hi ⟨h1, h2⟩
    have := uF_mono d M (show i + 1 ≤ M by omega)
    have := uF_nonneg d M i
    unfold lenL at hx
    rcases hx with hx | hx <;> linarith

end Coef

end SharpHalfGap
