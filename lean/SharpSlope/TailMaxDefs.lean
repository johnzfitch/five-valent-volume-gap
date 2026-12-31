/-
"The Sharp Slope on Every Fixed-Difference Ray", the last sentences of Proposition 8.1 and Theorem 9.1:
the fraction of the allowance, its minimum over the representations and the maxima over `A, r`.

Doubled labels: `a = 2A`, `b = 2B`, `m = C - B`. So `log B = log (b / 2)` and `(2B)^{1/4} = b^{1/4}`.
-/
import SharpSlope.Tail

namespace SharpSlope

open Finset VolumeGap ThreeSpin Filter Topology

/-- The right side `Δ^{5/4} √m` of (1.2), `Δ = m (B + C + 1)`. -/
noncomputable def allowance (b m : ℕ) : ℝ := ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m

/-- The fraction of the allowance used by the coefficients `x`: `(2B + 1) 𝒞(x) / (Δ^{5/4} √m)`. -/
noncomputable def fraction (b m r : ℕ) (x : ℕ → ℝ) : ℝ :=
  ((b : ℝ) + 1) * shellCost m r x / allowance b m

/-- `m^{1/4} log B / (4 (2B)^{1/4})`. -/
noncomputable def predicted (b m : ℕ) : ℝ :=
  (m : ℝ) ^ ((1 : ℝ) / 4) * Real.log ((b : ℝ) / 2) / (4 * (b : ℝ) ^ ((1 : ℝ) / 4))

/-- `0 < A < B` in one residue class modulo one, `0 ≤ r ≤ 2A`. -/
def Admissible (b a r : ℕ) : Prop := 1 ≤ a ∧ a < b ∧ a % 2 = b % 2 ∧ r ≤ a

/-- The maximum over `A, r` of the fraction used by the transfer
(attained: `maxTransfer_isGreatest`). -/
noncomputable def maxTransfer (b m : ℕ) : ℝ :=
  sSup {t | ∃ a r, Admissible b a r ∧ t = fraction b m r (transfer b m a r m)}

/-- The minimum of the fraction over all representations (attained: `minFraction_isLeast`). -/
noncomputable def minFraction (b m a r : ℕ) : ℝ :=
  sInf {t | ∃ x, Represents b m a r x ∧ t = fraction b m r x}

/-- The maximum over `A, r` of the minimal fraction (attained: `maxMin_isGreatest`). -/
noncomputable def maxMin (b m : ℕ) : ℝ :=
  sSup {t | ∃ a r, Admissible b a r ∧ t = minFraction b m a r}

theorem admissible_top {b : ℕ} (hb : 3 ≤ b) : Admissible b (b - 2) ((b - 2) / 2) :=
  ⟨by omega, by omega, by omega, by omega⟩

theorem finite_admissible (b : ℕ) (f : ℕ → ℕ → ℝ) :
    {t | ∃ a r, Admissible b a r ∧ t = f a r}.Finite := by
  refine ((range b ×ˢ range b).image fun p => f p.1 p.2).finite_toSet.subset ?_
  rintro t ⟨a, r, ⟨_, h1, _, h2⟩, rfl⟩
  rw [mem_coe, mem_image]
  exact ⟨(a, r), by rw [mem_product, mem_range, mem_range]; exact ⟨h1, by omega⟩, rfl⟩

theorem isGreatest_admissible {b : ℕ} (hb : 3 ≤ b) (f : ℕ → ℕ → ℝ) :
    IsGreatest {t | ∃ a r, Admissible b a r ∧ t = f a r}
      (sSup {t | ∃ a r, Admissible b a r ∧ t = f a r}) :=
  have hf := finite_admissible b f
  ⟨Set.Nonempty.csSup_mem ⟨_, _, _, admissible_top hb, rfl⟩ hf, fun _ h => le_csSup hf.bddAbove h⟩

theorem allowance_pos {b m : ℕ} (hm : 1 ≤ m) : 0 < allowance b m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold allowance; positivity

theorem fraction_mono {b m r r' : ℕ} (hm : 1 ≤ m) {x y : ℕ → ℝ} (h : shellCost m r x ≤ shellCost m r' y) :
    fraction b m r x ≤ fraction b m r' y := by
  have := allowance_pos (b := b) hm
  unfold fraction; gcongr

theorem shellCost_nonneg (m r : ℕ) (x : ℕ → ℝ) : 0 ≤ shellCost m r x := by
  unfold shellCost; positivity

/-- The cost has a minimum on every nonempty closed set of coefficients `x₀, …, x_r`. -/
theorem exists_min_aux {m r : ℕ} (hm : 1 ≤ m) {P : (ℕ → ℝ) → Prop}
    (hP : ∀ x y, (∀ i ∈ range (r + 1), x i = y i) → P x → P y) (hcl : IsClosed {x | P x})
    {x₀ : ℕ → ℝ} (h₀ : P x₀) : ∃ x, P x ∧ ∀ y, P y → shellCost m r x ≤ shellCost m r y := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcost : Continuous (shellCost m r) := by
    unfold shellCost
    exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)
  have cut : ∀ y, P y → shellCost m r y ≤ shellCost m r x₀ → ∃ y', P y' ∧ shellCost m r y' = shellCost m r y ∧
      y' ∈ Set.Icc (fun _ : ℕ => -(shellCost m r x₀ + 1)) fun _ => shellCost m r x₀ + 1 := by
    intro y hy hc
    have e : ∀ i ∈ range (r + 1), y i = if i ∈ range (r + 1) then y i else 0 := fun i hi => by
      rw [ite_eq_left hi]
    refine ⟨fun i => if i ∈ range (r + 1) then y i else 0, hP _ _ e hy, ?_, ?_⟩
    · exact sum_congr rfl fun i hi => by dsimp only; rw [← e i hi]
    · have c0 := shellCost_nonneg m r x₀
      have h : ∀ i, |if i ∈ range (r + 1) then y i else 0| ≤ shellCost m r x₀ + 1 := fun i => by
        split_ifs with hi
        · have h1 : ((m : ℝ) + i) * (m + i + 1) * y i ^ 2 ≤ shellCost m r y := by
            unfold shellCost
            exact single_le_sum (f := fun i : ℕ => ((m : ℝ) + i) * (m + i + 1) * y i ^ 2)
              (fun j _ => by positivity) hi
          have h3 : (0 : ℝ) ≤ i := by positivity
          have h4 : 1 ≤ ((m : ℝ) + i) * (m + i + 1) := by nlinarith
          have h5 : y i ^ 2 ≤ shellCost m r x₀ :=
            (le_mul_of_one_le_left (sq_nonneg _) h4).trans (h1.trans hc)
          exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
        · rw [abs_zero]; linarith
      exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  obtain ⟨z, hz, hz', hzb⟩ := cut x₀ h₀ le_rfl
  obtain ⟨v, ⟨hv1, _⟩, hv⟩ := (isCompact_Icc.inter_left hcl).exists_isMinOn ⟨z, hz, hzb⟩
    hcost.continuousOn
  refine ⟨v, hv1, fun y hy => ?_⟩
  rcases le_total (shellCost m r y) (shellCost m r x₀) with h | h
  · obtain ⟨y', h1, h2, h3⟩ := cut y hy h
    rw [← h2]; exact hv ⟨h1, h3⟩
  · have h1 : shellCost m r v ≤ shellCost m r z := hv ⟨hz, hzb⟩
    linarith

/-- The minimum over the representations is attained. -/
theorem exists_min {b m a r : ℕ} (hm : 1 ≤ m) (hab : a < b) (hpar : a % 2 = b % 2) (hr : r ≤ a) :
    ∃ x, Represents b m a r x ∧ ∀ y, Represents b m a r y → shellCost m r x ≤ shellCost m r y := by
  refine exists_min_aux hm (fun x y h hx z hz => ?_) ?_ (transfer_represents hab hpar hm hr)
  · rw [hx z hz]; exact sum_congr rfl fun i hi => by rw [h i hi]
  · unfold Represents
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq continuous_const ?_
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_const.mul (continuous_apply i)).mul continuous_const).mul continuous_const

/-- `maxTransfer` is a maximum. -/
theorem maxTransfer_isGreatest {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    IsGreatest {t | ∃ a r, Admissible b a r ∧ t = fraction b m r (transfer b m a r m)}
      (maxTransfer b m) :=
  isGreatest_admissible hb _

/-- `minFraction` is a minimum. -/
theorem minFraction_isLeast {b m a r : ℕ} (hm : 1 ≤ m) (h : Admissible b a r) :
    IsLeast {t | ∃ x, Represents b m a r x ∧ t = fraction b m r x} (minFraction b m a r) := by
  obtain ⟨x, hx, hmin⟩ := exists_min hm h.2.1 h.2.2.1 h.2.2.2
  have : IsLeast {t | ∃ x, Represents b m a r x ∧ t = fraction b m r x} (fraction b m r x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact fraction_mono hm (hmin y hy)⟩
  rwa [minFraction, this.csInf_eq]

/-- `maxMin` is a maximum. -/
theorem maxMin_isGreatest {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    IsGreatest {t | ∃ a r, Admissible b a r ∧ t = minFraction b m a r} (maxMin b m) :=
  isGreatest_admissible hb _

end SharpSlope
