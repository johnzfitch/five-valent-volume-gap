/-
"Two Reflections at Fixed Common Spin", the wave: the level of a record is separated from the other eigenvalues by a power of `1 / log M`.
-/
import TwoReflections.CountMain
import TwoReflections.ModeProj

namespace TwoReflections.Count

open Filter Topology Set HalfStrip PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ}

lemma div_pow_le {a a' L : ℝ} {n n' : ℕ} (ha : 0 ≤ a) (h : a ≤ a') (hn : n' ≤ n) (hL : 1 ≤ L) : a / L ^ n ≤ a' / L ^ n' :=
  div_le_div₀ (ha.trans h) h (by positivity) (pow_le_pow_right₀ hL hn)

/-- The gaps next to the prediction with the index `i`. -/
theorem pred_gap (e : ℕ → {q // IsFixedRecord S q}) (hsep : ∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) (i : ℕ) :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, a / L ^ n ≤ pred S m dn lam L (e i) ∧ pred S m dn lam L (e i) + a / L ^ n ≤ pred S m dn lam L (e (i + 1)) ∧
      (i ≠ 0 → a / L ^ n ≤ pred S m dn lam L (e (i - 1)) ∧ pred S m dn lam L (e (i - 1)) + a / L ^ n ≤ pred S m dn lam L (e i)) := by
  have low : ∀ k, ∃ a : ℝ, 0 < a ∧ ∀ᶠ L in atTop, a / L ^ 1 ≤ pred S m dn lam L (e k) := fun k => by
    have h1 := lead_pos (m := m) (dn := dn) (lam := lam) (e k).2
    refine ⟨_, half_pos h1, ?_⟩
    filter_upwards [(tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) (e k)).eventually (lt_mem_nhds (half_lt_self h1)), eventually_gt_atTop 0] with L h2 h3
    rw [pow_one, div_le_iff₀ h3]; linarith
  obtain ⟨a1, h1, k1⟩ := low i
  obtain ⟨a2, h2, k2⟩ := low (i - 1)
  obtain ⟨n3, a3, h3, k3⟩ := hsep i (i + 1) (Nat.lt_succ_self i)
  have k4 : ∃ (n4 : ℕ) (a4 : ℝ), 0 < a4 ∧ ∀ᶠ L in atTop, i ≠ 0 → pred S m dn lam L (e (i - 1)) + a4 / L ^ n4 ≤ pred S m dn lam L (e i) := by
    by_cases hi : i = 0
    · exact ⟨0, 1, one_pos, Eventually.of_forall fun L h => absurd hi h⟩
    · obtain ⟨n, a, ha, h⟩ := hsep (i - 1) i (by omega)
      exact ⟨n, a, ha, h.mono fun L h _ => h⟩
  obtain ⟨n4, a4, h4, k4⟩ := k4
  have ha : 0 < min (min a1 a2) (min a3 a4) := lt_min (lt_min h1 h2) (lt_min h3 h4)
  refine ⟨n3 + n4 + 1, _, ha, ?_⟩
  filter_upwards [k1, k2, k3, k4, eventually_ge_atTop 1] with L c1 c2 c3 c4 hL
  have u1 := div_pow_le ha.le ((min_le_left _ _).trans (min_le_left _ _)) (show 1 ≤ n3 + n4 + 1 by omega) hL
  have u2 := div_pow_le ha.le ((min_le_left _ _).trans (min_le_right _ _)) (show 1 ≤ n3 + n4 + 1 by omega) hL
  have u3 := div_pow_le ha.le ((min_le_right _ _).trans (min_le_left _ _)) (show n3 ≤ n3 + n4 + 1 by omega) hL
  have u4 := div_pow_le ha.le ((min_le_right _ _).trans (min_le_right _ _)) (show n4 ≤ n3 + n4 + 1 by omega) hL
  exact ⟨u1.trans c1, by linarith, fun hi => ⟨u2.trans c2, by linarith [c4 hi]⟩⟩

/-- The properties of the numbering in `exists_levels`. -/
def Good (S m dn : ℕ) (lam : ℤ) (e : ℕ → {q // IsFixedRecord S q}) : Prop := Function.Bijective e ∧ (Monotone fun i => lead m dn lam (e i)) ∧
  (∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) ∧
  ∀ i, (∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ o in patt m dn lam, |lev S o i - pred S m dn lam (Real.log (size o)) (e i)| ≤ C * Real.exp (-(η * Real.log (size o)))) ∧
    ∀ᶠ o in patt m dn lam, lev S o i < lev S o (i + 1)

/-- **The gap.** The level `i` is the only eigenvalue within `2M a / (log M)^n` of the prediction. -/
theorem Good.gap {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (i : ℕ) :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ o in patt m dn lam, 0 < Real.log (size o) ∧
        predictedLevel S m dn lam (size o) i = pred S m dn lam (Real.log (size o)) (e i) ∧
        (∀ y, IsPrediction S m dn lam (size o) (e i) y → y = pred S m dn lam (Real.log (size o)) (e i)) ∧
        |level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) i - 2 * size o * pred S m dn lam (Real.log (size o)) (e i)| <
          2 * size o * (a / Real.log (size o) ^ n) ∧
        ∃ j₀, (VolumeGap.gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := o.1) (a₃ := o.2.1) (a₄ := o.2.2.1) (a₅ := o.2.2.2)).eigenvalues j₀ =
            level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) i ∧ ∀ j ≠ j₀, 2 * size o * (a / Real.log (size o) ^ n) ≤
          |(VolumeGap.gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := o.1) (a₃ := o.2.1) (a₄ := o.2.2.1) (a₅ := o.2.2.2)).eigenvalues j -
            2 * size o * pred S m dn lam (Real.log (size o)) (e i)| := by
  obtain ⟨he, hm, hsep, h⟩ := H
  obtain ⟨n, a, ha, hg⟩ := pred_gap e hsep i
  have near : ∀ k, ∀ᶠ o in patt m dn lam, |lev S o k - pred S m dn lam (Real.log (size o)) (e k)| < a / 4 / Real.log (size o) ^ n := fun k => by
    obtain ⟨⟨η, hη, C, h1⟩, -⟩ := h k
    filter_upwards [h1, tendsto_len.eventually (eventually_small C n hη (show 0 < a / 4 by positivity))] with o h2 h3
    exact h2.trans_lt h3
  refine ⟨n, a / 4, by positivity, ?_⟩
  filter_upwards [near i, near (i + 1), near (i - 1), tendsto_len.eventually hg, tendsto_len.eventually_gt_atTop 0,
    tendsto_len.eventually (predictedLevel_eq he hm hsep i), tendsto_len.eventually (pred_spec (S := S) (m := m) (dn := dn) (lam := lam) (e i))] with o c1 c2 c3 c4 hL c5 c6
  have hs := size_pos o
  rw [Real.exp_log hs] at c5 c6
  obtain ⟨g1, g2, g3⟩ := c4
  have hL0 : 0 < a / 4 / Real.log (size o) ^ n := by positivity
  have hg4 : a / Real.log (size o) ^ n = 4 * (a / 4 / Real.log (size o) ^ n) := by ring
  rw [hg4] at g1 g2 g3
  generalize a / 4 / Real.log (size o) ^ n = g at *
  have h2s : 0 < 2 * size o := by linarith
  have hlev : ∀ k, level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k = 2 * size o * lev S o k := fun k => by unfold lev; field_simp
  have b1 := abs_lt.1 c1
  have b2 := abs_lt.1 c2
  have b3 := abs_lt.1 c3
  refine ⟨hL, c5, c6.2, ?_, ?_⟩
  · rw [hlev, ← mul_sub, abs_mul, abs_of_pos h2s]
    exact mul_lt_mul_of_pos_left c1 h2s
  · obtain ⟨j₀, hj0, hj⟩ := Mode.one_eigenvalue (VolumeGap.gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := o.1) (a₃ := o.2.1) (a₄ := o.2.2.1) (a₅ := o.2.2.2))
      (i := i) (lo := 2 * size o * (pred S m dn lam (Real.log (size o)) (e i) - 2 * g)) (hi := 2 * size o * (pred S m dn lam (Real.log (size o)) (e i) + 2 * g))
      (mul_nonneg h2s.le (by linarith)) (by rw [hlev]; exact mul_lt_mul_of_pos_left (by linarith) h2s) (by rw [hlev]; exact mul_lt_mul_of_pos_left (by linarith) h2s)
      (by rw [hlev]; exact mul_lt_mul_of_pos_left (by linarith) h2s) (fun hi => by rw [hlev]; exact mul_lt_mul_of_pos_left (by linarith [(g3 hi).2]) h2s)
      (fun hi => by rw [hlev]; exact mul_pos h2s (by linarith [(g3 hi).1]))
    refine ⟨j₀, hj0, fun j hjj => ?_⟩
    have hg0 := mul_pos h2s hL0
    rcases hj j hjj with h1 | h1
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

/-- The numbering with its gaps. -/
theorem exists_gap (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Good S m dn lam e := exists_levels hS hn hpar hmn

end TwoReflections.Count
