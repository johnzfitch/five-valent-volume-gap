/-
"Two Reflections at Fixed Common Spin", Theorem 1.1, from the low levels, the quasi-modes and the germs of `Glue.lean`. The statement is the one of
`Main.lean`, with `fixed_spin_rule`; it is here because `Glue.lean` imports the definitions from `Main.lean`.
-/
import TwoReflections.CountRecords
import TwoReflections.Glue
import TwoReflections.CountPatt

namespace TwoReflections.Count

open Filter Topology Set HalfStrip PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ}

/-- The normalised levels. -/
noncomputable def lev (S : ℕ) (o : Quad) (i : ℕ) : ℝ := level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) i / (2 * size o)

lemma lev_mono (S : ℕ) (o : Quad) (i j : ℕ) (hij : i ≤ j) (h : 0 < lev S o j) : lev S o i ≤ lev S o j := by
  have h0 : 0 < 2 * size o := mul_pos two_pos (size_pos o)
  unfold lev at *
  rw [div_pos_iff_of_pos_right h0] at h
  exact div_le_div_of_nonneg_right (level_mono hij h) h0.le

/-- The records in the eventual order, each with its level; the levels up to a fixed index are simple. -/
theorem exists_levels (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧ (Monotone fun i => lead m dn lam (e i)) ∧
      (∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) ∧
      ∀ i, (∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ o in patt m dn lam,
        |lev S o i - pred S m dn lam (Real.log (size o)) (e i)| ≤ C * Real.exp (-(η * Real.log (size o)))) ∧
          ∀ᶠ o in patt m dn lam, lev S o i < lev S o (i + 1) := by
  obtain ⟨e, he, hm, hsep⟩ := exists_records (m := m) (lam := lam) hS hn hpar
  refine ⟨e, he, hm, hsep, count (Z := fun L k => pred S m dn lam L (e k)) tendsto_len (Eventually.of_forall (lev_mono S)) (fun k => lead_pos (e k).2)
    (tendsto_lead he hm) (fun k => tendsto_pred _) (fun k => ?_) hsep fun k => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_patt]
    obtain ⟨B₀, h⟩ := Glue.fixed_low_levels hS hn hpar hmn k (ε / 2) (half_pos hε)
    refine ⟨B₀, fun x y z w hp hB => ?_⟩
    rw [Real.dist_eq, ← leadingLevel_eq he hm k]
    exact (h x y z w hp hB).trans_lt (half_lt_self hε)
  · obtain ⟨η, hη, C, B₀, h⟩ := Glue.fixed_quasi_mode hS hn hpar hmn (e k).2
    refine ⟨η, hη, C, ?_⟩
    have h0 : ∀ᶠ o in patt m dn lam, ∃ i y, IsPrediction S m dn lam (size o) (e k) y ∧ |lev S o i - y| ≤ C * size o ^ (-η) := eventually_patt.2 ⟨B₀, h⟩
    filter_upwards [h0, tendsto_len.eventually (pred_spec (S := S) (m := m) (dn := dn) (lam := lam) (e k))] with o h1 h2
    obtain ⟨i, y, h3, h4⟩ := h1
    refine ⟨i, ?_⟩
    rw [Real.exp_log (size_pos o)] at h2
    rw [← h2.2 y h3]
    refine h4.trans_eq ?_
    rw [Real.rpow_def_of_pos (size_pos o)]
    ring_nf

/-- **Theorem 1.1**: `q_i / (2M)` is the predicted level up to `O(M^{-η})`. -/
theorem fixed_spin_rule {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      |level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1)) -
          predictedLevel S m dn lam ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) i| ≤ C * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) ^ (-η) := by
  obtain ⟨e, he, hm, hsep, h⟩ := exists_levels hS hn hpar hmn
  obtain ⟨⟨η, hη, C, h1⟩, -⟩ := h i
  obtain ⟨B₀, h2⟩ := eventually_patt.1 (h1.and (tendsto_len.eventually (predictedLevel_eq he hm hsep i)))
  refine ⟨η, hη, C, B₀, fun x y z w hp hB => ?_⟩
  obtain ⟨h3, h4⟩ := h2 x y z w hp hB
  rw [Real.exp_log (size_pos _)] at h4
  have h5 : ((secondSmallest x y z w : ℝ) + 1) ^ (-η) = Real.exp (-(η * Real.log (size (x, y, z, w)))) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    unfold size
    ring_nf
  rw [h5]
  change |lev S (x, y, z, w) i - predictedLevel S m dn lam (size (x, y, z, w)) i| ≤ _
  rw [h4]
  exact h3

/-- The levels up to a fixed index are simple for large outer spins. -/
theorem fixed_levels_simple (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i < level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) (i + 1) := by
  obtain ⟨e, -, -, -, h⟩ := exists_levels hS hn hpar hmn
  obtain ⟨B₀, h2⟩ := eventually_patt.1 (h i).2
  refine ⟨B₀, fun x y z w hp hB => ?_⟩
  exact (div_lt_div_iff_of_pos_right (mul_pos two_pos (size_pos (x, y, z, w)))).1 (h2 x y z w hp hB)

end TwoReflections.Count
