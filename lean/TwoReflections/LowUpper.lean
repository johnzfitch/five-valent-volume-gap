/-
"Two Reflections at Fixed Common Spin", the low levels, part 22: the upper bound. The quasi-modes of the first `i + 1` records give `i + 1` levels.
-/
import TwoReflections.CountRecords
import TwoReflections.CountPatt
import TwoReflections.ModeMain

namespace TwoReflections.Low

open Filter Topology Count HalfStrip PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ}

/-- The level `i` in the units of `2M / log M`. -/
noncomputable def lv (S i : ℕ) (o : Quad) : ℝ := Real.log (size o) * (level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) i / (2 * size o))

/-- **The upper bound**, with positive levels. -/
theorem upper (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {e : ℕ → {q // IsFixedRecord S q}}
    (hm : Monotone fun i => lead m dn lam (e i)) (hsep : ∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ o in patt m dn lam, lv S i o ≤ lead m dn lam (e i) + ε ∧
      ∃ x, i < SquareRootGrowth.levelCount (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) x := by
  have hL := tendsto_len (m := m) (dn := dn) (lam := lam)
  -- the levels of the quasi-modes
  have h1 : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ o in patt m dn lam, ∃ j, |level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) j / (2 * size o) -
      pred S m dn lam (Real.log (size o)) (e k)| ≤ C * size o ^ (-(1 / 4) : ℝ) := fun k => by
    obtain ⟨C, B₀, h⟩ := Mode.quasi_mode hS hn hpar hmn (e k).2
    refine ⟨|C|, abs_nonneg C, ?_⟩
    have h0 : ∀ᶠ o in patt m dn lam, ∃ i y, IsPrediction S m dn lam (size o) (e k) y ∧
        |level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) i / (2 * size o) - y| ≤ C * size o ^ (-(1 / 4) : ℝ) := eventually_patt.2 ⟨B₀, h⟩
    filter_upwards [h0, hL.eventually (pred_spec (S := S) (m := m) (dn := dn) (lam := lam) (e k))] with o h1 h2
    obtain ⟨j, y, h3, h4⟩ := h1
    rw [Real.exp_log (size_pos o)] at h2
    rw [← h2.2 y h3]
    exact ⟨j, h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (size_pos o).le _))⟩
  choose C hC0 hC using h1
  -- powers of the length against the logarithm
  have hsm : ∀ (n : ℕ) (c : ℝ), 0 < c → ∀ K : ℝ, ∀ᶠ o in patt m dn lam, K * size o ^ (-(1 / 4) : ℝ) < c / Real.log (size o) ^ n := fun n c hc K => by
    have h2 : Tendsto (fun L : ℝ => K * (L ^ (n : ℝ) * Real.exp (-(1 / 4) * L))) atTop (𝓝 (K * 0)) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (1 / 4) (by norm_num)).const_mul K
    rw [mul_zero] at h2
    filter_upwards [hL.eventually (h2.eventually (gt_mem_nhds hc)), hL.eventually_gt_atTop 0] with o h3 h4
    rw [lt_div_iff₀ (pow_pos h4 n), Real.rpow_def_of_pos (size_pos o)]
    rw [Real.rpow_natCast, show -(1 / 4) * Real.log (size o) = Real.log (size o) * (-(1 / 4)) by ring] at h3
    linarith
  have hdis : ∀ k k', k < k' → ∀ᶠ o in patt m dn lam, pred S m dn lam (Real.log (size o)) (e k) + (C k + C k') * size o ^ (-(1 / 4) : ℝ) < pred S m dn lam (Real.log (size o)) (e k') :=
    fun k k' hkk => by
      obtain ⟨n, a, ha, h2⟩ := hsep k k' hkk
      filter_upwards [hL.eventually h2, hsm n a ha (C k + C k')] with o h3 h4
      linarith
  have hall : ∀ᶠ o in patt m dn lam, ∀ k ∈ Finset.range (i + 1), (∃ j, |level (VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) j / (2 * size o) -
      pred S m dn lam (Real.log (size o)) (e k)| ≤ C k * size o ^ (-(1 / 4) : ℝ)) ∧
      (∀ k' ∈ Finset.range (i + 1), k < k' → pred S m dn lam (Real.log (size o)) (e k) + (C k + C k') * size o ^ (-(1 / 4) : ℝ) < pred S m dn lam (Real.log (size o)) (e k')) ∧
      Real.log (size o) * pred S m dn lam (Real.log (size o)) (e k) < lead m dn lam (e k) + ε / 2 ∧ lead m dn lam (e k) / 2 < Real.log (size o) * pred S m dn lam (Real.log (size o)) (e k) ∧
      Real.log (size o) * (C k * size o ^ (-(1 / 4) : ℝ)) < ε / 2 ∧ Real.log (size o) * (C k * size o ^ (-(1 / 4) : ℝ)) < lead m dn lam (e k) / 2 := by
    rw [eventually_all_finset]
    intro k _
    have h5 := lead_pos (m := m) (dn := dn) (lam := lam) (e k).2
    have h6 := hL.eventually ((tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) (e k)).eventually (gt_mem_nhds (show lead m dn lam (e k) < lead m dn lam (e k) + ε / 2 by linarith)))
    have h7 := hL.eventually ((tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) (e k)).eventually (lt_mem_nhds (half_lt_self h5)))
    refine (hC k).and (((eventually_all_finset _).2 fun k' _ => ?_).and (h6.and (h7.and (?_ : ∀ᶠ o in patt m dn lam, _ ∧ _))))
    · by_cases h : k < k'
      · exact (hdis k k' h).mono fun o h1 _ => h1
      · exact Eventually.of_forall fun o h1 => absurd h1 h
    · filter_upwards [hsm 1 (ε / 2) (half_pos hε) (C k), hsm 1 _ (half_pos h5) (C k), hL.eventually_gt_atTop 0] with o h1 h2 h3
      rw [pow_one, lt_div_iff₀ h3, mul_comm] at h1 h2
      exact ⟨h1, h2⟩
  filter_upwards [hall, hL.eventually_gt_atTop 0] with o h hL0
  set A := VolumeGap.gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2
  have hs0 := size_pos o
  have h2 : ∀ k : Fin (i + 1), ∃ j, |level A j / (2 * size o) - pred S m dn lam (Real.log (size o)) (e k)| ≤ C k * size o ^ (-(1 / 4) : ℝ) :=
    fun k => (h k (Finset.mem_range.2 k.2)).1
  choose j hj using h2
  have hinj : Function.Injective j := fun a b hab => by
    by_contra hne
    have key : ∀ a b : Fin (i + 1), a < b → j a = j b → False := fun a b hlt hab => by
      have h3 := (h a (Finset.mem_range.2 a.2)).2.1 b (Finset.mem_range.2 b.2) hlt
      have h4 := abs_le.1 (hj a)
      have h5 := abs_le.1 (hj b)
      rw [hab] at h4
      linarith [h4.1, h5.2]
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact key a b h3 hab
    · exact key b a h3 hab.symm
  obtain ⟨k, hk⟩ : ∃ k, i ≤ j k := by
    by_contra! h3
    have := Fintype.card_le_of_injective (fun k => (⟨j k, h3 k⟩ : Fin i)) fun a b hab => hinj (by simpa using hab)
    simp at this
  obtain ⟨-, -, c1, c2, c3, c4⟩ := h k (Finset.mem_range.2 k.2)
  have c5 := abs_le.1 (hj k)
  have c6 := mul_le_mul_of_nonneg_left c5.1 hL0.le
  have c7 := mul_le_mul_of_nonneg_left c5.2 hL0.le
  have hpos : 0 < level A (j k) := by
    have : 0 < Real.log (size o) * (level A (j k) / (2 * size o)) := by linarith
    have h4 := (mul_pos_iff_of_pos_left hL0).1 this
    exact (div_pos_iff_of_pos_right (by positivity)).1 h4
  refine ⟨?_, ?_⟩
  · have h3 := level_mono hk hpos
    have h4 : lv S i o ≤ Real.log (size o) * (level A (j k) / (2 * size o)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) hL0.le
    have h5 : lead m dn lam (e k) ≤ lead m dn lam (e i) := hm (Nat.lt_succ_iff.1 k.2)
    linarith
  · by_contra! h3
    have h4 : {x | j k < SquareRootGrowth.levelCount A x} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => absurd (hx.out) (not_lt.2 ((h3 x).trans hk))
    rw [level, h4, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos

end TwoReflections.Low
