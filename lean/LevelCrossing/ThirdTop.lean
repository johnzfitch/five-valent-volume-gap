/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1, the end of the proof: the third level times the length tends to `2π` for long strips and is
continuous, so it stays above `5.45` if it never equals `5.45`.
-/
import LevelCrossing.Assemble
import FreeEnd.RulesFirst
import FreeEnd.Main

namespace LevelCrossing.ThirdTop

open HalfStrip FreeEnd Set Filter Topology Copy

theorem even_three : Even 3 = False := by simp; decide

theorem lev_std (i : ℕ) (L : ℝ) : lev i L = sigma (0 : ℕ) ((3 : ℕ) / 2) (-1 : ℤ) (Even 3) (Real.exp (-L / 2)) i := by
  rw [lev, even_three]; norm_num

theorem offset_ge (R : ℕ) : 1 / 2 ≤ offset 0 3 (-1) R := by
  have h : ¬leftFree 0 3 R := by rintro ⟨j, hj, -⟩; omega
  unfold offset
  rw [if_neg (fun h' => h h'.1)]
  split_ifs <;> norm_num

theorem offset_one : offset 0 3 (-1) 1 = 1 := by
  have h : ¬leftFree 0 3 1 := by rintro ⟨j, hj, -⟩; omega
  have h' : ¬rightFree (-1) 1 := by rw [FreeEnd.RulesFirst.rightFree_one (by norm_num)]; norm_num
  unfold offset
  rw [if_neg (fun h'' => h h''.1), if_neg (fun h'' => h''.elim h h')]

theorem small_records {x : ℝ} (hx : x < 2 * Real.pi) : {q : ℕ × ℕ | IsRecord 3 q ∧ 0 < recordValue 0 3 (-1) q ∧ recordValue 0 3 (-1) q ≤ x} ⊆ {(1, 0), (3, 0)} := by
  rintro ⟨R, j⟩ ⟨⟨h1, h2⟩, -, h3⟩
  simp only at h1 h2
  have hpi := Real.pi_pos
  have h4 := offset_ge R
  have h5 : Real.pi * (R * (j + offset 0 3 (-1) R)) < Real.pi * 2 := by
    have : recordValue 0 3 (-1) (R, j) = Real.pi * (R * (j + offset 0 3 (-1) R)) := by rw [recordValue]; ring
    linarith
  have h6 := lt_of_mul_lt_mul_left h5 hpi.le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR : R < 4 := by
    by_contra h
    have : (4 : ℝ) ≤ R := by exact_mod_cast not_lt.1 h
    nlinarith
  have hj : j = 0 := by
    by_contra h
    have h7 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    obtain rfl | rfl : R = 1 ∨ R = 3 := by omega
    · rw [offset_one] at h6; push_cast at h6; linarith
    · push_cast at h6; linarith
  subst hj
  obtain rfl | rfl : R = 1 ∨ R = 3 := by omega
  · simp
  · simp

theorem endLevel_two : 2 * Real.pi ≤ endLevel 0 3 (-1) 2 := by
  refine le_csInf ⟨recordValue 0 3 (-1) (1, 0) + recordValue 0 3 (-1) (3, 0) + recordValue 0 3 (-1) (5, 0), ?_⟩ fun x hx => ?_
  · have hp : ∀ R : ℕ, 0 < R → 0 < recordValue 0 3 (-1) (R, 0) := fun R hR => by
      have := offset_ge R
      have h1 : (0 : ℝ) < R := by exact_mod_cast hR
      have := Real.pi_pos
      unfold recordValue; positivity
    have h1 := hp 1 (by norm_num)
    have h3 := hp 3 (by norm_num)
    have h5 := hp 5 (by norm_num)
    have hs : (({(1, 0), (3, 0), (5, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ {q : ℕ × ℕ | IsRecord 3 q ∧ 0 < recordValue 0 3 (-1) q ∧ recordValue 0 3 (-1) q ≤
        recordValue 0 3 (-1) (1, 0) + recordValue 0 3 (-1) (3, 0) + recordValue 0 3 (-1) (5, 0)} := by
      intro q hq
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨⟨by norm_num, by norm_num⟩, h1, by linarith⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, h3, by linarith⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, h5, by linarith⟩
    refine lt_of_lt_of_le ?_ (encard_le_encard hs)
    rw [encard_coe_eq_coe_finsetCard]
    norm_num
  · by_contra h
    have h1 := encard_le_encard (small_records (not_le.1 h))
    have h2 : ({(1, 0), (3, 0)} : Set (ℕ × ℕ)).encard ≤ 2 := by
      rw [encard_pair (by decide)]
    exact absurd (lt_of_lt_of_le hx (h1.trans h2)) (by norm_num)

theorem tendsto_lev (i : ℕ) : Tendsto (fun L => L * lev i L) atTop (𝓝 (endLevel 0 3 (-1) i)) := by
  have h := low_levels (m := 0) (dn := 3) (lam := -1) (by norm_num) (fun h => absurd h (by decide)) i
  have h1 : Tendsto (fun L : ℝ => Real.exp (-L / 2)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun L => Real.exp_pos _⟩
    exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).atBot_div_const (by norm_num))
  refine (h.comp h1).congr fun L => ?_
  rw [Function.comp, lev_std, len]
  congr 1
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, Real.log_exp]
  push_cast; ring

/-- The third level is above `0.479` near the crossing if `L σ₃(L)` never equals `5.45`. -/
theorem third_of_curve (h : ∀ L : ℝ, 11.3525 ≤ L → lev 2 L ≠ 5.45 / L) :
    ∀ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, 0.479 < lev 2 L := by
  intro L hL
  have hL0 : (11.3525 : ℝ) ≤ L := by linarith [hL.1]
  have hb : (5.45 : ℝ) < L * lev 2 L := by
    by_contra h0
    have hlim := (tendsto_lev 2).eventually (lt_mem_nhds (show (5.45 : ℝ) < endLevel 0 3 (-1) 2 by
      have := endLevel_two; have := Real.pi_gt_three; linarith))
    obtain ⟨M, h1, h2⟩ := (hlim.and (eventually_ge_atTop L)).exists
    have hc : ContinuousOn (fun x => x * lev 2 x) (Icc L M) := (continuous_id.mul (Assemble.lev_continuous 2)).continuousOn
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc h2 hc ⟨not_lt.1 h0, h1.le⟩
    have hx0 : (11.3525 : ℝ) ≤ x := hL0.trans hx.1
    refine h x hx0 ?_
    rw [eq_div_iff (by linarith)]
    simp only at hx'
    linarith
  have hL1 := hL.2
  by_contra h0
  have : L * lev 2 L ≤ L * 0.479 := mul_le_mul_of_nonneg_left (not_lt.1 h0) (by linarith)
  linarith

end LevelCrossing.ThirdTop
