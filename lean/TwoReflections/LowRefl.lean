/-
"Two Reflections at Fixed Common Spin", the low levels, part 15: the limit `p → 0` of the reflection coefficient at the high end is `1` at a free frequency and `-1`
at the other frequencies.
-/
import TwoReflections.GlueIdentity
import FreeEnd.LowerBasis

namespace TwoReflections.Low

open Filter Topology Complex

lemma tendsto_ratio {a : ℂ} (ha : 0 < a.re) (c : ℂ) : Tendsto (fun p : ℝ => Gamma (a + p * c) / Gamma (a - p * c)) (𝓝[>] 0) (𝓝 1) := by
  have hne : ∀ n : ℕ, a ≠ -n := fun n h => by
    rw [h] at ha; simp at ha; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hG := (differentiableAt_Gamma a hne).continuousAt
  have h1 : Tendsto (fun p : ℝ => a + p * c) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun p : ℝ => a + p * c := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ => a - p * c) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun p : ℝ => a - p * c := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := (hG.tendsto.comp h1).div (hG.tendsto.comp h2) (Gamma_ne_zero hne)
  rw [div_self (Gamma_ne_zero hne)] at h3
  exact h3

lemma tendsto_gammaH {l : ℝ} (hl : 0 ≤ l) : Tendsto (Left.gammaH l) (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_ratio (a := (1 + l) / 2) (by simp; linarith) (I / 2)).congr fun p => ?_
  unfold Left.gammaH; congr 2 <;> ring

lemma tendsto_WV {J r : ℝ} (hJ : 0 ≤ J) (hr : 0 < r) : Tendsto (Left.gammaWV J r) (𝓝[>] 0) (𝓝 1) := by
  have h1 := tendsto_ratio (a := J + 1) (by simp; linarith) (-I)
  have h2 := tendsto_ratio (a := r) (by simpa) I
  have h3 := tendsto_ratio (a := 1 + r) (by simp; linarith) I
  have h4 := h1.mul (h2.mul h3)
  rw [one_mul, one_mul] at h4
  refine h4.congr fun p => ?_
  unfold Left.gammaWV
  rw [div_mul_div_comm]
  congr 2 <;> congr 1 <;> ring

/-- The limit of `H_a` at an integer. -/
def hs (a : ℤ) : ℤ := if 0 ≤ a then 1 else (-1) ^ a.natAbs

lemma tendsto_gammaH_int (a : ℤ) : Tendsto (Left.gammaH (a : ℝ)) (𝓝[>] 0) (𝓝 (hs a : ℂ)) := by
  unfold hs
  split_ifs with h
  · simpa using tendsto_gammaH (l := (a : ℝ)) (by exact_mod_cast h)
  · obtain ⟨b, rfl⟩ : ∃ b : ℤ, a = -b := ⟨-a, by ring⟩
    have h1 := (tendsto_gammaH (l := (b : ℝ)) (by exact_mod_cast (by omega : 0 ≤ b))).const_mul ((-1 : ℂ) ^ b)
    rw [mul_one] at h1
    have e : (((-1 : ℤ) ^ (-b).natAbs : ℤ) : ℂ) = (-1) ^ b := by
      push_cast
      rw [Int.natAbs_neg, ← zpow_natCast, Int.natAbs_of_nonneg (by omega)]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    push_cast
    exact (GlueId.gammaH_neg b hp).symm

lemma pow_natAbs (a : ℤ) : (-1 : ℤ) ^ a.natAbs = if a % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

open Classical in
lemma hs_mul {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hR : (lam - R) % 2 = 0) {a b : ℤ} (ha : 2 * a = -lam - R) (hb : 2 * b = -lam + R) :
    hs a * hs b = if FreeEnd.rightFree lam R then -1 else 1 := by
  unfold hs
  rw [pow_natAbs, pow_natAbs]
  have key : FreeEnd.rightFree lam R ↔ (a < 0 ∧ b < 0 ∧ (a + b) % 2 ≠ 0) ∨ (a < 0 ∧ 0 ≤ b ∧ a % 2 ≠ 0) := by
    unfold FreeEnd.rightFree
    split_ifs with h
    · constructor
      · rintro ⟨l, h1, h2⟩
        rcases abs_cases ((lam - 1) / 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h2 <;> omega
      · intro h1
        refine ⟨(R - 1) / 2, by omega, ?_⟩
        rcases abs_cases ((lam - 1) / 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] <;> omega
    · constructor
      · rintro ⟨j, h1⟩
        rcases abs_cases lam with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h1 <;> omega
      · intro h1
        rcases abs_cases lam with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3]
        · exact ⟨((R - lam - 2) / 4).toNat, by omega⟩
        · exact ⟨((R + lam - 2) / 4).toNat, by omega⟩
  by_cases h : FreeEnd.rightFree lam R
  · rw [ite_eq_left h]
    have := key.1 h
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right h]
    have := mt key.2 h
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The limit of the reflection coefficient.** -/
theorem tendsto_refl (S : ℕ) {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hR : (lam - R) % 2 = 0) :
    Tendsto (Right.reflRight S lam R) (𝓝[>] 0) (𝓝 ((FreeEnd.Lower.Basis.sg (FreeEnd.rightFree lam R) : ℝ) : ℂ)) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * a = -lam - R := ⟨(-lam - R) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 2 * b = -lam + R := ⟨(-lam + R) / 2, by omega⟩
  have ea : -((lam : ℝ) / 2) - (R : ℝ) / 2 = a := by
    have : (2 : ℝ) * a = -lam - R := by exact_mod_cast ha
    linarith
  have eb : -((lam : ℝ) / 2) + (R : ℝ) / 2 = b := by
    have : (2 : ℝ) * b = -lam + R := by exact_mod_cast hb
    linarith
  have h0 := hs_mul hR0 hR ha hb
  have h1 := (tendsto_gammaH_int a).mul (tendsto_gammaH_int b)
  rw [← Int.cast_mul, h0] at h1
  have h2 := (tendsto_WV (J := S / 2) (r := R / 2) (by positivity) (by positivity)).neg.div h1 (by split_ifs <;> norm_num)
  have e : (-1 : ℂ) / ((if FreeEnd.rightFree lam R then (-1 : ℤ) else 1 : ℤ) : ℂ) = ((FreeEnd.Lower.Basis.sg (FreeEnd.rightFree lam R) : ℝ) : ℂ) := by
    unfold FreeEnd.Lower.Basis.sg; split_ifs <;> norm_num
  rw [← e]
  refine h2.congr fun p => ?_
  unfold Right.reflRight
  rw [ea, eb]; rfl

end TwoReflections.Low
