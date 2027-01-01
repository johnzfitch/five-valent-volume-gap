/-
Counting with an error `e^{-ηL}` and with a finite list: singular values close to a list of functions of `L` that separate by powers of `1 / L` are all
the singular values. As `PhaseRule/RuleList.lean`, but the list of a finite matrix has zeros after its last member.
-/
import PhaseRule.RuleList
import HalfStrip.Defs

namespace TwoReflections.Count

open Filter Topology Set PhaseRule.Rule

/-! ### The levels of a matrix -/

section Level

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

lemma levelCount_pos {x : ℝ} (h : 0 < SquareRootGrowth.levelCount M x) : 0 < x := by
  unfold SquareRootGrowth.levelCount at h
  split_ifs at h with hM
  · obtain ⟨i, hi⟩ := Finset.card_pos.1 h
    have h1 := (Finset.mem_filter.1 hi).2
    exact h1.1.trans_le h1.2
  · exact absurd h (lt_irrefl _)

/-- The levels are increasing as long as they are positive. -/
lemma level_mono {i j : ℕ} (hij : i ≤ j) (h : 0 < HalfStrip.level M j) : HalfStrip.level M i ≤ HalfStrip.level M j := by
  unfold HalfStrip.level at h ⊢
  have hne : {x | j < SquareRootGrowth.levelCount M x}.Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty.1 h1, Real.sInf_empty] at h
    exact lt_irrefl _ h
  exact csInf_le_csInf ⟨0, fun x hx => (levelCount_pos (pos_of_gt hx)).le⟩ hne fun x hx => lt_of_le_of_lt hij hx

end Level

lemma eventually_small (C : ℝ) (n : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, C * Real.exp (-(η * L)) < a / L ^ n := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hη)
  have h2 := (h1.const_mul (C / η ^ n))
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const ha, eventually_gt_atTop 0] with L h3 h4
  rw [lt_div_iff₀ (by positivity)]
  simp only [Function.comp, id] at h3
  calc _ = C / η ^ n * ((η * L) ^ n * Real.exp (-(η * L))) := by rw [mul_pow]; field_simp
    _ < a := h3

/-- **The count.** -/
theorem count {ι : Type*} {l : Filter ι} {len : ι → ℝ} (hlen : Tendsto len l atTop) {σ : ι → ℕ → ℝ}
    (hσ : ∀ᶠ c in l, ∀ i j, i ≤ j → 0 < σ c j → σ c i ≤ σ c j)
    {Z : ℝ → ℕ → ℝ} {b : ℕ → ℝ} (hb0 : ∀ k, 0 < b k) (hb : Tendsto b atTop atTop) (hlim : ∀ k, Tendsto (fun L => L * Z L k) atTop (𝓝 (b k)))
    (hlow : ∀ k, Tendsto (fun c => len c * σ c k) l (𝓝 (b k))) (hsep : ∀ i j, i < j → Sep Z i j)
    (hex : ∀ k, ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ c in l, ∃ j, |σ c j - Z (len c) k| ≤ C * Real.exp (-(η * len c))) (i : ℕ) :
    (∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ c in l, |σ c i - Z (len c) i| ≤ C * Real.exp (-(η * len c))) ∧ ∀ᶠ c in l, σ c i < σ c (i + 1) := by
  obtain ⟨K, hK, hstep⟩ := exists_step hb (i + 1)
  choose η hη C hNC using hex
  -- the chosen singular values are positive
  have h0 : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), ∀ j, |σ c j - Z (len c) k| ≤ C k * Real.exp (-(η k * len c)) → 0 < σ c j := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [((hlim k).comp hlen).eventually_const_lt (show b k / 2 < b k by linarith [hb0 k]), hlen.eventually_gt_atTop 0,
      hlen.eventually (eventually_small (C k) 1 (hη k) (half_pos (hb0 k)))] with c h1 h2 h3 j h4
    have h5 := (abs_le.1 h4).1
    simp only [Function.comp] at h1
    rw [pow_one, lt_div_iff₀ h2] at h3
    refine pos_of_mul_pos_right (b := σ c j) (a := len c) ?_ h2.le
    nlinarith
  -- they are ordered
  have h1 : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), k < k' → ∀ j j',
      |σ c j - Z (len c) k| ≤ C k * Real.exp (-(η k * len c)) →
      |σ c j' - Z (len c) k'| ≤ C k' * Real.exp (-(η k' * len c)) → σ c j < σ c j' := by
    rw [Filter.eventually_all_finset]
    intro k _
    rw [Filter.eventually_all_finset]
    intro k' _
    by_cases hkk : k < k'
    · obtain ⟨n, a, ha, h2⟩ := hsep k k' hkk
      filter_upwards [hlen.eventually h2, hlen.eventually (eventually_small (C k) n (hη k) (half_pos ha)),
        hlen.eventually (eventually_small (C k') n (hη k') (half_pos ha))] with c h3 h4 h5 _ j j' h6 h7
      have h8 := (abs_le.1 h6).2
      have h9 := (abs_le.1 h7).1
      have h10 : a / 2 / len c ^ n + a / 2 / len c ^ n = a / len c ^ n := by ring
      linarith
    · exact Eventually.of_forall fun c h => absurd h hkk
  -- the last one is below the next level
  have h2 : ∀ᶠ c in l, ∀ j, |σ c j - Z (len c) K| ≤ C K * Real.exp (-(η K * len c)) → σ c j < σ c (K + 1) := by
    have h3 : 0 < (b (K + 1) - b K) / 4 := by linarith
    filter_upwards [(hlow (K + 1)).eventually_const_lt (show b (K + 1) - (b (K + 1) - b K) / 4 < b (K + 1) by linarith),
      ((hlim K).comp hlen).eventually_lt_const (show b K < b K + (b (K + 1) - b K) / 4 by linarith),
      hlen.eventually (eventually_small (C K) 1 (hη K) h3), hlen.eventually_gt_atTop 0] with c h4 h5 h6 h7 j h8
    have h9 := (abs_le.1 h8).2
    rw [pow_one, lt_div_iff₀ h7] at h6
    simp only [Function.comp] at h5
    have h10 := mul_le_mul_of_nonneg_left h9 h7.le
    refine lt_of_mul_lt_mul_left ?_ h7.le
    nlinarith
  have hall : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), |σ c k - Z (len c) k| ≤ C k * Real.exp (-(η k * len c)) := by
    have h3 : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), ∃ j, |σ c j - Z (len c) k| ≤ C k * Real.exp (-(η k * len c)) :=
      (Filter.eventually_all_finset _).2 fun k _ => hNC k
    filter_upwards [h0, h1, h2, h3, hσ] with c h0 h1 h2 h3 hσ
    choose! f hf using h3
    have hrefl : ∀ i j, 0 < σ c i → σ c i < σ c j → i < j := fun i j h4 h5 => by
      by_contra h6
      exact absurd (hσ j i (not_lt.1 h6) h4) (not_le.2 h5)
    have hmono : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), k < k' → f k < f k' := fun k hk k' hk' h =>
      hrefl _ _ (h0 k hk _ (hf k hk)) (h1 k hk k' hk' h _ _ (hf k hk) (hf k' hk'))
    have hK' : f K < K + 1 := hrefl _ _ (h0 K (by simp) _ (hf K (by simp))) (h2 _ (hf K (by simp)))
    have hge : ∀ k ≤ K, k ≤ f k := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        have h4 := hmono k (Finset.mem_range.2 (by omega)) (k + 1) (Finset.mem_range.2 (by omega)) (Nat.lt_succ_self k)
        have := ih (by omega)
        omega
    have hle : ∀ d ≤ K, f (K - d) ≤ K - d := fun d => by
      induction d with
      | zero => exact fun _ => by simpa using Nat.lt_succ_iff.1 hK'
      | succ d ih =>
        intro hd
        have h4 := hmono (K - (d + 1)) (Finset.mem_range.2 (by omega)) (K - d) (Finset.mem_range.2 (by omega)) (by omega)
        have := ih (by omega)
        omega
    intro k hk
    have hk' : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
    have h4 := hle (K - k) (by omega)
    rw [Nat.sub_sub_self hk'] at h4
    have h5 := hf k hk
    rwa [le_antisymm h4 (hge k hk')] at h5
  refine ⟨⟨η i, hη i, C i, hall.mono fun c h => h i (Finset.mem_range.2 (by omega))⟩, ?_⟩
  filter_upwards [hall, h1] with c h3 h4
  exact h4 i (Finset.mem_range.2 (by omega)) (i + 1) (Finset.mem_range.2 (by omega)) (Nat.lt_succ_self i) i (i + 1)
    (h3 i (Finset.mem_range.2 (by omega))) (h3 (i + 1) (Finset.mem_range.2 (by omega)))

end TwoReflections.Count
