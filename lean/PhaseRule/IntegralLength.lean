/-
Functions of `c` with an effective length: `a / f(c) = log (1 / c²) + s + o(1)`. The first level of each pattern has one, where `a` is the first
limit and `s` the slope of the phase of the first record. The second term and the comparison of two levels follow.
-/
import PhaseRule.Main
import FreeEnd.RulesFirst

namespace PhaseRule.IntegralLength

open HalfStrip FreeEnd FixedDifferences Filter Topology

/-- `a / f(c) - L → s` for `c → 0`, with `a > 0`. -/
def HasLength (f : ℝ → ℝ) (a s : ℝ) : Prop := 0 < a ∧ Tendsto (fun c => a / f c - len c) (𝓝[>] 0) (𝓝 s)

variable {f g : ℝ → ℝ} {a s b t : ℝ}

theorem HasLength.congr (h : HasLength f a s) (hfg : ∀ c, 0 < c → f c = g c) : HasLength g a s :=
  ⟨h.1, h.2.congr' (by filter_upwards [self_mem_nhdsWithin] with c hc; rw [hfg c hc])⟩

theorem HasLength.atTop (h : HasLength f a s) : Tendsto (fun c => a / f c) (𝓝[>] 0) atTop :=
  (Rule.len_atTop.atTop_add h.2).congr fun c => by ring

theorem HasLength.pos (h : HasLength f a s) : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < f c := by
  filter_upwards [h.atTop.eventually_gt_atTop 0] with c hc
  exact (div_pos_iff_of_pos_left h.1).1 hc

/-- `L f(c) / a → 1`. -/
theorem HasLength.ratio (h : HasLength f a s) : Tendsto (fun c => len c / (a / f c)) (𝓝[>] 0) (𝓝 1) := by
  have h1 := (h.2.div_atTop h.atTop).const_sub 1
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.atTop.eventually_gt_atTop 0] with c hc
  rw [sub_div, div_self hc.ne']
  ring

theorem HasLength.limit (h : HasLength f a s) : Tendsto (fun c => len c * f c) (𝓝[>] 0) (𝓝 a) := by
  have h1 := h.ratio.const_mul a
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [h.pos] with c hc
  have := h.1.ne'
  field_simp

/-- The second term: `L² (f - a / L) → -a s`. -/
theorem HasLength.second (h : HasLength f a s) : Tendsto (fun c => len c ^ 2 * (f c - a / len c)) (𝓝[>] 0) (𝓝 (-(a * s))) := by
  have h1 := (h.2.mul h.ratio).const_mul (-a)
  rw [mul_one, neg_mul] at h1
  refine h1.congr' ?_
  filter_upwards [h.pos, Rule.len_atTop.eventually_gt_atTop 0] with c hc hL
  have := h.1.ne'
  field_simp
  ring

/-- Different limits decide a comparison. -/
theorem eventually_lt_of_limit (hf : Tendsto (fun c => len c * f c) (𝓝[>] 0) (𝓝 a)) (hg : Tendsto (fun c => len c * g c) (𝓝[>] 0) (𝓝 b))
    (hab : a < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < g c := by
  filter_upwards [hf.eventually_lt hg hab, Rule.len_atTop.eventually_gt_atTop 0] with c hc hL
  exact lt_of_mul_lt_mul_left hc hL.le

/-- At equal limits the larger length has the smaller level. -/
theorem HasLength.lt (hf : HasLength f a s) (hg : HasLength g a t) (hst : t < s) : ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < g c := by
  filter_upwards [hg.2.eventually_lt hf.2 hst, hf.pos, hg.pos] with c hc h1 h2
  have h3 : a / g c < a / f c := by linarith
  exact (div_lt_div_iff_of_pos_left hf.1 h2 h1).1 h3

variable {m dn : ℕ} {lam : ℤ}

/-- The estimate of the first level with the error `O(L⁻²)`, if the first record is alone. -/
theorem first_estimate (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q₀ : ℕ × ℕ}
    (h : ∀ q, IsRecord dn q → beta m dn lam q = endLevel m dn lam 0 → q = q₀) : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
      |endLevel m dn lam 0 / sigma m (dn / 2) lam (Even dn) c 0 - (len c + slope m dn lam q₀.1)| ≤ C / len c ^ 2 := by
  obtain ⟨q, -, h1, h2, h3⟩ := PhaseRule.effective_length hpar hmn
  obtain rfl : q 0 = q₀ := h _ (by have : q 0 ∈ Set.range q := ⟨0, rfl⟩; rwa [h1] at this) (h2 0)
  rw [← h2 0]
  exact h3 0

theorem hasLength_of_estimate (ha : 0 < a) (h : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀, |a / f c - (len c + s)| ≤ C / len c ^ 2) :
    HasLength f a s := by
  obtain ⟨C, c₀, hc₀, h⟩ := h
  refine ⟨ha, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp Rule.len_atTop))
  filter_upwards [Ioo_mem_nhdsGT hc₀] with c hc
  rw [Real.norm_eq_abs, show a / f c - len c - s = a / f c - (len c + s) by ring]
  exact h c hc

/-- Half-odd common spin. -/
theorem estimate_half (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |beta m dn lam (1, 0) / sigma m (dn / 2) lam (Even dn) c 0 - (len c + slope m dn lam 1)| ≤ C / len c ^ 2 := by
  have h := first_estimate (m := m) (q₀ := (1, 0)) hpar (fun h => absurd h (Nat.not_even_iff_odd.2 hdn)) fun q hq h => by
    by_contra h'
    exact (RulesFirst.beta_one_lt hpar hdn hq h').ne' (h.trans (RulesFirst.endLevel_half hpar hdn))
  rwa [RulesFirst.endLevel_half hpar hdn] at h

/-- Integral common spin with the first limit `π`. -/
theorem estimate_int (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (hmn : 2 * m ≤ dn) (h1 : Xor (dn = 2 * m ∧ m ≠ 0) (lam = 0)) :
    ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
      |Real.pi / sigma m (dn / 2) lam (Even dn) c 0 - (len c + slope m dn lam 2)| ≤ C / len c ^ 2 := by
  classical
  have h2 : beta m dn lam (2, 0) = Real.pi := by rw [RulesFirst.beta_two hpar hdn hmn, ite_eq_left h1]
  have h := first_estimate (m := m) (q₀ := (2, 0)) hpar (fun _ => hmn) fun q hq h => by
    by_contra h'
    exact ((RulesFirst.beta_two_le hpar hdn hmn hq h').2 h2).ne' (h.trans ((RulesFirst.endLevel_int hpar hdn hmn).trans h2))
  rwa [RulesFirst.endLevel_int hpar hdn hmn, h2] at h

end PhaseRule.IntegralLength
