/-
"The Three Pairings on One State" (`pairings.tex`), the wave: the reflection coefficient at the open end tends to `1` or to `-1` at frequency zero (`refl_limit`).
-/
import TwoReflections.RightDefs

namespace ThreePairings.Wave

open Filter Topology Complex TwoReflections

/-- The quotient `Γ(x + ip/2) / Γ(x - ip/2)`. -/
noncomputable def rat (x p : ℝ) : ℂ := Gamma (x + p / 2 * I) / Gamma (x - p / 2 * I)

lemma ne_neg {x p : ℝ} (hp : 0 < p) (s : ℝ) (hs : s ≠ 0) : (x : ℂ) + s * (p / 2 * I) ≠ 0 := fun h => by
  have := congrArg im h
  simp at this
  rcases this with h | h
  · exact hs h
  · exact hp.ne' h

/-- For a positive real part the quotient tends to one. -/
lemma rat_pos {x : ℝ} (hx : 0 < x) (s : ℝ) : Tendsto (fun p : ℝ => Gamma (x + p * s * I) / Gamma (x - p * s * I)) (𝓝[>] 0) (𝓝 1) := by
  have h0 : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg re h
    simp at this
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hc : ContinuousAt Gamma (x : ℂ) := (differentiableAt_Gamma _ h0).continuousAt
  have hne : Gamma (x : ℂ) ≠ 0 := Gamma_ne_zero h0
  have h1 : Tendsto (fun p : ℝ => (x : ℂ) + p * s * I) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun p : ℝ => (x : ℂ) + p * s * I := by fun_prop
    have h := this.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ => (x : ℂ) - p * s * I) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun p : ℝ => (x : ℂ) - p * s * I := by fun_prop
    have h := this.tendsto 0
    simp only [ofReal_zero, zero_mul, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have := (hc.tendsto.comp h1).div (hc.tendsto.comp h2) hne
  rwa [div_self hne] at this

/-- At every real number the quotient tends to `1` or to `-1`. -/
lemma rat_limit (n : ℕ) : ∀ x : ℝ, 0 < x + n → ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ Tendsto (rat x) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨1, Or.inl rfl, ?_⟩
    have := rat_pos (by simpa using hx : 0 < x) (1 / 2)
    rw [ofReal_one]
    refine this.congr fun p => ?_
    unfold rat; push_cast; congr 3 <;> ring
  | succ n ih =>
    intro x hx
    obtain ⟨a, ha, h⟩ := ih (x + 1) (by push_cast at hx; linarith)
    have hrec : ∀ᶠ p in 𝓝[>] (0 : ℝ), rat (x + 1) p * (((x : ℂ) - p / 2 * I) / (x + p / 2 * I)) = rat x p := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : 0 < p := hp
      have n1 : (x : ℂ) + p / 2 * I ≠ 0 := by simpa using ne_neg (x := x) hp' 1 one_ne_zero
      have n2 : (x : ℂ) - p / 2 * I ≠ 0 := by simpa [sub_eq_add_neg] using ne_neg (x := x) hp' (-1) (by norm_num)
      unfold rat
      have e1 : ((x + 1 : ℝ) : ℂ) + p / 2 * I = ((x : ℂ) + p / 2 * I) + 1 := by push_cast; ring
      have e2 : ((x + 1 : ℝ) : ℂ) - p / 2 * I = ((x : ℂ) - p / 2 * I) + 1 := by push_cast; ring
      rw [e1, e2, Gamma_add_one _ n1, Gamma_add_one _ n2]
      clear e1 e2
      generalize (x : ℂ) + p / 2 * I = u at n1 ⊢
      generalize (x : ℂ) - p / 2 * I = v at n2 ⊢
      by_cases h3 : Gamma v = 0
      · rw [h3]; simp
      · field_simp
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨-a, by rcases ha with rfl | rfl <;> simp, ?_⟩
      have h4 : Tendsto (fun p : ℝ => (((0 : ℝ) : ℂ) - p / 2 * I) / (((0 : ℝ) : ℂ) + p / 2 * I)) (𝓝[>] 0) (𝓝 (-1)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp)
        rw [ofReal_zero, zero_sub, zero_add, neg_div, div_self (mul_ne_zero (div_ne_zero hp' two_ne_zero) I_ne_zero)]
      have := (h.mul h4).congr' hrec
      rw [show ((-a : ℝ) : ℂ) = a * -1 by push_cast; ring]
      exact this
    · refine ⟨a, ha, ?_⟩
      have hx1 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0
      have h4 : Tendsto (fun p : ℝ => ((x : ℂ) - p / 2 * I) / ((x : ℂ) + p / 2 * I)) (𝓝[>] 0) (𝓝 1) := by
        have : ContinuousAt (fun p : ℝ => ((x : ℂ) - p / 2 * I) / ((x : ℂ) + p / 2 * I)) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hx1)
        have h := this.tendsto
        simp only [ofReal_zero, zero_div, zero_mul, sub_zero, add_zero, div_self hx1] at h
        exact h.mono_left nhdsWithin_le_nhds
      have := (h.mul h4).congr' hrec
      rwa [mul_one] at this

lemma gammaH_limit (l : ℝ) : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ Tendsto (Left.gammaH l) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-((1 + l) / 2))
  obtain ⟨a, ha, h⟩ := rat_limit n ((1 + l) / 2) (by linarith)
  refine ⟨a, ha, h.congr fun p => ?_⟩
  unfold rat Left.gammaH; push_cast; congr 2 <;> ring

lemma gammaWV_limit {J r : ℝ} (hJ : 0 ≤ J) (hr : 0 < r) : Tendsto (Left.gammaWV J r) (𝓝[>] 0) (𝓝 1) := by
  have h1 := rat_pos (x := J + 1) (by linarith) (-1)
  have h2 := rat_pos hr 1
  have h3 := rat_pos (x := 1 + r) (by linarith) 1
  have h := h1.mul (h2.mul h3)
  rw [one_mul, one_mul] at h
  refine h.congr fun p => ?_
  unfold Left.gammaWV
  rw [div_mul_div_comm]
  push_cast
  congr 1 <;> [congr 2 <;> ring_nf; congr 2 <;> ring_nf]

/-- **The reflection coefficient at frequency zero.** -/
theorem refl_limit (S : ℕ) (lam : ℤ) {R : ℕ} (hR : 0 < R) : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ Tendsto (Right.reflRight S lam R) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  obtain ⟨a, ha, h1⟩ := gammaH_limit (-(lam / 2) - R / 2)
  obtain ⟨a', ha', h2⟩ := gammaH_limit (-(lam / 2) + R / 2)
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h3 := gammaWV_limit (J := (S : ℝ) / 2) (r := (R : ℝ) / 2) (by positivity) (by positivity)
  have hne : (a : ℂ) * a' ≠ 0 := by rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> simp
  refine ⟨-1 / (a * a'), ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> norm_num
  · have := h3.neg.div (h1.mul h2) hne
    push_cast
    exact this

end ThreePairings.Wave
