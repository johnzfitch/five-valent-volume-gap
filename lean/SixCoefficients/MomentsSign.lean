/-
"Six Coefficients of One Level", the proof of Lemma 4.1: changes of sign, without counting zeros.

* `Alt n f a ε`: there are `n + 1` points after `a` at which `f` has the strict signs `ε, -ε, ε, …`.
* `Alt.rolle`: the mean value theorem takes an alternation of `f` to one of `f'` that is shorter by one.
* `exists_roots`: a function without a long alternation is made one-signed by a polynomial with few roots.
* `laplaceSum L q t = Σ_{(x, y) ∈ L} ∫_x^y q(u) e^{-ut} du`; `not_alt_laplaceSum`: it changes sign at most as often as
  the weight, that is `q` with the orientations of the intervals.
* `exists_separation`: for `N` nondegenerate pairs sorted in both entries, `N - 1` points separate the orientations.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SixCoefficients

open Set MeasureTheory

/-! ### Alternations -/

/-- There are points `a < t₀ < … < tₙ` with `ε f(t₀) > 0`, `-ε f(t₁) > 0`, and so on. -/
def Alt : ℕ → (ℝ → ℝ) → ℝ → ℝ → Prop
  | 0, f, a, ε => ∃ t, a < t ∧ 0 < ε * f t
  | n + 1, f, a, ε => ∃ t, a < t ∧ 0 < ε * f t ∧ Alt n f t (-ε)

variable {f g : ℝ → ℝ}

lemma Alt.mono {n : ℕ} {a b ε : ℝ} (hab : b ≤ a) (h : Alt n f a ε) : Alt n f b ε := by
  cases n with
  | zero => obtain ⟨t, h1, h2⟩ := h; exact ⟨t, hab.trans_lt h1, h2⟩
  | succ n => obtain ⟨t, h1, h2⟩ := h; exact ⟨t, hab.trans_lt h1, h2⟩

/-- A positive factor does not change the signs. -/
lemma Alt.of_pos_mul {c : ℝ → ℝ} (hc : ∀ t, 0 < c t) : ∀ {n : ℕ} {a ε : ℝ},
    Alt n (fun t => c t * f t) a ε → Alt n f a ε
  | 0, a, ε, ⟨t, h1, h2⟩ => ⟨t, h1, by
      rw [mul_left_comm] at h2; exact pos_of_mul_pos_right h2 (hc t).le⟩
  | n + 1, a, ε, ⟨t, h1, h2, h3⟩ => ⟨t, h1, by
      rw [mul_left_comm] at h2; exact pos_of_mul_pos_right h2 (hc t).le, Alt.of_pos_mul hc h3⟩

lemma exists_deriv_sign (hf : ∀ t, HasDerivAt f (g t) t) {a b ε : ℝ} (hab : a < b) (ha : 0 < ε * f a)
    (hb : 0 < -ε * f b) : ∃ t, a < t ∧ t < b ∧ 0 < -ε * g t := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f g hab (fun t _ => (hf t).continuousAt.continuousWithinAt)
    fun t _ => hf t
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [h, mul_div_assoc']
  exact div_pos (by linarith) (sub_pos.2 hab)

/-- **Rolle's theorem for alternations.** -/
lemma Alt.rolle (hf : ∀ t, HasDerivAt f (g t) t) : ∀ {n : ℕ} {a ε : ℝ}, 0 < ε * f a → Alt n f a (-ε) →
    Alt n g a (-ε)
  | 0, a, ε, h0, ⟨t, h1, h2⟩ => by
      obtain ⟨s, h3, -, h4⟩ := exists_deriv_sign hf h1 h0 h2
      exact ⟨s, h3, h4⟩
  | n + 1, a, ε, h0, ⟨t, h1, h2, h3⟩ => by
      obtain ⟨s, h4, h5, h6⟩ := exists_deriv_sign hf h1 h0 h2
      exact ⟨s, h4, h6, (Alt.rolle hf h2 h3).mono h5.le⟩

/-- A function with no alternation of `n + 1` points is made one-signed by a product of `n` linear factors. -/
lemma exists_roots (f : ℝ → ℝ) : ∀ (n : ℕ) (a ε : ℝ), ¬Alt n f a (-ε) →
    ∃ s : Multiset ℝ, s.card ≤ n ∧ (∀ r ∈ s, a ≤ r) ∧ ∀ t, a < t → 0 ≤ ε * f t * (s.map fun r => r - t).prod := by
  intro n
  induction n with
  | zero =>
    intro a ε h
    refine ⟨0, by simp, by simp, fun t ht => ?_⟩
    by_contra hc
    exact h ⟨t, ht, by simp at hc; linarith⟩
  | succ n ih =>
    intro a ε h
    by_cases hT : ({t | a < t ∧ 0 < -ε * f t} : Set ℝ).Nonempty
    · set T := {t | a < t ∧ 0 < -ε * f t} with hTd
      have hbd : BddBelow T := ⟨a, fun t ht => ht.1.le⟩
      have hac : a ≤ sInf T := le_csInf hT fun t ht => ht.1.le
      have hn : ¬Alt n f (sInf T) (- -ε) := fun hA => by
        have key : ∀ t₀, sInf T < t₀ → ∃ t ∈ T, t < t₀ := fun t₀ h0 => exists_lt_of_csInf_lt hT h0
        cases n with
        | zero =>
          obtain ⟨t₀, h1, h2⟩ := hA
          obtain ⟨t, ht, h3⟩ := key t₀ h1
          exact h ⟨t, ht.1, ht.2, t₀, h3, h2⟩
        | succ n =>
          obtain ⟨t₀, h1, h2⟩ := hA
          obtain ⟨t, ht, h3⟩ := key t₀ h1
          exact h ⟨t, ht.1, ht.2, t₀, h3, h2⟩
      obtain ⟨s, h1, h2, h3⟩ := ih _ _ hn
      refine ⟨sInf T ::ₘ s, by simpa using h1, ?_, fun t ht => ?_⟩
      · intro r hr
        rcases Multiset.mem_cons.1 hr with rfl | hr
        exacts [hac, hac.trans (h2 r hr)]
      · rw [Multiset.map_cons, Multiset.prod_cons]
        rcases lt_trichotomy t (sInf T) with hlt | rfl | hgt
        · have h4 : 0 ≤ ε * f t := by
            by_contra hc
            exact notMem_of_lt_csInf hlt hbd ⟨ht, by linarith⟩
          refine mul_nonneg h4 (mul_nonneg (by linarith) (Multiset.prod_nonneg fun z hz => ?_))
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
          linarith [h2 r hr]
        · simp
        · have h5 := mul_nonneg (h3 t hgt) (sub_nonneg.2 hgt.le)
          linarith
    · refine ⟨0, by simp, by simp, fun t ht => ?_⟩
      by_contra hc
      exact hT ⟨t, ht, by simp at hc; linarith⟩

/-! ### Laplace integrals over oriented intervals -/

/-- `Σ_{(x, y) ∈ L} ∫_x^y q(u) e^{-ut} du`. -/
noncomputable def laplaceSum (L : List (ℝ × ℝ)) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (L.map fun p => ∫ u in p.1..p.2, q u * Real.exp (-(u * t))).sum

lemma hasDerivAt_laplace {q : ℝ → ℝ} (hq : Continuous q) (r a b t : ℝ) :
    HasDerivAt (fun t => Real.exp (r * t) * ∫ u in a..b, q u * Real.exp (-(u * t)))
      (Real.exp (r * t) * ∫ u in a..b, (r - u) * q u * Real.exp (-(u * t))) t := by
  have hc : ∀ t, Continuous fun u => q u * Real.exp (-(u * t)) := fun t => by fun_prop
  have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b)
    (F := fun t u => q u * Real.exp (-(u * t))) (F' := fun t u => q u * (Real.exp (-(u * t)) * -u)) (x₀ := t)
    (bound := fun u => |q u| * (Real.exp (|u| * (|t| + 1)) * |u|)) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable) ((hc t).intervalIntegrable _ _)
    (by exact (by fun_prop : Continuous fun u => q u * (Real.exp (-(u * t)) * -u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u _ s hs => ?_)
    ((by fun_prop : Continuous fun u => |q u| * (Real.exp (|u| * (|t| + 1)) * |u|)).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun u _ s _ => ?_)).2
  · have h2 : HasDerivAt (fun t => Real.exp (r * t)) (Real.exp (r * t) * r) t := by
      simpa using ((hasDerivAt_id' t).const_mul r).exp
    refine (h2.mul h1).congr_deriv ?_
    rw [mul_assoc, ← mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hc t).const_mul r |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => q u * (Real.exp (-(u * t)) * -u)).intervalIntegrable _ _)]
    congr 2
    funext u
    ring
  · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, Real.abs_exp]
    gcongr
    have h3 : |s| ≤ |t| + 1 := by
      have := Metric.mem_ball.1 hs
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub s t]
    calc -(u * s) ≤ |u * s| := neg_le_abs _
      _ = |u| * |s| := abs_mul _ _
      _ ≤ _ := by gcongr
  · have h2 : HasDerivAt (fun t => Real.exp (-(u * t))) (Real.exp (-(u * s)) * -u) s := by
      simpa using ((hasDerivAt_id' s).const_mul u).neg.exp
    exact h2.const_mul (q u)

lemma hasDerivAt_laplaceSum (L : List (ℝ × ℝ)) {q : ℝ → ℝ} (hq : Continuous q) (r t : ℝ) :
    HasDerivAt (fun t => Real.exp (r * t) * laplaceSum L q t)
      (Real.exp (r * t) * laplaceSum L (fun u => (r - u) * q u) t) t := by
  induction L with
  | nil => simpa [laplaceSum] using hasDerivAt_const t (0 : ℝ)
  | cons p L ih =>
    have h := (hasDerivAt_laplace hq r p.1 p.2 t).add ih
    simp only [laplaceSum, List.map_cons, List.sum_cons, mul_add] at h ⊢
    exact h

lemma laplace_nonneg {q : ℝ → ℝ} {a b ε : ℝ} (h : ∀ u ∈ uIcc a b, 0 ≤ (b - a) * (ε * q u)) (t : ℝ) :
    0 ≤ ε * ∫ u in a..b, q u * Real.exp (-(u * t)) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg hab.le fun u hu => ?_
    have := nonneg_of_mul_nonneg_right (h u (by rwa [uIcc_of_le hab.le])) (sub_pos.2 hab)
    rw [← mul_assoc]; positivity
  · simp
  · rw [intervalIntegral.integral_symm, mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg hab.le fun u hu => ?_
    have h1 := h u (by rwa [uIcc_of_ge hab.le])
    have : 0 ≤ -ε * q u := by
      refine nonneg_of_mul_nonneg_right (a := a - b) (by linarith) (sub_pos.2 hab)
    rw [← mul_assoc]; positivity

/-- The Laplace integral changes sign at most as often as the weight. -/
lemma not_alt_laplaceSum (L : List (ℝ × ℝ)) (s : Multiset ℝ) : ∀ (q : ℝ → ℝ), Continuous q → ∀ ε : ℝ, ε ≠ 0 →
    (∀ p ∈ L, ∀ u ∈ uIcc p.1 p.2, 0 ≤ (p.2 - p.1) * (ε * (q u * (s.map fun r => r - u).prod))) →
      ∃ σ : ℝ, σ ≠ 0 ∧ ¬Alt s.card (laplaceSum L q) 0 (-σ) := by
  induction s using Multiset.induction with
  | empty =>
    intro q _ ε hε h
    refine ⟨ε, hε, ?_⟩
    rintro ⟨t, -, h2⟩
    have : 0 ≤ ε * laplaceSum L q t := by
      rw [laplaceSum, ← List.sum_map_mul_left]
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact laplace_nonneg (by simpa using h p hp) t
    linarith
  | cons r s ih =>
    intro q hq ε hε h
    obtain ⟨σ, hσ, h1⟩ := ih (fun u => (r - u) * q u) (by fun_prop) ε hε fun p hp u hu => by
      have := h p hp u hu
      rw [Multiset.map_cons, Multiset.prod_cons] at this
      convert this using 3
      ring
    refine ⟨-σ, neg_ne_zero.2 hσ, fun h2 => h1 ?_⟩
    rw [neg_neg, Multiset.card_cons] at h2
    obtain ⟨t, h3, h4, h5⟩ := h2
    have hpos : ∀ t : ℝ, 0 < Real.exp (r * t) := fun t => Real.exp_pos _
    have h5' : Alt s.card (fun t => Real.exp (r * t) * laplaceSum L q t) t (-σ) := by
      refine Alt.of_pos_mul (c := fun t => Real.exp (-(r * t))) (fun t => Real.exp_pos _) ?_
      convert h5 using 2 with t
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h6 := Alt.rolle (hasDerivAt_laplaceSum L hq r) (a := t) (ε := σ)
      (by rw [mul_left_comm]; exact mul_pos (hpos t) h4) h5'
    exact (Alt.of_pos_mul hpos h6).mono h3.le

/-! ### Separating the orientations -/

/-- For nondegenerate pairs sorted in both entries, as many points as there are pairs, minus one, separate the
intervals of opposite orientation. -/
lemma exists_separation (L : List (ℝ × ℝ)) : ∀ p₀ : ℝ × ℝ,
    (p₀ :: L).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) → (∀ p ∈ p₀ :: L, p.1 ≠ p.2) →
    ∃ (s : Multiset ℝ) (ε : ℝ), s.card ≤ L.length ∧ 0 < (p₀.2 - p₀.1) * ε ∧ (∀ r ∈ s, max p₀.1 p₀.2 ≤ r) ∧
      ∀ p ∈ p₀ :: L, ∀ u ∈ uIcc p.1 p.2, 0 ≤ (p.2 - p.1) * (ε * (s.map fun r => r - u).prod) := by
  induction L with
  | nil =>
    intro p₀ _ hne
    have h := sub_ne_zero.2 (hne p₀ (by simp)).symm
    refine ⟨0, p₀.2 - p₀.1, by simp, mul_self_pos.2 h, by simp, ?_⟩
    intro p hp u _
    obtain rfl : p = p₀ := by simpa using hp
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    exact mul_self_nonneg _
  | cons p₁ L ih =>
    intro p₀ hs hne
    obtain ⟨hs0, hs1⟩ := List.pairwise_cons.1 hs
    obtain ⟨s, ε, h1, h2, h3, h4⟩ := ih p₁ hs1 fun p hp => hne p (List.mem_cons_of_mem _ hp)
    have h01 := hs0 p₁ (by simp)
    have hm : max p₀.1 p₀.2 ≤ max p₁.1 p₁.2 := max_le_max h01.1 h01.2
    have hroot : ∀ u ∈ uIcc p₀.1 p₀.2, 0 ≤ (s.map fun r => r - u).prod := fun u hu =>
      Multiset.prod_nonneg fun z hz => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
        have hu2 : u ≤ max p₀.1 p₀.2 := hu.2
        linarith [h3 r hr]
    have hne0 := sub_ne_zero.2 (hne p₀ (by simp)).symm
    have hε : ε ≠ 0 := fun h => by simp [h] at h2
    rcases lt_or_gt_of_ne (mul_ne_zero hne0 hε) with h | h
    · refine ⟨max p₀.1 p₀.2 ::ₘ s, -ε, by simpa using h1, by linarith, ?_, ?_⟩
      · intro r hr
        rcases Multiset.mem_cons.1 hr with rfl | hr
        exacts [le_rfl, hm.trans (h3 r hr)]
      · intro p hp u hu
        rw [Multiset.map_cons, Multiset.prod_cons]
        rcases List.mem_cons.1 hp with rfl | hp
        · have := mul_nonneg (show 0 ≤ (p.2 - p.1) * -ε by linarith)
            (mul_nonneg (sub_nonneg.2 (show u ≤ max p.1 p.2 from hu.2)) (hroot u hu))
          linarith
        · have h5 := h4 p hp u hu
          have h6 : p₁.1 ≤ p.1 ∧ p₁.2 ≤ p.2 := by
            rcases List.mem_cons.1 hp with rfl | hp'
            exacts [⟨le_rfl, le_rfl⟩, (List.pairwise_cons.1 hs1).1 p hp']
          have h7 : max p₀.1 p₀.2 ≤ min p.1 p.2 := by
            rcases lt_or_gt_of_ne hε with he | he
            · have a1 : p₁.2 - p₁.1 < 0 := by nlinarith
              have a2 : 0 < p₀.2 - p₀.1 := by nlinarith
              refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith [h01.1, h01.2, h6.1, h6.2]
            · have a1 : 0 < p₁.2 - p₁.1 := by nlinarith
              have a2 : p₀.2 - p₀.1 < 0 := by nlinarith
              refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith [h01.1, h01.2, h6.1, h6.2]
          have h8 : 0 ≤ u - max p₀.1 p₀.2 := by linarith [show min p.1 p.2 ≤ u from hu.1]
          have := mul_nonneg h5 h8
          linarith
    · refine ⟨s, ε, h1.trans (by simp), h, fun r hr => hm.trans (h3 r hr), ?_⟩
      intro p hp u hu
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [← mul_assoc]; exact mul_nonneg h.le (hroot u hu)
      · exact h4 p hp u hu

end SixCoefficients
