/-
"Two Reflections at Fixed Common Spin", the left problem: existence and uniqueness for all signs of the charges (`left_exists_aux`).
-/
import TwoReflections.LeftUniqueShift

namespace TwoReflections.Left

open Complex

variable {S R : ℕ} {m dn : ℤ}

/-- A solution that is not zero. -/
def Ex (S : ℕ) (m dn : ℤ) (R : ℕ) (x : ℂ) : Prop := ∃ g, IsLeft S m dn R x g ∧ g ≠ 0

lemma ex_flipN {x : ℂ} (h : Ex S m dn R x) : Ex S m (-dn) R x := by
  obtain ⟨g, hg, h0⟩ := h
  refine ⟨_, flipN_isLeft hg, fun h1 => h0 (funext fun i => funext fun k => ?_)⟩
  by_cases hon : OnGrid S m dn i k
  · have e := snd_eq (S := S) (k := k) rfl
    have a := abs_le.1 hon.2.1
    push_cast at e
    exact (mul_eq_zero.1 (congrFun (congrFun h1 i) k)).resolve_left
      (flip_ne (c := 2 * k + S % 2 + dn + 2) (d := 2 * k + S % 2 - dn + 2) (by push_cast; linear_combination e) (by push_cast; linear_combination e) (by omega) (by omega))
  · exact hg.support _ _ hon

lemma ex_flipM {x : ℂ} (h : Ex S m dn R x) : Ex S (-m) dn R x := by
  obtain ⟨g, hg, h0⟩ := h
  refine ⟨_, flipM_isLeft hg, fun h1 => h0 (funext fun i => funext fun k => ?_)⟩
  by_cases hon : OnGrid S m dn i k
  · have a := abs_le.1 hon.1
    exact (mul_eq_zero.1 (congrFun (congrFun h1 i) k)).resolve_left
      (flip_ne (c := 2 * (i + m + 1)) (d := 2 * (i - m + 1)) (by push_cast; ring) (by push_cast; ring) (by omega) (by omega))
  · exact hg.support _ _ hon

/-- **Existence and uniqueness.** -/
theorem left_exists_aux (hpar : (dn - S) % 2 = 0) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p) :
    ∃ g, IsLeft S m dn R (p * I) g ∧ g ≠ 0 ∧ ∀ g', IsLeft S m dn R (p * I) g' → ∃ c : ℂ, g' = c • g := by
  have base : ∀ a b : ℕ, b % 2 = S % 2 → Ex S (-a) b R (p * I) := fun a b hb => by
    obtain ⟨C, h⟩ := left_solution_P (a := a) hb hR0 hRS hR p
    obtain ⟨g, h1, h2, -⟩ := h p hp le_rfl
    exact ⟨g, h1, h2⟩
  have sm : ∀ b : ℕ, b % 2 = S % 2 → Ex S m b R (p * I) := fun b hb => by
    rcases le_total m 0 with h | h
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      have := base a b hb
      rwa [← ha, neg_neg] at this
    · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h
      have := ex_flipM (base a b hb)
      rwa [← ha, neg_neg] at this
  have all : Ex S m dn R (p * I) := by
    rcases le_total 0 dn with h | h
    · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h
      subst hb
      exact sm b (by omega)
    · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      have := ex_flipN (sm b (by omega))
      rwa [← hb, neg_neg] at this
  obtain ⟨g, h1, h2⟩ := all
  refine ⟨g, h1, h2, fun g' h' => ?_⟩
  obtain ⟨c, hc⟩ := left_unique hR0 hp (by omega) hpar g g' h1 h' h2
  exact ⟨c, funext fun i => funext fun k => sub_eq_zero.1 (hc i k)⟩

end TwoReflections.Left
