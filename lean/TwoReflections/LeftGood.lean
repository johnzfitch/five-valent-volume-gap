/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: for every pattern there is a family of solutions with known first moments.

`FM` gives the first moments up to a factor `b p` that does not depend on the sign `s`, and a lower bound that holds down to `p = 0`. `exists_good` goes from the
patterns that begin at one site to all others by shifts and by the change of the sign of `n`.
-/
import TwoReflections.LeftFirstRow
import TwoReflections.LeftBaseFam

namespace TwoReflections.Left

open Complex

variable {S : ℕ} {m dn i k u v : ℤ} {G : ℂ → Fun} {P : ℝ}

/-- `y = r - s x`. -/
noncomputable def yv (S : ℕ) (s : ℂ) (p : ℝ) : ℂ := S / 2 - s * (p * I)

lemma yv_im {s : ℂ} {p : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p) : (yv S s p).im ≠ 0 := by
  have h2 : ((S : ℂ) / 2).im = 0 := by
    have : (S : ℂ) / 2 = ((S / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ofReal_im]
  rcases hs with rfl | rfl <;> simp [yv, h2, hp.ne']

/-- The first moments of a family, up to a factor that does not depend on the sign. -/
def FM (S : ℕ) (m dn : ℤ) (P : ℝ) (G : ℂ → Fun) : Prop := ∀ u v k, Row S m dn u v k → ∃ (b : ℝ → ℂ) (c₀ : ℝ), 0 < c₀ ∧ ∀ p : ℝ, 0 < p → p ≤ P → ∀ s : ℂ, (s = 1 ∨ s = -1) →
  moment s (G (p * I)) k * (pairGamma (S / 2) u (yv S s p) * pairGamma (S / 2) v (yv S s p)) =
    s ^ ((S + S % 2) / 2) * b p * (pairGamma (S / 2) (-|(u : ℝ)|) (yv S s p) * pairGamma (S / 2) (-|(v : ℝ)|) (yv S s p)) ∧ c₀ ≤ ‖moment s (G (p * I)) k‖

lemma row_exists (hpar : (dn - S) % 2 = 0) : ∃ u v k, Row S m dn u v k := by
  refine ⟨(S + 2 * m + dn) / 2, (S + 2 * m - dn) / 2, (|(S + 2 * m + dn) / 2| + |(S + 2 * m - dn) / 2| - S % 2) / 2, by omega, by omega, ?_⟩
  have : (|(S + 2 * m + dn) / 2| + |(S + 2 * m - dn) / 2| - S % 2) % 2 = 0 := by
    rcases abs_cases ((S + 2 * m + dn) / 2) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases ((S + 2 * m - dn) / 2) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> omega
  omega

/-- A linear factor. -/
lemma lin_low {s : ℂ} {p : ℝ} (hs : s = 1 ∨ s = -1) (a : ℝ) : |a| ≤ ‖(a : ℂ) - s * (p * I)‖ ∧ (a = 0 → ‖(a : ℂ) - s * (p * I)‖ = |p|) := by
  constructor
  · have : ((a : ℂ) - s * (p * I)).re = a := by rcases hs with rfl | rfl <;> simp
    calc |a| = |((a : ℂ) - s * (p * I)).re| := by rw [this]
      _ ≤ _ := abs_re_le_norm _
  · rintro rfl
    rcases hs with rfl | rfl <;> simp

/-- One of the polynomials of a shift, away from its zeros and at a zero. -/
lemma poly_low (hS : 0 < S) (w : ℤ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ) (s : ℂ), 0 < p → (s = 1 ∨ s = -1) →
    ((w + 1 = S ∨ w = -1) → c * p ≤ ‖stepPoly (S / 2) w (yv S s p)‖) ∧ (¬(w + 1 = S ∨ w = -1) → c ≤ ‖stepPoly (S / 2) w (yv S s p)‖) := by
  have e : ∀ (p : ℝ) (s : ℂ), stepPoly (S / 2) w (yv S s p) = ((((S : ℝ) - 1 - w : ℝ) : ℂ) - s * (p * I)) / 2 * ((((-1 : ℝ) - w : ℝ) : ℂ) - s * (p * I)) / 2 := fun p s => by
    rw [stepPoly, yv]; push_cast; ring
  have n : ∀ (p : ℝ) (s : ℂ), ‖stepPoly (S / 2) w (yv S s p)‖ = ‖(((S : ℝ) - 1 - w : ℝ) : ℂ) - s * (p * I)‖ * ‖(((-1 : ℝ) - w : ℝ) : ℂ) - s * (p * I)‖ / 4 := fun p s => by
    rw [e, norm_div, norm_mul, norm_div]; norm_num; ring
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  by_cases h1 : w + 1 = S
  · have a1 : (S : ℝ) - 1 - w = 0 := by have : (w : ℝ) + 1 = S := by exact_mod_cast h1
                                        linarith
    have a2 : (-1 : ℝ) - w = -S := by linarith
    refine ⟨S / 4, by positivity, fun p s hp hs => ⟨fun _ => ?_, fun h => absurd (.inl h1) h⟩⟩
    have l1 := (lin_low (p := p) hs ((S : ℝ) - 1 - w)).2 a1
    have l2 := (lin_low (p := p) hs ((-1 : ℝ) - w)).1
    rw [a2, abs_neg, abs_of_pos hS'] at l2
    rw [n, l1, abs_of_pos hp, a2]
    nlinarith
  by_cases h2 : w = -1
  · have a1 : (-1 : ℝ) - w = 0 := by rw [h2]; push_cast; ring
    have a2 : (S : ℝ) - 1 - w = S := by rw [h2]; push_cast; ring
    refine ⟨S / 4, by positivity, fun p s hp hs => ⟨fun _ => ?_, fun h => absurd (.inr h2) h⟩⟩
    have l1 := (lin_low (p := p) hs ((-1 : ℝ) - w)).2 a1
    have l2 := (lin_low (p := p) hs ((S : ℝ) - 1 - w)).1
    rw [a2, abs_of_pos hS'] at l2
    rw [n, l1, abs_of_pos hp, a2]
    nlinarith
  · have a1 : (S : ℝ) - 1 - w ≠ 0 := fun h => h1 (by exact_mod_cast (by linarith : (w : ℝ) + 1 = S))
    have a2 : (-1 : ℝ) - w ≠ 0 := fun h => h2 (by exact_mod_cast (by linarith : (w : ℝ) = -1))
    refine ⟨|(S : ℝ) - 1 - w| * |(-1 : ℝ) - w| / 4, by positivity, fun p s hp hs => ⟨fun h => absurd h (by tauto), fun _ => ?_⟩⟩
    rw [n]
    have := mul_le_mul (lin_low (p := p) hs ((S : ℝ) - 1 - w)).1 (lin_low (p := p) hs ((-1 : ℝ) - w)).1 (abs_nonneg _) (norm_nonneg _)
    linarith

/-- The factor of one shift. -/
lemma stepQ_low (hS : 0 < S) (u : ℤ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ) (s : ℂ), 0 < p → (s = 1 ∨ s = -1) →
    ((u + 1 = S ∨ u = -1) → c * p ≤ ‖stepQ S u (yv S s p)‖) ∧ (¬(u + 1 = S ∨ u = -1) → c ≤ ‖stepQ S u (yv S s p)‖) := by
  rcases lt_trichotomy u (-1) with h | h | h
  · refine ⟨1, one_pos, fun p s _ _ => ⟨fun h1 => absurd h1 (by omega), fun _ => ?_⟩⟩
    rw [stepQ, ite_eq_right (by omega), ite_eq_right (by omega), norm_one]
  · obtain ⟨c, hc, H⟩ := poly_low hS (-1)
    refine ⟨c, hc, fun p s hp hs => ⟨fun _ => ?_, fun h1 => absurd (.inr h) h1⟩⟩
    rw [stepQ, ite_eq_right (by omega), ite_eq_left h]
    have := (H p s hp hs).1 (.inr rfl)
    push_cast at this
    exact this
  · obtain ⟨c, hc, H⟩ := poly_low hS u
    obtain ⟨c', hc', H'⟩ := poly_low hS (-u - 2)
    refine ⟨c * c', by positivity, fun p s hp hs => ?_⟩
    have h2 := (H' p s hp hs).2 (by omega)
    push_cast at h2
    rw [stepQ, ite_eq_left (by omega), norm_mul]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have := mul_le_mul ((H p s hp hs).1 h1) h2 hc'.le (norm_nonneg _)
      linarith
    · exact mul_le_mul ((H p s hp hs).2 h1) h2 hc'.le (norm_nonneg _)

/-- The factor of one shift and the Gamma functions. -/
lemma stepQ_gamma (u : ℤ) {y : ℂ} (hy : y.im ≠ 0) : stepQ S u y * pairGamma (S / 2) ((u + 2 : ℤ) : ℝ) y * pairGamma (S / 2) (-|(u : ℝ)|) y =
    pairGamma (S / 2) u y * pairGamma (S / 2) (-|((u + 2 : ℤ) : ℝ)|) y := by
  rcases lt_trichotomy u (-1) with h | h | h
  · have h1 : (u : ℝ) ≤ 0 := by exact_mod_cast (by omega : u ≤ 0)
    have h2 : ((u + 2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : u + 2 ≤ 0)
    rw [stepQ, ite_eq_right (by omega), ite_eq_right (by omega), abs_of_nonpos h1, abs_of_nonpos h2, neg_neg, neg_neg]; ring
  · subst h
    have := pairGamma_step hy (S / 2) (-1)
    rw [show (-1 : ℝ) + 2 = 1 by norm_num] at this
    rw [stepQ, ite_eq_right (by omega), ite_eq_left rfl]
    norm_num
    rw [← this]
    exact .inl rfl
  · have h1 : (0 : ℝ) ≤ u := by exact_mod_cast (by omega : 0 ≤ u)
    have h2 : (0 : ℝ) ≤ ((u + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ u + 2)
    have e1 := pairGamma_step hy (S / 2) u
    have e2 := pairGamma_step hy (S / 2) (-u - 2)
    rw [show -(u : ℝ) - 2 + 2 = -u by ring] at e2
    rw [stepQ, ite_eq_left (by omega), abs_of_nonneg h1, abs_of_nonneg h2, e1]
    push_cast
    rw [show -((u : ℝ) + 2) = -u - 2 by ring, e2]; ring

end TwoReflections.Left
