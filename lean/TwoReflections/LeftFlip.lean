/-
"Two Reflections at Fixed Common Spin", the left problem: the signs of the two charges.

The rational gauge depends on the signs of `m` and `n`. The factors `(t + n)! / (t - n)!` and `(ℓ + m)! / (ℓ - m)!` change them.
-/
import TwoReflections.LeftFamStep

namespace TwoReflections.Left

open Complex

/-- The factor `Γ(z + b + 1) / Γ(z - b + 1)`. -/
noncomputable def flip (b z : ℂ) : ℂ := Gamma (z + b + 1) / Gamma (z - b + 1)

lemma flip_succ {b z : ℂ} (h1 : z + 1 + b ≠ 0) (h2 : z + 1 - b ≠ 0) : (z + 1 - b) * flip b (z + 1) = (z + 1 + b) * flip b z := by
  have e1 : Gamma (z + 1 + b + 1) = (z + 1 + b) * Gamma (z + b + 1) := by rw [Gamma_add_one _ h1]; ring_nf
  have e2 : Gamma (z + 1 - b + 1) = (z + 1 - b) * Gamma (z - b + 1) := by rw [Gamma_add_one _ h2]; ring_nf
  rw [flip, flip, e1, e2, mul_div_mul_comm, ← mul_assoc, mul_div_cancel₀ _ h2]

variable {S : ℕ} {m dn i k : ℤ} {g : Fun}

/-- The first number is an integer half that is positive. -/
lemma half_pos_ne {z : ℂ} {c : ℤ} (h : z = c / 2) (hc : 0 < c) : z ≠ 0 := by
  rw [h]; exact div_ne_zero (Int.cast_ne_zero.2 hc.ne') two_ne_zero

lemma flip_ne {b z : ℂ} {c d : ℤ} (h1 : z + b + 1 = c / 2) (h2 : z - b + 1 = d / 2) (hc : 0 < c) (hd : 0 < d) : flip b z ≠ 0 := by
  have : ∀ {w : ℂ} {c : ℤ}, w = c / 2 → 0 < c → Gamma w ≠ 0 := fun {w c} h hc => Gamma_ne_zero_of_re_pos (by
    have e : w = ((c / 2 : ℝ) : ℂ) := by rw [h]; push_cast; rfl
    rw [e, ofReal_re]
    have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity)
  exact div_ne_zero (this h1 hc) (this h2 hd)

/-- The function in the gauge for `-n`. -/
noncomputable def flipN (S : ℕ) (dn : ℤ) (g : Fun) : Fun := fun i k => flip (dn / 2) (off S + k) * g i k

/-- The function in the gauge for `-m`. -/
noncomputable def flipM (m : ℤ) (g : Fun) : Fun := fun i k => flip m i * g i k

lemma onGrid_neg_n : OnGrid S m (-dn) i k ↔ OnGrid S m dn i k := by unfold OnGrid; rw [abs_neg]

lemma onGrid_neg_m : OnGrid S (-m) dn i k ↔ OnGrid S m dn i k := by unfold OnGrid; rw [abs_neg]

section N

variable (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hk : |dn| ≤ 2 * k + S % 2)
include hk

lemma flipN_up : (off S + k + 1 - dn / 2) * flip (dn / 2) (off S + k + 1) = (off S + k + 1 + dn / 2) * flip (dn / 2) (off S + k) := by
  have e := snd_eq (S := S) (k := k) rfl
  exact flip_succ (half_pos_ne (c := 2 * k + S % 2 + 2 + dn) (by push_cast at e ⊢; linear_combination e) (by grind))
    (half_pos_ne (c := 2 * k + S % 2 + 2 - dn) (by push_cast at e ⊢; linear_combination e) (by grind))

include hs in
lemma flipN_down (i : ℤ) : (off S + k + dn / 2) * (flip (dn / 2) (off S + k - 1) * g i (k - 1)) = (off S + k - dn / 2) * (flip (dn / 2) (off S + k) * g i (k - 1)) := by
  by_cases h : OnGrid S m dn i (k - 1)
  · have := flipN_up (S := S) (dn := dn) (k := k - 1) h.2.1
    push_cast at this
    rw [show off S + (k - 1 : ℂ) + 1 = off S + k by ring, show off S + (k - 1 : ℂ) = off S + k - 1 by ring] at this
    linear_combination -g i (k - 1) * this
  · rw [hs _ _ h]; ring

include hs in
/-- The three operators in the gauge for `-n`. -/
lemma flipN_ops (i : ℤ) : opM (off S) (S / 2) m (-dn / 2) (flipN S dn g) i k = flip (dn / 2) (off S + k) * opM (off S) (S / 2) m (dn / 2) g i k ∧
    opC (off S) (S / 2) m (-dn / 2) (flipN S dn g) i k = flip (dn / 2) (off S + k) * opC (off S) (S / 2) m (dn / 2) g i k ∧
    lower' (off S) (S / 2) m (-dn / 2) (flipN S dn g) i k = flip (dn / 2) (off S + k) * lower' (off S) (S / 2) m (dn / 2) g i k := by
  have u := flipN_up (S := S) hk
  have d := flipN_down (m := m) hs hk
  have c1 : off S + ((k + 1 : ℤ) : ℂ) = off S + k + 1 := by push_cast; ring
  have c2 : off S + ((k - 1 : ℤ) : ℂ) = off S + k - 1 := by push_cast; ring
  simp only [opM, opC, lower', flipN, c1, c2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mW, mE, mS, mN]
    linear_combination ((S / 2 + 1 + (i - (off S + k))) * ((i + (off S + k)) - S / 2) / (2 * (off S + k) + 1)) * d i -
      ((S / 2 + 1 - (i - (off S + k))) * ((i + (off S + k)) + S / 2 + 2) / (2 * (off S + k) + 1)) * g i (k + 1) * u
  · simp only [c0, cSW, cNE, cNW, cSE]
    linear_combination ((i - m) * ((i + (off S + k)) - S / 2) * ((i + (off S + k)) - S / 2 - 1) / ((2 * i + 1) * (2 * (off S + k) + 1))) * d (i - 1) +
      ((i + 1 + m) * (S / 2 + (i - (off S + k)) + 1) * (S / 2 + (i - (off S + k)) + 2) / ((2 * i + 1) * (2 * (off S + k) + 1))) * d (i + 1) +
      ((i + 1 + m) * ((i + (off S + k)) + S / 2 + 2) * ((i + (off S + k)) + S / 2 + 3) / ((2 * i + 1) * (2 * (off S + k) + 1))) * g (i + 1) (k + 1) * u +
      ((i - m) * (S / 2 - (i - (off S + k)) + 1) * (S / 2 - (i - (off S + k)) + 2) / ((2 * i + 1) * (2 * (off S + k) + 1))) * g (i - 1) (k + 1) * u
  · simp only [lW, lE, lS, lN]
    linear_combination -((S / 2 + (i - (off S + k))) * (S / 2 + (i - (off S + k)) + 1) * ((i + (off S + k)) - S / 2) * ((i + (off S + k)) - S / 2 + 1) / (2 * (off S + k) + 1)) * d i -
      ((S / 2 - (i - (off S + k))) * (S / 2 - (i - (off S + k)) + 1) * ((i + (off S + k)) + S / 2 + 1) * ((i + (off S + k)) + S / 2 + 2) / (2 * (off S + k) + 1)) * g i (k + 1) * u

end N

section M

variable (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hi : |m| ≤ i)
include hi

lemma flipM_up : ((i : ℂ) + 1 - m) * flip m (i + 1) = (i + 1 + m) * flip m i :=
  flip_succ (half_pos_ne (c := 2 * (i + 1 + m)) (by push_cast; ring) (by grind)) (half_pos_ne (c := 2 * (i + 1 - m)) (by push_cast; ring) (by grind))

omit hi in
include hs in
lemma flipM_down (k : ℤ) : ((i : ℂ) + m) * (flip m (i - 1) * g (i - 1) k) = (i - m) * (flip m i * g (i - 1) k) := by
  by_cases h : OnGrid S m dn (i - 1) k
  · have := flipM_up (m := m) (i := i - 1) h.1
    push_cast at this
    rw [show (i - 1 : ℂ) + 1 = i by ring] at this
    linear_combination -g (i - 1) k * this
  · rw [hs _ _ h]; ring

include hs in
/-- The two operators in the gauge for `-m`. -/
lemma flipM_ops (k : ℤ) : opM (off S) (S / 2) (-m) (dn / 2) (flipM m g) i k = flip m i * opM (off S) (S / 2) m (dn / 2) g i k ∧
    opC (off S) (S / 2) (-m) (dn / 2) (flipM m g) i k = flip m i * opC (off S) (S / 2) m (dn / 2) g i k := by
  have u := flipM_up hi
  have d := flipM_down (i := i) hs
  simp only [opM, opC, flipM, Int.cast_add, Int.cast_sub, Int.cast_one]
  refine ⟨?_, ?_⟩
  · simp only [mW, mE, mS, mN]
    linear_combination ((S / 2 + 1 - (i - (off S + k))) * ((i + (off S + k)) - S / 2) / (2 * i + 1)) * d k - ((S / 2 + 1 + (i - (off S + k))) * ((i + (off S + k)) + S / 2 + 2) / (2 * i + 1)) * g (i + 1) k * u
  · simp only [c0, cSW, cNE, cNW, cSE]
    linear_combination ((off S + k - dn / 2) * ((i + (off S + k)) - S / 2) * ((i + (off S + k)) - S / 2 - 1) / ((2 * i + 1) * (2 * (off S + k) + 1))) * d (k - 1) +
      ((off S + k + 1 + dn / 2) * (S / 2 - (i - (off S + k)) + 1) * (S / 2 - (i - (off S + k)) + 2) / ((2 * i + 1) * (2 * (off S + k) + 1))) * d (k + 1) +
      ((off S + k + 1 + dn / 2) * ((i + (off S + k)) + S / 2 + 2) * ((i + (off S + k)) + S / 2 + 3) / ((2 * i + 1) * (2 * (off S + k) + 1))) * g (i + 1) (k + 1) * u +
      ((off S + k - dn / 2) * (S / 2 + (i - (off S + k)) + 1) * (S / 2 + (i - (off S + k)) + 2) / ((2 * i + 1) * (2 * (off S + k) + 1))) * g (i + 1) (k - 1) * u

end M

theorem flipN_isLeft {R : ℕ} {x : ℂ} (h : IsLeft S m dn R x g) : IsLeft S m (-dn) R x (flipN S dn g) := by
  have c : ((-dn : ℤ) : ℂ) = -dn := by push_cast; rfl
  refine ⟨fun i k h1 => ?_, fun i k h1 => ?_, fun i k h1 => ?_⟩
  · rw [flipN, h.support _ _ (fun h2 => h1 (onGrid_neg_n.2 h2)), mul_zero]
  · rw [c, (flipN_ops h.support (onGrid_neg_n.1 h1).2.1 i).1, h.eqM _ _ (onGrid_neg_n.1 h1), flipN]; ring
  · rw [c, (flipN_ops h.support (onGrid_neg_n.1 h1).2.1 i).2.1, h.eqC _ _ (onGrid_neg_n.1 h1), flipN]; ring

theorem flipM_isLeft {R : ℕ} {x : ℂ} (h : IsLeft S m dn R x g) : IsLeft S (-m) dn R x (flipM m g) := by
  have c : ((-m : ℤ) : ℂ) = -m := by push_cast; rfl
  refine ⟨fun i k h1 => ?_, fun i k h1 => ?_, fun i k h1 => ?_⟩
  · rw [flipM, h.support _ _ (fun h2 => h1 (onGrid_neg_m.2 h2)), mul_zero]
  · rw [c, (flipM_ops h.support (onGrid_neg_m.1 h1).1 k).1, h.eqM _ _ (onGrid_neg_m.1 h1), flipM]; ring
  · rw [c, (flipM_ops h.support (onGrid_neg_m.1 h1).1 k).2, h.eqC _ _ (onGrid_neg_m.1 h1), flipM]; ring

lemma flipN_ne (h : |dn| ≤ 2 * k + S % 2) : flip (dn / 2) (off S + k) ≠ 0 := by
  have e := snd_eq (S := S) (k := k) rfl
  exact flip_ne (c := 2 * k + S % 2 + dn + 2) (d := 2 * k + S % 2 - dn + 2) (by push_cast at e ⊢; linear_combination e) (by push_cast at e ⊢; linear_combination e)
    (by grind) (by grind)

lemma flipM_ne (h : |m| ≤ i) : flip m i ≠ 0 :=
  flip_ne (c := 2 * (i + m + 1)) (d := 2 * (i - m + 1)) (by push_cast; ring) (by push_cast; ring) (by grind) (by grind)

theorem Fam.flipN {G : ℂ → Fun} (h : Fam S m dn G) : Fam S m (-dn) fun x => Left.flipN S dn (G x) := by
  have L : ∀ x, IsLeft S m dn S x (G x) := fun x => ⟨h.supp x, h.eqM x, h.eqC x⟩
  have L' := fun x => flipN_isLeft (L x)
  have c : ((-dn : ℤ) : ℂ) = -dn := by push_cast; rfl
  refine ⟨fun x => (L' x).support, fun x => (L' x).eqM, fun x => (L' x).eqC, fun x i k h1 => ?_, fun i k => ?_, fun x i k => ?_⟩
  · rw [c, (flipN_ops (h.supp x) (onGrid_neg_n.1 h1).2.1 i).2.2, h.low _ _ _ (onGrid_neg_n.1 h1), mul_zero]
  · obtain ⟨P, hP⟩ := h.poly i k
    exact ⟨Polynomial.C (flip (dn / 2) (off S + k)) * P, fun x => by simp only [Left.flipN, hP, Polynomial.eval_mul, Polynomial.eval_C]⟩
  · simp only [Left.flipN, h.par x i k, first, abs_neg]; ring

end TwoReflections.Left
