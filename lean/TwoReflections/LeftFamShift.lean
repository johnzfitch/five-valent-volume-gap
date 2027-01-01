/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the shift maps families of solutions to families of solutions, second part.

If the first row of the new grid has the wrong parity, the shifted family vanishes at `x = 0` and is divided by `x` (`fam_shift`). This happens exactly
where the factor of the shift vanishes at `x = 0`, that is for `m + n + 1 = ±J`.
-/
import TwoReflections.LeftFlip

namespace TwoReflections.Left

open Polynomial

variable {S : ℕ} {m dn i k f : ℤ} {G : ℂ → Fun}

/-- The shift of a family. -/
noncomputable def shiftF (S : ℕ) (m dn : ℤ) (G : ℂ → Fun) : ℂ → Fun := fun x => cut S (m + 1) (dn + 2) (shift (off S) (S / 2) (G x))

lemma Fam'.isLeft (h : Fam' S m dn f G) (x : ℂ) : IsLeft S m dn S x (G x) := ⟨h.supp x, h.eqM x, h.eqC x⟩

theorem Fam'.shift (hS : 0 < S) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) (h : Fam' S m dn f G) : Fam' S (m + 1) (dn + 2) f (shiftF S m dn G) := by
  have L := fun x => left_shift_aux hpar (h.isLeft x)
  refine ⟨fun x => (L x).support, fun x => (L x).eqM, fun x => (L x).eqC, fun x => shift_low hS hm hpar (h.isLeft x) (h.low x), fun i k => ?_, fun x i k => ?_⟩
  · by_cases h0 : OnGrid S (m + 1) (dn + 2) i k
    · obtain ⟨P0, h0'⟩ := h.poly i k
      obtain ⟨P1, h1⟩ := h.poly (i - 1) (k - 1)
      obtain ⟨P2, h2⟩ := h.poly (i + 1) (k + 1)
      obtain ⟨P3, h3⟩ := h.poly (i - 1) (k + 1)
      obtain ⟨P4, h4⟩ := h.poly (i + 1) (k - 1)
      refine ⟨C 2 * P0 + C (sSW (S / 2) i (off S + k)) * P1 + C (sNE (S / 2) i (off S + k)) * P2 + C (sNW (S / 2) i (off S + k)) * P3 +
        C (sSE (S / 2) i (off S + k)) * P4, fun x => ?_⟩
      rw [shiftF, cut_on h0, Left.shift, h0', h1, h2, h3, h4]
      simp only [eval_add, eval_mul, eval_C]
    · exact ⟨0, fun x => by rw [shiftF, cut_off h0, eval_zero]⟩
  · by_cases h0 : OnGrid S (m + 1) (dn + 2) i k
    · have n : (-1 : ℂ) ≠ 0 := by norm_num
      have z : ∀ e : ℤ, (-1 : ℂ) ^ (e - 2) = (-1) ^ e ∧ (-1 : ℂ) ^ (e + 2) = (-1) ^ e := fun e => by
        rw [zpow_sub₀ n, zpow_add₀ n]; norm_num
      have p1 := h.par x (i - 1) (k - 1)
      have p2 := h.par x (i + 1) (k + 1)
      have p3 := h.par x (i - 1) (k + 1)
      have p4 := h.par x (i + 1) (k - 1)
      rw [show (2 * (i - 1 + (k - 1)) + (S : ℤ) % 2 - f) / 2 = (2 * (i + k) + S % 2 - f) / 2 - 2 by omega, (z _).1] at p1
      rw [show (2 * (i + 1 + (k + 1)) + (S : ℤ) % 2 - f) / 2 = (2 * (i + k) + S % 2 - f) / 2 + 2 by omega, (z _).2] at p2
      rw [show i - 1 + (k + 1) = i + k by ring] at p3
      rw [show i + 1 + (k - 1) = i + k by ring] at p4
      rw [shiftF, shiftF, cut_on h0, cut_on h0, Left.shift, Left.shift, h.par x i k, p1, p2, p3, p4]
      ring
    · rw [shiftF, shiftF, cut_off h0, cut_off h0, mul_zero]

/-- A solution for `x = 0` that vanishes in the first row vanishes. -/
lemma zero_of_first {g : Fun} (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn S 0 g)
    (hl : ∀ i k, OnGrid S m dn i k → lower' (off S) (S / 2) m (dn / 2) g i k = 0)
    (h0 : ∀ i k, OnGrid S m dn i k → 2 * (i + k) + S % 2 = first S m dn → g i k = 0) (N : ℕ) : ∀ i k : ℤ, i + k < N → g i k = 0 := by
  induction N with
  | zero => exact fun i k h1 => h.support i k (by unfold OnGrid; grind)
  | succ N ih =>
    intro i k h1
    by_cases hon : OnGrid S m dn i k
    swap
    · exact h.support i k hon
    by_cases hf : 2 * (i + k) + S % 2 = first S m dn
    · exact h0 i k hon hf
    push_cast at h1
    have hS2 : 2 * ((S : ℂ) / 2) ≠ 0 := by rw [mul_div_cancel₀ _ two_ne_zero]; exact Nat.cast_ne_zero.2 hS.ne'
    by_cases h2 : OnGrid S m dn (i - 1) k
    · have e1 := sum_eq (S := S) (i := i - 1) (k := k) rfl
      have e2 := diff_eq (S := S) (i := i - 1) (k := k) rfl
      have e3 := snd_eq (S := S) (k := k) rfl
      have q : 0 < 2 * (i - 1) + (2 * k + S % 2) + S + 2 ∧ 0 < 2 * (i + m) ∧ 0 < 2 * (i - 1) - (2 * k + S % 2) + S + 2 ∧ 0 ≤ 2 * k + S % 2 := by unfold OnGrid at h2 hon; grind
      have E := east_source (half_pos_ne (c := 2 * (2 * k + S % 2 + 1)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by have := q.2.2.2; omega)) (h.eqM _ _ h2) (hl _ _ h2)
      rw [ih (i - 1) k (by omega), ih (i - 1 - 1) k (by omega), ih (i - 1) (k - 1) (by omega), sub_add_cancel] at E
      simp only [mul_zero, zero_mul, add_zero, sub_zero] at E
      refine (mul_eq_zero.1 E).resolve_left (mul_ne_zero hS2 (mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)))
      · exact half_pos_ne (c := 2 * (i - 1) + (2 * k + S % 2) + S + 2) (by push_cast at e1 ⊢; linear_combination e1) q.1
      · exact half_pos_ne (c := 2 * (i + m)) (by push_cast; ring) q.2.1
      · exact half_pos_ne (c := 2 * (i - 1) - (2 * k + S % 2) + S + 2) (by push_cast at e2 ⊢; linear_combination e2) q.2.2.1
      · exact half_pos_ne (c := 2 * (i - 1) + (2 * k + S % 2) + S + 4) (by push_cast at e1 ⊢; linear_combination e1) (by omega)
    · have h3 : OnGrid S m dn i (k - 1) := by unfold first at hf; unfold OnGrid at hon h2 ⊢; grind
      have e1 := sum_eq (S := S) (i := i) (k := k - 1) rfl
      have e2 := diff_eq (S := S) (i := i) (k := k - 1) rfl
      have e3 := snd_eq (S := S) (k := k - 1) rfl
      have q : 0 < 2 * i + (2 * (k - 1) + S % 2) + S + 2 ∧ 0 < 2 * k + S % 2 + dn ∧ 0 < S + 2 - (2 * i - (2 * (k - 1) + S % 2)) ∧ 0 ≤ 2 * (k - 1) + S % 2 := by
        unfold OnGrid at h3 hon; grind
      have E := north_source (half_pos_ne (c := 2 * (2 * (k - 1) + S % 2 + 1)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by have := q.2.2.2; omega)) (h.eqM _ _ h3) (hl _ _ h3)
      rw [ih i (k - 1) (by omega), ih i (k - 1 - 1) (by omega), ih (i - 1) (k - 1) (by omega), sub_add_cancel] at E
      simp only [mul_zero, zero_mul, add_zero, sub_zero] at E
      refine (mul_eq_zero.1 E).resolve_left (mul_ne_zero hS2 (mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)))
      · exact half_pos_ne (c := 2 * i + (2 * (k - 1) + S % 2) + S + 2) (by push_cast at e1 ⊢; linear_combination e1) q.1
      · exact half_pos_ne (c := 2 * k + S % 2 + dn) (by push_cast at e3 ⊢; linear_combination e3) q.2.1
      · exact half_pos_ne (c := S + 2 - (2 * i - (2 * (k - 1) + S % 2))) (by push_cast at e2 ⊢; linear_combination -e2) q.2.2.1
      · exact half_pos_ne (c := 2 * i + (2 * (k - 1) + S % 2) + S + 4) (by push_cast at e1 ⊢; linear_combination e1) (by omega)

/-- A family that vanishes at `x = 0` can be divided by `x`. -/
theorem Fam'.div (h : Fam' S m dn f G) (h0 : ∀ i k, G 0 i k = 0) : ∃ G', Fam' S m dn (f + 2) G' ∧ ∀ x i k, G x i k = x * G' x i k := by
  choose P hP using h.poly
  have key : ∀ x i k, G x i k = x * (divX (P i k)).eval x := fun x i k => by
    have c0 : (P i k).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, ← hP]; exact h0 i k
    have := congrArg (eval x) (divX_mul_X_add (P i k))
    rw [c0, eval_add, eval_mul, eval_X, C_0, eval_zero, add_zero] at this
    rw [hP, ← this, mul_comm]
  have cont : ∀ i k, Continuous fun x => (divX (P i k)).eval x := fun i k => (divX (P i k)).continuous
  have all : ∀ F : ℂ → ℂ, Continuous F → (∀ x, x ≠ 0 → F x = 0) → ∀ x, F x = 0 := fun F hF h1 => by
    have : F = fun _ => 0 := hF.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const fun x hx => h1 x hx
    exact fun x => congrFun this x
  refine ⟨fun x i k => (divX (P i k)).eval x, ⟨fun x i k h1 => ?_, fun x i k h1 => ?_, fun x i k h1 => ?_, fun x i k h1 => ?_, fun i k => ⟨_, fun x => rfl⟩, fun x i k => ?_⟩, key⟩
  · refine all _ (cont i k) (fun x hx => ?_) x
    have := key x i k
    rw [h.supp x i k h1] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hx
  · rw [← sub_eq_zero]
    revert x
    refine all _ (by unfold opM; fun_prop) fun x hx => ?_
    have := h.eqM x i k h1
    simp only [opM, key] at this ⊢
    refine mul_left_cancel₀ hx ?_
    linear_combination this
  · rw [← sub_eq_zero]
    revert x
    refine all _ (by unfold opC; fun_prop) fun x hx => ?_
    have := h.eqC x i k h1
    simp only [opC, key] at this ⊢
    refine mul_left_cancel₀ hx ?_
    linear_combination this
  · revert x
    refine all _ (by unfold lower'; fun_prop) fun x hx => ?_
    have := h.low x i k h1
    simp only [lower', key] at this ⊢
    refine mul_left_cancel₀ hx ?_
    linear_combination this
  · rw [← sub_eq_zero]
    revert x
    refine all _ (by fun_prop) fun x hx => ?_
    have := h.par x i k
    simp only [key] at this ⊢
    rw [show (2 * (i + k) + (S : ℤ) % 2 - (f + 2)) / 2 = (2 * (i + k) + S % 2 - f) / 2 - 1 by omega, zpow_sub₀ (by norm_num), zpow_one]
    refine mul_left_cancel₀ hx ?_
    linear_combination -this

/-- The parity of the first row changes exactly where the factor of the shift vanishes at `x = 0`. -/
lemma first_shift_aux {S : ℕ} {m dn a b : ℤ} (hS : 0 < S) (ha : a = dn ∧ 0 ≤ dn ∨ a = -dn ∧ dn < 0) (hb : b = dn + 2 ∧ 0 ≤ dn + 2 ∨ b = -(dn + 2) ∧ dn + 2 < 0) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) :
    ((2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → (max (max (S:ℤ) (2 * -m + a)) (max (4 * -m - S) (2 * a - S)) + 2 - max (max (S:ℤ) (2 * -(m+1) + b)) (max (4 * -(m+1) - S) (2 * b - S))) % 4 = 0) ∧
      (¬(2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → (max (max (S:ℤ) (2 * -m + a)) (max (4 * -m - S) (2 * a - S)) - max (max (S:ℤ) (2 * -(m+1) + b)) (max (4 * -(m+1) - S) (2 * b - S))) % 4 = 0) := by
  obtain ⟨q, rfl⟩ : ∃ q, dn = S + 2 * q := ⟨(dn - S) / 2, by omega⟩
  clear hpar
  generalize hA : max (max (S:ℤ) (2 * -m + a)) (max (4 * -m - S) (2 * a - S)) = A
  generalize hB : max (max (S:ℤ) (2 * -(m+1) + b)) (max (4 * -(m+1) - S) (2 * b - S)) = B
  have A1 : (S:ℤ) ≤ A ∧ 2 * -m + a ≤ A ∧ 4 * -m - S ≤ A ∧ 2 * a - S ≤ A ∧ (A = S ∨ A = 2 * -m + a ∨ A = 4 * -m - S ∨ A = 2 * a - S) := by omega
  have B1 : (S:ℤ) ≤ B ∧ 2 * -(m+1) + b ≤ B ∧ 4 * -(m+1) - S ≤ B ∧ 2 * b - S ≤ B ∧ (B = S ∨ B = 2 * -(m+1) + b ∨ B = 4 * -(m+1) - S ∨ B = 2 * b - S) := by omega
  clear hA hB
  obtain ⟨a1, a2, a3, a4, a5⟩ := A1
  obtain ⟨b1, b2, b3, b4, b5⟩ := B1
  constructor
  · intro h
    have h : q = -m - 1 ∨ q = -m - 1 - S := by omega
    rcases h with rfl | rfl <;> rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> rcases a5 with a5 | a5 | a5 | a5 <;> rcases b5 with b5 | b5 | b5 | b5 <;> omega
  · intro h
    rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> rcases a5 with a5 | a5 | a5 | a5 <;> rcases b5 with b5 | b5 | b5 | b5 <;> omega

lemma first_shift (hS : 0 < S) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) :
    ((2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → (first S m dn + 2 - first S (m + 1) (dn + 2)) % 4 = 0) ∧
      (¬(2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → (first S m dn - first S (m + 1) (dn + 2)) % 4 = 0) := by
  have e1 : |m| = -m := abs_of_nonpos (by omega)
  have e2 : |m + 1| = -(m + 1) := abs_of_nonpos hm
  unfold first
  rw [e1, e2]
  have c : ∀ z : ℤ, |z| = z ∧ 0 ≤ z ∨ |z| = -z ∧ z < 0 := fun z => abs_cases z
  exact first_shift_aux hS (c dn) (c (dn + 2)) hm hpar

/-- **The step.** The shifted family, divided by `x` if `m + n + 1 = ±J`. -/
theorem fam_shift (hS : 0 < S) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) (h : Fam S m dn G) :
    ∃ G', Fam S (m + 1) (dn + 2) G' ∧ ((2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → ∀ x i k, shiftF S m dn G x i k = x * G' x i k) ∧
      (¬(2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) → ∀ x i k, shiftF S m dn G x i k = G' x i k) := by
  have H := h.fam'.shift hS hm hpar
  have n : (-1 : ℂ) ≠ 0 := by norm_num
  have two : ∀ c : ℤ, (-1 : ℂ) ^ (2 * c) = 1 := fun c => by rw [zpow_mul]; norm_num
  have conv : ∀ {f f' : ℤ} {G : ℂ → Fun}, Fam' S (m + 1) (dn + 2) f G → (f - f') % 4 = 0 → f' = first S (m + 1) (dn + 2) → Fam S (m + 1) (dn + 2) G :=
    fun {f f' G} hG h1 h2 => ⟨hG.supp, hG.eqM, hG.eqC, hG.low, hG.poly, fun x i k => by
      rw [hG.par x i k, ← h2, show (2 * (i + k) + (S : ℤ) % 2 - f') / 2 = (2 * (i + k) + S % 2 - f) / 2 + 2 * ((f - f') / 4) by omega, zpow_add₀ n, two, mul_one]⟩
  by_cases hc : 2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)
  · have e : (first S m dn + 2 - first S (m + 1) (dn + 2)) % 4 = 0 := (first_shift hS hm hpar).1 hc
    have z : ∀ i k, shiftF S m dn G 0 i k = 0 := fun i k => by
      refine zero_of_first hS (by omega) (H.isLeft 0) (H.low 0) (fun i k hon h1 => ?_) (i + k + 1).toNat i k (by omega)
      have p := H.par 0 i k
      rw [neg_zero, h1, show (first S (m + 1) (dn + 2) - first S m dn) / 2 = 2 * ((first S (m + 1) (dn + 2) - first S m dn) / 4) + 1 by omega,
        zpow_add₀ n, two, zpow_one] at p
      linear_combination p / 2
    obtain ⟨G', h1, h2⟩ := H.div z
    exact ⟨G', conv h1 e rfl, fun _ => h2, fun h3 => absurd hc h3⟩
  · have e : (first S m dn - first S (m + 1) (dn + 2)) % 4 = 0 := (first_shift hS hm hpar).2 hc
    exact ⟨_, conv H e rfl, fun h3 => absurd h3 hc, fun _ x i k => rfl⟩

end TwoReflections.Left
