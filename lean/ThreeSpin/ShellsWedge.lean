/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the ratio test is monotone in `b`, and
the checker `covA` covers all candidates of `FiniteShells`.
-/
import ThreeSpin.Defs
import ThreeSpin.ShellsTab

namespace ThreeSpin.Sh

open Finset

/-! ### The evaluation of an argument does not change a value -/

@[simp] theorem fN_eq {α : Type} (n : ℕ) (k : ℕ → α) : fN n k = k n := by cases n <;> rfl
@[simp] theorem fI_eq {α : Type} (z : ℤ) (k : ℤ → α) : fI z k = k z := by
  cases z <;> simp [fI]
@[simp] theorem fLN_eq {α : Type} (l : List ℕ) : ∀ k : List ℕ → α, fLN l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    have e : fLN (x :: l) k = fN x fun x => fLN l fun xs => k (x :: xs) := rfl
    rw [e, fN_eq, ih]
@[simp] theorem fL_eq {α : Type} (l : List ℤ) : ∀ k : List ℤ → α, fL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    have e : fL (x :: l) k = fI x fun x => fL l fun xs => k (x :: xs) := rfl
    rw [e, fI_eq, ih]

theorem cond_true {b c : Bool} (h : cond b c false = true) : b = true ∧ c = true := by
  cases b <;> simp_all

/-! ### The weight -/

theorem rWn_succ (b x m : ℕ) : rWn b x (m + 1) = rWn b x m * ((b + 2 * (m + 1)) ^ 2 - x * x) := rfl

theorem rayW_succ (b m : ℕ) (x : ℤ) :
    rayW b (m + 1) x = rayW b m x * (((b : ℚ) + 2 * (m + 1)) ^ 2 - (x : ℚ) ^ 2) := by
  unfold rayW
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast; rfl

theorem rayW_sq {b m : ℕ} {x y : ℤ} (h : x ^ 2 = y ^ 2) : rayW b m x = rayW b m y := by
  unfold rayW
  have : (x : ℚ) ^ 2 = (y : ℚ) ^ 2 := by exact_mod_cast h
  rw [this]

theorem rWn_cast {b x : ℕ} (hx : x ≤ b) (m : ℕ) : ((rWn b x m : ℕ) : ℚ) = rayW b m x := by
  induction m with
  | zero => simp [rWn, rayW]
  | succ m ih =>
    have h : x * x ≤ (b + 2 * (m + 1)) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    rw [rWn_succ, rayW_succ, ← ih, Nat.cast_mul, Nat.cast_sub h]
    push_cast; ring

theorem rayW_pos {b m : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (b : ℤ) ^ 2) : 0 < rayW b m x := by
  unfold rayW
  refine Finset.prod_pos fun j hj => ?_
  have hj := (Finset.mem_Icc.1 hj).1
  have h1 : (x : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := by exact_mod_cast hx
  have h2 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have h3 : (0 : ℚ) ≤ b := by positivity
  nlinarith

theorem rayW_ratio {a b b' : ℕ} (hab : a ≤ b) (h : b ≤ b') (m : ℕ) :
    rayW b' m 0 * rayW b m a ≤ rayW b m 0 * rayW b' m a := by
  unfold rayW
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have h' : (b : ℚ) ≤ b' := by exact_mod_cast h
  have ha : (0 : ℚ) ≤ a := by positivity
  refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have hj : (0 : ℚ) ≤ j := by positivity
    push_cast
    refine mul_nonneg (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; positivity) ?_
    nlinarith
  · have hj : (0 : ℚ) ≤ j := by positivity
    push_cast
    have : ((b : ℚ) + 2 * j) ^ 2 ≤ (b' + 2 * j) ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a : ℚ))]

theorem WedgeTest.mono {a b b' m : ℕ} (hab : a ≤ b) (h : b ≤ b') (H : WedgeTest a b m) :
    WedgeTest a b' m := by
  unfold WedgeTest at *
  have h1 : 0 < rayW b m a := rayW_pos (by exact_mod_cast Nat.pow_le_pow_left hab 2)
  have h2 : 0 < rayW b' m a := rayW_pos (by exact_mod_cast Nat.pow_le_pow_left (hab.trans h) 2)
  refine le_of_mul_le_mul_right ?_ h1
  calc rayW b' m 0 * rayW b m a ≤ rayW b m 0 * rayW b' m a := rayW_ratio hab h m
    _ ≤ 3 / 2 * m * rayW b m a * rayW b' m a := by gcongr
    _ = _ := by ring

theorem wedB_sound {a b m : ℕ} (hab : a ≤ b) (h : wedB m (rWn b 0 m) (rWn b a m) = true) :
    WedgeTest a b m := by
  have h := Nat.le_of_ble_eq_true h
  have h : (2 : ℚ) * (rWn b 0 m : ℕ) ≤ 3 * m * (rWn b a m : ℕ) := by exact_mod_cast h
  rw [rWn_cast hab, rWn_cast (Nat.zero_le _)] at h
  unfold WedgeTest
  simp only [Nat.cast_zero] at h
  linarith

theorem momB_sound {a b c : ℕ} (hab : a + 1 ≤ b) (h : momB a b c = true) : MomentTest a b c := by
  have h := Nat.le_of_ble_eq_true h
  obtain ⟨e, rfl⟩ : ∃ e, b = a + 1 + e := ⟨b - (a + 1), by omega⟩
  have e1 : 5 * (a + 1 + e - a) - 2 = 5 * e + 3 := by omega
  rw [e1] at h
  have h : (4 : ℚ) * (c * c) + (5 * e + 3) * (2 * (a * (a + 2)) + 2 * (((a : ℚ) + 1 + e) * (a + 1 + e + 2))) ≤
      (5 * e + 3) * (c * (c + 2)) := by exact_mod_cast h
  unfold MomentTest
  push_cast
  nlinarith

/-! ### The loops -/

theorem loopM_sound {a b : ℕ} {test : ℕ → ℕ → ℕ → Bool} : ∀ n m, loopM a b test n m (rWn b 0 m) (rWn b a m) = true →
    ∀ i < n, test (m + i) (rWn b 0 (m + i)) (rWn b a (m + i)) = true := by
  intro n
  induction n with
  | zero => intro m _ i hi; omega
  | succ n ih =>
    intro m h i hi
    have e : loopM a b test (n + 1) m (rWn b 0 m) (rWn b a m) = cond (test m (rWn b 0 m) (rWn b a m))
      (fN ((b + 2 * (m + 1)) * (b + 2 * (m + 1))) fun c => fN (rWn b 0 m * c) fun W0 =>
        fN (rWn b a m * (c - a * a)) fun Wa => loopM a b test n (m + 1) W0 Wa) false := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := cond_true h
    simp only [fN_eq] at h2
    cases i with
    | zero => exact h1
    | succ i =>
      have e1 : rWn b 0 m * ((b + 2 * (m + 1)) * (b + 2 * (m + 1))) = rWn b 0 (m + 1) := by
        rw [rWn_succ, pow_two]; simp
      have e2 : rWn b a m * ((b + 2 * (m + 1)) * (b + 2 * (m + 1)) - a * a) = rWn b a (m + 1) := by
        rw [rWn_succ, pow_two]
      rw [e1, e2] at h2
      have := ih (m + 1) h2 i (by omega)
      rwa [show m + 1 + i = m + (i + 1) by ring] at this

/-- `covA` leaves the entries of the two tables. -/
theorem covA_sound {a b m : ℕ} (h : covA a = true) (h1 : a + 2 ≤ b) (h2 : b ≤ 800) (h3 : b % 2 = a % 2)
    (h4 : 3 ≤ m) (h5 : m < b) :
    MomentTest a b (b + 2 * m) ∨ WedgeTest a b m ∨
      (a ≤ rowMax b m ∧ rowMax b m % 2 = a % 2 ∧ rowMax b m ≤ b) ∨
      ∃ k, b = a + 2 + 2 * k ∧ 20 ≤ a ∧ (shIv a k).1 ≤ m ∧ m ≤ (shIv a k).2 := by
  unfold covA at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h
  generalize b0Tab.getD (a - 1) 0 = b0 at *
  rcases le_or_gt b0 b with hb | hb
  · right; left
    have := loopM_sound _ _ g3 (m - 3) (by omega)
    rw [show 3 + (m - 3) = m by omega] at this
    exact WedgeTest.mono (by omega) hb (wedB_sound (by omega) this)
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 + 2 * k := ⟨(b - (a + 2)) / 2, by omega⟩
    have := loopM_sound _ _ (g4 k (by omega)) (m - 3) (by omega)
    rw [show 3 + (m - 3) = m by omega] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    rcases this with t | t | ⟨⟨t1, t2⟩, t3⟩ | ⟨⟨t1, t2⟩, t3⟩
    · exact .inr (.inl (wedB_sound (by omega) t))
    · exact .inl (momB_sound (by omega) t)
    · exact .inr (.inr (.inl ⟨t1, t2, t3⟩))
    · exact .inr (.inr (.inr ⟨k, rfl, t1, t2, t3⟩))

end ThreeSpin.Sh
