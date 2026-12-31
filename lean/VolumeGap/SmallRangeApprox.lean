/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the numbers of the tables and the real
numbers that they approximate from below.
-/
import VolumeGap.SmallRangeMask
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

namespace VolumeGap.SmallRange

/-- `n / 2 ^ k` is `α`, up to `ε`, from below. -/
structure AS (k n : ℕ) (α ε : ℝ) : Prop where
  lo : (n : ℝ) / 2 ^ k ≤ α
  hi : α ≤ n / 2 ^ k + ε

lemma AS.nat (n : ℕ) : AS 0 n n 0 := ⟨by simp, by simp⟩

lemma AS.nonneg {k n : ℕ} {α ε : ℝ} (h : AS k n α ε) : 0 ≤ α := le_trans (by positivity) h.lo

lemma AS.mono {k n : ℕ} {α ε δ : ℝ} (h : AS k n α ε) (hd : ε ≤ δ) : AS k n α δ := ⟨h.lo, h.hi.trans (by linarith)⟩

lemma AS.mul {k l n m : ℕ} {α β ε δ A B : ℝ} (h1 : AS k n α ε) (h2 : AS l m β δ) (hA : α ≤ A) (hB : β ≤ B) :
    AS (k + l) (n * m) (α * β) (A * δ + B * ε) := by
  have h3 := h1.nonneg
  have h4 := h2.nonneg
  have e1 : ((n * m : ℕ) : ℝ) / 2 ^ (k + l) = n / 2 ^ k * (m / 2 ^ l) := by push_cast; rw [pow_add]; field_simp
  have h5 : (0 : ℝ) ≤ n / 2 ^ k := by positivity
  have h6 : (0 : ℝ) ≤ m / 2 ^ l := by positivity
  constructor
  · rw [e1]; exact mul_le_mul h1.lo h2.lo h6 h3
  · rw [e1]
    have h7 : α * (β - m / 2 ^ l) ≤ A * δ := mul_le_mul hA (by linarith [h2.hi]) (by linarith [h2.lo]) (h3.trans hA)
    have h8 : m / 2 ^ l * (α - n / 2 ^ k) ≤ B * ε := mul_le_mul (h2.lo.trans hB) (by linarith [h1.hi]) (by linarith [h1.lo]) (h4.trans hB)
    linarith

lemma AS.add {k n m : ℕ} {α β ε δ : ℝ} (h1 : AS k n α ε) (h2 : AS k m β δ) : AS k (n + m) (α + β) (ε + δ) := by
  have e1 : ((n + m : ℕ) : ℝ) / 2 ^ k = n / 2 ^ k + m / 2 ^ k := by push_cast; rw [add_div]
  constructor
  · rw [e1]; linarith [h1.lo, h2.lo]
  · rw [e1]; linarith [h1.hi, h2.hi]

/-- The floor of a quotient. -/
lemma floor_div (n d : ℕ) (hd : 0 < d) : ((n / d : ℕ) : ℝ) ≤ n / d ∧ (n : ℝ) / d ≤ (n / d : ℕ) + 1 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · exact Nat.cast_div_le
  · rw [div_le_iff₀ h0]
    have := (Nat.lt_div_mul_add (a := n) hd).le
    have h1 : (n : ℝ) ≤ (n / d : ℕ) * d + d := by exact_mod_cast this
    linarith

lemma AS.shr {k l n : ℕ} {α ε : ℝ} (h : AS (k + l) n α ε) : AS k (n >>> l) α (ε + 1 / 2 ^ k) := by
  obtain ⟨h1, h2⟩ := floor_div n (2 ^ l) (by positivity)
  push_cast at h1 h2
  have e1 : (n : ℝ) / 2 ^ (k + l) = n / 2 ^ l / 2 ^ k := by rw [pow_add]; field_simp
  have h3 := h.lo
  have h4 := h.hi
  rw [e1] at h3 h4
  have h5 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ k by positivity)
  have h6 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 ^ k by positivity)
  rw [add_div] at h6
  rw [Nat.shiftRight_eq_div_pow]
  exact ⟨h5.trans h3, by linarith⟩

/-- Another scale: `n / 2 ^ (k + l)`, as an approximation of `α / 2 ^ l`. -/
lemma AS.scale {k l n : ℕ} {α ε : ℝ} (h : AS k n α ε) : AS (k + l) n (α / 2 ^ l) (ε / 2 ^ l) := by
  have e1 : (n : ℝ) / 2 ^ (k + l) = n / 2 ^ k / 2 ^ l := by rw [pow_add]; field_simp
  constructor
  · rw [e1]; exact div_le_div_of_nonneg_right h.lo (by positivity)
  · rw [e1, ← add_div]; exact div_le_div_of_nonneg_right h.hi (by positivity)

/-- The square root of a rounded number. -/
lemma sqrt_floor {n : ℕ} {t : ℝ} (h1 : (n : ℝ) ≤ t) (h2 : t < n + 1) :
    ((Nat.sqrt n : ℕ) : ℝ) ≤ √t ∧ √t ≤ (Nat.sqrt n : ℕ) + 1 := by
  constructor
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
    exact_mod_cast Nat.sqrt_le' n
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := Nat.succ_le_succ_sqrt' n
    have h3 : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℕ) + 1) ^ 2 := by exact_mod_cast this
    linarith

lemma sqrt_scale {n k : ℕ} {t : ℝ} (h1 : (n : ℝ) ≤ t * 2 ^ (2 * k)) (h2 : t * 2 ^ (2 * k) < n + 1) :
    AS k (Nat.sqrt n) (√t) (1 / 2 ^ k) := by
  obtain ⟨h3, h4⟩ := sqrt_floor h1 h2
  have e : √(t * 2 ^ (2 * k)) = √t * 2 ^ k := by
    rw [mul_comm 2 k, pow_mul, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  rw [e] at h3 h4
  have h5 : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rwa [div_le_iff₀ h5]
  · rw [← add_div, le_div_iff₀ h5]; exact h4

lemma sqv_spec (p q : ℕ) : AS 30 (sqv p q) (√p * √q) (1 / 2 ^ 30) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg p)]
  unfold sqv
  refine sqrt_scale ?_ ?_ <;> rw [Nat.shiftLeft_eq] <;> push_cast <;> norm_num

/-! ### The factor of a pair -/

/-- The factor `h`. -/
noncomputable def hR (a b x : ℕ) : ℝ := (((a : ℝ) + b + 2) ^ 2 - x ^ 2) * ((x : ℝ) ^ 2 - (a - b) ^ 2) / (x ^ 2 - 1)

lemma hN_real {g a b x : ℕ} (h1 : x ≤ a + b + 2) (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) :
    ((hN g a b x : ℕ) : ℝ) ≤ hR a b x * 2 ^ g ∧ hR a b x * 2 ^ g < (hN g a b x : ℕ) + 1 := by
  obtain ⟨M, hM⟩ : ∃ M, M = (a - b) + (b - a) := ⟨_, rfl⟩
  have hMx : M ≤ x := by omega
  have hM' : (M : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
    rcases le_total a b with h | h
    · have : M = b - a := by omega
      rw [this, Nat.cast_sub h]; ring
    · have : M = a - b := by omega
      rw [this, Nat.cast_sub h]
  have e1 : hN g a b x = (((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g / (x * x - 1) := by rw [hM]; rfl
  have e2 : (((((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g : ℕ) : ℝ) =
      (((a : ℝ) + b + 2) ^ 2 - x ^ 2) * ((x : ℝ) ^ 2 - (a - b) ^ 2) * 2 ^ g := by
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mul_le_mul h1 h1), Nat.cast_sub (Nat.mul_le_mul hMx hMx), ← hM']
    push_cast; ring
  have e3 : ((x * x - 1 : ℕ) : ℝ) = (x : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.mul_le_mul h0 h0)]; push_cast; ring
  have e4 : hR a b x * 2 ^ g = ((((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g : ℕ) / ((x * x - 1 : ℕ) : ℝ) := by
    rw [e2, e3, hR]; ring
  rw [e1, e4]
  rcases Nat.eq_zero_or_pos (x * x - 1) with h | h
  · rw [h]; simp
  · refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_lt_iff₀ (by exact_mod_cast h)]
    have := Nat.lt_div_mul_add (a := (((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g) h
    have h5 : ((((((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g : ℕ) : ℕ) : ℝ) <
      (((((a + b + 2) * (a + b + 2) - x * x) * (x * x - M * M)) <<< g / (x * x - 1) : ℕ) : ℝ) * ((x * x - 1 : ℕ) : ℝ) +
        ((x * x - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith

lemma hN_spec {g a b x : ℕ} (h1 : x ≤ a + b + 2) (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) :
    AS g (hN g a b x) (hR a b x) (1 / 2 ^ g) := by
  obtain ⟨h4, h5⟩ := hN_real (g := g) h1 h2 h3 h0
  have h6 : (0 : ℝ) < 2 ^ g := by positivity
  constructor
  · rwa [div_le_iff₀ h6]
  · rw [← add_div, le_div_iff₀ h6]; exact h5.le

lemma rv_spec {a b x : ℕ} (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) : AS 30 (rv a b x) (√(hR a b x)) (1 / 2 ^ 30) := by
  rcases le_or_gt x (a + b + 2) with h | h
  · obtain ⟨h4, h5⟩ := hN_real (g := 60) h h2 h3 h0
    exact sqrt_scale h4 h5
  · rw [rv_zero h.le, Real.sqrt_eq_zero_of_nonpos]
    · constructor
      · simp
      · simp
    · unfold hR
      have h4 : ((a : ℝ) + b + 2) < x := by exact_mod_cast h
      have h5 : (1 : ℝ) ≤ x := by exact_mod_cast h0
      have h6 : (a : ℝ) ≤ x + b := by exact_mod_cast h2
      have h7 : (b : ℝ) ≤ x + a := by exact_mod_cast h3
      have h8 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have h9 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ?_) ?_
      · nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h7)]
      · nlinarith

lemma hR_le {a b x : ℕ} (ha : a ≤ 38) (hb : b ≤ 38) (h1 : x ≤ a + b + 2) (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) :
    hR a b x ≤ 8192 := by
  rcases h0.eq_or_lt with rfl | h0
  · unfold hR; norm_num
  have h1' : (x : ℝ) ≤ a + b + 2 := by exact_mod_cast h1
  have ha' : (a : ℝ) ≤ 38 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 38 := by exact_mod_cast hb
  have h0' : (2 : ℝ) ≤ x := by exact_mod_cast h0
  have h4 : (0 : ℝ) < (x : ℝ) ^ 2 - 1 := by nlinarith
  unfold hR
  rw [div_le_iff₀ h4]
  have h5 : ((a : ℝ) + b + 2) ^ 2 - x ^ 2 ≤ 6080 := by nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have h6 : (0 : ℝ) ≤ ((a : ℝ) + b + 2) ^ 2 - x ^ 2 := by nlinarith
  have h7 : (x : ℝ) ^ 2 - (a - b) ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - b)]
  calc _ ≤ (((a : ℝ) + b + 2) ^ 2 - x ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_left h7 h6
    _ ≤ 6080 * x ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    _ ≤ _ := by nlinarith

lemma sqrt_hR_le {a b x : ℕ} (ha : a ≤ 38) (hb : b ≤ 38) (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) :
    √(hR a b x) ≤ 91 := by
  rcases le_or_gt x (a + b + 2) with h | h
  · refine Real.sqrt_le_iff.2 ⟨by positivity, (hR_le ha hb h h2 h3 h0).trans (by norm_num)⟩
  · have h1 := (rv_spec h2 h3 h0).hi
    rw [rv_zero h.le] at h1
    exact h1.trans (by norm_num)

lemma fN_le {S i : ℕ} (hS : S ≤ 38) : fN S i ≤ 2 ^ 9 := by
  change i * (S + 1 - i) ≤ 2 ^ 9
  rcases le_or_gt i (S + 1) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, Nat.add_sub_cancel_left]
    have : i + j ≤ 39 := by omega
    have h1 : i ≤ 39 := by omega
    interval_cases i <;> omega
  · rw [Nat.sub_eq_zero_of_le h.le]; simp

lemma gN_le {S c : ℕ} (hS : S ≤ 38) (hc : c ≤ 77) : gN S c ≤ 2 ^ 14 := by
  change c * (c + (S + 1)) ≤ 2 ^ 14
  calc _ ≤ 77 * (77 + 39) := Nat.mul_le_mul hc (by omega)
    _ ≤ _ := by norm_num

end VolumeGap.SmallRange
