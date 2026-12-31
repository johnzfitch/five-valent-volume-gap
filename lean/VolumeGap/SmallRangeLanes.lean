/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: numbers made of lanes of `k` bits,
`∑ i < n, f i * 2 ^ (k * i)`, and the operations of the checker on them.
-/
import VolumeGap.SmallRangeCode
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace VolumeGap.SmallRange

open Finset

@[simp] lemma frc_eq {α : Type} (n : ℕ) (k : ℕ → α) : frc n k = k n := rfl

lemma prd_eq {α : Type} (n : ℕ) (k : ℕ → α) : prd n k = k (n - 1) := by cases n <;> rfl

/-- The number with the lanes `f i`. -/
def lan (k n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (k * i)

lemma lan_succ (k n : ℕ) (f : ℕ → ℕ) : lan k (n + 1) f = 2 ^ (k * n) * f n + lan k n f := by
  unfold lan; rw [sum_range_succ]; ring

lemma lan_lt {k n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ k) : lan k n f < 2 ^ (k * n) := by
  induction n with
  | zero => simp [lan]
  | succ n ih =>
    rw [lan_succ, Nat.mul_succ, pow_add]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    have h3 : 2 ^ (k * n) * (f n + 1) ≤ 2 ^ (k * n) * 2 ^ k := Nat.mul_le_mul_left _ h2
    linarith

lemma lan_congr {k n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : lan k n f = lan k n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma lan_digit {k n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ k) {j : ℕ} (hj : j < n) :
    lan k n f / 2 ^ (k * j) % 2 ^ k = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lan_succ]
    have hlt := lan_lt fun i (hi : i < n) => hf i (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · have e : 2 ^ (k * n) = 2 ^ (k * j) * (2 ^ k * 2 ^ (k * (n - j - 1))) := by
        rw [← pow_add, ← pow_add]; congr 1
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
        rw [show j + t + 1 - j - 1 = t by omega]; ring
      rw [e, show 2 ^ (k * j) * (2 ^ k * 2 ^ (k * (n - j - 1))) * f n + lan k n f =
        lan k n f + 2 ^ (k * j) * (2 ^ k * (2 ^ (k * (n - j - 1)) * f n)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih (fun i hi => hf i (by omega)) h
    · rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero, Nat.mod_eq_of_lt (hf j (by omega))]

lemma lan_inj {k n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ k) (hg : ∀ i < n, g i < 2 ^ k)
    (h : lan k n f = lan k n g) {j : ℕ} (hj : j < n) : f j = g j := by
  rw [← lan_digit hf hj, h, lan_digit hg hj]

lemma lan_digits {k n u : ℕ} (hu : u < 2 ^ (k * n)) : u = lan k n fun i => u / 2 ^ (k * i) % 2 ^ k := by
  induction n generalizing u with
  | zero => simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hu; simp [lan, hu]
  | succ n ih =>
    rw [lan_succ]
    have h1 : u / 2 ^ (k * n) < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; convert hu using 2; ring
    rw [Nat.mod_eq_of_lt h1]
    have h2 := ih (Nat.mod_lt u (show 0 < 2 ^ (k * n) by positivity))
    have h3 : lan k n (fun i => u / 2 ^ (k * i) % 2 ^ k) = u % 2 ^ (k * n) := by
      rw [h2]
      refine lan_congr fun i hi => ?_
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hi
      rw [show k * (i + t + 1) = k * i + (k + k * t) by ring, pow_add, pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [h3, Nat.div_add_mod]

/-- The conjunction acts in each lane. -/
lemma lan_land {k n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ k) (hg : ∀ i < n, g i < 2 ^ k) :
    Nat.land (lan k n f) (lan k n g) = lan k n fun i => Nat.land (f i) (g i) := by
  change lan k n f &&& lan k n g = lan k n fun i => f i &&& g i
  induction n with
  | zero => simp [lan]
  | succ n ih =>
    have h1 := lan_lt fun i (hi : i < n) => hf i (by omega)
    have h2 := lan_lt fun i (hi : i < n) => hg i (by omega)
    have e := ih (fun i hi => hf i (by omega)) fun i hi => hg i (by omega)
    have h3 : lan k n (fun i => f i &&& g i) < 2 ^ (k * n) := e ▸ Nat.and_lt_two_pow _ h2
    rw [lan_succ, lan_succ, lan_succ]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
      Nat.testBit_two_pow_mul_add _ h3]
    split_ifs
    · rw [← e, Nat.testBit_and]
    · rw [Nat.testBit_and]

lemma ones_eq (g n : ℕ) : ones g n = ∑ i ∈ range n, 2 ^ (g * i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    change ones g n + 1 <<< (g * n) = _
    rw [Nat.one_shiftLeft]

lemma ones_lan (g n : ℕ) : ones g n = lan g n fun _ => 1 := by rw [ones_eq]; simp [lan]

lemma mul_lan (c k n : ℕ) (f : ℕ → ℕ) : c * lan k n f = lan k n fun i => c * f i := by
  unfold lan; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

lemma lan_add (k n : ℕ) (f g : ℕ → ℕ) : lan k n f + lan k n g = lan k n fun i => f i + g i := by
  unfold lan; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

/-- Only bits under `v`. -/
lemma lt_of_land_eq_zero {k v a : ℕ} (hv : v ≤ k) (ha : a < 2 ^ k) (h : Nat.land a (2 ^ k - 2 ^ v) = 0) : a < 2 ^ v := by
  change a &&& (2 ^ k - 2 ^ v) = 0 at h
  by_contra hc
  obtain ⟨j, hj, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (not_lt.1 hc)
  have hk : j < k := by
    by_contra hk
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos (not_lt.1 hk)))
    rw [this] at hb; exact absurd hb (by simp)
  have e : 2 ^ k - 2 ^ v = 2 ^ v * (2 ^ (k - v) - 1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' hv]
  have h2 := congrArg (fun x => Nat.testBit x j) h
  simp only [Nat.testBit_and, Nat.zero_testBit, hb, Bool.true_and] at h2
  rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one] at h2
  simp at h2; omega

/-- The mask clears the bits under `v`. -/
lemma land_high {k v a : ℕ} (hv : v ≤ k) (ha : a < 2 ^ k) : Nat.land a (2 ^ k - 2 ^ v) = a / 2 ^ v * 2 ^ v := by
  change a &&& (2 ^ k - 2 ^ v) = _
  have e : 2 ^ k - 2 ^ v = 2 ^ v * (2 ^ (k - v) - 1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' hv]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, mul_comm (a / 2 ^ v), Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow]
  by_cases h1 : v ≤ j
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : j < k
    · simp [h1, show j - v < k - v by omega]
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right two_pos (not_lt.1 h2)))
      simp [this]
  · simp [h1]

lemma land_ones {k a : ℕ} (ha : a < 2 ^ k) : Nat.land a (2 ^ k - 1) = a := by
  have : Nat.land a (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod a k
  rw [this, Nat.mod_eq_of_lt ha]

lemma land_mask (k a : ℕ) : Nat.land a (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod a k

lemma land_zero' (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a

end VolumeGap.SmallRange
