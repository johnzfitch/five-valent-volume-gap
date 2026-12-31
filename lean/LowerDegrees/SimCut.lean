/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: the cutoff, the two estimates that combine
the cutoff, the links and the differences of the array, and the kernel of the leading part.
-/
import LowerDegrees.SimDiscrete
import LowerDegrees.SimSquare

namespace LowerDegrees

open Finset Polynomial

/-- The cutoff `(1 - g n²)₊²`. -/
noncomputable def simX (g : ℝ) (n : ℕ) : ℝ := max 0 (1 - g * (n : ℝ) ^ 2) ^ 2

section cut
variable {g : ℝ}

theorem simX_nonneg (g : ℝ) (n : ℕ) : 0 ≤ simX g n := sq_nonneg _

theorem simX_le (hg : 0 ≤ g) (n : ℕ) : simX g n ≤ 1 := by
  have h1 : max 0 (1 - g * (n : ℝ) ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg (n : ℝ)])
  exact pow_le_one₀ (le_max_left _ _) h1

theorem simX_zero {n : ℕ} (h : 1 ≤ g * (n : ℝ) ^ 2) : simX g n = 0 := by
  rw [simX, max_eq_left (by linarith)]; ring

theorem simX_one (hg : 0 ≤ g) (n : ℕ) : 1 - simX g n ≤ 2 * g * (n : ℝ) ^ 2 := by
  unfold simX
  have h0 : 0 ≤ g * (n : ℝ) ^ 2 := by positivity
  rcases le_total 0 (1 - g * (n : ℝ) ^ 2) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem sim_pos_sq (A z : ℝ) : 0 ≤ max 0 z ^ 2 - max 0 A ^ 2 - 2 * max 0 A * (z - A) ∧
    max 0 z ^ 2 - max 0 A ^ 2 - 2 * max 0 A * (z - A) ≤ (z - A) ^ 2 := by
  rcases le_total 0 A with hA | hA <;> rcases le_total 0 z with hz | hz <;>
    simp only [max_eq_left, max_eq_right, hA, hz] <;> constructor <;> nlinarith [sq_nonneg (z - A)]

theorem sim_pos_lip {A z : ℝ} (hA : A ≤ 1) (hz : z ≤ 1) : |max 0 z ^ 2 - max 0 A ^ 2| ≤ 2 * |z - A| := by
  have h1 : |max 0 z - max 0 A| ≤ |z - A| := by
    have := abs_max_sub_max_le_abs z A 0
    rwa [max_comm z, max_comm A] at this
  have h2 : |max 0 z + max 0 A| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]
    linarith [max_le zero_le_one hz, max_le zero_le_one hA]
  rw [show max 0 z ^ 2 - max 0 A ^ 2 = (max 0 z + max 0 A) * (max 0 z - max 0 A) by ring, abs_mul]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)

theorem simX_pred (hg : 0 ≤ g) {n : ℕ} (hn : 1 ≤ n) : |simX g (n - 1) - simX g n| ≤ 6 * g * n := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (sim_pos_lip (by nlinarith [sq_nonneg (n : ℝ)]) (by nlinarith [sq_nonneg ((n - 1 : ℕ) : ℝ)])).trans ?_
  rw [Nat.cast_sub hn, Nat.cast_one,
    show 1 - g * ((n : ℝ) - 1) ^ 2 - (1 - g * (n : ℝ) ^ 2) = g * (2 * n - 1) by ring,
    abs_of_nonneg (mul_nonneg hg (by linarith))]
  nlinarith

theorem simX_succ (hg : 0 ≤ g) {n : ℕ} (hn : 1 ≤ n) : |simX g (n + 1) - simX g n| ≤ 6 * g * n := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (sim_pos_lip (by nlinarith [sq_nonneg (n : ℝ)]) (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])).trans ?_
  rw [Nat.cast_add, Nat.cast_one,
    show 1 - g * ((n : ℝ) + 1) ^ 2 - (1 - g * (n : ℝ) ^ 2) = -(g * (2 * n + 1)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg hg (by linarith))]
  nlinarith

theorem simX_second (hg : 0 ≤ g) {n : ℕ} (hn : 1 ≤ n) :
    |simX g (n - 1) - 2 * simX g n + simX g (n + 1)| ≤ 100 * g := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (g * (n : ℝ) ^ 2) 4 with h4 | h4
  · set A := 1 - g * (n : ℝ) ^ 2 with hA
    have a1 := sim_pos_sq A (1 - g * ((n - 1 : ℕ) : ℝ) ^ 2)
    have a2 := sim_pos_sq A (1 - g * ((n + 1 : ℕ) : ℝ) ^ 2)
    have P0 : 0 ≤ max 0 A := le_max_left _ _
    have P1 : max 0 A ≤ 1 := max_le zero_le_one (by rw [hA]; nlinarith)
    have z1 : 1 - g * ((n - 1 : ℕ) : ℝ) ^ 2 - A = g * (2 * n - 1) := by
      rw [Nat.cast_sub hn, Nat.cast_one, hA]; ring
    have z2 : 1 - g * ((n + 1 : ℕ) : ℝ) ^ 2 - A = -(g * (2 * n + 1)) := by
      rw [Nat.cast_add, Nat.cast_one, hA]; ring
    rw [z1] at a1; rw [z2] at a2
    have b : ∀ c : ℝ, 0 ≤ c → c ≤ 3 * n → (g * c) ^ 2 ≤ 36 * g := by
      intro c c0 c1
      have : c ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by nlinarith
      calc (g * c) ^ 2 = g * (g * c ^ 2) := by ring
        _ ≤ g * (g * (9 * (n : ℝ) ^ 2)) := by gcongr
        _ ≤ 36 * g := by nlinarith
    have b1 := b (2 * n - 1) (by linarith) (by linarith)
    have b2 := b (2 * n + 1) (by linarith) (by linarith)
    have gP : max 0 A * g ≤ g := mul_le_of_le_one_left hg P1
    have gP0 : 0 ≤ max 0 A * g := mul_nonneg P0 hg
    unfold simX
    rw [abs_le]
    constructor <;> nlinarith
  · rcases hn.eq_or_lt with rfl | hn2
    · have := simX_le hg 0; have := simX_le hg 1; have := simX_le hg 2
      have := simX_nonneg g 0; have := simX_nonneg g 1; have := simX_nonneg g 2
      simp only [Nat.cast_one, one_pow, mul_one] at h4
      norm_num
      rw [abs_le]; constructor <;> linarith
    · have h2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      rw [simX_zero (n := n) (by linarith), simX_zero (n := n - 1), simX_zero (n := n + 1)]
      · simp; positivity
      · push_cast; nlinarith
      · nlinarith [mul_nonneg hg (by nlinarith : 0 ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ 2 - (n : ℝ) ^ 2)]

end cut

theorem sim_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The coefficient at `l ≥ 1`. -/
theorem sim_combine {K κ w v u G e0 em ep e1 x0 xm xp p p' q q' : ℝ} (hκ : 0 ≤ κ) (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (x1 : |x0| ≤ 1)
    (h0 : |e0| ≤ K * w) (hm : |em| ≤ K * w) (hp : |ep| ≤ K * w) (h1 : |e1| ≤ K * w) (hG : |G| ≤ K)
    (dm : |em - e0| ≤ K * (w * v)) (dp : |ep - e0| ≤ K * (w * v))
    (d2 : |em - e0 + ep - e1 - w * v ^ 2 * G| ≤ K * (w * v ^ 3))
    (c0 : v ^ 2 * |x0 - 1| ≤ K * u) (cm : v ^ 2 * |xm - 1| ≤ K * u) (cp : v ^ 2 * |xp - 1| ≤ K * u)
    (sm : v * |xm - x0| ≤ K * u) (sp : v * |xp - x0| ≤ K * u) (s2 : |xm - 2 * x0 + xp| ≤ K * u)
    (lm : |xm * (p - (1 - κ * v ^ 2))| ≤ K * (v ^ 3 + u))
    (lp : |xp * (p' - (1 - κ * v ^ 2))| ≤ K * (v ^ 3 + u))
    (l0 : |x0 * (q - 1)| ≤ K * u) (l1 : |x0 * (q' - 1)| ≤ K * u) :
    |p * (xm * em) - q * (x0 * e0) + p' * (xp * ep) - q' * (x0 * e1) -
        (w * v ^ 2 * G - 2 * κ * v ^ 2 * e0)| ≤ (8 * K ^ 2 + K + 4 * κ * K ^ 2 + 2 * κ * K) * (w * (v ^ 3 + u)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hG
  have v3 : 0 ≤ v ^ 3 := by positivity
  have t1 := sim_mul_bound lm hm
  have t2 := sim_mul_bound lp hp
  have t3 := sim_mul_bound l0 h0
  have t4 := sim_mul_bound l1 h1
  have t5 := sim_mul_bound x1 d2
  have t6 : |(x0 - 1) * (w * v ^ 2 * G)| ≤ K * u * (w * K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w * v ^ 2)]
    calc |x0 - 1| * (w * v ^ 2 * |G|) = v ^ 2 * |x0 - 1| * (w * |G|) := by ring
      _ ≤ _ := mul_le_mul c0 (mul_le_mul_of_nonneg_left hG hw) (by positivity) (by positivity)
  have t7 := sim_mul_bound s2 h0
  have t8 : ∀ {x e : ℝ}, v * |x - x0| ≤ K * u → |e - e0| ≤ K * (w * v) →
      |(x - x0) * (e - e0)| ≤ K * u * (K * w) := by
    intro x e hx he
    rw [abs_mul]
    calc |x - x0| * |e - e0| ≤ |x - x0| * (K * (w * v)) := mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = v * |x - x0| * (K * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  have t10 : ∀ {x e : ℝ}, v ^ 2 * |x - 1| ≤ K * u → |e| ≤ K * w →
      |κ * v ^ 2 * (x - 1) * e| ≤ κ * (K * u * (K * w)) := by
    intro x e hx he
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * v ^ 2)]
    calc κ * v ^ 2 * |x - 1| * |e| = κ * (v ^ 2 * |x - 1| * |e|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hx he (abs_nonneg _) (by positivity)) hκ
  have t11 : ∀ {e : ℝ}, |e - e0| ≤ K * (w * v) → |κ * v ^ 2 * (e - e0)| ≤ κ * v ^ 2 * (K * (w * v)) := by
    intro e he
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * v ^ 2)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have t8m := t8 sm dm; have t8p := t8 sp dp
  have t10m := t10 cm hm; have t10p := t10 cp hp
  have t11m := t11 dm; have t11p := t11 dp
  have e : p * (xm * em) - q * (x0 * e0) + p' * (xp * ep) - q' * (x0 * e1) -
        (w * v ^ 2 * G - 2 * κ * v ^ 2 * e0) =
      xm * (p - (1 - κ * v ^ 2)) * em + xp * (p' - (1 - κ * v ^ 2)) * ep - x0 * (q - 1) * e0 -
        x0 * (q' - 1) * e1 + x0 * (em - e0 + ep - e1 - w * v ^ 2 * G) + (x0 - 1) * (w * v ^ 2 * G) +
        (xm - 2 * x0 + xp) * e0 + (xm - x0) * (em - e0) + (xp - x0) * (ep - e0) -
        κ * v ^ 2 * (xm - 1) * em - κ * v ^ 2 * (xp - 1) * ep - κ * v ^ 2 * (em - e0) -
        κ * v ^ 2 * (ep - e0) := by ring
  rw [e]
  have fin : K * (v ^ 3 + u) * (K * w) + K * (v ^ 3 + u) * (K * w) + K * u * (K * w) + K * u * (K * w) +
      1 * (K * (w * v ^ 3)) + K * u * (w * K) + K * u * (K * w) + K * u * (K * w) + K * u * (K * w) +
      κ * (K * u * (K * w)) + κ * (K * u * (K * w)) + κ * v ^ 2 * (K * (w * v)) + κ * v ^ 2 * (K * (w * v)) ≤
      (8 * K ^ 2 + K + 4 * κ * K ^ 2 + 2 * κ * K) * (w * (v ^ 3 + u)) := by
    have : 0 ≤ (6 * K ^ 2 + 4 * κ * K ^ 2) * (w * v ^ 3) + (K + 2 * κ * K ^ 2 + 2 * κ * K) * (w * u) := by
      positivity
    linarith
  refine le_trans ?_ fin
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2,
    t8m.1, t8m.2, t8p.1, t8p.2, t10m.1, t10m.2, t10p.1, t10p.2, t11m.1, t11m.2, t11p.1, t11p.2]

/-- The coefficient at `l = 0`, without the first layer. -/
theorem sim_combine_zero {K w v s D e0 em x0 xm p q : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (x1 : |x0| ≤ 1) (h0 : |e0| ≤ K * w) (hm : |em| ≤ K * w) (hD : |D| ≤ K)
    (d1 : |em - e0 - w * v * D| ≤ K * (w * v ^ 2)) (c0 : v * |x0 - 1| ≤ K * s) (sm : |xm - x0| ≤ K * s)
    (lm : |xm * (p - 1)| ≤ K * (v ^ 2 + s)) (l0 : |x0 * (q - 1)| ≤ K * s) :
    |p * (xm * em) - q * (x0 * e0) - w * v * D| ≤ (4 * K ^ 2 + K) * (w * (v ^ 2 + s)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hD
  have t1 := sim_mul_bound lm hm
  have t2 := sim_mul_bound l0 h0
  have t3 := sim_mul_bound sm hm
  have t4 := sim_mul_bound x1 d1
  have t5 : |(x0 - 1) * (w * v * D)| ≤ K * s * (w * K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w * v)]
    calc |x0 - 1| * (w * v * |D|) = v * |x0 - 1| * (w * |D|) := by ring
      _ ≤ _ := mul_le_mul c0 (mul_le_mul_of_nonneg_left hD hw) (by positivity) (by positivity)
  have e : p * (xm * em) - q * (x0 * e0) - w * v * D = xm * (p - 1) * em - x0 * (q - 1) * e0 +
      (xm - x0) * em + x0 * (em - e0 - w * v * D) + (x0 - 1) * (w * v * D) := by ring
  rw [e]
  have fin : K * (v ^ 2 + s) * (K * w) + K * s * (K * w) + K * s * (K * w) + 1 * (K * (w * v ^ 2)) +
      K * s * (w * K) ≤ (4 * K ^ 2 + K) * (w * (v ^ 2 + s)) := by
    have : 0 ≤ 3 * K ^ 2 * (w * v ^ 2) + K * (w * s) := by positivity
    linarith
  refine le_trans ?_ fin
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

end LowerDegrees
