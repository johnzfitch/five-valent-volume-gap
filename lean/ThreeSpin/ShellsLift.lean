/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: a recurrence for the lists of the
polynomial test. `P`, `Q`, `F` are the values at one node `y` of the monic orthogonal polynomials of the
weights `W`, `Z`, `W Z`; `h`, `g`, `d` are their squared norms, `u`, `v`, `w` the links. In the scale
`t i = d r * z i / (h i * g (r - i))` the list of the degree `r` follows from the lists of the degrees
`r - 1` and `r - 2` by one summation of tails (`Rep.even`, `Rep.odd`), and an auxiliary list `Aux`
expands `P (k + 1) * Q k`.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Field

namespace ThreeSpin.Sh

open Finset

/-- The three-term data at one node. -/
structure Chain (y : ℚ) (P h u : ℕ → ℚ) (N : ℕ) : Prop where
  one : P 1 = y * P 0
  rec' : ∀ i, P (i + 2) = y * P (i + 1) - u (i + 1) * P i
  norm : ∀ i < N, h (i + 1) = u (i + 1) * h i
  pos : ∀ i ≤ N, 0 < h i

variable {y : ℚ} {P Q F h g d u v w : ℕ → ℚ} {M N L : ℕ}

theorem Chain.mul_succ (hQ : Chain y Q g v N) (i : ℕ) : y * Q (i + 1) = Q (i + 2) + v (i + 1) * Q i := by
  rw [hQ.rec']; ring

/-- Two expansions of `y P_i Q_j`, summed. -/
theorem embed_aux (hP : Chain y P h u M) (hQ : Chain y Q g v N) (n : ℕ) (hn : n + 1 ≤ N) (K : ℕ → ℚ) :
    ∀ k ≤ n, k ≤ M → ∑ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (n - i)) * (P i * Q (n - i)) +
        K (k + 1) / (h k * g (n - k)) * (P k * Q (n - k)) =
      ∑ i ∈ range (k + 1), K i / (h i * g (n + 1 - i)) *
        (P (i + 1) * Q (n + 1 - i) - P i * Q (n + 2 - i)) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    have h0 := (hP.pos 0 (by omega)).ne'
    have g0 := (hQ.pos n (by omega)).ne'
    have g1 := (hQ.pos (n + 1) (by omega)).ne'
    have e := hQ.norm n (by omega)
    have hv : v (n + 1) ≠ 0 := fun h => g1 (by rw [e, h, zero_mul])
    simp only [zero_add, sum_range_one, Nat.sub_zero, hP.one]
    rw [e, hQ.rec']
    field_simp
    ring
  | succ k ih =>
    intro hk hM
    rw [sum_range_succ, sum_range_succ (n := k + 1), ← ih (by omega) (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
    have a1 : k + 1 + j - (k + 1) = j := by omega
    have a2 : k + 1 + j - k = j + 1 := by omega
    have a3 : k + 1 + j + 1 - (k + 1) = j + 1 := by omega
    have a4 : k + 1 + j + 2 - (k + 1) = j + 2 := by omega
    rw [a1, a2, a3, a4]
    have h0 := (hP.pos k (by omega)).ne'
    have h1 := (hP.pos (k + 1) (by omega)).ne'
    have g0 := (hQ.pos j (by omega)).ne'
    have g1 := (hQ.pos (j + 1) (by omega)).ne'
    have e := hQ.norm j (by omega)
    have f := hP.norm k (by omega)
    have hv : v (j + 1) ≠ 0 := fun h => g1 (by rw [e, h, zero_mul])
    have hu : u (k + 1) ≠ 0 := fun h => h1 (by rw [f, h, zero_mul])
    rw [e, f, hP.rec', hQ.rec']
    field_simp
    ring

/-- The combination of the tails, collected at each `e i`. -/
theorem shift_aux (hP : ∀ i < M, h (i + 1) = u (i + 1) * h i) (hP0 : ∀ i ≤ M, h i ≠ 0) (hu : u 0 = 0)
    (hQ : ∀ i < N, g (i + 1) = v (i + 1) * g i) (hQ0 : ∀ i ≤ N, g i ≠ 0)
    (n k : ℕ) (hn : n + 2 ≤ N) (hk : k ≤ n) (hM : k + 1 ≤ M) (K e : ℕ → ℚ) (hK : K (k + 1) = 0) :
    ∑ i ∈ range (k + 1), K i / (h i * g (n + 1 - i)) * (e (i + 1) - e i) =
      ∑ i ∈ range (k + 2), (u i * K (i - 1) - v (n + 2 - i) * K i) / (h i * g (n + 2 - i)) * e i := by
  have key : ∀ i ∈ range (k + 2), (u i * K (i - 1) - v (n + 2 - i) * K i) / (h i * g (n + 2 - i)) * e i =
      u i * K (i - 1) / (h i * g (n + 2 - i)) * e i - K i / (h i * g (n + 1 - i)) * e i := by
    intro i hi
    have hi := mem_range.1 hi
    obtain ⟨j, hj⟩ : ∃ j, n + 2 = i + (j + 1) := ⟨n + 1 - i, by omega⟩
    have a1 : n + 2 - i = j + 1 := by omega
    have a2 : n + 1 - i = j := by omega
    have g0 := hQ0 j (by omega)
    have g1 := hQ0 (j + 1) (by omega)
    have e' := hQ j (by omega)
    have h0 := hP0 i (by omega)
    have hv : v (j + 1) ≠ 0 := fun h => g1 (by rw [e', h, zero_mul])
    rw [a1, a2, e']
    field_simp
  rw [sum_congr rfl key, sum_sub_distrib, sum_range_succ' _ (k + 1),
    sum_range_succ (fun i => K i / (h i * g (n + 1 - i)) * e i) (k + 1), hK, hu]
  simp only [zero_mul, zero_div, add_zero, mul_sub, sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have h0 := hP0 i (by omega)
  have h1 := hP0 (i + 1) (by omega)
  have e' := hP i (by omega)
  have hu : u (i + 1) ≠ 0 := fun h => h1 (by rw [e', h, zero_mul])
  have g0 := hQ0 (n + 1 - i) (by omega)
  have a1 : n + 2 - (i + 1) = n + 1 - i := by omega
  rw [a1, e', Nat.add_sub_cancel]
  field_simp

/-- `F r` in the products, in the scale of the lists; the second part is the leading coefficient. -/
structure Rep (P Q F h g d : ℕ → ℚ) (r : ℕ) (z : ℕ → ℚ) : Prop where
  eq : F r = d r * ∑ i ∈ range (r / 2 + 1), z i / (h i * g (r - i)) * (P i * Q (r - i))
  one : d r * ∑ i ∈ range (r / 2 + 1), z i / (h i * g (r - i)) = 1

/-- The expansion of `P (k + 1) * Q k`, of degree `2 k + 1`. -/
def Aux (P Q h g : ℕ → ℚ) (k : ℕ) (c : ℕ → ℚ) : Prop :=
  P (k + 1) * Q k = h (k + 1) * g k *
    ∑ i ∈ range (k + 1), c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i))

theorem Aux.zero (hP : Chain y P h u M) (hQ : Chain y Q g v N) (hM : 1 ≤ M) (hN : 1 ≤ N) (c : ℕ → ℚ)
    (hc : c 0 * u 1 = v 1) : Aux P Q h g 0 c := by
  have h0 := (hP.pos 0 (by omega)).ne'
  have h1 := (hP.pos 1 (by omega)).ne'
  have g0 := (hQ.pos 0 (by omega)).ne'
  have g1 := (hQ.pos 1 (by omega)).ne'
  have e := hQ.norm 0 (by omega)
  have f := hP.norm 0 (by omega)
  simp only [Aux, zero_add, sum_range_one, Nat.sub_zero, mul_zero] at *
  rw [hP.one, hQ.one, f, e, ← hc]
  have hu : u 1 ≠ 0 := fun h => h1 (by rw [f, h, zero_mul])
  have hc0 : c 0 ≠ 0 := fun h => g1 (by rw [e, ← hc, h]; ring)
  field_simp

/-- One step of the auxiliary list: `K` are the tails of `δ_{i,k} - c`. -/
theorem Aux.succ (hP : Chain y P h u M) (hQ : Chain y Q g v N) (hu : u 0 = 0) (k : ℕ) (hM : k + 2 ≤ M)
    (hN : 2 * k + 3 ≤ N) {c c' K : ℕ → ℚ} (hc : Aux P Q h g k c) (hK0 : K (k + 1) = 0)
    (hK : ∀ i ≤ k, K i = (if i = k then 1 else 0) - c i + K (i + 1))
    (h' : ∀ i ≤ k + 1, c' i * u (k + 2) =
      (if i = k + 1 then v (k + 2) else 0) + v (2 * k + 3 - i) * K i - u i * K (i - 1)) :
    Aux P Q h g (k + 1) c' := by
  have hpos := fun i hi => (hP.pos i hi).ne'
  have gpos := fun i hi => (hQ.pos i hi).ne'
  have A := embed_aux hP hQ (2 * k + 1) (by omega) K k (by omega) (by omega)
  have B := shift_aux hP.norm hpos hu hQ.norm gpos (2 * k + 1) k (by omega) (by omega) (by omega) K
    (fun i => P i * Q (2 * k + 3 - i)) hK0
  have B' : ∑ i ∈ range (k + 1), K i / (h i * g (2 * k + 1 + 1 - i)) *
        (P (i + 1) * Q (2 * k + 1 + 1 - i) - P i * Q (2 * k + 1 + 2 - i)) =
      ∑ i ∈ range (k + 2), (u i * K (i - 1) - v (2 * k + 1 + 2 - i) * K i) /
        (h i * g (2 * k + 1 + 2 - i)) * (P i * Q (2 * k + 3 - i)) := by
    rw [← B]
    refine sum_congr rfl fun i hi => ?_
    have a : 2 * k + 3 - (i + 1) = 2 * k + 1 + 1 - i := by omega
    simp only [a]
  rw [B', hK0, zero_div, zero_mul, add_zero] at A
  have A1 : ∑ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) =
      P k * Q (k + 1) / (h k * g (k + 1)) -
        ∑ i ∈ range (k + 1), c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) := by
    have e : ∀ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) =
        (if i = k then P k * Q (k + 1) / (h k * g (k + 1)) else 0) -
          c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) := by
      intro i hi
      rw [hK i (by have := mem_range.1 hi; omega)]
      split_ifs with hik
      · subst hik
        have a : 2 * i + 1 - i = i + 1 := by omega
        rw [a]; ring
      · ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq' (range (k + 1)) k]
    simp
  rw [A1] at A
  have hk0 := hpos k (by omega)
  have hk1 := hpos (k + 1) (by omega)
  have hk2 := hpos (k + 2) (by omega)
  have gk0 := gpos k (by omega)
  have gk1 := gpos (k + 1) (by omega)
  have gk2 := gpos (k + 2) (by omega)
  have n1 := hP.norm k (by omega)
  have n2 := hP.norm (k + 1) (by omega)
  have m1 := hQ.norm k (by omega)
  have m2 := hQ.norm (k + 1) (by omega)
  have hu1 : u (k + 1) ≠ 0 := fun h => hk1 (by rw [n1, h, zero_mul])
  have hu2 : u (k + 2) ≠ 0 := fun h => hk2 (by rw [n2, h, zero_mul])
  have hv1 : v (k + 1) ≠ 0 := fun h => gk1 (by rw [m1, h, zero_mul])
  have hv2 : v (k + 2) ≠ 0 := fun h => gk2 (by rw [m2, h, zero_mul])
  -- the new list
  have C : u (k + 2) * ∑ i ∈ range (k + 2), c' i / (h i * g (2 * k + 3 - i)) * (P i * Q (2 * k + 3 - i)) =
      v (k + 2) / (h (k + 1) * g (k + 2)) * (P (k + 1) * Q (k + 2)) -
      ∑ i ∈ range (k + 2), (u i * K (i - 1) - v (2 * k + 1 + 2 - i) * K i) /
        (h i * g (2 * k + 1 + 2 - i)) * (P i * Q (2 * k + 3 - i)) := by
    have e : ∀ i ∈ range (k + 2), u (k + 2) * (c' i / (h i * g (2 * k + 3 - i)) * (P i * Q (2 * k + 3 - i))) =
        (if i = k + 1 then v (k + 2) / (h (k + 1) * g (k + 2)) * (P (k + 1) * Q (k + 2)) else 0) -
          (u i * K (i - 1) - v (2 * k + 1 + 2 - i) * K i) /
        (h i * g (2 * k + 1 + 2 - i)) * (P i * Q (2 * k + 3 - i)) := by
      intro i hi
      have := h' i (by have := mem_range.1 hi; omega)
      have r : u (k + 2) * (c' i / (h i * g (2 * k + 3 - i)) * (P i * Q (2 * k + 3 - i))) =
        (c' i * u (k + 2)) / (h i * g (2 * k + 3 - i)) * (P i * Q (2 * k + 3 - i)) := by ring
      rw [r, this]
      split_ifs with hik
      · subst hik
        have a : 2 * k + 3 - (k + 1) = k + 2 := by omega
        rw [a]; ring
      · ring
    rw [mul_sum, sum_congr rfl e, sum_sub_distrib, sum_ite_eq' (range (k + 2)) (k + 1)]
    simp
  rw [← A] at C
  unfold Aux at hc ⊢
  have hS : ∑ i ∈ range (k + 1), c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) =
      P (k + 1) * Q k / (h (k + 1) * g k) := by
    rw [hc]; field_simp
  rw [hS] at C
  have C' : ∑ i ∈ range (k + 2), c' i / (h i * g (2 * k + 3 - i)) * (P i * Q (2 * k + 3 - i)) =
      (v (k + 2) / (h (k + 1) * g (k + 2)) * (P (k + 1) * Q (k + 2)) -
        (P k * Q (k + 1) / (h k * g (k + 1)) - P (k + 1) * Q k / (h (k + 1) * g k))) / u (k + 2) := by
    rw [← C]; field_simp
  have a : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
  rw [a, show k + 1 + 1 = k + 2 from rfl, C', n2, m2, m1, n1, hP.rec' k, hQ.rec' k]
  field_simp
  ring

/-- The common part of the two steps. `s` is the difference of consecutive tails. -/
theorem Rep.step (hP : Chain y P h u M) (hQ : Chain y Q g v N) (hF : Chain y F d w L) (hu : u 0 = 0)
    (n k : ℕ) (hk : (n + 2) / 2 = k + 1) (hM : k + 1 ≤ M) (hN : n + 2 ≤ N) (hL : n + 2 ≤ L)
    {z z1 K : ℕ → ℚ} (hK0 : K (k + 1) = 0)
    (hz : ∀ i ≤ k + 1, z i * w (n + 2) = v (n + 2 - i) * (z1 i - K i) + u i * K (i - 1))
    (h1 : d (n + 1) * ∑ i ∈ range (k + 2), z1 i / (h i * g (n + 1 - i)) = 1)
    (h2 : F (n + 2) = d (n + 1) * (∑ i ∈ range (k + 2), z1 i / (h i * g (n + 1 - i)) * (P i * Q (n + 2 - i)) +
      ∑ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (n - i)) * (P i * Q (n - i)))) :
    Rep P Q F h g d (n + 2) z := by
  have hpos := fun i hi => (hP.pos i hi).ne'
  have gpos := fun i hi => (hQ.pos i hi).ne'
  have dn := hF.norm (n + 1) (by omega)
  have d0 := (hF.pos (n + 1) (by omega)).ne'
  have d1 := (hF.pos (n + 2) (by omega)).ne'
  have hw : w (n + 2) ≠ 0 := fun h => d1 (by rw [dn, h, zero_mul])
  have key : ∀ e : ℕ → ℚ, d (n + 2) * ∑ i ∈ range (k + 2), z i / (h i * g (n + 2 - i)) * e i =
      d (n + 1) * (∑ i ∈ range (k + 2), z1 i / (h i * g (n + 1 - i)) * e i +
        ∑ i ∈ range (k + 1), K i / (h i * g (n + 1 - i)) * (e (i + 1) - e i)) := by
    intro e
    rw [shift_aux hP.norm hpos hu hQ.norm gpos n k (by omega) (by omega) (by omega) K e hK0,
      ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨j, hj⟩ : ∃ j, n + 2 = i + (j + 1) := ⟨n + 1 - i, by omega⟩
    have a1 : n + 2 - i = j + 1 := by omega
    have a2 : n + 1 - i = j := by omega
    have g0 := gpos j (by omega)
    have g1 := gpos (j + 1) (by omega)
    have e' := hQ.norm j (by omega)
    have h0 := hpos i (by omega)
    have hv : v (j + 1) ≠ 0 := fun h => g1 (by rw [e', h, zero_mul])
    have Z := hz i (by omega)
    rw [a1] at Z
    rw [a1, a2, e', dn]
    have : w (n + 2) * d (n + 1) * (z i / (h i * (v (j + 1) * g j)) * e i) =
      d (n + 1) * ((z i * w (n + 2)) / (h i * (v (j + 1) * g j)) * e i) := by ring
    rw [show n + 1 + 1 = n + 2 from rfl, this, Z]
    field_simp
    ring
  have A := embed_aux hP hQ n (by omega) K k (by omega) (by omega)
  rw [hK0, zero_div, zero_mul, add_zero] at A
  constructor
  · rw [hk, key fun i => P i * Q (n + 2 - i), h2, A]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have a : n + 2 - (i + 1) = n + 1 - i := by omega
    rw [a]
  · have := key fun _ => 1
    rw [hk]
    simpa [h1] using this

theorem Rep.even (hP : Chain y P h u M) (hQ : Chain y Q g v N) (hF : Chain y F d w L) (hu : u 0 = 0)
    (k : ℕ) (hM : k + 1 ≤ M) (hN : 2 * k + 2 ≤ N) (hL : 2 * k + 2 ≤ L)
    {z z1 z2 K : ℕ → ℚ} (R1 : Rep P Q F h g d (2 * k + 1) z1) (R2 : Rep P Q F h g d (2 * k) z2)
    (hz1 : z1 (k + 1) = 0) (hK0 : K (k + 1) = 0) (hK : ∀ i ≤ k, K i = z1 i - z2 i + K (i + 1))
    (hz : ∀ i ≤ k + 1, z i * w (2 * k + 2) = v (2 * k + 2 - i) * (z1 i - K i) + u i * K (i - 1)) :
    Rep P Q F h g d (2 * k + 2) z := by
  have e1 := R1.eq
  have o1 := R1.one
  have e2 := R2.eq
  rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega] at e1 o1
  rw [show 2 * k / 2 + 1 = k + 1 by omega] at e2
  refine Rep.step hP hQ hF hu (2 * k) k (by omega) hM hN hL hK0 hz ?_ ?_
  · rw [sum_range_succ, hz1]; simpa using o1
  · have dn := hF.norm (2 * k) (by omega)
    have d0 := (hF.pos (2 * k) (by omega)).ne'
    rw [hF.rec', e1, e2, sum_range_succ _ (k + 1), hz1, zero_div, zero_mul, add_zero, ← sum_add_distrib,
      mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨j, hj⟩ : ∃ j, 2 * k = i + j := ⟨2 * k - i, by omega⟩
    have a1 : 2 * k + 2 - i = j + 2 := by omega
    have a2 : 2 * k + 1 - i = j + 1 := by omega
    have a3 : 2 * k - i = j := by omega
    have g0 := (hQ.pos j (by omega)).ne'
    have g1 := (hQ.pos (j + 1) (by omega)).ne'
    have e' := hQ.norm j (by omega)
    have h0 := (hP.pos i (by omega)).ne'
    have hv : v (j + 1) ≠ 0 := fun h => g1 (by rw [e', h, zero_mul])
    rw [hK i (by omega), a1, a2, a3, e', dn, hQ.rec']
    field_simp
    ring

theorem Rep.odd (hP : Chain y P h u M) (hQ : Chain y Q g v N) (hF : Chain y F d w L) (hu : u 0 = 0)
    (k : ℕ) (hM : k + 1 ≤ M) (hN : 2 * k + 3 ≤ N) (hL : 2 * k + 3 ≤ L)
    {z z1 z2 c K : ℕ → ℚ} (R1 : Rep P Q F h g d (2 * k + 2) z1) (R2 : Rep P Q F h g d (2 * k + 1) z2)
    (hc : Aux P Q h g k c) (hK0 : K (k + 1) = 0)
    (hK : ∀ i ≤ k, K i = z1 i - z2 i + z1 (k + 1) * c i + K (i + 1))
    (hz : ∀ i ≤ k + 1, z i * w (2 * k + 3) = v (2 * k + 3 - i) * (z1 i - K i) + u i * K (i - 1)) :
    Rep P Q F h g d (2 * k + 3) z := by
  have e1 := R1.eq
  have o1 := R1.one
  have e2 := R2.eq
  rw [show (2 * k + 2) / 2 + 1 = k + 2 by omega] at e1 o1
  rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega] at e2
  refine Rep.step hP hQ hF hu (2 * k + 1) k (by omega) hM hN hL hK0 hz o1 ?_
  have dn := hF.norm (2 * k + 1) (by omega)
  have d0 := (hF.pos (2 * k + 1) (by omega)).ne'
  have hk1 := (hP.pos (k + 1) (by omega)).ne'
  have gk0 := (hQ.pos k (by omega)).ne'
  have gk1 := (hQ.pos (k + 1) (by omega)).ne'
  have m1 := hQ.norm k (by omega)
  have hv1 : v (k + 1) ≠ 0 := fun h => gk1 (by rw [m1, h, zero_mul])
  have b1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  have b2 : 2 * k + 1 + 2 - (k + 1) = k + 2 := by omega
  have b3 : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
  unfold Aux at hc
  have T : y * (z1 (k + 1) / (h (k + 1) * g (k + 1)) * (P (k + 1) * Q (k + 1))) =
      z1 (k + 1) / (h (k + 1) * g (k + 1)) * (P (k + 1) * Q (k + 2)) +
      ∑ i ∈ range (k + 1), z1 (k + 1) * (c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i))) := by
    rw [← mul_sum]
    have hS : ∑ i ∈ range (k + 1), c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) =
        P (k + 1) * Q k / (h (k + 1) * g k) := by
      rw [hc]; field_simp
    rw [hS, m1, hQ.rec' k]
    field_simp
    ring
  have S : y * ∑ i ∈ range (k + 2), z1 i / (h i * g (2 * k + 2 - i)) * (P i * Q (2 * k + 2 - i)) -
      ∑ i ∈ range (k + 1), z2 i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) =
      ∑ i ∈ range (k + 2), z1 i / (h i * g (2 * k + 1 + 1 - i)) * (P i * Q (2 * k + 1 + 2 - i)) +
      ∑ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) := by
    rw [sum_range_succ _ (k + 1), mul_add, b1, T, sum_range_succ _ (k + 1), b2, b3, mul_sum]
    have : ∑ i ∈ range (k + 1), y * (z1 i / (h i * g (2 * k + 2 - i)) * (P i * Q (2 * k + 2 - i))) +
        ∑ i ∈ range (k + 1), z1 (k + 1) * (c i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i))) =
        ∑ i ∈ range (k + 1), z1 i / (h i * g (2 * k + 1 + 1 - i)) * (P i * Q (2 * k + 1 + 2 - i)) +
        ∑ i ∈ range (k + 1), (K i - K (i + 1)) / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) +
        ∑ i ∈ range (k + 1), z2 i / (h i * g (2 * k + 1 - i)) * (P i * Q (2 * k + 1 - i)) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      obtain ⟨j, hj⟩ : ∃ j, 2 * k + 1 = i + j := ⟨2 * k + 1 - i, by omega⟩
      have a1 : 2 * k + 1 + 2 - i = j + 2 := by omega
      have a2 : 2 * k + 1 + 1 - i = j + 1 := by omega
      have a3 : 2 * k + 1 - i = j := by omega
      have g0 := (hQ.pos j (by omega)).ne'
      have g1 := (hQ.pos (j + 1) (by omega)).ne'
      have e' := hQ.norm j (by omega)
      have h0 := (hP.pos i (by omega)).ne'
      have hv : v (j + 1) ≠ 0 := fun h => g1 (by rw [e', h, zero_mul])
      rw [hK i (by omega), a1, a2, a3, e', hQ.rec']
      field_simp
      ring
    linear_combination this
  rw [show 2 * k + 1 + 2 = 2 * k + 3 from rfl] at *
  rw [show 2 * k + 3 = 2 * k + 1 + 2 from rfl, hF.rec' (2 * k + 1), show 2 * k + 1 + 1 = 2 * k + 2 from rfl,
    e1, e2, ← S, show 2 * k + 2 = 2 * k + 1 + 1 from rfl, dn]
  ring

end ThreeSpin.Sh
