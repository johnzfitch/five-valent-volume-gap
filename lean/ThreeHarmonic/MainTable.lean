/-
The finite check behind the table: three integers of equal parity, an odd number of them nonnegative, with a sum of harmonic numbers at most two.
-/
import ThreeHarmonic.MainSorted

namespace ThreeHarmonic.MainTable

/-- `d = |k + 1/2| - 1/2`. -/
def dist (k : ℤ) : ℕ := if 0 ≤ k then k.toNat else (-k - 1).toNat

/-- Six times the harmonic number, for `d ≤ 3`. -/
def six (d : ℕ) : ℕ := match d with
  | 0 => 0
  | 1 => 6
  | 2 => 9
  | _ => 11

theorem six_eq {d : ℕ} (h : d ≤ 3) : (six d : ℝ) = 6 * harmonic d := by
  interval_cases d <;> simp [six, harmonic, Finset.sum_range_succ] <;> norm_num

theorem le_three {d : ℕ} (h : (harmonic d : ℝ) ≤ 2) : d ≤ 3 := by
  by_contra! h1
  have h5 : ∀ n, 4 ≤ n → (harmonic 4 : ℝ) ≤ harmonic n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      rw [harmonic_succ n]
      push_cast
      have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have h2 := h5 d h1
  have h3 : (harmonic 4 : ℝ) = 25 / 12 := by
    simp [harmonic, Finset.sum_range_succ]
    norm_num
  linarith

/-- The number of nonnegative members. -/
def count (a b c : ℤ) : ℕ := (if 0 ≤ a then 1 else 0) + (if 0 ≤ b then 1 else 0) + if 0 ≤ c then 1 else 0

theorem finite_check : ∀ a ∈ Finset.Icc (-4 : ℤ) 3, ∀ b ∈ Finset.Icc (-4 : ℤ) 3, ∀ c ∈ Finset.Icc (-4 : ℤ) 3,
    a % 2 = b % 2 → a % 2 = c % 2 → count a b c % 2 = 1 → six (dist a) + six (dist b) + six (dist c) ≤ 12 →
      ∃ π : Equiv.Perm (Fin 3), (![a, b, c] (π 0), ![a, b, c] (π 1), ![a, b, c] (π 2)) ∈
        ([(0, 0, 0), (1, -1, -1), (2, 0, 0), (3, -1, -1), (0, -2, -2)] : List (ℤ × ℤ × ℤ)) := by
  decide +kernel

theorem check {a b c : ℤ} (h1 : a % 2 = b % 2) (h2 : a % 2 = c % 2) (h3 : count a b c % 2 = 1)
    (h4 : (harmonic (dist a) : ℝ) + harmonic (dist b) + harmonic (dist c) ≤ 2) :
    ∃ π : Equiv.Perm (Fin 3), (![a, b, c] (π 0), ![a, b, c] (π 1), ![a, b, c] (π 2)) ∈
      ([(0, 0, 0), (1, -1, -1), (2, 0, 0), (3, -1, -1), (0, -2, -2)] : List (ℤ × ℤ × ℤ)) := by
  have pa := MainSorted.harmonic_nonneg (dist a)
  have pb := MainSorted.harmonic_nonneg (dist b)
  have pc := MainSorted.harmonic_nonneg (dist c)
  have ha := le_three (d := dist a) (by linarith)
  have hb := le_three (d := dist b) (by linarith)
  have hc := le_three (d := dist c) (by linarith)
  have key : ∀ k : ℤ, dist k ≤ 3 → k ∈ Finset.Icc (-4 : ℤ) 3 := fun k hk => by
    rw [dist] at hk
    rw [Finset.mem_Icc]
    split_ifs at hk <;> omega
  refine finite_check a (key a ha) b (key b hb) c (key c hc) h1 h2 h3 ?_
  have h5 : ((six (dist a) + six (dist b) + six (dist c) : ℕ) : ℝ) ≤ 12 := by
    push_cast
    rw [six_eq ha, six_eq hb, six_eq hc]
    linarith
  exact_mod_cast h5

/-- Each permutation of three indices extends to four with the last one fixed. -/
theorem extend (π : Equiv.Perm (Fin 3)) : ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = (π 0).castSucc ∧ ρ 1 = (π 1).castSucc ∧ ρ 2 = (π 2).castSucc ∧ ρ 3 = 3 := by
  revert π
  decide +kernel

end ThreeHarmonic.MainTable
