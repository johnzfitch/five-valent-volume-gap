/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 1: the first limit from the sorted outer spins.
-/
import FreeEnd.Main
import FixedDifferences.Spins
import FreeEnd.RulesFirst

namespace FreeEnd

open HalfStrip FixedDifferences Filter Topology

/-! ### FROZEN statements -/

/-- **The sorted rule**, half-odd common spin: for `x ≤ y ≤ z ≤ w` the limit of `L σ₁` is `π / 2` if `y - x > w - z`, and `π` if `y - x < w - z`.
The two gaps are never equal. -/
theorem sorted_half_odd {x y z w : ℕ} (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) (hJ : HalfOdd ![x, y, z, w]) :
    y - x ≠ w - z ∧ (w - z < y - x → Tendsto (fun c => len c * spinSigma ![x, y, z, w] c 0) (𝓝[>] 0) (𝓝 (Real.pi / 2))) ∧
      (y - x < w - z → Tendsto (fun c => len c * spinSigma ![x, y, z, w] c 0) (𝓝[>] 0) (𝓝 Real.pi)) := by
  classical
  have hs : (x + y + z + w) % 2 = 1 := by simpa [HalfOdd, Fin.sum_univ_four] using hJ
  have key : Tendsto (fun c => len c * spinSigma ![x, y, z, w] c 0) (𝓝[>] 0) (𝓝 (if w - z < y - x then Real.pi / 2 else Real.pi)) := by
    by_cases hxy : x % 2 = y % 2
    · convert RulesFirst.limit_half hJ 1 (a := x) (b := y) (c := z) (d := w) rfl rfl rfl rfl hxy using 3
      rw [Xor]
      omega
    · convert RulesFirst.limit_half hJ (Equiv.swap 0 2 * Equiv.swap 1 3) (a := z) (b := w) (c := x) (d := y) rfl rfl rfl rfl (by omega) using 3
      rw [Xor]
      omega
  refine ⟨by omega, fun h => ?_, fun h => ?_⟩
  · rwa [ite_eq_left h] at key
  · rwa [ite_eq_right (by omega)] at key

/-- The number of the three splits of the four spins into pairs with equal sums. -/
def equalSplits (o : Fin 4 → ℕ) : ℕ :=
  (if o 0 + o 1 = o 2 + o 3 then 1 else 0) + (if o 0 + o 2 = o 1 + o 3 then 1 else 0) + if o 0 + o 3 = o 1 + o 2 then 1 else 0

/-- **The sorted rule**, integral common spin: the limit of `L σ₁` is `π` if an odd number of splits have equal sums, and `2π` otherwise. -/
theorem equal_sums_integral {o : Fin 4 → ℕ} (hJ : ¬HalfOdd o) :
    Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (if Odd (equalSplits o) then Real.pi else 2 * Real.pi)) := by
  classical
  have hs : (o 0 + o 1 + o 2 + o 3) % 2 = 0 := by simp only [HalfOdd, Fin.sum_univ_four] at hJ; omega
  have aux : ∀ {P Q R T : Prop} [Decidable P] [Decidable Q] [Decidable R], (T → (Q ↔ R)) → (Q → R → T) → (((if P then 1 else 0) + (if Q then 1 else 0) + if R then 1 else 0) % 2 = 1 ↔
      ((Q ∨ R) ∧ ¬T) ∧ ¬P ∨ P ∧ ¬((Q ∨ R) ∧ ¬T)) := fun {P Q R T} _ _ _ h1 h2 => by
    by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> by_cases t : T <;> simp_all
  -- in each of the six orders the two conditions agree
  have key : ∀ {a b c d : ℕ}, (((a : ℤ) - b).natAbs ≤ ((c : ℤ) - d).natAbs) →
      ((Odd ((if a + b = c + d then 1 else 0) + (if a + c = b + d then 1 else 0) + if a + d = b + c then 1 else 0)) ↔
        Xor (((c : ℤ) - d).natAbs = ((a : ℤ) - b).natAbs ∧ a ≠ b) (c + d = a + b)) := fun {a b c d} h => by
    have e1 : ((c : ℤ) - d).natAbs = ((a : ℤ) - b).natAbs ↔ a + c = b + d ∨ a + d = b + c := by omega
    have e2 : c + d = a + b ↔ a + b = c + d := eq_comm
    have e3 : a = b → (a + c = b + d ↔ a + d = b + c) := by omega
    have e4 : a + c = b + d → a + d = b + c → a = b := by omega
    rw [e1, e2, Nat.odd_iff, Xor]
    exact aux e3 e4
  have fin : ∀ π : Equiv.Perm (Fin 4), o (π 0) % 2 = o (π 1) % 2 → (((o (π 0) : ℤ) - o (π 1)).natAbs ≤ ((o (π 2) : ℤ) - o (π 3)).natAbs) →
      equalSplits o = (if o (π 0) + o (π 1) = o (π 2) + o (π 3) then 1 else 0) + (if o (π 0) + o (π 2) = o (π 1) + o (π 3) then 1 else 0) +
        (if o (π 0) + o (π 3) = o (π 1) + o (π 2) then 1 else 0) →
      Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (if Odd (equalSplits o) then Real.pi else 2 * Real.pi)) := fun π h1 h2 h3 => by
    convert RulesFirst.limit_int hJ π rfl rfl rfl rfl h1 h2 using 3
    rw [h3, key h2]
  have swap : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → o a % 2 = o b % 2 → o c % 2 = o d % 2 →
      (∀ π : Equiv.Perm (Fin 4), π 0 = a → π 1 = b → π 2 = c → π 3 = d → equalSplits o = (if o a + o b = o c + o d then 1 else 0) +
        (if o a + o c = o b + o d then 1 else 0) + (if o a + o d = o b + o c then 1 else 0)) →
      (∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = d) → (∃ π : Equiv.Perm (Fin 4), π 0 = c ∧ π 1 = d ∧ π 2 = a ∧ π 3 = b) →
      Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 (if Odd (equalSplits o) then Real.pi else 2 * Real.pi)) := by
    rintro a b c d - h1 h2 h3 ⟨π, p0, p1, p2, p3⟩ ⟨π', q0, q1, q2, q3⟩
    have h4 := h3 π p0 p1 p2 p3
    rcases le_total (((o a : ℤ) - o b).natAbs) (((o c : ℤ) - o d).natAbs) with h | h
    · refine fin π ?_ ?_ ?_ <;> simp only [p0, p1, p2, p3] <;> assumption
    · refine fin π' ?_ ?_ ?_ <;> simp only [q0, q1, q2, q3]
      · assumption
      · assumption
      · rw [h4]
        congr 1
        · congr 1 <;> refine if_congr ?_ rfl rfl <;> omega
        · refine if_congr ?_ rfl rfl; omega
  by_cases h1 : o 0 % 2 = o 1 % 2
  · exact swap 0 1 2 3 (by decide) h1 (by omega) (fun _ _ _ _ _ => rfl) (by decide) (by decide)
  · by_cases h2 : o 0 % 2 = o 2 % 2
    · refine swap 0 2 1 3 (by decide) h2 (by omega) (fun _ _ _ _ _ => ?_) (by decide) (by decide)
      rw [equalSplits]
      split_ifs <;> omega
    · refine swap 0 3 1 2 (by decide) (by omega) (by omega) (fun _ _ _ _ _ => ?_) (by decide) (by decide)
      rw [equalSplits]
      split_ifs <;> omega

/-- The limit of `L σ₁` is `π / 2`, `π` or `2π` for every four spins. -/
theorem first_limit (o : Fin 4 → ℕ) :
    ∃ a ∈ ({Real.pi / 2, Real.pi, 2 * Real.pi} : Set ℝ), Tendsto (fun c => len c * spinSigma o c 0) (𝓝[>] 0) (𝓝 a) := by
  classical
  obtain ⟨m, dn, lam, π, h, hmn⟩ := RulesFirst.exists_pattern' o
  have h1 := RulesFirst.tendsto_pattern π h hmn 0
  have hpar := parity_of_pattern h
  refine ⟨_, ?_, h1⟩
  rcases Nat.even_or_odd dn with hdn | hdn
  · rw [RulesFirst.endLevel_int hpar hdn (hmn hdn), RulesFirst.beta_two hpar hdn (hmn hdn)]
    split_ifs <;> simp
  · rw [RulesFirst.endLevel_half hpar hdn, RulesFirst.beta_one hpar hdn]
    split_ifs <;> simp

end FreeEnd
