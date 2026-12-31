/-
"Square-root growth for four outer spins of bounded diameter", Section 4: the homogeneous solutions of the model on the
first rows are the combinations of the basic regular solutions, and the size of these.
-/
import SquareRootGrowth.DiamFirstArray

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

lemma Bd_self (r m : ℕ) : Bd r m m = (X - 1) ^ r * X := by unfold Bd; rw [Bs_self]

/-- The first rows of the basic solutions span all rows with `m` sites. -/
lemma comb_first (m : ℕ) (φ : ℕ → ℝ) : ∃ b : ℕ → ℝ, ∀ i, 1 ≤ i → i ≤ m → (comb m b m).coeff i = φ i := by
  rcases m with _ | m
  · exact ⟨fun _ => 0, fun i h1 h2 => absurd h1 (by omega)⟩
  set Q : ℝ[X] := ∑ i ∈ range (m + 1), monomial i (φ (i + 1)) with hQ
  have hQc : ∀ i, i < m + 1 → Q.coeff i = φ (i + 1) := fun i hi => by
    rw [hQ, finsetSum_coeff]; simp only [coeff_monomial]
    rw [sum_ite_eq' (range (m + 1)) i, ite_eq_left (mem_range.2 hi)]
  have hQd : Q.natDegree < m + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_)
    have := mem_range.1 hi; omega
  refine ⟨fun r => (taylor 1 Q).coeff r, fun i h1 h2 => ?_⟩
  have h := sum_taylor_eq Q 1
  rw [Polynomial.sum_over_range' _ (by intro n; simp) (m + 1) (by rw [natDegree_taylor]; exact hQd)] at h
  have e : comb (m + 1) (fun r => (taylor 1 Q).coeff r) (m + 1) = X * Q := by
    refine Eq.trans ?_ (congrArg (X * ·) h)
    unfold comb
    dsimp only
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by rw [Bd_self, C_1]; ring
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [e, coeff_X_mul, hQc j (by omega)]

lemma Ak_pos {m k : ℕ} (h : m ≤ k) : 0 < Ak m ((k : ℝ) + 1) := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have h1 := Ak_sq h
  have h2 : 0 < ((k : ℝ) + 1 - m) * (k + 1 + m) / ((2 * k + 1) * (2 * k + 3)) :=
    div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
  rcases (Ak_nonneg m ((k : ℝ) + 1)).eq_or_lt with h3 | h3
  · rw [← h3] at h1; rw [← h1] at h2; norm_num at h2
  · exact h3

/-- **The homogeneous solutions of the model** through the row `R`. -/
theorem hom_expand {m R : ℕ} {H : ℕ → ℕ → ℝ} (hz : ∀ i l, i = 0 ∨ l = 0 ∨ i + l ≤ m → H i l = 0)
    (hM : ∀ i l, m ≤ i + l → i + l + 1 ≤ R → Md m H i l = 0) :
    ∃ b : ℕ → ℝ, ∀ i l, i + l ≤ R + 1 → H i l = Arr m (comb m b) i l := by
  obtain ⟨b, hb⟩ := comb_first m fun i => H i (m + 1 - i) / nu m m
  have hrow := comb_row m b
  have h0 : ∀ k < m, comb m b k = 0 := fun k hk => comb_lt b hk
  refine ⟨b, fun i l => ?_⟩
  induction h : i + l using Nat.strong_induction_on generalizing i l with
  | _ n ih =>
    intro hR
    by_cases hc : i = 0 ∨ l = 0 ∨ i + l ≤ m
    · rw [hz i l hc, Arr_zero hrow hc]
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    by_cases hf : i + l = m + 1
    · unfold Arr
      rw [show i + l - 1 = m by omega, hb i (by omega) (by omega), show m + 1 - i = l by omega,
        mul_div_cancel₀ _ (nu_pos le_rfl).ne']
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have h1 := hM i l (by omega) (by omega)
    have h2 : Md m (Arr m (comb m b)) i l = 0 := by
      rw [Md_Arr h0 (by omega), sub_eq_zero.2 (comb_sol' m b (i + l) (by omega)), coeff_zero, mul_zero]
    unfold Md at h1 h2
    rw [ih (i + l) (by omega) i l rfl (by omega), ih (i + (l + 1)) (by omega) i (l + 1) rfl (by omega),
      ih (i + 1 + l) (by omega) (i + 1) l rfl (by omega)] at h1
    have hA := Ak_pos (show m ≤ i + l by omega)
    push_cast at hA
    exact mul_left_cancel₀ hA.ne' (by linarith)

lemma Arr_comb (m : ℕ) (b : ℕ → ℝ) (i l : ℕ) : Arr m (comb m b) i l = ∑ r ∈ range m, b r * Arr m (Bd r m) i l := by
  unfold Arr comb
  rw [finsetSum_coeff, mul_sum]
  exact sum_congr rfl fun r _ => by rw [coeff_C_mul]; ring

/-- The size of the basic solutions. -/
theorem Bd_size (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ r < m, ∀ i l : ℕ, 2 ≤ i + l →
    |Arr m (Bd r m) i l| ≤ C * ((i + l - 1 : ℕ) : ℝ) ^ ((m : ℝ) - 1 / 2 - r) := by
  obtain ⟨B, hB, hb⟩ := basis_bound' m
  refine ⟨2 * ((m : ℝ) + 1) ^ m * B, by positivity, fun r hr i l hil => ?_⟩
  unfold Arr
  set k := i + l - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  by_cases h : m ≤ k
  · have h1 := (hb r hr k h).1
    have h2 := coeff_le (Bd r m k) i
    have h3 := nu_le m hk1
    have hnk := nu_nonneg m k
    rw [abs_mul, abs_of_nonneg hnk]
    have h4 : |(Bd r m k).coeff i| ≤ B * (k : ℝ) ^ (2 * m - 1 - r) := by
      have := nrm_nonneg ((1 - X) * Bd r m k); linarith
    have e : (k : ℝ) ^ ((1 / 2 : ℝ) - m) * (k : ℝ) ^ (2 * m - 1 - r) = (k : ℝ) ^ ((m : ℝ) - 1 / 2 - r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hk0]; congr 1
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    calc _ ≤ 2 * ((m : ℝ) + 1) ^ m * (k : ℝ) ^ ((1 / 2 : ℝ) - m) * (B * (k : ℝ) ^ (2 * m - 1 - r)) := by gcongr
      _ = 2 * ((m : ℝ) + 1) ^ m * B * ((k : ℝ) ^ ((1 / 2 : ℝ) - m) * (k : ℝ) ^ (2 * m - 1 - r)) := by ring
      _ = _ := by rw [e]
  · rw [nu_lt (by omega), zero_mul, abs_zero]; positivity

/-- The sum of a row of the basic solution. -/
lemma Bs_sum (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : m ≤ k) :
    (Bs m k).eval 1 * ((2 * m).factorial : ℝ) = ((k + m).descFactorial (2 * m) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  induction k, hk using Nat.le_induction with
  | base => rw [Bs_self, show n + 1 + (n + 1) = 2 * (n + 1) by ring, Nat.descFactorial_self]; simp
  | succ k hk ih =>
    have h1 := ev_Bs n (p := k + 1) (by omega)
    unfold ev at h1
    rw [Nat.add_sub_cancel] at h1
    have h2 : ((k + 1 + (n + 1)).descFactorial (2 * (n + 1)) : ℝ) =
        (k + n + 2) * ((k + 1 + n).descFactorial (2 * n + 1) : ℝ) := by
      rw [show k + 1 + (n + 1) = (k + 1 + n) + 1 by ring, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
        Nat.succ_descFactorial_succ]; push_cast; ring
    have h3 : ((k + (n + 1)).descFactorial (2 * (n + 1)) : ℝ) =
        ((k : ℝ) - n) * ((k + 1 + n).descFactorial (2 * n + 1) : ℝ) := by
      rw [show k + (n + 1) = k + 1 + n by ring, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.descFactorial_succ,
        Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have h4 : ((2 * (n + 1)).factorial : ℝ) = (2 * n + 2) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    rw [h3] at ih; rw [h2]
    rw [h4] at ih ⊢
    linear_combination ih + (2 * (n : ℝ) + 2) * h1

end SquareRootGrowth.Diam.First
