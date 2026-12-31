/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the elimination from the first site of
the region, and the constants of the checker.
-/
import VolumeGap.SmallRangeRun

namespace VolumeGap.SmallRange

open Finset

lemma win_zero (n g : ℕ) (hg : g < 2 ^ 34) :
    Win n (1208925819614629174706176 * (ones 81 (n + 1) * ones (81 * (n + 1)) (n + 1)) + g) (fun _ _ => 0) := by
  refine ⟨g, hg, ?_⟩
  rw [L2_eq, sum_range_succ']
  have e : ∀ j, ∑ i ∈ range (n + 1), wl (fun _ _ => 0) g i j * 2 ^ (81 * i + 81 * (n + 1) * j) =
      ∑ i ∈ range (n + 1), 2 ^ 80 * (2 ^ (81 * i) * 2 ^ (81 * (n + 1) * j)) + if j = 0 then g else 0 := fun j => by
    rw [sum_range_succ', sum_range_succ' (fun i => 2 ^ 80 * (2 ^ (81 * i) * 2 ^ (81 * (n + 1) * j))), add_assoc]
    have h : ∀ i, wl (fun _ _ => 0) g (i + 1) j = 2 ^ 80 := fun i => by
      unfold wl; rw [ite_eq_right (fun h => absurd h.1 (Nat.succ_ne_zero i))]; norm_num
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => by rw [h, pow_add]) ?_
    have h9 : ((2 : ℤ) ^ 46).toNat = 2 ^ 46 := by norm_num
    unfold wl
    split_ifs with h1 h2 h2
    · subst h2
      norm_num
    · exact absurd h1.2 h2
    · exact absurd ⟨rfl, h2⟩ h1
    · rw [mul_zero, zero_add, pow_zero, one_mul, add_zero, add_zero, h9, ← pow_add, add_zero]
  simp only [e, Nat.succ_ne_zero, ite_false, add_zero, ite_true]
  rw [← add_assoc, ← sum_range_succ' (fun j => ∑ i ∈ range (n + 1), 2 ^ 80 * (2 ^ (81 * i) * 2 ^ (81 * (n + 1) * j))),
    sum_comm, ones_eq, ones_eq, sum_mul_sum, mul_sum]
  refine congrArg (· + g) (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by norm_num

lemma start_skip (R : PL → PL → ℕ → Bool) (E : ℕ) (P Q : PL) :
    start R E (.no P) (.no Q) = start R E P Q ∧ (∀ q r, start R E (.no P) (.yes q r Q) = start R E P Q) ∧
      ∀ p t, start R E (.yes p t P) (.no Q) = start R E P Q := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma start_yes (R : PL → PL → ℕ → Bool) (E p t q r : ℕ) (P Q : PL) :
    start R E (.yes p t P) (.yes q r Q) = R (.yes p t P) (.yes q r Q) (E + Nat.land (Nat.add t r) 4294967295) := by
  change frc _ _ = _
  rw [frc_eq]; rfl

/-- **The elimination from the first site is sound.** -/
theorem start_sound {n lam phi mp : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 20) : ∀ (P Q : PL) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ),
    start (Run n lam phi mp) (1208925819614629174706176 * (ones 81 (n + 1) * ones (81 * (n + 1)) (n + 1))) P Q = true →
    Rows n phi mp P Q X → (∀ k, z k ≠ 0 → (P.at k).isSome ∧ (Q.at k).isSome) → (∀ k, N ≤ k → z k = 0) →
    0 ≤ ∑ k ∈ range N, (rowF n X z k + ((n : ℝ) * n - lam) * z k ^ 2) := by
  generalize hE : 1208925819614629174706176 * (ones 81 (n + 1) * ones (81 * (n + 1)) (n + 1)) = E0
  have zero : ∀ (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ), (∀ k, z k = 0) →
      0 ≤ ∑ k ∈ range N, (rowF n X z k + ((n : ℝ) * n - lam) * z k ^ 2) := fun X z N hz => by simp [rowF, hz]
  have skip : ∀ (P Q P' Q' : PL) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ),
      (∀ k, P'.at (k + 1) = P.at k) → (∀ k, Q'.at (k + 1) = Q.at k) → (P'.at 0 = none ∨ Q'.at 0 = none) →
      Rows n phi mp P' Q' X → (∀ k, z k ≠ 0 → (P'.at k).isSome ∧ (Q'.at k).isSome) → (∀ k, N ≤ k → z k = 0) →
      (∀ (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ), Rows n phi mp P Q X → (∀ k, z k ≠ 0 → (P.at k).isSome ∧ (Q.at k).isSome) →
        (∀ k, N ≤ k → z k = 0) → 0 ≤ ∑ k ∈ range N, (rowF n X z k + ((n : ℝ) * n - lam) * z k ^ 2)) →
      0 ≤ ∑ k ∈ range N, (rowF n X z k + ((n : ℝ) * n - lam) * z k ^ 2) := by
    intro P Q P' Q' X z N hP hQ h0 hX hz hN ih
    have hz0 : z 0 = 0 := by
      by_contra h
      have := hz 0 h
      rcases h0 with h0 | h0 <;> rw [h0] at this <;> simp at this
    rcases N with _ | N
    · simp
    · rw [sum_range_succ']
      have h5 : rowF n X z 0 = 0 := by unfold rowF; rw [hz0]; ring
      rw [h5, hz0]
      simp only [rowF_succ]
      have := ih (fun k => X (k + 1)) (fun k => z (k + 1)) N
        (fun k p t q r hp hq => hX (k + 1) p t q r (by rw [hP, hp]) (by rw [hQ, hq]))
        (fun k hk => by have := hz (k + 1) hk; rwa [hP, hQ] at this) fun k hk => hN (k + 1) (by omega)
      linarith
  intro P
  induction P with
  | nil =>
    intro Q X z N _ _ hz _
    exact zero _ _ _ fun k => by by_contra h; exact absurd (hz k h).1 (by simp [PL.at])
  | no P ih =>
    intro Q X z N hr hX hz hN
    rcases Q with _ | Q | ⟨q, r, Q⟩
    · exact zero _ _ _ fun k => by by_contra h; exact absurd (hz k h).2 (by simp [PL.at])
    · rw [(start_skip _ _ P Q).1] at hr
      exact skip P Q _ _ X z N (fun k => rfl) (fun k => rfl) (Or.inl rfl) hX hz hN fun X z N => ih Q X z N hr
    · rw [(start_skip _ _ P Q).2.1] at hr
      exact skip P Q _ _ X z N (fun k => rfl) (fun k => rfl) (Or.inl rfl) hX hz hN fun X z N => ih Q X z N hr
  | yes p t P ih =>
    intro Q X z N hr hX hz hN
    rcases Q with _ | Q | ⟨q, r, Q⟩
    · exact zero _ _ _ fun k => by by_contra h; exact absurd (hz k h).2 (by simp [PL.at])
    · rw [(start_skip _ _ P Q).2.2] at hr
      exact skip P Q _ _ X z N (fun k => rfl) (fun k => rfl) (Or.inr rfl) hX hz hN fun X z N => ih Q X z N hr
    · rw [start_yes] at hr
      have h2 := run_sound hn1 hn _ _ _ (fun _ _ => 0) X z N hr (hE ▸ win_zero n _ (land_tag _))
        ⟨fun _ _ => rfl, fun i _ j _ => by rw [abs_zero]; positivity⟩ hX hz hN
      have h3 : winF n (fun _ _ => 0) z = 0 := by simp [winF]
      rw [h3, zero_add] at h2
      refine h2.trans (sum_le_sum fun k _ => ?_)
      have h4 : ((min k n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right k n
      have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (z k))
      linarith

/-- The bias of the form for the scale `2 ^ e`. -/
def lamN (w e : ℕ) : ℕ := Nat.shiftRight 84 e + 1 + (w + 2) * (w + 2) + 60

lemma cst_eq (w e : ℕ) (k : (PL → PL → ℕ → Bool) → ℕ → ℕ → ℕ → Bool) :
    cst w e k = k (Run (w + 1) (lamN w e) (36 + e)
        (137438953471 * (2417851639229258349412352 + Nat.shiftLeft 1 (81 * w)))) (36 + e)
      (137438953471 * (2417851639229258349412352 + Nat.shiftLeft 1 (81 * w)))
      (1208925819614629174706176 * (ones 81 (w + 1 + 1) * ones (81 * (w + 1 + 1)) (w + 1 + 1))) := by
  unfold cst Run lamN
  generalize 70368727400448 = L1
  generalize 2417851639229258315857920 = L2
  generalize 137438953471 = L3
  generalize 2417851639229258349412352 = L4
  generalize 16777343 = L5
  generalize 16777216 = L6
  generalize 2417851639229258349412351 = L7
  generalize 2417851639229241169543168 = L8
  generalize 1208925819614629174706176 = L9
  iterate 21 (refine (frc_eq _ _).trans ?_)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one]
  rw [show w + 1 + 1 = w + 2 from rfl, show w + 1 + 2 = w + 2 + 1 from rfl, mul_assoc 81 (w + 2) (w + 1)]

end VolumeGap.SmallRange
