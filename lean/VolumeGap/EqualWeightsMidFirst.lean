/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the two chains from the tests on boxes.
-/
import VolumeGap.EqualWeightsMid

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The column as a natural number. -/
lemma col_nat {B : ℤ} {l : ℕ} (h : (l : ℝ) / 2 ≤ (B : ℝ) / 2) : ∃ C : ℕ, B = C ∧ l ≤ C := by
  have h1 : (l : ℝ) ≤ B := by linarith
  have h2 : (l : ℤ) ≤ B := by exact_mod_cast h1
  exact ⟨B.toNat, by omega, by omega⟩

lemma line_two {o1 : ℤ × ℤ} {P : Option (ℤ × ℤ) → Prop} (h : ∃ e ∈ [none, some o1], P e) : P none ∨ P (some o1) := by
  obtain ⟨e, he, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

lemma line_three {o1 o2 : ℤ × ℤ} {P : Option (ℤ × ℤ) → Prop} (h : ∃ e ∈ [none, some o1, some o2], P e) :
    P none ∨ P (some o1) ∨ P (some o2) := by
  obtain ⟨e, he, h⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The gain of a column from one of the lines of the first chain. -/
lemma row_gain_two {a K n c κ π Q T : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hc : 0 < c) (hcn : c < n) (hκ : 0 ≤ κ) (hQ : 0 ≤ Q)
    (f1 : (c + 1) * κ ≤ c * π) (f2 : κ + c ≤ π)
    (t : ∃ e ∈ [none, some ((8 : ℤ), (0 : ℤ))],
      0 ≤ rowF a K (2 * n) (2 * c) Q T (lineV (2 * c) (32 * κ) e) (32 * κ)) :
    T / (32 * K) ≤ rowA (a / 8) (1 / K) n c * ((n - c) * (n + c) * π) / (Q / 4 * κ + rowA (a / 8) (1 / K) n c) -
      rowA (a / 8) (1 / K) n (c + 1) := by
  rcases line_two t with t | t
  · exact row_gain (e := none) ha hK hc hcn hκ hQ f1 t
  · exact row_gain (e := some (8, 0)) ha hK hc hcn hκ hQ (by push_cast; linarith) t

/-- The gain of a column from one of the lines of the second chain. -/
lemma row_gain_three {a K n c κ π Q T : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hc : 0 < c) (hcn : c < n) (hκ : 0 ≤ κ) (hQ : 0 ≤ Q)
    (f1 : (c + 1) * κ ≤ c * π) (f2 : κ + 2 / 3 * c ≤ π) (f3 : κ + (c - 3) ≤ π)
    (t : ∃ e ∈ [none, some ((5 : ℤ), (0 : ℤ)), some (8, 48)],
      0 ≤ rowF a K (2 * n) (2 * c) Q T (lineV (2 * c) (32 * κ) e) (32 * κ)) :
    T / (32 * K) ≤ rowA (a / 8) (1 / K) n c * ((n - c) * (n + c) * π) / (Q / 4 * κ + rowA (a / 8) (1 / K) n c) -
      rowA (a / 8) (1 / K) n (c + 1) := by
  rcases line_three t with t | t | t
  · exact row_gain (e := none) ha hK hc hcn hκ hQ f1 t
  · exact row_gain (e := some (5, 0)) ha hK hc hcn hκ hQ (by push_cast; linarith) t
  · exact row_gain (e := some (8, 48)) ha hK hc hcn hκ hQ (by push_cast; linarith) t

/-- The first chain when the second pair has a sum larger by `s - 1`. -/
theorem first_near (hS : S = 3 ∨ S = 4) {g ε : ℝ} {G a K : ℤ} {f V0 V1 : ℕ}
    (hg1 : ∀ x : ℝ, (G : ℝ) / 1000 ≤ x → g ^ 2 ≤ 8 * (S / 2 : ℝ) * x)
    (hG : 0 ≤ G) (ha : 0 < a) (hK : 0 < K) (hV : 36 ≤ V0)
    (hc : cover (nearB ((S : ℤ) - 2) G a K) f V0 V1 2 V1 = true)
    (h1 : V0 ≤ a₂ + a₃ + 2) (h2 : a₂ + a₃ + 2 ≤ V1) (hN : nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1)
    (hε : ε = 1 / (3 * nL a₂ a₃))
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (fA : ∀ B, ColA S a₂ a₃ a₄ a₅ B →
      ((B : ℝ) / 2 + 1) * tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ B / 2 * tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) + B / 2 ≤ tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ 5 / 4 * ((B : ℝ) / 2) ^ 2 ∧
      tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ≤ 6 * ((B : ℝ) / 2) ^ 2) :
    FirstChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn2 := nL_two a₂ a₃
  have hv36 : (36 : ℝ) ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by exact_mod_cast hV.trans h1
  have hS2 : 2 ≤ (S : ℤ) - 2 + 2 := by omega
  refine first_row hS (α := (a : ℝ) / 8) (β := 1 / K) (by positivity) (by positivity) (by linarith) cA fun B hB => hg1 _ ?_
  obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
  have b6 := cA _ hB
  obtain ⟨f1, f2, f3, f4⟩ := fA _ hB
  obtain ⟨C, rfl, hC2⟩ := col_nat (l := 2) (B := B) (by push_cast; linarith)
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((C : ℤ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hcd] at b1 b2 b3 b4 b5 b6 f1 f2 f3 f4 ⊢
  have hCc : (C : ℝ) = 2 * c := by rw [hcd]; push_cast; ring
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  simp only [rowP0, rowQ0, nSq_eq] at f4 ⊢
  rw [← hn'] at hn2 b3 hN hε f4 ⊢
  rw [hN] at b5 f4 ⊢
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = tK0 (S / 2) (mSq a₄ a₅) c := ⟨_, rfl⟩
  obtain ⟨π, hπd⟩ : ∃ π, π = tPi0 (S / 2) (mSq a₂ a₃) c := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκd]; unfold tK0; exact mul_nonneg (by linarith) (tE0_nonneg hs1 (by linarith))
  have hP : tR0 (S / 2) (c - 1) * tP (n ^ 2) (mSq a₂ a₃) (c - 1 + 1) = (n - c) * (n + c) * π := by
    rw [hπd]; unfold tPi0 tP; ring
  have hQ : tE0 (S / 2) (c - 1) * tP ((n + S / 2 - 1) ^ 2) (mSq a₄ a₅) (c - 1 + S / 2) =
      ((2 * n - 2 * c) * (2 * n + 2 * c + 2 * (S - 2))) / 4 * κ := by rw [hκd]; unfold tK0 tP; ring
  rw [← hκd, ← hπd] at f1 f2
  rw [← hκd] at f3
  have hv : ((a₂ + a₃ + 2 : ℕ) : ℝ) = 2 * n := hn2.symm
  have hCv : C + 2 ≤ a₂ + a₃ + 2 := by
    have : (C : ℝ) + 2 ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by rw [hv, hCc]; linarith
    exact_mod_cast this
  have test := near_test (y := 8 * κ / c ^ 2) (by omega) hG ha.le hK (by omega) hc h1 h2 hC2 hCv (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [hv, hCc, show 8 * κ / c ^ 2 * (2 * c) ^ 2 = 32 * κ by field_simp; ring] at test
  have hSr : (0 : ℝ) ≤ (S : ℝ) - 2 := by linarith
  have gain := row_gain_two ha'.le hK' (by linarith) (by linarith) hκ
    (by push_cast; exact mul_nonneg (by linarith) (by linarith)) f1 f2 test
  push_cast at gain
  rw [hP, hQ]
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left gain ?_) _)
  swap
  · rw [hε]
    have : 1 / (3 * n) * (((S : ℝ) - 1) / (S / 2)) ≤ 1 * (3 / 2) :=
      mul_le_mul (by rw [div_le_one (by linarith)]; linarith) hρ1 hρ0 (by norm_num)
    have h5 : 1 / (3 * n) ≤ 1 / 54 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    nlinarith
  have hn18 : 18 ≤ n := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 32 * K * (G * (2 * n) + 1000 * (2 * c * (2 * c))) / (1000 * (2 * n - 1)) / (32 * K) :=
    ⟨_, rfl⟩
  have eT : T * (1 - 1 / (2 * n)) = G / 1000 + 2 * c ^ 2 / n := by
    rw [hT]
    have : 2 * n - 1 ≠ 0 := by linarith
    field_simp
  have hT0 : 0 ≤ T := by
    rw [hT]
    have : 0 < 2 * n - 1 := by linarith
    positivity
  rw [← hT]
  have e1 : ε * (((S : ℝ) - 1) / (S / 2)) ≤ 1 / (2 * n) := by
    rw [hε, show 1 / (2 * n) = 1 / (3 * n) * (3 / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have e2 : ε * tLam (S / 2) (n ^ 2) (mSq a₂ a₃) ((n + S / 2 - 1) ^ 2) (mSq a₄ a₅) c ≤ 2 * c ^ 2 / n := by
    refine (mul_le_mul_of_nonneg_left f4 (by rw [hε]; positivity)).trans (le_of_eq ?_)
    rw [hε]; field_simp; ring
  have e3 := mul_le_mul_of_nonneg_right (sub_le_sub_left e1 1) hT0
  linarith

/-- The second chain when the first pair has the larger sum. -/
theorem second_far (hS : S = 3 ∨ S = 4) {g ε : ℝ} {s s' G z a K : ℤ} {f V0 V1 : ℕ}
    (hg2 : ∀ ε x : ℝ, 0 ≤ ε → (G : ℝ) / 1000 * (1 + ε) ≤ x → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * x)
    (hs0 : 0 ≤ s) (hs3 : s ≤ 3) (hs : ∀ x : ℝ, 4 ≤ x → (x - s) ^ 2 ≤ x * (x - s'))
    (hG : 0 ≤ G) (hz : 0 < z) (ha : 0 < a) (hK : 0 < K) (hV : 36 ≤ V0)
    (hc : cover (longB s s' G z a K) f V0 V1 4 V1 = true)
    (h1 : V0 ≤ a₂ + a₃ + 2) (h2 : a₂ + a₃ + 2 ≤ V1) (hN : nL a₄ a₅ ≤ nL a₂ a₃ - (2 - S / 2))
    (hε : ε = z / (8 * nL a₂ a₃))
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2)
    (fX : ∀ B, ColX S a₂ a₃ a₄ a₅ B →
      ((B : ℝ) / 2 + 1) * tK1 (S / 2) (mSq a₄ a₅) (B / 2) ≤ B / 2 * tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) + 2 / 3 * (B / 2) ≤ tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) + (B / 2 - 3) ≤ tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) ≤ ((B : ℝ) / 2 - s / 2) ^ 2) :
    SecondChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hs3' : (s : ℝ) ≤ 3 := by exact_mod_cast hs3
  have hn2 := nL_two a₂ a₃
  have hv36 : (36 : ℝ) ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by exact_mod_cast hV.trans h1
  have hε0 : 0 < ε := by rw [hε]; have : 0 < nL a₂ a₃ := by linarith
                         positivity
  refine second_row hS (α := (a : ℝ) / 8) (β := 1 / K) (by positivity) (by positivity) (by linarith) cX
    fun B hB => hg2 _ _ hε0.le ?_
  obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
  have b6 := cX _ hB
  obtain ⟨f1, f2, f3, f4⟩ := fX _ hB
  obtain ⟨C, rfl, hC2⟩ := col_nat (l := 4) (B := B) (by push_cast; linarith)
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((C : ℤ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hcd] at b1 b2 b3 b4 b5 b6 f1 f2 f3 f4 ⊢
  have hCc : (C : ℝ) = 2 * c := by rw [hcd]; push_cast; ring
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N, N = nL a₄ a₅ := ⟨_, rfl⟩
  simp only [rowP1, rowQ1, nSq_eq]
  rw [← hn'] at hn2 b3 hN hε ⊢
  rw [← hN'] at b5 hN ⊢
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = tK1 (S / 2) (mSq a₄ a₅) c := ⟨_, rfl⟩
  obtain ⟨π, hπd⟩ : ∃ π, π = tPi1 (S / 2) (mSq a₂ a₃) c := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκd]; unfold tK1; exact mul_nonneg (by linarith) (tE1_nonneg (by linarith))
  have hP : tR1 (S / 2) (c - 1) * tP (n ^ 2) (mSq a₂ a₃) (c - 1 + 1) = (n - c) * (n + c) * π := by
    rw [hπd]; unfold tPi1 tP; ring
  have hQ : tE1 (S / 2) (c - 1) * tP (N ^ 2) (mSq a₄ a₅) (c - 1 + (S / 2 - 2)) = (N ^ 2 - (c + S / 2 - 3) ^ 2) * κ := by
    rw [hκd]; unfold tK1 tP; ring
  rw [← hκd, ← hπd] at f1 f2 f3
  rw [← hκd] at f4
  have hv : ((a₂ + a₃ + 2 : ℕ) : ℝ) = 2 * n := hn2.symm
  have hCv : C + 2 ≤ a₂ + a₃ + 2 := by
    have : (C : ℝ) + 2 ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by rw [hv, hCc]; linarith
    exact_mod_cast this
  have hcs : 0 < c - s / 2 := by linarith
  have test := long_test (y := 8 * κ / (c - s / 2) ^ 2) hs0 (by omega) hs hG hz ha.le hK hc h1 h2 hC2 hCv
    (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [hv, hCc, show 8 * κ / (c - s / 2) ^ 2 * (2 * c - s) ^ 2 = 32 * κ by
    have h := hcs.ne'
    rw [show 2 * c - (s : ℝ) = 2 * (c - s / 2) by ring]
    generalize c - (s : ℝ) / 2 = w at h
    field_simp
    ring] at test
  have hQ0 : 0 ≤ (2 * n - 2 * c) * (2 * n + 2 * c) + 4 * (2 * c) - 4 := by
    have : 0 ≤ (2 * n - 2 * c) * (2 * n + 2 * c) := mul_nonneg (by linarith) (by linarith)
    linarith
  have gain := row_gain_three ha'.le hK' (by linarith) (by linarith) hκ hQ0 f1 f2 f3 test
  have hNn : N ^ 2 - (c + S / 2 - 3) ^ 2 ≤ ((2 * n - 2 * c) * (2 * n + 2 * c) + 4 * (2 * c) - 4) / 4 := by
    have h1 : N ^ 2 ≤ (n - (2 - S / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
    have h2 : 0 ≤ (2 - (S / 2 : ℝ)) * (n - c + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hN2 : 0 ≤ N ^ 2 - (c + S / 2 - 3) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ c + S / 2 - 3 by linarith) (show c + S / 2 - 3 ≤ N by linarith) 2
    linarith
  have hW : 0 < rowA ((a : ℝ) / 8) (1 / K) n c := by
    unfold rowA
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by have : 0 < c := by linarith
                                                            positivity)
  have hπ : 0 ≤ (n - c) * (n + c) * π :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have mono : rowA ((a : ℝ) / 8) (1 / K) n c * ((n - c) * (n + c) * π) /
      (((2 * n - 2 * c) * (2 * n + 2 * c) + 4 * (2 * c) - 4) / 4 * κ + rowA ((a : ℝ) / 8) (1 / K) n c) ≤
      rowA ((a : ℝ) / 8) (1 / K) n c * ((n - c) * (n + c) * π) /
      ((N ^ 2 - (c + S / 2 - 3) ^ 2) * κ + rowA ((a : ℝ) / 8) (1 / K) n c) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right hNn hκ
    linarith
  rw [hP, hQ]
  have fin := mul_le_mul_of_nonneg_left (gain.trans (sub_le_sub_right mono _)) hε0.le
  refine le_trans (le_of_eq ?_) fin
  rw [hε]
  have : 0 < n := by linarith
  field_simp
  ring

end VolumeGap
