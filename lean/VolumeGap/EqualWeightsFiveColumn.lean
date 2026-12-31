/-
The slice `j₁ = 5/2`, small legs: one column of the integer checker is correct.
-/
import VolumeGap.EqualWeightsFiveCode

namespace VolumeGap

/-- The reduced squared link of a pair with `n = a + b + 2`, `m = |a - b|` at the doubled label `L`. -/
noncomputable def rT (n m L : ℝ) : ℝ := (n ^ 2 - L ^ 2) * (L ^ 2 - m ^ 2) / (L ^ 2 - 1)
def rG (S x : ℝ) : ℝ := (x + S + 2) * (x - S)

lemma stG_cast {S x : ℕ} (h : S ≤ x) : (stG S x : ℝ) = rG S x := by
  have : stG S x = (x + S + 2) * (x - S) := rfl
  rw [this, rG]; push_cast [Nat.cast_sub h]; ring

lemma rT_low {n m L : ℕ} (h : m ≤ L) (hL : L ≤ 1) : rT n m L = 0 := by
  unfold rT
  obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
  · obtain rfl : m = 0 := by omega
    simp
  · simp

lemma stT_bounds {n m L : ℕ} (h : m ≤ L) (h' : L ≤ n) :
    (stT (n * n) (m * m) (L * L) : ℝ) ≤ 16 * rT n m L ∧ 16 * rT n m L ≤ stT (n * n) (m * m) (L * L) + 1 := by
  have e : stT (n * n) (m * m) (L * L) = 16 * ((n * n - L * L) * (L * L - m * m)) / (L * L - 1) := rfl
  rcases Nat.lt_or_ge L 2 with hL | hL
  · rw [rT_low h (by omega), e, show L * L - 1 = 0 by
      obtain rfl | rfl : L = 0 ∨ L = 1 := by omega
      all_goals rfl]
    simp
  · have h1 : 1 ≤ L * L := by nlinarith
    have e2 : 16 * rT n m L = ((16 * ((n * n - L * L) * (L * L - m * m)) : ℕ) : ℝ) / ((L * L - 1 : ℕ) : ℝ) := by
      unfold rT
      push_cast [Nat.cast_sub h1, Nat.cast_sub (Nat.mul_le_mul h h), Nat.cast_sub (Nat.mul_le_mul h' h')]
      ring
    rw [e2, e]
    refine ⟨Nat.cast_div_le, ?_⟩
    have := Nat.lt_floor_add_one (((16 * ((n * n - L * L) * (L * L - m * m)) : ℕ) : ℝ) / ((L * L - 1 : ℕ) : ℝ))
    rw [Nat.floor_div_eq_div] at this
    exact this.le

lemma rT_nonneg {n m L : ℕ} (h : m ≤ L) (h' : L ≤ n) : 0 ≤ rT n m L := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · rw [rT_low h (by omega)]
  · have a1 : (m : ℝ) ≤ L := by exact_mod_cast h
    have a2 : (L : ℝ) ≤ n := by exact_mod_cast h'
    have a3 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have a4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by nlinarith)

lemma rT_mono {n n' m m' L : ℕ} (hL : 2 ≤ L) (h : m ≤ L) (h' : L ≤ n) (hn : n ≤ n') (hm : m' ≤ m) :
    rT n m L ≤ rT n' m' L := by
  have a1 : (m : ℝ) ≤ L := by exact_mod_cast h
  have a2 : (L : ℝ) ≤ n := by exact_mod_cast h'
  have a3 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have a4 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
  have a5 : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have a6 : (m' : ℝ) ≤ m := by exact_mod_cast hm
  unfold rT
  refine div_le_div_of_nonneg_right ?_ (by nlinarith)
  exact mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- A function `g₀ (n - z) (z - μ) / (z - 1) - g₁ (n - z') (z' - μ) / (z' - 1)` falls with `n`. -/
lemma slopeN {g0 g1 z z1 μ n n' : ℝ} (hz : 1 < z) (hz1 : 1 < z1) (hn : n ≤ n')
    (h : g0 * (z - μ) * (z1 - 1) ≤ g1 * (z1 - μ) * (z - 1)) :
    g0 * ((n' - z) * (z - μ) / (z - 1)) - g1 * ((n' - z1) * (z1 - μ) / (z1 - 1)) ≤
      g0 * ((n - z) * (z - μ) / (z - 1)) - g1 * ((n - z1) * (z1 - μ) / (z1 - 1)) := by
  have hz' : 0 < z - 1 := by linarith
  have hz1' : 0 < z1 - 1 := by linarith
  have e : g0 * ((n - z) * (z - μ) / (z - 1)) - g1 * ((n - z1) * (z1 - μ) / (z1 - 1)) -
      (g0 * ((n' - z) * (z - μ) / (z - 1)) - g1 * ((n' - z1) * (z1 - μ) / (z1 - 1))) =
      (n' - n) * (g1 * (z1 - μ) * (z - 1) - g0 * (z - μ) * (z1 - 1)) / ((z - 1) * (z1 - 1)) := by
    field_simp; ring
  have : 0 ≤ (n' - n) * (g1 * (z1 - μ) * (z - 1) - g0 * (z - μ) * (z1 - 1)) / ((z - 1) * (z1 - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

lemma slopeM {g0 g1 z z1 μ μ' n : ℝ} (hz : 1 < z) (hz1 : 1 < z1) (hm : μ' ≤ μ)
    (h : g1 * (n - z1) * (z - 1) ≤ g0 * (n - z) * (z1 - 1)) :
    g0 * ((n - z) * (z - μ) / (z - 1)) - g1 * ((n - z1) * (z1 - μ) / (z1 - 1)) ≤
      g0 * ((n - z) * (z - μ') / (z - 1)) - g1 * ((n - z1) * (z1 - μ') / (z1 - 1)) := by
  have hz' : 0 < z - 1 := by linarith
  have hz1' : 0 < z1 - 1 := by linarith
  have e : g0 * ((n - z) * (z - μ') / (z - 1)) - g1 * ((n - z1) * (z1 - μ') / (z1 - 1)) -
      (g0 * ((n - z) * (z - μ) / (z - 1)) - g1 * ((n - z1) * (z1 - μ) / (z1 - 1))) =
      (μ - μ') * (g0 * (n - z) * (z1 - 1) - g1 * (n - z1) * (z - 1)) / ((z - 1) * (z1 - 1)) := by
    field_simp; ring
  have : 0 ≤ (μ - μ') * (g0 * (n - z) * (z1 - 1) - g1 * (n - z1) * (z - 1)) / ((z - 1) * (z1 - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

set_option maxHeartbeats 800000 in
/-- The part of the second pair in the coupling diagonal is largest at the corner `(n', M0)`. -/
lemma corner_le {S N n' M M0 B C : ℕ} (hS : S ≤ 5) (hBC : B ≤ C + S) (hs : S ≤ B + C) (hM : M0 ≤ M) (hC : M ≤ C)
    (hn : C + 2 ≤ n') (hN : n' ≤ N) (h2 : M = M0 ∨ 2 ≤ M0 ∧
      (B + C + 2) * (C - 1) + (S + 1) * (S + 1) ≤ (B + C + 2 - 1) * (B + C + 2 - 1)) :
    rG S (B + C) * rT N M C - rG S (B + C + 2) * rT N M (C + 2) ≤
      rG S (B + C) * rT n' M0 C - rG S (B + C + 2) * rT n' M0 (C + 2) := by
  have c1 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have c2 : (S : ℝ) ≤ 5 := by exact_mod_cast hS
  have c3 : (B : ℝ) ≤ C + S := by exact_mod_cast hBC
  have c4 : (S : ℝ) ≤ B + C := by exact_mod_cast hs
  have c5 : (M0 : ℝ) ≤ M := by exact_mod_cast hM
  have c6 : (M : ℝ) ≤ C := by exact_mod_cast hC
  have c7 : (C : ℝ) + 2 ≤ n' := by exact_mod_cast hn
  have c8 : (n' : ℝ) ≤ N := by exact_mod_cast hN
  have c9 : (0 : ℝ) ≤ M0 := Nat.cast_nonneg M0
  have g0 : 0 ≤ rG S (B + C) := mul_nonneg (by linarith) (by linarith)
  have g1 : rG S (B + C + 2) = rG S (B + C) + 4 * (B + C + 2) := by unfold rG; ring
  have g1' : 0 ≤ rG S (B + C + 2) := by rw [g1]; linarith
  rcases Nat.lt_or_ge C 2 with hC2 | hC2
  · have e : M = M0 := by omega
    subst e
    rw [rT_low hC (by omega), rT_low hC (by omega)]
    have := rT_mono (n := n') (n' := N) (m := M) (m' := M) (L := C + 2) (by omega) (by omega) hn hN le_rfl
    push_cast at this
    have := mul_le_mul_of_nonneg_left this g1'
    linarith
  · have c10 : (2 : ℝ) ≤ C := by exact_mod_cast hC2
    have hz : (1 : ℝ) < (C : ℝ) ^ 2 := by nlinarith
    have hz1 : (1 : ℝ) < ((C : ℝ) + 2) ^ 2 := by nlinarith
    have s1 : rG S (B + C) * rT N M C - rG S (B + C + 2) * rT N M (C + 2) ≤
        rG S (B + C) * rT n' M C - rG S (B + C + 2) * rT n' M (C + 2) := by
      refine slopeN hz hz1 (by nlinarith) ?_
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · rw [h0, g1]
        have h3 : rG S (B + C) ≤ (B + C) * (B + C + 2) := by unfold rG; nlinarith
        have h4 : (B : ℝ) + C ≤ (C + 2) ^ 2 * (C - 1) := by nlinarith
        have h5 : rG S (B + C) * (C + 1) ≤ (B + C + 2) * ((C + 2) ^ 2 * (C - 1)) * (C + 1) :=
          mul_le_mul_of_nonneg_right (h3.trans (by nlinarith)) (by linarith)
        push_cast
        nlinarith
      · have h1 : (1 : ℝ) ≤ M := by exact_mod_cast h0
        have h3 : ((C : ℝ) ^ 2 - (M : ℝ) ^ 2) * (((C : ℝ) + 2) ^ 2 - 1) ≤ (((C : ℝ) + 2) ^ 2 - (M : ℝ) ^ 2) * ((C : ℝ) ^ 2 - 1) := by
          have : 0 ≤ ((M : ℝ) ^ 2 - 1) * (((C : ℝ) + 2) ^ 2 - (C : ℝ) ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
          linarith
        have h4 : 0 ≤ (((C : ℝ) + 2) ^ 2 - (M : ℝ) ^ 2) * ((C : ℝ) ^ 2 - 1) := mul_nonneg (by nlinarith) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h3 g0
        have h6 := mul_le_mul_of_nonneg_right (show rG S (B + C) ≤ rG S (B + C + 2) by rw [g1]; linarith) h4
        linarith
    refine s1.trans ?_
    rcases h2 with h2 | ⟨-, h2⟩
    · rw [h2]
    · refine slopeM hz hz1 (by nlinarith) ?_
      have h3 : ((B : ℝ) + C + 2) * (C - 1) + (S + 1) * (S + 1) ≤ (B + C + 1) * (B + C + 1) := by
        have := (Nat.cast_le (α := ℝ)).2 h2
        push_cast [Nat.cast_sub (show 1 ≤ C by omega), Nat.cast_sub (show 1 ≤ B + C + 2 by omega)] at this
        linarith
      have h4 : rG S (B + C + 2) * ((C : ℝ) ^ 2 - 1) ≤ rG S (B + C) * (((C : ℝ) + 2) ^ 2 - 1) := by
        have h5 : ((B : ℝ) + C + 2) * (C - 1) ≤ rG S (B + C) := by unfold rG; linarith
        have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 4 * (C + 1) by linarith)
        rw [g1]; linarith
      have h7 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ n' ^ 2 - (C + 2) ^ 2 by nlinarith)
      have h8 := mul_le_mul_of_nonneg_left (show (n' : ℝ) ^ 2 - (C + 2) ^ 2 ≤ n' ^ 2 - C ^ 2 by nlinarith)
        (mul_nonneg g0 (show (0 : ℝ) ≤ ((C : ℝ) + 2) ^ 2 - 1 by linarith))
      linarith

/-- The coupling diagonal, without the factor of the diagonal. -/
noncomputable def rLam (S V m N M B C : ℝ) : ℝ :=
  rG S (B + C + 2) * (16 * rT V m (B + 2) - 16 * rT N M (C + 2)) - rG S (B + C) * (16 * rT V m B - 16 * rT N M C)

/-- The two cases of a column, for `Y ≤ X` and `X < Y`. -/
def stSel (k : ℕ → ℕ → Bool) (ex t : Bool) (K2 Y X G c' q G4 a' : ℕ) : Bool :=
  cond (Nat.ble Y X)
    (and (or ex t) (and (Nat.ble 1 ((X - Y) / K2)) (k ((X - Y) / K2 * (G4 * a') / (G * (q + 1) + (X - Y) / K2)) 0)))
    (and ex (and (Nat.ble ((Y - X) / K2 + 1 + 1) (G * c'))
      (k 0 (((Y - X) / K2 + 1) * (G4 * (a' + 1)) / (G * c' - ((Y - X) / K2 + 1)) + 1))))

set_option maxHeartbeats 800000 in
theorem stCol_sound {k : ℕ → ℕ → Bool} {ex : Bool} {S V m N0 N1 N M0 M K0 K1 K2 B C u v : ℕ}
    (h : stCol k ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 B C u v = true) (hK2 : 0 < K2)
    (hN0 : N0 ≤ N) (hN1 : N ≤ N1) (hM : M0 ≤ M) (hex : ex = true → M = M0) (hex2 : ex = true ∨ 2 ≤ M0)
    (hS : S ≤ 5) (hBC : B ≤ C + S) (hs : S ≤ B + C) :
    ∃ (u' v' : ℕ) (w : ℝ), k u' v' = true ∧
      (m ≤ B → B + 2 ≤ V → M ≤ C → C + 2 ≤ N →
        (K0 : ℝ) + K1 * rLam S V m N M B C ≤ K2 * ((u : ℝ) - v - w) ∧
        0 < rG S (B + C + 2) * (16 * rT N M (C + 2)) + w ∧
        ((u' : ℝ) - v') * (rG S (B + C + 2) * (16 * rT N M (C + 2)) + w) ≤
          w * (rG S (B + C + 4) * (16 * rT V m (B + 2)))) ∧
      (ex = false → m ≤ B + 2 → B + 2 ≤ V → (u' : ℝ) - v' ≤ rG S (B + C + 4) * (16 * rT V m (B + 2))) := by
  unfold stCol stVal stDiag stSign stPos stNeg at h
  simp only [fN_eq] at h
  have h' : stSel k ex (stC S M0 C (B + C + 2)) K2 (v * K2 + (K0 + K1 * (stG S (B + C + 2) * (stT (V * V) (m * m) ((B + 2) * (B + 2)) + 1) +
      stG S (B + C + 2 - 2) * (stT (cond (Nat.ble ((C + 2) * (C + 2)) (N0 * N0)) (N0 * N0) ((C + 2) * (C + 2)))
        (M0 * M0) (C * C) + 1))))
    (u * K2 + K1 * (stG S (B + C + 2) * stT (N0 * N0) (M0 * M0) ((C + 2) * (C + 2)) +
      stG S (B + C + 2 - 2) * stT (V * V) (m * m) (B * B)))
    (stG S (B + C + 2)) (stT (N0 * N0) (M0 * M0) ((C + 2) * (C + 2))) (stT (N1 * N1) (M0 * M0) ((C + 2) * (C + 2)))
    (stG S (B + C + 2 + 2)) (stT (V * V) (m * m) ((B + 2) * (B + 2))) = true := h
  clear h
  rename' h' => h
  rw [show B + C + 2 - 2 = B + C by omega] at h
  have rg0 := stG_cast hs
  have rg := stG_cast (show S ≤ B + C + 2 by omega)
  have rg4 := stG_cast (show S ≤ B + C + 2 + 2 by omega)
  push_cast at rg0 rg rg4
  rw [show (B : ℝ) + C + 2 + 2 = B + C + 4 by ring] at rg4
  set a' := stT (V * V) (m * m) ((B + 2) * (B + 2)) with ha'
  set c' := stT (N0 * N0) (M0 * M0) ((C + 2) * (C + 2)) with hc'
  set a := stT (V * V) (m * m) (B * B) with ha
  set c := stT (cond (Nat.ble ((C + 2) * (C + 2)) (N0 * N0)) (N0 * N0) ((C + 2) * (C + 2))) (M0 * M0) (C * C) with hc
  set q := stT (N1 * N1) (M0 * M0) ((C + 2) * (C + 2)) with hq
  set G := stG S (B + C + 2)
  set G0 := stG S (B + C)
  set G4 := stG S (B + C + 2 + 2)
  -- the first pair
  have A2 : m ≤ B + 2 → B + 2 ≤ V → (a' : ℝ) ≤ 16 * rT V m (B + 2) ∧ 16 * rT V m (B + 2) ≤ a' + 1 := fun h1 h2 => by
    have := stT_bounds h1 h2; push_cast at this; exact this
  -- the diagonal
  have diag : (ex = true ∨ Nat.ble C M0 = true ∨
      (B + C + 2) * (C - 1) + (S + 1) * (S + 1) ≤ (B + C + 2 - 1) * (B + C + 2 - 1)) →
      m ≤ B → B + 2 ≤ V → M ≤ C → C + 2 ≤ N →
      rLam S V m N M B C ≤ (G * (a' + 1) + G0 * (c + 1)) - (G * c' + G0 * a) := by
    intro h0 h1 h2 h3 h4
    have b1 := A2 (by omega) h2
    have b2 := stT_bounds h1 (show B ≤ V by omega)
    obtain ⟨n', hn', hn1, hn2, e1, e2⟩ : ∃ n', C + 2 ≤ n' ∧ n' ≤ N ∧ N0 ≤ n' ∧
        (c' : ℝ) ≤ 16 * rT n' M0 (C + 2) ∧ 16 * rT n' M0 C ≤ c + 1 := by
      rcases Nat.le_total (C + 2) N0 with h5 | h5
      · refine ⟨N0, h5, hN0, le_rfl, ?_, ?_⟩
        · have := (stT_bounds (show M0 ≤ C + 2 by omega) h5).1; push_cast at this; exact this
        · have := (stT_bounds (show M0 ≤ C by omega) (show C ≤ N0 by omega)).2
          rw [hc, show Nat.ble ((C + 2) * (C + 2)) (N0 * N0) = true from Nat.ble_eq_true_of_le (Nat.mul_le_mul h5 h5)]
          exact this
      · refine ⟨C + 2, le_rfl, h4, h5, ?_, ?_⟩
        · have : c' = 0 := by
            have e : c' = 16 * ((N0 * N0 - (C + 2) * (C + 2)) * ((C + 2) * (C + 2) - M0 * M0)) / ((C + 2) * (C + 2) - 1) := rfl
            rw [e, Nat.sub_eq_zero_of_le (Nat.mul_le_mul h5 h5)]; simp
          rw [this]; push_cast; unfold rT; simp
        · have := (stT_bounds (show M0 ≤ C by omega) (show C ≤ C + 2 by omega)).2
          have e : (cond (Nat.ble ((C + 2) * (C + 2)) (N0 * N0)) (N0 * N0) ((C + 2) * (C + 2))) = (C + 2) * (C + 2) := by
            cases h6 : Nat.ble ((C + 2) * (C + 2)) (N0 * N0)
            · rfl
            · exact le_antisymm (Nat.mul_le_mul h5 h5) (Nat.le_of_ble_eq_true h6)
          rw [hc, e]
          exact this
    have cor := corner_le (N := N) (M := M) hS hBC hs hM h3 hn' hn1 (by
      rcases hex2 with h5 | h5
      · exact Or.inl (hex h5)
      · rcases h0 with h0 | h0 | h0
        · exact Or.inl (hex h0)
        · have := Nat.le_of_ble_eq_true h0; left; omega
        · exact Or.inr ⟨h5, h0⟩)
    have p0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
    have p1 : (0 : ℝ) ≤ G0 := Nat.cast_nonneg _
    unfold rLam
    rw [← rg, ← rg0] at cor ⊢
    have m1 := mul_le_mul_of_nonneg_left b1.2 p0
    have m2 := mul_le_mul_of_nonneg_left b2.1 p1
    have m3 := mul_le_mul_of_nonneg_left e1 p0
    have m4 := mul_le_mul_of_nonneg_left e2 p1
    linarith
  have hK2' : (0 : ℝ) < K2 := by exact_mod_cast hK2
  have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hG4 : (0 : ℝ) ≤ G4 := Nat.cast_nonneg _
  set X := u * K2 + K1 * (G * c' + G0 * a) with hX
  set Y := v * K2 + (K0 + K1 * (G * (a' + 1) + G0 * (c + 1))) with hY
  -- the weight covers the diagonal
  have fin : ∀ w : ℝ, K2 * w ≤ (X : ℝ) - Y → rLam S V m N M B C ≤ (G * (a' + 1) + G0 * (c + 1)) - (G * c' + G0 * a) →
      (K0 : ℝ) + K1 * rLam S V m N M B C ≤ K2 * ((u : ℝ) - v - w) := by
    intro w h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K1)
    rw [hX, hY] at h1; push_cast at h1
    linarith
  have G1 : (0 : ℝ) ≤ rG S (B + C + 2) := by rw [← rg]; exact hG
  unfold stSel at h
  cases hxy : Nat.ble Y X
  · rw [hxy] at h
    have hXY : X ≤ Y := by
      by_contra h1; rw [Nat.ble_eq_true_of_le (by omega)] at hxy; cases hxy
    simp only [Bool.cond_false, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h2 := Nat.le_of_ble_eq_true h2
    set W := (Y - X) / K2 + 1 with hW
    have hWr : ((Y : ℝ) - X) ≤ K2 * W := by
      have e1 := Nat.lt_div_mul_add (a := Y - X) hK2
      have e2 : Y - X ≤ K2 * W := by rw [hW]; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 e2
      push_cast [Nat.cast_sub hXY] at this; exact this
    have hWp : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    refine ⟨0, _, -(W : ℝ), h3, fun h4 h5 h6 h7 => ?_, fun h0 => by rw [h0] at h1; cases h1⟩
    have hq1 : (G * c' : ℝ) ≤ rG S (B + C + 2) * (16 * rT N M (C + 2)) := by
      rw [← rg, hex h1]
      refine mul_le_mul_of_nonneg_left ?_ hG
      rcases Nat.le_total (C + 2) N0 with h8 | h8
      · have b1 := (stT_bounds (show M0 ≤ C + 2 by omega) h8).1
        have b2 := rT_mono (n := N0) (n' := N) (m := M0) (m' := M0) (L := C + 2) (by omega) (by omega) h8 hN0 le_rfl
        push_cast at b1 b2; linarith
      · exfalso
        have : c' = 0 := by
          have e : c' = 16 * ((N0 * N0 - (C + 2) * (C + 2)) * ((C + 2) * (C + 2) - M0 * M0)) / ((C + 2) * (C + 2) - 1) := rfl
          rw [e, Nat.sub_eq_zero_of_le (Nat.mul_le_mul h8 h8)]; simp
        rw [this, Nat.mul_zero] at h2; exact absurd h2 (Nat.not_succ_le_zero _)
    have hWq : (W : ℝ) + 1 ≤ G * c' := by exact_mod_cast h2
    refine ⟨fin _ (by linarith) (diag (Or.inl h1) h4 h5 h6 h7), by linarith, ?_⟩
    have hP := mul_le_mul_of_nonneg_left (A2 (by omega) h5).2 hG4
    rw [← rg4]
    have e1 := Nat.lt_div_mul_add (a := W * (G4 * (a' + 1))) (b := G * c' - W) (Nat.sub_pos_of_lt (Nat.lt_of_succ_le h2))
    have e2 : W * (G4 * (a' + 1)) ≤ (W * (G4 * (a' + 1)) / (G * c' - W) + 1) * (G * c' - W) := by linarith
    have e3 := (Nat.cast_le (α := ℝ)).2 e2
    generalize W * (G4 * (a' + 1)) / (G * c' - W) + 1 = U at e3 ⊢
    push_cast [Nat.cast_sub (Nat.le_of_succ_le h2)] at e3
    have e4 := mul_le_mul_of_nonneg_left hP hWp
    have e5 := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) U)
    push_cast
    linarith
  · rw [hxy] at h
    have hXY : Y ≤ X := Nat.le_of_ble_eq_true hxy
    simp only [Bool.cond_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h2 := Nat.le_of_ble_eq_true h2
    set W := (X - Y) / K2 with hW
    have hWr : (K2 : ℝ) * W ≤ X - Y := by
      have := (Nat.cast_le (α := ℝ)).2 (Nat.div_mul_le_self (X - Y) K2)
      push_cast [Nat.cast_sub hXY] at this; rw [hW]; linarith
    have hWp : (1 : ℝ) ≤ W := by exact_mod_cast h2
    have e3 := (Nat.cast_le (α := ℝ)).2 (Nat.div_mul_le_self (W * (G4 * a')) (G * (q + 1) + W))
    refine ⟨_, 0, (W : ℝ), h3, fun h4 h5 h6 h7 => ?_, fun h0 h4 h5 => ?_⟩
    · have hq1 : rG S (B + C + 2) * (16 * rT N M (C + 2)) ≤ G * (q + 1) := by
        rw [← rg]
        refine mul_le_mul_of_nonneg_left ?_ hG
        have b1 := (stT_bounds (show M0 ≤ C + 2 by omega) (show C + 2 ≤ N1 by omega)).2
        have b2 := rT_mono (n := N) (n' := N1) (m := M) (m' := M0) (L := C + 2) (by omega) (by omega) h7 hN1 hM
        push_cast at b1 b2; linarith
      have hq0 : 0 ≤ rG S (B + C + 2) * (16 * rT N M (C + 2)) := by
        have := rT_nonneg (show M ≤ C + 2 by omega) h7
        push_cast at this
        positivity
      have hcond : ex = true ∨ Nat.ble C M0 = true ∨
          (B + C + 2) * (C - 1) + (S + 1) * (S + 1) ≤ (B + C + 2 - 1) * (B + C + 2 - 1) := by
        rcases Bool.or_eq_true _ _ ▸ h1 with h8 | h8
        · exact Or.inl h8
        · unfold stC at h8
          rcases Bool.or_eq_true _ _ ▸ h8 with h9 | h9
          · exact Or.inr (Or.inl h9)
          · exact Or.inr (Or.inr (Nat.le_of_ble_eq_true h9))
      refine ⟨fin _ hWr (diag hcond h4 h5 h6 h7), by linarith, ?_⟩
      have hP := mul_le_mul_of_nonneg_left (A2 (by omega) h5).1 hG4
      rw [← rg4]
      generalize W * (G4 * a') / (G * (q + 1) + W) = U at e3 ⊢
      push_cast at e3 ⊢
      have e4 := mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ W by linarith)
      have e5 := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (α := ℝ) U)
      linarith
    · have hP := mul_le_mul_of_nonneg_left (A2 h4 h5).1 hG4
      rw [← rg4]
      have e6 : W * (G4 * a') / (G * (q + 1) + W) ≤ G4 * a' := by
        refine Nat.div_le_of_le_mul ?_
        exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      have := (Nat.cast_le (α := ℝ)).2 e6
      push_cast at this ⊢
      linarith

end VolumeGap
