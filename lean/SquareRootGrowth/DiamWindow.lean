/-
"Square-root growth for four outer spins of bounded diameter", Theorem 1.1: the window in the numbers of the grid,
and the theorem for each fixed level.
-/
import SquareRootGrowth.DiamLevelsMain

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap Matrix

/-- The spins with the outer spins in the order `σ`. -/
def ord (S a b c d : ℕ) (σ : Equiv.Perm (Fin 4)) : Spins :=
  ⟨S, ![a, b, c, d] (σ 0), ![a, b, c, d] (σ 1), ![a, b, c, d] (σ 2), ![a, b, c, d] (σ 3)⟩

lemma ord_level (S a b c d : ℕ) (σ : Equiv.Perm (Fin 4)) (x : ℝ) :
    levelCount (gridMatrix 2 2 S a b c d) x = levelCount (mtx (ord S a b c d σ)) x :=
  (levelCount_perm S ![a, b, c, d] σ x).symm

lemma ord_gap (S a b c d : ℕ) (σ : Equiv.Perm (Fin 4)) (g : ℝ) :
    GapAtLeast (mtx (ord S a b c d σ)) g ↔ GapAtLeast (gridMatrix 2 2 S a b c d) g :=
  gap_perm S ![a, b, c, d] σ g

/-- Two of the outer spins can be paired to an integral sum. -/
lemma exists_fit {S a b c d : ℕ} (hS : 1 ≤ S) (h : (S + a + b + c + d) % 2 = 0) : ∃ σ, Fit (ord S a b c d σ) := by
  rcases Nat.mod_two_eq_zero_or_one (a + b) with h1 | h1
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, hS, by change (a + b) % 2 = 0; omega, by change (S + c + d) % 2 = 0; omega⟩
  rcases Nat.mod_two_eq_zero_or_one (c + a) with h2 | h2
  · exact ⟨Equiv.swap 0 3, hS, by change (c + a) % 2 = 0; omega, by change (S + d + b) % 2 = 0; omega⟩
  · exact ⟨Equiv.swap 1 3, hS, by change (c + b) % 2 = 0; omega, by change (S + a + d) % 2 = 0; omega⟩

/-- All outer spins lie in the interval of length `D`. -/
lemma ord_mem {a b c d D : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ a + D) (σ : Equiv.Perm (Fin 4)) :
    ∀ i, b ≤ ![a, b, c, d] (σ i) + D ∧ ![a, b, c, d] (σ i) ≤ b + D := by
  have : ∀ j : Fin 4, b ≤ ![a, b, c, d] j + D ∧ ![a, b, c, d] j ≤ b + D := by
    intro j; fin_cases j <;> simp <;> omega
  exact fun i => this _

/-- The numbers of the grid in the window. -/
structure Near (D : ℕ) (c₀ c₁ : ℝ) (b : ℕ) (c : Spins) : Prop where
  lo : c₀ * √((b : ℝ) / 2) ≤ (c.S : ℝ) / 2
  hi : (c.S : ℝ) / 2 ≤ c₁ * √((b : ℝ) / 2)
  a_near : |c.a - (b + 1)| ≤ D
  b_near : |c.b - (b + 1)| ≤ D
  ab : |c.a - c.b| ≤ D
  m_le : c.m ≤ D / 2
  n_le : c.n ≤ D / 2

lemma near_ord {D : ℕ} {c₀ c₁ : ℝ} {S a b c d : ℕ} (h : InWindow D c₀ c₁ S a b c d) (σ : Equiv.Perm (Fin 4)) :
    Near D c₀ c₁ b (ord S a b c d σ) := by
  obtain ⟨h1, h2, h3, h4, -, h5, h6⟩ := h
  have hrange : ∀ j : Fin 4, (a : ℝ) ≤ ![a, b, c, d] j ∧ (![a, b, c, d] j : ℝ) ≤ a + D := by
    have : ∀ j : Fin 4, a ≤ ![a, b, c, d] j ∧ ![a, b, c, d] j ≤ a + D := by
      intro j; fin_cases j <;> simp <;> omega
    exact fun j => ⟨by exact_mod_cast (this j).1, by exact_mod_cast (this j).2⟩
  have hb : (a : ℝ) ≤ b ∧ (b : ℝ) ≤ a + D := ⟨by exact_mod_cast h1, by exact_mod_cast (show b ≤ a + D by omega)⟩
  obtain ⟨x0, x0'⟩ := hrange (σ 0); obtain ⟨x1, x1'⟩ := hrange (σ 1)
  obtain ⟨x2, x2'⟩ := hrange (σ 2); obtain ⟨x3, x3'⟩ := hrange (σ 3)
  refine ⟨h5, h6, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Spins.a, Spins.b, Spins.m, Spins.n, ord]
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · gcongr; rw [abs_le]; constructor <;> linarith
  · gcongr; rw [abs_le]; constructor <;> linarith

lemma scale_sq {c₀ c₁ b S s : ℝ} (hS : 0 ≤ S) (h1 : S ≤ 16 * s) (_hs : 0 ≤ s) (h2 : 8 * s ≤ S)
    (q0 : c₀ ^ 2 * (b / 2) ≤ (S / 2) ^ 2) (q1 : (S / 2) ^ 2 ≤ c₁ ^ 2 * (b / 2)) :
    c₀ ^ 2 * b / 128 ≤ s ^ 2 ∧ s ^ 2 ≤ c₁ ^ 2 * b / 32 := by
  have h3 : S ^ 2 ≤ (16 * s) ^ 2 := pow_le_pow_left₀ hS h1 2
  have h4 : (8 * s) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  constructor <;> linarith

lemma half_scale {c₀ b x s : ℝ} (h : c₀ ^ 2 * b / 128 ≤ s) (hx : x ≤ 2 * b) : c₀ ^ 2 / 256 * x ≤ s := by
  have := mul_le_mul_of_nonneg_left hx (sq_nonneg c₀)
  linarith

lemma half_scale' {c₁ b x s : ℝ} (h : s ≤ c₁ ^ 2 * b / 32) (hx : b / 2 ≤ x) : s ≤ c₁ ^ 2 / 16 * x := by
  have := mul_le_mul_of_nonneg_left hx (sq_nonneg c₁)
  linarith

/-- For large outer spins the trial blocks fit. -/
lemma scale_of_near (D N : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : 0 < c₁) : ∃ b₀ : ℕ, ∀ (b : ℕ) (c : Spins), b₀ ≤ b →
    Near D c₀ c₁ b c → 8 ≤ c.S ∧ Scale c N (c.S / 8) (D ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) := by
  refine ⟨2 * D + 2 + ⌈2 * (4 * (D + 1 : ℝ) / c₀) ^ 2⌉₊ + ⌈(4 * N + 13 : ℝ) ^ 2 * c₁ ^ 2⌉₊, fun b c hb h => ?_⟩
  obtain ⟨lo, hi, ha, hb', hab, hm, hn⟩ := h
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hbD : (2 : ℝ) * D + 2 ≤ b := by exact_mod_cast (show 2 * D + 2 ≤ b by omega)
  have hb1 : 2 * (4 * (D + 1 : ℝ) / c₀) ^ 2 ≤ b := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hb2 : (4 * N + 13 : ℝ) ^ 2 * c₁ ^ 2 ≤ b := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hx : √((b : ℝ) / 2) ^ 2 = b / 2 := Real.sq_sqrt (by linarith)
  have hx0 := Real.sqrt_nonneg ((b : ℝ) / 2)
  have h3 : 4 * (D + 1 : ℝ) / c₀ ≤ √((b : ℝ) / 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ h0] at h3
  have hS8 : 8 * (D + 1) ≤ c.S := by exact_mod_cast (show (8 * (D + 1) : ℝ) ≤ c.S by linarith)
  have hS0 : (0 : ℝ) ≤ c.S := Nat.cast_nonneg _
  have q0 : c₀ ^ 2 * (b / 2) ≤ ((c.S : ℝ) / 2) ^ 2 := by
    rw [← hx, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) lo 2
  have q1 : ((c.S : ℝ) / 2) ^ 2 ≤ c₁ ^ 2 * (b / 2) := by
    rw [← hx, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hi 2
  set s := c.S / 8 with hs
  have hs1 : D + 1 ≤ s := by omega
  have l8 : 8 * s ≤ c.S := by omega
  have h16 : c.S ≤ 16 * s := by omega
  have l8r : (8 : ℝ) * s ≤ c.S := by exact_mod_cast l8
  have h16r : (c.S : ℝ) ≤ 16 * s := by exact_mod_cast h16
  have hs1r : (D : ℝ) + 1 ≤ s := by exact_mod_cast hs1
  obtain ⟨s1, s2⟩ := scale_sq hS0 h16r (Nat.cast_nonneg s) l8r q0 q1
  rw [abs_le] at ha hb'
  have m0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have n0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have hc0 : 0 < c₀ ^ 2 := by positivity
  have hc1 : 0 < c₁ ^ 2 := by positivity
  clear_value s
  have hEm : ∀ x : ℝ, 0 ≤ x → x ≤ D / 2 → x ^ 2 ≤ (D : ℝ) ^ 2 + D := fun x hx hxD => by nlinarith
  have hcap : (4 * N + 13 : ℝ) * s ≤ b / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    calc ((4 * N + 13 : ℝ) * s) ^ 2 = (4 * N + 13 : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
      _ ≤ (4 * N + 13 : ℝ) ^ 2 * (c₁ ^ 2 * b / 32) := mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = (4 * N + 13 : ℝ) ^ 2 * c₁ ^ 2 * (b / 32) := by ring
      _ ≤ b * (b / 32) := mul_le_mul_of_nonneg_right hb2 (by linarith)
      _ ≤ (b / 2) ^ 2 := by nlinarith [sq_nonneg (b : ℝ)]
  refine ⟨by omega, ⟨by omega, l8, h16, by positivity, by positivity, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hEm _ m0 hm, hEm _ n0 hn,
    by linarith, by linarith, by linarith [sq_nonneg (D : ℝ)], ⟨by linarith, by linarith⟩⟩⟩
  · exact half_scale s1 (by linarith)
  · exact half_scale s1 (by linarith)
  · exact half_scale' s2 (by linarith)
  · exact half_scale' s2 (by linarith)

lemma dv_mono {N M : ℕ} (h : N ≤ M) {E p₀ p₁ : ℝ} (hp : 0 < p₁) : dv N E p₀ p₁ ≤ dv M E p₀ p₁ := by
  have : (N : ℝ) ≤ M := by exact_mod_cast h
  unfold dv; gcongr

/-- **Theorem 1.1**, the upper bound for each fixed level. -/
theorem _root_.SquareRootGrowth.diameter_levels' (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (n : ℕ) : ∃ C : ℝ, ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      n ≤ levelCount (gridMatrix 2 2 S a b c d) (C * ((S : ℝ) / 2) * √((b : ℝ) / 2)) := by
  have hc1 : 0 < c₁ := h0.trans h1
  obtain ⟨b₀, hb₀⟩ := scale_of_near D (n + D) h0 hc1
  set G : ℝ := 68 * qq (n + D) ^ 2 * (1 / (2 * (c₀ ^ 2 / 256)) + 4 * dv (n + D) (D ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16)) with hG
  have hdv : ∀ N, 0 ≤ dv N ((D : ℝ) ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) := fun N => by unfold dv; positivity
  have hG0 : 0 ≤ G := by have := hdv (n + D); rw [hG]; positivity
  refine ⟨c₁ * G / 16, b₀, fun S a b c d hb h => ?_⟩
  have hSS : 8 ≤ S := (hb₀ b _ hb (near_ord h 1)).1
  obtain ⟨σ, hfit⟩ := exists_fit (by omega) h.2.2.2.2.1
  rw [ord_level S a b c d σ]
  have hnear := near_ord h σ
  obtain ⟨-, hsc⟩ := hb₀ b _ hb hnear
  set e := ord S a b c d σ with he
  have heS : e.S = S := rfl
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 * (q : ℤ) = |(e.a₄ : ℤ) - e.a₅| := by
    have := hfit.k_even
    exact ⟨(|(e.a₄ : ℤ) - e.a₅| / 2).toNat, by rcases abs_cases ((e.a₄ : ℤ) - e.a₅) with h | h <;> omega⟩
  have hqD : q ≤ D := by
    have h2 := hnear.n_le
    have h3 : (2 : ℝ) * q = |(e.a₄ : ℝ) - e.a₅| := by exact_mod_cast hq
    unfold Spins.n at h2
    have h4 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact_mod_cast (show (q : ℝ) ≤ D by linarith)
  have hX := Real.sqrt_nonneg ((b : ℝ) / 2)
  have hsc' : Scale e (n + q) (e.S / 8) (D ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) := by
    have hle : ((4 * ((n + q : ℕ) : ℝ) + 13) * ((e.S / 8 : ℕ) : ℝ)) ≤ (4 * ((n + D : ℕ) : ℝ) + 13) * ((e.S / 8 : ℕ) : ℝ) := by
      have : ((n + q : ℕ) : ℝ) ≤ ((n + D : ℕ) : ℝ) := by exact_mod_cast (show n + q ≤ n + D by omega)
      gcongr
    exact { hsc with cap := ⟨hle.trans hsc.cap.1, hle.trans hsc.cap.2⟩ }
  refine levels_of_scale hfit hq hsc' (by positivity) ?_
  have hs : ((e.S / 8 : ℕ) : ℝ) ≤ (S : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num), heS]; exact_mod_cast Nat.div_mul_le_self S 8
  have hs2 : ((e.S / 8 : ℕ) : ℝ) ^ 2 ≤ c₁ / 16 * ((S : ℝ) / 2) * √((b : ℝ) / 2) := by
    have h3 : (S : ℝ) / 2 ≤ c₁ * √((b : ℝ) / 2) := hnear.hi
    have h4 : (0 : ℝ) ≤ (S : ℝ) / 2 := by positivity
    calc _ ≤ ((S : ℝ) / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      _ = ((S : ℝ) / 2) * ((S : ℝ) / 2) / 16 := by ring
      _ ≤ ((S : ℝ) / 2) * (c₁ * √((b : ℝ) / 2)) / 16 := by gcongr
      _ = _ := by ring
  have hqq : qq (n + q) ≤ qq (n + D) := by
    have : ((n + q : ℕ) : ℝ) ≤ ((n + D : ℕ) : ℝ) := by exact_mod_cast (show n + q ≤ n + D by omega)
    unfold qq; linarith
  have hqq0 : 0 ≤ qq (n + q) := by unfold qq; positivity
  have hdm : dv (n + q) ((D : ℝ) ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) ≤ dv (n + D) (D ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) :=
    dv_mono (by omega) (by positivity)
  set T := 1 / (2 * (c₀ ^ 2 / 256)) + 4 * dv (n + q) ((D : ℝ) ^ 2 + D) (c₀ ^ 2 / 256) (c₁ ^ 2 / 16) with hT
  have hT0 : 0 ≤ T := by have := hdv (n + q); positivity
  have hTG : 68 * qq (n + q) ^ 2 * T ≤ G := by rw [hG, hT]; gcongr
  calc 4608 * ((e.S / 8 : ℕ) : ℝ) ^ 4 * qq (n + q) ^ 4 * T ^ 2
      ≤ (((e.S / 8 : ℕ) : ℝ) ^ 2 * (68 * qq (n + q) ^ 2 * T)) ^ 2 := by
        have : 0 ≤ ((e.S / 8 : ℕ) : ℝ) ^ 4 * qq (n + q) ^ 4 * T ^ 2 := by positivity
        nlinarith
    _ ≤ (c₁ / 16 * ((S : ℝ) / 2) * √((b : ℝ) / 2) * G) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul hs2 hTG (by positivity) (by positivity)) 2
    _ = _ := by ring

/-- `8T` has positive levels in the window. -/
theorem _root_.SquareRootGrowth.diameter_ne_zero (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) : ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d → gridMatrix 2 2 S a b c d ≠ 0 := by
  obtain ⟨C, b₀, h⟩ := diameter_levels' D h0 h1 1
  exact ⟨b₀, fun S a b c d hb hw => ne_zero_of_levelCount (h S a b c d hb hw)⟩

end SquareRootGrowth.Diam
