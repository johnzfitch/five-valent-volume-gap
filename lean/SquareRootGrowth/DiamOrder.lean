/-
"Square-root growth for four outer spins of bounded diameter", Section 1: the order of the outer spins. Either a
repeated spin is the pair `(a₄, a₅)`, or the kernel has a free first row, or `J` is integral and the two pairs have
different residues.
-/
import SquareRootGrowth.DiamKernel

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

lemma perm_all : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k ∧ σ 3 = l := by decide +kernel

lemma ord_all (S a b c d : ℕ) (i j k l : Fin 4) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l)
    (h6 : k ≠ l) : ∃ σ, ord S a b c d σ = ⟨S, ![a, b, c, d] i, ![a, b, c, d] j, ![a, b, c, d] k, ![a, b, c, d] l⟩ := by
  obtain ⟨σ, e1, e2, e3, e4⟩ := perm_all i j k l h1 h2 h3 h4 h5 h6
  exact ⟨σ, by unfold ord; rw [e1, e2, e3, e4]⟩

/-- The two residues of the case `J` integral. -/
def TwoRes (c : Spins) : Prop := c.S % 2 = 0 ∧ c.a₄ % 2 = 0 ∧ c.a₂ % 2 = 1

/-- A repeated spin can be taken as the pair `(a₄, a₅)`. -/
lemma order_rep {S a b c d : ℕ} (hS : 1 ≤ S) (hp : (S + a + b + c + d) % 2 = 0) (h : a = b ∨ b = c ∨ c = d) :
    ∃ σ, Fit (ord S a b c d σ) ∧ (ord S a b c d σ).a₄ = (ord S a b c d σ).a₅ := by
  rcases h with h | h | h
  · obtain ⟨σ, e⟩ := ord_all S a b c d 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨σ, ?_⟩; rw [e]
    exact ⟨⟨hS, by change (a + b) % 2 = 0; omega, by change (S + c + d) % 2 = 0; omega⟩, h⟩
  · obtain ⟨σ, e⟩ := ord_all S a b c d 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨σ, ?_⟩; rw [e]
    exact ⟨⟨hS, by change (b + c) % 2 = 0; omega, by change (S + a + d) % 2 = 0; omega⟩, h⟩
  · obtain ⟨σ, e⟩ := ord_all S a b c d 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨σ, ?_⟩; rw [e]
    exact ⟨⟨hS, by change (c + d) % 2 = 0; omega, by change (S + a + b) % 2 = 0; omega⟩, h⟩

lemma mk_pair {S x y z t : ℕ} (hS : 1 ≤ S) (hx : 1 ≤ x) (ht : 1 ≤ t) (h1 : x < y) (h2 : y < z) (m1 : x % 2 = y % 2)
    (m2 : y % 2 = z % 2) (hp : (S + x + y + z + t) % 2 = 0) (hi : S % 2 = 0 → z < t)
    (s1 : z < x + 8 * (S + 2)) (s2 : t < x + 8 * (S + 2)) (s3 : z < t + 8 * (S + 2)) :
    Fit ⟨S, x, t, y, z⟩ ∧ (swp ⟨S, x, t, y, z⟩).Pairing := by
  refine ⟨⟨hS, by change (y + z) % 2 = 0; omega, by change (S + x + t) % 2 = 0; omega⟩, ⟨hS, hx, ht, h1, h2, m1, m2, ?_, ?_, s1, s2, s3⟩⟩
  · intro h; have := Nat.odd_iff.1 h; change S % 2 = 1 at this; change t % 2 ≠ y % 2; omega
  · intro h; have h' := Nat.even_iff.1 h; change S % 2 = 0 at h'; change t % 2 = y % 2 ∧ z < t
    exact ⟨by omega, hi h'⟩

lemma mk_two {S x t y z : ℕ} (hS : 1 ≤ S) (h0 : S % 2 = 0) (hx : x % 2 = 1) (ht : t % 2 = 1) (hy : y % 2 = 0)
    (hz : z % 2 = 0) : Fit ⟨S, x, t, y, z⟩ ∧ TwoRes ⟨S, x, t, y, z⟩ :=
  ⟨⟨hS, by change (y + z) % 2 = 0; omega, by change (S + x + t) % 2 = 0; omega⟩, h0, hy, hx⟩

/-- **The choice of the pairing.** -/
theorem order_all {D S a b c d : ℕ} (hS : 1 ≤ S) (ha : 1 ≤ a) (hD : D < 8 * (S + 2)) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ a + D) (hp : (S + a + b + c + d) % 2 = 0) :
    ∃ σ, Fit (ord S a b c d σ) ∧ ((ord S a b c d σ).a₄ = (ord S a b c d σ).a₅ ∨ (swp (ord S a b c d σ)).Pairing ∨
      TwoRes (ord S a b c d σ)) := by
  by_cases hr : a = b ∨ b = c ∨ c = d
  · obtain ⟨σ, h1, h2⟩ := order_rep hS hp hr
    exact ⟨σ, h1, Or.inl h2⟩
  push Not at hr
  obtain ⟨r1, r2, r3⟩ := hr
  -- a free first row for `x < y < z` and the fourth spin `t`
  have P : ∀ i l j k : Fin 4, i ≠ l → i ≠ j → i ≠ k → l ≠ j → l ≠ k → j ≠ k →
      (Fit ⟨S, ![a, b, c, d] i, ![a, b, c, d] l, ![a, b, c, d] j, ![a, b, c, d] k⟩ ∧
        ((swp ⟨S, ![a, b, c, d] i, ![a, b, c, d] l, ![a, b, c, d] j, ![a, b, c, d] k⟩).Pairing ∨
          TwoRes ⟨S, ![a, b, c, d] i, ![a, b, c, d] l, ![a, b, c, d] j, ![a, b, c, d] k⟩)) →
      ∃ σ, Fit (ord S a b c d σ) ∧ ((ord S a b c d σ).a₄ = (ord S a b c d σ).a₅ ∨ (swp (ord S a b c d σ)).Pairing ∨
        TwoRes (ord S a b c d σ)) := by
    intro i l j k h1 h2 h3 h4 h5 h6 h
    obtain ⟨σ, e⟩ := ord_all S a b c d i l j k h1 h2 h3 h4 h5 h6
    refine ⟨σ, ?_⟩; rw [e]; exact ⟨h.1, Or.inr h.2⟩
  have hodd : S % 2 = 1 ∨ (S % 2 = 0 ∧ a % 2 = b % 2 ∧ b % 2 = c % 2) ∨ (S % 2 = 0 ∧ ¬(a % 2 = b % 2 ∧ b % 2 = c % 2)) := by omega
  rcases hodd with s | ⟨s, s1, s2⟩ | ⟨s, s1⟩
  · have h3 : (a % 2 = b % 2 ∧ b % 2 = c % 2) ∨
        (a % 2 = b % 2 ∧ b % 2 = d % 2) ∨
        (a % 2 = c % 2 ∧ c % 2 = d % 2) ∨
        (b % 2 = c % 2 ∧ c % 2 = d % 2) := by
      clear P r1 r2 r3
      rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;> rcases Nat.mod_two_eq_zero_or_one b with eb | eb <;>
        rcases Nat.mod_two_eq_zero_or_one c with ec | ec <;> rcases Nat.mod_two_eq_zero_or_one d with ed | ed <;>
        first | (exfalso; omega) | simp [ea, eb, ec, ed]
    rcases h3 with h3 | h3 | h3 | h3
    · exact P 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_pair (x := a) (t := d) (y := b) (z := c) hS (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); ⟨h.1, Or.inl h.2⟩)
    · exact P 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_pair (x := a) (t := c) (y := b) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); ⟨h.1, Or.inl h.2⟩)
    · exact P 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_pair (x := a) (t := b) (y := c) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); ⟨h.1, Or.inl h.2⟩)
    · exact P 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_pair (x := b) (t := a) (y := c) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); ⟨h.1, Or.inl h.2⟩)
  · exact P 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (have h := mk_pair (x := a) (t := d) (y := b) (z := c) hS (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); ⟨h.1, Or.inl h.2⟩)
  · have h3 : (c % 2 = 0 ∧ d % 2 = 0 ∧ a % 2 = 1 ∧ b % 2 = 1) ∨
        (b % 2 = 0 ∧ d % 2 = 0 ∧ a % 2 = 1 ∧ c % 2 = 1) ∨
        (b % 2 = 0 ∧ c % 2 = 0 ∧ a % 2 = 1 ∧ d % 2 = 1) ∨
        (a % 2 = 0 ∧ d % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
        (a % 2 = 0 ∧ c % 2 = 0 ∧ b % 2 = 1 ∧ d % 2 = 1) ∨
        (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1 ∧ d % 2 = 1) := by
      clear P r1 r2 r3
      rcases Nat.mod_two_eq_zero_or_one a with ea | ea <;> rcases Nat.mod_two_eq_zero_or_one b with eb | eb <;>
        rcases Nat.mod_two_eq_zero_or_one c with ec | ec <;> rcases Nat.mod_two_eq_zero_or_one d with ed | ed <;>
        first | (exfalso; omega) | simp [ea, eb, ec, ed]
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3
    · exact P 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := a) (t := b) (y := c) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)
    · exact P 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := a) (t := c) (y := b) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)
    · exact P 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := a) (t := d) (y := b) (z := c) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)
    · exact P 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := b) (t := c) (y := a) (z := d) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)
    · exact P 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := b) (t := d) (y := a) (z := c) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)
    · exact P 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (have h := mk_two (x := c) (t := d) (y := a) (z := b) hS (by omega) (by omega) (by omega) (by omega) (by omega);
          ⟨h.1, Or.inr h.2⟩)

/-- The window constant that belongs to `c₀, c₁`. -/
noncomputable def gam (c₀ c₁ : ℝ) : ℝ := 4 * c₁ ^ 2 + 4 / c₀ ^ 2

/-- The numbers of an order of the outer spins for large outer spins: the window, `K` as large as required, and the
comparison of `S`, `b` with `K`, `c.b`. -/
theorem win_of_near (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (K₀ : ℝ) : ∃ b₀ : ℕ, ∀ (b : ℕ) (c : Spins), b₀ ≤ b →
    Near D c₀ c₁ b c → Fit c → InWin D (gam c₀ c₁) c ∧ K₀ ≤ kap c ∧ (b : ℝ) ≤ 2 * c.b ∧ 0 < c.b := by
  refine ⟨2 * D + 2 + ⌈2 * (K₀ / c₀) ^ 2⌉₊, fun b c hb h hfit => ?_⟩
  obtain ⟨lo, hi, ha, hb', hab, hm, hn⟩ := h
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hbD : (2 : ℝ) * D + 2 ≤ b := by exact_mod_cast (show 2 * D + 2 ≤ b by omega)
  have hb1 : 2 * (K₀ / c₀) ^ 2 ≤ b := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hr : √((b : ℝ) / 2) ^ 2 = b / 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < √((b : ℝ) / 2) := Real.sqrt_pos.2 (by linarith)
  have hS : (1 : ℝ) ≤ c.S := by exact_mod_cast hfit.pos
  have hb2 := abs_le.1 hb'
  have hcb : (b : ℝ) ≤ 2 * c.b := by linarith
  have hcb' : c.b ≤ 2 * b := by linarith
  have hk : kap c = ((c.S : ℝ) + 1) / 2 := rfl
  have k1 : c₀ * √((b : ℝ) / 2) ≤ kap c := by rw [hk]; linarith
  have k2 : kap c ≤ 2 * (c₁ * √((b : ℝ) / 2)) := by rw [hk]; linarith
  have q1 : c₀ ^ 2 * (b / 2) ≤ kap c ^ 2 := by
    rw [← hr, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) k1 2
  have q2 : kap c ^ 2 ≤ 2 * c₁ ^ 2 * b := by
    have := pow_le_pow_left₀ (kap_pos c).le k2 2
    rw [mul_pow, mul_pow, hr] at this; linarith
  refine ⟨⟨hfit, ?_, ?_, hab, by linarith, by linarith⟩, ?_, hcb, by linarith⟩
  · have : 4 / c₀ ^ 2 * (c₀ ^ 2 * (b / 2)) = 2 * b := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ 4 / c₀ ^ 2)
    have h5 : 0 ≤ 4 * c₁ ^ 2 * kap c ^ 2 := by positivity
    unfold gam; linarith
  · have h4 := mul_le_mul_of_nonneg_left hcb (by positivity : 0 ≤ 2 * c₁ ^ 2)
    have h5 : 0 ≤ 4 / c₀ ^ 2 * c.b := mul_nonneg (by positivity) (by linarith)
    unfold gam; linarith
  · refine le_trans ?_ k1
    have h6 : |K₀ / c₀| ≤ √((b : ℝ) / 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have := (le_abs_self _).trans h6
    rwa [div_le_iff₀ h0, mul_comm] at this

end SquareRootGrowth.Diam
