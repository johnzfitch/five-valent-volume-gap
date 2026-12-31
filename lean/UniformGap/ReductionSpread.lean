/-
"A Uniform Volume Gap at Equal Weights", Section 3.2: the spread of the outer spins of a small singular value, and
the order of the outer spins.
-/
import UniformGap.ReductionWeight
import VolumeGap.OperatorGrid

namespace UniformGap

open VolumeGap Finset Matrix Module.End

/-- `μ` is an eigenvalue of the grid matrix of `4T`. -/
def RedEig (S : ℕ) (μ : ℝ) (a b d e : ℕ) : Prop :=
  HasEigenvalue (toLin' (gridMatrix 1 1 S a b d e)) μ

variable {S : ℕ} {μ : ℝ}

lemma RedEig.swap₁ {a b d e : ℕ} (h : RedEig S μ a b d e) : RedEig S μ b a d e :=
  (gridMatrix_perm 1 S ![a, b, d, e] (Equiv.swap 0 1) μ).2 h

lemma RedEig.swap₂ {a b d e : ℕ} (h : RedEig S μ a b d e) : RedEig S μ a d b e :=
  (gridMatrix_perm 1 S ![a, b, d, e] (Equiv.swap 1 2) μ).2 h

lemma RedEig.swap₃ {a b d e : ℕ} (h : RedEig S μ a b d e) : RedEig S μ a b e d :=
  (gridMatrix_perm 1 S ![a, b, d, e] (Equiv.swap 2 3) μ).2 h

/-- The two pairs exchanged. -/
lemma RedEig.pairs {a b d e : ℕ} (h : RedEig S μ a b d e) : RedEig S μ d e a b :=
  h.swap₂.swap₁.swap₃.swap₂

/-- Sorting by adjacent exchanges. -/
lemma red_sort {P : ℕ → ℕ → ℕ → ℕ → Prop} (s₁ : ∀ a b d e, P a b d e → P b a d e)
    (s₂ : ∀ a b d e, P a b d e → P a d b e) (s₃ : ∀ a b d e, P a b d e → P a b e d) {a b d e : ℕ}
    (h : P a b d e) : ∃ a b d e, a ≤ b ∧ b ≤ d ∧ d ≤ e ∧ P a b d e := by
  obtain ⟨a, b, h, h1⟩ : ∃ a' b', P a' b' d e ∧ a' ≤ b' := by
    rcases le_total a b with h' | h'
    exacts [⟨a, b, h, h'⟩, ⟨b, a, s₁ _ _ _ _ h, h'⟩]
  obtain ⟨b, d, h, h1⟩ : ∃ b' d', P a b' d' e ∧ a ≤ d' ∧ b' ≤ d' := by
    rcases le_total b d with h' | h'
    exacts [⟨b, d, h, by omega, h'⟩, ⟨d, b, s₂ _ _ _ _ h, by omega, h'⟩]
  obtain ⟨d, e, h, h1⟩ : ∃ d' e', P a b d' e' ∧ d' ≤ e' ∧ a ≤ e' ∧ b ≤ e' := by
    rcases le_total d e with h' | h'
    exacts [⟨d, e, h, h', by omega, by omega⟩, ⟨e, d, s₃ _ _ _ _ h, h', by omega, by omega⟩]
  obtain ⟨a, b, h, h1⟩ : ∃ a' b', P a' b' d e ∧ a' ≤ b' ∧ b' ≤ e ∧ d ≤ e := by
    rcases le_total a b with h' | h'
    exacts [⟨a, b, h, h', by omega, by omega⟩, ⟨b, a, s₁ _ _ _ _ h, h', by omega, by omega⟩]
  obtain ⟨b, d, h, h1⟩ : ∃ b' d', P a b' d' e ∧ a ≤ d' ∧ b' ≤ d' ∧ d' ≤ e := by
    rcases le_total b d with h' | h'
    exacts [⟨b, d, h, by omega, h', by omega⟩, ⟨d, b, s₂ _ _ _ _ h, by omega, h', by omega⟩]
  rcases le_total a b with h' | h'
  exacts [⟨a, b, d, e, h', by omega, by omega, h⟩, ⟨b, a, d, e, h', by omega, by omega, s₁ _ _ _ _ h⟩]

/-- `4 j (j + 1)` for the doubled spin. -/
def redQ (x : ℕ) : ℝ := (x : ℝ) * (x + 2)

/-- `8 H N`, the bound for twice the difference of the pair sums. -/
def redT (S a b d e : ℕ) : ℝ := 2 * ((S : ℝ) + 2) * ((a : ℝ) + b + d + e + 4)

lemma redE_eq (S a b d e : ℕ) :
    2 * redE ⟨S, a, b, d, e⟩ = redQ d + redQ e - redQ a - redQ b ∧
      2 * (4 * ((⟨S, a, b, d, e⟩ : Spins).H *
        ((⟨S, a, b, d, e⟩ : Spins).a + (⟨S, a, b, d, e⟩ : Spins).b))) = redT S a b d e := by
  unfold redE redQ redT Spins.a Spins.b Spins.m Spins.n Spins.H Spins.J
  simp only [div_pow, sq_abs]
  constructor <;> ring

lemma red_half_le {a b : ℕ} (h : a ≠ b) : (1 : ℝ) / 2 ≤ |(a : ℝ) - b| / 2 := by
  have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
  have : (1 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast this
  linarith

lemma red_one_le {a b : ℕ} (h : a ≠ b) (h' : a % 2 = b % 2) : (1 : ℝ) ≤ |(a : ℝ) - b| / 2 := by
  have : (2 : ℤ) ≤ |(a : ℤ) - b| := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have : (2 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast this
  linarith

/-- One split with two different residues or with half-odd `J`: `|E| < 4 H N`. -/
lemma red_split_odd {a b d e : ℕ} (h : RedEig S μ a b d e) (h0 : μ ≠ 0) (hμ : |μ| < 1 / 10 ^ 5)
    (hS : Odd S) (hab : a ≠ b) (hab' : a % 2 = b % 2) (hde : d ≠ e) :
    |redQ d + redQ e - redQ a - redQ b| < redT S a b d e := by
  obtain ⟨e1, e2⟩ := redE_eq S a b d e
  have h2 : Even (a + b) := Nat.even_iff.2 (by omega)
  by_contra hcon
  rw [not_lt, ← e1, ← e2, abs_mul, abs_two] at hcon
  refine absurd hμ (not_lt.2 ?_)
  rcases le_total 0 (redE ⟨S, a, b, d, e⟩) with h' | h'
  · rw [abs_of_nonneg h'] at hcon
    exact red_first (c := ⟨S, a, b, d, e⟩) h h0 hS.pos h2 (red_half_le hde) (by linarith)
  · rw [abs_of_nonpos h'] at hcon
    exact red_second (c := ⟨S, a, b, d, e⟩) h h0 hS h2 (red_one_le hab hab') (red_half_le hde)
      (by linarith)

/-- One split for integral `J`: exchange the pairs for the other sign. -/
lemma red_split_even {a b d e : ℕ} (h : RedEig S μ a b d e) (h0 : μ ≠ 0) (hμ : |μ| < 1 / 10 ^ 5)
    (hS : 1 ≤ S) (hab : a ≠ b) (hab' : a % 2 = b % 2) (hde : d ≠ e) (hde' : d % 2 = e % 2) :
    |redQ d + redQ e - redQ a - redQ b| < redT S a b d e := by
  have key : ∀ a b d e : ℕ, RedEig S μ a b d e → a % 2 = b % 2 → d ≠ e →
      redQ d + redQ e - redQ a - redQ b < redT S a b d e := by
    intro a b d e h hab hde
    obtain ⟨e1, e2⟩ := redE_eq S a b d e
    by_contra hcon
    rw [not_lt, ← e1, ← e2] at hcon
    exact absurd hμ (not_lt.2 (red_first (c := ⟨S, a, b, d, e⟩) h h0 hS
      (Nat.even_iff.2 (by dsimp only; omega)) (red_half_le hde) (by linarith)))
  have h1 := key a b d e h hab' hde
  have h2 := key d e a b h.pairs hde' hab
  have h3 : redT S d e a b = redT S a b d e := by unfold redT; ring
  rw [h3] at h2
  exact abs_lt.2 ⟨by linarith, h1⟩

/-- The largest and the smallest outer spin. -/
lemma red_spread_core {S M m s : ℝ} (hS : 0 ≤ S) (hm : 0 ≤ m) (hs : s ≤ 3 * M + m)
    (h : M * (M + 2) - m * (m + 2) < 2 * (S + 2) * (s + 4)) : M < m + 8 * (S + 2) := by
  by_contra hcon
  push Not at hcon
  have h1 : 8 * (S + 2) * (M + m + 2) ≤ (M - m) * (M + m + 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : (S + 2) * (s + 4) ≤ (S + 2) * (3 * M + m + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ S + 2) (by linarith : 0 ≤ M + 3 * m + 4)]

/-- Two splits bound every single difference, and the largest one bounds the spread by `8H`. -/
lemma red_spread {a b d e : ℕ} (h1 : |redQ d + redQ e - redQ a - redQ b| < redT S a b d e)
    (h2 : |redQ b + redQ e - redQ a - redQ d| < redT S a b d e)
    (h3 : |redQ b + redQ d - redQ a - redQ e| < redT S a b d e) :
    ∀ x ∈ [a, b, d, e], ∀ y ∈ [a, b, d, e], x < y + 8 * (S + 2) := by
  have hQ : ∀ x ∈ [a, b, d, e], ∀ y ∈ [a, b, d, e], redQ x - redQ y < redT S a b d e := by
    rw [abs_lt] at h1 h2 h3
    have h0 : 0 < redT S a b d e := by unfold redT; positivity
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> linarith
  obtain ⟨M, hM, hM'⟩ : ∃ M ∈ [a, b, d, e], ∀ x ∈ [a, b, d, e], x ≤ M := by
    rcases le_total a b with h | h <;> rcases le_total d e with h' | h' <;>
      [rcases le_total b e with h'' | h''; rcases le_total b d with h'' | h'';
        rcases le_total a e with h'' | h''; rcases le_total a d with h'' | h''] <;>
      first
        | exact ⟨a, by simp, by simp; omega⟩
        | exact ⟨b, by simp, by simp; omega⟩
        | exact ⟨d, by simp, by simp; omega⟩
        | exact ⟨e, by simp, by simp; omega⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m ∈ [a, b, d, e], ∀ x ∈ [a, b, d, e], m ≤ x := by
    rcases le_total a b with h | h <;> rcases le_total d e with h' | h' <;>
      [rcases le_total a d with h'' | h''; rcases le_total a e with h'' | h'';
        rcases le_total b d with h'' | h''; rcases le_total b e with h'' | h''] <;>
      first
        | exact ⟨a, by simp, by simp; omega⟩
        | exact ⟨b, by simp, by simp; omega⟩
        | exact ⟨d, by simp, by simp; omega⟩
        | exact ⟨e, by simp, by simp; omega⟩
  have hs : a + b + d + e ≤ 3 * M + m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm hM' hm'
    omega
  have hs' : (a : ℝ) + b + d + e ≤ 3 * M + m := by exact_mod_cast hs
  have key := red_spread_core (S := S) (M := M) (m := m) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hs' (hQ M hM m hm)
  have key : M < m + 8 * (S + 2) := by exact_mod_cast key
  intro x hx y hy
  have := hM' x hx
  have := hm' y hy
  omega

end UniformGap
