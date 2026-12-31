/-
"Square-root growth on the half-step family", Sections 7 and 8, by a different route. The paper moves a test function
through the columns by a Fourier multiplier. Here the columns `f n` are filtered by the backward solution `u n` of
`∇u - ε M u = M f`, and `h n = ∇ (u n)` satisfies the exact relation

  `h n - h (n + 1) = μ M (u n + u (n + 1)) + M (W n)`,

so that the weighted norm of `h n` changes by a telescoping term. Everything is a finite sum on an arbitrary mesh;
nothing in this file depends on the grid of the spins.
-/
import Mathlib

namespace SquareRootGrowth

open Finset

/-- The mean of a node function on a cell. -/
noncomputable def Me (p : ℕ → ℝ) (i : ℕ) : ℝ := (p i + p (i + 1)) / 2

/-- Backward solutions on `[0, m]` of `Δp = ε η M p + η g`. -/
def IsBk (m : ℕ) (η : ℕ → ℝ) (ε : ℝ) (g p : ℕ → ℝ) : Prop :=
  ∀ i < m, p (i + 1) - p i = ε * η i * Me p i + η i * g i

noncomputable def bkAux (m : ℕ) (η : ℕ → ℝ) (ε : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((1 - ε * η (m - (k + 1)) / 2) * bkAux m η ε g k - η (m - (k + 1)) * g (m - (k + 1))) /
      (1 + ε * η (m - (k + 1)) / 2)

/-- The backward solution which vanishes at `m`. -/
noncomputable def bk (m : ℕ) (η : ℕ → ℝ) (ε : ℝ) (g : ℕ → ℝ) (i : ℕ) : ℝ := bkAux m η ε g (m - i)

section
variable {m : ℕ} {η : ℕ → ℝ} {ε : ℝ} {g p : ℕ → ℝ}

lemma bk_end : bk m η ε g m = 0 := by simp [bk, bkAux]

lemma bk_isBk (hη : ∀ i, 0 < η i) (hε : 0 < ε) : IsBk m η ε g (bk m η ε g) := by
  intro i hi
  have e : bk m η ε g i = ((1 - ε * η i / 2) * bk m η ε g (i + 1) - η i * g i) / (1 + ε * η i / 2) := by
    unfold bk
    obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
    have h1 : m - (i + 1) = k := by omega
    have h2 : m - (k + 1) = i := by omega
    rw [hk, h1]; simp only [bkAux]; rw [h2]
  have h0 : 0 < 1 + ε * η i / 2 := by have := mul_pos hε (hη i); linarith
  have e2 : bk m η ε g i * (1 + ε * η i / 2) = (1 - ε * η i / 2) * bk m η ε g (i + 1) - η i * g i := by
    rw [e]; exact div_mul_cancel₀ _ h0.ne'
  unfold Me; linarith

/-- The local energy inequality. -/
lemma bk_local (hη : ∀ i, 0 < η i) (hε : 0 < ε) (h : IsBk m η ε g p) {i : ℕ} (hi : i < m) :
    p i ^ 2 + ε * (η i * Me p i ^ 2) ≤ p (i + 1) ^ 2 + 1 / ε * (η i * g i ^ 2) := by
  have h1 := h i hi
  have e : p (i + 1) ^ 2 - p i ^ 2 = 2 * Me p i * (p (i + 1) - p i) := by unfold Me; ring
  rw [h1] at e
  have h2 : 0 ≤ η i / ε * (ε * Me p i + g i) ^ 2 := by have := hη i; positivity
  have e2 : η i / ε * (ε * Me p i + g i) ^ 2 =
      ε * (η i * Me p i ^ 2) + 2 * Me p i * (η i * g i) + 1 / ε * (η i * g i ^ 2) := by field_simp; ring
  nlinarith

/-- The local inequality with decay. -/
lemma bk_decay (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (h : IsBk m η ε g p) {i : ℕ} (hi : i < m) :
    p i ^ 2 ≤ (1 - ε * η i / 2) * p (i + 1) ^ 2 + 2 / ε * (η i * g i ^ 2) := by
  have h1 := h i hi
  have h2 := hη i
  set x := ε * η i / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by have := hεη i hi; linarith
  have e : p i * (1 + x) = (1 - x) * p (i + 1) - η i * g i := by unfold Me at h1; rw [hx]; linarith
  have e3 : 2 / ε * (η i * g i ^ 2) = (η i * g i) ^ 2 / x := by rw [hx]; field_simp
  rw [e3]
  set b := η i * g i
  have h3 : (p i * (1 + x)) ^ 2 ≤ (1 + x) * ((1 - x) * p (i + 1)) ^ 2 + (1 + 1 / x) * b ^ 2 := by
    rw [e]
    have : 0 ≤ (x * ((1 - x) * p (i + 1)) + b) ^ 2 / x := by positivity
    have e4 : (x * ((1 - x) * p (i + 1)) + b) ^ 2 / x =
        x * ((1 - x) * p (i + 1)) ^ 2 + 2 * ((1 - x) * p (i + 1)) * b + 1 / x * b ^ 2 := by field_simp; ring
    linarith
  have h4 : (1 + 1 / x) * b ^ 2 = (1 + x) * (b ^ 2 / x) := by field_simp; ring
  have h5 : (1 + x) * ((1 - x) * p (i + 1)) ^ 2 + (1 + 1 / x) * b ^ 2 ≤
      (1 + x) ^ 2 * ((1 - x) * p (i + 1) ^ 2 + b ^ 2 / x) := by
    rw [h4]
    have q1 : (1 + x) * (1 - x) ^ 2 ≤ (1 + x) ^ 2 * (1 - x) := by nlinarith [mul_pos hx0 (by linarith : 0 < 1 - x)]
    have q2 : (1 + x) * (b ^ 2 / x) ≤ (1 + x) ^ 2 * (b ^ 2 / x) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right q1 (sq_nonneg (p (i + 1)))]
  have h6 : (1 + x) ^ 2 * p i ^ 2 ≤ (1 + x) ^ 2 * ((1 - x) * p (i + 1) ^ 2 + b ^ 2 / x) := by linarith
  exact le_of_mul_le_mul_left h6 (by positivity)

lemma bk_energy (hη : ∀ i, 0 < η i) (hε : 0 < ε) (h : IsBk m η ε g p) {k : ℕ} (hk : k ≤ m) :
    ε * ∑ i ∈ range k, η i * Me p i ^ 2 ≤ p k ^ 2 + 1 / ε * ∑ i ∈ range k, η i * g i ^ 2 := by
  have key : p 0 ^ 2 + ε * ∑ i ∈ range k, η i * Me p i ^ 2 ≤ p k ^ 2 + 1 / ε * ∑ i ∈ range k, η i * g i ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, mul_add]
      have := bk_local hη hε h (show k < m by omega)
      linarith [ih (by omega)]
  linarith [sq_nonneg (p 0)]

/-- The sum at the nodes. -/
lemma bk_nodes (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (h : IsBk m η ε g p) (h0 : p m = 0) :
    ∑ i ∈ range m, η i * p (i + 1) ^ 2 ≤ 4 / ε ^ 2 * ∑ i ∈ range m, η i * g i ^ 2 := by
  have key : ∀ k ≤ m, p 0 ^ 2 + ε / 2 * ∑ i ∈ range k, η i * p (i + 1) ^ 2 ≤
      p k ^ 2 + 2 / ε * ∑ i ∈ range k, η i * g i ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, mul_add]
      have := bk_decay hη hε hεη h (show k < m by omega)
      have e : (1 - ε * η k / 2) * p (k + 1) ^ 2 = p (k + 1) ^ 2 - ε / 2 * (η k * p (k + 1) ^ 2) := by ring
      linarith [ih (by omega)]
  have h1 := key m le_rfl
  rw [h0] at h1
  have h2 : ε / 2 * ∑ i ∈ range m, η i * p (i + 1) ^ 2 ≤ 2 / ε * ∑ i ∈ range m, η i * g i ^ 2 := by
    nlinarith [sq_nonneg (p 0)]
  calc _ = 2 / ε * (ε / 2 * ∑ i ∈ range m, η i * p (i + 1) ^ 2) := by field_simp
    _ ≤ 2 / ε * (2 / ε * ∑ i ∈ range m, η i * g i ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- The decay from the end. -/
lemma bk_far (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (h : IsBk m η ε g p) {k : ℕ} (hk : k ≤ m) :
    p k ^ 2 ≤ Real.exp (-(ε / 2 * ∑ i ∈ Ico k m, η i)) * p m ^ 2 + 2 / ε * ∑ i ∈ Ico k m, η i * g i ^ 2 := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    rw [sum_eq_sum_Ico_succ_bot hk, sum_eq_sum_Ico_succ_bot hk]
    have h1 := bk_decay hη hε hεη h hk
    have hx : 0 ≤ 1 - ε * η k / 2 := by have := hεη k hk; linarith
    have hx' : 1 - ε * η k / 2 ≤ Real.exp (-(ε / 2 * η k)) := by
      have := Real.add_one_le_exp (-(ε / 2 * η k)); linarith
    have hx1 : 1 - ε * η k / 2 ≤ 1 := by have := mul_pos hε (hη k); linarith
    have hs : 0 ≤ 2 / ε * ∑ i ∈ Ico (k + 1) m, η i * g i ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left ih hx
    have h3 : (1 - ε * η k / 2) * (Real.exp (-(ε / 2 * ∑ i ∈ Ico (k + 1) m, η i)) * p m ^ 2) ≤
        Real.exp (-(ε / 2 * (η k + ∑ i ∈ Ico (k + 1) m, η i))) * p m ^ 2 := by
      rw [show -(ε / 2 * (η k + ∑ i ∈ Ico (k + 1) m, η i)) =
        -(ε / 2 * η k) + -(ε / 2 * ∑ i ∈ Ico (k + 1) m, η i) by ring, Real.exp_add, ← mul_assoc]
      gcongr
    have h4 := mul_le_mul_of_nonneg_right hx1 hs
    rw [mul_add] at h2
    rw [mul_add (2 / ε)]
    linarith

/-- Pointwise values, with a weight. -/
lemma bk_weight (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (h : IsBk m η ε g p) (h0 : p m = 0)
    {ω : ℕ → ℝ} (hω0 : ∀ i, 0 ≤ ω i) (hω : ∀ i < m, ω i * (1 - ε * η i / 2) ≤ ω (i + 1)) {β : ℝ} (hβ : ∀ i, ω i * η i ≤ β)
    {k : ℕ} (hk : k ≤ m) : ω k * p k ^ 2 ≤ 2 / ε * (β * ∑ i ∈ range m, g i ^ 2) := by
  have hβ0 : 0 ≤ β := (mul_nonneg (hω0 0) (hη 0).le).trans (hβ 0)
  have key : ω k * p k ^ 2 ≤ 2 / ε * (β * ∑ i ∈ Ico k m, g i ^ 2) := by
    induction hk using Nat.decreasingInduction with
    | self => simp [h0]
    | of_succ k hk ih =>
      rw [sum_eq_sum_Ico_succ_bot hk]
      have h1 := mul_le_mul_of_nonneg_left (bk_decay hη hε hεη h hk) (hω0 k)
      have h2 := mul_le_mul_of_nonneg_right (hω k hk) (sq_nonneg (p (k + 1)))
      have h3 : ω k * (2 / ε * (η k * g k ^ 2)) ≤ 2 / ε * (β * g k ^ 2) := by
        calc _ = 2 / ε * (ω k * η k * g k ^ 2) := by ring
          _ ≤ _ := by gcongr; exact hβ k
      rw [mul_add, mul_add]; linarith
  refine key.trans ?_
  have : ∑ i ∈ Ico k m, g i ^ 2 ≤ ∑ i ∈ range m, g i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2) fun _ _ _ => sq_nonneg _
  gcongr

end

/-- One step of the recursion for the norms, solved. -/
lemma norm_chain (a κ ω : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hκ : ∀ n, 0 ≤ κ n) (hω : ∀ n, 0 ≤ ω n) (n₁ : ℕ) :
    ∀ d, (∀ n, n₁ ≤ n → n < n₁ + d → a n ^ 2 ≤ a (n + 1) ^ 2 + κ n + ω n * (a n + a (n + 1))) →
      a n₁ ≤ √(a (n₁ + d) ^ 2 + ∑ j ∈ range d, κ (n₁ + j)) + ∑ j ∈ range d, ω (n₁ + j) := by
  intro d
  induction d with
  | zero => intro _; simp [Real.sqrt_sq (ha n₁)]
  | succ d ih =>
    intro h
    have h1 := ih fun n hn hn' => h n hn (by omega)
    have h2 := h (n₁ + d) (by omega) (by omega)
    rw [sum_range_succ, sum_range_succ]
    set A := ∑ j ∈ range d, κ (n₁ + j)
    set B := a (n₁ + d + 1)
    set b := a (n₁ + d)
    set k := κ (n₁ + d)
    set o := ω (n₁ + d)
    have hA : 0 ≤ A := sum_nonneg fun _ _ => hκ _
    have hB : 0 ≤ B := ha _
    have hk : 0 ≤ k := hκ _
    have ho : 0 ≤ o := hω _
    set s := √(B ^ 2 + (A + k)) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = B ^ 2 + (A + k) := Real.sq_sqrt (by positivity)
    have hBs : B ≤ s := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : √(b ^ 2 + A) ≤ s + o := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have hb : b ≤ s + o := by
        by_contra hc
        push Not at hc
        nlinarith
      nlinarith
    change a n₁ ≤ s + _
    linarith

section
variable {m m₂ : ℕ} {η ζ : ℕ → ℝ} {ε μ X : ℝ} {f ρ : ℕ → ℕ → ℝ}

/-- The filtered column. -/
noncomputable def hf (m : ℕ) (η : ℕ → ℝ) (ε : ℝ) (f : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  Me (f n) i + ε * Me (bk m η ε (Me (f n))) i

lemma hf_diff (hη : ∀ i, 0 < η i) (hε : 0 < ε) (n : ℕ) {i : ℕ} (hi : i < m) :
    η i * hf m η ε f n i = bk m η ε (Me (f n)) (i + 1) - bk m η ε (Me (f n)) i := by
  rw [bk_isBk hη hε i hi]; unfold hf; ring

lemma hf_norm (hη : ∀ i, 0 < η i) (hε : 0 < ε) (n : ℕ) :
    ∑ i ∈ range m, η i * hf m η ε f n i ^ 2 ≤ 4 * ∑ i ∈ range m, η i * Me (f n) i ^ 2 := by
  have h1 := bk_energy hη hε (bk_isBk (m := m) (g := Me (f n)) hη hε) le_rfl
  rw [bk_end] at h1
  have h2 : ε ^ 2 * ∑ i ∈ range m, η i * Me (bk m η ε (Me (f n))) i ^ 2 ≤ ∑ i ∈ range m, η i * Me (f n) i ^ 2 := by
    calc _ = ε * (ε * ∑ i ∈ range m, η i * Me (bk m η ε (Me (f n))) i ^ 2) := by ring
      _ ≤ ε * (0 ^ 2 + 1 / ε * ∑ i ∈ range m, η i * Me (f n) i ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h3 : ∑ i ∈ range m, η i * hf m η ε f n i ^ 2 ≤ 2 * ∑ i ∈ range m, η i * Me (f n) i ^ 2 +
      2 * (ε ^ 2 * ∑ i ∈ range m, η i * Me (bk m η ε (Me (f n))) i ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold hf
    have := hη i
    nlinarith [mul_nonneg this.le (sq_nonneg (Me (f n) i - ε * Me (bk m η ε (Me (f n))) i))]
  linarith

/-- The hypotheses on the cut-off. -/
structure Cut (m m₂ : ℕ) (η ζ : ℕ → ℝ) (X : ℝ) : Prop where
  le : m₂ ≤ m
  nonneg : ∀ i, 0 ≤ ζ i
  le_one : ∀ i, ζ i ≤ 1
  anti : ∀ i, ζ (i + 1) ≤ ζ i
  slow : ∀ i, ζ i - ζ (i + 1) ≤ η i / X
  zero : ∀ i, m₂ ≤ i → ζ i = 0

/-- The weighted norm of the filtered column. -/
noncomputable def nh (m : ℕ) (η ζ : ℕ → ℝ) (ε : ℝ) (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  √(∑ i ∈ range m, ζ i * (η i * hf m η ε f n i ^ 2))

/-- The size of the residual of one column. -/
noncomputable def nr (m m₂ : ℕ) (η : ℕ → ℝ) (ε : ℝ) (f ρ : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  √(1 / ε * Real.exp (-(ε / 2 * ∑ i ∈ Ico m₂ m, η i)) * (f n m - f (n + 1) m) ^ 2 +
    3 / ε ^ 2 * ∑ i ∈ range m, η i * ρ n i ^ 2)

/-- **The step from one column to the next.** -/
lemma column_step (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (hμ : 0 ≤ μ) (hX : 0 < X)
    (hζ : Cut m m₂ η ζ X) {n : ℕ} (heq : ∀ i < m, (f n (i + 1) - f n i) - (f (n + 1) (i + 1) - f (n + 1) i) =
      μ * η i * (Me (f n) i + Me (f (n + 1)) i) + η i * ρ n i) :
    nh m η ζ ε f n ^ 2 ≤ nh m η ζ ε f (n + 1) ^ 2 +
      4 * μ / (X * ε ^ 2) * (∑ i ∈ range m, η i * Me (f n) i ^ 2 + ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2) +
      nr m m₂ η ε f ρ n * (nh m η ζ ε f n + nh m η ζ ε f (n + 1)) := by
  set u := bk m η ε (Me (f n)) with hu
  set u' := bk m η ε (Me (f (n + 1))) with hu'
  have bu : IsBk m η ε (Me (f n)) u := bk_isBk hη hε
  have bu' : IsBk m η ε (Me (f (n + 1))) u' := bk_isBk hη hε
  have eu : u m = 0 := bk_end
  have eu' : u' m = 0 := bk_end
  let W : ℕ → ℝ := fun i => (f n i + ε * u i) - (f (n + 1) i + ε * u' i) - μ * (u i + u' i)
  have bW : IsBk m η ε (ρ n) W := by
    intro i hi
    have h1 := bu i hi
    have h2 := bu' i hi
    have h3 := heq i hi
    simp only [W]; unfold Me at *
    linear_combination h3 + (ε - μ) * h1 - (ε + μ) * h2
  have eW : W m = f n m - f (n + 1) m := by simp only [W]; rw [eu, eu']; ring
  have hrel : ∀ i, hf m η ε f n i - hf m η ε f (n + 1) i = μ * (Me u i + Me u' i) + Me W i := by
    intro i; unfold hf; rw [← hu, ← hu']; simp only [W]; unfold Me; ring
  have hN : ∀ n, nh m η ζ ε f n ^ 2 = ∑ i ∈ range m, ζ i * (η i * hf m η ε f n i ^ 2) := fun n =>
    Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hζ.nonneg i) (mul_nonneg (hη i).le (sq_nonneg _)))
  -- the difference of the squares
  have hdiff : nh m η ζ ε f n ^ 2 - nh m η ζ ε f (n + 1) ^ 2 =
      μ / 2 * ∑ i ∈ range m, ζ i * ((u (i + 1) + u' (i + 1)) ^ 2 - (u i + u' i) ^ 2) +
        ∑ i ∈ range m, ζ i * (η i * (Me W i * (hf m η ε f n i + hf m η ε f (n + 1) i))) := by
    rw [hN, hN, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have h1 := hf_diff (f := f) hη hε n hi
    have h2 := hf_diff (f := f) hη hε (n + 1) hi
    rw [← hu] at h1; rw [← hu'] at h2
    have h3 := hrel i
    have h4 : η i * hf m η ε f n i ^ 2 - η i * hf m η ε f (n + 1) i ^ 2 =
        (hf m η ε f n i - hf m η ε f (n + 1) i) * (η i * hf m η ε f n i + η i * hf m η ε f (n + 1) i) := by ring
    have h5 : (u (i + 1) + u' (i + 1)) ^ 2 - (u i + u' i) ^ 2 =
        2 * (Me u i + Me u' i) * (η i * hf m η ε f n i + η i * hf m η ε f (n + 1) i) := by
      rw [h1, h2]; unfold Me; ring
    rw [← mul_sub, h4, h5, h3]; ring
  -- the telescoping term
  have habel : ∑ i ∈ range m, ζ i * ((u (i + 1) + u' (i + 1)) ^ 2 - (u i + u' i) ^ 2) ≤
      1 / X * ∑ i ∈ range m, η i * (u (i + 1) + u' (i + 1)) ^ 2 := by
    have h1 : ∀ k, ∑ i ∈ range k, ζ i * ((u (i + 1) + u' (i + 1)) ^ 2 - (u i + u' i) ^ 2) =
        ∑ i ∈ range k, (ζ i - ζ (i + 1)) * (u (i + 1) + u' (i + 1)) ^ 2 + ζ k * (u k + u' k) ^ 2 -
          ζ 0 * (u 0 + u' 0) ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, sum_range_succ, ih]; ring
    rw [h1 m, eu, eu']
    have h2 : 0 ≤ ζ 0 * (u 0 + u' 0) ^ 2 := mul_nonneg (hζ.nonneg 0) (sq_nonneg _)
    have h3 : ∑ i ∈ range m, (ζ i - ζ (i + 1)) * (u (i + 1) + u' (i + 1)) ^ 2 ≤
        1 / X * ∑ i ∈ range m, η i * (u (i + 1) + u' (i + 1)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ η i / X * (u (i + 1) + u' (i + 1)) ^ 2 := mul_le_mul_of_nonneg_right (hζ.slow i) (sq_nonneg _)
        _ = _ := by ring
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  have hnodes : ∑ i ∈ range m, η i * (u (i + 1) + u' (i + 1)) ^ 2 ≤
      8 / ε ^ 2 * (∑ i ∈ range m, η i * Me (f n) i ^ 2 + ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2) := by
    have h1 := bk_nodes hη hε hεη bu eu
    have h2 := bk_nodes hη hε hεη bu' eu'
    have h3 : ∑ i ∈ range m, η i * (u (i + 1) + u' (i + 1)) ^ 2 ≤
        2 * ∑ i ∈ range m, η i * u (i + 1) ^ 2 + 2 * ∑ i ∈ range m, η i * u' (i + 1) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      nlinarith [mul_nonneg (hη i).le (sq_nonneg (u (i + 1) - u' (i + 1)))]
    have e : 8 / ε ^ 2 * (∑ i ∈ range m, η i * Me (f n) i ^ 2 + ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2) =
      2 * (4 / ε ^ 2 * ∑ i ∈ range m, η i * Me (f n) i ^ 2) +
        2 * (4 / ε ^ 2 * ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2) := by ring
    rw [e]; linarith
  -- the residual
  have hWn : ∑ i ∈ range m, ζ i * (η i * Me W i ^ 2) ≤ nr m m₂ η ε f ρ n ^ 2 := by
    have h1 : ∑ i ∈ range m, ζ i * (η i * Me W i ^ 2) ≤ ∑ i ∈ range m₂, η i * Me W i ^ 2 := by
      rw [← sum_subset (range_subset_range.2 hζ.le)
        (f := fun i => ζ i * (η i * Me W i ^ 2)) fun i _ hi => by
          rw [hζ.zero i (by rw [mem_range] at hi; omega)]; ring]
      exact sum_le_sum fun i _ => mul_le_of_le_one_left (mul_nonneg (hη i).le (sq_nonneg _)) (hζ.le_one i)
    have h2 := bk_energy hη hε bW hζ.le
    have h3 := bk_far hη hε hεη bW hζ.le
    rw [eW] at h3
    set A := ∑ i ∈ range m₂, η i * ρ n i ^ 2
    set B := ∑ i ∈ Ico m₂ m, η i * ρ n i ^ 2
    have hAB : ∑ i ∈ range m, η i * ρ n i ^ 2 = A + B := by
      simp only [A, B, range_eq_Ico]; rw [sum_Ico_consecutive _ (Nat.zero_le _) hζ.le]
    have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg _)
    have hB : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg _)
    unfold nr
    rw [Real.sq_sqrt (by rw [hAB]; positivity), hAB]
    refine h1.trans ?_
    set S := ∑ i ∈ range m₂, η i * Me W i ^ 2
    set Q := Real.exp (-(ε / 2 * ∑ i ∈ Ico m₂ m, η i)) * (f n m - f (n + 1) m) ^ 2
    have h4 : ε * S ≤ Q + 2 / ε * B + 1 / ε * A := by linarith
    calc S = 1 / ε * (ε * S) := by field_simp
      _ ≤ 1 / ε * (Q + 2 / ε * B + 1 / ε * A) := by gcongr
      _ = 1 / ε * Q + (2 / ε ^ 2 * B + 1 / ε ^ 2 * A) := by field_simp; ring
      _ ≤ 1 / ε * Q + (3 / ε ^ 2 * B + 3 / ε ^ 2 * A) := by gcongr <;> norm_num
      _ = _ := by simp only [Q]; ring
  have hcs : ∀ n', ∑ i ∈ range m, ζ i * (η i * (Me W i * hf m η ε f n' i)) ≤ nr m m₂ η ε f ρ n * nh m η ζ ε f n' := by
    intro n'
    have h1 : ∑ i ∈ range m, ζ i * (η i * (Me W i * hf m η ε f n' i)) ≤
        √(∑ i ∈ range m, ζ i * (η i * Me W i ^ 2)) * √(∑ i ∈ range m, ζ i * (η i * hf m η ε f n' i ^ 2)) := by
      have nn : ∀ (q : ℕ → ℝ), ∀ i ∈ range m, 0 ≤ ζ i * (η i * q i ^ 2) := fun q i _ =>
        mul_nonneg (hζ.nonneg i) (mul_nonneg (hη i).le (sq_nonneg _))
      rw [← Real.sqrt_mul (sum_nonneg (nn _))]
      refine Real.le_sqrt_of_sq_le ?_
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (nn _) (nn _) fun i _ => le_of_eq (by ring)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact Real.sqrt_le_iff.2 ⟨Real.sqrt_nonneg _, hWn⟩
  have hres : ∑ i ∈ range m, ζ i * (η i * (Me W i * (hf m η ε f n i + hf m η ε f (n + 1) i))) ≤
      nr m m₂ η ε f ρ n * (nh m η ζ ε f n + nh m η ζ ε f (n + 1)) := by
    rw [mul_add]
    refine le_trans (le_of_eq ?_) (add_le_add (hcs n) (hcs (n + 1)))
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have hfin : μ / 2 * ∑ i ∈ range m, ζ i * ((u (i + 1) + u' (i + 1)) ^ 2 - (u i + u' i) ^ 2) ≤
      4 * μ / (X * ε ^ 2) *
        (∑ i ∈ range m, η i * Me (f n) i ^ 2 + ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2) := by
    calc _ ≤ μ / 2 * (1 / X * (8 / ε ^ 2 *
        (∑ i ∈ range m, η i * Me (f n) i ^ 2 + ∑ i ∈ range m, η i * Me (f (n + 1)) i ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (habel.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hnodes (by positivity)
      _ = _ := by field_simp; ring
  linarith

/-- **Transport off the wall**: the filtered column `n₁` against the next `N` columns. -/
theorem transport (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) (hμ : 0 ≤ μ) (hX : 0 < X)
    (hζ : Cut m m₂ η ζ X) {n₁ N : ℕ} (hN : 1 ≤ N)
    (heq : ∀ n, n₁ ≤ n → n < n₁ + N → ∀ i < m, (f n (i + 1) - f n i) - (f (n + 1) (i + 1) - f (n + 1) i) =
      μ * η i * (Me (f n) i + Me (f (n + 1)) i) + η i * ρ n i)
    {G Ω : ℝ} (hG : ∑ j ∈ range (N + 1), ∑ i ∈ range m, η i * Me (f (n₁ + j)) i ^ 2 ≤ G)
    (hΩ : ∑ j ∈ range N, nr m m₂ η ε f ρ (n₁ + j) ≤ Ω) :
    ∑ i ∈ range m, ζ i * (η i * hf m η ε f n₁ i ^ 2) ≤ 8 / N * G + 16 * μ / (X * ε ^ 2) * G + 2 * Ω ^ 2 := by
  set g : ℕ → ℝ := fun n => ∑ i ∈ range m, η i * Me (f n) i ^ 2 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg _)
  set κ : ℕ → ℝ := fun n => 4 * μ / (X * ε ^ 2) * (g n + g (n + 1)) with hκ
  have hκ0 : ∀ n, 0 ≤ κ n := fun n => mul_nonneg (by positivity) (add_nonneg (hg0 _) (hg0 _))
  have hnr0 : ∀ n, 0 ≤ nr m m₂ η ε f ρ n := fun n => Real.sqrt_nonneg _
  have hsq : ∀ n, nh m η ζ ε f n ^ 2 = ∑ i ∈ range m, ζ i * (η i * hf m η ε f n i ^ 2) := fun n =>
    Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hζ.nonneg i) (mul_nonneg (hη i).le (sq_nonneg _)))
  have hle : ∀ n, nh m η ζ ε f n ^ 2 ≤ 4 * g n := fun n => by
    rw [hsq]
    exact (sum_le_sum fun i _ => mul_le_of_le_one_left (mul_nonneg (hη i).le (sq_nonneg _)) (hζ.le_one i)).trans
      (hf_norm hη hε n)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hG0 : 0 ≤ G := (sum_nonneg fun j _ => hg0 (n₁ + j)).trans hG
  -- a column with a small norm
  obtain ⟨d, hd, hmin⟩ := (range N).exists_min_image (fun j => g (n₁ + j)) ⟨0, mem_range.2 hN⟩
  rw [mem_range] at hd
  have hsmall : g (n₁ + d) ≤ G / N := by
    rw [le_div_iff₀ hNr]
    calc _ = ∑ j ∈ range N, g (n₁ + d) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ range N, g (n₁ + j) := sum_le_sum hmin
      _ ≤ ∑ j ∈ range (N + 1), g (n₁ + j) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => hg0 _
      _ ≤ G := hG
  have hch := norm_chain (nh m η ζ ε f) κ (nr m m₂ η ε f ρ) (fun n => Real.sqrt_nonneg _) hκ0 hnr0 n₁ d
    fun n h1 h2 => column_step hη hε hεη hμ hX hζ (heq n h1 (by omega))
  have h1 : ∑ j ∈ range d, κ (n₁ + j) ≤ 8 * μ / (X * ε ^ 2) * G := by
    simp only [hκ]
    rw [← mul_sum, sum_add_distrib]
    have h2 : ∑ j ∈ range d, g (n₁ + j) ≤ G := le_trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega)) fun j _ _ => hg0 _) hG
    have h3 : ∑ j ∈ range d, g (n₁ + j + 1) ≤ G := by
      have : ∑ j ∈ range (d + 1), g (n₁ + j) ≤ G := le_trans (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (by omega)) fun j _ _ => hg0 _) hG
      rw [sum_range_succ'] at this
      have h0 := hg0 (n₁ + 0)
      have e : ∑ j ∈ range d, g (n₁ + j + 1) = ∑ j ∈ range d, g (n₁ + (j + 1)) := rfl
      rw [e]; linarith
    calc _ ≤ 4 * μ / (X * ε ^ 2) * (G + G) := by gcongr
      _ = _ := by ring
  have h2 : ∑ j ∈ range d, nr m m₂ η ε f ρ (n₁ + j) ≤ Ω := le_trans (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.2 (by omega)) fun j _ _ => hnr0 _) hΩ
  have h3 : nh m η ζ ε f (n₁ + d) ^ 2 + ∑ j ∈ range d, κ (n₁ + j) ≤ 4 / N * G + 8 * μ / (X * ε ^ 2) * G := by
    have := hle (n₁ + d)
    have e : 4 / (N : ℝ) * G = 4 * (G / N) := by ring
    rw [e]; linarith
  set Q := 4 / (N : ℝ) * G + 8 * μ / (X * ε ^ 2) * G with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h4 : nh m η ζ ε f n₁ ≤ √Q + Ω := hch.trans (add_le_add (Real.sqrt_le_sqrt h3) h2)
  rw [← hsq]
  have h5 : nh m η ζ ε f n₁ ^ 2 ≤ (√Q + Ω) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  have h6 := Real.sq_sqrt hQ0
  have e : 8 / (N : ℝ) * G + 16 * μ / (X * ε ^ 2) * G = 2 * Q := by rw [hQ]; ring
  rw [e]
  nlinarith [sq_nonneg (√Q - Ω)]

/-- **The discarded low frequencies.** -/
lemma low_part (hη : ∀ i, 0 < η i) (hε : 0 < ε) (hεη : ∀ i < m, ε * η i ≤ 1) {ω : ℕ → ℝ} (hω0 : ∀ i, 0 ≤ ω i)
    (hω : ∀ i < m, ω i * (1 - ε * η i / 2) ≤ ω (i + 1)) {β : ℝ} (hβ : ∀ i, ω i * η i ≤ β) {m₀ : ℕ} (hm : m₀ ≤ m)
    (hω1 : ∀ i ≤ m₀, 1 / 4 ≤ ω i) (n : ℕ) :
    ε ^ 2 * ∑ i ∈ range m₀, η i * Me (bk m η ε (Me (f n))) i ^ 2 ≤
      8 * ε * β * (∑ i ∈ range m₀, η i) * ∑ i ∈ range m, Me (f n) i ^ 2 := by
  set u := bk m η ε (Me (f n))
  set S := ∑ i ∈ range m, Me (f n) i ^ 2
  have hu : ∀ i ≤ m₀, u i ^ 2 ≤ 8 / ε * (β * S) := by
    intro i hi
    have h1 := bk_weight hη hε hεη (bk_isBk (m := m) (g := Me (f n)) hη hε) bk_end hω0 hω hβ (show i ≤ m by omega)
    have h2 := mul_le_mul_of_nonneg_right (hω1 i hi) (sq_nonneg (u i))
    calc u i ^ 2 = 4 * (1 / 4 * u i ^ 2) := by ring
      _ ≤ 4 * (2 / ε * (β * S)) := mul_le_mul_of_nonneg_left (h2.trans h1) (by norm_num)
      _ = _ := by ring
  have h3 : ∑ i ∈ range m₀, η i * Me u i ^ 2 ≤ ∑ i ∈ range m₀, η i * (8 / ε * (β * S)) := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hη i).le
    rw [mem_range] at hi
    unfold Me
    nlinarith [hu i hi.le, hu (i + 1) hi, sq_nonneg (u i - u (i + 1))]
  rw [← sum_mul] at h3
  calc _ ≤ ε ^ 2 * ((∑ i ∈ range m₀, η i) * (8 / ε * (β * S))) := by gcongr
    _ = _ := by field_simp

end

end SquareRootGrowth
