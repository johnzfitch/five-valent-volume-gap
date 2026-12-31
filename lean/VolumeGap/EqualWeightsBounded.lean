/-
"The Volume Gap at Five-Valent Vertices", Appendix F: three bounded legs. The comparison of the grid at the
spin `S` with `S` times the grid of the three-spin limit, with explicit constants.
-/
import ThreeSpin.Main

namespace VolumeGap

open Matrix Finset Module.End ThreeSpin

/-! ### The row-sum bound of the norm -/

/-- A matrix whose rows and columns have absolute sums at most `C` has norm at most `C`. -/
lemma mulVec_sq_le_of_rows {ι : Type*} [Fintype ι] {E : Matrix ι ι ℝ} {C : ℝ}
    (hr : ∀ i, ∑ j, |E i j| ≤ C) (hc : ∀ j, ∑ i, |E i j| ≤ C) (x : ι → ℝ) :
    ∑ i, (E *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2 := by
  have h1 : ∀ i, (E *ᵥ x) i ^ 2 ≤ C * ∑ j, |E i j| * x j ^ 2 := fun i => by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun j => E i j * x j) (f := fun j => |E i j|)
      (g := fun j => |E i j| * x j ^ 2) (fun j _ => abs_nonneg _) (fun j _ => by positivity)
      (fun j _ => by rw [← mul_assoc, abs_mul_abs_self]; exact le_of_eq (by ring))
    exact h.trans (mul_le_mul_of_nonneg_right (hr i) (sum_nonneg fun j _ => by positivity))
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hC : 0 ≤ C := (sum_nonneg fun j _ => abs_nonneg _).trans (hr i₀)
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
  · have := not_nonempty_iff.1 hι
    simp

/-! ### A product of four factors, by its coefficients -/

/-- The elementary symmetric functions of four numbers. -/
def sym4 (a b c d : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (a + b + c + d, a * b + a * c + a * d + b * c + b * d + c * d,
    a * b * c + a * b * d + a * c * d + b * c * d, a * b * c * d)

/-- All the coefficients are at most those of the other product. -/
def sym4Le (p q : ℚ × ℚ × ℚ × ℚ) : Prop :=
  p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2.1 ≤ q.2.2.1 ∧ p.2.2.2 ≤ q.2.2.2

instance (p q : ℚ × ℚ × ℚ × ℚ) : Decidable (sym4Le p q) := by unfold sym4Le; infer_instance

lemma prod_le_of_sym4Le {a b c d a' b' c' d' x : ℚ} (h : sym4Le (sym4 a b c d) (sym4 a' b' c' d'))
    (hx : 0 ≤ x) :
    (x + a) * (x + b) * ((x + c) * (x + d)) ≤ (x + a') * (x + b') * ((x + c') * (x + d')) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [sym4] at h1 h2 h3 h4
  have k1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx 3)
  have k2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hx 2)
  have k3 := mul_le_mul_of_nonneg_left h3 hx
  linarith

lemma abs_sqrt_sub_le {N V S t : ℝ} (hV : 0 < V) (ht : 0 ≤ t) (hS : t ≤ S) (hU : N ≤ (S + t) ^ 2 * V)
    (hD : (S - t) ^ 2 * V ≤ N) : |√(N / V) - S| ≤ t := by
  have h1 : S - t ≤ √(N / V) := Real.le_sqrt_of_sq_le ((le_div_iff₀ hV).2 hD)
  have h2 : √(N / V) ≤ S + t := Real.sqrt_le_iff.2 ⟨by linarith, (div_le_iff₀ hV).2 hU⟩
  rw [abs_le]; constructor <;> linarith

/-! ### The finite check -/

/-- The error of the factor of a link of the second kind, `|1 - m| + 1/4`. -/
def errD (a w : ℕ) (g : ℤ) : ℚ := |1 - (w : ℚ) + a / 2 + g| + 1 / 4

/-- The square of the limit link of the first kind. -/
def linkXQ (b c : ℕ) (L g : ℤ) : ℚ :=
  ((((b : ℚ) + c) / 2 + 1) ^ 2 - (L : ℚ) ^ 2) * ((L : ℚ) ^ 2 - (((b : ℚ) - c) / 2) ^ 2) /
    (4 * (L : ℚ) ^ 2 - 1) * ((L : ℚ) ^ 2 - (g : ℚ) ^ 2)

/-- The square of the limit link of the second kind. -/
def linkDQ (a w : ℕ) (L g : ℤ) : ℚ := ((a : ℚ) + 1 - w) * w * ((L + g) * (L - g + 1))

/-- The errors of the links of the first kind are at most `e`. -/
def CheckX (K : ℕ) (e : ℚ) : Prop :=
  ∀ b ∈ Icc 1 K, ∀ c ∈ Icc 1 K, ∀ L ∈ Icc (1 : ℤ) K, (b + c) % 2 = 0 → 2 * L ≤ b + c →
    ∀ g ∈ Icc (-L) L, linkXQ b c L g * (|1 + (g : ℚ)| + 1 / 4) ^ 2 ≤ e ^ 2

/-- The errors of the links of the second kind are at most `e` at the row `L`. -/
def CheckD (K S₀ : ℕ) (L : ℤ) (e : ℚ) : Prop :=
  ∀ a ∈ Icc 1 K, ∀ w ∈ Icc 1 a, ∀ g ∈ Icc (1 - L) L,
    linkDQ a w L g * errD a w g ^ 2 ≤ e ^ 2 ∧
    sym4Le (sym4 (S₀ - (L - g)) (S₀ + 1 + (L + g)) (S₀ + a + 1 - w + 2 * g) (S₀ + 2 * g - w))
      (sym4 (S₀ + errD a w g) (S₀ + errD a w g) (S₀ + 2 * g - 1) (S₀ + 2 * g + 1)) ∧
    sym4Le (sym4 (S₀ - errD a w g) (S₀ - errD a w g) (S₀ + 2 * g - 1) (S₀ + 2 * g + 1))
      (sym4 (S₀ - (L - g)) (S₀ + 1 + (L + g)) (S₀ + a + 1 - w + 2 * g) (S₀ + 2 * g - w))

instance (K : ℕ) (e : ℚ) : Decidable (CheckX K e) := by unfold CheckX; infer_instance
instance (K S₀ : ℕ) (L : ℤ) (e : ℚ) : Decidable (CheckD K S₀ L e) := by unfold CheckD; infer_instance

/-- The constants of three legs of spin at most `K/2`: the errors `eX`, `eT` (top row) and `eI` (other rows)
and the bound `C` of the row sums. -/
structure BoundedCheck (K S₀ : ℕ) (eX eT eI C : ℚ) : Prop where
  x : CheckX K eX
  top : CheckD K S₀ K eT
  inner : ∀ L ∈ Ico (0 : ℤ) K, CheckD K S₀ L eI
  nonneg : 0 ≤ eX ∧ 0 ≤ eT ∧ 0 ≤ eI
  sum : eX + 2 * eT ≤ C ∧ 2 * eX + 2 * eI ≤ C
  size : 2 * K ^ 2 + 8 * K + 2 ≤ S₀

theorem boundedCheck_two : BoundedCheck 2 40 5 10 5 25 where
  x := by decide +kernel
  top := by decide +kernel
  inner := by decide +kernel
  nonneg := by norm_num
  sum := by norm_num
  size := by norm_num

theorem boundedCheck_four : BoundedCheck 4 184 18 41 28 100 where
  x := by decide +kernel
  top := by decide +kernel
  inner := by decide +kernel
  nonneg := by norm_num
  sum := by norm_num
  size := by norm_num

theorem boundedCheck_six : BoundedCheck 6 227 43 109 85 261 where
  x := by decide +kernel
  top := by decide +kernel
  inner := by decide +kernel
  nonneg := by norm_num
  sum := by norm_num
  size := by norm_num

end VolumeGap
