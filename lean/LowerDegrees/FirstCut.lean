/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.3: the cutoff that spreads the row `h` over
the layers, a square cone for `t < 4L` and the uniform one for `t > 8L`.
-/
import Mathlib

namespace LowerDegrees

noncomputable def fcψ (L t : ℝ) : ℝ := max 0 (min 1 (t / (4 * L) - 1))
noncomputable def fcΦ (L t u : ℝ) : ℝ := (1 - fcψ L t) * max 0 (1 - 8 * u / t) ^ 2 + fcψ L t * max 0 (1 - u / L)
/-- The share of the layer `l`. -/
noncomputable def fcρ (L t l : ℝ) : ℝ := fcΦ L t l - fcΦ L t (l + 1)
noncomputable def fcS (τ : ℝ) : ℝ := max 0 τ ^ 2 - max 0 (τ - 8) ^ 2

section
variable {L t u l : ℝ}

theorem fcψ_bounds (L t : ℝ) : 0 ≤ fcψ L t ∧ fcψ L t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fcψ_low (hL : 0 < L) (h : t ≤ 4 * L) : fcψ L t = 0 := by
  have : t / (4 * L) ≤ 1 := (div_le_one (by positivity)).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem fcψ_high (hL : 0 < L) (h : 8 * L ≤ t) : fcψ L t = 1 := by
  have : 2 ≤ t / (4 * L) := (le_div_iff₀ (by positivity)).2 (by linarith)
  unfold fcψ
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fcψ_step (hL : 0 < L) : |fcψ L (t + 1) - fcψ L t| ≤ 1 / (4 * L) := by
  have e : (t + 1) / (4 * L) - 1 - (t / (4 * L) - 1) = 1 / (4 * L) := by field_simp; ring
  have p : 0 < 1 / (4 * L) := by positivity
  unfold fcψ
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [e, sub_self, abs_zero, abs_of_pos p]
  exact max_le p.le le_rfl

theorem fcΦ_bounds (hL : 0 < L) (ht : 0 < t) (hu : 0 ≤ u) : 0 ≤ fcΦ L t u ∧ fcΦ L t u ≤ 1 := by
  obtain ⟨a, b⟩ := fcψ_bounds L t
  have c0 : 0 ≤ max 0 (1 - 8 * u / t) := le_max_left _ _
  have c1 : max 0 (1 - 8 * u / t) ≤ 1 := max_le zero_le_one (by have : 0 ≤ 8 * u / t := by positivity
                                                                linarith)
  have d0 : 0 ≤ max 0 (1 - u / L) := le_max_left _ _
  have d1 : max 0 (1 - u / L) ≤ 1 := max_le zero_le_one (by have : 0 ≤ u / L := by positivity
                                                            linarith)
  have c2 : max 0 (1 - 8 * u / t) ^ 2 ≤ 1 := pow_le_one₀ c0 c1
  unfold fcΦ
  constructor
  · have := mul_nonneg (by linarith : 0 ≤ 1 - fcψ L t) (sq_nonneg (max 0 (1 - 8 * u / t)))
    have := mul_nonneg a d0
    linarith
  · have := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ 1 - fcψ L t)
    have := mul_le_mul_of_nonneg_left d1 a
    linarith

theorem fcΦ_zero (L t : ℝ) : fcΦ L t 0 = 1 := by simp [fcΦ]

theorem fcΦ_cone (hL : 0 < L) (ht : 0 < t) (h : t ≤ 4 * u) : fcΦ L t u = 0 := by
  have a : max 0 (1 - 8 * u / t) = 0 := max_eq_left (by
    have : 1 ≤ 8 * u / t := (one_le_div ht).2 (by linarith)
    linarith)
  unfold fcΦ
  rw [a]
  rcases le_or_gt t (4 * L) with h1 | h1
  · rw [fcψ_low hL h1]; ring
  · have b : max 0 (1 - u / L) = 0 := max_eq_left (by
      have : 1 ≤ u / L := (one_le_div hL).2 (by linarith)
      linarith)
    rw [b]; ring

theorem fcΦ_layers (hL : 0 < L) (ht : 0 < t) (h : L ≤ u) : fcΦ L t u = 0 := by
  rcases le_or_gt t (4 * u) with h1 | h1
  · exact fcΦ_cone hL ht h1
  · have b : max 0 (1 - u / L) = 0 := max_eq_left (by
      have : 1 ≤ u / L := (one_le_div hL).2 h
      linarith)
    unfold fcΦ
    rw [b]
    rcases le_or_gt t (8 * L) with h2 | h2
    · have a : max 0 (1 - 8 * u / t) = 0 := max_eq_left (by
        have : 1 ≤ 8 * u / t := (one_le_div ht).2 (by linarith)
        linarith)
      rw [a]; ring
    · rw [fcψ_high hL h2.le]; ring

theorem fcρ_high (hL : 0 < L) (h : 8 * L ≤ t) (hl : l + 1 ≤ L) : fcρ L t l = 1 / L := by
  have a : 0 ≤ 1 - l / L := by have : l / L ≤ 1 := (div_le_one hL).2 (by linarith)
                               linarith
  have b : 0 ≤ 1 - (l + 1) / L := by have : (l + 1) / L ≤ 1 := (div_le_one hL).2 hl
                                     linarith
  unfold fcρ fcΦ
  rw [fcψ_high hL h, max_eq_right a, max_eq_right b]
  field_simp; ring

theorem fcS_lip (x y : ℝ) (h : x ≤ y) : 0 ≤ fcS y - fcS x ∧ fcS y - fcS x ≤ 16 * (y - x) := by
  unfold fcS
  rcases max_cases 0 x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases max_cases 0 y with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases max_cases 0 (x - 8) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases max_cases 0 (y - 8) with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
    rw [h1, h2, h3, h4] <;> constructor <;> nlinarith

/-- The share in the cone. -/
noncomputable def fcg (t l : ℝ) : ℝ := max 0 (1 - 8 * l / t) ^ 2 - max 0 (1 - 8 * (l + 1) / t) ^ 2
noncomputable def fck (L l : ℝ) : ℝ := max 0 (1 - l / L) - max 0 (1 - (l + 1) / L)

theorem fcρ_eq (L t l : ℝ) : fcρ L t l = (1 - fcψ L t) * fcg t l + fcψ L t * fck L l := by
  unfold fcρ fcΦ fcg fck; ring

theorem fcg_eq (ht : 0 < t) (l : ℝ) : fcg t l = fcS (t - 8 * l) / t ^ 2 := by
  have e : ∀ z, max 0 (1 - 8 * z / t) = max 0 (t - 8 * z) / t := fun z => by
    rw [show 1 - 8 * z / t = (t - 8 * z) / t by field_simp, ← zero_div t, max_div_div_right ht.le, zero_div]
  unfold fcg fcS
  rw [e, e, div_pow, div_pow, show t - 8 * (l + 1) = t - 8 * l - 8 by ring]; ring

theorem fcS_bounds (ht : 0 < t) (hl : 0 ≤ l) : 0 ≤ fcS (t - 8 * l) ∧ fcS (t - 8 * l) ≤ 16 * t := by
  have z : ∀ x ≤ 0, fcS x = 0 := fun x hx => by
    unfold fcS; rw [max_eq_left hx, max_eq_left (by linarith)]; ring
  rcases le_or_gt (t - 8 * l) 0 with h | h
  · rw [z _ h]; exact ⟨le_rfl, by linarith⟩
  · have := fcS_lip 0 _ h.le
    rw [z 0 le_rfl] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem fcg_bounds (ht : 0 < t) (hl : 0 ≤ l) : 0 ≤ fcg t l ∧ fcg t l ≤ 16 / t := by
  obtain ⟨a, b⟩ := fcS_bounds ht hl
  rw [fcg_eq ht]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) ht]
  nlinarith

theorem fck_bounds (hL : 0 < L) (l : ℝ) : 0 ≤ fck L l ∧ fck L l ≤ 1 / L := by
  have e : 1 - (l + 1) / L = 1 - l / L - 1 / L := by ring
  have p : 0 < 1 / L := by positivity
  unfold fck
  rw [e]
  rcases max_cases 0 (1 - l / L) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases 0 (1 - l / L - 1 / L) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith

theorem fcρ_le (hL : 0 < L) (ht : 0 < t) (hl : 0 ≤ l) (h : t ≤ 8 * L) : |fcρ L t l| ≤ 24 / t := by
  obtain ⟨a, b⟩ := fcψ_bounds L t
  obtain ⟨g0, g1⟩ := fcg_bounds ht hl
  obtain ⟨k0, k1⟩ := fck_bounds hL l
  have k2 : 1 / L ≤ 8 / t := by rw [div_le_div_iff₀ hL ht]; linarith
  have e : (24 : ℝ) / t = 16 / t + 8 / t := by ring
  have q0 : 0 ≤ 8 / t := by positivity
  rw [fcρ_eq, e, abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) g0) (mul_nonneg a k0))]
  have := mul_le_mul (by linarith : 1 - fcψ L t ≤ 1) g1 g0 zero_le_one
  have := mul_le_mul b (k1.trans k2) k0 zero_le_one
  linarith

theorem fcg_step (ht : 1 ≤ t) (hl : 0 ≤ l) : |fcg (t + 1) l - fcg t l| ≤ 48 / t ^ 2 := by
  have t0 : 0 < t := by linarith
  obtain ⟨a, b⟩ := fcS_bounds t0 hl
  have c := fcS_lip (t - 8 * l) (t + 1 - 8 * l) (by linarith)
  rw [fcg_eq (by linarith), fcg_eq t0]
  obtain ⟨x, hx⟩ : ∃ x, x = fcS (t - 8 * l) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = fcS (t + 1 - 8 * l) := ⟨_, rfl⟩
  rw [← hx] at a b c ⊢
  rw [← hy] at c ⊢
  have e : y / (t + 1) ^ 2 - x / t ^ 2 = ((y - x) * t ^ 2 - x * (2 * t + 1)) / ((t + 1) ^ 2 * t ^ 2) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < (t + 1) ^ 2 * t ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  have c2 : y - x ≤ 16 := by linarith [c.2]
  have h1 : (y - x) * t ^ 2 ≤ 16 * t ^ 2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg t)
  have h2 : 0 ≤ (y - x) * t ^ 2 := mul_nonneg c.1 (sq_nonneg t)
  have h3 : x * (2 * t + 1) ≤ 16 * t * (2 * t + 1) := mul_le_mul_of_nonneg_right b (by linarith)
  have h4 : 0 ≤ x * (2 * t + 1) := by positivity
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem fcρ_step (hL : 0 < L) (ht : 1 ≤ t) (hl : 0 ≤ l) (h : t ≤ 8 * L) :
    |fcρ L (t + 1) l - fcρ L t l| ≤ 96 / t ^ 2 := by
  have t0 : 0 < t := by linarith
  obtain ⟨a, b⟩ := fcψ_bounds L (t + 1)
  obtain ⟨g0, g1⟩ := fcg_bounds t0 hl
  obtain ⟨k0, k1⟩ := fck_bounds hL l
  have k2 : 1 / L ≤ 8 / t := by rw [div_le_div_iff₀ hL t0]; linarith
  have s := fcg_step ht hl
  have d := fcψ_step (t := t) hL
  have d2 : 1 / (4 * L) ≤ 2 / t := by rw [div_le_div_iff₀ (by positivity) t0]; linarith
  have e : fcρ L (t + 1) l - fcρ L t l = (1 - fcψ L (t + 1)) * (fcg (t + 1) l - fcg t l) +
      (fcψ L (t + 1) - fcψ L t) * (fck L l - fcg t l) := by rw [fcρ_eq, fcρ_eq]; ring
  have q8 : 0 ≤ 8 / t := by positivity
  have q16 : 0 ≤ 16 / t := by positivity
  have q : |fck L l - fcg t l| ≤ 24 / t := by
    rw [show (24 : ℝ) / t = 16 / t + 8 / t by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - fcψ L (t + 1))]
  have h1 := mul_le_mul (by linarith : 1 - fcψ L (t + 1) ≤ 1) s (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul (d.trans d2) q (abs_nonneg _) (by positivity)
  have : (2 : ℝ) / t * (24 / t) = 48 / t ^ 2 := by field_simp; norm_num
  have : (96 : ℝ) / t ^ 2 = 48 / t ^ 2 + 48 / t ^ 2 := by ring
  linarith

end

end LowerDegrees
