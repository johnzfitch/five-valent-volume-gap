/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: the four real equations for the crossing point have a solution, and each pair of them
continues to a branch with a known slope.
-/
import LevelCrossing.Newton

namespace LevelCrossing.Bi

open Complex Filter Topology Matrix

/-- the derivative of the four real equations in the unknowns `Re x₁`, `Im x₁ = Im x₂`, `Re x₂`, `y` -/
noncomputable def jac (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a₁.re, -a₁.im, 0, b₁.re; a₂.re, -a₂.im, 0, b₂.re; 0, -a₃.im, a₃.re, b₃.re; 0, -a₄.im, a₄.re, b₄.re]

theorem lin_re {F : ℂ → ℂ → ℂ} {M ε η : ℝ} {c a b : ℂ} (h : Cert F M ε η c a b) (hη : 0 ≤ η) {u v y u' v' y' N : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hy : |y| ≤ 1)
    (hu' : |u'| ≤ 1) (hv' : |v'| ≤ 1) (hy' : |y'| ≤ 1) (n1 : |u' - u| ≤ N) (n2 : |v' - v| ≤ N) (n3 : |y' - y| ≤ N) :
    |2 ^ 56 * (F ((u' + v' * I) / 2 ^ 56) (y' / 2 ^ 56)).re - 2 ^ 56 * (F ((u + v * I) / 2 ^ 56) (y / 2 ^ 56)).re - (a.re * (u' - u) - a.im * (v' - v) + b.re * (y' - y))| ≤
      3 * η * N := by
  have nx : ∀ {u v : ℝ}, ‖((u + v * I) / 2 ^ 56 : ℂ)‖ ≤ (|u| + |v|) / 2 ^ 56 := fun {u v} => by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real]; exact le_rfl
  have ny : ∀ {y : ℝ}, ‖(y / 2 ^ 56 : ℂ)‖ ≤ |y| / 2 ^ 56 := fun {y} => by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real]; exact le_rfl
  have h1 := h.lin ((u + v * I) / 2 ^ 56) ((u' + v' * I) / 2 ^ 56) (y / 2 ^ 56) (y' / 2 ^ 56) (nx.trans (by linarith)) (nx.trans (by linarith))
    (ny.trans (by linarith)) (ny.trans (by linarith))
  have e1 : ((u' + v' * I) / 2 ^ 56 - (u + v * I) / 2 ^ 56 : ℂ) = (((u' - u : ℝ) : ℂ) + ((v' - v : ℝ) : ℂ) * I) / 2 ^ 56 := by push_cast; ring
  have e2 : (y' / 2 ^ 56 - y / 2 ^ 56 : ℂ) = ((y' - y : ℝ) : ℂ) / 2 ^ 56 := by push_cast; ring
  rw [e1, e2] at h1
  have h2 := (abs_re_le_norm _).trans h1
  have e3 : (F ((u' + v' * I) / 2 ^ 56) (y' / 2 ^ 56) - F ((u + v * I) / 2 ^ 56) (y / 2 ^ 56) -
      (a * ((((u' - u : ℝ) : ℂ) + ((v' - v : ℝ) : ℂ) * I) / 2 ^ 56) + b * (((y' - y : ℝ) : ℂ) / 2 ^ 56))).re =
      (F ((u' + v' * I) / 2 ^ 56) (y' / 2 ^ 56)).re - (F ((u + v * I) / 2 ^ 56) (y / 2 ^ 56)).re - (a.re * (u' - u) - a.im * (v' - v) + b.re * (y' - y)) / 2 ^ 56 := by
    rw [show a * ((((u' - u : ℝ) : ℂ) + ((v' - v : ℝ) : ℂ) * I) / 2 ^ 56) + b * (((y' - y : ℝ) : ℂ) / 2 ^ 56) =
      (a * (((u' - u : ℝ) : ℂ) + ((v' - v : ℝ) : ℂ) * I) + b * ((y' - y : ℝ) : ℂ)) * (((1 / 2 ^ 56 : ℝ)) : ℂ) by push_cast; ring]
    rw [sub_re, sub_re, re_mul_ofReal]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_im, mul_im, add_zero, zero_add, zero_sub]
    ring
  rw [e3] at h2
  have h3 : ‖((((u' - u : ℝ) : ℂ) + ((v' - v : ℝ) : ℂ) * I) / 2 ^ 56 : ℂ)‖ + ‖(((y' - y : ℝ) : ℂ) / 2 ^ 56 : ℂ)‖ ≤ 3 * N / 2 ^ 56 :=
    (add_le_add nx ny).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hη)
  set G' := (F ((u' + v' * I) / 2 ^ 56) (y' / 2 ^ 56)).re
  set G := (F ((u + v * I) / 2 ^ 56) (y / 2 ^ 56)).re
  calc _ = 2 ^ 56 * |G' - G - (a.re * (u' - u) - a.im * (v' - v) + b.re * (y' - y)) / 2 ^ 56| := by
        rw [← abs_of_pos (show (0 : ℝ) < 2 ^ 56 by positivity), ← abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 56 by positivity)]; congr 1; field_simp
    _ ≤ 2 ^ 56 * (η * (3 * N / 2 ^ 56)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

/-- **The crossing point.** -/
theorem four {F₁ F₂ F₃ F₄ : ℂ → ℂ → ℂ} {M₁ M₂ M₃ M₄ ε₁ ε₂ ε₃ ε₄ η₁ η₂ η₃ η₄ : ℝ} {c₁ c₂ c₃ c₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ}
    (h₁ : Cert F₁ M₁ ε₁ η₁ c₁ a₁ b₁) (h₂ : Cert F₂ M₂ ε₂ η₂ c₂ a₂ b₂) (h₃ : Cert F₃ M₃ ε₃ η₃ c₃ a₃ b₃) (h₄ : Cert F₄ M₄ ε₄ η₄ c₄ a₄ b₄)
    (p₁ : 0 ≤ η₁) (p₂ : 0 ≤ η₂) (p₃ : 0 ≤ η₃) (p₄ : 0 ≤ η₄) (A : Matrix (Fin 4) (Fin 4) ℝ) (hJA : jac a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * A = 1)
    (hAJ : A * jac a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = 1)
    (e1 : ∀ i, |A i 0| * η₁ + |A i 1| * η₂ + |A i 2| * η₃ + |A i 3| * η₄ ≤ 1 / 6)
    (e2 : ∀ i, |A i 0| * (|c₁.re| + ε₁) + |A i 1| * (|c₂.re| + ε₂) + |A i 2| * (|c₃.re| + ε₃) + |A i 3| * (|c₄.re| + ε₄) ≤ 1 / 2 ^ 57) :
    ∃ (x₁ x₂ : ℂ) (y : ℝ), ‖x₁‖ ≤ 1 / 2 ^ 55 ∧ ‖x₂‖ ≤ 1 / 2 ^ 55 ∧ |y| ≤ 1 / 2 ^ 55 ∧ x₁.im = x₂.im ∧
      (F₁ x₁ y).re = 0 ∧ (F₂ x₁ y).re = 0 ∧ (F₃ x₂ y).re = 0 ∧ (F₄ x₂ y).re = 0 := by
  set Φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun X => ![2 ^ 56 * (F₁ ((X 0 + X 1 * I) / 2 ^ 56) (X 3 / 2 ^ 56)).re, 2 ^ 56 * (F₂ ((X 0 + X 1 * I) / 2 ^ 56) (X 3 / 2 ^ 56)).re,
    2 ^ 56 * (F₃ ((X 2 + X 1 * I) / 2 ^ 56) (X 3 / 2 ^ 56)).re, 2 ^ 56 * (F₄ ((X 2 + X 1 * I) / 2 ^ 56) (X 3 / 2 ^ 56)).re] with hΦ
  have bd : ∀ {X : Fin 4 → ℝ}, ‖X‖ ≤ 1 → ∀ i, |X i| ≤ 1 := fun hX i => (norm_le_pi_norm _ i).trans hX
  have bd' : ∀ X Y : Fin 4 → ℝ, ∀ i, |X i - Y i| ≤ ‖X - Y‖ := fun X Y i => norm_le_pi_norm (X - Y) i
  have v0 : ∀ {F : ℂ → ℂ → ℂ} {M ε η : ℝ} {c a b : ℂ}, Cert F M ε η c a b →
      |2 ^ 56 * (F ((((0 : Fin 4 → ℝ) 0 : ℝ) + ((0 : Fin 4 → ℝ) 1 : ℝ) * I) / 2 ^ 56) (((0 : Fin 4 → ℝ) 3 : ℝ) / 2 ^ 56)).re| ≤ 2 ^ 56 * (|c.re| + ε) := by
    intro F M ε η c a b h
    simp only [Pi.zero_apply, ofReal_zero, zero_mul, add_zero, zero_div]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 56 by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := (abs_re_le_norm _).trans h.val
    rw [sub_re] at h1
    calc _ = |c.re + ((F 0 0).re - c.re)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  obtain ⟨X, hX, hX0⟩ := solve Φ A _ hJA hAJ ![3 * η₁, 3 * η₂, 3 * η₃, 3 * η₄] (fun X Y hX hY j => by
      have q1 := fun i => bd hX i
      have q2 := fun i => bd hY i
      have q3 := bd' X Y
      fin_cases j
      · simpa [hΦ, jac, Fin.sum_univ_four, sub_eq_add_neg, neg_mul] using lin_re h₁ p₁ (q2 0) (q2 1) (q2 3) (q1 0) (q1 1) (q1 3) (q3 0) (q3 1) (q3 3)
      · simpa [hΦ, jac, Fin.sum_univ_four, sub_eq_add_neg, neg_mul] using lin_re h₂ p₂ (q2 0) (q2 1) (q2 3) (q1 0) (q1 1) (q1 3) (q3 0) (q3 1) (q3 3)
      · simpa [hΦ, jac, Fin.sum_univ_four, sub_eq_add_neg, neg_mul, add_comm (-(a₃.im * _))] using lin_re h₃ p₃ (q2 2) (q2 1) (q2 3) (q1 2) (q1 1) (q1 3) (q3 2) (q3 1) (q3 3)
      · simpa [hΦ, jac, Fin.sum_univ_four, sub_eq_add_neg, neg_mul, add_comm (-(a₄.im * _))] using lin_re h₄ p₄ (q2 2) (q2 1) (q2 3) (q1 2) (q1 1) (q1 3) (q3 2) (q3 1) (q3 3))
    (fun i => by
      rw [Fin.sum_univ_four]
      have := e2 i
      have z1 := mul_le_mul_of_nonneg_left (v0 h₁) (abs_nonneg (A i 0))
      have z2 := mul_le_mul_of_nonneg_left (v0 h₂) (abs_nonneg (A i 1))
      have z3 := mul_le_mul_of_nonneg_left (v0 h₃) (abs_nonneg (A i 2))
      have z4 := mul_le_mul_of_nonneg_left (v0 h₄) (abs_nonneg (A i 3))
      calc _ ≤ |A i 0| * (2 ^ 56 * (|c₁.re| + ε₁)) + |A i 1| * (2 ^ 56 * (|c₂.re| + ε₂)) + |A i 2| * (2 ^ 56 * (|c₃.re| + ε₃)) + |A i 3| * (2 ^ 56 * (|c₄.re| + ε₄)) :=
            add_le_add (add_le_add (add_le_add z1 z2) z3) z4
        _ ≤ _ := by linarith)
    (fun i => by
      rw [Fin.sum_univ_four]
      have := e1 i
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith)
  have q := bd hX
  have nx : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → ‖((u + v * I) / 2 ^ 56 : ℂ)‖ ≤ 1 / 2 ^ 55 := fun {u v} hu hv => by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖(u + v * I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real]; exact (add_le_add hu hv).trans (by norm_num))
    linarith
  have im : ∀ u v : ℝ, ((u + v * I) / 2 ^ 56 : ℂ).im = v / 2 ^ 56 := fun u v => by
    rw [show ((u + v * I) / 2 ^ 56 : ℂ) = (u + v * I) * ((1 / 2 ^ 56 : ℝ) : ℂ) by push_cast; ring, im_mul_ofReal]; simp; ring
  have hy : ((X 3 / 2 ^ 56 : ℝ) : ℂ) = (X 3 : ℂ) / 2 ^ 56 := by push_cast; rfl
  have pick : ∀ {t : ℝ}, 2 ^ 56 * t = 0 → t = 0 := fun h => by simpa using h
  refine ⟨(X 0 + X 1 * I) / 2 ^ 56, (X 2 + X 1 * I) / 2 ^ 56, X 3 / 2 ^ 56, nx (q 0) (q 1), nx (q 2) (q 1), ?_, by rw [im, im], ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 56 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [q 3]
  · rw [hy]; exact pick (congrFun hX0 0)
  · rw [hy]; exact pick (congrFun hX0 1)
  · rw [hy]; exact pick (congrFun hX0 2)
  · rw [hy]; exact pick (congrFun hX0 3)

/-- **A branch with its slope.** -/
theorem branch_slope {F₁ F₂ : ℂ → ℂ → ℂ} {M₁ M₂ ε₁ ε₂ η₁ η₂ κ V : ℝ} {c₁ c₂ a₁ b₁ a₂ b₂ : ℂ} (h₁ : Cert F₁ M₁ ε₁ η₁ c₁ a₁ b₁) (h₂ : Cert F₂ M₂ ε₂ η₂ c₂ a₂ b₂)
    {x : ℂ} {y : ℝ} (hx : ‖x‖ ≤ 1 / 2 ^ 55) (hy : |y| ≤ 1 / 2 ^ 55) (z1 : (F₁ x y).re = 0) (z2 : (F₂ x y).re = 0)
    (hd : a₁.re * -a₂.im - -a₁.im * a₂.re ≠ 0)
    (hκ : (|a₁.re| + |-a₁.im|) * η₂ + (|a₂.re| + |-a₂.im|) * η₁ ≤ κ * |a₁.re * -a₂.im - -a₁.im * a₂.re|) (hκ1 : κ ≤ 1 / 2) (hκ0 : 0 ≤ κ)
    (hV : |a₁.re * b₂.re - a₂.re * b₁.re| + |-a₂.im * b₁.re - -a₁.im * b₂.re| ≤ V * |a₁.re * -a₂.im - -a₁.im * a₂.re|) :
    ∃ (ψ : ℝ → ℂ) (v : ℂ), HasDerivAt ψ v y ∧ ψ y = x ∧ (∀ᶠ t : ℝ in 𝓝 y, (F₁ (ψ t) t).re = 0 ∧ (F₂ (ψ t) t).re = 0) ∧
      |v.im + (a₁.re * b₂.re - a₂.re * b₁.re) / (a₁.re * -a₂.im - -a₁.im * a₂.re)| ≤ 2 * κ * (V + 1) := by
  have hyc : ‖(y : ℂ)‖ ≤ 1 / 2 ^ 55 := by rwa [Complex.norm_real]
  have s1 := h₁.sep.strict (hx.trans (by norm_num)) (hyc.trans (by norm_num))
  have s2 := h₂.sep.strict (hx.trans (by norm_num)) (hyc.trans (by norm_num))
  obtain ⟨d1, d1'⟩ := h₁.der x y hx hyc
  obtain ⟨d2, d2'⟩ := h₂.der x y hx hyc
  set α₁ := deriv (fun x => F₁ x y) x
  set β₁ := deriv (F₁ x) y
  set α₂ := deriv (fun x => F₂ x y) x
  set β₂ := deriv (F₂ x) y
  have hn : ∀ v : ℂ, ‖v‖ ≤ |v.re| + |v.im| := norm_le_abs_re_add_abs_im
  have lin0 : ∀ {α a : ℂ} {η : ℝ}, ‖α - a‖ ≤ η → ∀ v : ℂ, (α * v).re = 0 → |a.re * v.re + -a.im * v.im| ≤ η * (|v.re| + |v.im|) := by
    intro α a η h v hv
    have h1 : |((α - a) * v).re| ≤ η * (|v.re| + |v.im|) := (abs_re_le_norm ((α - a) * v)).trans (by rw [norm_mul]; exact mul_le_mul h (hn v) (norm_nonneg _) ((norm_nonneg _).trans h))
    rw [sub_mul, sub_re, hv, zero_sub, abs_neg] at h1
    rwa [show a.re * v.re + -a.im * v.im = (a * v).re by rw [mul_re]; ring]
  have lin1 : ∀ {α a β b : ℂ} {η : ℝ}, ‖α - a‖ ≤ η → ‖β - b‖ ≤ η → ∀ v : ℂ, (α * v + β).re = 0 → |a.re * v.re + -a.im * v.im + b.re| ≤ η * (|v.re| + |v.im| + 1) := by
    intro α a β b η h h' v hv
    have h1 : |((α - a) * v + (β - b)).re| ≤ η * (|v.re| + |v.im|) + η :=
      (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul h (hn v) (norm_nonneg _) ((norm_nonneg _).trans h)) h'))
    rw [show (α - a) * v + (β - b) = (α * v + β) - (a * v + b) by ring, sub_re, hv, zero_sub, abs_neg, add_re, mul_re] at h1
    rw [neg_mul, ← sub_eq_add_neg]; linarith
  obtain ⟨ψ, v, hψ, hx0, w1, w2, hev⟩ := branch s1 s2 z1 z2 fun v h1 h2 => by
    obtain ⟨k1, k2⟩ := two_zero (lin0 d1 v h1) (lin0 d2 v h2) (hκ.trans_lt (by have := abs_pos.2 hd; nlinarith))
    exact Complex.ext k1 k2
  exact ⟨ψ, v, hψ, hx0, hev, two_lin (lin1 d1 d1' v w1) (lin1 d2 d2' v w2) hd hκ hκ1 hκ0 hV⟩

end LevelCrossing.Bi
