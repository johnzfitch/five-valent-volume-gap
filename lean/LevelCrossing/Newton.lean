/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: from three values of each function to the exact crossing and the slopes.
-/
import LevelCrossing.Bidisc
import LevelCrossing.Solve

namespace LevelCrossing.Bi

open Complex Filter Topology

/-- What the certificate says about one function: the value `c` at the centre, the derivatives `a`, `b`, and the error `η`. -/
structure Cert (F : ℂ → ℂ → ℂ) (M ε η : ℝ) (c a b : ℂ) : Prop where
  sep : Sep F M
  val : ‖F 0 0 - c‖ ≤ ε
  lin : ∀ x x' y y' : ℂ, ‖x‖ ≤ 1 / 2 ^ 55 → ‖x'‖ ≤ 1 / 2 ^ 55 → ‖y‖ ≤ 1 / 2 ^ 55 → ‖y'‖ ≤ 1 / 2 ^ 55 →
    ‖F x' y' - F x y - (a * (x' - x) + b * (y' - y))‖ ≤ η * (‖x' - x‖ + ‖y' - y‖)
  der : ∀ x y : ℂ, ‖x‖ ≤ 1 / 2 ^ 55 → ‖y‖ ≤ 1 / 2 ^ 55 → ‖deriv (fun x => F x y) x - a‖ ≤ η ∧ ‖deriv (F x) y - b‖ ≤ η

theorem cert_of {F : ℂ → ℂ → ℂ} {M ε η τ : ℝ} {c a b cx cy : ℂ} (hF : Sep F M) (h0 : ‖F 0 0 - c‖ ≤ ε) (hx : ‖F (1 / 2 ^ 56) 0 - cx‖ ≤ ε) (hy : ‖F 0 (1 / 2 ^ 56) - cy‖ ≤ ε)
    (ha : ‖cx - c - a / 2 ^ 56‖ ≤ τ) (hb : ‖cy - c - b / 2 ^ 56‖ ≤ τ) (hη : 200 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ) ≤ η) : Cert F M ε η c a b := by
  have hM := hF.pos
  have hh : ‖(1 / 2 ^ 56 : ℂ)‖ = 1 / 2 ^ 56 := by rw [norm_div, norm_pow]; norm_num
  have key : ∀ {G : ℂ → ℂ → ℂ} {cx a : ℂ}, Sep G M → ‖G 0 0 - c‖ ≤ ε → ‖G (1 / 2 ^ 56) 0 - cx‖ ≤ ε → ‖cx - c - a / 2 ^ 56‖ ≤ τ →
      ‖deriv (fun x => G x 0) 0 - a‖ ≤ 80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ) := by
    intro G cx a hG h0 h1 h2
    have h3 := hG.lin (x₀ := 0) (y₀ := 0) (δ := 1 / 2 ^ 56) (x := 0) (x' := 1 / 2 ^ 56) (y := 0) (y' := 0) (by simp) (by simp) (by norm_num) (by simp)
      (by rw [sub_zero, hh]) (by simp) (by simp)
    rw [sub_zero, sub_zero, mul_zero, add_zero, norm_zero, add_zero, hh] at h3
    set d := deriv (fun x => G x 0) 0
    have e : d - a = 2 ^ 56 * (-(G (1 / 2 ^ 56) 0 - G 0 0 - d * (1 / 2 ^ 56)) + (G (1 / 2 ^ 56) 0 - cx) - (G 0 0 - c) + (cx - c - a / 2 ^ 56)) := by
      field_simp; ring
    rw [e, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h4 := norm_add_le (-(G (1 / 2 ^ 56) 0 - G 0 0 - d * (1 / 2 ^ 56)) + (G (1 / 2 ^ 56) 0 - cx) - (G 0 0 - c)) (cx - c - a / 2 ^ 56)
    have h5 := norm_sub_le (-(G (1 / 2 ^ 56) 0 - G 0 0 - d * (1 / 2 ^ 56)) + (G (1 / 2 ^ 56) 0 - cx)) (G 0 0 - c)
    have h6 := norm_add_le (-(G (1 / 2 ^ 56) 0 - G 0 0 - d * (1 / 2 ^ 56))) (G (1 / 2 ^ 56) 0 - cx)
    rw [norm_neg] at h6
    calc _ ≤ 2 ^ 56 * (80 * M * (1 / 2 ^ 56) * (1 / 2 ^ 56) + (2 * ε + τ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  have k1 := key hF h0 hx ha
  have k2 := key hF.swap h0 hy hb
  have der : ∀ x y : ℂ, ‖x‖ ≤ 1 / 2 ^ 55 → ‖y‖ ≤ 1 / 2 ^ 55 → ‖deriv (fun x => F x y) x - a‖ ≤ 120 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ) ∧
      ‖deriv (F x) y - b‖ ≤ 120 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ) := by
    intro x y hx hy
    have g : ∀ {G : ℂ → ℂ → ℂ} {a : ℂ}, Sep G M → ‖deriv (fun x => G x 0) 0 - a‖ ≤ 80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ) → ∀ x y : ℂ, ‖x‖ ≤ 1 / 2 ^ 55 → ‖y‖ ≤ 1 / 2 ^ 55 →
        ‖deriv (fun x => G x y) x - a‖ ≤ 120 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ) := by
      intro G a hG h x y hx hy
      have h1 := hG.var1 (x := 0) (x' := x) (y := 0) (y' := y) (by simp) (hx.trans (by norm_num)) (by simp) (hy.trans (by norm_num))
      rw [sub_zero, sub_zero] at h1
      have h2 : 40 * M * (‖x‖ + ‖y‖) ≤ 40 * M * (1 / 2 ^ 55 + 1 / 2 ^ 55) := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)
      calc _ = ‖(deriv (fun x => G x y) x - deriv (fun x => G x 0) 0) + (deriv (fun x => G x 0) 0 - a)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by
          have : 80 * M / 2 ^ 56 = 40 * M / 2 ^ 55 := by ring
          rw [this] at h
          linarith)
    exact ⟨g hF k1 x y hx hy, g hF.swap k2 y x hy hx⟩
  have hpos : 0 ≤ M / 2 ^ 55 := by positivity
  refine ⟨hF, h0, fun x x' y y' hx hx' hy hy' => ?_, fun x y hx hy => ⟨((der x y hx hy).1).trans (by linarith), ((der x y hx hy).2).trans (by linarith)⟩⟩
  have h1 := hF.lin (x₀ := 0) (y₀ := 0) (δ := 1 / 2 ^ 55) (x := x) (x' := x') (y := y) (y' := y') (by simp) (by simp) (by norm_num)
    (by simpa using hx) (by simpa using hx') (by simpa using hy) (by simpa using hy')
  set d := deriv (fun x => F x 0) 0
  set d' := deriv (F 0) 0
  have n1 : ‖(d - a) * (x' - x)‖ ≤ (80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ)) * ‖x' - x‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
  have n2 : ‖(d' - b) * (y' - y)‖ ≤ (80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ)) * ‖y' - y‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right k2 (norm_nonneg _)
  calc _ = ‖(F x' y' - F x y - (d * (x' - x) + d' * (y' - y))) + (d - a) * (x' - x) + (d' - b) * (y' - y)‖ := by congr 1; ring
    _ ≤ 80 * M * (1 / 2 ^ 55) * (‖x' - x‖ + ‖y' - y‖) + (80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ)) * ‖x' - x‖ + (80 * M / 2 ^ 56 + 2 ^ 56 * (2 * ε + τ)) * ‖y' - y‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 n1)) n2)
    _ = (120 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ)) * (‖x' - x‖ + ‖y' - y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Two real linear equations with errors. -/
theorem two_lin {p q b p' q' b' η η' κ V v0 v1 : ℝ} (h : |p * v0 + q * v1 + b| ≤ η * (|v0| + |v1| + 1)) (h' : |p' * v0 + q' * v1 + b'| ≤ η' * (|v0| + |v1| + 1))
    (hd : p * q' - q * p' ≠ 0) (hκ : (|p| + |q|) * η' + (|p'| + |q'|) * η ≤ κ * |p * q' - q * p'|) (hκ1 : κ ≤ 1 / 2) (hκ0 : 0 ≤ κ)
    (hV : |p * b' - p' * b| + |q' * b - q * b'| ≤ V * |p * q' - q * p'|) : |v1 + (p * b' - p' * b) / (p * q' - q * p')| ≤ 2 * κ * (V + 1) := by
  set d := p * q' - q * p' with hdd
  set S := |v0| + |v1| + 1 with hS
  have hd0 : 0 < |d| := abs_pos.2 hd
  have e1 : |d * v1 + (p * b' - p' * b)| ≤ (|p| * η' + |p'| * η) * S := by
    rw [show d * v1 + (p * b' - p' * b) = p * (p' * v0 + q' * v1 + b') - p' * (p * v0 + q * v1 + b) by rw [hdd]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg p), mul_le_mul_of_nonneg_left h (abs_nonneg p')]
  have e2 : |d * v0 + (q' * b - q * b')| ≤ (|q'| * η + |q| * η') * S := by
    rw [show d * v0 + (q' * b - q * b') = q' * (p * v0 + q * v1 + b) - q * (p' * v0 + q' * v1 + b') by rw [hdd]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg q), mul_le_mul_of_nonneg_left h (abs_nonneg q')]
  have hS1 : 1 ≤ S := by rw [hS]; linarith [abs_nonneg v0, abs_nonneg v1]
  have hn : 0 ≤ (|p| * η' + |p'| * η) * S := (abs_nonneg _).trans e1
  have hn' : 0 ≤ (|q'| * η + |q| * η') * S := (abs_nonneg _).trans e2
  have e3 : ((|p| * η' + |p'| * η) + (|q'| * η + |q| * η')) * S ≤ κ * |d| * S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have a1 : |d| * |v1| ≤ |d * v1 + (p * b' - p' * b)| + |p * b' - p' * b| := by
    rw [← abs_mul]
    calc _ = |(d * v1 + (p * b' - p' * b)) - (p * b' - p' * b)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have a2 : |d| * |v0| ≤ |d * v0 + (q' * b - q * b')| + |q' * b - q * b'| := by
    rw [← abs_mul]
    calc _ = |(d * v0 + (q' * b - q * b')) - (q' * b - q * b')| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have h4 : |d| * S ≤ |d| * (κ * S + V + 1) := by rw [hS]; rw [hS] at e3; nlinarith
  have h5 := le_of_mul_le_mul_left h4 hd0
  have h6 : S ≤ 2 * (V + 1) := by nlinarith
  rw [show v1 + (p * b' - p' * b) / d = (d * v1 + (p * b' - p' * b)) / d by field_simp, abs_div, div_le_iff₀ hd0]
  calc _ ≤ κ * |d| * S := by nlinarith
    _ ≤ κ * |d| * (2 * (V + 1)) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- Without a constant term only zero remains. -/
theorem two_zero {p q p' q' η η' v0 v1 : ℝ} (h : |p * v0 + q * v1| ≤ η * (|v0| + |v1|)) (h' : |p' * v0 + q' * v1| ≤ η' * (|v0| + |v1|))
    (hκ : (|p| + |q|) * η' + (|p'| + |q'|) * η < |p * q' - q * p'|) : v0 = 0 ∧ v1 = 0 := by
  set d := p * q' - q * p' with hdd
  have e1 : |d| * |v1| ≤ (|p| * η' + |p'| * η) * (|v0| + |v1|) := by
    rw [← abs_mul, show d * v1 = p * (p' * v0 + q' * v1) - p' * (p * v0 + q * v1) by rw [hdd]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg p), mul_le_mul_of_nonneg_left h (abs_nonneg p')]
  have e2 : |d| * |v0| ≤ (|q'| * η + |q| * η') * (|v0| + |v1|) := by
    rw [← abs_mul, show d * v0 = q' * (p * v0 + q * v1) - q * (p' * v0 + q' * v1) by rw [hdd]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h' (abs_nonneg q), mul_le_mul_of_nonneg_left h (abs_nonneg q')]
  have h3 : (|d| - ((|p| + |q|) * η' + (|p'| + |q'|) * η)) * (|v0| + |v1|) ≤ 0 := by nlinarith
  have h4 : |v0| + |v1| ≤ 0 := nonpos_of_mul_nonpos_right h3 (by linarith)
  constructor <;> refine abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)) <;> linarith [abs_nonneg v0, abs_nonneg v1]

end LevelCrossing.Bi
