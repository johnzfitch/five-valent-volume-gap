/-
In the window of one label and for one eigenvalue there is only one root; and there the trace is neither `0` nor `±2`.
-/
import Separation.GroWin

namespace Separation.Win

open Complex Filter Topology PhaseRule Separation.Lab Separation.Gro

lemma exp_two_pi : Real.exp (2 * Real.pi) ≤ 2187 := by
  have h1 : 2 * Real.pi ≤ (7 : ℕ) * 1 := by push_cast; linarith [Real.pi_lt_d2]
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_nat_mul] at h2
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 7
  calc _ ≤ Real.exp 1 ^ 7 := h2
    _ ≤ 3 ^ 7 := h4
    _ = 2187 := by norm_num

section Real

variable {x₁ x₂ y₁ y₂ c R q : ℝ}

lemma geo (h1 : 0 < x₁) (h4 : 0 < y₂) (e1 : x₁ * y₁ = c) (e2 : x₂ * y₂ = c) (hR : 1 ≤ R) (w1 : |4 * x₁ - R| ≤ 1 / 4) (w2 : |4 * x₂ - R| ≤ 1 / 4) (hle : x₁ ≤ x₂) :
    x₂ ≤ 5 / 3 * x₁ ∧ y₂ ≤ y₁ ∧ y₁ ≤ 5 / 3 * y₂ ∧ y₁ - y₂ ≤ 16 / 3 * (y₁ * (x₂ - x₁)) := by
  have w1' := abs_le.1 w1
  have w2' := abs_le.1 w2
  have r0 : x₂ ≤ 5 / 3 * x₁ := by linarith [w1'.1, w1'.2, w2'.1, w2'.2]
  have a : y₂ ≤ y₁ := by
    refine le_of_mul_le_mul_left ?_ h1
    rw [e1, ← e2]; exact mul_le_mul_of_nonneg_right hle h4.le
  have b : y₁ ≤ 5 / 3 * y₂ := by
    refine le_of_mul_le_mul_left ?_ h1
    rw [e1, ← e2]; have := mul_le_mul_of_nonneg_right r0 h4.le; linarith
  refine ⟨r0, a, b, ?_⟩
  have dy : x₂ * (y₁ - y₂) = y₁ * (x₂ - x₁) := by linear_combination e1 - e2
  have := mul_le_mul_of_nonneg_right (by linarith [w2'.1] : 3 / 16 ≤ x₂) (sub_nonneg.2 a)
  linarith

lemma geo_norm (h1 : 0 < x₁) (h2 : 0 < x₂) (h3 : 0 < y₁) (h4 : 0 < y₂) (hx : x₁ ≤ x₂) (r0 : x₂ ≤ 5 / 3 * x₁) (hy : y₂ ≤ y₁) (hy' : y₁ ≤ 5 / 3 * y₂) :
    x₁ * x₁ + y₁ * y₁ ≤ 4 * (x₂ * x₂ + y₂ * y₂) ∧ x₂ * x₂ + y₂ * y₂ ≤ 4 * (x₁ * x₁ + y₁ * y₁) := by
  have a1 := mul_self_le_mul_self h1.le hx
  have a2 := mul_self_le_mul_self h3.le hy'
  have a3 := mul_self_le_mul_self h2.le r0
  have a4 := mul_self_le_mul_self h4.le hy
  have b1 := mul_self_nonneg x₁
  have b2 := mul_self_nonneg y₂
  have b3 := mul_self_nonneg x₂
  have b4 := mul_self_nonneg y₁
  constructor <;> linarith

lemma geo_sq {N : ℝ} (h1 : 0 < x₁) (h3 : 0 < y₁) (h4 : 0 < y₂) (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (hy' : y₁ ≤ 5 / 3 * y₂) (hd : y₁ - y₂ ≤ 16 / 3 * (y₁ * (x₂ - x₁))) (n1 : x₂ ≤ N) (n2 : y₂ ≤ N) :
    |x₁ ^ 2 - y₁ ^ 2 - x₂ ^ 2 + y₂ ^ 2| ≤ 26 * (x₂ - x₁) * (1 + N) ^ 2 := by
  obtain ⟨δ, rfl⟩ : ∃ δ, x₂ = x₁ + δ := ⟨x₂ - x₁, by ring⟩
  rw [add_sub_cancel_left] at hd ⊢
  have δ0 : 0 ≤ δ := by linarith
  have a1 : (y₁ + y₂) * (y₁ - y₂) ≤ 24 * δ * y₂ ^ 2 := by
    have k1 : y₁ - y₂ ≤ 9 * (y₂ * δ) := by
      have := mul_le_mul_of_nonneg_right hy' δ0
      have := mul_nonneg h4.le δ0
      linarith
    calc _ ≤ 8 / 3 * y₂ * (9 * (y₂ * δ)) := mul_le_mul (by linarith) k1 (sub_nonneg.2 hy) (by positivity)
      _ = _ := by ring
  have a2 : (x₁ + (x₁ + δ)) * δ ≤ 2 * δ * (x₁ + δ) := by nlinarith
  have a3 : y₂ ^ 2 ≤ (1 + N) ^ 2 := pow_le_pow_left₀ h4.le (by linarith) 2
  have a4 : x₁ + δ ≤ (1 + N) ^ 2 := by nlinarith
  have a5 : 0 ≤ (y₁ + y₂) * (y₁ - y₂) := mul_nonneg (by positivity) (sub_nonneg.2 hy)
  have a6 : 0 ≤ (x₁ + (x₁ + δ)) * δ := by positivity
  have a7 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 24 * δ)
  have a8 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ 2 * δ)
  rw [show x₁ ^ 2 - y₁ ^ 2 - (x₁ + δ) ^ 2 + y₂ ^ 2 = -((x₁ + (x₁ + δ)) * δ) - (y₁ + y₂) * (y₁ - y₂) by ring, abs_le]
  constructor <;> linarith

lemma geo_small {s₁ s₂ δ : ℝ} (q0 : 0 < q) (h3 : 0 < y₁) (hy' : y₁ ≤ 5 / 3 * y₂) (hs2 : 0 ≤ s₂) (g1 : s₁ * y₁ ≤ 2 * q) (g2 : s₂ * y₂ ≤ 2 * q) (h : 2 * δ ≤ s₁ + s₂) : y₁ * δ ≤ 3 * q := by
  have h2 := mul_le_mul_of_nonneg_right h h3.le
  have h3 := mul_le_mul_of_nonneg_left hy' hs2
  have e1 : 2 * δ * y₁ = 2 * (y₁ * δ) := by ring
  have e2 : (s₁ + s₂) * y₁ = s₁ * y₁ + s₂ * y₁ := by ring
  have e3 : s₂ * (5 / 3 * y₂) = 5 / 3 * (s₂ * y₂) := by ring
  rw [e1, e2] at h2
  rw [e3] at h3
  linarith

lemma geo_hyp {s H e δ : ℝ} (hs : 0 ≤ s) (δ0 : 0 ≤ δ) (e0 : 0 < e) (q0 : 0 < q) (g1 : s * y₁ ≤ 2 * q) (h : H ≤ 7 * (16 / 3 * (y₁ * δ)) * (2187 * e)) : s * H ≤ 200000 * q * δ * e := by
  have h4 := mul_le_mul_of_nonneg_left h hs
  have h5 := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ 7 * (16 / 3) * 2187 * (δ * e))
  have h6 : 0 ≤ q * (δ * e) := by positivity
  have e1 : s * (7 * (16 / 3 * (y₁ * δ)) * (2187 * e)) = s * y₁ * (7 * (16 / 3) * 2187 * (δ * e)) := by ring
  rw [e1] at h4
  have e2 : 200000 * q * δ * e = 200000 * (q * (δ * e)) := by ring
  rw [e2]; linarith

lemma low_even {a c ch e d t : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (q0 : 0 < q) (s1 : 1000000 * q ≤ a ^ 2) (hc : 1 - a ^ 2 / 100 ≤ |c|) (ch1 : 1 + 2 * a ^ 2 ≤ ch) (ch2 : e / 2 ≤ ch)
    (hd : |d| ≤ q * e) (ht : t = 2 * (c * ch) + d) : 2 < |t| := by
  have cp : 0 < ch := by linarith
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le a1
  have h7 : 0 < a ^ 2 := by positivity
  have h3 : 2 * (|c| * ch) ≤ |t| + |d| := by
    have h := congrArg abs (by linarith : 2 * (c * ch) = t - d)
    rw [abs_mul, abs_mul, abs_two, abs_of_pos cp] at h
    rw [h]; exact abs_sub _ _
  have h4 := mul_le_mul_of_nonneg_right hc cp.le
  have h5 : q * e ≤ a ^ 2 / 100 * ch := by
    have b1 := mul_le_mul_of_nonneg_left ch2 q0.le
    have b2 := mul_le_mul_of_nonneg_right s1 cp.le
    have b3 := mul_pos h7 cp
    linarith
  have h6 : (1 - a ^ 2 / 50) * (1 + 2 * a ^ 2) ≤ (1 - a ^ 2 / 50) * ch := mul_le_mul_of_nonneg_left ch1 (by linarith)
  have h8 : 1 < (1 - a ^ 2 / 50) * (1 + 2 * a ^ 2) := by
    generalize a ^ 2 = b at *
    nlinarith
  have h9 := mul_pos h7 cp
  linarith

lemma low_odd {a s sh e d t : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (e0 : 0 < e) (s1 : 1000000 * q ≤ a ^ 2) (hs : 1 / 2 ≤ |s|) (h3 : a * e / 4 ≤ sh) (hd : |d| ≤ q * e) (ht : 2 * (s * sh) = d - t) : 0 < |t| := by
  have sp : 0 < sh := lt_of_lt_of_le (by positivity) h3
  have h := congrArg abs ht
  rw [abs_mul, abs_mul, abs_two, abs_of_pos sp] at h
  have h4 := abs_sub d t
  have h5 := mul_le_mul_of_nonneg_right hs sp.le
  have h6 : q * e < a * e / 4 := by
    have : q < a / 4 := by nlinarith
    have := mul_lt_mul_of_pos_right this e0
    linarith
  linarith

end Real

/-- **Only one root**: the case `x₁ ≤ x₂`. -/
lemma uniq_le {j : ℕ} {k : ℤ} {C ρ η c : ℝ} {z₁ z₂ d₁ d₂ : ℂ} (hC : 0 < C) (hρ : 0 < ρ) (hη : 0 < η) (hs : 1000000 * (C * ρ) ≤ η) (hη1 : η ≤ 1)
    (x1 : 0 < z₁.re) (x2 : 0 < z₂.re) (y1 : 0 < z₁.im) (y2 : 0 < z₂.im) (e1 : z₁.re * z₁.im = c) (e2 : z₂.re * z₂.im = c)
    (hR : 1 ≤ 2 * k - j) (w1 : |4 * z₁.re - (2 * k - j : ℤ)| ≤ 1 / 4) (w2 : |4 * z₂.re - (2 * k - j : ℤ)| ≤ 1 / 4) (hy : η ≤ z₂.im)
    (c1 : 2 * (SS j z₁.re * HH j z₁.im) = part j d₁) (c2 : 2 * (SS j z₂.re * HH j z₂.im) = part j d₂)
    (b1 : ‖d₁‖ ≤ C * ρ / (1 + ‖z₁‖) * Real.exp (2 * Real.pi * z₁.im)) (b2 : ‖d₂‖ ≤ C * ρ / (1 + ‖z₂‖) * Real.exp (2 * Real.pi * z₂.im))
    (b3 : z₁.im ≤ z₂.im + 1 → ‖z₁‖ ≤ 2 * ‖z₂‖ → ‖z₂‖ ≤ 2 * ‖z₁‖ → ‖d₁ - d₂‖ ≤ C * ρ * ‖z₁ ^ 2 - z₂ ^ 2‖ / (1 + ‖z₂‖) ^ 2 * Real.exp (2 * Real.pi * z₂.im))
    (hle : z₁.re ≤ z₂.re) : z₁.re = z₂.re := by
  have hR' : (1 : ℝ) ≤ ((2 * k - j : ℤ) : ℝ) := by exact_mod_cast hR
  have q := mul_pos hC hρ
  have f1 := first y1 (norm_nonneg z₁) c1 b1
  have f2 := first y2 (norm_nonneg z₂) c2 b2
  have n1 : z₁.im ≤ ‖z₁‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have n2 : z₂.im ≤ ‖z₂‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have n2' : z₂.re ≤ ‖z₂‖ := (le_abs_self _).trans (abs_re_le_norm _)
  have g1 : |SS j z₁.re| * z₁.im ≤ 2 * (C * ρ) := (mul_le_mul_of_nonneg_left (min_low y1 n1) (abs_nonneg _)).trans f1
  have g2 : |SS j z₂.re| * z₂.im ≤ 2 * (C * ρ) := (mul_le_mul_of_nonneg_left (min_low y2 n2) (abs_nonneg _)).trans f2
  obtain ⟨r0, hy12, hy21, dy'⟩ := geo x1 y2 e1 e2 hR' w1 w2 hle
  have hS := SS_diff j w1 w2
  have δ0 : 0 ≤ z₂.re - z₁.re := sub_nonneg.2 hle
  rw [abs_sub_comm z₁.re, abs_of_nonneg δ0] at hS
  have yδ := geo_small q y1 hy21 (abs_nonneg _) g1 g2 (hS.trans (abs_sub _ _))
  have small : z₁.im - z₂.im ≤ 1 := by linarith
  obtain ⟨m1, m2⟩ := geo_norm x1 x2 y1 y2 hle r0 hy12 hy21
  have N1 : ‖z₁‖ ≤ 2 * ‖z₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; linarith
  have N2 : ‖z₂‖ ≤ 2 * ‖z₁‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; linarith
  have b4 := b3 (by linarith) N1 N2
  have sq1 : ‖z₁ ^ 2 - z₂ ^ 2‖ ≤ 26 * (z₂.re - z₁.re) * (1 + ‖z₂‖) ^ 2 := by
    have e : z₁ ^ 2 - z₂ ^ 2 = ((z₁.re ^ 2 - z₁.im ^ 2 - z₂.re ^ 2 + z₂.im ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re, sub_re, pow_two, pow_two, mul_re, mul_re]; ring
      · rw [ofReal_im, sub_im, pow_two, pow_two, mul_im, mul_im]; linear_combination 2 * e1 - 2 * e2
    rw [e, norm_real, Real.norm_eq_abs]
    exact geo_sq x1 y1 y2 hle hy12 hy21 dy' n2' n2
  clear b3 m1 m2 N1 N2 f1 f2 b1 b2
  generalize hδ : z₂.re - z₁.re = δ at *
  set e := Real.exp (2 * Real.pi * z₂.im) with he
  have e0 : 0 < e := Real.exp_pos _
  have t1 : ‖d₁ - d₂‖ ≤ 26 * (C * ρ) * δ * e := by
    refine b4.trans (mul_le_mul_of_nonneg_right ?_ e0.le)
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left sq1 q.le
    linarith
  -- the hyperbolic factor
  have t2 : |SS j z₁.re| * |HH j z₁.im - HH j z₂.im| ≤ 200000 * (C * ρ) * δ * e := by
    have h1 := HH_diff j y2.le hy12
    have h2 : Real.exp (2 * Real.pi * z₁.im) ≤ 2187 * e := by
      have : 2 * Real.pi * z₁.im ≤ 2 * Real.pi + 2 * Real.pi * z₂.im := by
        have := mul_le_mul_of_nonneg_left small Real.two_pi_pos.le
        linarith
      refine (Real.exp_le_exp.2 this).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right exp_two_pi e0.le
    have h3 : |HH j z₁.im - HH j z₂.im| ≤ 7 * (16 / 3 * (z₁.im * δ)) * (2187 * e) := by
      refine h1.trans (mul_le_mul (mul_le_mul (by linarith [Real.pi_lt_d2]) dy' (sub_nonneg.2 hy12) (by norm_num)) h2 (Real.exp_pos _).le (by positivity))
    exact geo_hyp (abs_nonneg _) δ0 e0 q g1 h3
  have t3 : 2 * δ * (η * e / 4) ≤ |SS j z₁.re - SS j z₂.re| * HH j z₂.im := by
    have h1 := HH_low j y2
    have h2 : η * e / 4 ≤ HH j z₂.im := by
      refine le_trans ?_ h1
      have := mul_le_mul_of_nonneg_right (le_min hη1 hy) e0.le
      linarith
    exact mul_le_mul hS h2 (by positivity) (abs_nonneg _)
  have H0 : 0 < HH j z₂.im := lt_of_lt_of_le (by have := lt_min one_pos y2; positivity) (HH_low j y2)
  have t4 : 2 * (|SS j z₁.re - SS j z₂.re| * HH j z₂.im) ≤ ‖d₁ - d₂‖ + 2 * (|SS j z₁.re| * |HH j z₁.im - HH j z₂.im|) := by
    have h1 : 2 * ((SS j z₁.re - SS j z₂.re) * HH j z₂.im) = part j (d₁ - d₂) - 2 * (SS j z₁.re * (HH j z₁.im - HH j z₂.im)) := by
      rw [part_sub, ← c1, ← c2]; ring
    have h2 := congrArg abs h1
    rw [abs_mul, abs_mul, abs_two, abs_of_pos H0] at h2
    rw [h2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul 2, abs_mul, abs_two]
    exact add_le_add (part_le _ _) le_rfl
  have fin : δ * e * η ≤ δ * e * (500000 * (C * ρ)) := by
    have h : 0 ≤ C * ρ * δ * e := by positivity
    linarith
  by_contra hne
  have δp : 0 < δ := δ0.lt_of_ne fun h => hne (by linarith)
  have := le_of_mul_le_mul_left fin (mul_pos δp e0)
  linarith

/-- **The trace is neither `0` nor `±2`.** -/
lemma trace_ne {j : ℕ} (hj : j = 0 ∨ j = 1) {C ρ η : ℝ} {z d T : ℂ} (hC : 0 < C) (hρ : 0 < ρ) (hη : 0 < η) (hs : 1000000 * (C * ρ) ≤ η ^ 2) (hη1 : η ≤ 1)
    (hy0 : 0 < z.im) (hy : η ≤ z.im) (hT : T = 2 * Complex.cos (2 * Real.pi * z) + d) (h1 : j = 1 → T.re = 0) (c1 : 2 * (SS j z.re * HH j z.im) = part j d)
    (b1 : ‖d‖ ≤ C * ρ / (1 + ‖z‖) * Real.exp (2 * Real.pi * z.im)) : T ≠ 0 ∧ T ^ 2 ≠ 4 := by
  have q := mul_pos hC hρ
  have f1 := first hy0 (norm_nonneg z) c1 b1
  set a := min 1 z.im with ha
  have a0 : 0 < a := lt_min one_pos hy0
  have a1 : a ≤ 1 := min_le_left _ _
  have ηa : η ≤ a := le_min hη1 hy
  have s1 : 1000000 * (C * ρ) ≤ a ^ 2 := hs.trans (pow_le_pow_left₀ hη.le ηa 2)
  set e := Real.exp (2 * Real.pi * z.im) with he
  have e0 : 0 < e := Real.exp_pos _
  have b2 : ‖d‖ ≤ C * ρ * e := by
    refine b1.trans (mul_le_mul_of_nonneg_right (div_le_self q.le (by linarith [norm_nonneg z])) e0.le)
  have g1 : |SS j z.re| * a ≤ 2 * (C * ρ) := by
    have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right a0.le (by linarith [norm_nonneg z] : 1 ≤ 1 + ‖z‖)) (abs_nonneg (SS j z.re))
    exact this.trans f1
  have g2 : |SS j z.re| ≤ a / 500000 := by
    refine le_of_mul_le_mul_right ?_ a0
    nlinarith
  have g3 : SS j z.re ^ 2 ≤ a ^ 2 / 100 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) g2 2
    nlinarith
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le a1
  obtain ⟨p1, p2⟩ := cos_parts z
  obtain ⟨s2, s3⟩ := sq_other z.re
  have chalf : e / 2 ≤ Real.cosh (2 * Real.pi * z.im) := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.pi * z.im))]
  have half : ∀ u : ℝ, 99 / 100 ≤ u ^ 2 → 1 / 2 ≤ |u| := fun u h => by
    by_contra! h'
    have := pow_lt_pow_left₀ h' (abs_nonneg _) two_ne_zero
    rw [sq_abs] at this; linarith
  rcases hj with rfl | rfl
  · -- the real part is large
    have lo : 2 < |T.re| := by
      refine low_even a0 a1 q s1 ?_ (cosh_low hy0) chalf ((abs_re_le_norm d).trans b2) (by rw [hT, add_re, p1])
      have h1 : |Real.cos (2 * Real.pi * z.re)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.cos (2 * Real.pi * z.re)| ^ 2 ≤ |Real.cos (2 * Real.pi * z.re)| := by nlinarith [abs_nonneg (Real.cos (2 * Real.pi * z.re))]
      rw [sq_abs] at h2; linarith
    constructor
    · rintro h
      rw [h, zero_re, abs_zero] at lo; linarith
    · intro h
      have : (T - 2) * (T + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · rw [sub_eq_zero.1 h] at lo; norm_num at lo
      · rw [eq_neg_of_add_eq_zero_left h] at lo; norm_num at lo
  · have r0 := h1 rfl
    have si : 0 < |T.im| :=
      low_odd a0 a1 e0 s1 (half (Real.sin (2 * Real.pi * z.re)) (by linarith)) (by have := HH_low 0 hy0; simpa only [HH, ite_true] using this) ((abs_im_le_norm d).trans b2) (by rw [hT, add_im, p2]; ring)
    have i0 : T.im ≠ 0 := abs_pos.1 si
    constructor
    · rintro h; rw [h] at i0; exact i0 rfl
    · intro h
      have := congrArg re h
      rw [pow_two, mul_re, r0] at this
      norm_num at this
      nlinarith [mul_self_nonneg T.im]

end Separation.Win
