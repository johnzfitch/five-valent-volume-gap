/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the behaviour of a solution of the two first-order equations for large `t` (`CAP.md`, Section 3).
All constants depend only on `S` and `k`, not on `p`.
-/
import Mathlib

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology

structure BaseSol (S : ℕ) (k p : ℝ) (m m' : ℕ → ℝ → ℂ) : Prop where
  der : ∀ j ≤ S, ∀ t > 0, HasDerivAt (m j) (m' j t) t
  first : ∀ j i, j + 1 + i = S → ∀ t > 0, m' (j + 1) t = (Real.tanh t + I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (i + 1)) * m (j + 1) t -
      j * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * m (j - 1) t + k * (Real.sinh t)⁻¹ * m j t
  second : ∀ j i, j + (i + 1) = S → ∀ t > 0, m' j t = (Real.tanh t - I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (j + 1)) * m j t -
      i * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * m (j + 2) t + k * (Real.sinh t)⁻¹ * m (j + 1) t

/-! ### The coefficients for large `t` -/

theorem tanh_est {t : ℝ} (ht : 1 ≤ t) : 0 < Real.tanh t ∧ |Real.tanh t - 1| ≤ Real.exp (-t) ∧ |(Real.tanh t)⁻¹ - 1| ≤ Real.exp (-t) ∧
    0 < (Real.sinh t)⁻¹ ∧ (Real.sinh t)⁻¹ ≤ 4 * Real.exp (-t) := by
  have h1 : 1 ≤ Real.sinh t := ht.trans (Real.self_le_sinh_iff.2 (by linarith))
  have h2 := Real.one_le_cosh t
  have h3 : Real.cosh t - Real.sinh t = Real.exp (-t) := Real.cosh_sub_sinh t
  have he := Real.exp_pos (-t)
  have hs : 0 < Real.sinh t := by linarith
  have hc : 0 < Real.cosh t := by linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  refine ⟨by positivity, ?_, ?_, by positivity, ?_⟩
  · rw [show Real.sinh t / Real.cosh t - 1 = -(Real.exp (-t) / Real.cosh t) by rw [← h3]; field_simp; ring, abs_neg, abs_of_pos (by positivity)]
    exact div_le_self he.le h2
  · rw [show (Real.sinh t / Real.cosh t)⁻¹ - 1 = Real.exp (-t) / Real.sinh t by rw [← h3]; field_simp, abs_of_pos (by positivity)]
    exact div_le_self he.le h1
  · have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h5 : (2 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h6 : Real.exp (-t) ≤ 1 / 2 := by nlinarith
    rw [inv_le_iff_one_le_mul₀ hs, Real.sinh_eq]
    nlinarith

variable {S : ℕ} {k p : ℝ} {m m' : ℕ → ℝ → ℂ}

theorem coef_est {t : ℝ} (ht : 1 ≤ t) (n : ℕ) : ‖(Real.tanh t - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (n + 1) + n : ℂ)‖ ≤ (n + 2) * Real.exp (-t) := by
  obtain ⟨h0, h1, h2, -, -⟩ := tanh_est ht
  rw [show (Real.tanh t - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (n + 1) + n : ℂ) =
    ((Real.tanh t - 1 - ((Real.tanh t - 1) + ((Real.tanh t)⁻¹ - 1)) / 2 * (n + 1) : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith

theorem gap_est {t : ℝ} (ht : 1 ≤ t) (n : ℕ) : ‖(n * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 : ℂ)‖ ≤ n * Real.exp (-t) := by
  obtain ⟨h0, h1, h2, -, -⟩ := tanh_est ht
  rw [show (n * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 : ℂ) = ((n * (((Real.tanh t)⁻¹ - Real.tanh t) / 2) : ℝ) : ℂ) by push_cast; ring, norm_real, norm_mul,
    Real.norm_natCast, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem sinh_est {t : ℝ} (ht : 1 ≤ t) (k : ℝ) : ‖(k * (Real.sinh t)⁻¹ : ℂ)‖ ≤ 4 * |k| * Real.exp (-t) := by
  obtain ⟨-, -, -, h3, h4⟩ := tanh_est ht
  rw [show (k * (Real.sinh t)⁻¹ : ℂ) = ((k * (Real.sinh t)⁻¹ : ℝ) : ℂ) by push_cast; ring, norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h3.le]
  nlinarith [abs_nonneg k]

noncomputable def cc (S : ℕ) (k : ℝ) : ℝ := 2 * S + 2 + 4 * |k|

theorem cc_pos (S : ℕ) (k : ℝ) : 0 < cc S k := by unfold cc; positivity

/-- The equation for `j ≥ 1` up to an error `O(e^{-t})`. -/
theorem BaseSol.res_first (h : BaseSol S k p m m') {t B : ℝ} (ht : 1 ≤ t) (hB : ∀ j ≤ S, ‖m j t‖ ≤ B) {j i : ℕ} (hj : j + 1 + i = S) :
    ‖m' (j + 1) t - (I * p - i) * m (j + 1) t‖ ≤ cc S k * Real.exp (-t) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have he := Real.exp_pos (-t)
  rw [h.first j i hj t (by linarith), show (Real.tanh t + I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (i + 1) : ℂ) * m (j + 1) t -
      j * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * m (j - 1) t + k * (Real.sinh t)⁻¹ * m j t - (I * p - i) * m (j + 1) t =
      (Real.tanh t - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (i + 1) + i) * m (j + 1) t - (j * ((Real.tanh t)⁻¹ - Real.tanh t) / 2) * m (j - 1) t +
        (k * (Real.sinh t)⁻¹) * m j t by ring]
  refine (norm_add_le _ _).trans (((add_le_add_left (norm_sub_le _ _)) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul]
  have g1 := mul_le_mul (coef_est ht i) (hB (j + 1) (by omega)) (norm_nonneg _) (by positivity)
  have g2 := mul_le_mul (gap_est ht j) (hB (j - 1) (by omega)) (norm_nonneg _) (by positivity)
  have g3 := mul_le_mul (sinh_est ht k) (hB j (by omega)) (norm_nonneg _) (by positivity)
  have hS : (S : ℝ) = j + 1 + i := by exact_mod_cast hj.symm
  have g4 : (0 : ℝ) ≤ (j + i + 2) * (Real.exp (-t) * B) := by positivity
  rw [cc, hS]; nlinarith

theorem BaseSol.res_second (h : BaseSol S k p m m') {t B : ℝ} (ht : 1 ≤ t) (hB : ∀ j ≤ S, ‖m j t‖ ≤ B) {j i : ℕ} (hj : j + (i + 1) = S) :
    ‖m' j t - (-(I * p) - j) * m j t‖ ≤ cc S k * Real.exp (-t) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have he := Real.exp_pos (-t)
  rw [h.second j i hj t (by linarith), show (Real.tanh t - I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (j + 1) : ℂ) * m j t -
      i * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * m (j + 2) t + k * (Real.sinh t)⁻¹ * m (j + 1) t - (-(I * p) - j) * m j t =
      (Real.tanh t - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (j + 1) + j) * m j t - (i * ((Real.tanh t)⁻¹ - Real.tanh t) / 2) * m (j + 2) t +
        (k * (Real.sinh t)⁻¹) * m (j + 1) t by ring]
  refine (norm_add_le _ _).trans (((add_le_add_left (norm_sub_le _ _)) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul]
  have g1 := mul_le_mul (coef_est ht j) (hB j (by omega)) (norm_nonneg _) (by positivity)
  have g2 : ‖(i * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 : ℂ)‖ * ‖m (j + 2) t‖ ≤ i * Real.exp (-t) * B := by
    rcases i with _ | i
    · simp
    · exact mul_le_mul (gap_est ht _) (hB (j + 2) (by omega)) (norm_nonneg _) (by positivity)
  have g3 := mul_le_mul (sinh_est ht k) (hB (j + 1) (by omega)) (norm_nonneg _) (by positivity)
  have hS : (S : ℝ) = j + (i + 1) := by exact_mod_cast hj.symm
  have g4 : (0 : ℝ) ≤ (j + i + 2) * (Real.exp (-t) * B) := by positivity
  rw [cc, hS]; nlinarith

/-- The rate of the entry `j`. -/
noncomputable def lam (S : ℕ) (p : ℝ) (j : ℕ) : ℂ := if j = 0 then -(I * p) else I * p - ((S - j : ℕ) : ℂ)

theorem lam_re (S : ℕ) (p : ℝ) (j : ℕ) : (lam S p j).re ≤ 0 := by
  unfold lam; split_ifs <;> simp

theorem BaseSol.res (h : BaseSol S k p m m') (hS : 1 ≤ S) {t B : ℝ} (ht : 1 ≤ t) (hB : ∀ j ≤ S, ‖m j t‖ ≤ B) {j : ℕ} (hj : j ≤ S) :
    ‖m' j t - lam S p j * m j t‖ ≤ cc S k * Real.exp (-t) * B := by
  rcases j with _ | j
  · have := h.res_second ht hB (j := 0) (i := S - 1) (by omega)
    simpa [lam] using this
  · have := h.res_first ht hB (j := j) (i := S - (j + 1)) (by omega)
    simpa [lam] using this

/-! ### Boundedness -/

theorem BaseSol.bounded (h : BaseSol S k p m m') (hS : 1 ≤ S) {B : ℝ} (hB : ∀ j ≤ S, ‖m j 1‖ ≤ B) {t : ℝ} (ht : 1 ≤ t) {j : ℕ} (hj : j ≤ S) :
    ‖m j t‖ ≤ (S + 1) * Real.exp ((S + 1) * cc S k) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  set C := 2 * ((S + 1) * cc S k) with hC
  let V : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (S + 1), ‖m j t‖ ^ 2
  have hV : ∀ t > 0, HasDerivAt V (∑ j ∈ Finset.range (S + 1), 2 * inner ℝ (m j t) (m' j t)) t := fun t ht =>
    HasDerivAt.fun_sum fun j hj => (h.der j (by have := Finset.mem_range.1 hj; omega) t ht).norm_sq
  have hle : ∀ t j, j ≤ S → ‖m j t‖ ≤ √(V t) := fun t j hj => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => ‖m j t‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_range.2 (by omega)))
  have hV0 : ∀ t, 0 ≤ V t := fun t => Finset.sum_nonneg fun _ _ => by positivity
  have hd : ∀ t ≥ 1, (∑ j ∈ Finset.range (S + 1), 2 * inner ℝ (m j t) (m' j t)) ≤ C * Real.exp (-t) * V t := fun t ht => by
    have e : C * Real.exp (-t) * V t = ∑ _j ∈ Finset.range (S + 1), 2 * (cc S k * Real.exp (-t) * V t) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hC]; push_cast; ring
    rw [e]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hj' : j ≤ S := by have := Finset.mem_range.1 hj; omega
    have h1 := h.res hS ht (hle t) hj'
    have h2 : inner ℝ (m j t) (m' j t) = (lam S p j).re * ‖m j t‖ ^ 2 + inner ℝ (m j t) (m' j t - lam S p j * m j t) := by
      rw [inner_sub_right]
      have : inner ℝ (m j t) (lam S p j * m j t) = (lam S p j).re * ‖m j t‖ ^ 2 := by
        rw [Complex.inner, ← normSq_eq_norm_sq, normSq_apply]; simp; ring
      rw [this]; ring
    have h3 := real_inner_le_norm (m j t) (m' j t - lam S p j * m j t)
    have h4 : ‖m j t‖ * ‖m' j t - lam S p j * m j t‖ ≤ √(V t) * (cc S k * Real.exp (-t) * √(V t)) :=
      mul_le_mul (hle t j hj') h1 (norm_nonneg _) (Real.sqrt_nonneg _)
    have h5 := mul_nonpos_of_nonpos_of_nonneg (lam_re S p j) (sq_nonneg ‖m j t‖)
    have h6 := Real.mul_self_sqrt (hV0 t)
    rw [h2]
    calc _ ≤ √(V t) * (cc S k * Real.exp (-t) * √(V t)) := by linarith
      _ = cc S k * Real.exp (-t) * (√(V t) * √(V t)) := by ring
      _ = _ := by rw [h6]
  have hE : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (C * Real.exp (-t))) (Real.exp (C * Real.exp (-t)) * (C * -Real.exp (-t))) t := fun t => by
    have := ((hasDerivAt_neg t).exp.const_mul C).exp
    simpa using this
  have anti : AntitoneOn (fun t => V t * Real.exp (C * Real.exp (-t))) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun t ht => ((hV t (by linarith [mem_Ici.1 ht])).mul (hE t)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Ici] at ht <;> have ht' : 1 < t := ht
    · exact ((hV t (by linarith)).mul (hE t)).differentiableAt.differentiableWithinAt
    · rw [((hV t (by linarith)).fun_mul (hE t)).deriv]
      have := hd t ht'.le
      have := Real.exp_pos (C * Real.exp (-t))
      nlinarith
  have hC0 : 0 ≤ C := by have := cc_pos S k; positivity
  have h1 := anti self_mem_Ici (mem_Ici.2 ht) ht
  have h2 : V 1 ≤ (S + 1) * B ^ 2 := by
    calc V 1 ≤ ∑ _j ∈ Finset.range (S + 1), B ^ 2 := Finset.sum_le_sum fun j hj =>
          pow_le_pow_left₀ (norm_nonneg _) (hB j (by have := Finset.mem_range.1 hj; omega)) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h3 : V t ≤ V 1 * Real.exp C := by
    have e1 : 1 ≤ Real.exp (C * Real.exp (-t)) := Real.one_le_exp (by positivity)
    have e2 : Real.exp (C * Real.exp (-1)) ≤ Real.exp C := Real.exp_le_exp.2 (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by norm_num)))
    calc V t ≤ V t * Real.exp (C * Real.exp (-t)) := le_mul_of_one_le_right (hV0 t) e1
      _ ≤ V 1 * Real.exp (C * Real.exp (-1)) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (hV0 1)
  refine (hle t j hj).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  have e3 : Real.exp C = Real.exp ((S + 1) * cc S k) ^ 2 := by rw [← Real.exp_nat_mul, hC]; norm_num
  have e4 : ((S : ℝ) + 1) ≤ (S + 1) ^ 2 := by nlinarith [(S.cast_nonneg : (0 : ℝ) ≤ S)]
  calc V t ≤ (S + 1) * B ^ 2 * Real.exp C := h3.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    _ ≤ (S + 1) ^ 2 * B ^ 2 * Real.exp C := by gcongr
    _ = _ := by rw [e3]; ring

end TwoReflections.Right.Ode
