/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the calculus of error terms `O(ρ^k L^N)` with some exponent `N`, uniform
along a filter, and of first-order expansions `1 + ρ A + O(ρ² L^N)`.
-/
import Mathlib

namespace HearingSpins.ExpSize

open Filter Topology

variable {ι : Type*} {l : Filter ι} {ρ L : ι → ℝ} {V : Type*} [NormedAddCommGroup V]

/-- `ρ = e^{-L}` with `L → ∞`. -/
structure Scale (l : Filter ι) (ρ L : ι → ℝ) : Prop where
  large : Tendsto L l atTop
  rho : ∀ᶠ i in l, ρ i = Real.exp (-L i)

/-- `x = O(ρ^k L^N)` for some `N`. -/
def Sm (l : Filter ι) (ρ L : ι → ℝ) (k : ℕ) (x : ι → V) : Prop := ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in l, ‖x i‖ ≤ C * (ρ i ^ k * L i ^ N)

theorem Scale.basic (h : Scale l ρ L) : ∀ᶠ i in l, 1 ≤ L i ∧ 0 < ρ i ∧ ρ i ≤ 1 := by
  filter_upwards [h.large.eventually_ge_atTop 1, h.rho] with i h1 h2
  rw [h2]
  exact ⟨h1, Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩

theorem Sm.of_le {W : Type*} [NormedAddCommGroup W] {k : ℕ} {x : ι → V} {y : ι → W} (h : Sm l ρ L k y) (hxy : ∀ᶠ i in l, ‖x i‖ ≤ ‖y i‖) :
    Sm l ρ L k x := by
  obtain ⟨N, C, hC, h⟩ := h
  exact ⟨N, C, hC, by filter_upwards [h, hxy] with i h1 h2 using h2.trans h1⟩

theorem Sm.congr {k : ℕ} {x y : ι → V} (h : Sm l ρ L k y) (hxy : ∀ᶠ i in l, x i = y i) : Sm l ρ L k x :=
  h.of_le (hxy.mono fun i hi => by rw [hi])

theorem Sm.const (h : Scale l ρ L) (v : V) : Sm l ρ L 0 fun _ => v := ⟨0, ‖v‖, norm_nonneg _, by simp⟩

theorem Sm.zero (k : ℕ) : Sm l ρ L k fun _ => (0 : V) := ⟨0, 0, le_rfl, by simp⟩

theorem Sm.len (h : Scale l ρ L) : Sm l ρ L 0 L := ⟨1, 1, zero_le_one, by
  filter_upwards [h.basic] with i hi
  rw [Real.norm_of_nonneg (by linarith [hi.1])]; simp⟩

theorem Sm.rho (h : Scale l ρ L) : Sm l ρ L 1 ρ := ⟨0, 1, zero_le_one, by
  filter_upwards [h.basic] with i hi
  rw [Real.norm_of_nonneg hi.2.1.le]; simp⟩

theorem Sm.rhoC (h : Scale l ρ L) : Sm l ρ L 1 fun i => (ρ i : ℂ) := (Sm.rho h).of_le (Eventually.of_forall fun i => by simp)

theorem Sm.mono (h : Scale l ρ L) {k k' : ℕ} (hk : k' ≤ k) {x : ι → V} (hx : Sm l ρ L k x) : Sm l ρ L k' x := by
  obtain ⟨N, C, hC, hx⟩ := hx
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hx, h.basic] with i h1 h2
  have h3 := h2.1
  have h4 : ρ i ^ k ≤ ρ i ^ k' := pow_le_pow_of_le_one h2.2.1.le h2.2.2 hk
  exact h1.trans (by gcongr)

theorem Sm.norm {k : ℕ} {x : ι → V} (hx : Sm l ρ L k x) : Sm l ρ L k fun i => ‖x i‖ := hx.of_le (Eventually.of_forall fun i => by simp)

theorem Sm.neg {k : ℕ} {x : ι → V} (hx : Sm l ρ L k x) : Sm l ρ L k fun i => -x i := hx.of_le (Eventually.of_forall fun i => by simp)

theorem Sm.add (h : Scale l ρ L) {k : ℕ} {x y : ι → V} (hx : Sm l ρ L k x) (hy : Sm l ρ L k y) : Sm l ρ L k fun i => x i + y i := by
  obtain ⟨N, C, hC, hx⟩ := hx
  obtain ⟨N', C', hC', hy⟩ := hy
  refine ⟨N + N', C + C', by positivity, ?_⟩
  filter_upwards [hx, hy, h.basic] with i h1 h2 h3
  have h4 : L i ^ N ≤ L i ^ (N + N') := pow_le_pow_right₀ h3.1 (by omega)
  have h5 : L i ^ N' ≤ L i ^ (N + N') := pow_le_pow_right₀ h3.1 (by omega)
  have h6 := h3.2.1
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))

theorem Sm.sub (h : Scale l ρ L) {k : ℕ} {x y : ι → V} (hx : Sm l ρ L k x) (hy : Sm l ρ L k y) : Sm l ρ L k fun i => x i - y i :=
  (hx.add h hy.neg).congr (Eventually.of_forall fun i => sub_eq_add_neg _ _)

theorem Sm.mul (h : Scale l ρ L) {𝕂 : Type*} [NormedField 𝕂] {k k' : ℕ} {x y : ι → 𝕂} (hx : Sm l ρ L k x) (hy : Sm l ρ L k' y) :
    Sm l ρ L (k + k') fun i => x i * y i := by
  obtain ⟨N, C, hC, hx⟩ := hx
  obtain ⟨N', C', hC', hy⟩ := hy
  refine ⟨N + N', C * C', by positivity, ?_⟩
  filter_upwards [hx, hy, h.basic] with i h1 h2 h3
  have h6 := h3.2.1
  have h7 := h3.1
  rw [norm_mul]
  calc _ ≤ C * (ρ i ^ k * L i ^ N) * (C' * (ρ i ^ k' * L i ^ N')) := by gcongr
    _ = _ := by ring

theorem Sm.pow (h : Scale l ρ L) {𝕂 : Type*} [NormedField 𝕂] {x : ι → 𝕂} (hx : Sm l ρ L 0 x) (n : ℕ) : Sm l ρ L 0 fun i => x i ^ n := by
  induction n with
  | zero => exact (Sm.const h (1 : 𝕂)).congr (by simp)
  | succ n ih => exact (ih.mul h hx).congr (Eventually.of_forall fun i => pow_succ _ _)

theorem Sm.small (h : Scale l ρ L) {k : ℕ} {x : ι → V} (hx : Sm l ρ L (k + 1) x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ‖x i‖ ≤ ε := by
  obtain ⟨N, C, hC, hx⟩ := hx.mono h (show 1 ≤ k + 1 by omega)
  have h1 : Tendsto (fun i => C * (L i ^ N * Real.exp (-L i))) l (𝓝 (C * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp h.large).const_mul C
  rw [mul_zero] at h1
  filter_upwards [hx, h1.eventually_le_const hε, h.rho] with i h2 h3 h4
  rw [pow_one, h4, mul_comm (Real.exp _)] at h2
  exact h2.trans h3

theorem Sm.inv_one_add (h : Scale l ρ L) {x : ι → ℂ} (hx : Sm l ρ L 1 x) : Sm l ρ L 0 fun i => (1 + x i)⁻¹ := by
  refine ⟨0, 2, by norm_num, ?_⟩
  filter_upwards [hx.small h (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi
  have h1 : 1 / 2 ≤ ‖1 + x i‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-x i)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  rw [norm_inv, pow_zero, pow_zero, mul_one, mul_one]
  exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)

/-- `x = 1 + ρ A + O(ρ² L^N)` with `A = O(L^N)`. -/
structure One (l : Filter ι) (ρ L : ι → ℝ) (x A : ι → ℂ) : Prop where
  coef : Sm l ρ L 0 A
  rest : Sm l ρ L 2 fun i => x i - (1 + ρ i * A i)

variable {x y A B : ι → ℂ}

theorem One.first (h : Scale l ρ L) (hx : One l ρ L x A) : Sm l ρ L 1 fun i => x i - 1 :=
  ((hx.rest.mono h (by norm_num : 1 ≤ 2)).add h ((Sm.rhoC h).mul h hx.coef)).congr (Eventually.of_forall fun i => by ring)

theorem One.near (h : Scale l ρ L) (hx : One l ρ L x A) : ∀ᶠ i in l, x i ≠ 0 := by
  filter_upwards [(hx.first h).small (k := 0) h (show (0 : ℝ) < 1 / 2 by norm_num)] with i hi h0
  rw [h0, zero_sub, norm_neg, norm_one] at hi
  norm_num at hi

theorem One.mul (h : Scale l ρ L) (hx : One l ρ L x A) (hy : One l ρ L y B) : One l ρ L (fun i => x i * y i) fun i => A i + B i := by
  refine ⟨hx.coef.add h hy.coef, ?_⟩
  have h1 := (hx.first h).mul h (hy.first h)
  exact ((h1.add h hx.rest).add h hy.rest).congr (Eventually.of_forall fun i => by ring)

theorem One.inv (h : Scale l ρ L) (hx : One l ρ L x A) : One l ρ L (fun i => (x i)⁻¹) fun i => -A i := by
  refine ⟨hx.coef.neg, ?_⟩
  have h1 := (Sm.inv_one_add h (hx.first h)).mul h ((hx.first h).mul h (hx.first h))
  refine (h1.sub h hx.rest).congr ?_
  filter_upwards [hx.near h] with i hi
  rw [add_sub_cancel]
  field_simp
  ring

theorem One.div (h : Scale l ρ L) (hx : One l ρ L x A) (hy : One l ρ L y B) : One l ρ L (fun i => x i / y i) fun i => A i - B i := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hx.mul h (hy.inv h)

/-- A quotient of two nearby quantities. -/
theorem One.of_quot (h : Scale l ρ L) {a u v u' v' : ι → ℂ} (hu : Sm l ρ L 2 fun i => a i * u i - u' i) (hv : Sm l ρ L 2 fun i => a i * v i - v' i)
    (hu' : One l ρ L u' A) (hv' : One l ρ L v' B) : (∀ᶠ i in l, v i ≠ 0) ∧ One l ρ L (fun i => u i / v i) fun i => A i - B i := by
  have h1 : One l ρ L (fun i => a i * u i) A := ⟨hu'.coef, (hu.add h hu'.rest).congr (Eventually.of_forall fun i => by ring)⟩
  have h2 : One l ρ L (fun i => a i * v i) B := ⟨hv'.coef, (hv.add h hv'.rest).congr (Eventually.of_forall fun i => by ring)⟩
  have h3 := h2.near h
  refine ⟨h3.mono fun i hi h0 => hi (by rw [h0, mul_zero]), (h1.div h h2).coef, (h1.div h h2).rest.congr ?_⟩
  filter_upwards [h3] with i hi
  rw [mul_div_mul_left _ _ fun h0 => hi (by rw [h0, zero_mul])]

end HearingSpins.ExpSize
