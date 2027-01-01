/-
The left end, part 37: the estimate of a solution of the wave equation at a corner in the weight that belongs to the mean on `0 < s < Y`, `Y = e^{-L}`.
-/
import PrescribedMean.LeftDuhamel

namespace PrescribedMean.LeftSharp

open MeasureTheory Set Filter Topology HalfStrip.Corner
open scoped ENNReal

variable {m : ℕ} {u : Fin m → ℝ → ℝ}

theorem bound_int (hu : Bound m u) (i j : Fin m) : Integrable fun x => u i x * u j x := by
  have hL : ∀ j, MemLp (u j) 2 := fun j => by
    rw [memLp_two_iff_integrable_sq (hu.smooth j).continuous.aestronglyMeasurable]
    by_contra h
    have := hu.orth j j
    simp only [← sq] at this
    rw [integral_undef h] at this
    simp at this
  exact (hL i).integrable_mul (hL j)

/-- The part off the bound states. -/
theorem rest_int (hu : Bound m u) {f : ℝ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f) :
    (Integrable fun x => (f x - ∑ j, (∫ z, f z * u j z) * u j x) ^ 2) ∧ ∫ x, (f x - ∑ j, (∫ z, f z * u j z) * u j x) ^ 2 = pform u f f := by
  have hc := fun j => (hu.smooth j).continuous
  have hi := bound_int hu
  have hfu : ∀ j, Integrable fun x => f x * u j x := fun j => integrable_mul_cs hf hf' (hc j)
  have hff := integrable_mul_cs hf hf' hf
  set a : Fin m → ℝ := fun j => ∫ x, f x * u j x with ha
  have e : ∀ x, (f x - ∑ j, a j * u j x) ^ 2 = f x * f x - 2 * (∑ j, a j * (f x * u j x)) + ∑ i, ∑ j, a i * a j * (u i x * u j x) := fun x => by
    have h1 : (∑ j, a j * u j x) ^ 2 = ∑ i, ∑ j, a i * a j * (u i x * u j x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : f x * ∑ j, a j * u j x = ∑ j, a j * (f x * u j x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination h1 - 2 * h2
  have i1 : Integrable fun x => ∑ j, a j * (f x * u j x) := integrable_finsetSum _ fun j _ => (hfu j).const_mul _
  have i2 : ∀ i, Integrable fun x => ∑ j, a i * a j * (u i x * u j x) := fun i => integrable_finsetSum _ fun j _ => (hi i j).const_mul _
  have i3 : Integrable fun x => ∑ i, ∑ j, a i * a j * (u i x * u j x) := integrable_finsetSum _ fun i _ => i2 i
  have i4 : Integrable fun x => f x * f x - 2 * ∑ j, a j * (f x * u j x) := hff.sub (i1.const_mul 2)
  refine ⟨(i4.add i3).congr (.of_forall fun x => (e x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall e)]
  rw [integral_add i4 i3, integral_sub hff (i1.const_mul 2), integral_const_mul,
    integral_finsetSum _ (fun j _ => (hfu j).const_mul _), integral_finsetSum _ (fun i _ => i2 i)]
  have e2 : ∀ i, ∫ x, ∑ j, a i * a j * (u i x * u j x) = a i * a i := fun i => by
    rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul _)]
    simp_rw [integral_const_mul, hu.orth]
    simp
  simp_rw [e2, integral_const_mul]
  have : pform u f f = (∫ x, f x * f x) - ∑ j, a j * a j := rfl
  rw [this]
  change (∫ x, f x * f x) - 2 * (∑ j, a j * a j) + ∑ j, a j * a j = _
  ring

theorem abs_int : Integrable fun y : ℝ => Real.exp (-(|y| / 8)) := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-(|y| / 8))) (Iic 0) :=
    (integrableOn_exp_mul_Iic (show (0 : ℝ) < 1 / 8 by norm_num) 0).congr_fun (fun y hy => by
      simp only; rw [abs_of_nonpos hy]; congr 1; ring) measurableSet_Iic
  have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(|y| / 8))) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -(1 / 8 : ℝ) < 0 by norm_num) 0).congr_fun (fun y hy => by
      simp only; rw [abs_of_pos hy]; congr 1; ring) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

noncomputable def K0 : ℝ := ∫ y : ℝ, Real.exp (-(|y| / 8))

theorem K0_nonneg : 0 ≤ K0 := integral_nonneg fun _ => (Real.exp_pos _).le

/-- The weight of the mean. -/
noncomputable def om (L y x : ℝ) : ℝ := if 2 * L < y + x then Real.exp ((y + x) / 2) / Real.cosh x ^ 2 else 0

theorem om_nonneg (L y x : ℝ) : 0 ≤ om L y x := by unfold om; split_ifs <;> positivity

theorem om_meas (L : ℝ) : Measurable (Function.uncurry (om L)) := by
  unfold om Function.uncurry
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (Measurable.div (by fun_prop) (Real.continuous_cosh.measurable.comp measurable_snd |>.pow_const 2)) measurable_const

theorem om_le {θ : ℝ} (h1 : 1 / 2 ≤ θ) (h2 : θ ≤ 3 / 2) (L y x : ℝ) : om L y x ≤ 4 * Real.exp (L + θ * (y - 2 * L)) := by
  unfold om
  split_ifs with h
  · rw [div_le_iff₀ (pow_pos (Real.cosh_pos x) 2)]
    have h3 : Real.exp |x| ≤ 2 * Real.cosh x := by
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]
    have h4 : Real.exp |x| ^ 2 ≤ 4 * Real.cosh x ^ 2 := by nlinarith [Real.exp_pos |x|, Real.cosh_pos x]
    have h5 : Real.exp ((y + x) / 2) ≤ Real.exp (L + θ * (y - 2 * L)) * Real.exp |x| ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have h6 : θ * x ≤ 2 * |x| := by
        have := le_abs_self x; have := abs_nonneg x
        nlinarith
      nlinarith
    nlinarith [Real.exp_pos (L + θ * (y - 2 * L))]
  · positivity

theorem om_two {θ : ℝ} (h1 : 5 / 8 ≤ θ) (h2 : θ ≤ 11 / 8) (L y x : ℝ) :
    om L y x * Real.exp (-θ * y) ≤ 4 * Real.exp ((1 - 2 * θ) * L) * Real.exp (-(|y - 2 * L| / 8)) := by
  have key : ∀ θ', 1 / 2 ≤ θ' → θ' ≤ 3 / 2 → (θ' - θ) * (y - 2 * L) = -(|y - 2 * L| / 8) → om L y x * Real.exp (-θ * y) ≤
      4 * Real.exp ((1 - 2 * θ) * L) * Real.exp (-(|y - 2 * L| / 8)) := fun θ' a b c => by
    refine (mul_le_mul_of_nonneg_right (om_le a b L y x) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; linear_combination c
  rcases le_total 0 (y - 2 * L) with h | h
  · exact key (θ - 1 / 8) (by linarith) (by linarith) (by rw [abs_of_nonneg h]; ring)
  · exact key (θ + 1 / 8) (by linarith) (by linarith) (by rw [abs_of_nonpos h]; ring)

/-- The parameters. -/
structure Par (L δ : ℝ) : Prop where
  L0 : 0 ≤ L
  d0 : 0 < δ
  d1 : δ ≤ 1 / 4
  dL : 2 * δ * L ≤ 1

noncomputable def ep (L : ℝ) : ℝ := Real.exp (-(3 / 4 * L))

theorem ep_pos (L : ℝ) : 0 < ep L := Real.exp_pos _

noncomputable def Wt (L δ y : ℝ) : ℝ := wt (ep L) (5 / 16) ((1 - δ) / 2) (Real.exp (-y))

theorem Wt_eq (L δ y : ℝ) : Wt L δ y = (Real.exp (-(1 - δ) * y) + ep L * Real.exp (-(5 / 8) * y))⁻¹ := by
  rw [Wt, wt, ← Real.exp_mul, ← Real.exp_mul]; congr 3 <;> ring_nf

noncomputable def Pr (L δ y : ℝ) : ℝ := Real.exp (δ * y) / δ + 8 / 3 * ep L * Real.exp (3 / 8 * y)

variable {L δ : ℝ}

theorem om_A (h : Par L δ) (y x : ℝ) : om L y x ≤ 16 * Real.exp (-L) * Wt L δ y := by
  have hp : 0 < Real.exp (-(1 - δ) * y) + ep L * Real.exp (-(5 / 8) * y) := by have := ep_pos L; positivity
  rw [Wt_eq, ← div_eq_mul_inv, le_div_iff₀ hp, mul_add]
  have h1 := om_two (θ := 1 - δ) (by linarith [h.d1]) (by linarith [h.d0]) L y x
  have h2 := om_two (θ := 5 / 8) (by norm_num) (by norm_num) L y x
  have h3 : Real.exp (-(|y - 2 * L| / 8)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by have := abs_nonneg (y - 2 * L); linarith)
  have h4 : Real.exp ((1 - 2 * (1 - δ)) * L) ≤ 3 * Real.exp (-L) := by
    rw [show (1 - 2 * (1 - δ)) * L = 2 * δ * L + -L by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (Real.exp_le_exp.2 h.dL).trans (by linarith [Real.exp_one_lt_d9])
  have h5 : ep L * Real.exp ((1 - 2 * (5 / 8)) * L) = Real.exp (-L) := by rw [ep, ← Real.exp_add]; congr 1; ring
  have a1 : om L y x * Real.exp (-(1 - δ) * y) ≤ 4 * (3 * Real.exp (-L)) * 1 :=
    h1.trans (mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity))
  have a2 : om L y x * (ep L * Real.exp (-(5 / 8) * y)) ≤ 4 * Real.exp (-L) := by
    calc _ = ep L * (om L y x * Real.exp (-(5 / 8) * y)) := by ring
      _ ≤ ep L * (4 * Real.exp ((1 - 2 * (5 / 8)) * L) * 1) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (ep_pos L).le
      _ = 4 * (ep L * Real.exp ((1 - 2 * (5 / 8)) * L)) := by ring
      _ = _ := by rw [h5]
  linarith

theorem om_B (h : Par L δ) (y x : ℝ) : om L y x * (Real.exp (-y) * Pr L δ y) ≤ 24 / δ * Real.exp (-L) * Real.exp (-(|y - 2 * L| / 8)) := by
  have h1 := om_two (θ := 1 - δ) (by linarith [h.d1]) (by linarith [h.d0]) L y x
  have h2 := om_two (θ := 5 / 8) (by norm_num) (by norm_num) L y x
  have h4 : Real.exp ((1 - 2 * (1 - δ)) * L) ≤ 3 * Real.exp (-L) := by
    rw [show (1 - 2 * (1 - δ)) * L = 2 * δ * L + -L by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (Real.exp_le_exp.2 h.dL).trans (by linarith [Real.exp_one_lt_d9])
  have h5 : ep L * Real.exp ((1 - 2 * (5 / 8)) * L) = Real.exp (-L) := by rw [ep, ← Real.exp_add]; congr 1; ring
  have hd := h.d0
  set g := Real.exp (-(|y - 2 * L| / 8)) with hg
  have hg0 : 0 < g := Real.exp_pos _
  have e1 : Real.exp (-y) * Pr L δ y = Real.exp (-(1 - δ) * y) / δ + 8 / 3 * ep L * Real.exp (-(5 / 8) * y) := by
    rw [Pr, show -(1 - δ) * y = -y + δ * y by ring, show -(5 / 8) * y = -y + 3 / 8 * y by ring, Real.exp_add, Real.exp_add]; ring
  rw [e1]
  have a1 : om L y x * (Real.exp (-(1 - δ) * y) / δ) ≤ 12 / δ * Real.exp (-L) * g := by
    calc _ = (om L y x * Real.exp (-(1 - δ) * y)) / δ := by ring
      _ ≤ (4 * (3 * Real.exp (-L)) * g) / δ := div_le_div_of_nonneg_right (h1.trans (by gcongr)) hd.le
      _ = _ := by ring
  have a2 : om L y x * (8 / 3 * ep L * Real.exp (-(5 / 8) * y)) ≤ 32 / 3 * Real.exp (-L) * g := by
    calc _ = 8 / 3 * ep L * (om L y x * Real.exp (-(5 / 8) * y)) := by ring
      _ ≤ 8 / 3 * ep L * (4 * Real.exp ((1 - 2 * (5 / 8)) * L) * g) := mul_le_mul_of_nonneg_left h2 (by have := ep_pos L; positivity)
      _ = 32 / 3 * (ep L * Real.exp ((1 - 2 * (5 / 8)) * L)) * g := by ring
      _ = _ := by rw [h5]
  have a3 : 32 / 3 * (Real.exp (-L) * g) ≤ 12 / δ * (Real.exp (-L) * g) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hd]; linarith [h.d1]
  rw [mul_add]
  calc _ ≤ 12 / δ * Real.exp (-L) * g + 32 / 3 * Real.exp (-L) * g := add_le_add a1 a2
    _ = 12 / δ * Real.exp (-L) * g + 32 / 3 * (Real.exp (-L) * g) := by ring
    _ ≤ 12 / δ * Real.exp (-L) * g + 12 / δ * (Real.exp (-L) * g) := by linarith
    _ = _ := by ring

/-- The constant. -/
noncomputable def sC (m : ℕ) (δ : ℝ) : ℝ := 3360 + 192 * m ^ 2 * K0 / δ

theorem sC_nonneg (hδ : 0 < δ) : 0 ≤ sC m δ := by have := K0_nonneg; unfold sC; positivity

/-- **The estimate in the plane.** -/
theorem wave_est (h : Par L δ) (hu : Bound m u) {c M : ℝ} {F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ}
    (hF : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) :
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (om L y x * F y x ^ 2) ≤ ENNReal.ofReal (sC m δ * Real.exp (-L) * ∫ y, Wt L δ y * ∫ x, k y x * k y x) := by
  have hd := h.d0
  obtain ⟨W', hW⟩ := isWeight_wt (ε := ep L) (γ₁ := 5 / 16) (γ₂ := (1 - δ) / 2) (ep_pos L) (by norm_num) (by linarith [h.d1])
  change IsWeight _ _ _ (Wt L δ) W' at hW
  set B := ∫ y, Wt L δ y * ∫ x, k y x * k y x with hB
  have hB0 : 0 ≤ B := integral_nonneg fun y => mul_nonneg (hW.pos y).le (integral_nonneg fun x => mul_self_nonneg _)
  obtain ⟨f1, f2, f3⟩ := LeftDuhamel.form_est hu hF hW
  have hP0 : ∀ y, 0 ≤ Pr L δ y := fun y => by have := ep_pos L; unfold Pr; positivity
  have hP : ∀ y, HasDerivAt (Pr L δ) (Real.exp y / Wt L δ y) y := fun y => by
    have a1 : HasDerivAt (fun y => Real.exp (δ * y)) (Real.exp (δ * y) * δ) y := by simpa using ((hasDerivAt_id y).const_mul δ).exp
    have a2 : HasDerivAt (fun y => Real.exp (3 / 8 * y)) (Real.exp (3 / 8 * y) * (3 / 8)) y := by simpa using ((hasDerivAt_id y).const_mul (3 / 8)).exp
    refine ((a1.div_const δ).add (a2.const_mul (8 / 3 * ep L))).congr_deriv ?_
    rw [Wt_eq, div_inv_eq_mul, mul_add, mul_left_comm (Real.exp y), ← Real.exp_add, ← Real.exp_add, show y + -(1 - δ) * y = δ * y by ring,
      show y + -(5 / 8) * y = 3 / 8 * y by ring]
    field_simp
  have hj := LeftDuhamel.comp_ptw hu hF hW (by norm_num) hP0 hP
  set a : Fin m → ℝ → ℝ := fun j y => ∫ z, F y z * u j z with ha
  set g : ℝ → ℝ := fun y => Real.exp (-(|y - 2 * L| / 8)) with hg
  have gi : Integrable g := abs_int.comp_sub_right (2 * L)
  have gv : ∫ y, g y = K0 := integral_sub_right_eq_self (fun y => Real.exp (-(|y| / 8))) (2 * L)
  set D : ℝ := 192 / δ * Real.exp (-L) * B with hD
  have hD0 : 0 ≤ D := by positivity
  have inner : ∀ y, ∫⁻ x, ENNReal.ofReal (om L y x * F y x ^ 2) ≤ ENNReal.ofReal (32 * Real.exp (-L) * (Wt L δ y * pform u (F y) (F y)) + m * (m * (D * g y))) := fun y => by
    obtain ⟨r1, r2⟩ := rest_int hu (hF.s.cont_right y) (hF.s.compact y)
    have hw := hW.pos y
    have uj : ∀ j, Integrable fun x => u j x * u j x := fun j => bound_int hu j j
    have i1 : Integrable fun x => 32 * Real.exp (-L) * Wt L δ y * (F y x - ∑ j, a j y * u j x) ^ 2 := r1.const_mul _
    have i2 : Integrable fun x => m * ∑ j : Fin m, D * g y * (u j x * u j x) := (integrable_finsetSum _ fun j _ => (uj j).const_mul _).const_mul _
    have pt : ∀ x, om L y x * F y x ^ 2 ≤ 32 * Real.exp (-L) * Wt L δ y * (F y x - ∑ j, a j y * u j x) ^ 2 + m * ∑ j : Fin m, D * g y * (u j x * u j x) := fun x => by
      set S := ∑ j, a j y * u j x with hS
      have s1 : S ^ 2 ≤ m * ∑ j, (a j y * u j x) ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun j => a j y * u j x)
      have s2 : F y x ^ 2 ≤ 2 * (F y x - S) ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (F y x - 2 * S)]
      have o0 := om_nonneg L y x
      have s3 : ∀ j, om L y x * (a j y * u j x) ^ 2 ≤ D * g y / 2 * (u j x * u j x) := fun j => by
        have t1 : a j y ^ 2 ≤ Real.exp (-y) * Pr L δ y * (4 * B) := by
          have := mul_le_mul_of_nonneg_left (hj j y) (Real.exp_pos (-y)).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_assoc] at this
          exact this
        have t2 := mul_le_mul_of_nonneg_right (om_B h y x) (by positivity : 0 ≤ 4 * B)
        calc _ = om L y x * a j y ^ 2 * (u j x * u j x) := by ring
          _ ≤ om L y x * (Real.exp (-y) * Pr L δ y * (4 * B)) * (u j x * u j x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 o0) (mul_self_nonneg _)
          _ = om L y x * (Real.exp (-y) * Pr L δ y) * (4 * B) * (u j x * u j x) := by ring
          _ ≤ 24 / δ * Real.exp (-L) * g y * (4 * B) * (u j x * u j x) := mul_le_mul_of_nonneg_right t2 (mul_self_nonneg _)
          _ = _ := by rw [hD]; ring
      calc _ ≤ om L y x * (2 * (F y x - S) ^ 2 + 2 * S ^ 2) := mul_le_mul_of_nonneg_left s2 o0
        _ = 2 * (om L y x * (F y x - S) ^ 2) + 2 * (om L y x * S ^ 2) := by ring
        _ ≤ 2 * (16 * Real.exp (-L) * Wt L δ y * (F y x - S) ^ 2) + 2 * (m * ∑ j, D * g y / 2 * (u j x * u j x)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (om_A h y x) (sq_nonneg _)) (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          refine (mul_le_mul_of_nonneg_left s1 o0).trans ?_
          rw [mul_left_comm, Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => s3 j) (Nat.cast_nonneg _)
        _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pt x)).trans ?_
    have i12 : Integrable fun x => 32 * Real.exp (-L) * Wt L δ y * (F y x - ∑ j, a j y * u j x) ^ 2 + m * ∑ j : Fin m, D * g y * (u j x * u j x) := i1.add i2
    rw [← ofReal_integral_eq_lintegral_ofReal i12 (.of_forall fun x => (mul_nonneg (om_nonneg L y x) (sq_nonneg _)).trans (pt x))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change ∫ x, (32 * Real.exp (-L) * Wt L δ y * (F y x - ∑ j, a j y * u j x) ^ 2 + m * ∑ j : Fin m, D * g y * (u j x * u j x)) = _
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (uj j).const_mul _, r2]
    simp_rw [integral_const_mul, hu.orth]
    simp; ring
  refine (lintegral_mono inner).trans ?_
  have i3 : Integrable fun y => 32 * Real.exp (-L) * (Wt L δ y * pform u (F y) (F y)) := f1.const_mul _
  have i4 : Integrable fun y => m * (m * (D * g y)) := ((gi.const_mul D).const_mul _).const_mul _
  have i34 : Integrable fun y => 32 * Real.exp (-L) * (Wt L δ y * pform u (F y) (F y)) + m * (m * (D * g y)) := i3.add i4
  rw [← ofReal_integral_eq_lintegral_ofReal i34 (.of_forall fun y => add_nonneg (mul_nonneg (by positivity) (mul_nonneg (hW.pos y).le (f2 y)))
    (by have : 0 ≤ g y := (Real.exp_pos _).le
        positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  change ∫ y, (32 * Real.exp (-L) * (Wt L δ y * pform u (F y) (F y)) + m * (m * (D * g y))) ≤ _
  rw [integral_add i3 i4, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, gv]
  have e1 : 32 * Real.exp (-L) * ∫ y, Wt L δ y * pform u (F y) (F y) ≤ 32 * Real.exp (-L) * (105 * B) := by
    refine mul_le_mul_of_nonneg_left (f3.trans (mul_le_mul_of_nonneg_right (by norm_num) hB0)) (by positivity)
  calc _ ≤ 32 * Real.exp (-L) * (105 * B) + m * (m * (D * K0)) := add_le_add e1 le_rfl
    _ = _ := by rw [hD, sC]; ring

end PrescribedMean.LeftSharp
