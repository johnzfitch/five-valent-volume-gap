/-
"Which Ends of the Strip Are Free?" (`uniform_gap/growth/strip/ends.tex`), Lemma 3.1, the continuation: the data of the arc solutions are
triangular in the sines of the frequencies `κ + 2j`, `λ = 2 - 2κ`, and these are the frequencies of the list `ℬ` up to the sign.
-/
import FreeEnd.RightWaveArc

namespace FreeEnd.RightWave

open MeasureTheory Set intervalIntegral

/-! ### The triangular system -/

theorem arcData_zero {κ : ℝ} (h : κ ≠ 0) (t : ℝ) : arcData κ 0 t = 2 / κ * Real.sin (κ * t) := by
  simp only [arcData, Nat.cast_zero, add_zero, pow_zero, mul_one]
  rw [integral_comp_mul_left (fun x => Real.cos x) h, integral_cos, mul_neg, Real.sin_neg, smul_eq_mul]
  ring

theorem arcData_succ (κ : ℝ) (j : ℕ) (t : ℝ) :
    arcData κ (j + 1) t = 1 / 2 * arcData (κ + 2) j t + 1 / 2 * arcData κ j t - Real.cos t * arcData (κ + 1) j t := by
  have hi : ∀ a : ℝ, IntervalIntegrable (fun θ => Real.cos ((a + j) * θ) * (Real.cos θ - Real.cos t) ^ j) volume (-t) t := fun a =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [arcData]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    ← intervalIntegral.integral_sub (((hi _).const_mul _).add ((hi _).const_mul _)) ((hi _).const_mul _)]
  refine integral_congr fun θ _ => ?_
  have e1 : (κ + 2 + j) * θ = (κ + 1 + j) * θ + θ := by ring
  have e2 : (κ + j) * θ = (κ + 1 + j) * θ - θ := by ring
  have e3 : (κ + (j + 1 : ℕ)) * θ = (κ + 1 + j) * θ := by push_cast; ring
  simp only [e1, e2, e3, Real.cos_add, Real.cos_sub]
  ring

/-- The first `n` sines of the frequencies `κ + 2i`. -/
def sines (κ : ℝ) (n : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {f | ∃ i < n, f = fun t => Real.sin ((κ + 2 * i) * t)}

theorem sin_mem_sines (κ : ℝ) {i n : ℕ} (h : i < n) : (fun t => Real.sin ((κ + 2 * i) * t)) ∈ sines κ n :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem sines_mono (κ : ℝ) {m n : ℕ} (h : m ≤ n) : sines κ m ≤ sines κ n :=
  Submodule.span_mono fun _ ⟨i, hi, e⟩ => ⟨i, hi.trans_le h, e⟩

theorem sines_shift (κ : ℝ) (n : ℕ) : sines (κ + 2) n ≤ sines κ (n + 1) := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨i, hi, rfl⟩
  have e : (fun t => Real.sin ((κ + 2 + 2 * i) * t)) = fun t => Real.sin ((κ + 2 * (i + 1 : ℕ)) * t) := by
    funext t
    congr 2
    push_cast
    ring
  rw [SetLike.mem_coe, e]
  exact sin_mem_sines κ (Nat.succ_lt_succ hi)

theorem cos_mul_sin_mem (κ : ℝ) {i n : ℕ} (h : i < n) : (fun t => Real.cos t * Real.sin ((κ + 1 + 2 * i) * t)) ∈ sines κ (n + 1) := by
  have h1 := (sines κ (n + 1)).add_mem ((sines κ (n + 1)).smul_mem (1 / 2) (sin_mem_sines κ (Nat.succ_lt_succ h)))
    ((sines κ (n + 1)).smul_mem (1 / 2) (sin_mem_sines κ (h.trans n.lt_succ_self)))
  convert h1 using 1
  funext t
  have e1 : (κ + 2 * ((i + 1 : ℕ) : ℝ)) * t = (κ + 1 + 2 * i) * t + t := by push_cast; ring
  have e2 : (κ + 2 * i) * t = (κ + 1 + 2 * i) * t - t := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.succ_eq_add_one, e1, e2, Real.sin_add, Real.sin_sub]
  ring

theorem cos_mul_mem (κ : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : f ∈ sines (κ + 1) n) : (fun t => Real.cos t * f t) ∈ sines κ (n + 1) := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨i, hi, rfl⟩ := h; exact cos_mul_sin_mem κ hi
  | zero =>
    convert (sines κ (n + 1)).zero_mem using 1
    funext t
    simp
  | add f g _ _ hf hg =>
    convert (sines κ (n + 1)).add_mem hf hg using 1
    funext t
    simp [mul_add]
  | smul c f _ hf =>
    convert (sines κ (n + 1)).smul_mem c hf using 1
    funext t
    simp [mul_left_comm]

/-- The numerator of the leading coefficient. -/
noncomputable def lead : ℕ → ℝ
  | 0 => 2
  | j + 1 => lead j * (-(j + 1) / 2)

theorem lead_ne (j : ℕ) : lead j ≠ 0 := by
  induction j with
  | zero => simp [lead]
  | succ j ih =>
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    simp [lead, ih, -neg_add_rev, this]

/-- The data are `sin (κ + 2j)t` with a nonzero coefficient, up to the lower frequencies. -/
theorem arcData_lead (j : ℕ) : ∀ κ : ℝ, (∀ i : ℕ, κ + i ≠ 0) →
    (arcData κ j - (lead j / ∏ i ∈ Finset.range (j + 1), (κ + j + i)) • fun t => Real.sin ((κ + 2 * j) * t)) ∈ sines κ j := by
  induction j with
  | zero =>
    intro κ h
    have h0 : κ ≠ 0 := by simpa using h 0
    convert (sines κ 0).zero_mem using 1
    funext t
    simp [arcData_zero h0, lead]
  | succ j ih =>
    intro κ h
    have h1 := ih (κ + 1) fun i => by have := h (i + 1); push_cast at this; rwa [add_assoc, add_comm (1 : ℝ)]
    have h2 := ih (κ + 2) fun i => by have := h (i + 2); push_cast at this; rwa [add_assoc, add_comm (2 : ℝ)]
    have h0 := ih κ h
    have hs : arcData κ j ∈ sines κ (j + 1) := by
      have := (sines κ (j + 1)).add_mem (sines_mono κ j.le_succ h0) ((sines κ (j + 1)).smul_mem
        (lead j / ∏ i ∈ Finset.range (j + 1), (κ + j + i)) (sin_mem_sines κ j.lt_succ_self))
      rwa [sub_add_cancel] at this
    have h3 := (sines κ (j + 1)).add_mem ((sines κ (j + 1)).sub_mem ((sines κ (j + 1)).smul_mem (1 / 2) (sines_shift κ j h2))
      (cos_mul_mem κ j h1)) ((sines κ (j + 1)).smul_mem (1 / 2) hs)
    have h4 := (sines κ (j + 1)).smul_mem (-(1 / 2) * (lead j / ∏ i ∈ Finset.range (j + 1), (κ + 1 + j + i)))
      (sin_mem_sines κ j.lt_succ_self)
    have p2 : ∏ i ∈ Finset.range (j + 1 + 1), (κ + (j + 1 : ℕ) + i) = (∏ i ∈ Finset.range (j + 1), (κ + 2 + j + i)) * (κ + j + 1) := by
      rw [Finset.prod_range_succ']
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · push_cast; ring
    have p1 : ∏ i ∈ Finset.range (j + 1 + 1), (κ + (j + 1 : ℕ) + i) = (∏ i ∈ Finset.range (j + 1), (κ + 1 + j + i)) * (κ + 2 * j + 2) := by
      rw [Finset.prod_range_succ]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · push_cast; ring
    have n1 : κ + j + 1 ≠ 0 := by have := h (j + 1); push_cast at this; rwa [add_assoc]
    have n2 : κ + 2 * j + 2 ≠ 0 := by have := h (2 * j + 2); push_cast at this; rwa [add_assoc]
    have hc : lead (j + 1) / ∏ i ∈ Finset.range (j + 1 + 1), (κ + (j + 1 : ℕ) + i) =
        1 / 2 * (lead j / ∏ i ∈ Finset.range (j + 1), (κ + 2 + j + i)) - 1 / 2 * (lead j / ∏ i ∈ Finset.range (j + 1), (κ + 1 + j + i)) := by
      have q2 := eq_div_of_mul_eq n1 p2.symm
      have q1 := eq_div_of_mul_eq n2 p1.symm
      have n0 : ∏ i ∈ Finset.range (j + 1 + 1), (κ + (j + 1 : ℕ) + i) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => by have := h (j + 1 + i); push_cast at this ⊢; rwa [add_assoc]
      rw [q1, q2, lead]
      generalize ∏ i ∈ Finset.range (j + 1 + 1), (κ + (j + 1 : ℕ) + i) = Q at *
      field_simp
      ring
    convert (sines κ (j + 1)).add_mem h3 h4 using 1
    funext t
    have e1 : (κ + 2 * ((j + 1 : ℕ) : ℝ)) * t = (κ + 1 + 2 * j) * t + t := by push_cast; ring
    have e2 : (κ + 2 + 2 * j) * t = (κ + 1 + 2 * j) * t + t := by ring
    have e3 : (κ + 2 * j) * t = (κ + 1 + 2 * j) * t - t := by ring
    rw [hc]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, arcData_succ, e1, e2, e3, Real.sin_add, Real.sin_sub]
    ring

theorem sin_mem {κ : ℝ} (hκ : ∀ i : ℕ, κ + i ≠ 0) {lam : ℤ} (h : (lam : ℝ) = 2 - 2 * κ) {q : Prop} (hq : q → ∃ n : ℕ, κ = (n + 1 : ℕ))
    (j : ℕ) : (fun t => Real.sin ((κ + 2 * j) * t)) ∈ sol lam True q := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h1 : sines κ j ≤ sol lam True q := Submodule.span_le.2 fun f ⟨i, hi, e⟩ => e ▸ ih i hi
    have h2 := (sol lam True q).sub_mem (arcData_mem j h hq) (h1 (arcData_lead j κ hκ))
    rw [sub_sub_cancel] at h2
    refine ((sol lam True q).smul_mem_iff (div_ne_zero (lead_ne j) (Finset.prod_ne_zero_iff.2 fun i _ => ?_))).1 h2
    have := hκ (j + i)
    push_cast at this
    rwa [add_assoc]

/-! ### The frequencies of the list -/

theorem sin_mem_odd {lam : ℤ} {R : ℕ} (ho : lam % 2 = 1) (hR : rightFree lam R) (q : Prop) (hq : ¬q) :
    (fun t => Real.sin (R / 2 * t)) ∈ sol lam True q := by
  rw [rightFree, ite_eq_left ho] at hR
  obtain ⟨l, rfl, hl⟩ := hR
  have key : ∃ j : ℕ, 2 - lam + 4 * j = 2 * l + 1 ∨ 2 - lam + 4 * j = -(2 * l + 1) := by
    rcases abs_cases ((lam - 1) / 2) with h | h <;> rw [h.1] at hl
    · by_cases hp : ((l : ℤ) - (lam - 1) / 2) % 2 = 0
      · exact ⟨((l + (lam - 1) / 2) / 2).toNat, by omega⟩
      · exact ⟨(((lam - 1) / 2 - l - 1) / 2).toNat, by omega⟩
    · exact ⟨((l + (lam - 1) / 2) / 2).toNat, by omega⟩
  have hκ : ∀ i : ℕ, (2 - lam : ℝ) / 2 + i ≠ 0 := fun i hi => by
    have h1 : (2 - lam + 2 * i : ℝ) = 0 := by linarith
    have h2 : 2 - lam + 2 * i = 0 := by exact_mod_cast h1
    omega
  obtain ⟨j, hj⟩ := key
  have hm := sin_mem hκ (lam := lam) (by ring) (q := q) (fun h => absurd h hq) j
  rcases hj with hj | hj
  · have : (2 - lam + 4 * j : ℝ) = 2 * l + 1 := by exact_mod_cast hj
    refine sol_congr hm fun t _ => ?_
    congr 2
    push_cast
    linarith
  · have : (2 - lam + 4 * j : ℝ) = -(2 * l + 1) := by exact_mod_cast hj
    refine sol_congr ((sol lam True q).neg_mem hm) fun t _ => ?_
    rw [Pi.neg_apply, ← Real.sin_neg, ← neg_mul]
    congr 2
    push_cast
    linarith

theorem sin_mem_even {lam : ℤ} (he : lam % 2 = 0) (h0 : lam ≤ 0) (j : ℕ) {R : ℕ} (hR : (R : ℤ) = 2 - lam + 4 * j) (q : Prop) :
    (fun t => Real.sin (R / 2 * t)) ∈ sol lam True q := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, lam = -(2 * n) := ⟨(-lam / 2).toNat, by omega⟩
  have hn' : (lam : ℝ) = -(2 * n) := by exact_mod_cast hn
  have hR' : (R : ℝ) = 2 - lam + 4 * j := by exact_mod_cast hR
  refine sol_congr (sin_mem (κ := ((n + 1 : ℕ) : ℝ)) (fun i => by positivity) (by rw [hn']; push_cast; ring) (fun _ => ⟨n, rfl⟩) j) fun t _ => ?_
  congr 2
  rw [hR', hn']
  push_cast
  ring

theorem exists_of_sol {lam : ℤ} {p q : Prop} {d : ℝ → ℝ} (h : d ∈ sol lam p q) : ∃ A, IsRight lam A ∧ (p → ∀ U, 0 ≤ U → A (U, 0) = 0) ∧
    (q → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧ (∀ t ∈ Icc 0 Real.pi, A (0, t) = d t) ∧
    ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U) := h

set_option linter.unusedVariables false in
/-- **Lemma 3.1**, the continuation: for each frequency of `ℬ` there is a decaying solution at the right end that starts with `sin rt`. -/
theorem right_exists {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : rightFree lam R) :
    ∃ A, IsRight lam A ∧ (∀ U, 0 ≤ U → A (U, 0) = 0) ∧ (Even lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧
      (∀ t ∈ Icc 0 Real.pi, A (0, t) = Real.sin (R / 2 * t)) ∧
      ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U) := by
  have key : (fun t => Real.sin (R / 2 * t)) ∈ sol lam True (Even lam) := by
    rcases Int.emod_two_eq_zero_or_one lam with he | ho
    · have hR' := hR
      rw [rightFree, ite_eq_right (by omega)] at hR'
      obtain ⟨j, hj⟩ := hR'
      rcases le_total lam 0 with h0 | h0
      · exact sin_mem_even he h0 j (by rw [hj, abs_of_nonpos h0]; ring) _
      · have h1 := sol_reflect (sin_mem_even (lam := -lam) (by omega) (by omega) j (R := R) (by rw [hj, abs_of_nonneg h0]; ring) True)
        rw [neg_neg] at h1
        obtain ⟨A, a1, a2, a3, a4, a5⟩ := h1
        obtain ⟨r, hr⟩ : ∃ r : ℕ, R = 2 * r := ⟨R / 2, by omega⟩
        have hr' : (R : ℝ) / 2 = r := by rw [hr]; push_cast; ring
        have h2 : (fun t => Real.sin (R / 2 * (Real.pi - t))) ∈ sol lam True (Even lam) :=
          ⟨A, a1, fun _ => a2 trivial, fun _ => a3 trivial, a4, a5⟩
        refine sol_congr ((sol lam True (Even lam)).smul_mem (-(-1) ^ r) h2) fun t _ => ?_
        have e : ((-1 : ℝ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
        simp only [Pi.smul_apply, smul_eq_mul, hr', mul_sub, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        linear_combination Real.sin (r * t) * e
    · exact sin_mem_odd ho hR _ (by rw [Int.even_iff]; omega)
  obtain ⟨A, a1, a2, a3⟩ := exists_of_sol key
  exact ⟨A, a1, a2 trivial, a3⟩

/-- For odd `λ` the frequencies outside the list for `λ` are the frequencies of the list for `-λ`. -/
theorem rightFree_neg {lam : ℤ} {R : ℕ} (ho : lam % 2 = 1) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : ¬rightFree lam R) :
    rightFree (-lam) R := by
  rw [rightFree, ite_eq_left ho] at hR
  rw [rightFree, ite_eq_left (by omega)]
  push Not at hR
  have h := hR (R / 2) (by omega)
  refine ⟨R / 2, by omega, ?_⟩
  rcases abs_cases ((lam - 1) / 2) with h1 | h1 <;> rcases abs_cases ((-lam - 1) / 2) with h2 | h2 <;> rw [h1.1] at h <;> rw [h2.1] <;>
    omega

theorem cos_mem_odd {lam : ℤ} {R : ℕ} (ho : lam % 2 = 1) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : ¬rightFree lam R) :
    (fun t => Real.cos (R / 2 * t)) ∈ sol lam False True := by
  have h1 := sol_reflect (sin_mem_odd (lam := -lam) (by omega) (rightFree_neg ho hpar hR) False id)
  rw [neg_neg] at h1
  obtain ⟨l, hl⟩ : ∃ l : ℕ, R = 2 * l + 1 := ⟨R / 2, by omega⟩
  have hl' : (R : ℝ) / 2 = l + 1 / 2 := by rw [hl]; push_cast; ring
  refine sol_congr ((sol lam False True).smul_mem ((-1) ^ l) h1) fun t _ => ?_
  have e : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have e1 : (l + 1 / 2 : ℝ) * (Real.pi - t) = l * Real.pi + (Real.pi / 2 - (l + 1 / 2) * t) := by ring
  simp only [Pi.smul_apply, smul_eq_mul, hl', e1, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two_sub]
  linear_combination Real.cos ((l + 1 / 2) * t) * e

end FreeEnd.RightWave
