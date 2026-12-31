/-
The transfer relative to its limiting model satisfies the hypotheses of `TailStep`, with constants that
depend on `m` only.
-/
import SharpSlope.TailVertical
import SharpSlope.TailStep
import SharpSlope.TailModel

namespace SharpSlope

open Finset ThreeSpin

/-- `1/N`, in doubled labels. -/
noncomputable def lam (b m a r : ℕ) : ℝ :=
  (√(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + |2 * (r : ℝ) - (a + 1)|) / b

/-- `Z_i` at the step `K + 1`. -/
noncomputable def zP (b m a r K i : ℕ) : ℝ := stepP b m a (K + 1) (r + 1 - i)
noncomputable def dR (b m a r K i : ℕ) : ℝ :=
  √((1 + i / ((b : ℝ) + 2 * (K + 1))) * (1 + zP b m a r K i))
noncomputable def eR (b m a r K i : ℕ) : ℝ :=
  √((1 - (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1))) * (1 - zP b m a r K i))

/-- The coefficients relative to the model; at the start only the value at `0` matters. -/
noncomputable def om (b m a r : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | K + 1 => fun i => transfer b m a r (K + 1) i / bM K i

noncomputable def stZ (b m a r K : ℕ) : ℕ → ℝ :=
  stepZ (stepD b m a r (K + 1)) (stepE b m a r (K + 1)) (transfer b m a r K)

noncomputable def zeR (b m a r K i : ℕ) : ℝ := stZ b m a r K i / zM K i

theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) : √(x + y ^ 2) ≤ √x + |y| := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, sq_abs]
  have : 0 ≤ 2 * √x * |y| := by positivity
  linarith

section
variable {a b m r K : ℕ}

theorem zP_bounds (hab : a + 2 ≤ b) (hr : r ≤ a) (hK : K < m) (i : ℕ) :
    0 ≤ zP b m a r K i ∧ zP b m a r K i ≤ 1 := by
  obtain ⟨h1, h2⟩ := (vertical_aux (m := m) (k := K + 1) hab hK).1 (r + 1 - i) (by omega)
  exact ⟨(Real.sqrt_nonneg _).trans h1, h2⟩

theorem stepD_model (hb : 1 ≤ b) {i : ℕ} (hi : i ≤ b + 1) :
    stepD b m a r (K + 1) i = dM K i * dR b m a r K i := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold stepD dM dR
  rw [← Real.sqrt_mul (by positivity), stepA_closed hb K hi]
  congr 1
  unfold zP stepP
  field_simp; ring

theorem stepE_model (hb : 1 ≤ b) {i : ℕ} (hi : i ≤ b + 1) :
    stepE b m a r (K + 1) i = eM K i * eR b m a r K i := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold stepE eM eR
  rw [← Real.sqrt_mul (by positivity), stepA_closed hb K hi]
  congr 1
  unfold zP stepP
  field_simp; ring

/-- The bounds of the parameter `1/N`. -/
theorem lam_bounds (hab : a + 2 ≤ b) (hr : r ≤ a) (hm : 1 ≤ m) :
    0 < lam b m a r ∧ lam b m a r ≤ 2 * m + 2 ∧ 1 / (b : ℝ) ≤ lam b m a r ^ 2 := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) < b := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (r : ℝ) ≤ a := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h3 : (b : ℝ) ≤ (b + 2 * m) ^ 2 - (a + 1) ^ 2 := by
    have := mul_nonneg (by linarith : 0 ≤ (b : ℝ) + 2 * m - (a + 1) - 1)
      (by linarith : 0 ≤ (b : ℝ) + 2 * m + (a + 1))
    linarith
  have h4 := Real.sq_sqrt (hb.le.trans h3)
  have h5 : 0 < √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) := Real.sqrt_pos.2 (hb.trans_le h3)
  have h6 : √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) ≤ b + 2 * m := by
    rw [Real.sqrt_le_left (by linarith)]; linarith [sq_nonneg ((a : ℝ) + 1)]
  have h7 : |2 * (r : ℝ) - (a + 1)| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  have h8 := abs_nonneg (2 * (r : ℝ) - (a + 1))
  unfold lam
  set η := √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hb]
    have : (m : ℝ) * 1 ≤ m * b := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · rw [div_pow, div_le_div_iff₀ hb (by positivity)]
    have : η ^ 2 ≤ (η + |2 * (r : ℝ) - (a + 1)|) ^ 2 := pow_le_pow_left₀ h5.le (by linarith) 2
    have h9 : (b : ℝ) * b ≤ (η + |2 * (r : ℝ) - (a + 1)|) ^ 2 * b :=
      mul_le_mul_of_nonneg_right (by linarith) hb.le
    linarith

/-- The two-sided bound for `Z_i`. -/
theorem zP_lam (hab : a + 2 ≤ b) (hr : r ≤ a) (hK : K < m) {i : ℕ} (hi : i ≤ r + 1) :
    zP b m a r K i ≤ 4 * lam b m a r + 8 * (i + 1) * lam b m a r ^ 2 ∧
    (1 ≤ i → lam b m a r ≤ 2 * (16 * m + 14) * (m + 1) *
      (i / ((b : ℝ) + 2 * (K + 1)) + zP b m a r K i)) := by
  obtain ⟨p1, p2⟩ := profile (m := m) (k := K + 1) (j := r + 1 - i) hab (by omega) hK (by omega)
  obtain ⟨l0, -, l2⟩ := lam_bounds (m := m) hab hr (by omega)
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) < b := by linarith
  have hm' : (K : ℝ) + 1 ≤ m := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hz := (zP_bounds hab hr hK i).1
  change _ ≤ _ * (_ * zP b m a r K i) at p1
  change _ * zP b m a r K i ≤ _ at p2
  rw [Nat.cast_sub hi] at p1 p2
  have hη0 : 0 ≤ ((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2 := by
    have := mul_nonneg (by linarith : 0 ≤ (b : ℝ) + 2 * m - (a + 1))
      (by linarith : 0 ≤ (b : ℝ) + 2 * m + (a + 1))
    linarith
  have hbl : lam b m a r * b = √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + |2 * (r : ℝ) - (a + 1)| :=
    div_mul_cancel₀ _ hb.ne'
  set z := zP b m a r K i
  set l := lam b m a r
  have hs0 : (0 : ℝ) < b + 2 * (K + 1) := by linarith
  push_cast at p1 p2
  set y : ℝ := 2 * (r + 1 - i) - (a + 1) with hy
  obtain ⟨q1, q2⟩ := le_sqrt_add (y := y) hη0
  change _ ≤ profD ((b : ℝ) + 2 * m) (a + 1) (r + 1 - i) at q1
  change _ ≤ profD ((b : ℝ) + 2 * m) (a + 1) (r + 1 - i) at q2
  have q3 : profD ((b : ℝ) + 2 * m) (a + 1) (r + 1 - i) ≤
      √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + |y| := by
    exact sqrt_add_le hη0
  set P := profD ((b : ℝ) + 2 * m) (a + 1) (r + 1 - i)
  set η := √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2)
  constructor
  · have t : |y| ≤ |2 * (r : ℝ) - (a + 1)| + 2 * (i + 1) := by
      rw [show y = (2 * (r : ℝ) - (a + 1)) + 2 * (1 - i) by rw [hy]; ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]; constructor <;> linarith
    have h1 : z * b ≤ 4 * (l * b) + 8 * (i + 1) := by
      have : z * b ≤ (b + 2 * (K + 1)) * z := by nlinarith
      linarith
    have h3 : z ≤ 4 * l + 8 * (i + 1) * (1 / b) := by
      rw [show 4 * l + 8 * (i + 1) * (1 / b) = (4 * (l * b) + 8 * (i + 1)) / b by field_simp]
      rwa [le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 8 * (i + 1))
    linarith
  · intro hi1
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have t : |2 * (r : ℝ) - (a + 1)| ≤ |y| + 2 * i := by
      rw [show (2 * (r : ℝ) - (a + 1)) = y + 2 * (i - 1) by rw [hy]; ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]; constructor <;> linarith
    set w := i / ((b : ℝ) + 2 * (K + 1)) + z with hw
    have hw0 : 0 ≤ w := by positivity
    have e1 : ((b : ℝ) + 2 * (K + 1)) * w = i + (b + 2 * (K + 1)) * z := by rw [hw]; field_simp
    have e2 : l * b ≤ 2 * (16 * m + 14) * ((b + 2 * (K + 1)) * w) := by
      rw [e1]
      have : (0 : ℝ) ≤ m * i := by positivity
      linarith
    have e3 : (b : ℝ) + 2 * (K + 1) ≤ (m + 1) * b := by
      have : (m : ℝ) * 2 ≤ m * b := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have e4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 hw0)
      (by positivity : (0 : ℝ) ≤ 2 * (16 * m + 14))
    refine le_of_mul_le_mul_right ?_ hb
    linarith

/-- The rate of decay and the size of the perturbation. -/
noncomputable def cR (m : ℕ) : ℝ := 1 / (4 * (16 * m + 14) * (m + 1))

theorem cR_pos (m : ℕ) : 0 < cR m := by unfold cR; positivity

theorem om_old (i : ℕ) (hi : 1 ≤ i ∨ 1 ≤ K) :
    (i + K) * transfer b m a r K i = K * om b m a r K i * (dM K i * zM K i) := by
  cases K with
  | zero =>
    have : i ≠ 0 := by omega
    simp [transfer, this]
  | succ K =>
    have h := model_old K i
    have h0 := (bM_pos K i).ne'
    simp only [om]
    field_simp
    push_cast
    linear_combination (transfer b m a r (K + 1) i) * h

/-- **One transfer relative to the model.** -/
theorem relStep (hab : a + 2 ≤ b) (hr : r ≤ a) (hK : K < m) :
    RelStep K r (lam b m a r) (cR m) (2 * m + 10) (dR b m a r K) (eR b m a r K) (om b m a r K)
      (zeR b m a r K) (om b m a r (K + 1)) := by
  obtain ⟨l0, -, l2⟩ := lam_bounds (m := m) hab hr (by omega)
  have hb1 : 1 ≤ b := by omega
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) < b := by linarith
  have hr' : (r : ℝ) ≤ a := by exact_mod_cast hr
  have hm' : (K : ℝ) + 1 ≤ m := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hs0 : (0 : ℝ) < b + 2 * (K + 1) := by linarith
  have hz := zP_bounds (m := m) hab hr hK
  have hx : ∀ i ≤ r + 1, (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1)) ≤ 1 := fun i hi => by
    rw [div_le_one hs0]
    have : (i : ℝ) ≤ r + 1 := by exact_mod_cast hi
    linarith
  have hx' : ∀ i : ℕ, (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1)) ≤ 2 * m * (i + 1) * lam b m a r ^ 2 :=
    fun i => by
      have h1 : (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1)) ≤ 2 * m * (i + 1) * (1 / b) := by
        rw [mul_one_div]
        refine div_le_div₀ (by positivity) ?_ hb (by linarith)
        have h3 : (0 : ℝ) ≤ i * (2 * m - 1) := mul_nonneg (by positivity) (by linarith)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left l2 (by positivity))
  have hd1 : ∀ i, 1 ≤ dR b m a r K i := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    have := (hz i).1
    have : 0 ≤ i / ((b : ℝ) + 2 * (K + 1)) := by positivity
    nlinarith
  have hdsq : ∀ i, dR b m a r K i ^ 2 = (1 + i / ((b : ℝ) + 2 * (K + 1))) * (1 + zP b m a r K i) :=
    fun i => Real.sq_sqrt (mul_nonneg (by positivity) (by linarith [(hz i).1]))
  have hesq : ∀ i ≤ r + 1, eR b m a r K i ^ 2 =
      (1 - (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1))) * (1 - zP b m a r K i) := fun i hi =>
    Real.sq_sqrt (mul_nonneg (sub_nonneg.2 (hx i hi)) (sub_nonneg.2 (hz i).2))
  have he0 : ∀ i, 0 ≤ eR b m a r K i := fun i => Real.sqrt_nonneg _
  have he1 : ∀ i ≤ r + 1, eR b m a r K i ≤ 1 := fun i hi => by
    refine Real.sqrt_le_one.2 ?_
    have a1 := (hz i).1
    have a2 := (hz i).2
    have a3 : 0 ≤ (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1)) := by positivity
    nlinarith [mul_nonneg a3 (sub_nonneg.2 a2)]
  have hlast : eR b m a r K (r + 1) = 0 := by
    have : zP b m a r K (r + 1) = 1 := by
      unfold zP stepP; rw [Nat.sub_self, stepB_zero hb1]; norm_num
    unfold eR; rw [this, sub_self, mul_zero, Real.sqrt_zero]
  have hD0 : ∀ i, stepD b m a r (K + 1) i ≠ 0 := fun i => (stepD_pos hb1 (by omega) hK r i).ne'
  have hzi : ∀ i, stZ b m a r K i = zM K i * zeR b m a r K i := fun i =>
    (mul_div_cancel₀ _ (zM_pos K i).ne').symm
  have hzs : ∀ i < r, (i + 1 + K) * (dR b m a r K (i + 1) * zeR b m a r K (i + 1)) =
      K * om b m a r K (i + 1) + (i + 1) * (eR b m a r K (i + 1) * zeR b m a r K i) := fun i hi => by
    have h := stepZ_eq (E := stepE b m a r (K + 1)) (o := transfer b m a r K) hD0 i
    change _ = _ * stZ b m a r K (i + 1) - _ * stZ b m a r K i at h
    rw [hzi, hzi, stepD_model hb1 (by omega), stepE_model hb1 (by omega)] at h
    have o := om_old (a := a) (b := b) (m := m) (r := r) (K := K) (i + 1) (Or.inl (by omega))
    have e := model_ez K i
    have q : 0 < dM K (i + 1) * zM K (i + 1) := mul_pos (dM_pos _ _) (zM_pos _ _)
    refine mul_left_cancel₀ q.ne' ?_
    rw [h] at o
    push_cast at o
    linear_combination o + eR b m a r K (i + 1) * zeR b m a r K i * e
  refine ⟨l0.le, fun i _ => hd1 i, fun i _ => he0 i, he1, hlast, fun i hi => ?_, fun i hi => ?_,
    fun i hi hi1 => ?_, ?_, hzs, fun i hi => ?_⟩
  · have a1 := (zP_lam hab hr hK hi).1
    have a2 := hdsq i
    have a3 := (hz i).2
    have a4 : (i : ℝ) / (b + 2 * (K + 1)) ≤ (i + 2 * K + 1) / (b + 2 * (K + 1)) :=
      div_le_div_of_nonneg_right (by linarith) hs0.le
    have a5 := a4.trans (hx' i)
    have a6 : 0 ≤ i / ((b : ℝ) + 2 * (K + 1)) := by positivity
    have a7 := hd1 i
    have a8 : dR b m a r K i ≤ dR b m a r K i ^ 2 := by nlinarith
    have a9 := mul_le_mul_of_nonneg_left a3 a6
    have b1 : 0 ≤ (2 * (m : ℝ) + 6) * lam b m a r := by positivity
    have b0 : (i : ℝ) / (b + 2 * (K + 1)) ≤ (i + 1) * lam b m a r ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left l2 (by positivity))
      rw [mul_one_div]
      exact div_le_div₀ (by positivity) (by linarith) hb (by linarith)
    have b2 : 0 ≤ (m : ℝ) * ((i + 1) * lam b m a r ^ 2) := by positivity
    linarith
  · have a1 := (zP_lam hab hr hK hi).1
    have a2 := hesq i hi
    have a5 := hx' i
    have a7 := he1 i hi
    have a8 : eR b m a r K i ^ 2 ≤ eR b m a r K i := by nlinarith [he0 i]
    have a9 : 0 ≤ (i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1)) * zP b m a r K i :=
      mul_nonneg (by positivity) (hz i).1
    have b1 : 0 ≤ (2 * (m : ℝ) + 6) * lam b m a r := by positivity
    have b2 : 0 ≤ (i + 1) * lam b m a r ^ 2 := by positivity
    linarith
  · have a1 := (zP_lam hab hr hK (by omega : i ≤ r + 1)).2 hi1
    have e : Real.exp (-(cR m * lam b m a r)) = √(Real.exp (-(2 * (cR m * lam b m a r)))) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have b1 := Real.add_one_le_exp (-((i + 2 * K + 1) / ((b : ℝ) + 2 * (K + 1))))
    have b2 := Real.add_one_le_exp (-zP b m a r K i)
    rw [add_comm, ← sub_eq_add_neg] at b1 b2
    refine (mul_le_mul b1 b2 (sub_nonneg.2 (hz i).2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have a4 : (i : ℝ) / (b + 2 * (K + 1)) ≤ (i + 2 * K + 1) / (b + 2 * (K + 1)) :=
      div_le_div_of_nonneg_right (by linarith) hs0.le
    have a5 : 2 * (cR m * lam b m a r) ≤ i / ((b : ℝ) + 2 * (K + 1)) + zP b m a r K i := by
      have : 2 * (cR m * lam b m a r) = lam b m a r / (2 * (16 * m + 14) * (m + 1)) := by
        unfold cR; field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    linarith
  · have h := stepZ_eq_zero (E := stepE b m a r (K + 1)) (o := transfer b m a r K) hD0
    change _ = _ * stZ b m a r K 0 at h
    rw [hzi, stepD_model hb1 (by omega)] at h
    cases K with
    | zero =>
      have := zM_zero
      simp only [transfer, ite_true, om] at h ⊢
      linear_combination (-(dR b m a r 0 0 * zeR b m a r 0 0)) * this - h
    | succ K =>
      have q : 0 < dM (K + 1) 0 * zM (K + 1) 0 := mul_pos (dM_pos _ _) (zM_pos _ _)
      have o := om_old (a := a) (b := b) (m := m) (r := r) (K := K + 1) 0 (Or.inr (by omega))
      have hk : (0 : ℝ) < (K + 1 : ℕ) := by positivity
      refine mul_left_cancel₀ (mul_pos hk q).ne' ?_
      rw [h] at o
      push_cast at o ⊢
      linear_combination o
  · have p0 : 0 < dM K (i + 1) * zM K i := mul_pos (dM_pos _ _) (zM_pos _ _)
    have n0 := model_new K i
    have n1 := model_new' K i
    have t := transfer_succ b m a r K hi
    change _ = _ * stZ b m a r K i - (if i + 1 ≤ r then _ * stZ b m a r K (i + 1) else 0) at t
    have hω : transfer b m a r (K + 1) i = bM K i * om b m a r (K + 1) i := by
      simp only [om]; exact (mul_div_cancel₀ _ (bM_pos K i).ne').symm
    have hd := hd1 (i + 1)
    have hd' : dR b m a r K (i + 1) ≠ 0 := by linarith
    rw [hω, hzi, stepD_model hb1 (by omega)] at t
    rcases hi.eq_or_lt with rfl | hi'
    · rw [ite_eq_right (by omega : ¬ i + 1 ≤ i)] at t
      rw [hlast]
      refine mul_left_cancel₀ p0.ne' ?_
      simp only [zero_div, zero_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      linear_combination (i + 2 * K + 2) * t - om b m a i (K + 1) i * n0
    · rw [ite_eq_left (by omega : i + 1 ≤ r), hzi, stepE_model hb1 (by omega)] at t
      have s := hzs i hi'
      have s' : (i + K + 1) * zeR b m a r K (i + 1) = (K * om b m a r K (i + 1) +
          (i + 1) * (eR b m a r K (i + 1) * zeR b m a r K i)) / dR b m a r K (i + 1) := by
        rw [eq_div_iff hd', ← s]; ring
      have u : (K + 1) * om b m a r (K + 1) i = (i + 2 * K + 2) * (dR b m a r K (i + 1) *
          zeR b m a r K i) - eR b m a r K (i + 1) * ((i + K + 1) * zeR b m a r K (i + 1)) := by
        refine mul_left_cancel₀ p0.ne' ?_
        linear_combination (i + 2 * K + 2) * t - om b m a r (K + 1) i * n0 -
          eR b m a r K (i + 1) * zeR b m a r K (i + 1) * n1
      rw [u, s']
      field_simp; ring

end

end SharpSlope
