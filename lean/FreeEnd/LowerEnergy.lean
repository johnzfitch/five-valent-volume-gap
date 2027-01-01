/-
The lower bound of `form_limit`, part 5: the slices of `F_t` are bounded on `0 ≤ s ≤ L + 4`, uniformly for all test functions with
`‖F‖² ≤ L` and `‖ℒ F‖² ≤ X² / L`. By Gronwall's inequality the norms of the slices of `F` are comparable on `1 ≤ s ≤ L + 4`, and their mean square
is bounded. So the mass on `1 < s < 2` is bounded, and `left_estimate` applies; no compactness is needed.
-/
import FreeEnd.LowerPot
import FreeEnd.Parts

namespace FreeEnd.Lower.Energy

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot

/-- A test function with the bounds of the trial spaces, normalized to `‖F‖² ≤ L`. -/
structure Good (m dn : ℕ) (lam : ℤ) (X c : ℝ) (F : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < c
  small : c < Real.exp (-1)
  core : IsCore (Even dn) F
  mass : ∫ p in strip, F p ^ 2 ≤ len c
  img : ∫ p in strip, stripL m (dn / 2) lam c F p ^ 2 ≤ X ^ 2 / len c

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

theorem Good.len_pos (h : Good m dn lam X c F) : 1 < len c := one_lt_len h.pos h.small

theorem Good.two (h : Good m dn lam X c F) : ContDiff ℝ 2 F := core_two h.core

theorem Good.P_eq (h : Good m dn lam X c F) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : P F (s, t) = F (s, t) :=
  Calc.P_eq h.two (h.core.2.2.2.2.1 s hs) t

theorem Good.int_F (h : Good m dn lam X c F) : IntegrableOn (fun p => F p ^ 2) strip := (core_memLp h.core).integrable_sq

theorem Good.int_g (h : Good m dn lam X c F) : IntegrableOn (fun p => stripL m (dn / 2) lam c F p ^ 2) strip :=
  (stripL_memLp h.core _ _ _ _).integrable_sq

theorem Good.y_le (h : Good m dn lam X c F) {s : ℝ} (hs : s ≤ len c + 4) : c ^ 2 * Real.exp s ≤ Real.exp 4 := by
  rw [sq_mul_exp h.pos]; exact Real.exp_le_exp.2 (by linarith)

/-- The squared norm of the slice of the image. -/
noncomputable def G (m dn : ℕ) (lam : ℤ) (c : ℝ) (F : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, stripL m (dn / 2) lam c F (s, t) ^ 2

theorem G_nonneg (s : ℝ) : 0 ≤ G m dn lam c F s := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

theorem Good.int_G (h : Good m dn lam X c F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (G m dn lam c F) (Icc a b) ∧ ∫ s in a..b, G m dn lam c F s ≤ X ^ 2 / len c := by
  refine ⟨(slice h.int_g fun x hx => ha.trans_le hx.1).1, ?_⟩
  rw [intervalIntegral.integral_of_le hab, show ∫ s in Ioc a b, G m dn lam c F s = _ from (slice h.int_g fun x hx => ha.trans hx.1).2.symm]
  refine (setIntegral_mono_set h.int_g (.of_forall fun _ => sq_nonneg _) ?_).trans h.img
  exact (prod_mono (fun x hx => ha.trans hx.1) subset_rfl : _ ⊆ strip).eventuallyLE

theorem Good.int_q (h : Good m dn lam X c F) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, q F s = ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, F p ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, (slice h.int_F fun x hx => ha.trans_lt hx.1).2]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact intervalIntegral.integral_congr fun t _ => by simp only [h.P_eq (ha.trans_lt hs.1).le]

theorem continuous_q (hF : ContDiff ℝ 2 F) : Continuous (q F) := continuous_iff_continuousAt.2 fun s => (hasDerivAt_q hF s).continuousAt

theorem continuous_z (hF : ContDiff ℝ 2 F) : Continuous (z F) := continuous_iff_continuousAt.2 fun s => (hasDerivAt_z hF s).continuousAt

/-- The rate in Gronwall's inequality. -/
noncomputable def k (B c s : ℝ) : ℝ := 1 / len c + 6 * (B * (Real.exp (-s) + c ^ 2 * Real.exp s))

noncomputable def K (B c s : ℝ) : ℝ := 1 / len c * s + 6 * (B * (-Real.exp (-s) + c ^ 2 * Real.exp s))

theorem hasDerivAt_K (B c s : ℝ) : HasDerivAt (K B c) (k B c s) s := by
  have h1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-s) * -1) s := (hasDerivAt_neg s).exp
  have h2 := ((hasDerivAt_id s).const_mul (1 / len c)).add (((h1.neg.add ((Real.hasDerivAt_exp s).const_mul (c ^ 2))).const_mul B).const_mul 6)
  exact h2.congr_deriv (show _ = k B c s by unfold k; ring)

/-- The constant of Gronwall's inequality on `1 ≤ s ≤ L + 4`. -/
noncomputable def eK (B : ℝ) : ℝ := Real.exp (5 + 6 * (B * (1 + Real.exp 4)))

/-- Both inequalities on `1 ≤ s ≤ L + 4`. -/
theorem Good.gron (h : Good m dn lam X c F) {w w' : ℝ → ℝ} (h0 : ∀ s, 0 ≤ w s) (hw : ∀ s, HasDerivAt w (w' s) s)
    (hd : ∀ s ∈ Ioo 1 (len c + 4), |w' s| ≤ (1 / len c + 6 * (cP m (dn / 2) lam * (Real.exp (-s) + c ^ 2 * Real.exp s))) * w s +
      3 / (1 / len c) * G m dn lam c F s) {s t : ℝ} (hs : s ∈ Icc 1 (len c + 4)) (ht : t ∈ Icc 1 (len c + 4)) :
    w s ≤ eK (cP m (dn / 2) lam) * (w t + 3 * X ^ 2) := by
  have hL := h.len_pos
  have hB := cP_nonneg m (dn / 2) lam
  obtain ⟨i1, i2⟩ := h.int_G one_pos (show (1 : ℝ) ≤ len c + 4 by linarith)
  have h1 := gron_two (g := fun s => 3 / (1 / len c) * G m dn lam c F s) (K := K (cP m (dn / 2) lam) c) (k := k (cP m (dn / 2) lam) c)
    h0 hw (hasDerivAt_K _ _) (fun s => by unfold k; positivity) (fun s => mul_nonneg (by positivity) (G_nonneg s)) (i1.const_mul _) hd hs ht
  refine h1.trans (mul_le_mul (Real.exp_le_exp.2 ?_) (add_le_add le_rfl ?_) (add_nonneg (h0 t) ?_) (Real.exp_pos _).le)
  · have e1 : c ^ 2 * Real.exp (len c + 4) = Real.exp 4 := by rw [sq_mul_exp h.pos]; congr 1; ring
    have e2 : 1 / len c * (len c + 4) - 1 / len c * 1 ≤ 5 := by
      have : 1 / len c * (len c + 4) - 1 / len c * 1 = 1 + 3 * (1 / len c) := by field_simp; ring
      rw [this]
      have : 1 / len c ≤ 1 := (div_le_one (by linarith)).2 hL.le
      linarith
    have e3 : -Real.exp (-(len c + 4)) + Real.exp 4 - (-Real.exp (-1) + c ^ 2 * Real.exp 1) ≤ 1 + Real.exp 4 := by
      have a1 := Real.exp_pos (-(len c + 4))
      have a2 : 0 ≤ c ^ 2 * Real.exp 1 := by positivity
      have a3 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    unfold K
    rw [e1]
    have := mul_le_mul_of_nonneg_left e3 hB
    linarith
  · rw [intervalIntegral.integral_const_mul]
    calc _ ≤ 3 / (1 / len c) * (X ^ 2 / len c) := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ = _ := by field_simp
  · exact intervalIntegral.integral_nonneg (by linarith) fun s _ => mul_nonneg (by positivity) (G_nonneg s)

theorem Good.eqn (h : Good m dn lam X c F) {s : ℝ} (hs : 0 < s) : (Continuous fun t => stripL m (dn / 2) lam c F (s, t)) ∧
    (Continuous fun t => potential m (dn / 2) lam c (s, t)) ∧
      ∀ t, 2 * mixed F (s, t) + potential m (dn / 2) lam c (s, t) * P F (s, t) = stripL m (dn / 2) lam c F (s, t) := by
  have h1 := continuous_pot m (dn / 2) lam c hs
  have h2 : ∀ t, 2 * mixed F (s, t) + potential m (dn / 2) lam c (s, t) * P F (s, t) = stripL m (dn / 2) lam c F (s, t) := fun t => by
    rw [h.P_eq hs.le]; rfl
  refine ⟨?_, h1, h2⟩
  simp_rw [← h2]
  have c1 := mixed_continuous h.two
  have c2 := continuous_P h.two
  fun_prop

theorem Good.pot_le (h : Good m dn lam X c F) {s : ℝ} (hs : s ∈ Icc 1 (len c + 4)) (t : ℝ) :
    |potential m (dn / 2) lam c (s, t)| ≤ cP m (dn / 2) lam * (Real.exp (-s) + c ^ 2 * Real.exp s) :=
  abs_pot_le _ _ _ _ (p := (s, t)) hs.1 (h.y_le hs.2)

theorem Good.gron_q (h : Good m dn lam X c F) {s t : ℝ} (hs : s ∈ Icc 1 (len c + 4)) (ht : t ∈ Icc 1 (len c + 4)) :
    q F s ≤ eK (cP m (dn / 2) lam) * (q F t + 3 * X ^ 2) := by
  have hL := h.len_pos
  refine h.gron q_nonneg (hasDerivAt_q h.two) (fun s hs => ?_) hs ht
  obtain ⟨e1, e2, e3⟩ := h.eqn (one_pos.trans hs.1)
  exact abs_deriv_q h.two e2 e1 (by positivity) (fun t _ => h.pot_le (Ioo_subset_Icc_self hs) t) e3

theorem Good.gron_z (h : Good m dn lam X c F) {s t : ℝ} (hs : s ∈ Icc 1 (len c + 4)) (ht : t ∈ Icc 1 (len c + 4)) :
    z F s ≤ eK (cP m (dn / 2) lam) * (z F t + 3 * X ^ 2) := by
  have hL := h.len_pos
  refine h.gron z_nonneg (hasDerivAt_z h.two) (fun s hs => ?_) hs ht
  obtain ⟨e1, -, e3⟩ := h.eqn (one_pos.trans hs.1)
  exact abs_deriv_z h.two e1 (by positivity) (fun t _ => h.pot_le (Ioo_subset_Icc_self hs) t) e3

/-- The slices of `F` are bounded for `1 ≤ s ≤ L + 4`. -/
theorem Good.q_le (h : Good m dn lam X c F) {s : ℝ} (hs : s ∈ Icc 1 (len c + 4)) :
    q F s ≤ eK (cP m (dn / 2) lam) * (1 + 3 * X ^ 2) := by
  have hL := h.len_pos
  have hE : 0 < eK (cP m (dn / 2) lam) := Real.exp_pos _
  have h1 : ∫ t in (1 : ℝ)..(len c + 4), q F s ≤ ∫ t in (1 : ℝ)..(len c + 4), eK (cP m (dn / 2) lam) * (q F t + 3 * X ^ 2) := by
    have := continuous_q h.two
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _)
      fun t ht => h.gron_q hs ht
  have h2 : ∫ t in (1 : ℝ)..(len c + 4), q F t ≤ len c := by
    rw [h.int_q zero_le_one (by linarith)]
    refine (setIntegral_mono_set h.int_F (.of_forall fun _ => sq_nonneg _) ?_).trans h.mass
    exact (prod_mono (fun x hx => one_pos.trans hx.1) subset_rfl : _ ⊆ strip).eventuallyLE
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((continuous_q h.two).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at h1
  have h3 : (len c + 4 - 1) * q F s ≤ (len c + 4 - 1) * (eK (cP m (dn / 2) lam) * (1 + 3 * X ^ 2)) :=
    h1.trans (by
      have : eK (cP m (dn / 2) lam) * ((∫ t in (1 : ℝ)..(len c + 4), q F t) + (len c + 4 - 1) * (3 * X ^ 2)) ≤
        eK (cP m (dn / 2) lam) * ((len c + 4 - 1) + (len c + 4 - 1) * (3 * X ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hE.le
      linarith)
  exact le_of_mul_le_mul_left h3 (by linarith)

theorem len_mul_le (h : 0 < c) (hL : 1 < len c) : (c ^ 2) ^ 2 * len c ≤ 1 / len c := by
  rw [sq_eq h, le_div_iff₀ (by linarith), mul_assoc, ← _root_.sq, ← mul_pow]
  have h1 := Real.add_one_le_exp (len c)
  have h2 : Real.exp (-len c) * Real.exp (len c) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-len c)
  have h4 : Real.exp (-len c) * len c ≤ 1 := by nlinarith
  exact pow_le_one₀ (by positivity) h4

/-- On bounded strips the operator without the regular part has a small image. -/
theorem Good.near_img (h : Good m dn lam X c F) {S : ℝ} (hS : S ≤ len c + 4) :
    ∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2 ≤
      (2 * X ^ 2 + 2 * ((|(lam : ℝ)| + Real.exp 4) * Real.exp S) ^ 2) / len c := by
  have hL := h.len_pos
  set D := |(lam : ℝ)| + Real.exp 4 with hD
  have hD0 : 0 ≤ D := by positivity
  have hsub : Ioo (0 : ℝ) S ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => hx.1) subset_rfl
  have i1 := h.int_g.mono_set hsub
  have i2 := h.int_F.mono_set hsub
  calc _ ≤ ∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, (2 * stripL m (dn / 2) lam c F p ^ 2 + 2 * (D * (c ^ 2 * Real.exp S)) ^ 2 * F p ^ 2) := by
        refine setIntegral_mono_on ((stripL_memLp h.core _ _ _ _).integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl))
          ((i1.const_mul _).add (i2.const_mul _)) (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
        have e2 : stripL m (dn / 2) 0 0 F p = stripL m (dn / 2) lam c F p - W lam c p * F p := by
          simp only [stripL, potential_eq m (dn / 2) lam c]; ring
        have e3 := abs_W_le lam c (p := p) (le_of_lt hp.1.1) (h.y_le (by linarith [hp.1.2]))
        have e4 : |W lam c p| ≤ D * (c ^ 2 * Real.exp S) := e3.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hp.1.2.le) (sq_nonneg _)) hD0)
        have e5 : W lam c p ^ 2 ≤ (D * (c ^ 2 * Real.exp S)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e4 2
        rw [e2]
        nlinarith [sq_nonneg (stripL m (dn / 2) lam c F p + W lam c p * F p), mul_le_mul_of_nonneg_right e5 (sq_nonneg (F p))]
    _ = 2 * (∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) lam c F p ^ 2) +
          2 * (D * (c ^ 2 * Real.exp S)) ^ 2 * ∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, F p ^ 2 := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (X ^ 2 / len c) + 2 * (D * (c ^ 2 * Real.exp S)) ^ 2 * len c := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        · exact (setIntegral_mono_set h.int_g (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.img
        · exact (setIntegral_mono_set h.int_F (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.mass
    _ ≤ _ := by
        have a2 := mul_le_mul_of_nonneg_left (len_mul_le h.pos hL) (by positivity : 0 ≤ 2 * (D * Real.exp S) ^ 2)
        have a3 : 2 * (D * (c ^ 2 * Real.exp S)) ^ 2 * len c = 2 * (D * Real.exp S) ^ 2 * ((c ^ 2) ^ 2 * len c) := by ring
        rw [a3, add_div, mul_div_assoc, div_eq_mul_one_div (2 * (D * Real.exp S) ^ 2)]; linarith

/-- **The energy bound.** -/
theorem energy (m dn : ℕ) (lam : ℤ) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → ∀ s ∈ Icc 0 (len c + 4), z F s ≤ C := by
  obtain ⟨C₁, hC⟩ := left_estimate m dn
  set E := eK (cP m (dn / 2) lam) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set D := |(lam : ℝ)| + Real.exp 4 with hD
  have hD0 : 0 ≤ D := by positivity
  set A := |C₁| * (3 * (2 * X ^ 2 + 2 * (D * Real.exp 2) ^ 2) + E * (1 + 3 * X ^ 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + E * (A + 3 * X ^ 2), by positivity, fun c F h => ?_⟩
  have hL := h.len_pos
  have near : ∀ s ∈ Icc (0 : ℝ) 2, z F s ≤ A := fun s hs => by
    have h1 := hC F h.core s hs.1
    rw [max_eq_right hs.2] at h1
    have e1 : ∫ t in (0 : ℝ)..Real.pi, deriv (fun x => F (s, x)) t ^ 2 = z F s :=
      intervalIntegral.integral_congr fun t _ => by simp only [(hasDerivAt_snd h.two s t).deriv]; rfl
    rw [e1] at h1
    have b1 : ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2 ≤ E * (1 + 3 * X ^ 2) := by
      calc _ ≤ ∫ p in Ioc 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2 := setIntegral_mono_set
              (h.int_F.mono_set (prod_mono (fun x hx => one_pos.trans hx.1) subset_rfl)) (.of_forall fun _ => sq_nonneg _)
              (prod_mono Ioo_subset_Ioc_self subset_rfl).eventuallyLE
        _ = ∫ t in (1 : ℝ)..2, q F t := (h.int_q zero_le_one one_le_two).symm
        _ ≤ ∫ t in (1 : ℝ)..2, E * (1 + 3 * X ^ 2) := intervalIntegral.integral_mono_on one_le_two
              ((continuous_q h.two).intervalIntegrable _ _) intervalIntegrable_const fun t ht => h.q_le ⟨ht.1, by linarith [ht.2]⟩
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have b2 : ∫ p in Ioo 0 2 ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2 ≤ 2 * X ^ 2 + 2 * (D * Real.exp 2) ^ 2 :=
      (h.near_img (by linarith)).trans (div_le_self (by positivity) hL.le)
    refine h1.trans ?_
    set I₁ := ∫ p in Ioo 0 2 ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2
    set I₂ := ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2
    have p1 : 0 ≤ I₁ := integral_nonneg fun _ => sq_nonneg _
    have p2 : 0 ≤ I₂ := integral_nonneg fun _ => sq_nonneg _
    have p3 : (1 + s) * I₁ ≤ 3 * I₁ := mul_le_mul_of_nonneg_right (by linarith [hs.2]) p1
    have p4 : 0 ≤ (1 + s) * I₁ + I₂ := add_nonneg (mul_nonneg (by linarith [hs.1]) p1) p2
    calc _ ≤ |C₁| * ((1 + s) * I₁ + I₂) := mul_le_mul_of_nonneg_right (le_abs_self _) p4
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  intro s hs
  rcases le_total s 1 with h1 | h1
  · have : 0 ≤ E * (A + 3 * X ^ 2) := by positivity
    linarith [near s ⟨hs.1, h1.trans one_le_two⟩]
  · have h2 := h.gron_z ⟨h1, hs.2⟩ (t := 1) ⟨le_rfl, by linarith⟩
    have h3 : E * (z F 1 + 3 * X ^ 2) ≤ E * (A + 3 * X ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [near 1 ⟨zero_le_one, one_le_two⟩]) hE0.le
    linarith

end FreeEnd.Lower.Energy
