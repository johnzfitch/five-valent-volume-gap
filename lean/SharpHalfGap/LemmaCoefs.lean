/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.3: the limiting coefficients `a`, `b`,
their exponential decay and the integrability that the angle equation needs.
-/
import SharpHalfGap.LemmaAngle
import SharpHalfGap.LemmaCells

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- `h`. -/
noncomputable def hL (d : ℕ) : ℝ := if d = 1 then 0 else 1 / 2

/-- `v_i = H_i + h/(i+1)`. -/
noncomputable def vL (d i : ℕ) : ℝ := hn i + hL d / ((i : ℝ) + 1)

/-- The left coefficient: `a(x) = H_i - x`, where `i` is the first index with `x < v_i`; so `a(x) = -x` on
`(0, h)` and `a(x) = H_i - x` on `(v_{i-1}, v_i)`, `i ≥ 1`. -/
noncomputable def coefA (d : ℕ) (x : ℝ) : ℝ := hn (sInf {i : ℕ | x < vL d i}) - x

/-- The right coefficient: `b(y) = -(1/d) log(1 - e^{-d y})`. -/
noncomputable def coefB (d : ℕ) (y : ℝ) : ℝ := -(1 / (d : ℝ)) * Real.log (1 - Real.exp (-(d * y)))

section A

variable {d : ℕ}

lemma hL_bd (d : ℕ) : 0 ≤ hL d ∧ hL d ≤ 1 / 2 := by unfold hL; split_ifs <;> norm_num

lemma vL_zero (d : ℕ) : vL d 0 = hL d := by simp [vL, hn]

lemma vL_succ (d i : ℕ) : vL d (i + 1) - vL d i = 1 / ((i : ℝ) + 1) - hL d * (1 / (((i : ℝ) + 1) * (i + 2))) := by
  unfold vL; rw [hn_succ]; push_cast; field_simp; ring

lemma vL_strictMono (d : ℕ) : StrictMono (vL d) := strictMono_nat_of_lt_succ fun i => by
  have h := vL_succ d i
  obtain ⟨h1, h2⟩ := hL_bd d
  have h3 : hL d * (1 / (((i : ℝ) + 1) * (i + 2))) < 1 / ((i : ℝ) + 1) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [i.cast_nonneg (α := ℝ), mul_nonneg (i.cast_nonneg (α := ℝ)) (i.cast_nonneg (α := ℝ))]
  linarith

lemma le_vL (d i : ℕ) : hn i ≤ vL d i ∧ vL d i ≤ hn i + 1 / 2 / ((i : ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := hL_bd d
  unfold vL
  exact ⟨by have : 0 ≤ hL d / ((i : ℝ) + 1) := by positivity
            linarith, by gcongr⟩

lemma log_le_hn (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ hn n := by
  rw [hn_eq]; exact_mod_cast log_add_one_le_harmonic n

lemma hn_le_log {n : ℕ} (_h : 1 ≤ n) : hn n ≤ 1 + Real.log n := by
  rw [hn_eq]; exact harmonic_le_one_add_log n

lemma exists_vL (d : ℕ) (x : ℝ) : {i : ℕ | x < vL d i}.Nonempty := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp x)
  refine ⟨n, ?_⟩
  have h1 : x < Real.log ((n : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  exact h1.trans_le ((log_le_hn n).trans (le_vL d n).1)

/-- The formula of the paper on `(v_{i-1}, v_i)`. -/
theorem coefA_cell {i : ℕ} {x : ℝ} (h : x ∈ Ioo (vL d i) (vL d (i + 1))) : coefA d x = hn (i + 1) - x := by
  unfold coefA
  have : sInf {i : ℕ | x < vL d i} = i + 1 := by
    refine le_antisymm (Nat.sInf_le h.2) ?_
    refine le_csInf (exists_vL d x) fun j (hj : x < vL d j) => ?_
    exact (vL_strictMono d).lt_iff_lt.1 (h.1.trans hj)
  rw [this]

/-- The formula of the paper on `(0, h)`. -/
theorem coefA_first {x : ℝ} (h : x < hL d) : coefA d x = -x := by
  unfold coefA
  have : sInf {i : ℕ | x < vL d i} = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    change x < vL d 0; rwa [vL_zero]
  rw [this]; simp [hn]

lemma coefA_measurable (d : ℕ) : Measurable (coefA d) := by
  have : Monotone fun x => hn (sInf {i : ℕ | x < vL d i}) := fun x y hxy =>
    hn_mono (Nat.sInf_le ((hxy.trans_lt (Nat.sInf_mem (exists_vL d y)) : x < _)))
  exact this.measurable.sub measurable_id

/-- `|a(x)| ≤ 5 e^{-x}`. -/
lemma coefA_abs {x : ℝ} (hx : 0 < x) : |coefA d x| ≤ 5 * Real.exp (-x) := by
  unfold coefA
  obtain ⟨n, hn'⟩ : ∃ n, n = sInf {i : ℕ | x < vL d i} := ⟨_, rfl⟩
  have h1 : x < vL d n := by rw [hn']; exact Nat.sInf_mem (exists_vL d x)
  rw [← hn']
  rcases n with _ | i
  · rw [vL_zero] at h1
    have h2 := (hL_bd d).2
    have h3 := Real.add_one_le_exp (-x)
    rw [show hn 0 - x = -x by simp [hn], abs_neg, abs_of_pos hx]; linarith
  · have h2 : vL d i ≤ x := by
      by_contra hc
      have := Nat.sInf_le (s := {i : ℕ | x < vL d i}) (not_le.1 hc : x < vL d i)
      omega
    obtain ⟨a1, -⟩ := le_vL d i
    obtain ⟨-, a2⟩ := le_vL d (i + 1)
    have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h3 : |hn (i + 1) - x| ≤ 1 / ((i : ℝ) + 1) := by
      rw [hn_succ] at a2 ⊢
      have h4 : (1 : ℝ) / 2 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        push_cast; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [abs_le]; constructor <;> linarith
    refine h3.trans ?_
    have h5 := hn_le_log (show 1 ≤ i + 1 by omega)
    have h6 : (1 : ℝ) / 2 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / 4 := by
      push_cast; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    push_cast at h5
    have h7 : -(5 / 4) - Real.log ((i : ℝ) + 1) ≤ -x := by linarith
    have h8 := Real.exp_le_exp.2 h7
    rw [Real.exp_sub, Real.exp_log (by positivity)] at h8
    have h9 : (1 : ℝ) / 5 ≤ Real.exp (-(5 / 4)) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have := Real.exp_one_lt_d9
      have e : Real.exp (5 / 4) ^ 4 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
      rw [e]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le this.le 5).trans (by norm_num)
    calc 1 / ((i : ℝ) + 1) = 5 * (1 / 5 / (i + 1)) := by ring
      _ ≤ 5 * (Real.exp (-(5 / 4)) / (i + 1)) := by gcongr
      _ ≤ _ := by linarith

end A

section B

variable {d : ℕ}

lemma coefB_measurable (d : ℕ) : Measurable (coefB d) := by unfold coefB; fun_prop

/-- `s = 1/(e^y - 1)`. -/
lemma coefB_le_log (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    0 ≤ coefB d y ∧ coefB d y ≤ Real.log (1 + 1 / (Real.exp y - 1)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.exp (-(d * y)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 := Real.exp_pos (-(d * y))
  have h4 : Real.log (1 - Real.exp (-(d * y))) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h5 : Real.log (1 - Real.exp (-y)) ≤ Real.log (1 - Real.exp (-(d * y))) :=
    Real.log_le_log (by linarith) (by linarith)
  have h6 : (1 : ℝ) / d ≤ 1 := by rw [div_le_one (by linarith)]; exact hd'
  have h7 : 0 < (1 : ℝ) / d := by positivity
  have hy1 : 1 < Real.exp y := Real.one_lt_exp_iff.2 hy
  have e : Real.log (1 + 1 / (Real.exp y - 1)) = -Real.log (1 - Real.exp (-y)) := by
    rw [← Real.log_inv]; congr 1
    have : Real.exp y - 1 ≠ 0 := by linarith
    rw [Real.exp_neg, eq_comm, inv_eq_iff_eq_inv]
    have h9 := (Real.exp_pos y).ne'
    field_simp; ring
  rw [e]; unfold coefB
  constructor <;> nlinarith

lemma exp_sub_one (y : ℝ) (hy : 0 < y) : y * Real.exp (y / 2) ≤ Real.exp y - 1 := by
  have h := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ y / 2)
  rw [Real.sinh_eq] at h
  have e : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos (y / 2)).le
  rw [e]; nlinarith

/-- `b ≤ 4 y^{-1/4} e^{-y/8}`. -/
lemma coefB_root (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    coefB d y ≤ 4 * (y ^ (-(1 / 4) : ℝ) * Real.exp (-y / 8)) := by
  have h0 := exp_sub_one y hy
  have h1 : 0 < y * Real.exp (y / 2) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (Real.exp y - 1) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; have : 0 < Real.exp y - 1 := by linarith
                         positivity
  have hs1 : s ≤ y⁻¹ * Real.exp (-(y / 2)) := by
    rw [hs, Real.exp_neg, ← mul_inv, one_div]; exact inv_anti₀ h1 h0
  refine (coefB_le_log hd hy).2.trans ?_
  rw [← hs]
  have h2 : Real.log (1 + s) ≤ 4 * s ^ (1 / 4 : ℝ) := by
    have a : (1 + s) ≤ (1 + s ^ (1 / 4 : ℝ)) ^ 4 := by
      have e : (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
      have : 0 ≤ s ^ (1 / 4 : ℝ) := by positivity
      nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    have b := Real.log_le_log (by linarith) a
    rw [Real.log_pow] at b
    have c := Real.log_le_sub_one_of_pos (show 0 < 1 + s ^ (1 / 4 : ℝ) by positivity)
    push_cast at b; linarith
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (Real.rpow_le_rpow hs0.le hs1 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hy.le, Real.rpow_neg hy.le, ← Real.exp_mul]
  congr 2; ring

/-- `b ≤ 5 e^{-y}` away from zero. -/
lemma coefB_exp (hd : 1 ≤ d) {y : ℝ} (hy : 1 / 4 ≤ y) : coefB d y ≤ 5 * Real.exp (-y) := by
  have hy0 : 0 < y := by linarith
  refine (coefB_le_log hd hy0).2.trans ?_
  have h1 := Real.add_one_le_exp y
  have h2 : 0 < Real.exp y - 1 := by linarith
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (Real.exp y - 1) by positivity)
  refine h3.trans ?_
  rw [add_sub_cancel_left, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ h2 (Real.exp_pos _)]
  nlinarith

/-- `b(y) ≤ 1/y`-Lipschitz: the slope is at most `1/y`. -/
lemma coefB_sub (hd : 1 ≤ d) {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    0 ≤ coefB d y - coefB d z ∧ coefB d y - coefB d z ≤ (z - y) / y := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : Real.exp (-(d * y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : Real.exp (-(d * z)) ≤ Real.exp (-(d * y)) := Real.exp_le_exp.2 (by nlinarith)
  have h7 : 0 < (1 : ℝ) / d := by positivity
  have l1 : Real.log (1 - Real.exp (-(d * y))) ≤ Real.log (1 - Real.exp (-(d * z))) :=
    Real.log_le_log (by linarith) (by linarith)
  have e : coefB d y - coefB d z =
      1 / d * (Real.log (1 - Real.exp (-(d * z))) - Real.log (1 - Real.exp (-(d * y)))) := by unfold coefB; ring
  rw [e]
  refine ⟨mul_nonneg h7.le (by linarith), ?_⟩
  rw [← Real.log_div (by linarith) (by linarith)]
  have h3 := Real.log_le_sub_one_of_pos
    (show 0 < (1 - Real.exp (-(d * z))) / (1 - Real.exp (-(d * y))) from div_pos (by linarith) (by linarith))
  have h4 : (1 - Real.exp (-(d * z))) / (1 - Real.exp (-(d * y))) - 1 =
      (Real.exp (-(d * y)) - Real.exp (-(d * z))) / (1 - Real.exp (-(d * y))) := by
    rw [div_sub_one (by linarith)]; congr 1; ring
  have h5 : Real.exp (-(d * y)) - Real.exp (-(d * z)) ≤ Real.exp (-(d * y)) * (d * (z - y)) := by
    have := Real.add_one_le_exp (-(d * (z - y)))
    have e2 : Real.exp (-(d * z)) = Real.exp (-(d * y)) * Real.exp (-(d * (z - y))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2]; nlinarith [Real.exp_pos (-(d * y))]
  have h6 : Real.exp (-(d * y)) * (d * y) ≤ 1 - Real.exp (-(d * y)) := by
    have := Real.add_one_le_exp (d * y)
    have e2 : Real.exp (-(d * y)) * Real.exp (d * y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(d * y))]
  have h8 : (Real.exp (-(d * y)) - Real.exp (-(d * z))) / (1 - Real.exp (-(d * y))) ≤ (z - y) / y := by
    rw [div_le_div_iff₀ (by linarith) hy]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hyz), mul_le_mul_of_nonneg_right h5 hy.le]
  have h9 : (1 : ℝ) / d ≤ 1 := by rw [div_le_one hd0]; exact hd'
  have h10 : 0 ≤ (z - y) / y := div_nonneg (by linarith) hy.le
  calc _ ≤ 1 / (d : ℝ) * ((z - y) / y) := mul_le_mul_of_nonneg_left (by linarith) h7.le
    _ ≤ 1 * ((z - y) / y) := mul_le_mul_of_nonneg_right h9 h10
    _ = _ := one_mul _

end B

/-! ### Integrability -/

/-- The common majorant. -/
lemma majorant_int : IntegrableOn (fun y : ℝ => (1 + y ^ (-(1 / 2) : ℝ)) * Real.exp (-y / 16)) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  refine (h1.add h2).congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Real.rpow_one, Real.rpow_zero]
  rw [show -(1 / 16) * y = -y / 16 by ring]; ring

lemma sq_exp_le {y : ℝ} (hy : 0 < y) : (1 + y) ^ 2 ≤ 1024 * Real.exp (y / 16) := by
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 16 by positivity)
  nlinarith [sq_nonneg (y - 1)]

lemma coef_of_majorant {E : ℝ → ℝ} (hm : Measurable E) {C : ℝ}
    (h : ∀ y, 0 < y → en E y ≤ C * ((1 + y ^ (-(1 / 2) : ℝ)) * Real.exp (-y / 8))) : Coef E := by
  refine ⟨hm, ?_⟩
  refine Integrable.mono' (majorant_int.const_mul (1024 * C))
    (by unfold en; fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy : (0 : ℝ) < y := hy
  have h0 := en_nonneg E y
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := h y hy
  calc _ ≤ 1024 * Real.exp (y / 16) * (C * ((1 + y ^ (-(1 / 2) : ℝ)) * Real.exp (-y / 8))) :=
        mul_le_mul (sq_exp_le hy) h1 h0 (by positivity)
    _ = 1024 * C * ((1 + y ^ (-(1 / 2) : ℝ)) * (Real.exp (y / 16) * Real.exp (-y / 8))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 4; ring

theorem coefA_coef (d : ℕ) : Coef (coefA d) := by
  refine coef_of_majorant (C := 30) (coefA_measurable d) fun y hy => ?_
  have h1 := coefA_abs (d := d) hy
  have h2 : Real.exp (-y) ≤ Real.exp (-y / 8) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 ≤ y ^ (-(1 / 2) : ℝ) * Real.exp (-y / 8) := by positivity
  have h5 := Real.exp_pos (-y)
  have h6 : coefA d y ^ 2 ≤ (5 * Real.exp (-y)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold en; nlinarith

theorem coefB_coef {d : ℕ} (hd : 1 ≤ d) : Coef (coefB d) := by
  refine coef_of_majorant (C := 20) (coefB_measurable d) fun y hy => ?_
  have h0 := (coefB_le_log hd hy).1
  have h1 := coefB_root hd hy
  obtain ⟨z, hz⟩ : ∃ z, z = y ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-y / 8) := ⟨_, rfl⟩
  have hz2 : y ^ (-(1 / 2) : ℝ) = z ^ 2 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.2 (by linarith)
  have z0 : 0 < z := by rw [hz]; positivity
  rw [hz2, ← he]; rw [← hz, ← he] at h1
  have h6 := pow_le_pow_left₀ h0 h1 2
  have h7 : (4 * (z * e)) ^ 2 ≤ 16 * (z ^ 2 * e) := by
    have : e * e ≤ e := by nlinarith
    calc _ = 16 * (z ^ 2 * (e * e)) := by ring
      _ ≤ _ := by gcongr
  have h8 : z ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
  have h9 := mul_le_mul_of_nonneg_right h8 e0.le
  unfold en; rw [abs_of_nonneg h0]; nlinarith

/-- The tail. -/
lemma tail_le {E : ℝ → ℝ} (hE : Coef E) (h : ∀ y, 1 / 4 ≤ y → |E y| ≤ 5 * Real.exp (-y)) {x : ℝ}
    (hx : 1 / 4 ≤ x) : ∫ s in Ioi x, en E s ≤ 30 * Real.exp (-x) := by
  have i1 : IntegrableOn (en E) (Ioi x) := by
    refine Integrable.mono' (hE.int.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ x)))
      (by have := hE.meas; unfold en; fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
    have hy : x < y := hy
    have h0 := en_nonneg E y
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact le_mul_of_one_le_left h0 (one_le_pow₀ (by linarith))
  rw [← integral_exp_neg_Ioi, ← integral_const_mul]
  refine setIntegral_mono_on i1 ((integrableOn_exp_neg_Ioi x).const_mul 30) measurableSet_Ioi fun y hy => ?_
  have hy : x < y := hy
  have h1 := h y (by linarith)
  have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 := Real.exp_pos (-y)
  have h6 : E y ^ 2 ≤ (5 * Real.exp (-y)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold en; nlinarith

end SharpHalfGap
