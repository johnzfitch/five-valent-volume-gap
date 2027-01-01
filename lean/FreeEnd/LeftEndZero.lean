/-
The left end, part 19: a solution at the left end is in the class `Sl`; the class is linear; and for `m = 0` it is zero. The last part uses the
estimate at the corner, which gives the bound `(s t)^{3/8}`, and then a contraction with the weight `(s t / r)^{3/4} e^{λ (s + t)}`.
-/
import FreeEnd.LeftEndCls

namespace FreeEnd.LeftEnd

open Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

theorem min_bound {x K s t β : ℝ} (hK : 0 ≤ K) (hβ : 0 < β) (hs : 0 < s) (ht : 0 < t) (h1 : |x| ≤ K * s ^ (2 * β)) (h2 : |x| ≤ K * t ^ (2 * β)) :
    |x| ≤ K * (s * t) ^ β := by
  have e : ∀ y : ℝ, 0 < y → y ^ (2 * β) = (y * y) ^ β := fun y hy => by
    rw [Real.rpow_mul hy.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  rcases le_total s t with h | h
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [e s hs]; exact Real.rpow_le_rpow (by positivity) (by gcongr) hβ.le
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [e t ht]; exact Real.rpow_le_rpow (by positivity) (by gcongr) hβ.le

/-- A bound by a power of `r` gives bounds at the two sides. -/
theorem side_bound {m n : ℝ} {P : ℝ × ℝ → ℝ} {S T β C : ℝ} (hT : T < Real.pi) (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β < 1)
    (hi : IntegrableOn (fun p => cc m n p * P p) (box S T)) (he : ∀ p ∈ box S T, P p = dprim (fun p => cc m n p * P p) p)
    (hb : ∀ p ∈ box S T, |P p| ≤ C * (p.1 ^ 2 + p.2 ^ 2) ^ β) :
    ∃ K, 0 ≤ K ∧ ∀ p ∈ box S T, |P p| ≤ K * p.1 ^ (2 * β) ∧ |P p| ≤ K * p.2 ^ (2 * β) := by
  obtain ⟨C₁, h1, H1⟩ := cc_cw m n S T hT
  have key : ∀ p ∈ box S T, |cc m n p * P p| ≤ C₁ * C * (p.1 * p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ (β - 2)) := fun p hp => by
    have hs : 0 < p.1 := hp.1.1
    have ht : 0 < p.2 := hp.2.1
    have h0 := cw_nonneg (p := p) hs.le ht.le
    have hr : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
    rw [abs_mul]
    refine (mul_le_mul (H1 p hp) (hb p hp) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [cw, show β - 2 = β - ((2 : ℕ) : ℝ) by norm_num, Real.rpow_sub hr, Real.rpow_natCast]; ring
  have h2 : 0 < 1 - β := by linarith
  refine ⟨C₁ * C / (2 * (1 - β) * (2 * β)), by positivity, fun p hp => ?_⟩
  rw [he p hp]
  exact ⟨dprim_le_s (by positivity) hβ hβ1 hi key hp, dprim_le_t (by positivity) hβ hβ1 hi key hp⟩

/-- The solutions at the left end are in the class. -/
theorem sl_of_isLeft {m n : ℝ} {closed : Prop} {P : ℝ × ℝ → ℝ} (h : IsLeft m n closed P) : Sl m n P := by
  obtain ⟨a1, -, -, -, ⟨α, hα, C, a5⟩, a6⟩ := h
  have hsub : Om ⊆ closedStrip := prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self
  have e : (fun r => potential m n 0 0 r * P r) = fun r => -2 * (cc m n r * P r) := by funext r; rw [cc_eq]; ring
  rw [e] at a6
  have hi : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn (fun p => cc m n p * P p) (box s t) := fun s t hs ht => by
    have h1 : IntegrableOn (fun r => -(1 / 2) * (-2 * (cc m n r * P r))) (box s t) := (a6 s t hs ht).1.const_mul (-(1 / 2))
    refine h1.congr (.of_forall fun p => ?_)
    simp only; ring
  have he : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → P (s, t) = dprim (fun p => cc m n p * P p) (s, t) := fun s t hs ht => by
    rw [(a6 s t hs ht).2, integral_const_mul, dprim, box]; ring
  refine ⟨a1.mono hsub, fun s t ht => he s t (le_of_lt ht.1) (Ioo_subset_Icc_self ht.2), min α 1 / 2, by have := lt_min hα one_pos; positivity, fun S T hT => ?_⟩
  set β := min α 1 / 2 with hβ
  have hβ0 : 0 < β := by have := lt_min hα one_pos; positivity
  have hβ1 : β < 1 := by have := min_le_right α 1; linarith
  rcases le_or_gt S 0 with hS | hS
  · exact ⟨0, le_rfl, fun p hp => absurd (hp.1.1.trans_le hp.1.2) (not_lt.2 hS)⟩
  rcases le_or_gt T 0 with hT0 | hT0
  · exact ⟨0, le_rfl, fun p hp => absurd (hp.2.1.trans_le hp.2.2) (not_lt.2 hT0)⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 S ×ˢ Icc 0 T)).exists_bound_of_continuousOn
    (a1.mono (prod_mono Icc_subset_Ici_self (Icc_subset_Icc_right hT.le)))
  have hb : ∀ p ∈ box S T, |P p| ≤ (|C| + |B|) * (p.1 ^ 2 + p.2 ^ 2) ^ β := fun p hp => by
    have hs : 0 < p.1 := hp.1.1
    have ht : 0 < p.2 := hp.2.1
    set d := dist p (0, 0) with hd
    have hd1 : d ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      have : d = max p.1 p.2 := by rw [hd, Prod.dist_eq]; simp [abs_of_pos hs, abs_of_pos ht]
      rcases max_choice p.1 p.2 with h | h <;> rw [this, h] <;> nlinarith
    have hd0 : 0 ≤ d := dist_nonneg
    have e1 : (d ^ 2) ^ β = d ^ min α 1 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]; congr 1; rw [hβ]; push_cast; ring
    have e2 : (d ^ 2) ^ β ≤ (p.1 ^ 2 + p.2 ^ 2) ^ β := Real.rpow_le_rpow (by positivity) hd1 hβ0.le
    rcases le_or_gt d 1 with h | h
    · refine ((a5 p (hsub (box_om hT hp))).1 h).trans ?_
      have e3 : d ^ α ≤ d ^ min α 1 := Real.rpow_le_rpow_of_exponent_ge' hd0 h (lt_min hα one_pos).le (min_le_left _ _)
      calc C * d ^ α ≤ |C| * (p.1 ^ 2 + p.2 ^ 2) ^ β := mul_le_mul (le_abs_self C) (e3.trans (e1 ▸ e2)) (by positivity) (abs_nonneg C)
        _ ≤ _ := by gcongr; linarith [abs_nonneg B]
    · have h1 : 1 ≤ (p.1 ^ 2 + p.2 ^ 2) ^ β := Real.one_le_rpow (by nlinarith) hβ0.le
      have h2 := (hB p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_abs_self B)
      rw [Real.norm_eq_abs] at h2
      nlinarith [abs_nonneg B, abs_nonneg C]
  obtain ⟨K, hK, H⟩ := side_bound (m := m) (n := n) hT (by positivity) hβ0 hβ1 (hi S T hS.le ⟨hT0.le, hT.le⟩)
    (fun p hp => he p.1 p.2 hp.1.1.le ⟨hp.2.1.le, hp.2.2.trans hT.le⟩) hb
  exact ⟨K, hK, fun p hp => min_bound hK hβ0 hp.1.1 hp.2.1 (H p hp).1 (H p hp).2⟩

/-- The class is linear. -/
theorem Sl.add_smul {m n : ℝ} {P Q : ℝ × ℝ → ℝ} (hP : Sl m n P) (hQ : Sl m n Q) (c : ℝ) : Sl m n fun r => P r + c * Q r := by
  obtain ⟨α, hα, a5⟩ := hP.bd
  obtain ⟨β, hβ, b5⟩ := hQ.bd
  refine ⟨hP.cont.add (hQ.cont.const_smul c), fun s t ht => ?_, min α β, lt_min hα hβ, fun S T hT => ?_⟩
  · have i1 := (gd_of m n hP.cont hα a5 (s + 1)).int s (by linarith) t ht.2.2
    have i2 := (gd_of m n hQ.cont hβ b5 (s + 1)).int s (by linarith) t ht.2.2
    have e : (fun r => cc m n r * (P r + c * Q r)) = fun r => cc m n r * P r + c * (cc m n r * Q r) := by funext r; ring
    rw [e, dprim]; simp only
    rw [integral_add i1 (i2.const_mul c), integral_const_mul, hP.eq s t ht, hQ.eq s t ht]; rfl
  · obtain ⟨A, hA, a⟩ := a5 S T hT
    obtain ⟨B, hB, b⟩ := b5 S T hT
    refine ⟨A * |S * T| ^ (α - min α β) + |c| * (B * |S * T| ^ (β - min α β)), by positivity, fun p hp => ?_⟩
    have h0 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    have h1 : p.1 * p.2 ≤ |S * T| := (mul_le_mul hp.1.2 hp.2.2 hp.2.1.le (hp.1.1.le.trans hp.1.2)).trans (le_abs_self _)
    have key : ∀ ν, min α β ≤ ν → (p.1 * p.2) ^ ν ≤ |S * T| ^ (ν - min α β) * (p.1 * p.2) ^ min α β := fun ν hν => by
      have e : (p.1 * p.2) ^ ν = (p.1 * p.2) ^ (ν - min α β) * (p.1 * p.2) ^ min α β := by rw [← Real.rpow_add h0]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h1 (by linarith)) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have k1 := (a p hp).trans (mul_le_mul_of_nonneg_left (key α (min_le_left _ _)) hA)
    have k2 := mul_le_mul_of_nonneg_left ((b p hp).trans (mul_le_mul_of_nonneg_left (key β (min_le_right _ _)) hB)) (abs_nonneg c)
    linarith

/-! ### The case `m = 0` -/

/-- `s² t² / r²` to the power `3/8`, times `e^{λ (s + t)}`. -/
noncomputable def ws (l : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2)) ^ (3 / 8 : ℝ) * Real.exp (l * (p.1 + p.2))

noncomputable def wa (p : ℝ × ℝ) : ℝ := 3 / 4 * (p.2 ^ 2 / (p.1 * (p.1 ^ 2 + p.2 ^ 2)))

noncomputable def wk (l : ℝ) (p : ℝ × ℝ) : ℝ := (3 / 2 * cw p + (wa p + l) * (wa p.swap + l)) * ws l p

theorem ws_s (l : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : HasDerivAt (fun s => ws l (s, t)) ((wa (s, t) + l) * ws l (s, t)) s := by
  have hr : 0 < s ^ 2 + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * t ^ 2 / (s ^ 2 + t ^ 2)) (2 * s * t ^ 4 / (s ^ 2 + t ^ 2) ^ 2) s := by
    refine (((hasDerivAt_pow 2 s).mul_const (t ^ 2)).div ((hasDerivAt_pow 2 s).add_const (t ^ 2)) hr.ne').congr_deriv ?_
    field_simp; push_cast; ring
  have h0 : 0 < s ^ 2 * t ^ 2 / (s ^ 2 + t ^ 2) := by positivity
  have h2 := h1.rpow_const (p := (3 / 8 : ℝ)) (.inl h0.ne')
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (l * (s + t))) (Real.exp (l * (s + t)) * l) s := by
    simpa using (((hasDerivAt_id s).add_const t).const_mul l).exp
  refine (h2.mul h3).congr_deriv ?_
  rw [Real.rpow_sub_one h0.ne']
  simp only [wa, ws]
  field_simp
  ring

theorem ws_swap (l : ℝ) (p : ℝ × ℝ) : ws l p.swap = ws l p := by simp only [ws, Prod.fst_swap, Prod.snd_swap]; rw [add_comm (p.2 ^ 2), mul_comm (p.2 ^ 2), add_comm p.2]

theorem ws_t (l : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : HasDerivAt (fun t => ws l (s, t)) ((wa (t, s) + l) * ws l (s, t)) t := by
  have := ws_s l ht hs
  have e : ∀ x, ws l (x, s) = ws l (s, x) := fun x => ws_swap l (s, x)
  simpa only [e] using this

theorem wsk_t (l : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : HasDerivAt (fun t => (wa (s, t) + l) * ws l (s, t)) (wk l (s, t)) t := by
  have hr : 0 < s ^ 2 + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => wa (s, t) + l) (3 / 2 * cw (s, t)) t := by
    have := (((hasDerivAt_pow 2 t).div (((hasDerivAt_pow 2 t).const_add (s ^ 2)).const_mul s) (by positivity)).const_mul (3 / 4)).add_const l
    refine this.congr_deriv ?_
    simp only [cw]; field_simp; push_cast; ring
  refine (h1.mul (ws_t l hs ht)).congr_deriv ?_
  simp only [wk, Prod.swap_prod_mk]; ring

theorem ws_le {l S T : ℝ} (hl : 0 ≤ l) {p : ℝ × ℝ} (hp : p ∈ box S T) : 0 ≤ ws l p ∧ ws l p ≤ Real.exp (l * (S + T)) * (p.1 * p.2) ^ (3 / 8 : ℝ) := by
  have hs : 0 < p.1 := hp.1.1
  have ht : 0 < p.2 := hp.2.1
  refine ⟨by unfold ws; positivity, ?_⟩
  rw [ws, mul_comm]
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add hp.1.2 hp.2.2) hl)) (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (by positivity) (Real.exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hs ht, sq_nonneg (p.1 - p.2), mul_nonneg (mul_pos hs ht).le (sq_nonneg (p.1 - p.2)), mul_pos (mul_pos hs ht) (mul_pos hs ht)]

theorem quad_cont (l : ℝ) : ContinuousOn (ws l) quad ∧ ContinuousOn wa quad ∧ ContinuousOn cw quad ∧ ContinuousOn (fun p => wa p.swap) quad := by
  have hr : ∀ p ∈ quad, (p.1 ^ 2 + p.2 ^ 2 : ℝ) ≠ 0 := fun p hp => by have : 0 < p.1 := hp.1; positivity
  have h2 : ContinuousOn wa quad := by
    unfold wa
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => mul_ne_zero (ne_of_gt hp.1) (hr p hp))
  refine ⟨?_, h2, ?_, h2.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩⟩
  · unfold ws
    refine ContinuousOn.mul (ContinuousOn.rpow_const (ContinuousOn.div (by fun_prop) (by fun_prop) hr) fun p hp => .inr (by norm_num)) (by fun_prop)
  · unfold cw
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => pow_ne_zero _ (hr p hp)

theorem wk_int {l : ℝ} (hl : 0 ≤ l) (S T : ℝ) : IntegrableOn (wk l) (box S T) := by
  obtain ⟨c1, c2, c3, c4⟩ := quad_cont l
  have hc : ContinuousOn (wk l) quad := ((continuousOn_const.mul c3).add ((c2.add continuousOn_const).mul (c4.add continuousOn_const))).mul c1
  have hE := Real.exp_pos (l * (S + T))
  refine ((integrableOn_rpow_mul (a := (3 / 8 - 1 : ℝ)) (by norm_num) S T).const_mul (Real.exp (l * (S + T)) * (3 / 2 + (1 + |l| * |S|) * (1 + |l| * |T|)))).mono'
    ((hc.mono (box_subset_quad S T)).aestronglyMeasurable (measurableSet_box _ _)) ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => ?_)
  have hs : 0 < p.1 := hp.1.1
  have ht : 0 < p.2 := hp.2.1
  have h12 : 0 < p.1 * p.2 := by positivity
  obtain ⟨w0, w1⟩ := ws_le hl hp
  have a1 := cw_le hs ht
  have a0 := cw_nonneg (p := p) hs.le ht.le
  have key : ∀ x y, 0 < x → 0 < y → ∀ X, x ≤ X → 0 ≤ wa (x, y) + l ∧ wa (x, y) + l ≤ (1 + |l| * |X|) * x⁻¹ := fun x y hx hy X hX => by
    have : 0 ≤ wa (x, y) := by unfold wa; positivity
    refine ⟨by linarith, ?_⟩
    have b1 : wa (x, y) ≤ x⁻¹ := by
      rw [wa, inv_eq_one_div]; simp only
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hx]
      nlinarith [mul_pos hx (sq_pos_of_pos hx), mul_pos hx (sq_pos_of_pos hy)]
    have b2 : l ≤ |l| * |X| * x⁻¹ := by
      rw [mul_assoc]
      have : 1 ≤ |X| * x⁻¹ := by rw [← div_eq_mul_inv, one_le_div hx]; exact hX.trans (le_abs_self X)
      nlinarith [le_abs_self l, abs_nonneg l]
    linarith
  obtain ⟨x0, x1⟩ := key p.1 p.2 hs ht S hp.1.2
  obtain ⟨y0, y1⟩ := key p.2 p.1 ht hs T hp.2.2
  have hk : 0 ≤ wk l p := by unfold wk; exact mul_nonneg (add_nonneg (by positivity) (mul_nonneg x0 y0)) w0
  rw [Real.norm_eq_abs, abs_of_nonneg hk, wk, Real.rpow_sub_one h12.ne']
  have z : 3 / 2 * cw p + (wa p + l) * (wa p.swap + l) ≤ (3 / 2 + (1 + |l| * |S|) * (1 + |l| * |T|)) * (p.1 * p.2)⁻¹ := by
    have := mul_le_mul x1 y1 y0 (x0.trans x1)
    calc _ ≤ 3 / 2 * (p.1 * p.2)⁻¹ + (1 + |l| * |S|) * p.1⁻¹ * ((1 + |l| * |T|) * p.2⁻¹) := add_le_add (by gcongr) this
      _ = _ := by rw [mul_inv]; ring
  calc _ ≤ ((3 / 2 + (1 + |l| * |S|) * (1 + |l| * |T|)) * (p.1 * p.2)⁻¹) * (Real.exp (l * (S + T)) * (p.1 * p.2) ^ (3 / 8 : ℝ)) :=
        mul_le_mul z w1 w0 (by positivity)
    _ = _ := by ring

theorem ws_eq {l : ℝ} (hl : 0 ≤ l) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : ws l (s, t) = dprim (wk l) (s, t) := by
  obtain ⟨c1, c2, c3, c4⟩ := quad_cont l
  have hc : ContinuousOn (wk l) quad := ((continuousOn_const.mul c3).add ((c2.add continuousOn_const).mul (c4.add continuousOn_const))).mul c1
  refine dprim_of_rect (γ := 3 / 8) (by norm_num) hs ht (fun a ha c hc' => ?_) (wk_int hl s t) ⟨Real.exp (l * (s + t)), fun p hp => ?_⟩
  · have hq : Icc a s ×ˢ Icc c t ⊆ quad := fun p hp => ⟨ha.1.trans_le hp.1.1, hc'.1.trans_le hp.2.1⟩
    exact rect_st (g := fun p => (wa p + l) * ws l p) ha.2.le hc'.2.le (fun p hp => ws_s l (hq hp).1 (hq hp).2) (fun p hp => wsk_t l (hq hp).1 (hq hp).2)
      (((c2.add continuousOn_const).mul c1).mono hq) (hc.mono hq)
  · rw [abs_of_nonneg (ws_le hl hp).1]; exact (ws_le hl hp).2

end FreeEnd.LeftEnd
