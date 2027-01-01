/-
The symbol `(ζ/(δ+ζ))³` of the flattening operator is Lipschitz, with an explicit constant.
Between two critical frequencies `ζ` stays on one ray of the half-plane `Re ζ ≥ 0`; the pieces are joined at the critical frequencies.
-/
import HalfStrip.FreeTailDefs

namespace HalfStrip.FreeTail.Mul

open Set

/-! ### The quotient `z / (δ + z)` on the half-plane -/

theorem norm_add_sq {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : 0 ≤ z.re) : δ ^ 2 + ‖z‖ ^ 2 ≤ ‖(δ : ℂ) + z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_nonneg hδ hz]

theorem le_norm_add {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : 0 ≤ z.re) : δ ≤ ‖(δ : ℂ) + z‖ :=
  le_of_sq_le_sq (by nlinarith [norm_add_sq hδ hz, sq_nonneg ‖z‖]) (norm_nonneg _)

theorem norm_le_norm_add {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : 0 ≤ z.re) : ‖z‖ ≤ ‖(δ : ℂ) + z‖ :=
  le_of_sq_le_sq (by nlinarith [norm_add_sq hδ hz, sq_nonneg δ]) (norm_nonneg _)

theorem norm_quot_le_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) : ‖z / (δ + z)‖ ≤ 1 := by
  rw [norm_div]
  exact div_le_one_of_le₀ (norm_le_norm_add hδ.le hz) (norm_nonneg _)

theorem quot_sub {δ : ℝ} (hδ : 0 < δ) {z z' : ℂ} (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) :
    ‖z / (δ + z) - z' / (δ + z')‖ = δ * ‖z - z'‖ / (‖(δ : ℂ) + z‖ * ‖(δ : ℂ) + z'‖) := by
  have h1 : (δ : ℂ) + z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (le_norm_add hδ.le hz))
  have h2 : (δ : ℂ) + z' ≠ 0 := norm_pos_iff.1 (hδ.trans_le (le_norm_add hδ.le hz'))
  have : z / (δ + z) - z' / (δ + z') = δ * (z - z') / ((δ + z) * (δ + z')) := by field_simp; ring
  rw [this, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]

theorem cube_sub {x y : ℂ} {q : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hx' : ‖x‖ ≤ q) (hy' : ‖y‖ ≤ q) : ‖x ^ 3 - y ^ 3‖ ≤ 3 * q * ‖x - y‖ := by
  have e : x ^ 3 - y ^ 3 = (x * x + x * y + y * y) * (x - y) := by ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul]
  have := norm_nonneg x
  have := norm_nonneg y
  nlinarith

/-! ### The function `ζ` -/

theorem zeta_re {w : ℝ} (ξ : ℝ) : 0 ≤ (zeta w ξ).re := by
  unfold zeta
  split_ifs
  · rw [Complex.ofReal_re]; positivity
  · simp

theorem norm_zeta_sq {w : ℝ} (hw : 0 ≤ w) (ξ : ℝ) : ‖zeta w ξ‖ ^ 2 = |(4 * Real.pi * ξ) ^ 2 - w ^ 2| := by
  unfold zeta
  split_ifs with h
  · have : (4 * Real.pi * ξ) ^ 2 ≤ w ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith), abs_of_nonpos (by linarith)]; ring
  · push Not at h
    have h2 : w ^ 2 ≤ (4 * Real.pi * ξ) ^ 2 := by rw [← sq_abs (4 * Real.pi * ξ)]; exact pow_le_pow_left₀ hw h.le 2
    have h3 : ξ ≠ 0 := by rintro rfl; simp at h; linarith
    have h4 : ‖((SignType.sign ξ : ℝ) : ℂ)‖ = 1 := by
      rcases lt_or_gt_of_ne h3 with h | h <;> simp [h]
    rw [norm_mul, norm_mul, h4, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul, sq_abs, Real.sq_sqrt (by linarith),
      abs_of_nonneg (by linarith)]

/-- The three pieces of the line. -/
def Piece (w ξ η : ℝ) : Prop :=
  (|4 * Real.pi * ξ| ≤ w ∧ |4 * Real.pi * η| ≤ w) ∨ (w ≤ 4 * Real.pi * ξ ∧ w ≤ 4 * Real.pi * η) ∨ (4 * Real.pi * ξ ≤ -w ∧ 4 * Real.pi * η ≤ -w)

theorem zeta_mid {w ξ : ℝ} (h : |4 * Real.pi * ξ| ≤ w) : zeta w ξ = ‖zeta w ξ‖ * 1 := by
  unfold zeta
  rw [ite_eq_left h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]

theorem zeta_right {w ξ : ℝ} (hw : 0 ≤ w) (h : w ≤ 4 * Real.pi * ξ) : zeta w ξ = ‖zeta w ξ‖ * Complex.I := by
  have hpi := Real.pi_pos
  rcases h.eq_or_lt with h | h
  · have : zeta w ξ = 0 := by
      have := norm_zeta_sq hw ξ
      rw [← h] at this; simpa using this
    simp [this]
  · have h0 : 0 < ξ := by by_contra h0; push Not at h0; nlinarith [mul_nonneg hpi.le (neg_nonneg.2 h0)]
    have : ¬ |4 * Real.pi * ξ| ≤ w := not_le.2 (h.trans_le (le_abs_self _))
    unfold zeta
    rw [ite_eq_right this]
    simp [h0, abs_of_nonneg, Real.sqrt_nonneg, mul_comm]

theorem zeta_left {w ξ : ℝ} (hw : 0 ≤ w) (h : 4 * Real.pi * ξ ≤ -w) : zeta w ξ = ‖zeta w ξ‖ * (-Complex.I) := by
  have hpi := Real.pi_pos
  rcases h.eq_or_lt with h | h
  · have : zeta w ξ = 0 := by
      have := norm_zeta_sq hw ξ
      rw [h] at this; simpa using this
    simp [this]
  · have h0 : ξ < 0 := by by_contra h0; push Not at h0; nlinarith [mul_nonneg hpi.le h0]
    have : ¬ |4 * Real.pi * ξ| ≤ w := not_le.2 ((lt_neg_of_lt_neg h).trans_le (neg_le_abs _))
    unfold zeta
    rw [ite_eq_right this]
    simp [h0, abs_of_nonneg, Real.sqrt_nonneg, mul_comm]

theorem zeta_sub {w : ℝ} (hw : 0 ≤ w) {ξ η : ℝ} (h : Piece w ξ η) :
    ‖zeta w ξ - zeta w η‖ * (‖zeta w ξ‖ + ‖zeta w η‖) ≤ 16 * Real.pi ^ 2 * (|ξ - η| * (|ξ| + |η|)) := by
  have key : ∃ e : ℂ, ‖e‖ = 1 ∧ zeta w ξ = ‖zeta w ξ‖ * e ∧ zeta w η = ‖zeta w η‖ * e := by
    rcases h with h | h | h
    · exact ⟨1, by simp, zeta_mid h.1, zeta_mid h.2⟩
    · exact ⟨Complex.I, by simp, zeta_right hw h.1, zeta_right hw h.2⟩
    · exact ⟨-Complex.I, by simp, zeta_left hw h.1, zeta_left hw h.2⟩
  obtain ⟨e, he, h1, h2⟩ := key
  have h3 : ‖zeta w ξ - zeta w η‖ = |‖zeta w ξ‖ - ‖zeta w η‖| := by
    conv_lhs => rw [h1, h2]
    rw [← sub_mul, norm_mul, he, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h4 : 0 ≤ ‖zeta w ξ‖ + ‖zeta w η‖ := by positivity
  calc _ = |‖zeta w ξ‖ ^ 2 - ‖zeta w η‖ ^ 2| := by
        rw [h3, show ‖zeta w ξ‖ ^ 2 - ‖zeta w η‖ ^ 2 = (‖zeta w ξ‖ - ‖zeta w η‖) * (‖zeta w ξ‖ + ‖zeta w η‖) by ring, abs_mul, abs_of_nonneg h4]
    _ ≤ |((4 * Real.pi * ξ) ^ 2 - w ^ 2) - ((4 * Real.pi * η) ^ 2 - w ^ 2)| := by
        rw [norm_zeta_sq hw, norm_zeta_sq hw]; exact abs_abs_sub_abs_le _ _
    _ = 16 * Real.pi ^ 2 * (|ξ - η| * |ξ + η|) := by
        rw [← abs_mul, ← abs_of_nonneg (by positivity : 0 ≤ 16 * Real.pi ^ 2), ← abs_mul]
        congr 1; ring
    _ ≤ _ := by gcongr; exact abs_add_le _ _

/-! ### The Lipschitz bound -/

theorem flat_norm {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : ‖flat δ w ξ‖ ≤ 1 := by
  rw [flat, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_quot_le_one hδ (zeta_re ξ))

theorem flat_piece {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ) {ξ η : ℝ} (h : Piece w ξ η) :
    ‖flat δ w ξ - flat δ w η‖ ≤ 24 * Real.pi * (δ + w) / δ ^ 2 * |ξ - η| := by
  have hpi := Real.pi_pos
  have hz := zeta_re (w := w) ξ
  have hz' := zeta_re (w := w) η
  have hs := zeta_sub hw h
  have n1 := norm_zeta_sq hw ξ
  have n2 := norm_zeta_sq hw η
  have l1 := le_norm_add hδ.le hz
  have l2 := le_norm_add hδ.le hz'
  have m1 := norm_le_norm_add hδ.le hz
  have m2 := norm_le_norm_add hδ.le hz'
  have q := quot_sub hδ hz hz'
  have a0 := norm_nonneg (zeta w ξ)
  have b0 := norm_nonneg (zeta w η)
  have x1 : ‖zeta w ξ / (δ + zeta w ξ)‖ ≤ (‖zeta w ξ‖ + ‖zeta w η‖) / δ := by
    rw [norm_div]; exact div_le_div₀ (by positivity) (by linarith) hδ l1
  have x2 : ‖zeta w η / (δ + zeta w η)‖ ≤ (‖zeta w ξ‖ + ‖zeta w η‖) / δ := by
    rw [norm_div]; exact div_le_div₀ (by positivity) (by linarith) hδ l2
  have c := cube_sub (norm_quot_le_one hδ hz) (norm_quot_le_one hδ hz') x1 x2
  rw [q] at c
  have pb : ∀ x : ℝ, ‖zeta w x‖ ^ 2 = |(4 * Real.pi * x) ^ 2 - w ^ 2| → ‖zeta w x‖ ≤ ‖(δ : ℂ) + zeta w x‖ → 4 * Real.pi * |x| ≤ ‖(δ : ℂ) + zeta w x‖ + w := by
    intro x hx hx'
    have h1 : (4 * Real.pi * x) ^ 2 ≤ (‖(δ : ℂ) + zeta w x‖ + w) ^ 2 := by
      have := le_abs_self ((4 * Real.pi * x) ^ 2 - w ^ 2)
      nlinarith [norm_nonneg (zeta w x), mul_nonneg (norm_nonneg ((δ : ℂ) + zeta w x)) hw]
    have := abs_le_of_sq_le_sq h1 (by positivity)
    rw [← abs_of_pos (by positivity : 0 < 4 * Real.pi), ← abs_mul]; exact this
  have p1 := pb ξ n1 m1
  have p2 := pb η n2 m2
  unfold flat
  refine c.trans ?_
  set N := ‖(δ : ℂ) + zeta w ξ‖
  set N' := ‖(δ : ℂ) + zeta w η‖
  have hN : 0 < N := hδ.trans_le l1
  have hN' : 0 < N' := hδ.trans_le l2
  have t0 := abs_nonneg (ξ - η)
  have s1 : 4 * Real.pi * (|ξ| + |η|) * δ ^ 2 ≤ 2 * (δ + w) * (N * N') := by
    have r1 : N * δ ≤ N * N' := by gcongr
    have r2 : δ * N' ≤ N * N' := by gcongr
    have r3 : δ * δ ≤ N * N' := by gcongr
    have : 4 * Real.pi * (|ξ| + |η|) * δ ^ 2 ≤ (N + N' + 2 * w) * δ ^ 2 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left r1 hδ.le, mul_le_mul_of_nonneg_left r2 hδ.le, mul_le_mul_of_nonneg_left r3 hw]
  calc _ = 3 * (‖zeta w ξ - zeta w η‖ * (‖zeta w ξ‖ + ‖zeta w η‖)) / (N * N') := by field_simp
    _ ≤ 3 * (16 * Real.pi ^ 2 * (|ξ - η| * (|ξ| + |η|))) / (N * N') := by gcongr
    _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 12 * Real.pi * |ξ - η|)
        linarith

theorem glue_one {F : ℝ → ℂ} {Q c : ℝ} {P : ℝ → Prop} (hc : P c) (h1 : ∀ x y, P x → P y → x ≤ c → y ≤ c → ‖F x - F y‖ ≤ Q * |x - y|)
    (h2 : ∀ x y, P x → P y → c ≤ x → c ≤ y → ‖F x - F y‖ ≤ Q * |x - y|) (x y : ℝ) (hx : P x) (hy : P y) : ‖F x - F y‖ ≤ Q * |x - y| := by
  have key : ∀ x y, P x → P y → x ≤ c → c ≤ y → ‖F x - F y‖ ≤ Q * |x - y| := fun x y hx hy h h' => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F c) _).trans ?_
    refine (add_le_add (h1 x c hx hc h le_rfl) (h2 c y hc hy le_rfl h')).trans (le_of_eq ?_)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  rcases le_total x c with h | h <;> rcases le_total y c with h' | h'
  · exact h1 x y hx hy h h'
  · exact key x y hx hy h h'
  · rw [norm_sub_rev, abs_sub_comm]; exact key y x hy hx h' h
  · exact h2 x y hx hy h h'

/-- A bound on the three pieces holds on the line. -/
theorem glue {F : ℝ → ℂ} {Q w : ℝ} (hw : 0 ≤ w) (h : ∀ x y, Piece w x y → ‖F x - F y‖ ≤ Q * |x - y|) (x y : ℝ) : ‖F x - F y‖ ≤ Q * |x - y| := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have e1 : ∀ x, w / (4 * Real.pi) ≤ x ↔ w ≤ 4 * Real.pi * x := fun x => by rw [div_le_iff₀ hpi, mul_comm x]
  have e2 : ∀ x, x ≤ w / (4 * Real.pi) ↔ 4 * Real.pi * x ≤ w := fun x => by rw [le_div_iff₀ hpi, mul_comm x]
  have e3 : ∀ x, -w / (4 * Real.pi) ≤ x ↔ -w ≤ 4 * Real.pi * x := fun x => by rw [div_le_iff₀ hpi, mul_comm x]
  have e4 : ∀ x, x ≤ -w / (4 * Real.pi) ↔ 4 * Real.pi * x ≤ -w := fun x => by rw [le_div_iff₀ hpi, mul_comm x]
  refine glue_one (P := fun _ => True) (c := -w / (4 * Real.pi)) trivial (fun x y _ _ hx hy => h x y (.inr (.inr ⟨(e4 x).1 hx, (e4 y).1 hy⟩)))
    (fun x y _ _ hx hy => ?_) x y trivial trivial
  refine glue_one (P := fun x => -w / (4 * Real.pi) ≤ x) (c := w / (4 * Real.pi)) (by gcongr; linarith) (fun x y hx hy hx' hy' => ?_)
    (fun x y _ _ hx hy => h x y (.inr (.inl ⟨(e1 x).1 hx, (e1 y).1 hy⟩))) x y hx hy
  exact h x y (.inl ⟨abs_le.2 ⟨(e3 x).1 hx, (e2 x).1 hx'⟩, abs_le.2 ⟨(e3 y).1 hy, (e2 y).1 hy'⟩⟩)

theorem flat_lip {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ) (ξ η : ℝ) :
    ‖flat δ w ξ - flat δ w η‖ ≤ 24 * Real.pi * (δ + w) / δ ^ 2 * |ξ - η| :=
  glue hw (fun _ _ => flat_piece hw hδ) ξ η

theorem outer_lip {w δ : ℝ} (hw : 0 ≤ w) (hδ : 0 < δ) (ξ η : ℝ) :
    ‖outer w (flat δ w) ξ - outer w (flat δ w) η‖ ≤ 24 * Real.pi * (δ + w) / δ ^ 2 * |ξ - η| := by
  refine glue hw (fun x y h => ?_) ξ η
  have e : ∀ x, w ≤ |4 * Real.pi * x| → outer w (flat δ w) x = flat δ w x := fun x hx => by
    unfold outer
    split_ifs with h
    · rfl
    · have h1 : |4 * Real.pi * x| = w := le_antisymm (not_lt.1 h) hx
      have : zeta w x = 0 := by
        have := norm_zeta_sq hw x
        rw [← sq_abs (4 * Real.pi * x), h1] at this; simpa using this
      simp [flat, this]
  have hp := h
  rcases h with h | h | h
  · simp only [outer, ite_eq_right (not_lt.2 h.1), ite_eq_right (not_lt.2 h.2), sub_zero, norm_zero]; positivity
  · rw [e x (h.1.trans (le_abs_self _)), e y (h.2.trans (le_abs_self _))]; exact flat_piece hw hδ hp
  · rw [e x ((le_neg_of_le_neg h.1).trans (neg_le_abs _)), e y ((le_neg_of_le_neg h.2).trans (neg_le_abs _))]; exact flat_piece hw hδ hp

end HalfStrip.FreeTail.Mul
