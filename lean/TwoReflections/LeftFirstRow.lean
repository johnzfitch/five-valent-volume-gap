/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the first moment under one shift, on the grid.

`u = J + m + n` and `v = J + m - n` are integers; the first row of the moments is `t = (|u| + |v|) / 2`. A shift changes `u` to `u + 2` and keeps `v`.
`first_step` collects `start_up`, `start_stay` and `start_down` in one formula.
-/
import TwoReflections.LeftFamShift
import TwoReflections.LeftStart

namespace TwoReflections.Left

open Complex

variable {S : ℕ} {m dn i k u v : ℤ} {g : Fun} {x s : ℂ}

lemma IsLeft.rowFinite {R : ℕ} (h : IsLeft S m dn R x g) : RowFinite g := fun k =>
  (Set.finite_Icc (0 : ℤ) (k + S + 1)).subset fun i hi => by
    rw [Function.mem_support] at hi
    have h1 : OnGrid S m dn i k := by by_contra h2; exact hi (h.support i k h2)
    unfold OnGrid at h1
    rw [Set.mem_Icc]
    grind

/-- The operators vanish on the left of the wall `ℓ = |m|`. -/
lemma op_wall (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hm : m ≤ 0) (hi : i < |m|) :
    opM (off S) (S / 2) m (dn / 2) g i k = 0 ∧ opC (off S) (S / 2) m (dn / 2) g i k = 0 := by
  have z : ∀ i' k', i' < |m| → g i' k' = 0 := fun i' k' h => hs _ _ fun h1 => absurd h1.1 (not_le.2 h)
  by_cases h : i + 1 = |m|
  · have e : (i : ℂ) + 1 + m = 0 := by
      have : i + 1 + m = 0 := by rw [h, abs_of_nonpos hm]; ring
      exact_mod_cast this
    exact ⟨by rw [opM, mE_zero (.inl e), z (i - 1) k (by omega), z i (k - 1) hi, z i (k + 1) hi]; ring,
      by rw [opC, cNE_zero (.inl e), cSE_zero (.inr (.inl e)), z (i - 1) _ (by omega), z i k hi, z (i - 1) _ (by omega)]; ring⟩
  · exact ⟨by rw [opM, z (i + 1) k (by omega), z (i - 1) k (by omega), z i (k - 1) hi, z i (k + 1) hi]; ring,
      by rw [opC, z (i + 1) _ (by omega), z (i + 1) _ (by omega), z (i - 1) _ (by omega), z i k hi, z (i - 1) _ (by omega)]; ring⟩

/-- The three-term equation of the moments on the grid. -/
theorem mom_rec (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn S x g) (hm : m ≤ 0) (hs : s * s = 1) (hk : |dn| ≤ 2 * k + S % 2) (hk' : (S : ℤ) ≤ 2 * |m| + (2 * k + S % 2)) :
    lower (S / 2) m (dn / 2) (off S + k) * moment s g (k - 1) + middle (S / 2) m (dn / 2) (off S + k) * moment s g k +
      upper (S / 2) m (dn / 2) (off S + k) * moment s g (k + 1) = (S / 2 - s * x) ^ 2 * moment s g k := by
  have t0 : 2 * (off S + k) + 1 ≠ 0 := by
    rw [snd_eq (S := S) (k := k) rfl]
    intro h0
    have : ((2 * k + S % 2 + 1 : ℤ) : ℂ) = 0 := by push_cast at h0 ⊢; linear_combination h0
    have := Int.cast_eq_zero.1 this
    have := abs_nonneg dn
    omega
  have key : ∀ i, opC (off S) (S / 2) m (dn / 2) g i k = ((S / 2) ^ 2 + x ^ 2) * g i k ∧ opM (off S) (S / 2) m (dn / 2) g i k = 2 * (S / 2) * x * g i k := fun i => by
    by_cases hon : OnGrid S m dn i k
    · exact ⟨h.eqC i k hon, by rw [h.eqM i k hon]; ring⟩
    · rw [h.support i k hon, mul_zero, mul_zero]
      by_cases hi : |m| ≤ i
      · exact (op_off hpar h.support hon (.inl hm) (.inr hk) (by omega)).symm
      · exact (op_wall h.support hm (not_le.1 hi)).symm
  exact moment_eq hs h.rowFinite t0 (fun i => (key i).1) fun i => (key i).2

/-- The numbers `u`, `v` and the first row. -/
structure Row (S : ℕ) (m dn u v k : ℤ) : Prop where
  hu : 2 * u = S + 2 * m + dn
  hv : 2 * v = S + 2 * m - dn
  hk : 2 * k + S % 2 = |u| + |v|

lemma Row.grid (h : Row S m dn u v k) (hm : m ≤ 0) : |dn| ≤ 2 * k + S % 2 ∧ (S : ℤ) ≤ 2 * |m| + (2 * k + S % 2) := by
  obtain ⟨h1, h2, h3⟩ := h; constructor <;> grind

/-- Below the first row the moments vanish if the larger one of the two numbers is negative. -/
lemma Row.below (h : Row S m dn u v k) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) (hm : m ≤ 0) (hu : u < 0) {k' : ℤ} (hk : k' < k) : moment s g k' = 0 := by
  have : ∀ i, g i k' = 0 := fun i => hs i k' fun h1 => by
    obtain ⟨h1, h2, h3⟩ := h
    unfold OnGrid at *
    grind
  simp [moment, this]

/-- The moment of the shifted function does not see the cut. -/
lemma mom_cut (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn S x g) (hm : m + 1 ≤ 0) (h' : Row S (m + 1) (dn + 2) (u + 2) v k) :
    moment s (cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g)) k = moment s (shift (off S) (S / 2) g) k := by
  obtain ⟨g1, g2⟩ := h'.grid hm
  refine finsum_congr fun i => ?_
  congr 1
  by_cases hi : |m + 1| ≤ i
  · exact cut_shift_far hpar h.support hi g1 (by omega)
  · rw [cut_off fun h1 => hi h1.1]
    have z : ∀ i' k', i' < |m| → g i' k' = 0 := fun i' k' h1 => h.support _ _ fun h2 => absurd h2.1 (not_le.2 h1)
    rw [abs_of_nonpos hm] at hi
    have hm' : |m| = -m := abs_of_nonpos (by omega)
    rw [shift, z (i + 1) _ (by omega), z (i + 1) _ (by omega), z (i - 1) _ (by omega), z i k (by omega), z (i - 1) _ (by omega)]
    ring

/-- The factor of the first moment, as a function of `y = r - s x`. -/
noncomputable def stepQ (S : ℕ) (u : ℤ) (y : ℂ) : ℂ :=
  if 0 ≤ u then stepPoly (S / 2) u y * stepPoly (S / 2) (-u - 2) y else if u = -1 then stepPoly (S / 2) (-1) y else 1

/-- **The first moment under one shift.** -/
theorem first_step (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (hm : m + 1 ≤ 0) {k' : ℤ} (h : Row S m dn u v k) (h' : Row S (m + 1) (dn + 2) (u + 2) v k') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (x : ℂ) (g : Fun) (s : ℂ), s * s = 1 → IsLeft S m dn S x g →
      moment s (cut S (m + 1) (dn + 2) (shift (off S) (S / 2) g)) k' = c * stepQ S u (S / 2 - s * x) * moment s g k := by
  have ne : ∀ {z : ℂ} (c : ℤ), z = c / 2 → 0 < c → z ≠ 0 := fun c h1 h2 => half_pos_ne h1 h2
  have hk := h.hk
  have hu := h.hu
  have hv := h.hv
  have hk' := h'.hk
  have T := snd_eq (S := S) (k := k) hk
  have cu : (2 : ℂ) * u = S + 2 * m + dn := by exact_mod_cast hu
  have cv : (2 : ℂ) * v = S + 2 * m - dn := by exact_mod_cast hv
  obtain ⟨gr1, gr2⟩ := h.grid (by omega)
  rcases lt_trichotomy u (-1) with h1 | h1 | h1
  · -- down
    have ek : k' = k - 1 := by grind
    refine ⟨-(2 * (off S + k + S / 2)) / (2 * (off S + k) - 1), div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero ?_)) ?_, fun x g s hs hg => ?_⟩
    · exact ne (|u| + |v| + S) (by rw [T]; push_cast; ring) (by grind)
    · exact ne (2 * (|u| + |v|) - 2) (by rw [T]; push_cast; ring) (by grind)
    · rw [mom_cut hpar hg hm h', ek, stepQ, ite_eq_right (by omega), ite_eq_right (by omega), mul_one]
      exact start_down hs hg.rowFinite rfl (ne (2 * (|u| + |v|) - 2) (by rw [T]; push_cast; ring) (by grind)) (h.below hg.support (by omega) (by omega) (by omega))
        (h.below hg.support (by omega) (by omega) (by omega))
  · -- stay
    subst h1
    have ek : k' = k := by grind
    have hT0 : off S + k ≠ 0 := ne (|(-1 : ℤ)| + |v|) T (by grind)
    refine ⟨-2 / (off S + k), div_ne_zero (by norm_num) hT0, fun x g s hs hg => ?_⟩
    have R := mom_rec (s := s) hpar hg (by omega) hs gr1 gr2
    have z := h.below (s := s) hg.support (by omega) (by norm_num) (sub_one_lt k)
    rw [z, mul_zero, zero_add] at R
    rw [mom_cut hpar hg hm h', ek, stepQ, ite_eq_right (by norm_num), ite_eq_left rfl]
    have hTL : ((dn : ℂ) / 2 = -(off S + k) ∧ (S : ℂ) / 2 + m = off S + k - 1) ∨ ((dn : ℂ) / 2 = off S + k - 1 ∧ (S : ℂ) / 2 + m = -(off S + k)) := by
      rw [T]
      rcases le_total 0 v with hv0 | hv0
      · left
        rw [abs_of_nonneg hv0]
        push_cast at cu ⊢
        constructor
        · linear_combination (cv - cu) / 4
        · linear_combination (-cu - cv) / 4
      · right
        rw [abs_of_nonpos hv0]
        push_cast at cu ⊢
        constructor
        · linear_combination (cv - cu) / 4
        · linear_combination (-cu - cv) / 4
    rw [start_stay (T := off S + k) (y := S / 2 - s * x) hs hg.rowFinite rfl hTL (ne (2 * (|(-1 : ℤ)| + |v|) + 2) (by rw [T]; push_cast; ring) (by grind)) hT0 z R, stepPoly]
    push_cast
    field_simp
    ring
  · -- up
    have ek : k' = k + 1 := by grind
    have hu0 : 0 ≤ u := by omega
    -- the other number
    set L : ℂ := u - (off S + k) with hL
    have eL : L = ((u - |v| : ℤ) : ℂ) / 2 := by rw [hL, T, abs_of_nonneg hu0]; push_cast; ring
    have eT : off S + k = ((u + |v| : ℤ) : ℂ) / 2 := by rw [T, abs_of_nonneg hu0]
    have p1 : 2 * (off S + k) + 1 ≠ 0 := ne (2 * (u + |v|) + 2) (by rw [eT]; push_cast; ring) (by grind)
    have p2 : 2 * (off S + k) + 3 ≠ 0 := ne (2 * (u + |v|) + 6) (by rw [eT]; push_cast; ring) (by grind)
    have p3 : off S + k + 1 ≠ 0 := ne (u + |v| + 2) (by rw [eT]; push_cast; ring) (by grind)
    have p4 : off S + k + 1 + S / 2 ≠ 0 := ne (u + |v| + 2 + S) (by rw [eT]; push_cast; ring) (by grind)
    have p5 : off S + k + 1 + L ≠ 0 := ne (2 * u + 2) (by rw [hL]; push_cast; ring) (by grind)
    have p6 : off S + k + 2 + L ≠ 0 := ne (2 * u + 4) (by rw [hL]; push_cast; ring) (by grind)
    refine ⟨-4 / ((off S + k + 1) * (off S + k + 1 + S / 2) * (off S + k + 1 + L) * (off S + k + 2 + L)),
      div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero p3 p4) p5) p6), fun x g s hs hg => ?_⟩
    have hTL : (off S + k = (dn : ℂ) / 2 ∧ L = S / 2 + m) ∨ (off S + k = S / 2 + m ∧ L = (dn : ℂ) / 2) := by
      rw [eT, eL]
      rcases le_total 0 v with hv0 | hv0
      · right
        rw [abs_of_nonneg hv0]
        push_cast
        constructor
        · linear_combination (cu + cv) / 4
        · linear_combination (cu - cv) / 4
      · left
        rw [abs_of_nonpos hv0]
        push_cast
        constructor
        · linear_combination (cu - cv) / 4
        · linear_combination (cu + cv) / 4
    have R := mom_rec (s := s) hpar hg (by omega) hs gr1 gr2
    have R1 := mom_rec (s := s) (k := k + 1) hpar hg (by omega) hs (by omega) (by omega)
    have l0 : lower (S / 2) m (dn / 2) (off S + k) = 0 := by
      rw [lower]
      rcases hTL with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [show off S + k - (dn : ℂ) / 2 = 0 by linear_combination h2]; ring
      · rw [show off S + k - ((S : ℂ) / 2 + m) = 0 by linear_combination h2]; ring
    rw [l0, zero_mul, zero_add] at R
    have e1 : off S + ((k + 1 : ℤ) : ℂ) = off S + k + 1 := by push_cast; ring
    rw [e1, add_sub_cancel_right] at R1
    rw [mom_cut hpar hg hm h', ek, stepQ, ite_eq_left hu0, start_up (T := off S + k) (L := L) (y := S / 2 - s * x) hs hg.rowFinite rfl hTL p1 p2 p3 p4 p5 p6 R R1]
    have e2 : (off S + k + L : ℂ) = u := by rw [hL]; ring
    rw [e2, stepPoly, stepPoly]
    push_cast
    field_simp
    ring

end TwoReflections.Left
