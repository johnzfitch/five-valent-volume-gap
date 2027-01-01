/-
The weights, the factors `R` and the ground state, compared with powers of `1 + i`.
-/
import PairingMeasurements.BoxBounds
import PairingMeasurements.SectorModel

namespace PairingMeasurements.Box

open Finset Radial SectorRow

lemma prod_mono_real {s : Finset ℕ} {f g : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (h a (mem_insert_self a s)) (ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi))
      (prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)) ((h0 a (mem_insert_self a s)).trans (h a (mem_insert_self a s)))

/-- The weight below the upper end. -/
noncomputable def wt (al be : ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ range i, ((al + 1 + j + al) * (al + 1 + j + be) * (al + 1 + j + 1 / 2)) / ((al + 1 + j + -al) * (al + 1 + j + -be) * (al + 1 + j + -(1 / 2)))

/-- The factor of the weight at the upper end. -/
noncomputable def yt (al A C : ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, ((A - (al + 1 + j)) * (C + (al + 1 + j))) / ((A + (al + 1 + j)) * (C - (al + 1 + j)))

/-- The ratio `z_i / z_0`. -/
noncomputable def zt (al s : ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, (al + 1 + j + -s) / (al + 1 + j + s)

/-- The parameter of the ground state. -/
noncomputable def sg (D : Dat) : ℝ := (D.al + D.be + 1) / 2

lemma sg_lt (D : Dat) : sg D < D.al + 1 ∧ D.be < sg D ∧ 0 ≤ sg D := by
  have := abs_le.1 D.hbe
  have := D.al_nonneg
  unfold sg; refine ⟨?_, ?_, ?_⟩ <;> linarith

variable (D : Dat)

lemma wgt_eq {i : ℕ} (hi : i < D.n) : wgt D i = wt D.al D.be i * yt D.al D.A D.C i := by
  induction i with
  | zero => simp [wgt, wt, yt]
  | succ i ih =>
    have h0 := D.al_nonneg
    have hb := abs_le.1 D.hbe
    have hC := D.hC
    have hi' : (i : ℝ) + 1 < D.n := by exact_mod_cast hi
    have hi0 := i.cast_nonneg (α := ℝ)
    have w1 : wt D.al D.be (i + 1) = wt D.al D.be i * (((D.al + 1 + i + D.al) * (D.al + 1 + i + D.be) * (D.al + 1 + i + 1 / 2)) / ((D.al + 1 + i + -D.al) * (D.al + 1 + i + -D.be) * (D.al + 1 + i + -(1 / 2)))) := prod_range_succ _ _
    have w2 : yt D.al D.A D.C (i + 1) = yt D.al D.A D.C i * (((D.A - (D.al + 1 + i)) * (D.C + (D.al + 1 + i))) / ((D.A + (D.al + 1 + i)) * (D.C - (D.al + 1 + i)))) := prod_range_succ _ _
    rw [wgt, ih (by omega), w1, w2]
    have e : D.cb (D.ell i) / D.ca (D.ell (i + 1)) = ((D.al + 1 + i + D.al) * (D.al + 1 + i + D.be) * (D.al + 1 + i + 1 / 2)) / ((D.al + 1 + i + -D.al) * (D.al + 1 + i + -D.be) * (D.al + 1 + i + -(1 / 2))) *
        (((D.A - (D.al + 1 + i)) * (D.C + (D.al + 1 + i))) / ((D.A + (D.al + 1 + i)) * (D.C - (D.al + 1 + i)))) := by
      have e1 : D.ell i = D.al + 1 + i - 1 := by unfold Dat.ell; ring
      have e2 : D.ell (i + 1) = D.al + 1 + i := by unfold Dat.ell; push_cast; ring
      have hA : D.al + 1 + i < D.A := by unfold Dat.A; linarith
      have hC' : D.A ≤ D.C := hC
      rw [e1, e2]
      generalize hL : D.al + 1 + (i : ℝ) = L at *
      have a1 : L + -D.al ≠ 0 := by linarith
      have a2 : L + -D.be ≠ 0 := by linarith
      have a3 : L + -(1 / 2) ≠ 0 := by linarith
      have a4 : D.A + L ≠ 0 := by linarith
      have a5 : D.C - L ≠ 0 := by linarith
      have a6 : L ≠ 0 := by linarith
      have a7 : 2 * L + 1 ≠ 0 := by linarith
      have a8 : 2 * (L - 1) + 1 ≠ 0 := by linarith
      have a9 : L - D.al ≠ 0 := by linarith
      have a10 : L - D.be ≠ 0 := by linarith
      unfold Dat.cb Dat.ca
      rw [show L - 1 + 1 = L by ring, show 2 * (L - 1) + 1 = 2 * (L + -(1 / 2)) by ring, show 2 * L + 1 = 2 * (L + 1 / 2) by ring, ← sub_eq_add_neg L D.al, ← sub_eq_add_neg L D.be]
      have a11 : L + 1 / 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [e]; ring

lemma z_succ {i : ℕ} (hi : i < D.n) (s : ℝ) : D.z (i + 1) s * (D.al + 1 + i + s) = D.z i s * (D.al + 1 + i + -s) := by
  unfold Dat.z
  rw [prod_range_succ, prod_eq_prod_Ico_succ_bot hi]; ring

lemma z_eq {s : ℝ} (hs : 0 ≤ s) {i : ℕ} (hi : i ≤ D.n) : D.z i s = D.z 0 s * zt D.al s i := by
  induction i with
  | zero => simp [zt]
  | succ i ih =>
    have h0 := D.al_nonneg
    have hi0 := i.cast_nonneg (α := ℝ)
    have h1 := z_succ D (show i < D.n by omega) s
    have h2 : D.al + 1 + i + s ≠ 0 := by linarith
    rw [zt, prod_range_succ, ← zt, ← mul_assoc, ← ih (by omega), ← mul_div_assoc, eq_div_iff h2, h1]

section Bounds

variable {al be : ℝ} (hbe : |be| ≤ al)
include hbe

lemma wt_pos (i : ℕ) : 0 < wt al be i := by
  have hb := abs_le.1 hbe
  refine prod_pos fun j _ => ?_
  have := j.cast_nonneg (α := ℝ)
  refine div_pos (mul_pos (mul_pos ?_ ?_) ?_) (mul_pos (mul_pos ?_ ?_) ?_) <;> linarith

lemma zt_pos (i : ℕ) : 0 < zt al ((al + be + 1) / 2) i := by
  have hb := abs_le.1 hbe
  refine prod_pos fun j _ => ?_
  have := j.cast_nonneg (α := ℝ)
  refine div_pos ?_ ?_ <;> linarith

lemma wt_step : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, |Real.log (wt al be (j + 1)) - Real.log (wt al be j) - (2 * al + 2 * be + 1) / (j + 1)| ≤ K / (j + 1) ^ 2 := by
  have hb := abs_le.1 hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  let E : ℝ → ℝ := fun x => 2 * x ^ 2 + |x| * al
  have hE : ∀ x, 0 ≤ E x := fun x => by positivity
  refine ⟨E al + E be + E (1 / 2) + E (-al) + E (-be) + E (-(1 / 2)), by linarith [hE al, hE be, hE (1 / 2), hE (-al), hE (-be), hE (-(1 / 2))], fun j => ?_⟩
  have hj := j.cast_nonneg (α := ℝ)
  have hw := wt_pos hbe j
  have p1 : 0 < al + 1 + j + al := by linarith
  have p2 : 0 < al + 1 + j + be := by linarith
  have p3 : 0 < al + 1 + j + 1 / 2 := by linarith
  have p4 : 0 < al + 1 + j + -al := by linarith
  have p5 : 0 < al + 1 + j + -be := by linarith
  have p6 : 0 < al + 1 + j + -(1 / 2) := by linarith
  have a1 := log_shift hal (j := j) (x := al) (by linarith)
  have a2 := log_shift hal (j := j) (x := be) (by linarith)
  have a3 := log_shift hal (j := j) (x := 1 / 2) (by linarith)
  have a4 := log_shift hal (j := j) (x := -al) (by linarith)
  have a5 := log_shift hal (j := j) (x := -be) (by linarith)
  have a6 := log_shift hal (j := j) (x := -(1 / 2)) (by linarith)
  rw [wt, prod_range_succ, ← wt, Real.log_mul hw.ne' (by positivity), Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) p3.ne', Real.log_mul p1.ne' p2.ne',
    Real.log_mul (by positivity) p6.ne', Real.log_mul p4.ne' p5.ne']
  rw [abs_le] at *
  simp only [E, add_div] at *
  constructor
  · linear_combination a1.1 + a2.1 + a3.1 + a4.2 + a5.2 + a6.2
  · linear_combination a1.2 + a2.2 + a3.2 + a4.1 + a5.1 + a6.1

lemma wt_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |Real.log (wt al be i) - (2 * al + 2 * be + 1) * Real.log (1 + i)| ≤ K := by
  obtain ⟨K, h0, h1⟩ := wt_step hbe
  refine ⟨2 * K + |2 * al + 2 * be + 1|, by positivity, fun i => ?_⟩
  have h := pow_bounds (X := wt al be) (n := i) h0 fun j _ => h1 j
  rwa [show wt al be 0 = 1 by simp [wt], Real.log_one, sub_zero] at h

lemma zt_step : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, |Real.log (zt al ((al + be + 1) / 2) (j + 1)) - Real.log (zt al ((al + be + 1) / 2) j) - -(al + be + 1) / (j + 1)| ≤ K / (j + 1) ^ 2 := by
  have hb := abs_le.1 hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  set s := (al + be + 1) / 2 with hs
  let E : ℝ → ℝ := fun x => 2 * x ^ 2 + |x| * al
  have hE : ∀ x, 0 ≤ E x := fun x => by positivity
  refine ⟨E (-s) + E s, by linarith [hE s, hE (-s)], fun j => ?_⟩
  have hj := j.cast_nonneg (α := ℝ)
  have hw := zt_pos hbe j
  rw [← hs] at hw
  have p1 : 0 < al + 1 + j + -s := by linarith
  have p2 : 0 < al + 1 + j + s := by linarith
  have a1 := log_shift hal (j := j) (x := -s) (by linarith)
  have a2 := log_shift hal (j := j) (x := s) (by linarith)
  rw [zt, prod_range_succ, ← zt, Real.log_mul hw.ne' (by positivity), Real.log_div p1.ne' p2.ne', show -(al + be + 1) = -s - s by rw [hs]; ring]
  rw [abs_le] at *
  simp only [E, add_div, sub_div] at *
  constructor
  · linear_combination a1.1 + a2.2
  · linear_combination a1.2 + a2.1

lemma zt_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, |Real.log (zt al ((al + be + 1) / 2) i) - -(al + be + 1) * Real.log (1 + i)| ≤ K := by
  obtain ⟨K, h0, h1⟩ := zt_step hbe
  refine ⟨2 * K + |-(al + be + 1)|, by positivity, fun i => ?_⟩
  have h := pow_bounds (X := zt al ((al + be + 1) / 2)) (n := i) h0 fun j _ => h1 j
  rwa [show zt al ((al + be + 1) / 2) 0 = 1 by simp [zt], Real.log_one, sub_zero] at h

end Bounds

lemma R_bounds {al : ℝ} (hal : 0 ≤ al) : ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Dat, D.al = al → ∀ i : ℕ, |Real.log (D.R i) - 2 * al * Real.log (1 + i)| ≤ K := by
  let E : ℝ → ℝ := fun x => 2 * x ^ 2 + |x| * al
  have hE : ∀ x, 0 ≤ E x := fun x => by positivity
  refine ⟨2 * (E al + E (-al)) + |2 * al|, by have := hE al; have := hE (-al); positivity, fun D hD i => ?_⟩
  have h := pow_bounds (X := D.R) (θ := 2 * al) (K := E al + E (-al)) (n := i) (by linarith [hE al, hE (-al)]) fun j _ => ?_
  · have h0 : D.R 0 = 1 := by simp [Dat.R]
    rwa [h0, Real.log_one, sub_zero] at h
  · have hj := j.cast_nonneg (α := ℝ)
    have p1 : 0 < al + 1 + j + al := by linarith
    have p2 : 0 < al + 1 + j + -al := by linarith
    have a1 := log_shift hal (j := j) (x := al) (by linarith)
    have a2 := log_shift hal (j := j) (x := -al) (by linarith)
    have e : D.ell (j + 1) = al + 1 + j := by unfold Dat.ell; rw [hD]; push_cast; ring
    rw [D.R_succ, e, hD, sub_eq_add_neg _ al, Real.log_mul (D.R_pos j).ne' (by positivity), Real.log_div p1.ne' p2.ne', show 2 * al = al - -al by ring]
    rw [abs_le] at *
    simp only [E, add_div, sub_div] at *
    constructor
    · linear_combination a1.1 + a2.2
    · linear_combination a1.2 + a2.1

/-- The factor at the upper end lies between a constant and one. -/
lemma yt_bounds {i : ℕ} (hi : i < D.n) : 0 < yt D.al D.A D.C i ∧ yt D.al D.A D.C i ≤ 1 ∧
    (D.ell i ≤ D.A / 2 → Real.exp (-(8 * (D.C - D.A) * (1 + 2 * (D.C - D.A)) * (D.ell i / D.A) ^ 2)) ≤ yt D.al D.A D.C i) := by
  have h0 := D.al_nonneg
  have hC : D.A ≤ D.C := D.hC
  have hA : D.A = D.al + D.n := rfl
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hf : ∀ j < i, 0 < ((D.A - (D.al + 1 + j)) * (D.C + (D.al + 1 + j))) / ((D.A + (D.al + 1 + j)) * (D.C - (D.al + 1 + j))) ∧
      ((D.A - (D.al + 1 + j)) * (D.C + (D.al + 1 + j))) / ((D.A + (D.al + 1 + j)) * (D.C - (D.al + 1 + j))) ≤ 1 := fun j hj => by
    have h1 : (j : ℝ) + 1 < D.n := by exact_mod_cast (by omega : j + 1 < D.n)
    have hj0 := j.cast_nonneg (α := ℝ)
    generalize hL : D.al + 1 + (j : ℝ) = L
    have a1 : 0 < D.A - L := by linarith
    have a2 : 0 < D.C - L := by linarith
    have a3 : 0 < L := by linarith
    have a4 : 0 < D.A + L := by linarith
    have a5 : 0 < D.C + L := by linarith
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    nlinarith
  refine ⟨prod_pos fun j hj => (hf j (mem_range.1 hj)).1, Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1) (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩) ⟨zero_le_one, le_rfl⟩ (fun j hj => ⟨(hf j (mem_range.1 hj)).1.le, (hf j (mem_range.1 hj)).2⟩) |>.2, fun hl => ?_⟩
  set Δ := D.C - D.A with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  have h1 : ∀ j ∈ range i, Real.exp (-(8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i)) ≤ ((D.A - (D.al + 1 + j)) * (D.C + (D.al + 1 + j))) / ((D.A + (D.al + 1 + j)) * (D.C - (D.al + 1 + j))) := fun j hj => by
    have hj' := mem_range.1 hj
    have h2 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hj'
    have hj0 := j.cast_nonneg (α := ℝ)
    have hli : D.ell i = D.al + i := rfl
    have hC' : D.C = D.A + Δ := by rw [hΔ]; ring
    generalize hL : D.al + 1 + (j : ℝ) = L
    have hL1 : L ≤ D.ell i := by rw [hli, ← hL]; linarith
    have hL0 : 0 < L := by linarith
    have hA1 : 1 ≤ D.A := by linarith
    have b1 : D.A / 2 ≤ D.A - L := by linarith
    rw [Real.exp_neg, hC']
    have b0 : 0 < D.A - L := by linarith
    have b0' : 0 < D.A + Δ - L := by linarith
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [inv_div]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have b2 : 0 < D.A - L := by linarith
    rw [div_le_iff₀ (by positivity)]
    have b3 : (D.A + L) * (D.A + Δ - L) - (D.A - L) * (D.A + Δ + L) = 2 * L * Δ := by ring
    have b4 : D.A ^ 2 / 2 ≤ (D.A - L) * (D.A + Δ + L) := by nlinarith
    have b5 : 0 ≤ 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i := by
      have := D.ell_nonneg i
      positivity
    have b6 : 2 * L * Δ ≤ 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i * (D.A ^ 2 / 2) := by
      have : 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i * (D.A ^ 2 / 2) = 4 * Δ * (1 + 2 * Δ) * D.ell i := by field_simp; ring
      rw [this]
      have c1 : L * Δ ≤ D.ell i * Δ := mul_le_mul_of_nonneg_right hL1 hΔ0
      have c2 : 0 ≤ D.ell i * Δ := mul_nonneg (hL0.le.trans hL1) hΔ0
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b4 b5]
  have h3 := prod_mono_real (fun _ _ => (Real.exp_pos (-(8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i))).le) h1
  rw [prod_const, card_range, ← Real.exp_nat_mul] at h3
  refine le_trans (Real.exp_le_exp.2 ?_) h3
  have h4 : (i : ℝ) ≤ D.ell i := le_add_of_nonneg_left h0
  have hA1 : 0 < D.A := by linarith
  have h5 : (i : ℝ) * D.ell i ≤ D.ell i ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h4 (D.ell_nonneg i)
  have h6 : (i : ℝ) * -(8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i) = -(8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * (i * D.ell i)) := by ring
  have h7 : 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * (i * D.ell i) ≤ 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i ^ 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h8 : 8 * Δ * (1 + 2 * Δ) / D.A ^ 2 * D.ell i ^ 2 = 8 * Δ * (1 + 2 * Δ) * (D.ell i / D.A) ^ 2 := by field_simp
  rw [h6]; linarith

/-- **The ground state decays like `1 / √(1 + i)`**, uniformly: the constants depend only on `α`, `β` and `C - A`. The lower bound holds in the lower half of the labels. -/
theorem omega_bounds {al be : ℝ} (hbe : |be| ≤ al) (Δ : ℝ) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ D : Dat, D.al = al → D.be = be → D.C - D.A = Δ → ∀ i < D.n,
    wgt D i * D.z i (sg D) ^ 2 ≤ c₂ / (1 + i) * D.z 0 (sg D) ^ 2 ∧ (D.ell i ≤ D.A / 2 → c₁ / (1 + i) * D.z 0 (sg D) ^ 2 ≤ wgt D i * D.z i (sg D) ^ 2) := by
  obtain ⟨K, -, hK⟩ := wt_bounds hbe
  obtain ⟨K', -, hK'⟩ := zt_bounds hbe
  refine ⟨Real.exp (-(K + 2 * K')) * Real.exp (-(4 * Δ * (1 + 2 * Δ))), Real.exp (K + 2 * K'), by positivity, by positivity, fun D h1 h2 h3 i hi => ?_⟩
  obtain ⟨y1, y2, y3⟩ := yt_bounds D hi
  have hw := wt_pos hbe i
  have hz := zt_pos hbe i
  have hi0 : (0 : ℝ) < 1 + i := by positivity
  have a1 := abs_le.1 (hK i)
  have a2 := abs_le.1 (hK' i)
  have hs : sg D = (al + be + 1) / 2 := by unfold sg; rw [h1, h2]
  set X := wt al be i * zt al ((al + be + 1) / 2) i ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have e : Real.log (X * (1 + i)) = Real.log (wt al be i) + 2 * Real.log (zt al ((al + be + 1) / 2) i) + Real.log (1 + i) := by
    rw [hX, Real.log_mul (by positivity) hi0.ne', Real.log_mul hw.ne' (by positivity), Real.log_pow]; push_cast; ring
  have b1 : X * (1 + i) ≤ Real.exp (K + 2 * K') := by
    rw [← Real.exp_log (show 0 < X * (1 + i) by positivity), e]; exact Real.exp_le_exp.2 (by linarith [a1.2, a2.2])
  have b2 : Real.exp (-(K + 2 * K')) ≤ X * (1 + i) := by
    rw [← Real.exp_log (show 0 < X * (1 + i) by positivity), e]; exact Real.exp_le_exp.2 (by linarith [a1.1, a2.1])
  have e2 : wgt D i * D.z i (sg D) ^ 2 = X * yt D.al D.A D.C i * D.z 0 (sg D) ^ 2 := by
    rw [wgt_eq D hi, z_eq D (sg_lt D).2.2 hi.le, hs, h1, h2]; ring
  rw [e2]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (sq_nonneg _), fun hl => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
  · exact (mul_le_of_le_one_right hX0.le y2).trans ((le_div_iff₀ hi0).2 b1)
  · have hA : 0 < D.A := by have := D.al_nonneg; have : (1 : ℝ) ≤ D.n := (by exact_mod_cast D.hn); unfold Dat.A; linarith
    have hΔ : 0 ≤ Δ := by rw [← h3]; exact sub_nonneg.2 D.hC
    have h4 : (D.ell i / D.A) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (div_nonneg (D.ell_nonneg i) hA.le) ((div_le_iff₀ hA).2 (by linarith)) 2
    have := (Real.exp_le_exp.2 (show -(4 * Δ * (1 + 2 * Δ)) ≤ -(8 * (D.C - D.A) * (1 + 2 * (D.C - D.A)) * (D.ell i / D.A) ^ 2) by
      rw [h3]; nlinarith [mul_nonneg hΔ (by linarith : 0 ≤ 1 + 2 * Δ), mul_le_mul_of_nonneg_left h4 (mul_nonneg hΔ (by linarith : 0 ≤ 1 + 2 * Δ))])).trans (y3 hl)
    rw [div_le_iff₀ hi0]
    calc _ ≤ X * (1 + i) * yt D.al D.A D.C i := mul_le_mul b2 this (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

end PairingMeasurements.Box
