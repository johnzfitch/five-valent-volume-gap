/-
The operator `D` of the frozen statements on one sector, in coordinates, and its bottom: `D ≥ τ_h - o(1)`.
-/
import PairingMeasurements.Defs
import PairingMeasurements.CountSquare
import PairingMeasurements.SectorForms
import PairingMeasurements.BoxForm

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat ConservedQuantity ThreePairings Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ}

/-- The frozen sector space. -/
theorem sectorSpace_eq (m : Model S d b H) : sectorSpace (spins S d b) H = secSp (spins S d b) (yy d b H) := by
  unfold sectorSpace secSp sector
  have : ((yy d b H : ℕ) : ℝ) = ((spins S d b 4 : ℕ) : ℝ) + H := by
    change _ = ((b + d 3 : ℕ) : ℝ) + H
    push_cast; exact_mod_cast m.hy
  rw [this]

lemma opD_eq (a : Fin 5 → ℕ) (L : ℝ) : opD a L 0 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) := by
  simp only [opD, funX, funY, logFun, cons_val_zero]

/-- The form of `D` on the whole space. -/
theorem opD_form (a : Fin 5 → ℕ) (L : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    (inner ℂ v (act (opD a L 0) v)).re = Form.form a 1 2 (fun l => Real.log (1 + l)) v + Form.form a 2 3 (fun l => Real.log (1 + l)) v - L * ‖v‖ ^ 2 := by
  rw [opD_eq]; exact (Square.lower_eq a L v).symm

/-- **`D` is bounded below, uniformly in the spins.** -/
theorem opD_lower (S : ℕ) (d : Fin 4 → ℕ) : ∃ C : ℝ, ∀ b, ∀ v, -C * ‖v‖ ^ 2 ≤ (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re := by
  obtain ⟨C, hC⟩ := Square.lower_spins S d
  exact ⟨C, fun b v => by rw [opD_form]; exact hC b v⟩

/-- **The sector as a tridiagonal problem.** The coordinates are the overlaps with an orthonormal basis of the sector, every `u` occurs, and the form of `D` is explicit. -/
theorem problem (m : Model S d b H) : ∃ P : ℕ → ℕ → ℝ, (dat _ _ _ _ m.F).Sys (wgt (dat _ _ _ _ m.F)) P ∧
    (∀ u, vec (dat _ _ _ _ m.F) m.e u ∈ sectorSpace (spins S d b) H ∧ ∀ i < (dat _ _ _ _ m.F).n, co m.e (vec (dat _ _ _ _ m.F) m.e u) i = u i) ∧
    ∀ v ∈ sectorSpace (spins S d b) H, ‖v‖ ^ 2 = ∑ i ∈ range (dat _ _ _ _ m.F).n, ‖co m.e v i‖ ^ 2 ∧
      (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re = ∑ i ∈ range (dat _ _ _ _ m.F).n, Real.log (1 + (dat _ _ _ _ m.F).ell i) * ‖co m.e v i‖ ^ 2 +
        ∑ κ ∈ range (dat _ _ _ _ m.F).n, Real.log (1 + (dat _ _ _ _ m.F).kay κ) * ‖Positive.trans (dat _ _ _ _ m.F) (wgt (dat _ _ _ _ m.F)) P (co m.e v) κ‖ ^ 2 -
          bigL d b * ∑ i ∈ range (dat _ _ _ _ m.F).n, ‖co m.e v i‖ ^ 2 := by
  obtain ⟨P, h1, h2⟩ := reduction m
  refine ⟨P, h1, fun u => ⟨by rw [sectorSpace_eq m]; exact vec_mem m.he u, fun i hi => co_vec m.he u hi⟩, fun v hv => ?_⟩
  rw [sectorSpace_eq m] at hv
  have h3 := norm_co m.he hv
  refine ⟨h3, ?_⟩
  rw [opD_form, (h2 v hv _).1, (h2 v hv _).2, h3]; rfl

/-! ### The bottom of `D` -/

/-- The parameter of the ground state. -/
noncomputable def s0 (D : Dat) : ℝ := (D.al + D.be + 1) / 2

lemma s0_lt (D : Dat) : s0 D < D.al + 1 ∧ D.be < s0 D := by
  have := abs_le.1 D.hbe
  unfold s0; constructor <;> linarith

lemma qh_eq (m : Model S d b H) : ((dat _ _ _ _ m.F).al - (dat _ _ _ _ m.F).be + 1) / 2 = qh d 0 H := by
  have hy : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast m.hy
  rw [be_eq m.F, hy]
  unfold qh kap
  simp only [cons_val_zero]
  push_cast
  have : (b : ℝ) + d 0 - (b + d 1) - (b + d 3 + H - (b + d 2)) = 2 * ((d 0 + d 2 - d 1 - d 3) / 2 - H / 2) := by ring
  rw [this, abs_mul, abs_two]; ring

/-- The energy of the ground state. -/
lemma tau_eq (m : Model S d b H) : (dat _ _ _ _ m.F).tau (s0 (dat _ _ _ _ m.F)) = tau d 0 H + (dg ((dat _ _ _ _ m.F).A + s0 (dat _ _ _ _ m.F)) + dg ((dat _ _ _ _ m.F).C + 1 - s0 (dat _ _ _ _ m.F))) / 2 := by
  have h := qh_eq m
  unfold Dat.tau
  rw [show (dat _ _ _ _ m.F).al + 1 - s0 (dat _ _ _ _ m.F) = qh d 0 H by rw [← h]; unfold s0; ring, show s0 (dat _ _ _ _ m.F) - (dat _ _ _ _ m.F).be = qh d 0 H by rw [← h]; unfold s0; ring]
  change _ = dg (qh d 0 H) + _
  ring

lemma tendsto_dg (x : ℝ) : Tendsto (fun b : ℕ => dg (b + x) - Real.log b) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_comp_add_sub_log x).comp tendsto_natCast_atTop_atTop).sub (ConstNum.tendsto_lg x)
  rw [sub_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp]
  unfold ConstNum.lg dg
  rw [add_comm x]; ring

lemma tendsto_bigL (d : Fin 4 → ℕ) : Tendsto (fun b : ℕ => bigL d b - Real.log b) atTop (𝓝 0) := by
  have h := (Real.tendsto_log_comp_add_sub_log (1 + (d 0 + d 1 + d 2 + d 3 : ℕ))).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have h1 := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
    have h2 : (b : ℝ) ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast (by omega : b ≤ _)
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    unfold bigL bigM
    exact sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith))
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have h1 := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
    have h2 : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ (b + (d 0 + d 1 + d 2 + d 3) : ℕ) := by exact_mod_cast (by omega : _ ≤ _)
    unfold bigL bigM
    simp only [Function.comp]
    refine sub_le_sub_right (Real.log_le_log (by positivity) ?_) _
    push_cast at h2 ⊢; linarith

/-- The constants of the sector: the parameters depend on `b` only through `A` and `C`, and these are `b` plus a constant. -/
lemma consts (d : Fin 4 → ℕ) (H : ℤ) : ∃ cA cC s : ℝ, ∀ (S b : ℕ) (m : Model S d b H), (dat _ _ _ _ m.F).A = b + cA ∧ (dat _ _ _ _ m.F).C = b + cC ∧ s0 (dat _ _ _ _ m.F) = s := by
  let u : ℝ := (d 0 : ℝ) - d 1
  let v : ℝ := (d 3 : ℝ) + H - d 2
  refine ⟨min ((d 0 : ℝ) + d 1) (d 3 + H + d 2) / 2 + 1, max ((d 0 : ℝ) + d 1) (d 3 + H + d 2) / 2 + 1, max |u| |v| - |u - v| / 4 + 1 / 2 - (max |u| |v|) / 2, fun S b m => ?_⟩
  have hy : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast m.hy
  have e1 : ((b + d 0 : ℕ) : ℝ) + ((b + d 1 : ℕ) : ℝ) = 2 * b + (d 0 + d 1) := by push_cast; ring
  have e2 : ((yy d b H : ℕ) : ℝ) + ((b + d 2 : ℕ) : ℝ) = 2 * b + (d 3 + H + d 2) := by rw [hy]; push_cast; ring
  have e3 : ((b + d 0 : ℕ) : ℝ) - ((b + d 1 : ℕ) : ℝ) = u := by push_cast; ring
  have e4 : ((yy d b H : ℕ) : ℝ) - ((b + d 2 : ℕ) : ℝ) = v := by rw [hy]; push_cast; simp only [v]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [A_eq, e1, e2, min_add_add_left]; ring
  · change max _ _ / 2 + 1 = _
    rw [e1, e2, max_add_add_left]; ring
  · have h1 := be_eq m.F
    have h2 : (dat _ _ _ _ m.F).al = max |u| |v| / 2 := by
      change max |_| |_| / 2 = _
      rw [e3, e4]
    rw [e3, e4] at h1
    unfold s0
    linarith

/-- **The bottom of `D` in a sector**: `D ≥ τ_h - ε` for all large spins. -/
theorem bottom (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ v ∈ sectorSpace (spins S d b) H, (tau d 0 H - ε) * ‖v‖ ^ 2 ≤ (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re := by
  obtain ⟨cA, cC, s, hc⟩ := consts d H
  have hH' : ∃ u ≤ S, H = 2 * (u : ℤ) - S := by
    unfold sectors at hH
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hH
    exact ⟨u, by have := mem_range.1 hu; omega, rfl⟩
  have h1 : Tendsto (fun b : ℕ => ((dg (b + (cA + s)) - Real.log b) + (dg (b + (cC + 1 - s)) - Real.log b)) / 2 - (bigL d b - Real.log b)) atTop (𝓝 ((0 + 0) / 2 - 0)) :=
    (((tendsto_dg _).add (tendsto_dg _)).div_const _).sub (tendsto_bigL d)
  rw [show ((0 : ℝ) + 0) / 2 - 0 = 0 by norm_num] at h1
  filter_upwards [h1.eventually (lt_mem_nhds (show -ε < 0 by linarith)), eventually_ge_atTop (S + d 0 + d 1 + d 2 + d 3)] with b hb1 hb2 v hv
  obtain ⟨m⟩ := exists_model hev hH' hb2
  obtain ⟨P, hP, -, h2⟩ := problem m
  obtain ⟨h3, h4⟩ := h2 v hv
  obtain ⟨c1, c2, c3⟩ := hc S b m
  have h5 := Positive.log_lower hP (s0_lt _).1 (s0_lt _).2 (co m.e v)
  rw [tau_eq m, c1, c2, c3, ← h3] at h5
  rw [h4, ← h3]
  rw [show (b : ℝ) + cA + s = b + (cA + s) by ring, show (b : ℝ) + cC + 1 - s = b + (cC + 1 - s) by ring] at h5
  have h6 : (tau d 0 H - ε) * ‖v‖ ^ 2 ≤ (tau d 0 H + (dg (b + (cA + s)) + dg (b + (cC + 1 - s))) / 2 - bigL d b) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- `levels_below` for `E < τ_h`: there is no level below `E`. -/
theorem no_levels (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) {E : ℝ} (hE : E < tau d 0 H) :
    ∀ᶠ b in atTop, countBelow (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) E = 0 := by
  filter_upwards [bottom hev hH (ε := (tau d 0 H - E) / 2) (by linarith)] with b hb
  have h : {k | ∃ V ≤ sectorSpace (spins S d b) H, Module.finrank ℂ V = k ∧ ∀ v ∈ V, (inner ℂ v (toEuclideanLin (opD (spins S d b) (bigL d b) 0) v)).re ≤ E * ‖v‖ ^ 2} ⊆ {0} := by
    rintro k ⟨V, hV, rfl, h1⟩
    have : V = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have a1 := h1 v hv
      have a2 := hb v (hV hv)
      by_contra h2
      have h3 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 h2; positivity
      have a3 : (tau d 0 H - (tau d 0 H - E) / 2) * ‖v‖ ^ 2 ≤ E * ‖v‖ ^ 2 := a2.trans a1
      have := le_of_mul_le_mul_right a3 h3
      linarith
    rw [this, finrank_bot]; rfl
  exact Nat.eq_zero_of_le_zero (csSup_le' fun k hk => (h hk).le)

end PairingMeasurements.SectorRow
