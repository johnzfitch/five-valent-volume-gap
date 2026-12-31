/-
Section 9: barriers for the continued fractions beyond the grid, in the variable `θ = e^{-2t} ∈ [0,1]`.
-/
import SharpSlope.TailGegen
import SharpSlope.TailProfile

namespace SharpSlope

/-- The larger fixed point for the link `1 - u`. -/
noncomputable def fbr (θ u : ℝ) : ℝ := (1 + θ + √((1 - θ) ^ 2 + 4 * u * θ)) / 2

section
variable {θ : ℝ}

theorem fbr_eq (h0 : 0 ≤ θ) {u : ℝ} (hu : 0 ≤ u) :
    fbr θ u ^ 2 = (1 + θ) * fbr θ u - (1 - u) * θ := by
  unfold fbr
  have := Real.sq_sqrt (by positivity : 0 ≤ (1 - θ) ^ 2 + 4 * u * θ)
  linear_combination this / 4

theorem one_le_fbr (h0 : 0 ≤ θ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ fbr θ u := by
  have : 1 - θ ≤ √((1 - θ) ^ 2 + 4 * u * θ) := Real.le_sqrt_of_sq_le (by
    have : 0 ≤ 4 * u * θ := by positivity
    linarith)
  unfold fbr; linarith

theorem fbr_le (h1 : θ ≤ 1) {x : ℝ} (hx : 0 ≤ x) : fbr θ (x ^ 2) ≤ 1 + x := by
  have : √((1 - θ) ^ 2 + 4 * x ^ 2 * θ) ≤ (1 - θ) + 2 * x := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have a1 : x ^ 2 * θ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have a2 : 0 ≤ (1 - θ) * x := mul_nonneg (by linarith) hx
    linarith
  unfold fbr; linarith

theorem fbr_mono (h0 : 0 ≤ θ) {u u' : ℝ} (h : u ≤ u') : fbr θ u ≤ fbr θ u' := by
  unfold fbr
  have : √((1 - θ) ^ 2 + 4 * u * θ) ≤ √((1 - θ) ^ 2 + 4 * u' * θ) :=
    Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_right h h0; linarith)
  linarith

theorem fbr_lip (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x x' Y Y' : ℝ} (hx : x' ≤ x) (hY : 0 ≤ Y')
    (hYY : Y ≤ Y') : fbr θ (x ^ 2 + Y) ≤ fbr θ (x' ^ 2 + Y') + (x - x') := by
  have a0 : 0 ≤ (1 - θ) ^ 2 + 4 * (x' ^ 2 + Y') * θ := by positivity
  have a1 := Real.sq_sqrt a0
  have a2 : 2 * θ * x' ≤ √((1 - θ) ^ 2 + 4 * (x' ^ 2 + Y') * θ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have b1 : θ * (θ * x' ^ 2) ≤ 1 * (θ * x' ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have b2 : 0 ≤ Y' * θ := by positivity
    nlinarith [sq_nonneg (1 - θ)]
  set S := √((1 - θ) ^ 2 + 4 * (x' ^ 2 + Y') * θ) with hS
  have : √((1 - θ) ^ 2 + 4 * (x ^ 2 + Y) * θ) ≤ S + 2 * (x - x') := by
    refine Real.sqrt_le_iff.2 ⟨by linarith [Real.sqrt_nonneg ((1 - θ) ^ 2 + 4 * (x' ^ 2 + Y') * θ)], ?_⟩
    have c1 := mul_le_mul_of_nonneg_right a2 (sub_nonneg.2 hx)
    have c2 := mul_le_mul_of_nonneg_right hYY h0
    have c3 : θ * (x - x') ^ 2 ≤ 1 * (x - x') ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith
  unfold fbr; linarith

theorem step_upper (h0 : 0 ≤ θ) {R U U' u' h δ : ℝ} (hR : 1 ≤ R) (hRU : R ≤ fbr θ U)
    (hh : 1 - u' ≤ h) (hh0 : 0 ≤ h) (hU' : 0 ≤ U') (hδ : 0 ≤ δ) (hUU : fbr θ U ≤ fbr θ U' + δ)
    (hu : u' + δ ≤ U') : 1 + θ - h * θ / R ≤ fbr θ U' := by
  have f1 := one_le_fbr h0 hU'
  have e := fbr_eq h0 hU'
  set f := fbr θ U'
  have hR0 : 0 < R := by linarith
  rcases le_total 1 U' with h' | h'
  · have : 0 ≤ h * θ / R := by positivity
    have : 1 + θ ≤ f := by
      have : 0 ≤ (U' - 1) * θ := mul_nonneg (by linarith) h0
      nlinarith
    linarith
  · have k1 : (1 - U') * R ≤ h * f := by
      have a1 := mul_le_mul_of_nonneg_left (hRU.trans hUU) (sub_nonneg.2 h')
      have a2 : (1 - U' + δ) * f ≤ h * f := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have a3 : (1 - U') * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      have a4 : δ * 1 ≤ δ * f := mul_le_mul_of_nonneg_left f1 hδ
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 h0
    have k3 : (1 + θ - f) ≤ h * θ / R := by
      rw [le_div_iff₀ hR0]
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < f)
      have : (1 + θ - f) * f = (1 - U') * θ := by linear_combination -e
      calc (1 + θ - f) * R * f = (1 - U') * θ * R := by rw [← this]; ring
        _ ≤ _ := by linarith
    linarith

theorem step_lower (h0 : 0 ≤ θ) {R w w' : ℝ} (hw0 : 0 ≤ w') (hw1 : w' ≤ 1) (hw : w' ≤ w)
    (hR : fbr θ w ≤ R) : fbr θ w' ≤ 1 + θ - (1 - w') * θ / R := by
  have f1 := one_le_fbr h0 hw0
  have e := fbr_eq h0 hw0
  have hR' := (fbr_mono h0 hw).trans hR
  set f := fbr θ w'
  have : (1 - w') * θ / R ≤ 1 + θ - f := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : (1 + θ - f) * f = (1 - w') * θ := by linear_combination -e
    rw [← h2]
    refine mul_le_mul_of_nonneg_left hR' ?_
    have : 0 ≤ (1 + θ - f) * f := by rw [h2]; exact mul_nonneg (by linarith) h0
    exact nonneg_of_mul_nonneg_left this (by linarith)
  linarith

end

/-! ### The two link arrays -/

/-- `h_n = (1 - (n+m)²/L²) h_n^∘`. -/
noncomputable def hL (m : ℕ) (L : ℝ) (n : ℕ) : ℝ := (1 - ((n : ℝ) + m) ^ 2 / L ^ 2) * hM m n
/-- `v_n = 4n(α - n)/L²`. -/
noncomputable def vL (α L : ℝ) (n : ℕ) : ℝ := 4 * n * (α - n) / L ^ 2

section
variable {m : ℕ} {α L θ : ℝ}

theorem hL_bounds (hm : 1 ≤ m) (hL0 : 0 < L) {n : ℕ} (hn : 1 ≤ n) (hnL : (n : ℝ) + m < L) :
    0 < hL m L n ∧ hL m L n ≤ hM m n ∧ hL m L n ≤ 1 := by
  obtain ⟨a, b⟩ := hM_bounds hm hn
  have h1 : ((n : ℝ) + m) ^ 2 / L ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ hnL (by positivity) two_ne_zero
  have h2 : 0 ≤ ((n : ℝ) + m) ^ 2 / L ^ 2 := by positivity
  have h3 : hL m L n ≤ hM m n := by unfold hL; nlinarith
  exact ⟨mul_pos (by linarith) a, h3, h3.trans b⟩

theorem vL_eq (hL0 : 0 < L) (n : ℕ) : 1 - vL α L n = (L ^ 2 - α ^ 2 + (2 * n - α) ^ 2) / L ^ 2 := by
  unfold vL; field_simp; ring

theorem vL_bounds (h0 : 0 ≤ α) (h : α ≤ L) (hL0 : 0 < L) {n : ℕ} (hn : (n : ℝ) ≤ α) :
    0 ≤ vL α L n ∧ vL α L n ≤ 1 := by
  constructor
  · unfold vL
    have : 0 ≤ α - n := by linarith
    positivity
  · have : 0 ≤ 1 - vL α L n := by
      rw [vL_eq hL0, ← profD_sq h0 h]; positivity
    linarith

/-- `1 - h_n ≤ 5m²/(n+1)² + (3/2)(n+1)²/L²`. -/
theorem hL_deficit (hm : 1 ≤ m) (hL0 : 0 < L) {n : ℕ} (hn : 1 ≤ n) (hnL : (n : ℝ) + m < L) :
    1 - hL m L n ≤ 5 * m ^ 2 / ((n : ℝ) + 1) ^ 2 + 3 / 2 * ((n : ℝ) + 1) ^ 2 / L ^ 2 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨a, b⟩ := hM_bounds hm hn
  have e1 : 1 - hL m L n ≤ (1 - hM m n) + ((n : ℝ) + m) ^ 2 / L ^ 2 := by
    have : ((n : ℝ) + m) ^ 2 / L ^ 2 * hM m n ≤ ((n : ℝ) + m) ^ 2 / L ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left b (by positivity)
    unfold hL; linarith
  have h3 : 0 < 4 * ((n : ℝ) + m) ^ 2 - 1 := by nlinarith
  have e2 : 1 - hM m n ≤ 2 * m ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    have : 1 - hM m n = (4 * m ^ 2 - 1) / (4 * ((n : ℝ) + m) ^ 2 - 1) := by
      unfold hM; field_simp; ring
    rw [this, div_le_div_iff₀ h3 (by positivity)]
    have k1 : ((n : ℝ) + 1) ^ 2 ≤ (n + m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have k2 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 4 * m ^ 2)
    have k3 : (1 : ℝ) ≤ (n + m) ^ 2 := by nlinarith
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have e3 : ((n : ℝ) + m) ^ 2 / L ^ 2 ≤ 3 * m ^ 2 / ((n : ℝ) + 1) ^ 2 +
      3 / 2 * ((n : ℝ) + 1) ^ 2 / L ^ 2 := by
    have k1 : ((n : ℝ) + m) ^ 2 ≤ 3 / 2 * ((n : ℝ) + 1) ^ 2 + 3 * m ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) + 1 - 2 * (m - 1))]
    have k2 : (3 : ℝ) * m ^ 2 / L ^ 2 ≤ 3 * m ^ 2 / ((n : ℝ) + 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    calc _ ≤ (3 / 2 * ((n : ℝ) + 1) ^ 2 + 3 * m ^ 2) / L ^ 2 :=
          div_le_div_of_nonneg_right k1 (by positivity)
      _ = 3 / 2 * ((n : ℝ) + 1) ^ 2 / L ^ 2 + 3 * m ^ 2 / L ^ 2 := by ring
      _ ≤ _ := by linarith
  have e4 : 5 * (m : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 =
      2 * m ^ 2 / ((n : ℝ) + 1) ^ 2 + 3 * m ^ 2 / ((n : ℝ) + 1) ^ 2 := by ring
  linarith

/-- The upper barrier for the horizontal ratios. -/
theorem horiz_upper (hm : 1 ≤ m) (hL0 : 0 < L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∀ j : ℕ, (j : ℝ) + m < L →
    cf (hL m L) θ j ≤ fbr θ ((4 * m / ((j : ℝ) + 1)) ^ 2 + 3 / 2 * ((j : ℝ) + 1) ^ 2 / L ^ 2) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  intro j
  induction j with
  | zero =>
    intro _
    have : fbr θ 1 = 1 + θ := by
      unfold fbr
      rw [show (1 - θ) ^ 2 + 4 * 1 * θ = (1 + θ) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
    rw [cf, ← this]
    refine fbr_mono h0 ?_
    have : 0 ≤ 3 / 2 * (((0 : ℕ) : ℝ) + 1) ^ 2 / L ^ 2 := by positivity
    push_cast at *; nlinarith
  | succ j ih =>
    intro hj
    have hj' : (j : ℝ) + m < L := by push_cast at hj; linarith
    have i1 := ih hj'
    have hb := fun k (hk : 1 ≤ k) (hk' : k ≤ j) => hL_bounds (m := m) (L := L) hm hL0 hk
      (by have : (k : ℝ) ≤ j := by exact_mod_cast hk'
          linarith)
    have R1 := (cf_bounds (h := hL m L) h0 (n := j) fun k hk hk' =>
      ⟨(hb k hk hk').1.le, (hb k hk hk').2.2⟩).1
    have b1 := hL_bounds (m := m) (L := L) hm hL0 (n := j + 1) (by omega) hj
    have b2 := hL_deficit (m := m) (L := L) hm hL0 (n := j + 1) (by omega) hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [cf]
    set x := 4 * (m : ℝ) / ((j : ℝ) + 1) with hx
    set x' := 4 * (m : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) with hx'
    have hxx : x' ≤ x := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by push_cast; linarith)
    refine step_upper h0 (U := x ^ 2 + 3 / 2 * ((j : ℝ) + 1) ^ 2 / L ^ 2) (δ := x - x') R1 i1
      (sub_le_comm.1 b2) b1.1.le (by positivity) (by linarith)
      (fbr_lip h0 h1 hxx (by positivity) ?_) ?_
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : ((j : ℝ) + 1) ^ 2 ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by push_cast; linarith) 2
      linarith
    · have : 5 * (m : ℝ) ^ 2 / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 + (x - x') ≤ x' ^ 2 := by
        rw [hx, hx']; push_cast
        rw [show 4 * (m : ℝ) / (j + 1) - 4 * m / (j + 1 + 1) = 4 * m / ((j + 1) * (j + 2)) by
          field_simp; ring, div_pow, ← sub_nonneg,
          show (4 * (m : ℝ)) ^ 2 / (j + 1 + 1) ^ 2 - (5 * m ^ 2 / (j + 1 + 1) ^ 2 +
            4 * m / ((j + 1) * (j + 2))) =
            m * ((11 * m - 4) * j + (11 * m - 8)) / ((j + 1) * (j + 2) ^ 2) by field_simp; ring]
        have : 0 ≤ (11 * (m : ℝ) - 4) * j := mul_nonneg (by linarith) hj0
        have : 0 ≤ (11 * (m : ℝ) - 4) * j + (11 * m - 8) := by linarith
        positivity
      linarith

/-- The lower barrier for the vertical ratios. -/
theorem vert_lower (hα : 0 ≤ α) (h : α ≤ L) (hL0 : 0 < L) (h0 : 0 ≤ θ) : ∀ j : ℕ,
    2 * (j : ℝ) ≤ α → fbr θ (1 - vL α L j) ≤ cf (vL α L) θ j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : vL α L 0 = 0 := by simp [vL]
    rw [this, cf, sub_zero]
    unfold fbr
    rw [show (1 - θ) ^ 2 + 4 * 1 * θ = (1 + θ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith
  | succ j ih =>
    intro hj
    push_cast at hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    obtain ⟨b0, b1⟩ := vL_bounds (α := α) (L := L) hα h hL0 (n := j + 1) (by push_cast; linarith)
    have := step_lower h0 (w' := 1 - vL α L (j + 1)) (w := 1 - vL α L j) (by linarith) (by linarith)
      ?_ (ih (by linarith))
    · rwa [sub_sub_cancel] at this
    · refine sub_le_sub_left ?_ 1
      unfold vL
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      push_cast; nlinarith

/-- The upper barrier for the vertical ratios. -/
theorem vert_upper {n : ℕ} (hn : (n : ℝ) = α) (h : α + 3 ≤ L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ j ≤ n, cf (vL α L) θ j ≤ 1 + 2 * profD L α j / L := by
  have hα : 0 ≤ α := by rw [← hn]; positivity
  have hL0 : 0 < L := by linarith
  suffices H : ∀ j ≤ n, cf (vL α L) θ j ≤ fbr θ ((2 * profD L α j / L) ^ 2) from fun j hj =>
    (H j hj).trans (fbr_le h1 (by have := profD_nonneg L α j; positivity))
  intro j
  induction j with
  | zero =>
    intro _
    have e : profD L α ((0 : ℕ) : ℝ) = L := by
      unfold profD
      rw [show L ^ 2 - α ^ 2 + (2 * ((0 : ℕ) : ℝ) - α) ^ 2 = L ^ 2 by push_cast; ring,
        Real.sqrt_sq hL0.le]
    have : fbr θ 1 = 1 + θ := by
      unfold fbr
      rw [show (1 - θ) ^ 2 + 4 * 1 * θ = (1 + θ) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
    rw [cf, ← this, e]
    refine fbr_mono h0 ?_
    rw [mul_div_assoc, div_self hL0.ne']; norm_num
  | succ j ih =>
    intro hj
    have hb : ∀ k ≤ n, 0 ≤ vL α L k ∧ vL α L k ≤ 1 := fun k hk =>
      vL_bounds hα (by linarith) hL0 (by rw [← hn]; exact_mod_cast hk)
    have R1 := (cf_bounds (h := vL α L) h0 (n := j) fun k _ hk' => hb k (by omega)).1
    have d0 := profD_nonneg L α (j : ℝ)
    have d1 := profD_nonneg L α ((j + 1 : ℕ) : ℝ)
    have l := (profD_lip (C := L) hα (by linarith) (j : ℝ) (t := 1) zero_le_one).2
    have s := profD_sq (C := L) hα (by linarith) ((j + 1 : ℕ) : ℝ)
    have ev := vL_eq (α := α) hL0 (j + 1)
    rw [← s] at ev
    have s3 : 3 * L ≤ profD L α ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have := mul_nonneg (by linarith : 0 ≤ L - α - 3) (by linarith : 0 ≤ L + α)
      rw [s]; linarith [sq_nonneg (2 * ((j + 1 : ℕ) : ℝ) - α)]
    have l' : profD L α (j : ℝ) ≤ profD L α ((j + 1 : ℕ) : ℝ) + 2 := by
      push_cast; linarith
    simp only [cf]
    set d := profD L α (j : ℝ)
    set d' := profD L α ((j + 1 : ℕ) : ℝ)
    refine step_upper h0 (u' := d' ^ 2 / L ^ 2) (δ := 4 / L) R1 (ih (by omega)) (by linarith)
      (hb _ hj).1 (by positivity) (by positivity) ?_ ?_
    · rcases le_total d' d with hd | hd
      · have := fbr_lip h0 h1 (x := 2 * d / L) (x' := 2 * d' / L) (Y := 0) (Y' := 0)
          (by gcongr) le_rfl le_rfl
        rw [add_zero, add_zero] at this
        refine this.trans (add_le_add le_rfl ?_)
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hL0.le
      · have := fbr_mono h0 (θ := θ) (u := (2 * d / L) ^ 2) (u' := (2 * d' / L) ^ 2) (by gcongr)
        have : (0 : ℝ) ≤ 4 / L := by positivity
        linarith
    · rw [show d' ^ 2 / L ^ 2 + 4 / L = (d' ^ 2 + 4 * L) / L ^ 2 by field_simp,
        show (2 * d' / L) ^ 2 = 4 * d' ^ 2 / L ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The horizontal ratio is close to that of the model. -/
theorem horiz_close (hm : 1 ≤ m) (hL0 : 0 < L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∀ j : ℕ, (j : ℝ) + m < L →
    cf (hM m) θ j ≤ cf (hL m L) θ j ∧
      cf (hL m L) θ j ≤ cf (hM m) θ j + j * ((j : ℝ) + m) ^ 2 / L ^ 2 := by
  intro j
  induction j with
  | zero => intro _; simp [cf]
  | succ j ih =>
    intro hj
    have hj' : (j : ℝ) + m < L := by push_cast at hj; linarith
    obtain ⟨i0, i1⟩ := ih hj'
    have R0 := (cf_bounds (h := hM m) h0 (n := j) fun k hk _ =>
      ⟨(hM_bounds hm hk).1.le, (hM_bounds hm hk).2⟩).1
    obtain ⟨b0, b1, -⟩ := hL_bounds (m := m) (L := L) hm hL0 (n := j + 1) (by omega) hj
    obtain ⟨c0, c1⟩ := hM_bounds (m := m) hm (n := j + 1) (by omega)
    have e : hM m (j + 1) - hL m L (j + 1) ≤ (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 := by
      have : (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 * hM m (j + 1) ≤ (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left c1 (by positivity)
      unfold hL; linarith
    simp only [cf]
    generalize hL m L (j + 1) = H at *
    generalize hM m (j + 1) = H0 at *
    generalize cf (hM m) θ j = S0 at *
    generalize cf (hL m L) θ j = S at *
    have hS0 : 0 < S0 := by linarith
    have hS : 0 < S := by linarith
    constructor
    · have : H * θ / S ≤ H0 * θ / S0 := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right b1 h0) hS0 i0
      linarith
    · have k1 : H0 * θ / S0 - H * θ / S ≤ (S - S0) + (H0 - H) := by
        rw [div_sub_div _ _ hS0.ne' hS.ne', div_le_iff₀ (by positivity)]
        have x0 : 0 ≤ S - S0 := by linarith
        have x1 : 0 ≤ H0 - H := by linarith
        have p1 : 1 ≤ S0 * S := by nlinarith
        have p2 : S0 ≤ S0 * S := by nlinarith
        have p3 := mul_le_mul_of_nonneg_left p1 x0
        have p4 := mul_le_mul_of_nonneg_left p2 x1
        have p5 : H0 * θ ≤ 1 := by nlinarith
        have p6 := mul_le_mul_of_nonneg_right p5 x0
        have p7 : (H0 - H) * S0 * θ ≤ (H0 - H) * S0 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith
      have k2 : (j : ℝ) * (j + m) ^ 2 / L ^ 2 ≤ j * (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j))
          (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
      have k3 : (((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 =
          j * (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 + (((j + 1 : ℕ) : ℝ) + m) ^ 2 / L ^ 2 := by
        push_cast; ring
      rw [k3]; linarith

end

end SharpSlope
