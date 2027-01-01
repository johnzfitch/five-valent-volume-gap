/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the operator `log (1 + l_A) + log (1 + l_B) - L` on an exact wave (`wave_D`), and the energy of
the wave as a statement on states (`wave_energy`).
-/
import PairingMeasurements.StateWaveEn
import PairingMeasurements.WaveEst

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow
open Box (sg)

variable {a : Fin 5 → ℕ} {y : ℕ} {I K K' L' : Fin 5} {D D' : Dat} {e : ℕ → SpinIndex a → ℂ} {P P' : ℕ → ℕ → ℝ}

/-- One sector with its two pairs in coordinates. -/
structure Pair (a : Fin 5 → ℕ) (y : ℕ) (I K K' L' : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ) : Prop where
  frame : Frame a y (pairCas a I K) (pairCas a K' L') D e
  two : Two D D' P P'
  pres : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a K' L') v ∈ secSp a y
  ne : I ≠ K
  ne' : K' ≠ L'

lemma Pair.kay_nonneg (h : Pair a y I K K' L' D D' P P' e) (κ : ℕ) : 0 ≤ D.kay κ := by rw [← h.two.ell_eq κ]; exact D'.ell_nonneg κ

/-- The way back from the second basis is an isometry. -/
lemma norm_back (h : Pair a y I K K' L' D D' P P' e) (u : ℕ → ℂ) :
    ‖SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * u κ‖ ^ 2 = ∑ κ ∈ range D.n, ‖u κ‖ ^ 2 := by
  rw [norm_vec h.frame]
  have h1 := om_isometry h.two.sys' u
  rw [h.two.hn] at h1
  rw [← h1]
  refine sum_congr rfl fun i hi => ?_
  congr 2
  refine sum_congr rfl fun κ hκ => ?_
  have := h.two.eq i (mem_range.1 hi) κ (mem_range.1 hκ)
  unfold om; rw [this]

/-- The way back undoes the transform. -/
lemma back_tv (h : Pair a y I K K' L' D D' P P' e) (u : ℕ → ℂ) :
    (SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * tv D P u κ) = SectorRow.vec D e u := by
  have h1 := opB_vec h.frame h.pres h.two.sys (fun κ _ => h.kay_nonneg κ) (fun _ => 1) u
  have h2 : opc a K' L' (fun _ => 1) (SectorRow.vec D e u) = SectorRow.vec D e u := by
    unfold opc; rw [pairFun_const, one_smul]; exact Form.act_one _
  rw [h2] at h1
  rw [h1]
  refine vec_congr fun i _ => sum_congr rfl fun κ _ => by rw [one_mul]

lemma sum_cube (n : ℕ) : ∑ i ∈ range n, 1 / (1 + (i : ℝ)) ^ 3 ≤ 3 := by
  have h : ∑ i ∈ range n, 1 / (1 + (i : ℝ)) ^ 3 ≤ 3 - 2 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have h1 : 1 / (1 + (n : ℝ)) ^ 3 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
      push_cast; linarith
  have : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The norm of the wave. -/
lemma norm_wave (h : Pair a y I K K' L' D D' P P' e) (t : ℝ) : ‖SectorRow.vec D e (ew D t)‖ ^ 2 = ∑ i ∈ range D.n, md D t i ^ 2 := by
  rw [norm_vec h.frame]; exact sum_congr rfl fun i _ => norm_ew D t i

/-- The potential on a wave is square summable. -/
lemma pot_wave (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hY : 0 ≤ Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, Par al be Δ D → ∀ t, |t| ≤ Y → ∑ i ∈ range D.n, ‖potc D t i * ew D t i‖ ^ 2 ≤ C := by
  obtain ⟨_, C, _, hC, hm⟩ := md_bounds al be Δ Y hbe
  obtain ⟨c₁, C₁, hc₁, hC₁, hp⟩ := pot_bounds al be
  refine ⟨(C₁ + 6 * Y) ^ 2 * C * 3, by positivity, fun D hD t ht => ?_⟩
  have h1 : ∀ i ∈ range D.n, ‖potc D t i * ew D t i‖ ^ 2 ≤ (C₁ + 6 * Y) ^ 2 * C * (1 / (1 + (i : ℝ)) ^ 3) := fun i hi => by
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h2 : ‖potc D t i‖ ≤ (C₁ + 6 * Y) / (1 + i) := by
      have h3 := potc_near D t i
      have h4 := hp D hD.al hD.be i
      have h5 : ‖(pot D i : ℂ)‖ ≤ C₁ / (1 + i) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h4.1)]; exact h4.2
      have h6 := norm_add_le (potc D t i - pot D i) (pot D i : ℂ)
      rw [sub_add_cancel] at h6
      have h7 : 6 * |t| / (1 + (i : ℝ)) ≤ 6 * Y / (1 + i) := by gcongr
      rw [add_div]; linarith
    rw [norm_mul, mul_pow, norm_ew]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 2) (hm D hD t ht i (mem_range.1 hi)).1 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_cube _) (by positivity)

/-- **The two logarithms on an exact wave.** -/
theorem wave_D (al be Δ Y C₀ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hY : 0 ≤ Y) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K K' L' : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y I K K' L' D D' P P' e → Par al be Δ D → n₀ ≤ D.n →
      ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ t, |t| ≤ Y →
        ‖op a I K (fun l => Real.log (1 + l)) (SectorRow.vec D e (ew D t)) + op a K' L' (fun l => Real.log (1 + l) - L) (SectorRow.vec D e (ew D t)) -
          (dg ((al - be + 1) / 2) : ℂ) • SectorRow.vec D e (ew D t)‖ ≤ C * (1 + t ^ 2 * √(Real.log D.n)) := by
  obtain ⟨C₁, hC₁, h1⟩ := pot_wave al be Δ Y hbe hY
  obtain ⟨C₂, hC₂, h2⟩ := pot_wave ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) Y (by rw [abs_le]; have := (abs_le.1 hbe).2; constructor <;> linarith) hY
  obtain ⟨C₃, n₁, hC₃, h3⟩ := chi_bounds al be Δ Y hbe hΔ
  obtain ⟨C₄, hC₄, h4⟩ := tau_near al be Δ C₀ hY
  obtain ⟨_, C₅, n₂, _, hC₅, h5⟩ := norm_bounds al be Δ Y hbe
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨C₆, hC₆, h6⟩ := mm_small hq
  set c := cq ((al - be + 1) / 2) with hc
  have hc0 : 0 ≤ c := (cq_pos hq).le
  refine ⟨√C₁ + C₃ * √C₂ + (C₄ + 4 * c) * √C₅, max 2 (max n₁ n₂), by positivity, fun a y I K K' L' D D' P P' e h hD hn L hL t ht => ?_⟩
  have hn2 : (2 : ℝ) ≤ D.n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn1' := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2' := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  set l := Real.log D.n with hl
  have hl0 : 0 < l := Real.log_pos (by linarith)
  set τ := dg ((al - be + 1) / 2) with hτ
  set w := ew D t with hw
  set T := tauC D (sg D + Complex.I * t) with hT
  -- the vector as three parts
  have e1 : op a I K (fun l => Real.log (1 + l)) (SectorRow.vec D e w) + op a K' L' (fun l => Real.log (1 + l) - L) (SectorRow.vec D e w) - (τ : ℂ) • SectorRow.vec D e w =
      SectorRow.vec D e (fun i => potc D t i * w i) + ((SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * (potc D' (-t) κ * tv D P w κ)) + (T - L - τ) • SectorRow.vec D e w) := by
    rw [← opc_real, ← opc_real, opA_vec h.frame, opB_vec h.frame h.pres h.two.sys (fun κ _ => h.kay_nonneg κ), ← vec_smul, ← vec_smul, ← vec_add, ← vec_add, ← vec_add]
    have : ∀ u v : ℕ → ℂ, SectorRow.vec D e u - SectorRow.vec D e v = SectorRow.vec D e fun i => u i - v i := fun u v => by
      have h7 := vec_add (D := D) (e := e) u (fun i => -1 * v i)
      rw [vec_smul, neg_one_smul, ← sub_eq_add_neg] at h7
      rw [← h7]; exact vec_congr fun i _ => by ring
    rw [this]
    refine vec_congr fun i hi => ?_
    -- the test against the coordinate i
    have h8 := B_wave h.two L t fun j => if j = i then 1 else 0
    have h9 : ∀ f : ℕ → ℂ, ∑ j ∈ range D.n, f j * (if j = i then (1 : ℂ) else 0) = f i := fun f => by
      simp only [mul_ite, mul_one, mul_zero]; rw [sum_ite_eq', ite_eq_left (mem_range.2 hi)]
    have h10 : ∀ κ, tv D P (fun j => if j = i then (1 : ℂ) else 0) κ = om D P i κ := fun κ => h9 fun j => (om D P j κ : ℂ)
    unfold Wave.B at h8
    simp only [h10, ← mul_assoc, h9] at h8
    rw [← hw, ← hT] at h8
    have h11 : ∑ κ ∈ range D.n, (om D P i κ : ℂ) * (((Real.log (1 + D.kay κ) - L : ℝ) : ℂ) * tv D P w κ) =
        ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * tv D P w κ * (om D P i κ : ℂ) - L * w i := by
      have h12 : ∑ κ ∈ range D.n, (om D P i κ : ℂ) * tv D P w κ = w i := by
        have h13 := tv_parseval h.two.sys w fun j => if j = i then 1 else 0
        rw [h9] at h13
        rw [← h13]; exact sum_congr rfl fun κ _ => by rw [h10]; ring
      rw [← h12, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun κ _ => by push_cast; ring
    have h14 : ∑ κ ∈ range D.n, (om D P i κ : ℂ) * (potc D' (-t) κ * tv D P w κ) = ∑ κ ∈ range D.n, potc D' (-t) κ * tv D P w κ * (om D P i κ : ℂ) := sum_congr rfl fun κ _ => by ring
    rw [h11, h14]
    linear_combination h8
  -- the bounds of the parts
  have b1 : ‖SectorRow.vec D e fun i => potc D t i * w i‖ ≤ √C₁ := Real.le_sqrt_of_sq_le (by rw [norm_vec h.frame]; exact h1 D hD t ht)
  have b2 : ‖SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * (potc D' (-t) κ * tv D P w κ)‖ ≤ C₃ * √C₂ := by
    obtain ⟨χ, hχ, hx⟩ := h3 D D' P P' hD h.two hn1' t ht
    refine le_trans (Real.le_sqrt_of_sq_le (y := C₃ ^ 2 * C₂) ?_) (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC₃.le])
    rw [norm_back h]
    have h7 := h2 D' (hD.dual h.two) (-t) (by rwa [abs_neg])
    rw [h.two.hn] at h7
    refine le_trans (sum_le_sum fun κ hκ => ?_) ((mul_sum _ _ (C₃ ^ 2)).symm.le.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)))
    have h8 : tv D P w κ = χ * Complex.exp (-(Complex.I * Th D D' t)) * ew D' (-t) κ := by rw [ew_neg]; exact hx κ (mem_range.1 hκ)
    have h9 : ‖Complex.exp (-(Complex.I * Th D D' t))‖ = 1 := by
      rw [show -(Complex.I * (Th D D' t : ℂ)) = ((-Th D D' t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [h8, show potc D' (-t) κ * (χ * Complex.exp (-(Complex.I * Th D D' t)) * ew D' (-t) κ) = (χ * Complex.exp (-(Complex.I * Th D D' t))) * (potc D' (-t) κ * ew D' (-t) κ) by ring,
      norm_mul, mul_pow, norm_mul, h9, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hχ 2) (sq_nonneg _)
  have b3 : ‖(T - L - τ) • SectorRow.vec D e w‖ ≤ (C₄ + 4 * c) * √C₅ * (1 + t ^ 2 * √l) := by
    have h7 : ‖T - L - τ‖ ≤ C₄ / D.n + 4 * c * t ^ 2 := by
      have h8 := h4 D hD L hL t ht
      have h9 : ga D = (al - be + 1) / 2 := by rw [ga_eq, hD.al, hD.be]
      rw [h9] at h8
      obtain ⟨m1, -⟩ := h6 (2 * t)
      have m0 := mm_mono hq le_rfl (abs_nonneg (2 * t))
      rw [mm_zero hq] at m0
      have m2 : mm ((al - be + 1) / 2) |2 * t| = mm ((al - be + 1) / 2) (2 * t) := by
        rcases abs_choice (2 * t) with h10 | h10 <;> rw [h10]
        exact mm_even hq _
      rw [m2] at m0
      have h10 : T - L - τ = (T - ((L + mm ((al - be + 1) / 2) (2 * t) : ℝ) : ℂ)) + ((mm ((al - be + 1) / 2) (2 * t) - τ : ℝ) : ℂ) := by push_cast; ring
      rw [h10]
      refine (norm_add_le _ _).trans (add_le_add h8 ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have h8 : ‖SectorRow.vec D e w‖ ≤ √C₅ * √l := by
      rw [← Real.sqrt_mul hC₅.le]
      exact Real.le_sqrt_of_sq_le (by rw [norm_wave h]; exact (h5 D hD hn2' t ht).2)
    rw [norm_smul]
    refine (mul_le_mul h7 h8 (norm_nonneg _) (by positivity)).trans ?_
    have h9 : √l / D.n ≤ 1 := by
      rw [div_le_one (by linarith)]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < D.n)
      nlinarith
    have h10 : (C₄ / D.n + 4 * c * t ^ 2) * (√C₅ * √l) = √C₅ * (C₄ * (√l / D.n) + 4 * c * (t ^ 2 * √l)) := by ring
    rw [h10]
    have h11 : 0 ≤ t ^ 2 * √l := by positivity
    have h12 : C₄ * (√l / D.n) + 4 * c * (t ^ 2 * √l) ≤ (C₄ + 4 * c) * (1 + t ^ 2 * √l) := by nlinarith [mul_le_mul_of_nonneg_left h9 hC₄, mul_nonneg hC₄ h11]
    have := mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg C₅)
    linarith
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add b2 b3))).trans ?_)
  have h11 : 0 ≤ t ^ 2 * √l := by positivity
  have h12 : 0 ≤ √C₁ + C₃ * √C₂ := by positivity
  nlinarith [mul_nonneg h12 h11]

/-- **The energy of an exact wave in one band.** -/
theorem wave_energy (al be Δ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) {Y : ℝ} (hY : 0 ≤ Y) (G : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K K' L' : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y I K K' L' D D' P P' e → Par al be Δ D →
      ∀ t, |t| ≤ Y → ∀ k : ℕ, Real.exp k ≤ G * D.n → ‖op a K' L' (fun l => 1 + l) (op a I K (hat k) (SectorRow.vec D e (ew D t)))‖ ≤ C * D.n * Real.exp (-k) := by
  obtain ⟨C, hC, h1⟩ := wave_form al be Δ hbe hΔ hY G
  refine ⟨C, hC, fun a y I K K' L' D D' P P' e h hD t ht k hk => ?_⟩
  rw [← opc_real (a := a) (I := I) (K := K), opA_vec h.frame]
  exact abs_le_of_sq_le_sq' ((energy_form h.frame h.ne' _).trans (h1 D hD t ht k hk)) (by positivity) |>.2

end PairingMeasurements.State
