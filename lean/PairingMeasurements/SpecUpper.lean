/-
The number of levels below an energy, from above.
-/
import PairingMeasurements.SpecWave

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- `L` and `log n`. -/
lemma Sec.L_near (h : Sec al be Δ C₀ Ct D D' P P' L) (hC₀ : 0 ≤ C₀) {n₀ : ℕ} (hn : n₀ ≤ D.n) (hn₀ : Real.exp C₀ ≤ n₀) : |L - Real.log D.n| ≤ 1 ∧ Real.log n₀ - 1 ≤ L ∧ 1 ≤ (n₀ : ℝ) := by
  have h1 : (n₀ : ℝ) ≤ D.n := by exact_mod_cast hn
  have h2 := Real.add_one_le_exp C₀
  have h3 : (1 : ℝ) ≤ n₀ := by linarith
  have h4 : |L - Real.log D.n| ≤ 1 := h.hL.trans ((div_le_one (by linarith)).2 (by linarith))
  exact ⟨h4, by have := Real.log_le_log (by linarith) h1; have := (abs_le.1 h4).1; linarith, h3⟩

/-- The right end in terms of the bands. -/
lemma band_right {i : ℕ} (hL : |L - Real.log D.n| ≤ 1) (hL0 : 0 ≤ L) (hn : 1 ≤ D.n) (hi : (D.n : ℝ) ≤ 32 * (1 + i)) : ⌊L⌋₊ ≤ Form.band (D.ell i) + 6 := by
  have hal := (abs_nonneg _).trans D.hbe
  have hn' : (1 : ℝ) ≤ D.n := by exact_mod_cast hn
  have h1 : Real.log D.n ≤ Real.log 32 + Real.log (1 + (i : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; exact Real.log_le_log (by linarith) hi
  have h2 : Real.log 32 ≤ 4 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
  have h3 : Real.log (1 + (i : ℝ)) ≤ Real.log (1 + D.ell i) := Real.log_le_log (by positivity) (by unfold Dat.ell; linarith)
  have h4 : Real.log (1 + D.ell i) < Form.band (D.ell i) + 1 := Nat.lt_floor_add_one _
  have h5 := Nat.floor_le hL0
  have h6 := (abs_le.1 hL).2
  have : ((⌊L⌋₊ : ℕ) : ℝ) < (Form.band (D.ell i) + 6 : ℕ) := by push_cast; linarith
  exact_mod_cast this.le

open Classical in
/-- The mass on the exceptional indices. -/
lemma Sec.bad (h : Sec al be Δ C₀ Ct D D' P P' L) (hL : |L - Real.log D.n| ≤ 1) (hL0 : 0 ≤ L) (hn : 1 ≤ D.n) (l T : ℕ) (hT : 7 ≤ T) (hTL : T ≤ ⌊L⌋₊) {E : ℝ} (v : ℕ → ℂ) (hE : En D P L v ≤ E * nsq D v) :
    ∑ i ∈ range D.n with isBad D.n l i, ‖v i‖ ^ 2 ≤ ∑ i ∈ range D.n with i < l, ‖v i‖ ^ 2 +
      (2 * ((E + Ct) * nsq D v) + 2 * T * ∑ κ ∈ range D.n, (if Form.band (D.kay κ) < T then 1 else 0) * ‖tv D P v κ‖ ^ 2) / (T - 6) := by
  have h1 := h.tail v 6 T (by omega) hTL
  have hT' : (7 : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : ∑ i ∈ range D.n, (if ⌊L⌋₊ ≤ Form.band (D.ell i) + 6 then 1 else 0) * ‖v i‖ ^ 2 ≤ (2 * ((E + Ct) * nsq D v) + 2 * T * ∑ κ ∈ range D.n, (if Form.band (D.kay κ) < T then 1 else 0) * ‖tv D P v κ‖ ^ 2) / (T - 6) := by
    rw [le_div_iff₀ (by linarith)]; push_cast at h1; linarith
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h0 := sq_nonneg ‖v i‖
  by_cases c1 : i < l
  · rw [ite_eq_left (show isBad D.n l i from Or.inl c1), ite_eq_left c1]
    split_ifs <;> linarith
  · rw [ite_eq_right c1]
    by_cases c2 : (D.n : ℝ) ≤ 32 * (1 + i)
    · rw [ite_eq_left (show isBad D.n l i from Or.inr c2), ite_eq_left (band_right hL hL0 hn c2)]; linarith
    · rw [ite_eq_right (show ¬isBad D.n l i from fun h => h.elim c1 c2)]; split_ifs <;> linarith

lemma low_band {D : Dat} {T κ : ℕ} (hκ : Form.band (D.kay κ) < T) : κ < ⌈Real.exp T⌉₊ := by
  have h1 : Real.log (1 + D.kay κ) < Form.band (D.kay κ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((Form.band (D.kay κ) : ℕ) : ℝ) + 1 ≤ T := by exact_mod_cast hκ
  have h0 := Positive.kay_nonneg (D := D) 0
  have h3 : (κ : ℝ) < Real.exp T := by
    have := Positive.kay_eq (D := D) κ
    have h4 : 1 + D.kay κ < Real.exp T := (Real.log_lt_iff_lt_exp (by have : (0 : ℝ) ≤ κ := κ.cast_nonneg; linarith)).1 (by linarith)
    linarith
  exact_mod_cast h3.trans_le (Nat.le_ceil _)

/-- The linear conditions on a vector. -/
noncomputable def cond (D : Dat) (P : ℕ → ℕ → ℝ) (l r : ℕ) : EuclideanSpace ℂ (Fin D.n) →ₗ[ℂ] (Fin (l + r) → ℂ) where
  toFun v i := if (i : ℕ) < l then ex v i else tv D P (ex v) (i - l)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    split_ifs
    · exact ex_add u v i
    · rw [← tv_add]; congr 1; funext j; exact ex_add u v j
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · exact ex_smul a v i
    · rw [← tv_smul]; congr 1; funext j; exact ex_smul a v j

lemma cond_zero {l r : ℕ} {v : EuclideanSpace ℂ (Fin D.n)} (h : cond D P l r v = 0) : (∀ i < l, ex v i = 0) ∧ ∀ κ < r, tv D P (ex v) κ = 0 := by
  refine ⟨fun i hi => ?_, fun κ hκ => ?_⟩
  · have := congrFun h ⟨i, by omega⟩
    change (if i < l then _ else _) = (0 : ℂ) at this
    rwa [ite_eq_left hi] at this
  · have := congrFun h ⟨l + κ, by omega⟩
    change (if l + κ < l then _ else tv D P (ex v) (l + κ - l)) = (0 : ℂ) at this
    rwa [ite_eq_right (by omega), show l + κ - l = κ by omega] at this

/-- **The number of levels from above.** -/
theorem upper_count (al be Δ C₀ Ct E p δ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (hp : 0 ≤ p) (hδ : 0 < δ) (hE : ∀ p' ≥ p, E + δ ≤ mm ((al - be + 1) / 2) p') :
    ∃ (K : ℝ) (n₀ : ℕ), ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e →
      ((univ.filter fun j => e j ≤ E).card : ℝ) ≤ p * L / Real.pi + K := by
  obtain ⟨Y, c, ε, l, n₁, hY, hc, hε, hfr⟩ := frame al be Δ (max E 0) hbe (le_max_right _ _)
  obtain ⟨C, n₂, hC, hres⟩ := wav_norm al be Δ C₀ Ct Y hbe hΔ hY.le hC₀
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * (max E 0 + Ct) / ε + 7)
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (Real.exp C₀ + Real.exp (T + 2))
  have hE0 : 0 ≤ max E 0 := le_max_right _ _
  have hT7 : (7 : ℝ) ≤ T := le_trans (by have : 0 ≤ 2 * (max E 0 + Ct) / ε := by positivity
                                         linarith) hT
  set r := ⌈Real.exp (T : ℝ)⌉₊ with hr
  refine ⟨1 + (l + r) + (2 * Y / Real.pi + 1) * (C ^ 2 / δ ^ 2) / c, max n₁ (max n₂ n₃), fun D D' P P' L h hn w e hd => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hL1, hL2, hL3⟩ := h.L_near hC₀ hn3 (by linarith [Real.exp_pos ((T : ℝ) + 2)])
  have hLT : (T : ℝ) + 1 ≤ L := by
    have := (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n₃)).2 (by linarith [Real.exp_pos C₀] : Real.exp (T + 2) ≤ n₃)
    linarith
  have hL0 : 1 ≤ L := by linarith
  have hD1 : 1 ≤ D.n := by have : (1 : ℝ) ≤ D.n := hL3.trans (by exact_mod_cast hn3)
                           exact_mod_cast this
  have hπ := Real.pi_pos
  set Sm := ⌊2 * Y * L / Real.pi⌋₊ + 1 with hSm
  have hSle : ∀ s < Sm, |ys L s| ≤ Y := fun s hs => by
    have h1 : (s : ℝ) ≤ 2 * Y * L / Real.pi := (Nat.le_floor_iff (by positivity)).1 (by omega)
    rw [le_div_iff₀ hπ] at h1
    unfold ys
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
  have hS : (Sm : ℝ) ≤ (2 * Y / Real.pi + 1) * L := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * Y * L / Real.pi by positivity)
    rw [hSm]; push_cast
    have : 2 * Y * L / Real.pi = 2 * Y / Real.pi * L := by ring
    nlinarith
  set s₁ := ⌊p * L / Real.pi⌋₊ + 1 with hs₁
  have hup := hd.upper (E := E) hδ (mul_pos hc (by linarith : 0 < L)) (S := Sm) (s₁ := s₁) (u := wav D L) (m := lev ((al - be + 1) / 2) L) (C := C) (cond D P l r)
    (fun s hs => hres D D' P P' L h hn2 s (hSle s hs)) (fun s hs _ => hE _ ?_) (fun v hv hv0 => ?_)
  · have h1 := Nat.floor_le (show 0 ≤ p * L / Real.pi by positivity)
    have h2 : (Sm : ℝ) * (C ^ 2 / δ ^ 2) / (c * L) ≤ (2 * Y / Real.pi + 1) * (C ^ 2 / δ ^ 2) / c := by
      rw [div_le_div_iff₀ (by positivity) hc]
      have : (Sm : ℝ) * (C ^ 2 / δ ^ 2) * c ≤ ((2 * Y / Real.pi + 1) * L) * (C ^ 2 / δ ^ 2) * c := by gcongr
      linarith
    rw [hs₁] at hup; push_cast at hup; linarith
  · have h1 : p * L / Real.pi < s := by
      have := Nat.lt_floor_add_one (p * L / Real.pi)
      have h2 : ((⌊p * L / Real.pi⌋₊ + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
      push_cast at h2; linarith
    rw [div_lt_iff₀ hπ] at h1
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  · obtain ⟨c1, c2⟩ := cond_zero hv0
    have hv' : En D P L (ex v) ≤ max E 0 * nsq D (ex v) := by
      rw [← opT_form, nsq_ex]
      exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hb := h.bad hL1 (by linarith) hD1 l T (by exact_mod_cast hT7) (Nat.le_floor (by linarith)) (ex v) hv'
    have z1 : ∑ i ∈ range D.n with i < l, ‖ex v i‖ ^ 2 = 0 := sum_eq_zero fun i hi => by rw [c1 i (mem_filter.1 hi).2]; simp
    have z2 : ∑ κ ∈ range D.n, (if Form.band (D.kay κ) < T then 1 else 0) * ‖tv D P (ex v) κ‖ ^ 2 = 0 := sum_eq_zero fun κ _ => by
      by_cases hk : Form.band (D.kay κ) < T
      · rw [c2 κ (low_band hk)]; simp
      · rw [ite_eq_right hk, zero_mul]
    rw [z1, z2, mul_zero, add_zero, zero_add] at hb
    have hq : 0 ≤ nsq D (ex v) := by rw [nsq_ex]; exact sq_nonneg _
    have := hfr D P h.par h.two.sys hn1 L hL1 (ex v) hv' (hb.trans ?_)
    · rw [nsq_ex] at this
      simp only [inner_wav]; exact this
    · rw [div_le_iff₀ (by linarith)]
      have h3 : 2 * (max E 0 + Ct) ≤ ε * (T - 6) := by
        have : 2 * (max E 0 + Ct) / ε ≤ T - 6 := by linarith
        rw [div_le_iff₀ hε] at this; linarith
      nlinarith

end PairingMeasurements.Spec
