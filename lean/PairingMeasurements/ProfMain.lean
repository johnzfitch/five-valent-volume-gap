/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the mean and the variance of the sum of the first two pairs to the next order, for the sectors `H = ±2`
(`conditional_mean`) and for the whole state (`unconditional_mean`).
-/
import PairingMeasurements.ProfHalf

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite PhaseRule

variable {i : ℕ}

/-- **The masses of the sectors.** -/
theorem half_mass (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) : Tendsto (fun x : St i => ‖act (sector (spins 2 0 x.1) H) x.2.1‖ ^ 2) (Fl i) (𝓝 (1 / 2)) := by
  have h0 := (zero_mass i).pow 2
  rw [zero_pow two_ne_zero] at h0
  have hb : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun x : St i => 1 / ((x.1 : ℝ) + 1)) (Fl i) (𝓝 0) := lim_base (f := fun b : ℕ => 1 / ((b : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
  have key : ∀ᶠ x : St i in Fl i, ∃ m₁ m₀ m₂ : ℝ, ‖act (sector (spins 2 0 x.1) 2) x.2.1‖ ^ 2 = m₁ ∧ ‖act (sector (spins 2 0 x.1) 0) x.2.1‖ ^ 2 = m₀ ∧
      ‖act (sector (spins 2 0 x.1) (-2)) x.2.1‖ ^ 2 = m₂ ∧ m₁ + m₀ + m₂ = 1 ∧ ((x.1 : ℝ) + 2) * m₁ - x.1 * m₂ = 1 := by
    filter_upwards [ev_base (i := i) (MeanC.state_simple (S := 2) two_pos even_two i), ev_base (i := i) (eventually_ge_atTop 2)] with x hs h2
    obtain ⟨m₁, m₀, m₂, e1, e0, e2, hs1, hs2, -⟩ := sector_moments h2 x.2.1
    obtain ⟨s, hs', hsψ⟩ : ∃ s ∈ ({1, -1} : Set ℝ), IsUnitEigen (spins 2 0 x.1) (s * q 2 0 x.1 i) x.2.1 := by
      rcases x.2.2 with h | h
      · exact ⟨1, by simp, by rwa [one_mul]⟩
      · exact ⟨-1, by simp, by rwa [neg_one_mul]⟩
    have hm := cas_mean hsψ (hs s hs' _ hsψ)
    have a4 : ((spins 2 0 x.1 4 : ℕ) : ℝ) = x.1 := rfl
    refine ⟨m₁, m₀, m₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sector_eq, a4, ← e1]; push_cast; rfl
    · rw [sector_eq, a4, ← e0]; push_cast; rw [add_zero]
    · rw [sector_eq, a4, ← e2]; push_cast; rw [← sub_eq_add_neg]
    · rw [hs1, norm_state]; norm_num
    · rw [← hs2, inner_sub_right, inner_smul_right, hm, inner_self_eq_norm_sq_to_K, norm_state]
      unfold casR
      norm_num
  rcases hH with rfl | rfl
  · have h3 := ((h0.const_sub 1).add ((h0.add_const 0).mul hi)).div_const 2
    rw [sub_zero, mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [key] with x ⟨m₁, m₀, m₂, e1, e0, e2, s1, s2⟩
    rw [e1, e0]
    have hx : (0 : ℝ) < (x.1 : ℝ) + 1 := by positivity
    have : m₂ = 1 - m₁ - m₀ := by linarith
    subst this
    field_simp
    linarith
  · have h3 := ((h0.const_sub 1).sub ((h0.add_const 0).mul hi)).div_const 2
    rw [sub_zero, mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [key] with x ⟨m₁, m₀, m₂, e1, e0, e2, s1, s2⟩
    rw [e2, e0]
    have hx : (0 : ℝ) < (x.1 : ℝ) + 1 := by positivity
    have : m₁ = 1 - m₂ - m₀ := by linarith
    subst this
    field_simp
    linarith

/-- Half the digamma sum minus `log M` on a state. -/
noncomputable def val (x : St i) : ℝ := (inner ℂ x.2.1 (act (digammaSum (spins 2 0 x.1)) x.2.1) : ℂ).re / 2 - bigL 0 x.1

lemma val_eq {x : St i} {e : ℝ} (he : act (digammaSum (spins 2 0 x.1)) x.2.1 = (e : ℂ) • x.2.1) : val x = e / 2 - bigL 0 x.1 := by
  unfold val
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_state]
  norm_num

lemma val_lim (i : ℕ) : Tendsto (fun x : St i => bigL 0 x.1 * (val x + Real.eulerMascheroniConstant)) (Fl i) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [ev_in (value_lim i hε)] with x ⟨e, he, h⟩
  rw [Real.dist_eq, sub_zero, val_eq he]; exact h

lemma val_state (i : ℕ) : ∀ᶠ x : St i in Fl i, act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) x.2.1 = (val x : ℂ) • x.2.1 + (act (endOp (spins 2 0 x.1)) x.2.1 + act (endTwo (spins 2 0 x.1)) x.2.1) := by
  filter_upwards [ev_in (value_lim i one_pos)] with x ⟨e, he, _⟩
  rw [D_state he, val_eq he]

lemma Mild.opD {a : Fin 5 → ℕ} {Q : Op a} (h : Mild Q) (L : ℝ) : Q * opD a L 0 = opD a L 0 * Q := by
  have e : PairingMeasurements.opD a L 0 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) := by
    simp only [PairingMeasurements.opD, funX, funY, logFun, cons_val_zero]
  rw [e, Matrix.mul_add, Matrix.add_mul, h.low, h.mid]

/-- The mean and the variance from the two moments of the rest. -/
lemma moments {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v w d : E} {t : ℝ} (hv : 0 < ‖v‖ ^ 2) (hd : d = (t : ℂ) • v + w) :
    (inner ℂ v d : ℂ).re / ‖v‖ ^ 2 = t + (inner ℂ v w : ℂ).re / ‖v‖ ^ 2 ∧
      ‖d‖ ^ 2 / ‖v‖ ^ 2 - ((inner ℂ v d : ℂ).re / ‖v‖ ^ 2) ^ 2 = ‖w‖ ^ 2 / ‖v‖ ^ 2 - ((inner ℂ v w : ℂ).re / ‖v‖ ^ 2) ^ 2 := by
  have hs : ∀ u : E, (inner ℂ u u : ℂ).re = ‖u‖ ^ 2 := fun u => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h1 : (inner ℂ v d : ℂ).re = t * ‖v‖ ^ 2 + (inner ℂ v w : ℂ).re := by
    rw [hd, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hs]
  have h3 : (inner ℂ w v : ℂ).re = (inner ℂ v w : ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have h2 : ‖d‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 + 2 * t * (inner ℂ v w : ℂ).re + ‖w‖ ^ 2 := by
    rw [← hs d, hd]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.add_re, Complex.conj_ofReal, Complex.re_ofReal_mul, hs, h3]
    ring
  rw [h1, h2]
  generalize ‖v‖ ^ 2 = N at hv
  have hN := hv.ne'
  constructor
  · rw [add_div, mul_div_cancel_right₀ _ hN]
  · field_simp; ring

/-- **The mean and the variance after a projection.** -/
theorem moments_lim {Q : (b : ℕ) → Op (spins 2 0 b)} (hQ : ∀ b, Mild (Q b)) (hm : ∀ b, mir b * Q b = Q b * mir b) {p c₁ c₂ : ℝ} (hp : 0 < p)
    (hmass : Tendsto (fun x : St i => ‖act (Q x.1) x.2.1‖ ^ 2) (Fl i) (𝓝 p))
    (h1 : Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 c₁))
    (h2 : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i) (𝓝 c₂)) :
    Tendsto (fun x : St i => bigL 0 x.1 * ((inner ℂ (act (Q x.1) x.2.1) (act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) (act (Q x.1) x.2.1)) : ℂ).re / ‖act (Q x.1) x.2.1‖ ^ 2 + Real.eulerMascheroniConstant))
        (Fl i) (𝓝 (c₁ / p)) ∧
      Tendsto (fun x : St i => bigL 0 x.1 * (‖act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) (act (Q x.1) x.2.1)‖ ^ 2 / ‖act (Q x.1) x.2.1‖ ^ 2 -
        ((inner ℂ (act (Q x.1) x.2.1) (act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) (act (Q x.1) x.2.1)) : ℂ).re / ‖act (Q x.1) x.2.1‖ ^ 2) ^ 2)) (Fl i) (𝓝 (c₂ / p)) := by
  have k1 := second_mean hm h1
  have k2 := second_square hm h2
  have k3 := cross_lim hQ (first_all i) (second_all i)
  let w : (x : St i) → EuclideanSpace ℂ (SpinIndex (spins 2 0 x.1)) := fun x => act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1) + act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)
  have hA : Tendsto (fun x : St i => bigL 0 x.1 * (inner ℂ (act (Q x.1) x.2.1) (w x) : ℂ).re) (Fl i) (𝓝 c₁) := by
    have h := (h1.add k1).div_const 2
    rw [add_self_div_two] at h
    refine h.congr fun x => ?_
    change _ = bigL 0 x.1 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1) + act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)) : ℂ).re
    rw [inner_add_right, Complex.add_re, rt_big]; ring
  have hB : Tendsto (fun x : St i => bigL 0 x.1 * ‖w x‖ ^ 2) (Fl i) (𝓝 c₂) := by
    have h := ((h2.add k2).div_const 2).add k3
    rw [add_self_div_two, add_zero] at h
    refine h.congr fun x => ?_
    change _ = bigL 0 x.1 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1) + act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)‖ ^ 2
    have h3 := norm_add_sq (𝕜 := ℂ) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) (act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1))
    change _ = _ + 2 * (inner ℂ _ _ : ℂ).re + _ at h3
    rw [h3, rt_big]; ring
  have hev : ∀ᶠ x : St i in Fl i, 0 < ‖act (Q x.1) x.2.1‖ ^ 2 ∧ act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) (act (Q x.1) x.2.1) = (val x : ℂ) • act (Q x.1) x.2.1 + w x := by
    filter_upwards [hmass.eventually (lt_mem_nhds hp), val_state i] with x a1 a2
    refine ⟨a1, ?_⟩
    rw [← MeanC.act_comp, ← (hQ x.1).opD, MeanC.act_comp, a2]
    change act (Q x.1) _ = _ • act (Q x.1) _ + (act (Q x.1) _ + act (Q x.1) _)
    unfold act
    rw [map_add, map_add, map_smul]
  have hL : Tendsto (fun x : St i => bigL 0 x.1) (Fl i) atTop := by
    refine lim_base (f := fun b => bigL 0 b) ?_
    simp_rw [Share.bigL_eq]
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hAp := hA.div hmass hp.ne'
  have hBp := hB.div hmass hp.ne'
  constructor
  · have h := (val_lim i).add hAp
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hev] with x ⟨a1, a2⟩
    rw [(moments a1 a2).1, Pi.div_apply]; ring
  · have h := hBp.sub ((hAp.pow 2).div_atTop hL)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hev, hL.eventually_gt_atTop 0] with x ⟨a1, a2⟩ a3
    rw [(moments a1 a2).2, Pi.div_apply, Pi.div_apply]
    field_simp

/-- **The mean and the variance in the sectors `H = ±2`.** -/
theorem conditional_mean (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let v := act (sector (spins 2 0 b) H) ψ
    let μ := (inner ℂ v (act (opD (spins 2 0 b) (bigL 0 b) 0) v)).re / ‖v‖ ^ 2
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - constC| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) v‖ ^ 2 / ‖v‖ ^ 2 - μ ^ 2) - constV| < ε := by
  obtain ⟨h1, h2⟩ := moments_lim (Q := fun b => sector _ H) (fun b => mild_sector _ H) (fun b => mir_sector b H) one_half_pos (half_mass i hH) (sector_mean i hH) (sector_square i hH)
  rw [mul_div_cancel_left₀ _ one_half_pos.ne'] at h1 h2
  exact ev_out (((Metric.tendsto_nhds.1 h1) ε hε).and ((Metric.tendsto_nhds.1 h2) ε hε))

/-- **The mean and the variance for the whole state.** -/
theorem unconditional_mean (i : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let μ := (inner ℂ ψ (act (opD (spins 2 0 b) (bigL 0 b) 0) ψ)).re
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - (constC + Real.eulerMascheroniConstant - 1 / 2)| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) ψ‖ ^ 2 - μ ^ 2) -
        (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)| < ε := by
  obtain ⟨h1, h2⟩ := moments_lim (i := i) (Q := fun b => 1) (fun b => mild_one _) (fun b => by rw [Matrix.one_mul, Matrix.mul_one]) one_pos
    (tendsto_const_nhds.congr fun x => by rw [act_one, norm_state, one_pow]) (one_mean i) (one_square i)
  rw [div_one] at h1 h2
  refine ev_out ?_
  filter_upwards [(Metric.tendsto_nhds.1 h1) ε hε, (Metric.tendsto_nhds.1 h2) ε hε] with x h3 h4
  rw [Real.dist_eq, act_one, norm_state, one_pow, div_one] at h3 h4
  rw [div_one] at h4
  exact ⟨h3, h4⟩

end PairingMeasurements.Prof
