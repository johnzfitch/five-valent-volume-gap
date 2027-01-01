/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the limits of `ProfOne` and `ProfTwo` for the identity and for the sectors `H = ±2`, and the masses of the sectors:
the sector `H = 0` is empty in the limit and the other two have the mass one half (`half_mass`).
-/
import PairingMeasurements.ProfCross
import PairingMeasurements.ProfMass
import PairingMeasurements.ProfValue
import PairingMeasurements.StateZero
import PairingMeasurements.StateOrdK

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite PhaseRule

variable {i : ℕ}

lemma act_one {a : Fin 5 → ℕ} (v : EuclideanSpace ℂ (SpinIndex a)) : act (1 : Op a) v = v := by unfold act; rw [Matrix.toLpLin_one]; rfl

lemma lim_one (κ : ℤ × ℤ → ℝ) (T : ℕ) (h : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (1 : Op (spins 2 0 x.1)) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, ((κ (pt l (l - 1)) * lo l) ^ 2 + (κ (pt l (l + 1)) * hi l) ^ 2))) :=
  (norm_lim h).congr fun x => by rw [act_one]

lemma lim_sector {H : ℤ} (hH : H = 2 ∨ H = -2) (κ : ℤ × ℤ → ℝ) (T : ℕ) (h : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (sector (spins 2 0 x.1) H) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, 1 / 2 * amp κ l ^ 2)) := by
  rw [← mul_sum]; exact part_lim h hH

theorem one_square (i : ℕ) : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (1 : Op (spins 2 0 x.1)) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i)
    (𝓝 (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)) :=
  end_square (Q := fun b => 1) (fun b => mild_one _) (q := fun κ l => (κ (pt l (l - 1)) * lo l) ^ 2 + (κ (pt l (l + 1)) * hi l) ^ 2) lim_one (fun l => by positivity)
    (fun T l hl => by simp only [lowK_pt hl]) sum_square

theorem one_mean (i : ℕ) : Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (1 : Op (spins 2 0 x.1)) x.2.1) (act (1 : Op (spins 2 0 x.1)) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i)
    (𝓝 (constC + Real.eulerMascheroniConstant - 1 / 2)) :=
  end_mean (Q := fun b => 1) (fun b => mild_one _) (q := fun κ l => (κ (pt l (l - 1)) * lo l) ^ 2 + (κ (pt l (l + 1)) * hi l) ^ 2) lim_one
    (fun T l hl => by simp only [lowK_pt hl]; ring) sum_mean

lemma amp_low {T l : ℕ} (h : l < T) : amp (lowK T gg) l = amp gg l := by unfold amp; rw [lowK_pt h, lowK_pt h]

theorem sector_square (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (sector (spins 2 0 x.1) H) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i)
    (𝓝 (1 / 2 * constV)) :=
  end_square (Q := fun b => sector _ H) (fun b => mild_sector _ H) (q := fun κ l => 1 / 2 * amp κ l ^ 2) (lim_sector hH) (fun l => by positivity)
    (fun T l hl => by simp only [amp_low hl]) ((sum_V.const_mul (1 / 2)).congr fun T => by rw [mul_sum])

theorem sector_mean (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (sector (spins 2 0 x.1) H) x.2.1) (act (sector (spins 2 0 x.1) H) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 (1 / 2 * constC)) :=
  end_mean (Q := fun b => sector _ H) (fun b => mild_sector _ H) (q := fun κ l => 1 / 2 * amp κ l ^ 2) (lim_sector hH)
    (m := fun l => 1 / 2 * (amp (fun _ => 1) l * amp gg l)) (fun T l hl => by unfold amp; simp only [lowK_pt hl]; ring) ((sum_C.const_mul (1 / 2)).congr fun T => by rw [mul_sum])

lemma rt_top : Tendsto (fun x : St i => rt x.1) (Fl i) atTop := by
  refine lim_base (f := rt) (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp ?_).const_mul_atTop two_pos))
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma norm_state (x : St i) : ‖x.2.1‖ = 1 := by
  rcases x.2.2 with h | h
  · exact h.2.1
  · exact h.2.1

lemma act_parts {a : Fin 5 → ℕ} (c d : ℂ) (A B C : Op a) (v : EuclideanSpace ℂ (SpinIndex a)) : act (c • A - d • (1 : Op a) + (B + C)) v = c • act A v - d • v + (act B v + act C v) := by
  have h : act (c • A - d • (1 : Op a) + (B + C)) v = c • act A v - d • act (1 : Op a) v + (act B v + act C v) := by
    unfold act; rw [map_add, map_add, map_sub, map_smul, map_smul]; rfl
  rw [h, act_one]

/-- `D` on a state. -/
lemma D_state {x : St i} {e : ℝ} (he : act (digammaSum (spins 2 0 x.1)) x.2.1 = (e : ℂ) • x.2.1) : act (opD (spins 2 0 x.1) (bigL 0 x.1) 0) x.2.1 =
    ((e / 2 - bigL 0 x.1 : ℝ) : ℂ) • x.2.1 + (act (endOp (spins 2 0 x.1)) x.2.1 + act (endTwo (spins 2 0 x.1)) x.2.1) := by
  rw [opD_ends, act_parts, he, smul_smul]
  congr 1
  rw [← sub_smul]
  congr 1
  push_cast; ring

lemma end_small {f : St i → ℝ} (hf : ∀ x, 0 ≤ f x) {S : ℝ} (h : Tendsto (fun x : St i => rt x.1 ^ 2 * f x ^ 2) (Fl i) (𝓝 S)) : Tendsto f (Fl i) (𝓝 0) := by
  have h0 : Tendsto (fun x : St i => rt x.1 * f x) (Fl i) (𝓝 √S) := h.sqrt.congr fun x => sqrt_two (rt_nonneg x.1) (hf x)
  refine (h0.div_atTop rt_top).congr' ?_
  filter_upwards [rt_top.eventually_gt_atTop 0] with x hx
  rw [mul_div_cancel_left₀ _ hx.ne']

theorem first_all (i : ℕ) : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (endOp (spins 2 0 x.1)) x.2.1‖ ^ 2) (Fl i) (𝓝 (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)) :=
  (one_square i).congr fun x => by rw [act_one]

theorem second_all (i : ℕ) : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (endTwo (spins 2 0 x.1)) x.2.1‖ ^ 2) (Fl i) (𝓝 (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)) :=
  (second_square (Q := fun b => 1) (fun b => by rw [Matrix.one_mul, Matrix.mul_one]) (one_square i)).congr fun x => by rw [act_one]

lemma tau_zero : tau 0 0 0 + Real.eulerMascheroniConstant ≠ 0 := by
  have e : tau 0 0 0 = psi (1 / 2) := by unfold tau qh kap; simp
  have h1 : psi (1 / 2) < psi 1 := by
    have h : psi (1 / 2) = -(Real.eulerMascheroniConstant + 2 * Real.log 2) := by
      unfold psi
      have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      rw [logDeriv_apply, Real.hasDerivAt_Gamma_one_half.deriv, Real.Gamma_one_half_eq, div_eq_iff h2]; ring
    rw [h, psi_one]
    linarith [Real.log_pos one_lt_two]
  rw [psi_one] at h1
  rw [e]
  exact (by linarith : psi (1 / 2) + Real.eulerMascheroniConstant < 0).ne

lemma D_zero {x : St i} {e : ℝ} (he : act (digammaSum (spins 2 0 x.1)) x.2.1 = (e : ℂ) • x.2.1) :
    act (opD (spins 2 0 x.1) (bigL 0 x.1) 0 - ∑ H ∈ sectors 2, (tau 0 0 H : ℂ) • sector (spins 2 0 x.1) H) x.2.1 =
      ((e / 2 - bigL 0 x.1 : ℝ) : ℂ) • x.2.1 + (act (endOp (spins 2 0 x.1)) x.2.1 + act (endTwo (spins 2 0 x.1)) x.2.1) - ∑ H ∈ sectors 2, (tau 0 0 H : ℂ) • act (sector (spins 2 0 x.1) H) x.2.1 := by
  rw [act_sectors (opD (spins 2 0 x.1) (bigL 0 x.1) 0) (sectors 2) (fun H => (tau 0 0 H : ℂ)) x.2.1, D_state he]

lemma sector_self {a : Fin 5 → ℕ} (c : ℤ → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : act (sector a 0) (∑ H ∈ sectors 2, c H • act (sector a H) v) = c 0 • act (sector a 0) v := by
  have h1 : ∀ H ∈ sectors 2, H ≠ 0 → act (sector a 0) (act (sector a H) v) = 0 := fun H _ h0 => by
    rw [← MeanC.act_comp, sector_eq, sector_eq, sq_mul _ _ (by
      intro h
      have : (H : ℝ) = ((0 : ℤ) : ℝ) := by linarith
      exact h0 (by exact_mod_cast this))]
    unfold act; rw [map_zero]; rfl
  have h2 : act (sector a 0) (∑ H ∈ sectors 2, c H • act (sector a H) v) = ∑ H ∈ sectors 2, c H • act (sector a 0) (act (sector a H) v) := by
    unfold act; rw [map_sum]; exact sum_congr rfl fun H _ => map_smul _ _ _
  rw [h2, sum_eq_single_of_mem 0 (by decide) fun H hH h0 => by rw [h1 H hH h0, smul_zero], ← MeanC.act_comp, (mild_sector a 0).idem]

lemma zero_step {b : ℕ} {v u w : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))} {c C L t : ℝ} (hc : c = tau 0 0 0 + Real.eulerMascheroniConstant) (hc0 : 0 < |c|) (hL : 1 ≤ L)
    (h4 : |L * (t + Real.eulerMascheroniConstant)| < |c| / 2) (h1 : ‖(t : ℂ) • v + (u + w) - ∑ H ∈ sectors 2, (tau 0 0 H : ℂ) • act (sector (spins 2 0 b) H) v‖ ≤ C / √L) :
    ‖act (sector (spins 2 0 b) 0) v‖ ≤ 2 / |c| * (|C| / √L + (‖u‖ + ‖w‖)) := by
  have hQ := mild_sector (spins 2 0 b) 0
  have h5 : |t + Real.eulerMascheroniConstant| < |c| / 2 := by
    rw [abs_mul, abs_of_pos (by linarith)] at h4
    nlinarith [abs_nonneg (t + Real.eulerMascheroniConstant)]
  have h6 : |c| / 2 ≤ |t - tau 0 0 0| := by
    have e : c = (t + Real.eulerMascheroniConstant) - (t - tau 0 0 0) := by rw [hc]; ring
    have := abs_sub (t + Real.eulerMascheroniConstant) (t - tau 0 0 0)
    rw [← e] at this
    linarith
  have h7 : ((t - tau 0 0 0 : ℝ) : ℂ) • act (sector (spins 2 0 b) 0) v =
      act (sector (spins 2 0 b) 0) ((t : ℂ) • v + (u + w) - ∑ H ∈ sectors 2, (tau 0 0 H : ℂ) • act (sector (spins 2 0 b) H) v) - act (sector (spins 2 0 b) 0) (u + w) := by
    have h8 : ∀ x y z : EuclideanSpace ℂ (SpinIndex (spins 2 0 b)), act (sector (spins 2 0 b) 0) ((t : ℂ) • x + y - z) = (t : ℂ) • act (sector (spins 2 0 b) 0) x + act (sector (spins 2 0 b) 0) y - act (sector (spins 2 0 b) 0) z :=
      fun x y z => by unfold act; rw [map_sub, map_add, map_smul]
    rw [h8, sector_self fun H => (tau 0 0 H : ℂ)]
    push_cast
    module
  have h9 := congrArg norm h7
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h9
  have h10 := (h9.le.trans (norm_sub_le _ _)).trans (add_le_add ((hQ.norm_le _).trans h1) ((hQ.norm_le _).trans (norm_add_le _ _)))
  have h11 := mul_le_mul_of_nonneg_right h6 (norm_nonneg (act (sector (spins 2 0 b) 0) v))
  have h12 : C / √L ≤ |C| / √L := div_le_div_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  linarith

/-- The sector `H = 0` is empty in the limit. -/
theorem zero_mass (i : ℕ) : Tendsto (fun x : St i => ‖act (sector (spins 2 0 x.1) 0) x.2.1‖) (Fl i) (𝓝 0) := by
  have g1 := end_small (fun x => norm_nonneg _) (first_all i)
  have g2 := end_small (fun x => norm_nonneg _) (second_all i)
  obtain ⟨C, hC⟩ := d_zero_state (S := 2) two_pos 0 (by simp) i
  have g3 : Tendsto (fun x : St i => |C| / √(bigL 0 x.1)) (Fl i) (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ?_)
    refine lim_base (f := fun b => bigL 0 b) ?_
    simp_rw [Share.bigL_eq]
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = tau 0 0 0 + Real.eulerMascheroniConstant := ⟨_, rfl⟩
  have hc0 : 0 < |c| := abs_pos.2 (hc ▸ tau_zero)
  have g4 : Tendsto (fun x : St i => bigL 0 x.1) (Fl i) atTop := by
    refine lim_base (f := fun b => bigL 0 b) ?_
    simp_rw [Share.bigL_eq]
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have key : ∀ᶠ x : St i in Fl i, ‖act (sector (spins 2 0 x.1) 0) x.2.1‖ ≤ 2 / |c| * (|C| / √(bigL 0 x.1) + (‖act (endOp (spins 2 0 x.1)) x.2.1‖ + ‖act (endTwo (spins 2 0 x.1)) x.2.1‖)) := by
    filter_upwards [ev_in hC, ev_in (value_lim i (half_pos hc0)), g4.eventually_ge_atTop 1] with x h1 h2 h3
    obtain ⟨e, he, h4⟩ := h2
    rw [D_zero he] at h1
    exact zero_step hc hc0 h3 h4 h1
  refine squeeze_zero' (.of_forall fun x => norm_nonneg _) key ?_
  have := (g3.add (g1.add g2)).const_mul (2 / |c|)
  rwa [add_zero, add_zero, mul_zero] at this

end PairingMeasurements.Prof
