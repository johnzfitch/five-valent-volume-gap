/-
Compactness of the finite operators in the half-strip, part 12: the limit of the arrays at every point, as an integral over a rectangle
of the weak limits of the output and of the input.
-/
import HalfStrip.CompactLimit
import HalfStrip.CompactStrong
import HalfStrip.CompactBand

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam Filter Topology

/-- An open rectangle at the origin. -/
def rect (s t : ℝ) : Set (ℝ × ℝ) := Ioo 0 s ×ˢ Ioo 0 t

lemma meas_rect (s t : ℝ) : MeasurableSet (rect s t) := measurableSet_Ioo.prod measurableSet_Ioo
lemma rect_sub {s t : ℝ} (ht : t ≤ Real.pi) : rect s t ⊆ strip := fun _ h => ⟨h.1.1, h.2.1, h.2.2.trans_le ht⟩

lemma int_rect {s t : ℝ} (ht : t ≤ Real.pi) (f g : ℝ × ℝ → ℝ) :
    ∫ p in strip, f p * (rect s t).indicator g p = ∫ p in rect s t, f p * g p := by
  have e : ∀ p, f p * (rect s t).indicator g p = (rect s t).indicator (fun p => f p * g p) p := fun p => by
    by_cases h : p ∈ rect s t
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  simp_rw [e]
  rw [setIntegral_indicator (meas_rect s t), inter_eq_right.2 (rect_sub ht)]

lemma on_rect {s t : ℝ} (ht : t ≤ Real.pi) {f g : ℝ × ℝ → ℝ} (h : IntegrableOn (fun p => f p * (rect s t).indicator g p) strip) :
    IntegrableOn (fun p => f p * g p) (rect s t) :=
  (h.mono_set (rect_sub ht)).congr_fun (fun p hp => by dsimp only; rw [indicator_of_mem hp]) (meas_rect s t)

/-- `weak_dom` with bounds that hold in the end. -/
theorem weak_dom' {f : ℕ → H} {F : H} {A T : ℝ} (hf : ∀ k, ‖f k‖ ≤ A)
    (hw : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y))) {φ : ℕ → ℝ × ℝ → ℝ} {φ₀ r g : ℝ × ℝ → ℝ}
    (hm : ∀ k, Measurable (φ k)) (hr : Measurable r)
    (hb : ∀ᶠ k in atTop, ∀ᵐ p ∂(volume.restrict strip), |φ k p| ≤ (bs T).indicator r p)
    (hl : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => φ k p) atTop (𝓝 (φ₀ p)))
    (hg : IntegrableOn g strip) (hd : ∀ᶠ k in atTop, ∀ᵐ p ∂(volume.restrict strip), |f k p * φ k p| ≤ g p) :
    IntegrableOn (fun p => F p * φ₀ p) strip ∧
      Tendsto (fun k => ∫ p in strip, f k p * φ k p) atTop (𝓝 (∫ p in strip, F p * φ₀ p)) := by
  obtain ⟨k0, h0⟩ := eventually_atTop.1 (hb.and hd)
  have h1 := weak_dom (f := fun k => f (k + k0)) (φ := fun k => φ (k + k0)) (fun k => hf _)
    (fun y => (tendsto_add_atTop_iff_nat k0).2 (hw y)) (fun k => hm _) hr (fun k => (h0 _ (by omega)).1)
    (hl.mono fun p hp => (tendsto_add_atTop_iff_nat k0).2 hp) hg (fun k => (h0 _ (by omega)).2)
  exact ⟨h1.1, (tendsto_add_atTop_iff_nat k0).1 h1.2⟩

lemma kp_one {S : ℕ} (hS : 1 ≤ S) : 1 ≤ kp S := by
  have : (1 : ℝ) ≤ S := by exact_mod_cast hS
  unfold kp; linarith

/-- The row index of a point is at most a multiple of `K`. -/
lemma row_le {S : ℕ} (hS : 1 ≤ S) (s : ℝ) : ((iS S s + 1 : ℕ) : ℝ) ≤ (Real.cosh s + 1) / 2 * kp S := by
  have h1 := kp_one hS
  have h2 := iS_le S s
  push_cast; linarith

/-- The cells of a rectangle lie in a bounded strip. -/
lemma mem_bs {S : ℕ} (hS : 1 ≤ S) {s : ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) (h : iS S p.1 < iS S s + 1) : p ∈ bs (Real.cosh s + 2) := by
  refine ⟨⟨hp.1, ?_⟩, hp.2⟩
  have h1 := kp_one hS
  have h2 := iS_lt_add S p.1
  have h3 := iS_le S s
  have h4 : (iS S p.1 : ℝ) + 1 ≤ iS S s + 1 := by exact_mod_cast h
  have h5 := cosh_ge hp.1
  have h6 : kp S * (Real.cosh p.1 - Real.cosh s) < kp S * 2 := by linarith
  have h7 := lt_of_mul_lt_mul_left h6 (by linarith)
  nlinarith [sq_nonneg (p.1 - 1)]

lemma inF_le {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (j m : ℕ) : |inF c.S w j m| ≤ |w (j + 1) (m + 1)| := by
  unfold inF
  by_cases hn : (j + 1, m + 1) ∈ nds c
  · have hm1 : 2 * m + 1 ≤ c.S := by have := (mem_nds hc).1 hn; omega
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (Ds_ar c.S j hm1).1)
  · rw [hw _ _ hn]; simp

section
variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- The column of a point. For `t = π` these are all columns. -/
noncomputable def cN (S : ℕ) (t : ℝ) : ℕ := min (iT S t + 1) (MM S)

lemma cN_ratio (hc : 0 < c) (h : Grids m dn lam c S o) (t : ℝ) :
    Tendsto (fun k => (cN (S k) t : ℝ) / MM (S k)) atTop (𝓝 ((1 - Real.cos t) / 2)) := by
  have h1 := iT_ratio hc h t
  have h2 := h1.add (Trial.inv_zero (MM_top hc h) 1)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) fun k => ?_ <;> have h3 := MM_pos' (S k) <;> dsimp only
  · have h4 : iT (S k) t ≤ MM (S k) := by
      have h5 := iT_le (S k) t
      have h6 := Real.neg_one_le_cos t
      have : (iT (S k) t : ℝ) ≤ MM (S k) := by nlinarith
      exact_mod_cast this
    have : iT (S k) t ≤ cN (S k) t := le_min (by omega) h4
    gcongr
  · rw [← add_div]
    have : cN (S k) t ≤ iT (S k) t + 1 := min_le_left _ _
    gcongr
    exact_mod_cast this

/-- **The limit of the arrays at a point.** -/
theorem rect_lim (hc : 0 < c) (h : Grids m dn lam c S o) {w : ℕ → ℕ → ℕ → ℝ} (hw : ∀ k, OnNds (sq S o k) (w k)) {f g : ℕ → H}
    (hf : ∀ k, f k =ᵐ[volume.restrict strip] fun p => inF (S k) (w k) (iS (S k) p.1) (iT (S k) p.2))
    (hg : ∀ k, g k =ᵐ[volume.restrict strip] fun p => outF (sq S o k) (w k) (iS (S k) p.1) (iT (S k) p.2))
    (hband : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, BandB (sq S o k) (w k) R C)
    {B : ℝ} (hfB : ∀ k, ‖f k‖ ≤ B) (hgB : ∀ k, ‖g k‖ ≤ B) {F G : H}
    (hF : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y)))
    (hG : ∀ y, Tendsto (fun k => inner ℝ (g k) y) atTop (𝓝 (inner ℝ G y))) {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t)
    (ht : t ≤ Real.pi) : IntegrableOn (fun p => F p * potential m (dn / 2) lam c p) (rect s t) ∧
      Tendsto (fun k => w k (iS (S k) s + 1) (cN (S k) t)) atTop
        (𝓝 ((∫ p in rect s t, G p) - ∫ p in rect s t, F p * potential m (dn / 2) lam c p)) := by
  have hS : ∀ k, 1 ≤ S k := fun k => (sq_data h k).1.pos
  have hcN : ∀ k, cN (S k) t ≤ MM (S k) := fun k => min_le_right _ _
  have hI : Tendsto (fun k => ((iS (S k) s + 1 : ℕ) : ℝ) / MM (S k)) atTop (𝓝 ((Real.cosh s - 1) / 2)) := by
    have := (iS_ratio hc h s).add (Trial.inv_zero (MM_top hc h) 1)
    rw [add_zero] at this
    exact this.congr fun k => by push_cast; ring
  have hN := cN_ratio hc h t
  -- the points outside the closed rectangle
  have out : ∀ p ∈ strip, p.1 ≠ s → p.2 ≠ t → p ∉ rect s t → ∀ᶠ k in atTop,
      ¬ (iS (S k) p.1 < iS (S k) s + 1 ∧ iT (S k) p.2 < cN (S k) t) := by
    intro p hp h1 h2 h3
    rcases lt_or_ge p.1 s with h4 | h4
    · have h5 : t < p.2 := lt_of_le_of_ne (not_lt.1 fun h5 => h3 ⟨⟨hp.1, h4⟩, hp.2.1, h5⟩) h2.symm
      have h6 := Real.cos_lt_cos_of_nonneg_of_le_pi ht0.le hp.2.2.le h5
      filter_upwards [ev_lt hc h (iT_ratio hc h t) (iT_ratio hc h p.2) (by linarith) 0] with k hk
      have : cN (S k) t ≤ iT (S k) t + 1 := min_le_left _ _
      omega
    · have h5 : |s| < |p.1| := by rw [abs_of_pos (show 0 < p.1 from hp.1), abs_of_pos hs]; exact lt_of_le_of_ne h4 h1.symm
      have h6 := Real.cosh_lt_cosh.2 h5
      filter_upwards [ev_lt hc h (iS_ratio hc h s) (iS_ratio hc h p.1) (by linarith) 0] with k hk
      omega
  have ins : ∀ p ∈ rect s t, (Real.cosh p.1 - 1) / 2 < (Real.cosh s - 1) / 2 ∧ (1 - Real.cos p.2) / 2 < (1 - Real.cos t) / 2 := by
    intro p hp
    have h5 : |p.1| < |s| := by rw [abs_of_pos hp.1.1, abs_of_pos hs]; exact hp.1.2
    have h6 := Real.cosh_lt_cosh.2 h5
    have h7 := Real.cos_lt_cos_of_nonneg_of_le_pi hp.2.1.le ht hp.2.2
    constructor <;> linarith
  have lines : ∀ᵐ p ∂(volume.restrict strip), p ∈ strip ∧ p.1 ≠ s ∧ p.2 ≠ t :=
    (ae_restrict_mem meas_strip).and (ae_restrict_of_ae
      ((Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume s)).and
        (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume t))))
  -- the output
  have l1 : Tendsto (fun k => ∫ p in strip, g k p * ph (S k) (iS (S k) s + 1) (cN (S k) t) (iS (S k) p.1) (iT (S k) p.2)) atTop
      (𝓝 (∫ p in strip, G p * (rect s t).indicator (fun _ => 1) p)) := by
    refine weak_bdd (C := 3) (T := Real.cosh s + 2) hgB hG (fun k => (meas_step (S k) _).aestronglyMeasurable) (fun k => ?_) ?_
    · refine ae_strip fun p hp => ?_
      have hm := iT_lt (S k) hp.2.1 hp.2.2
      unfold ph
      split_ifs with h1
      · rw [indicator_of_mem (mem_bs (hS k) hp h1.1), abs_of_nonneg (by positivity)]
        have h2 := Do_ar (S k) (iS (S k) p.1) (hS k) hm
        have h3 : (2 : ℝ) / 3 ≤ √(Do (S k) (iS (S k) p.1) (iT (S k) p.2) * ar (S k) (iS (S k) p.1) (iT (S k) p.2)) :=
          Real.le_sqrt_of_sq_le (by norm_num; linarith)
        rw [div_le_iff₀ (by linarith)]; linarith
      · rw [abs_zero]; exact indicator_nonneg (fun _ _ => by norm_num) p
    · filter_upwards [lines] with p ⟨hp, h1, h2⟩
      by_cases h3 : p ∈ rect s t
      · rw [indicator_of_mem h3]
        exact ph_lim hc h hp hI hN (ins p h3).1 (ins p h3).2
      · rw [indicator_of_notMem h3]
        refine tendsto_const_nhds.congr' ((out p hp h1 h2 h3).mono fun k hk => ?_)
        exact (ite_eq_right hk).symm
  -- the input
  obtain ⟨D, Γ, hwin⟩ := ev_win hc h
  set R : ℝ := (Real.cosh s + 1) / 2 with hR
  have hR0 : 0 ≤ R := by have := Real.cosh_pos s; positivity
  obtain ⟨C, hC, hpsb⟩ := ps_bound D Γ R hR0
  obtain ⟨E, hE, hbd⟩ := hband R
  have hps : ∀ᶠ k in atTop, ∀ j m, |ps (sq S o k) (iS (S k) s + 1) (cN (S k) t) j m| ≤
      C * (1 + kp (S k) / (1 + ((j + m : ℕ) : ℝ)) + kp (S k) / (1 + ((j + (MM (S k) - 1 - m) : ℕ) : ℝ))) := by
    filter_upwards [hwin, ev_cap hc h (R + 3) (D + 2), ev_cap hc h 0 (2 * D)] with k g1 g2 g3 j m
    exact hpsb _ _ _ j m g1 (by rw [sq_S]; linarith) (by linarith) (row_le (hS k) s) (hcN k)
  have off : ∀ k, ∀ p ∈ strip, p ∉ bs (Real.cosh s + 2) →
      ps (sq S o k) (iS (S k) s + 1) (cN (S k) t) (iS (S k) p.1) (iT (S k) p.2) = 0 := fun k p hp hp2 => by
    unfold ps; exact ite_eq_right fun h1 => hp2 (mem_bs (hS k) hp h1.2.1)
  have l2 := weak_dom' (T := Real.cosh s + 2) (r := fun p => C * rh p)
    (φ := fun k p => ps (sq S o k) (iS (S k) s + 1) (cN (S k) t) (iS (S k) p.1) (iT (S k) p.2))
    (φ₀ := (rect s t).indicator (potential m (dn / 2) lam c))
    (g := (bs (Real.cosh s + 2)).indicator fun p => E * C * (1 + R) * gg p) hfB hF
    (fun k => meas_step (S k) _) (rh_meas.const_mul C) ?_ ?_ ?_ ?_
  · refine ⟨on_rect ht l2.1, ?_⟩
    have l3 := l1.sub l2.2
    rw [int_rect ht, int_rect ht] at l3
    simp only [mul_one] at l3
    refine l3.congr fun k => ?_
    rw [arr_integral (sq_data h k).1 (sq_bpos k) (hw k) (iS (S k) s + 1) (hcN k)]
    congr 1
    · exact integral_congr_ae ((hg k).mono fun p hp => by dsimp only; rw [hp]; rfl)
    · exact integral_congr_ae ((hf k).mono fun p hp => by dsimp only; rw [hp]; rfl)
  · filter_upwards [hps] with k hk
    refine ae_strip fun p hp => ?_
    by_cases h1 : p ∈ bs (Real.cosh s + 2)
    · rw [indicator_of_mem h1]; exact ps_point hC hk hp
    · rw [indicator_of_notMem h1, off k p hp h1, abs_zero]
  · filter_upwards [lines] with p ⟨hp, h1, h2⟩
    by_cases h3 : p ∈ rect s t
    · rw [indicator_of_mem h3]
      exact ps_lim hc h hp hI hN (ins p h3).1 (ins p h3).2
    · rw [indicator_of_notMem h3]
      refine tendsto_const_nhds.congr' ((out p hp h1 h2 h3).mono fun k hk => ?_)
      exact (ite_eq_right fun h4 => hk h4.2).symm
  · have h1 := (gg_int (T := Real.cosh s + 2) (by have := Real.cosh_pos s; linarith)).const_mul (E * C * (1 + R))
    exact ((integrable_indicator_iff (meas_bs _)).2 h1).integrableOn
  · filter_upwards [hps, hbd] with k hk hk2
    filter_upwards [hf k, ae_restrict_mem meas_strip] with p h2 hp
    by_cases h1 : p ∈ bs (Real.cosh s + 2)
    · rw [indicator_of_mem h1, h2]
      exact prod_point hC hR0 (sq_data h k).1 hk2 (row_le (hS k) s) hE hk hp
    · rw [indicator_of_notMem h1, off k p hp h1, mul_zero, abs_zero]

end

end HalfStrip
