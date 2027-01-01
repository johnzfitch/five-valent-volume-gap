/-
"Four Outer Spins at Fixed Differences", Section 2: `D² d` is bounded from below on the sources and from above on the outputs of a bounded
strip, and tends to `4` at each interior point.
-/
import HalfStrip.SamplingOp
import SquareRootGrowth.TrialLimits

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth SquareRootGrowth.Trial VolumeGap UniformGap

variable {c : Spins} {i l : ℕ}

lemma Dsq_src (h : 2 * l + 1 ≤ c.S) : c.Dsq (sit c.S 1 i l) = dd (2 * i + 1) (2 * l + 1) (c.S - (2 * l + 1)) := by
  refine Dsq_of_coords (by omega) ?_ ?_ <;> simp only [sit] <;> omega

lemma Dsq_out (h : 2 * l ≤ c.S) : c.Dsq (sit c.S 0 i l) = dd (2 * i) (2 * l) (c.S - 2 * l) := by
  refine Dsq_of_coords (by omega) ?_ ?_ <;> simp only [sit] <;> omega

lemma src_col {S o₂ o₃ o₄ o₅ : ℕ} (h : sit S 1 i l ∈ gridSite S o₂ o₃ o₄ o₅) : 2 * l + 1 ≤ S := by
  have h' := mem_gridSite.1 h; simp only [sit] at h'; omega

lemma out_col {S o₂ o₃ o₄ o₅ : ℕ} (h : sit S 0 i l ∈ gridSite S o₂ o₃ o₄ o₅) : 2 * l ≤ S := by
  have h' := mem_gridSite.1 h; simp only [sit] at h'; omega

lemma kk_two (S : ℕ) : (S : ℝ) = 2 * kk S - 1 := by unfold kk; ring

/-- The area from below. -/
lemma ar_ge {S : ℕ} (hl : l < mm S) :
    1 ≤ ar S i l ^ 2 * (((i : ℝ) + 1) * (kk S + i + 1) * ((l + 1) * (mm S - l))) := by
  have h1 := rs_step_ge (kk_pos S) i
  have h2 := mt_step_ge (mm_pos S) hl
  unfold ar
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
    _ = _ := by ring

/-- `D² d ≥ 1` on the sources. -/
lemma src_ge (h : 2 * l + 1 ≤ c.S) : 1 ≤ c.Dsq (sit c.S 1 i l) * ar c.S i l := by
  have hl : l < mm c.S := by unfold mm; omega
  have hD := dd_pos (2 * i + 1) (2 * l + 1) (c.S - (2 * l + 1))
  have h2 := dd_sq_ge_rho (r := 2 * i + 1) (s := 2 * l + 1) (t := c.S - (2 * l + 1)) (by omega)
  rw [Dsq_src h]
  have hA := ar_pos i hl
  have h1 := ar_ge (i := i) hl
  have hc : ((c.S - (2 * l + 1) : ℕ) : ℝ) = c.S - (2 * l + 1) := by push_cast [Nat.cast_sub h]; ring
  have h' : 2 * (l : ℝ) + 1 ≤ c.S := by exact_mod_cast h
  have hM := (kk_le c.S).2
  have hS := kk_two c.S
  have hK := kk_pos c.S
  have hl' : (l : ℝ) + 1 ≤ mm c.S := by exact_mod_cast hl
  refine le_of_sq_le_sq (?_ : (1 : ℝ) ^ 2 ≤ _) (by positivity)
  rw [mul_pow, one_pow]
  refine h1.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (sq_nonneg _)
  rw [hc]
  push_cast
  have e : ((2 * (i : ℝ) + 1 + 1) * (2 * i + 1 + (2 * l + 1) + (c.S - (2 * l + 1)) + 2) * (2 * l + 1 + 1) * (c.S - (2 * l + 1) + 1)) / 4 =
      ((i : ℝ) + 1) * (kk c.S + i + 1) * ((l + 1) * (2 * (c.S - 2 * l))) := by rw [hS]; ring
  rw [e]
  have h4 : (mm c.S : ℝ) - l ≤ 2 * (c.S - 2 * l) := by linarith
  gcongr

/-- `D² d` from above on the outputs. -/
lemma out_le {X : ℝ} (h : 2 * l ≤ c.S) (hX : kk c.S + i + 1 ≤ (X + 1) * kk c.S) (hX0 : 0 ≤ X) :
    c.Dsq (sit c.S 0 i l) * ar c.S i l ≤ 4 * (X + 1) * Real.pi ^ 2 := by
  have hl : l < mm c.S := by unfold mm; omega
  have h2 := dd_sq_le (2 * i) (2 * l) (c.S - 2 * l)
  rw [Dsq_out h]
  have hc : ((c.S - 2 * l : ℕ) : ℝ) = c.S - 2 * l := by push_cast [Nat.cast_sub h]; ring
  have h' : 2 * (l : ℝ) ≤ c.S := by exact_mod_cast h
  have hM := (kk_le c.S).1
  have hS := kk_two c.S
  have hK := kk_pos c.S
  have hl' : (l : ℝ) + 1 ≤ mm c.S := by exact_mod_cast hl
  have g1 := rs_step_le (kk_pos c.S) i
  have g2 := mt_step_le (mm_pos c.S) hl
  have hr : 0 ≤ (mt (mm c.S) (l + 1) - mt (mm c.S) l) ^ 2 * (((l : ℝ) + 1) * (mm c.S - l)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  rw [hc] at h2
  push_cast at h2
  have h3 : (2 * (i : ℝ) + 1) * (2 * i + 2 * l + (c.S - 2 * l) + 2) * (2 * l + 1) * (c.S - 2 * l + 1) ≤
      (2 * ((i : ℝ) + 1)) * (2 * ((X + 1) * kk c.S)) * (2 * (l + 1)) * (2 * (mm c.S - l)) := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have : (0 : ℝ) ≤ c.S - 2 * l + 1 := by linarith
    have : (0 : ℝ) ≤ 2 * i + 2 * l + (c.S - 2 * l) + 2 := by linarith
    gcongr <;> linarith
  calc _ ≤ (2 * ((i : ℝ) + 1)) * (2 * ((X + 1) * kk c.S)) * (2 * (l + 1)) * (2 * (mm c.S - l)) * ar c.S i l ^ 2 := by
        gcongr; exact h2.trans h3
    _ = 16 * (X + 1) * (((rs (kk c.S) (i + 1) - rs (kk c.S) i) ^ 2 * (kk c.S * (i + 1))) *
          ((mt (mm c.S) (l + 1) - mt (mm c.S) l) ^ 2 * (((l : ℝ) + 1) * (mm c.S - l)))) := by unfold ar; ring
    _ ≤ 16 * (X + 1) * (4 * (Real.pi ^ 4 / 4)) := by gcongr
    _ ≤ (4 * (X + 1) * Real.pi ^ 2) ^ 2 := by
        have : 0 ≤ X * (X + 1) * Real.pi ^ 4 := by positivity
        nlinarith

/-! ### The limits -/

section Limits

variable {β : Type*} {L : Filter β} {S : β → ℕ} (hS : Tendsto S L atTop) {s t : ℝ}
include hS

lemma kk_tendsto : Tendsto (fun p => kk (S p)) L atTop := by
  unfold kk
  exact (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hS)).atTop_div_const two_pos

lemma mm_tendsto : Tendsto (fun p => mm (S p)) L atTop := by
  refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono (fun p => (kk_le (S p)).1) (kk_tendsto hS))

/-- `M / K → 1`. -/
lemma mm_kk : Tendsto (fun p => (mm (S p) : ℝ) / kk (S p)) L (𝓝 1) := by
  have h := (rinv_zero (kk_tendsto hS) (1 / 2)).const_add 1
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun p => ?_) (fun p => ?_)
  · have := kk_pos (S p); dsimp only; rw [le_div_iff₀ this]; linarith [(kk_le (S p)).1]
  · have := kk_pos (S p); dsimp only
    rw [div_le_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne']; linarith [(kk_le (S p)).2]

lemma iy_kk (h0 : 0 < t) (hpi : t < Real.pi) :
    Tendsto (fun p => (iy (mm (S p)) t : ℝ) / kk (S p)) L (𝓝 ((1 - Real.cos t) / 2)) := by
  have h := (iy_ratio (mm_tendsto hS) h0 hpi).mul (mm_kk hS)
  rw [mul_one] at h
  refine h.congr fun p => ?_
  have h1 := kk_pos (S p)
  have h2 : (0 : ℝ) < mm (S p) := h1.trans_le (kk_le (S p)).1
  field_simp

/-- `K² d → 4 / (sinh s sin t)`. -/
lemma ar_limit (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) :
    Tendsto (fun p => kk (S p) ^ 2 * ar (S p) (jx (kk (S p)) s) (iy (mm (S p)) t)) L (𝓝 (4 / (Real.sinh s * Real.sin t))) := by
  have h := ((rs_slope (kk_tendsto hS) hs).mul (mt_slope (mm_tendsto hS) h0 hpi)).div (mm_kk hS) one_ne_zero
  rw [div_one, div_mul_div_comm, show (2 : ℝ) * 2 = 4 by norm_num] at h
  refine h.congr fun p => ?_
  have h1 := kk_pos (S p)
  have h2 : (0 : ℝ) < mm (S p) := h1.trans_le (kk_le (S p)).1
  simp only [Pi.div_apply, ar]
  field_simp

/-- `D² / K² → sinh s sin t` on both colours. -/
lemma dd_lim (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) {ε : ℕ} (hε : ε ≤ 1) :
    Tendsto (fun p => dd (2 * jx (kk (S p)) s + ε) (2 * iy (mm (S p)) t + ε) (S p - (2 * iy (mm (S p)) t + ε)) / kk (S p) ^ 2) L
      (𝓝 (Real.sinh s * Real.sin t)) := by
  have hN : Tendsto (fun p => S p + 1) L atTop := (tendsto_add_atTop_nat 1).comp hS
  have hi := jx_ratio (kk_tendsto hS) hs
  have hl := iy_kk hS h0 hpi
  have hv := inv_zero hN (ε : ℝ)
  have hv1 := inv_zero hN 1
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have e2 : ∀ n : ℕ, (((n + 1 : ℕ)) : ℝ) = 2 * kk n := fun n => by unfold kk; push_cast; ring
  have hlt : ∀ᶠ p in L, 2 * iy (mm (S p)) t + ε ≤ S p := by
    have hc : (1 - Real.cos t) / 2 < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
      rw [Real.cos_pi] at this; linarith
    have h := hl.add ((rinv_zero (kk_tendsto hS) 1))
    rw [add_zero] at h
    filter_upwards [h.eventually_lt_const hc] with p hp
    have h1 := kk_pos (S p)
    rw [← add_div, div_lt_one h1] at hp
    have : 2 * (iy (mm (S p)) t : ℝ) + 1 < S p := by rw [kk_two (S p)]; linarith
    have : 2 * iy (mm (S p)) t + 1 < S p := by exact_mod_cast this
    omega
  have h := dd_limit (L := L) (k := fun p => S p + 1) (r := fun p => 2 * jx (kk (S p)) s + ε)
    (s := fun p => 2 * iy (mm (S p)) t + ε) (t := fun p => S p - (2 * iy (mm (S p)) t + ε))
    (ρ₁ := (Real.cosh s - 1) / 2) (ρ₂ := (Real.cosh s + 1) / 2) (ρ₃ := (1 - Real.cos t) / 2) (ρ₄ := (1 + Real.cos t) / 2)
    (σ := Real.sinh s * Real.sin t / 4) hN (by positivity) ?_ ?_ ?_ ?_ ?_
  · have h' := h.mul_const 4
    rw [div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at h'
    refine h'.congr fun p => ?_
    rw [e2]; have := kk_pos (S p); field_simp; norm_num
  · refine ((hi.add hv).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    rw [e2]; have := kk_pos (S p); push_cast; field_simp
  · refine ((((hi.add hv).add_const 1).sub hv1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hlt] with p hp
    rw [Nat.cast_sub hp, e2]; have := kk_pos (S p); push_cast; rw [kk_two (S p)]; field_simp; ring
  · refine ((hl.add hv).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    rw [e2]; have := kk_pos (S p); push_cast; field_simp
  · refine ((((hl.add hv).const_sub 1).sub hv1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hlt] with p hp
    rw [Nat.cast_sub hp, e2]; have := kk_pos (S p); push_cast; rw [kk_two (S p)]; field_simp; ring
  · rw [div_pow, mul_pow, Real.sinh_sq, Real.sin_sq]; ring

/-- `D² d → 4`. -/
lemma weight_lim (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) {ε : ℕ} (hε : ε ≤ 1) :
    Tendsto (fun p => dd (2 * jx (kk (S p)) s + ε) (2 * iy (mm (S p)) t + ε) (S p - (2 * iy (mm (S p)) t + ε)) *
      ar (S p) (jx (kk (S p)) s) (iy (mm (S p)) t)) L (𝓝 4) := by
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have h := (dd_lim hS hs h0 hpi hε).mul (ar_limit hS hs h0 hpi)
  rw [mul_div_cancel₀ _ (mul_pos hsh hsn).ne'] at h
  refine h.congr fun p => ?_
  have := kk_pos (S p)
  field_simp

end Limits

end HalfStrip.Sampling
