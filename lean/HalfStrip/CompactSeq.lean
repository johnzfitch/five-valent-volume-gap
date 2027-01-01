/-
Compactness of the finite operators in the half-strip, part 7: a sequence of spins of one pattern, and the limits of the indices, of the
diagonal, of the areas and of the links at an interior point. Everything is scaled with the number `M` of the columns.
-/
import HalfStrip.CompactPoint
import SquareRootGrowth.TrialLimits

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- The spins of the sequence. -/
def sq (S : ℕ → ℕ) (o : ℕ → Fin 4 → ℕ) (k : ℕ) : Spins := spn (S k) (o k 0) (o k 1) (o k 2) (o k 3)

lemma sq_S (k : ℕ) : (sq S o k).S = S k := rfl
lemma sq_b (k : ℕ) : (sq S o k).b = pairSum (o k 0) (o k 1) := rfl

/-- The data of the pattern. -/
lemma sq_data (h : Grids m dn lam c S o) (k : ℕ) : Fit (sq S o k) ∧ (sq S o k).n = m ∧ (sq S o k).m = (dn : ℝ) / 2 ∧
    (sq S o k).a = (sq S o k).b - lam / 2 := by
  have hf := h.family k
  refine ⟨fam_fit hf, ?_, ?_, ?_⟩
  · have : |(o k 0 : ℝ) - o k 1| = 2 * m := by exact_mod_cast hf.2.2.1
    change |(o k 0 : ℝ) - o k 1| / 2 = m
    rw [this]; ring
  · have : |(o k 2 : ℝ) - o k 3| = dn := by exact_mod_cast hf.2.2.2.1
    change |(o k 2 : ℝ) - o k 3| / 2 = _
    rw [this]
  · have : (o k 0 : ℝ) + o k 1 - (o k 2 + o k 3) = lam := by exact_mod_cast hf.2.2.2.2
    change ((o k 2 : ℝ) + o k 3) / 2 + 1 = ((o k 0 : ℝ) + o k 1) / 2 + 1 - lam / 2
    linarith

lemma sq_bpos (k : ℕ) : 0 < (sq S o k).b := by
  rw [sq_b]; unfold pairSum; positivity

lemma sq_btop (h : Grids m dn lam c S o) : Tendsto (fun k => (sq S o k).b) atTop atTop := h.large

/-- `K² / a → c²`. -/
lemma kp_sq (h : Grids m dn lam c S o) : Tendsto (fun k => kp (S k) ^ 2 / (sq S o k).b) atTop (𝓝 (c ^ 2)) := by
  refine (h.ratio.pow 2).congr fun k => ?_
  have h1 : 0 < pairSum (o k 0) (o k 1) := sq_bpos (S := S) k
  change (kp (S k) / √(pairSum (o k 0) (o k 1))) ^ 2 = _
  rw [div_pow, Real.sq_sqrt h1.le]; rfl

lemma kp_top (hc : 0 < c) (h : Grids m dn lam c S o) : Tendsto (fun k => kp (S k)) atTop atTop := by
  have h1 : Tendsto (fun k => √(pairSum (o k 0) (o k 1))) atTop atTop := Real.tendsto_sqrt_atTop.comp h.large
  refine (h.ratio.pos_mul_atTop hc h1).congr fun k => ?_
  have h2 : 0 < √(pairSum (o k 0) (o k 1)) := Real.sqrt_pos.2 (sq_bpos (S := S) k)
  change kp (S k) / √(pairSum (o k 0) (o k 1)) * √(pairSum (o k 0) (o k 1)) = _
  field_simp

lemma MM_top (hc : 0 < c) (h : Grids m dn lam c S o) : Tendsto (fun k => MM (S k)) atTop atTop :=
  tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun k => kp_le_MM (S k)) (kp_top hc h))

lemma MM_pos' (S : ℕ) : (0 : ℝ) < MM S := by exact_mod_cast MM_pos S

/-- `K / M → 1`. -/
lemma kp_MM (hc : 0 < c) (h : Grids m dn lam c S o) : Tendsto (fun k => kp (S k) / MM (S k)) atTop (𝓝 1) := by
  have h1 := (Trial.inv_zero (MM_top hc h) (1 / 2)).const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · have := MM_le_kp (S k); have h2 := MM_pos' (S k)
    dsimp only
    rw [show 1 - 1 / 2 / (MM (S k) : ℝ) = (MM (S k) - 1 / 2) / MM (S k) by field_simp]
    gcongr; linarith
  · exact (div_le_one (MM_pos' _)).2 (kp_le_MM _)

lemma S_MM (hc : 0 < c) (h : Grids m dn lam c S o) : Tendsto (fun k => (S k : ℝ) / MM (S k)) atTop (𝓝 2) := by
  have h1 := ((kp_MM hc h).const_mul 2).sub (Trial.inv_zero (MM_top hc h) 1)
  rw [sub_zero, mul_one] at h1
  refine h1.congr fun k => ?_
  have := MM_pos' (S k)
  unfold kp; field_simp; ring

/-- `M² / a → c²`. -/
lemma MM_sq (hc : 0 < c) (h : Grids m dn lam c S o) : Tendsto (fun k => (MM (S k) : ℝ) ^ 2 / (sq S o k).b) atTop (𝓝 (c ^ 2)) := by
  have h1 := (kp_sq h).div ((kp_MM hc h).pow 2) (by norm_num)
  rw [one_pow, div_one] at h1
  refine h1.congr fun k => ?_
  have := MM_pos' (S k); have := kp_pos (S k)
  simp only [Pi.div_apply]; field_simp

section Point
variable (hc : 0 < c) (h : Grids m dn lam c S o)
include hc h

lemma iS_ratio (s : ℝ) : Tendsto (fun k => (iS (S k) s : ℝ) / MM (S k)) atTop (𝓝 ((Real.cosh s - 1) / 2)) := by
  have h1 := (kp_MM hc h).mul_const ((Real.cosh s - 1) / 2)
  rw [one_mul] at h1
  have h2 := h1.sub (Trial.inv_zero (MM_top hc h) 1)
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun k => ?_) fun k => ?_ <;> have h3 := MM_pos' (S k) <;> dsimp only
  · have := iS_lt_add (S k) s
    rw [show kp (S k) / MM (S k) * ((Real.cosh s - 1) / 2) - 1 / (MM (S k) : ℝ) =
      (kp (S k) * (Real.cosh s - 1) / 2 - 1) / MM (S k) by field_simp]
    gcongr; linarith
  · have := iS_le (S k) s
    rw [show kp (S k) / MM (S k) * ((Real.cosh s - 1) / 2) = (kp (S k) * (Real.cosh s - 1) / 2) / MM (S k) by ring]
    gcongr

lemma iT_ratio (t : ℝ) : Tendsto (fun k => (iT (S k) t : ℝ) / MM (S k)) atTop (𝓝 ((1 - Real.cos t) / 2)) := by
  have h1 : Tendsto (fun _ : ℕ => (1 - Real.cos t) / 2) atTop (𝓝 ((1 - Real.cos t) / 2)) := tendsto_const_nhds
  have h2 := h1.sub (Trial.inv_zero (MM_top hc h) 1)
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun k => ?_) fun k => ?_ <;> have h3 := MM_pos' (S k) <;> dsimp only
  · have := iT_lt_add (S k) t
    rw [show (1 - Real.cos t) / 2 - 1 / (MM (S k) : ℝ) = (MM (S k) * (1 - Real.cos t) / 2 - 1) / MM (S k) by field_simp]
    gcongr; linarith
  · have := iT_le (S k) t
    rw [div_le_iff₀ h3]; linarith

/-- `M Δs → 2 / sinh s`. -/
lemma mesh_slope {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => (MM (S k) : ℝ) * (meshS (S k) (iS (S k) s + 1) - meshS (S k) (iS (S k) s))) atTop (𝓝 (2 / Real.sinh s)) := by
  have hsh := Real.sinh_pos_iff.2 hs
  have hr : ∀ d : ℕ, Tendsto (fun k => meshS (S k) (iS (S k) s + d)) atTop (𝓝 s) := by
    intro d
    have h1 : Tendsto (fun k => 1 + 2 * ((iS (S k) s + d : ℕ) : ℝ) / kp (S k)) atTop (𝓝 (Real.cosh s)) := by
      have h2 := ((((iS_ratio hc h s).add (Trial.inv_zero (MM_top hc h) d)).const_mul 2).div (kp_MM hc h) one_ne_zero).const_add 1
      rw [add_zero, div_one, show 1 + 2 * ((Real.cosh s - 1) / 2) = Real.cosh s by ring] at h2
      refine h2.congr fun k => ?_
      have := MM_pos' (S k); have := kp_pos (S k)
      simp only [Pi.div_apply]; push_cast; field_simp
    have h3 : ContinuousAt Real.arcosh (Real.cosh s) :=
      Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds (Real.one_lt_cosh.2 hs.ne'))
    have h4 := h3.tendsto.comp h1
    rw [Real.arcosh_cosh hs.le] at h4
    exact h4
  have hmv : ∀ k, ∃ ξ ∈ Ioo (meshS (S k) (iS (S k) s)) (meshS (S k) (iS (S k) s + 1)),
      Real.sinh ξ = (2 / kp (S k)) / (meshS (S k) (iS (S k) s + 1) - meshS (S k) (iS (S k) s)) := fun k => by
    rw [← mesh_step]
    exact exists_hasDerivAt_eq_slope Real.cosh Real.sinh (mesh_lt _ _) Real.continuous_cosh.continuousOn
      fun x _ => Real.hasDerivAt_cosh x
  choose ξ hξ hξ' using hmv
  have h3 : Tendsto ξ atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hr 0) (hr 1) (fun k => (hξ k).1.le) fun k => (hξ k).2.le
  have h4 := ((tendsto_const_nhds (x := (2 : ℝ))).div ((Real.continuous_sinh.tendsto s).comp h3) hsh.ne').div (kp_MM hc h) one_ne_zero
  rw [div_one] at h4
  refine h4.congr fun k => ?_
  have h5 := kp_pos (S k)
  have h6 := sub_pos.2 (mesh_lt (S k) (iS (S k) s))
  have h7 := MM_pos' (S k)
  simp only [Function.comp, hξ' k, Pi.div_apply]
  field_simp

/-- `M² d → 4 / (sinh s sin t)`. -/
lemma ar_limit {p : ℝ × ℝ} (hp : p ∈ strip) :
    Tendsto (fun k => (MM (S k) : ℝ) ^ 2 * ar (S k) (iS (S k) p.1) (iT (S k) p.2)) atTop
      (𝓝 (4 / (Real.sinh p.1 * Real.sin p.2))) := by
  have h1 := (mesh_slope hc h hp.1).mul (Trial.mt_slope (MM_top hc h) hp.2.1 hp.2.2)
  have e : 2 / Real.sinh p.1 * (2 / Real.sin p.2) = 4 / (Real.sinh p.1 * Real.sin p.2) := by
    rw [div_mul_div_comm]; norm_num
  rw [e] at h1
  refine h1.congr fun k => ?_
  unfold ar; rw [meshT_eq, meshT_eq]; unfold iT; ring

lemma Do_limit {p : ℝ × ℝ} (hp : p ∈ strip) :
    Tendsto (fun k => Do (S k) (iS (S k) p.1) (iT (S k) p.2) / (MM (S k) : ℝ) ^ 2) atTop (𝓝 (Real.sinh p.1 * Real.sin p.2)) := by
  have hi := iS_ratio hc h p.1
  have hl := iT_ratio hc h p.2
  have hS := S_MM hc h
  have hsh := Real.sinh_pos_iff.2 hp.1
  have hsn := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hE : ∀ k, ((S k - 2 * iT (S k) p.2 : ℕ) : ℝ) = S k - 2 * iT (S k) p.2 := by
    intro k
    have := iT_lt (S k) hp.2.1 hp.2.2
    push_cast [show 2 * iT (S k) p.2 ≤ S k by unfold MM at this; omega]; ring
  unfold Do
  refine Trial.dd_limit (ρ₁ := Real.cosh p.1 - 1) (ρ₂ := Real.cosh p.1 + 1) (ρ₃ := 1 + Real.cos p.2) (ρ₄ := 1 - Real.cos p.2)
    (MM_top hc h) (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine ((hi.const_mul 2).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  · refine (((hi.const_mul 2).add hS).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    rw [hE]; push_cast; ring
  · refine ((hS.sub (hl.const_mul 2)).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    rw [hE]; ring
  · refine ((hl.const_mul 2).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  · rw [mul_pow, Real.sinh_sq, Real.sin_sq]; ring

lemma ev_col {p : ℝ × ℝ} (hp : p ∈ strip) (d : ℕ) : ∀ᶠ k in atTop, 2 * iT (S k) p.2 + d ≤ S k := by
  have h1 := (S_MM hc h).sub ((iT_ratio hc h p.2).const_mul 2)
  have h2 : 0 < 2 - 2 * ((1 - Real.cos p.2) / 2) := by
    have : -1 < Real.cos p.2 := by
      rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hp.2.1.le le_rfl hp.2.2
    linarith
  have h3 := h1.sub (Trial.inv_zero (MM_top hc h) d)
  rw [sub_zero] at h3
  filter_upwards [h3.eventually_const_lt h2] with k hk
  have h4 := MM_pos' (S k)
  rw [show (S k : ℝ) / MM (S k) - 2 * ((iT (S k) p.2 : ℝ) / MM (S k)) - (d : ℝ) / MM (S k) =
    (S k - (2 * iT (S k) p.2 + d)) / MM (S k) by ring] at hk
  have h5 := (div_pos_iff_of_pos_right h4).1 hk
  have : (2 : ℝ) * iT (S k) p.2 + d ≤ S k := by linarith
  exact_mod_cast this

lemma Ds_limit {p : ℝ × ℝ} (hp : p ∈ strip) :
    Tendsto (fun k => Ds (S k) (iS (S k) p.1 + 1) (iT (S k) p.2 + 1) / (MM (S k) : ℝ) ^ 2) atTop
      (𝓝 (Real.sinh p.1 * Real.sin p.2)) := by
  have hi := iS_ratio hc h p.1
  have hl := iT_ratio hc h p.2
  have hS := S_MM hc h
  have h1 := Trial.inv_zero (MM_top hc h) 1
  have hsh := Real.sinh_pos_iff.2 hp.1
  have hsn := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hE : ∀ᶠ k in atTop, ((S k + 1 - 2 * (iT (S k) p.2 + 1) : ℕ) : ℝ) = S k - 2 * iT (S k) p.2 - 1 := by
    filter_upwards [ev_col hc h hp 1] with k hk
    push_cast [show 2 * (iT (S k) p.2 + 1) ≤ S k + 1 by omega]; ring
  unfold Ds
  refine Trial.dd_limit (ρ₁ := Real.cosh p.1 - 1) (ρ₂ := Real.cosh p.1 + 1) (ρ₃ := 1 + Real.cos p.2) (ρ₄ := 1 - Real.cos p.2)
    (MM_top hc h) (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine (((hi.const_mul 2).add h1).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    rw [show 2 * (iS (S k) p.1 + 1) - 1 = 2 * iS (S k) p.1 + 1 by omega]
    push_cast; ring
  · refine ((((hi.const_mul 2).add hS).add h1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with k hk
    rw [hk, show 2 * (iS (S k) p.1 + 1) - 1 = 2 * iS (S k) p.1 + 1 by omega,
      show 2 * (iT (S k) p.2 + 1) - 1 = 2 * iT (S k) p.2 + 1 by omega]
    push_cast; ring
  · refine (((hS.sub (hl.const_mul 2)).sub h1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with k hk
    rw [hk]; ring
  · refine (((hl.const_mul 2).add h1).congr fun k => ?_).trans (le_of_eq (by ring_nf))
    rw [show 2 * (iT (S k) p.2 + 1) - 1 = 2 * iT (S k) p.2 + 1 by omega]
    push_cast; ring
  · rw [mul_pow, Real.sinh_sq, Real.sin_sq]; ring

end Point

end HalfStrip
