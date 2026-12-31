/-
"Square-root growth on the half-step family", Section 3: the limits of the links and of the diagonal at an interior
point of the half-strip.
-/
import SquareRootGrowth.GrowthLinks
import SquareRootGrowth.TrialMesh
import SquareRootGrowth.TrialDeriv

namespace SquareRootGrowth.Trial

open Filter Topology UniformGap

section
variable {β : Type*} {L : Filter β}

/-- A link from its square. -/
lemma link_limit {x a : β → ℝ} {E : ℝ} (ha : Tendsto a L atTop) (hx : ∀ᶠ p in L, 0 ≤ x p)
    (h : Tendsto (fun p => (x p ^ 2 - a p ^ 2 / 4) / a p) L (𝓝 E)) : Tendsto (fun p => x p - a p / 2) L (𝓝 E) := by
  have hdev : ∀ᶠ p in L, |x p - a p / 2| ≤ 2 * |(x p ^ 2 - a p ^ 2 / 4) / a p| := by
    filter_upwards [hx, ha.eventually_gt_atTop 0] with p h1 h2
    refine dev_of_sq h1 h2 ?_
    rw [abs_div, abs_of_pos h2]
    exact le_of_eq (by field_simp)
  have h1 : Tendsto (fun p => 2 * |(x p ^ 2 - a p ^ 2 / 4) / a p| * (a p)⁻¹) L (𝓝 0) := by
    have := (h.abs.const_mul 2).mul ha.inv_tendsto_atTop
    simpa using this
  have h2 : Tendsto (fun p => x p / a p - 1 / 2) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hdev, ha.eventually_gt_atTop 0] with p h3 h4
    rw [Real.norm_eq_abs, show x p / a p - 1 / 2 = (x p - a p / 2) * (a p)⁻¹ by field_simp, abs_mul,
      abs_of_pos (inv_pos.2 h4)]
    exact mul_le_mul_of_nonneg_right h3 (inv_pos.2 h4).le
  have h3 : Tendsto (fun p => x p / a p + 1 / 2) L (𝓝 1) := by
    have := h2.add_const 1
    rw [zero_add] at this
    exact this.congr fun p => by ring
  have h4 := h.div h3 one_ne_zero
  rw [div_one] at h4
  refine h4.congr' ?_
  filter_upwards [hx, ha.eventually_gt_atTop 0] with p h5 h6
  have h7 : 0 < x p / a p + 1 / 2 := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff h7.ne']
  field_simp; ring

variable {k a : β → ℕ} {c : ℝ}

/-- The horizontal link. -/
lemma lx_limit (hc : 0 < c) (hk : Tendsto k L atTop) (ha : Tendsto a L atTop)
    (hka : Tendsto (fun p => (k p : ℝ) ^ 2 / a p) L (𝓝 (c ^ 2))) {n : β → ℕ} {ν : ℝ} (hν : 0 < ν)
    (hn : Tendsto (fun p => (n p : ℝ) / k p) L (𝓝 ν)) :
    Tendsto (fun p => (k p : ℝ) ^ 2 / a p * (lx (a p) (n p) - a p / 2)) L
      (𝓝 (-(c ^ 4 * ν ^ 2 / 4) + 1 / (16 * ν ^ 2))) := by
  have haR : Tendsto (fun p => (a p : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp ha
  have hai := haR.inv_tendsto_atTop
  have h1 : Tendsto (fun p => (n p : ℝ) ^ 2 / a p) L (𝓝 (ν ^ 2 * c ^ 2)) := by
    refine ((hn.pow 2).mul hka).congr' ?_
    filter_upwards [hk.eventually_ge_atTop 1] with p hp
    have : (0 : ℝ) < k p := by exact_mod_cast hp
    field_simp
  have hb : 0 < ν ^ 2 * c ^ 2 := by positivity
  have hn1 : ∀ᶠ p in L, 1 ≤ n p := by
    filter_upwards [hn.eventually_const_lt hν] with p hp
    by_contra h0
    have : n p = 0 := by omega
    simp [this] at hp
  have hna : ∀ᶠ p in L, n p ≤ a p := by
    have h2 : Tendsto (fun p => (n p : ℝ) ^ 2 / a p * (a p : ℝ)⁻¹) L (𝓝 0) := by
      have := h1.mul hai; rwa [mul_zero] at this
    filter_upwards [h2.eventually_lt_const one_pos, ha.eventually_ge_atTop 1] with p hp h3
    have h4 : (0 : ℝ) < a p := by exact_mod_cast h3
    have h5 : (n p : ℝ) ^ 2 < (a p : ℝ) ^ 2 := by
      rw [show (n p : ℝ) ^ 2 / a p * (a p : ℝ)⁻¹ = (n p : ℝ) ^ 2 / (a p : ℝ) ^ 2 by field_simp,
        div_lt_one (by positivity)] at hp
      exact hp
    have h6 : (n p : ℝ) < a p := lt_of_pow_lt_pow_left₀ 2 h4.le h5
    exact_mod_cast h6.le
  have h3 : Tendsto (fun p => -((n p : ℝ) ^ 2 / a p) / 4 +
      (1 - (n p : ℝ) ^ 2 / a p * (a p : ℝ)⁻¹) / (4 * (4 * ((n p : ℝ) ^ 2 / a p) - (a p : ℝ)⁻¹))) L
      (𝓝 (-(ν ^ 2 * c ^ 2) / 4 + (1 - ν ^ 2 * c ^ 2 * 0) / (4 * (4 * (ν ^ 2 * c ^ 2) - 0)))) := by
    refine (h1.neg.div_const 4).add (((h1.mul hai).const_sub 1).div (((h1.const_mul 4).sub hai).const_mul 4) ?_)
    simp only [sub_zero]; positivity
  have h4 := link_limit (x := fun p => lx (a p) (n p)) haR (Eventually.of_forall fun p => lx_nonneg _ _)
    (h3.congr' (by
      filter_upwards [hn1, hna, ha.eventually_ge_atTop 1] with p p1 p2 p3
      have q1 : (1 : ℝ) ≤ n p := by exact_mod_cast p1
      have q3 : (0 : ℝ) < a p := by exact_mod_cast p3
      have q4 : (0 : ℝ) < 4 * (n p : ℝ) ^ 2 - 1 := by nlinarith
      have q5 : 4 * ((n p : ℝ) ^ 2 / a p) - (a p : ℝ)⁻¹ = (4 * (n p : ℝ) ^ 2 - 1) / a p := by field_simp
      rw [lx_sq p1 p2, q5]
      field_simp; ring))
  have h5 := hka.mul h4
  convert h5 using 2
  field_simp; ring

/-- The vertical link. -/
lemma ly_limit (hk : Tendsto k L atTop) (ha : Tendsto a L atTop)
    (hka : Tendsto (fun p => (k p : ℝ) ^ 2 / a p) L (𝓝 (c ^ 2))) {n : β → ℝ} {κ : ℝ}
    (hn : Tendsto (fun p => n p / k p) L (𝓝 κ)) :
    Tendsto (fun p => (k p : ℝ) ^ 2 / a p * (ly (a p) (n p) - a p / 2)) L
      (𝓝 (-(c ^ 2 / 4) - c ^ 4 * κ ^ 2 / 4)) := by
  have haR : Tendsto (fun p => (a p : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp ha
  have hai := haR.inv_tendsto_atTop
  have h1 : Tendsto (fun p => n p ^ 2 / a p) L (𝓝 (κ ^ 2 * c ^ 2)) := by
    refine ((hn.pow 2).mul hka).congr' ?_
    filter_upwards [hk.eventually_ge_atTop 1] with p hp
    have : (0 : ℝ) < k p := by exact_mod_cast hp
    field_simp
  have hna : ∀ᶠ p in L, n p ^ 2 ≤ ((a p : ℝ) - 1 / 2) ^ 2 := by
    have h2 : Tendsto (fun p => n p ^ 2 / a p * (a p : ℝ)⁻¹) L (𝓝 0) := by
      have := h1.mul hai; rwa [mul_zero] at this
    filter_upwards [h2.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num), ha.eventually_ge_atTop 1] with p hp h3
    have h4 : (1 : ℝ) ≤ a p := by exact_mod_cast h3
    rw [show n p ^ 2 / a p * (a p : ℝ)⁻¹ = n p ^ 2 / (a p : ℝ) ^ 2 by field_simp,
        div_lt_iff₀ (by positivity)] at hp
    nlinarith
  have h3 : Tendsto (fun p => -(1 : ℝ) / 4 + (a p : ℝ)⁻¹ / 16 - (n p ^ 2 / a p) / 4) L
      (𝓝 (-(1 : ℝ) / 4 + 0 / 16 - (κ ^ 2 * c ^ 2) / 4)) :=
    ((hai.div_const 16).const_add _).sub (h1.div_const 4)
  have h4 := link_limit (x := fun p => ly (a p) (n p)) haR (Eventually.of_forall fun p => ly_nonneg _ _)
    (h3.congr' (by
      filter_upwards [hna, ha.eventually_ge_atTop 1] with p p2 p3
      have q3 : (0 : ℝ) < a p := by exact_mod_cast p3
      rw [ly_sq p2]
      field_simp; ring))
  have h5 := hka.mul h4
  convert h5 using 2
  ring

/-- The diagonal. -/
lemma dd_limit (hk : Tendsto k L atTop) {r s t : β → ℕ} {ρ₁ ρ₂ ρ₃ ρ₄ σ : ℝ} (hσ : 0 ≤ σ)
    (h1 : Tendsto (fun p => (r p : ℝ) / k p) L (𝓝 ρ₁))
    (h2 : Tendsto (fun p => ((r p : ℝ) + s p + t p) / k p) L (𝓝 ρ₂))
    (h3 : Tendsto (fun p => (s p : ℝ) / k p) L (𝓝 ρ₃)) (h4 : Tendsto (fun p => (t p : ℝ) / k p) L (𝓝 ρ₄))
    (e : ρ₁ * ρ₂ * (ρ₃ * ρ₄) = σ ^ 2) :
    Tendsto (fun p => dd (r p) (s p) (t p) / (k p : ℝ) ^ 2) L (𝓝 σ) := by
  have key : ∀ d₁ d₂ : ℝ, Tendsto (fun p => ((r p : ℝ) / k p + d₁ / k p) * (((r p : ℝ) + s p + t p) / k p + d₂ / k p) *
      (((s p : ℝ) / k p + d₁ / k p) * ((t p : ℝ) / k p + d₁ / k p))) L (𝓝 (σ ^ 2)) := by
    intro d₁ d₂
    rw [← e]
    have q : ∀ (d : ℝ) {f : β → ℝ} {l : ℝ}, Tendsto f L (𝓝 l) → Tendsto (fun p => f p + d / k p) L (𝓝 l) :=
      fun d f l hf => by have := hf.add (inv_zero hk d); rwa [add_zero] at this
    exact ((q d₁ h1).mul (q d₂ h2)).mul ((q d₁ h3).mul (q d₁ h4))
  have hsq : Tendsto (fun p => (dd (r p) (s p) (t p) / (k p : ℝ) ^ 2) ^ 2) L (𝓝 (σ ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (key (1 / 2) (3 / 2)) (key 1 2) ?_ ?_ <;>
      filter_upwards [hk.eventually_ge_atTop 1] with p hp <;>
      have hp' : (0 : ℝ) < k p := by exact_mod_cast hp
    · have := dd_sq_ge (r p) (s p) (t p)
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) this
      field_simp
    · have := dd_sq_le (r p) (s p) (t p)
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine this.trans (le_of_eq ?_)
      field_simp
  have := hsq.sqrt
  rw [Real.sqrt_sq hσ] at this
  refine this.congr fun p => Real.sqrt_sq (div_nonneg (dd_pos _ _ _).le (by positivity))

variable (hk : Tendsto k L atTop) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi)
include hk hs h0 hpi

lemma Dc_limit : Tendsto (fun p => Dc (k p) (ix (k p) s) (iy (k p) t) / (k p : ℝ) ^ 2) L
    (𝓝 (Real.sinh s * Real.sin t)) := by
  have hi := ix_ratio hk hs
  have hl := iy_ratio hk h0 hpi
  have h1 := inv_zero hk 1
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hE : ∀ᶠ p in L, (0 : ℝ) < k p ∧ ((2 * k p - 1 - 2 * iy (k p) t : ℕ) : ℝ) = 2 * k p - 1 - 2 * iy (k p) t := by
    filter_upwards [hk.eventually_ge_atTop 1] with p hp
    have := iy_lt hp h0 hpi
    refine ⟨by exact_mod_cast hp, ?_⟩
    rw [Nat.sub_sub]; push_cast [show 1 + 2 * iy (k p) t ≤ 2 * k p by omega]; ring
  refine dd_limit (ρ₁ := Real.cosh s - 1) (ρ₂ := Real.cosh s + 1) (ρ₃ := 1 + Real.cos t) (ρ₄ := 1 - Real.cos t)
    hk (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine ((hi.const_mul 2).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  · refine ((((hi.const_mul 2).add_const 2).sub h1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with p ⟨hp, e⟩
    rw [e]; push_cast; field_simp; ring
  · refine ((((hl.const_mul 2).const_sub 2).sub h1).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with p ⟨hp, e⟩
    rw [e]; field_simp; ring
  · refine ((hl.const_mul 2).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  · rw [mul_pow, Real.sinh_sq, Real.sin_sq]; ring

lemma Dn_limit : Tendsto (fun p => Dn (k p) (ix (k p) s + 1) (iy (k p) t + 1) / (k p : ℝ) ^ 2) L
    (𝓝 (Real.sinh s * Real.sin t)) := by
  have hi := ix_ratio hk hs
  have hl := iy_ratio hk h0 hpi
  have h1 := inv_zero hk 1
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hE : ∀ᶠ p in L, (0 : ℝ) < k p ∧ ((2 * k p - 2 * (iy (k p) t + 1) : ℕ) : ℝ) = 2 * k p - 2 * iy (k p) t - 2 := by
    filter_upwards [hk.eventually_ge_atTop 1] with p hp
    have := iy_lt hp h0 hpi
    refine ⟨by exact_mod_cast hp, ?_⟩
    push_cast [show 2 * (iy (k p) t + 1) ≤ 2 * k p by omega]; ring
  refine dd_limit (ρ₁ := Real.cosh s - 1) (ρ₂ := Real.cosh s + 1) (ρ₃ := 1 + Real.cos t) (ρ₄ := 1 - Real.cos t)
    hk (by positivity) ?_ ?_ ?_ ?_ ?_
  · refine (((hi.const_mul 2).add h1).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    rw [show 2 * (ix (k p) s + 1) - 1 = 2 * ix (k p) s + 1 by omega]
    push_cast; ring
  · refine (((hi.const_mul 2).add_const 2).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with p ⟨hp, e⟩
    rw [e, show 2 * (ix (k p) s + 1) - 1 = 2 * ix (k p) s + 1 by omega,
      show 2 * (iy (k p) t + 1) - 1 = 2 * iy (k p) t + 1 by omega]
    push_cast; field_simp; ring
  · refine ((((hl.const_mul 2).const_sub 2).sub (h1.const_mul 2)).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [hE] with p ⟨hp, e⟩
    rw [e]; field_simp
  · refine (((hl.const_mul 2).add h1).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    rw [show 2 * (iy (k p) t + 1) - 1 = 2 * iy (k p) t + 1 by omega]
    push_cast; ring
  · rw [mul_pow, Real.sinh_sq, Real.sin_sq]; ring

end

end SquareRootGrowth.Trial
