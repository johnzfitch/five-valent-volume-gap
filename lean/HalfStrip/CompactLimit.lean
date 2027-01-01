/-
Compactness of the finite operators in the half-strip, part 8: the errors of the links give the potential, and the pointwise limits
of the two multipliers.
-/
import HalfStrip.CompactSeq

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam Filter Topology

/-- The limit of a link, for a general end and a general lowest label. -/
lemma link_lim {b t : ℕ → ℝ} {M : ℕ → ℕ} {n ν c : ℝ} (hM : Tendsto M atTop atTop) (hb : Tendsto b atTop atTop)
    (hc : 0 < c) (hr : Tendsto (fun k => (M k : ℝ) ^ 2 / b k) atTop (𝓝 (c ^ 2))) (hν : 0 < ν)
    (ht : Tendsto (fun k => t k / M k) atTop (𝓝 ν)) :
    Tendsto (fun k => √(linkSq (b k) n (t k)) - b k / 2) atTop
      (𝓝 (-(ν ^ 2 * c ^ 2) / 4 + (1 / 4 - n ^ 2) / (4 * (ν ^ 2 * c ^ 2)))) := by
  have hMr : Tendsto (fun k => (M k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hbi := hb.inv_tendsto_atTop
  have h1 : Tendsto (fun k => t k ^ 2 / b k) atTop (𝓝 (ν ^ 2 * c ^ 2)) := by
    refine ((ht.pow 2).mul hr).congr' ?_
    filter_upwards [hM.eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < M k := by exact_mod_cast hk
    field_simp
  have htop : Tendsto t atTop atTop := by
    refine (ht.pos_mul_atTop hν hMr).congr' ?_
    filter_upwards [hM.eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < M k := by exact_mod_cast hk
    field_simp
  have hp : 0 < ν ^ 2 * c ^ 2 := by positivity
  have hcap : ∀ᶠ k in atTop, t k ^ 2 ≤ b k ^ 2 := by
    have h2 := h1.mul hbi
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_lt_const one_pos, hb.eventually_gt_atTop 0] with k hk h3
    simp only [Pi.inv_apply] at hk
    rw [show t k ^ 2 / b k * (b k)⁻¹ = t k ^ 2 / b k ^ 2 by field_simp, div_lt_one (by positivity)] at hk
    exact hk.le
  refine Trial.link_limit hb (Eventually.of_forall fun k => Real.sqrt_nonneg _) ?_
  have h3 : Tendsto (fun k => -(t k ^ 2 / b k) / 4 + (1 - t k ^ 2 / b k * (b k)⁻¹) * (1 / 4 - n ^ 2) / (4 * (t k ^ 2 / b k) - (b k)⁻¹))
      atTop (𝓝 (-(ν ^ 2 * c ^ 2) / 4 + (1 - ν ^ 2 * c ^ 2 * 0) * (1 / 4 - n ^ 2) / (4 * (ν ^ 2 * c ^ 2) - 0))) :=
    (h1.neg.div_const 4).add ((((h1.mul hbi).const_sub 1).mul_const _).div ((h1.const_mul 4).sub hbi) (by simp only [sub_zero]; positivity))
  rw [mul_zero, sub_zero, sub_zero, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hcap, hb.eventually_gt_atTop 0, htop.eventually_ge_atTop (|n| + 1)] with k h4 h5 h6
  have hn := abs_nonneg n
  have q1 : (0 : ℝ) < 4 * t k ^ 2 - 1 := by nlinarith
  have q2 : n ^ 2 ≤ t k ^ 2 := by rw [← sq_abs n]; exact pow_le_pow_left₀ hn (by linarith) 2
  have q3 : 0 ≤ linkSq (b k) n (t k) := div_nonneg (mul_nonneg (by linarith) (by linarith)) q1.le
  have q5 : 4 * (t k ^ 2 / b k) - (b k)⁻¹ = (4 * t k ^ 2 - 1) / b k := by field_simp
  rw [Real.sq_sqrt q3, q5]
  unfold linkSq
  obtain ⟨w, hw⟩ : ∃ w, w = 4 * t k ^ 2 - 1 := ⟨_, rfl⟩
  have e : t k ^ 2 = (w + 1) / 4 := by linarith
  rw [← hw] at q1 ⊢
  rw [e]
  field_simp; ring

section
variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ} (hc : 0 < c) (h : Grids m dn lam c S o)
include hc h

/-- The link of the first pair. -/
lemma dX_lim {t : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν) (ht : Tendsto (fun k => t k / MM (S k)) atTop (𝓝 ν)) :
    Tendsto (fun k => (MM (S k) : ℝ) ^ 2 * dX (sq S o k) (t k)) atTop
      (𝓝 (c ^ 2 * (2 * (-(ν ^ 2 * c ^ 2) / 4 + (1 / 4 - (m : ℝ) ^ 2) / (4 * (ν ^ 2 * c ^ 2)))))) := by
  have h1 := (MM_sq hc h).mul ((link_lim (n := m) (MM_top hc h) (sq_btop h) hc (MM_sq hc h) hν ht).const_mul 2)
  refine h1.congr fun k => ?_
  unfold dX xk
  rw [(sq_data h k).2.1]; ring

/-- The link of the second pair. -/
lemma dY_lim {t : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν) (ht : Tendsto (fun k => t k / MM (S k)) atTop (𝓝 ν)) :
    Tendsto (fun k => (MM (S k) : ℝ) ^ 2 * dY (sq S o k) (t k)) atTop
      (𝓝 (c ^ 2 * (2 * (-(ν ^ 2 * c ^ 2) / 4 + (1 / 4 - ((dn : ℝ) / 2) ^ 2) / (4 * (ν ^ 2 * c ^ 2))) - lam / 2))) := by
  have ha : Tendsto (fun k => (sq S o k).b - (lam : ℝ) / 2) atTop atTop := by
    simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ (sq_btop h)
  have hr : Tendsto (fun k => (MM (S k) : ℝ) ^ 2 / ((sq S o k).b - (lam : ℝ) / 2)) atTop (𝓝 (c ^ 2)) := by
    have h1 := ((sq_btop h).inv_tendsto_atTop.mul_const ((lam : ℝ) / 2)).const_sub 1
    rw [zero_mul, sub_zero] at h1
    have h2 := (MM_sq hc h).div h1 one_ne_zero
    rw [div_one] at h2
    refine h2.congr fun k => ?_
    have := sq_bpos (S := S) (o := o) k
    simp only [Pi.div_apply, Pi.inv_apply]
    rw [show 1 - (sq S o k).b⁻¹ * ((lam : ℝ) / 2) = ((sq S o k).b - (lam : ℝ) / 2) / (sq S o k).b by field_simp, div_div_div_cancel_right₀ this.ne']
  have h1 := (MM_sq hc h).mul (((link_lim (n := (dn : ℝ) / 2) (MM_top hc h) ha hc hr hν ht).const_mul 2).sub_const ((lam : ℝ) / 2))
  refine h1.congr fun k => ?_
  unfold dY yl
  rw [(sq_data h k).2.2.1, (sq_data h k).2.2.2]; ring

/-- Two scaled indices with different limits are ordered in the end. -/
lemma ev_lt {f g : ℕ → ℕ} {u v : ℝ} (hf : Tendsto (fun k => (f k : ℝ) / MM (S k)) atTop (𝓝 u))
    (hg : Tendsto (fun k => (g k : ℝ) / MM (S k)) atTop (𝓝 v)) (huv : u < v) (d : ℕ) : ∀ᶠ k in atTop, f k + d < g k := by
  have h1 := hf.add (Trial.inv_zero (MM_top hc h) d)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt hg huv] with k hk
  have h2 := MM_pos' (S k)
  rw [← add_div, div_lt_div_iff_of_pos_right h2] at hk
  exact_mod_cast hk

/-- The errors of the links at an interior point of the rectangle. -/
lemma vv_lim {p : ℝ × ℝ} (hp : p ∈ strip) {I N : ℕ → ℕ} {i₀ n₀ : ℝ} (hI : Tendsto (fun k => (I k : ℝ) / MM (S k)) atTop (𝓝 i₀))
    (hN : Tendsto (fun k => (N k : ℝ) / MM (S k)) atTop (𝓝 n₀)) (h1 : (Real.cosh p.1 - 1) / 2 < i₀) (h2 : (1 - Real.cos p.2) / 2 < n₀) :
    Tendsto (fun k => (MM (S k) : ℝ) ^ 2 * vv (sq S o k) (I k) (N k) (iS (S k) p.1) (iT (S k) p.2)) atTop
      (𝓝 (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2) + (1 - 4 * (m : ℝ) ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2 +
        (4 * ((dn : ℝ) / 2) ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2)) := by
  obtain ⟨q1, q2⟩ := corner_pos hp
  have hi := iS_ratio hc h p.1
  have hl := iT_ratio hc h p.2
  have hS := (S_MM hc h).div_const 2
  have z := fun d => Trial.inv_zero (MM_top hc h) d
  have a1 : ∀ d : ℝ, Tendsto (fun k => ((iS (S k) p.1 : ℝ) + iT (S k) p.2 + d) / MM (S k)) atTop
      (𝓝 ((Real.cosh p.1 - Real.cos p.2) / 2)) := fun d =>
    (((hi.add hl).add (z d)).congr fun k => by ring).trans (le_of_eq (by ring_nf))
  have a2 : ∀ d : ℝ, Tendsto (fun k => ((S k : ℝ) / 2 + iS (S k) p.1 - iT (S k) p.2 + d) / MM (S k)) atTop
      (𝓝 ((Real.cosh p.1 + Real.cos p.2) / 2)) := fun d =>
    ((((hS.add hi).sub hl).add (z d)).congr fun k => by ring).trans (le_of_eq (by ring_nf))
  have x1 := dX_lim hc h (by linarith) (a1 1)
  have x2 := dX_lim hc h (by linarith) (a1 2)
  have y1 := dY_lim hc h (by linarith) (a2 1)
  have y2 := dY_lim hc h (by linarith) (a2 0)
  have key := ((x1.add x2).sub y1).sub y2
  refine Tendsto.congr' ?_ (key.trans (le_of_eq ?_))
  · filter_upwards [ev_lt hc h hi hI h1 1, ev_lt hc h hl hN h2 1] with k g1 g2
    unfold vv
    rw [ite_eq_left ⟨g1, g2⟩, ite_eq_left g1, ite_eq_left g2, sq_S, add_zero]; ring
  · congr 1
    generalize Real.cosh p.1 = X at *
    generalize Real.cos p.2 = Y at *
    field_simp; ring

/-- In the end an interior point lies in a cell of a source. -/
lemma ev_nds {p : ℝ × ℝ} (hp : p ∈ strip) : ∀ᶠ k in atTop, (iS (S k) p.1 + 1, iT (S k) p.2 + 1) ∈ nds (sq S o k) := by
  obtain ⟨q1, q2⟩ := corner_pos hp
  have hi := iS_ratio hc h p.1
  have hl := iT_ratio hc h p.2
  have hS := S_MM hc h
  have hMr : Tendsto (fun k => (MM (S k) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (MM_top hc h)
  have up : ∀ {f : ℕ → ℝ} {l : ℝ}, 0 < l → Tendsto (fun k => f k / MM (S k)) atTop (𝓝 l) → Tendsto f atTop atTop ∧
      Tendsto (fun k => (sq S o k).b - f k) atTop atTop := by
    intro f l h0 hf
    have h1 : Tendsto f atTop atTop := (hf.pos_mul_atTop h0 hMr).congr fun k => by have := MM_pos' (S k); field_simp
    refine ⟨h1, ?_⟩
    have h2 : Tendsto (fun k => (MM (S k) : ℝ) / (sq S o k).b) atTop (𝓝 0) := by
      have := (MM_sq hc h).mul hMr.inv_tendsto_atTop
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      have := MM_pos' (S k); simp only [Pi.inv_apply]; field_simp
    have h3 := (hf.mul h2).const_sub 1
    rw [mul_zero, sub_zero] at h3
    refine (h3.pos_mul_atTop one_pos (sq_btop h)).congr fun k => ?_
    have := MM_pos' (S k); have := sq_bpos (S := S) (o := o) k
    field_simp
  have a1 : Tendsto (fun k => (2 * (iS (S k) p.1 : ℝ) + 2 * iT (S k) p.2) / MM (S k)) atTop
      (𝓝 (Real.cosh p.1 - Real.cos p.2)) := (((hi.add hl).const_mul 2).congr fun k => by ring).trans (le_of_eq (by ring_nf))
  have a2 : Tendsto (fun k => ((S k : ℝ) + 2 * iS (S k) p.1 - 2 * iT (S k) p.2) / MM (S k)) atTop
      (𝓝 (Real.cosh p.1 + Real.cos p.2)) :=
    (((hS.add (hi.const_mul 2)).sub (hl.const_mul 2)).congr fun k => by ring).trans (le_of_eq (by ring_nf))
  obtain ⟨u1, u2⟩ := up q1 a1
  obtain ⟨u3, u4⟩ := up q2 a2
  filter_upwards [ev_col hc h hp 1, u1.eventually_ge_atTop (2 * (m : ℝ)), u2.eventually_ge_atTop 2, u3.eventually_ge_atTop (dn : ℝ),
    u4.eventually_ge_atTop ((lam : ℝ) / 2), (sq_btop h).eventually_ge_atTop (|(lam : ℝ)| + 4)] with k e1 e2 e3 e4 e5 e6
  obtain ⟨d1, d2, d3, d4⟩ := sq_data h k
  have g1 : |((sq S o k).a₄ : ℝ) - (sq S o k).a₅| = 2 * m := by unfold Spins.n at d2; linarith
  have g2 : |((sq S o k).a₂ : ℝ) - (sq S o k).a₃| = dn := by unfold Spins.m at d3; linarith
  have g1' := abs_le.1 g1.le
  have g2' := abs_le.1 g2.le
  have hb : (sq S o k).b = (((sq S o k).a₄ : ℝ) + (sq S o k).a₅) / 2 + 1 := rfl
  have ha : (sq S o k).a = (((sq S o k).a₂ : ℝ) + (sq S o k).a₃) / 2 + 1 := rfl
  have hl' := abs_le.1 (le_refl |(lam : ℝ)|)
  rw [mem_nds d1, sq_S]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((sq S o k).a₂ : ℝ) - (sq S o k).a₃ ≤ S k + 2 * (iS (S k) p.1 + 1) - 2 * (iT (S k) p.2 + 1) := by linarith
    exact_mod_cast this
  · have : ((sq S o k).a₃ : ℝ) - (sq S o k).a₂ ≤ S k + 2 * (iS (S k) p.1 + 1) - 2 * (iT (S k) p.2 + 1) := by linarith
    exact_mod_cast this
  · have : (S k : ℝ) + 2 * (iS (S k) p.1 + 1) - 2 * (iT (S k) p.2 + 1) ≤ (sq S o k).a₂ + (sq S o k).a₃ := by linarith
    exact_mod_cast this
  · have : ((sq S o k).a₄ : ℝ) - (sq S o k).a₅ ≤ 2 * (iS (S k) p.1 + 1) + 2 * (iT (S k) p.2 + 1) - 2 := by linarith
    exact_mod_cast this
  · have : ((sq S o k).a₅ : ℝ) - (sq S o k).a₄ ≤ 2 * (iS (S k) p.1 + 1) + 2 * (iT (S k) p.2 + 1) - 2 := by linarith
    exact_mod_cast this
  · have : (2 : ℝ) * (iS (S k) p.1 + 1) + 2 * (iT (S k) p.2 + 1) - 2 ≤ (sq S o k).a₄ + (sq S o k).a₅ := by linarith
    exact_mod_cast this

/-- The multiplier of the input tends to the potential in the rectangle. -/
theorem ps_lim {p : ℝ × ℝ} (hp : p ∈ strip) {I N : ℕ → ℕ} {i₀ n₀ : ℝ} (hI : Tendsto (fun k => (I k : ℝ) / MM (S k)) atTop (𝓝 i₀))
    (hN : Tendsto (fun k => (N k : ℝ) / MM (S k)) atTop (𝓝 n₀)) (h1 : (Real.cosh p.1 - 1) / 2 < i₀) (h2 : (1 - Real.cos p.2) / 2 < n₀) :
    Tendsto (fun k => ps (sq S o k) (I k) (N k) (iS (S k) p.1) (iT (S k) p.2)) atTop (𝓝 (potential m (dn / 2) lam c p)) := by
  have hsh := Real.sinh_pos_iff.2 hp.1
  have hsn := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have k1 := (((Ds_limit hc h hp).div (ar_limit hc h hp) (by positivity)).sqrt).mul (vv_lim hc h hp hI hN h1 h2)
  have e : √(Real.sinh p.1 * Real.sin p.2 / (4 / (Real.sinh p.1 * Real.sin p.2))) = Real.sinh p.1 * Real.sin p.2 / 2 := by
    rw [show Real.sinh p.1 * Real.sin p.2 / (4 / (Real.sinh p.1 * Real.sin p.2)) = (Real.sinh p.1 * Real.sin p.2 / 2) ^ 2 by
      field_simp; norm_num, Real.sqrt_sq (by positivity)]
  rw [e] at k1
  refine Tendsto.congr' ?_ k1
  filter_upwards [ev_nds hc h hp, ev_lt hc h (iS_ratio hc h p.1) hI h1 0, ev_lt hc h (iT_ratio hc h p.2) hN h2 0] with k g1 g2 g3
  have hM := MM_pos' (S k)
  have ha := ar_pos (S k) (iS (S k) p.1) (iT_lt (S k) hp.2.1 hp.2.2)
  have hD := Ds_pos (S k) (iS (S k) p.1 + 1) (iT (S k) p.2 + 1)
  unfold ps
  rw [ite_eq_left ⟨g1, g2, g3⟩, sq_S]
  simp only [Pi.div_apply]
  rw [show ∀ D a M : ℝ, D / M ^ 2 / (M ^ 2 * a) = D / a / (M ^ 2) ^ 2 from fun D a M => by rw [div_div, div_div]; ring_nf,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- The multiplier of the output tends to one in the rectangle. -/
theorem ph_lim {p : ℝ × ℝ} (hp : p ∈ strip) {I N : ℕ → ℕ} {i₀ n₀ : ℝ} (hI : Tendsto (fun k => (I k : ℝ) / MM (S k)) atTop (𝓝 i₀))
    (hN : Tendsto (fun k => (N k : ℝ) / MM (S k)) atTop (𝓝 n₀)) (h1 : (Real.cosh p.1 - 1) / 2 < i₀) (h2 : (1 - Real.cos p.2) / 2 < n₀) :
    Tendsto (fun k => ph (S k) (I k) (N k) (iS (S k) p.1) (iT (S k) p.2)) atTop (𝓝 1) := by
  have hsh := Real.sinh_pos_iff.2 hp.1
  have hsn := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have k1 := (tendsto_const_nhds (x := (2 : ℝ))).div (((Do_limit hc h hp).mul (ar_limit hc h hp)).sqrt) (by positivity)
  have e : √(Real.sinh p.1 * Real.sin p.2 * (4 / (Real.sinh p.1 * Real.sin p.2))) = 2 := by
    rw [show Real.sinh p.1 * Real.sin p.2 * (4 / (Real.sinh p.1 * Real.sin p.2)) = 2 ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e, div_self two_ne_zero] at k1
  refine Tendsto.congr' ?_ k1
  filter_upwards [ev_lt hc h (iS_ratio hc h p.1) hI h1 0, ev_lt hc h (iT_ratio hc h p.2) hN h2 0] with k g2 g3
  have hM := MM_pos' (S k)
  unfold ph
  rw [ite_eq_left ⟨g2, g3⟩]
  simp only [Pi.div_apply]
  congr 2; field_simp

/-- The factor between the input and the array tends to two. -/
theorem in_lim {p : ℝ × ℝ} (hp : p ∈ strip) :
    Tendsto (fun k => √(Ds (S k) (iS (S k) p.1 + 1) (iT (S k) p.2 + 1) * ar (S k) (iS (S k) p.1) (iT (S k) p.2))) atTop (𝓝 2) := by
  have hsh := Real.sinh_pos_iff.2 hp.1
  have hsn := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have k1 := ((Ds_limit hc h hp).mul (ar_limit hc h hp)).sqrt
  have e : √(Real.sinh p.1 * Real.sin p.2 * (4 / (Real.sinh p.1 * Real.sin p.2))) = 2 := by
    rw [show Real.sinh p.1 * Real.sin p.2 * (4 / (Real.sinh p.1 * Real.sin p.2)) = 2 ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [e] at k1
  refine k1.congr fun k => ?_
  have hM := MM_pos' (S k)
  congr 1; field_simp

end

end HalfStrip
