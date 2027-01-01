/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the exact pairs of one end from two solutions of the ordinary equation: `K = Im (f ḡ)`, its odd
and even parts, and their derivatives in `t`.
-/
import LevelCrossing.ThirdMode
import PhaseRule.LinearTest

namespace LevelCrossing.ThirdKey

open Complex Filter Topology Set ComplexConjugate HalfStrip PhaseRule PhaseRule.LinearTest ThirdMode

variable {q f g : ℂ → ℂ} {U : ℝ × ℝ → ℝ} {σ : ℝ}

/-- The derivative of `K` in the imaginary direction. -/
noncomputable def ky (f g : ℂ → ℂ) (w : ℂ) : ℝ := (deriv f w * conj (g w) - f w * conj (deriv g w)).re

theorem kk_up (hf : Sol Om q f) (hg : Sol Om q g) {u : ℝ → ℂ} {x ε : ℝ} (hu : HasDerivAt u (ε * I) x) (hx : u x ∈ Om) :
    HasDerivAt (fun x => kk f g (u x)) (ε * ky f g (u x)) x := by
  refine (im_ray (hf.ray hu hx).1 (hg.ray hu hx).1).congr_deriv ?_
  simp only [ky, map_mul, conj_ofReal, conj_I]
  simp only [add_im, sub_re, mul_im, mul_re, conj_re, conj_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

theorem contOn_ky (hf : Sol Om q f) (hg : Sol Om q g) : ContinuousOn (ky f g) Om := by
  have h1 := (hf.1.deriv isOpen_Om).continuousOn
  have h2 := (hg.1.deriv isOpen_Om).continuousOn
  exact continuous_re.comp_continuousOn ((h1.mul (continuous_conj.comp_continuousOn hg.1.continuousOn)).sub
    (hf.1.continuousOn.mul (continuous_conj.comp_continuousOn h2)))

/-- **The pair of `K`.** -/
theorem mode_of_kk (hf : Sol Om q f) (hg : Sol Om q g) (v1 : ∀ p ∈ Dm, (q (up p)).im = U p / 4 + σ / 4) (v2 : ∀ p ∈ Dm, (q (dn p)).im = -U p / 4 + σ / 4)
    (hfree : ∀ s : ℝ, 0 < s → kk f g (up (s, Real.pi)) = -kk f g (dn (s, Real.pi))) (a : ℝ) :
    Mode U σ (fun p => a * od (kk f g) p) (fun p => a * ev (kk f g) p) (fun p => a * od (kx f g) p) (fun p => a * ev (kx f g) p)
      (fun p => a * ((-ky f g (dn p) - ky f g (up p)) / 2)) (fun p => a * ((ky f g (up p) - ky f g (dn p)) / 2)) := by
  have hmem : ∀ p ∈ Dm, up p ∈ Om ∧ dn p ∈ Om := fun p hp => up_dn_mem hp.1 hp.2.1 hp.2.2
  have hK := contOn_kk hf hg
  have hKx := contOn_kx hf hg
  have hKy := contOn_ky hf hg
  have cU : ∀ {A : ℂ → ℝ}, ContinuousOn A Om → ContinuousOn (fun p => A (up p)) Dm := fun h => h.comp cont_up.continuousOn fun p hp => (hmem p hp).1
  have cD : ∀ {A : ℂ → ℝ}, ContinuousOn A Om → ContinuousOn (fun p => A (dn p)) Dm := fun h => h.comp cont_dn.continuousOn fun p hp => (hmem p hp).2
  have a1 : ∀ p : ℝ × ℝ, HasDerivAt (fun s : ℝ => up (s, p.2)) 1 p.1 := fun p => ray_re (p.2 * I) p.1
  have a2 : ∀ p : ℝ × ℝ, HasDerivAt (fun s : ℝ => dn (s, p.2)) 1 p.1 := fun p => by
    simpa only [dn, sub_eq_add_neg] using ray_re (-(p.2 * I)) p.1
  have b1 : ∀ p : ℝ × ℝ, HasDerivAt (fun t : ℝ => up (p.1, t)) ((1 : ℝ) * I) p.2 := fun p => by simpa [up] using ray_im p.1 I p.2
  have b2 : ∀ p : ℝ × ℝ, HasDerivAt (fun t : ℝ => dn (p.1, t)) ((-1 : ℝ) * I) p.2 := fun p => by
    have := ray_im p.1 (-I) p.2
    simpa [dn, sub_eq_add_neg] using this
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((kk_ray hf hg (a2 p) (hmem p hp).2).sub (kk_ray hf hg (a1 p) (hmem p hp).1)).div_const 2).const_mul a
  · exact (((kk_ray hf hg (a1 p) (hmem p hp).1).add (kk_ray hf hg (a2 p) (hmem p hp).2)).div_const 2).const_mul a
  · refine ((((kx_ray hf hg (b2 p) (hmem p hp).2).sub (kx_ray hf hg (b1 p) (hmem p hp).1)).div_const 2).const_mul a).congr_deriv ?_
    simp only [Prod.mk.eta, v1 p hp, v2 p hp, od, ev]; ring
  · refine ((((kx_ray hf hg (b1 p) (hmem p hp).1).add (kx_ray hf hg (b2 p) (hmem p hp).2)).div_const 2).const_mul a).congr_deriv ?_
    simp only [Prod.mk.eta, v1 p hp, v2 p hp, od, ev]; ring
  · refine ((((kk_up hf hg (b2 p) (hmem p hp).2).sub (kk_up hf hg (b1 p) (hmem p hp).1)).div_const 2).const_mul a).congr_deriv ?_
    simp only [Prod.mk.eta]; ring
  · refine ((((kk_up hf hg (b1 p) (hmem p hp).1).add (kk_up hf hg (b2 p) (hmem p hp).2)).div_const 2).const_mul a).congr_deriv ?_
    simp only [Prod.mk.eta]; ring
  · exact (((cD hK).sub (cU hK)).div_const 2).const_mul _
  · exact (((cU hK).add (cD hK)).div_const 2).const_mul _
  · exact (((cD hKx).sub (cU hKx)).div_const 2).const_mul _
  · exact (((cU hKx).add (cD hKx)).div_const 2).const_mul _
  · exact (((cD hKy).neg.sub (cU hKy)).div_const 2).const_mul _
  · exact (((cU hKy).sub (cD hKy)).div_const 2).const_mul _
  · intro s hs
    simp [od, up, dn]
  · intro s hs
    simp only [ev]
    rw [hfree s hs]; ring

/-- **The conditions on the end `s = 0`.** The proof is that of `PhaseRule/LinearTestData.lean`. -/
theorem left_of_kk (hz : ∀ w ∉ Om, f w = 0) (turn : ∀ w ∈ Lo, kk f g (-w) = kk f g w)
    (b0 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → |kk f g w| ≤ C * ‖w‖ ^ (1 / 2 : ℝ))
    (b1 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → (w.im ≤ 0 → |kk f g (w + Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) ∧
      (0 ≤ w.im → |kk f g (w - Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ))) : LeftEnd (od (kk f g)) (ev (kk f g)) := by
  have hpi := Real.pi_pos
  have hmem : ∀ p ∈ Dm, up p ∈ Om ∧ dn p ∈ Om := fun p hp => up_dn_mem hp.1 hp.2.1 hp.2.2
  have hz' : ∀ w ∉ Om, kk f g w = 0 := fun w hw => by simp [kk, hz w hw]
  have hpm : ((Real.pi : ℂ) * I) ∉ Om ∧ (-(Real.pi * I) : ℂ) ∉ Om := by
    constructor <;> rintro (h | h | h)
    · simp [Rp] at h
    · have := h.2; simp at this
    · have := h.2; simp at this; linarith
    · simp [Rp] at h
    · have := h.1; simp at this; linarith
    · have := h.1; simp at this
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h0
    · simp [od, up, dn]
    rcases ht.2.eq_or_lt with rfl | h1
    · have e1 : up (0, Real.pi) = Real.pi * I := by simp [up]
      have e2 : dn (0, Real.pi) = -(Real.pi * I) := by simp [dn]
      rw [od, e1, e2, hz' _ hpm.1, hz' _ hpm.2]; simp
    · have h2 : dn (0, t) ∈ Lo := by simp only [Lo, dn, mem_ofPred_eq]; simp; exact ⟨h1, h0⟩
      have h3 := turn _ h2
      rw [show -dn (0, t) = up (0, t) by simp [up, dn]] at h3
      rw [od, h3, sub_self, zero_div]
  · obtain ⟨C, δ, hC, hδ, h0⟩ := b0
    obtain ⟨C', δ', hC', hδ', h1⟩ := b1
    have key : ∀ {D d : ℝ} {w : ℂ} {x : ℝ}, 0 ≤ D → D ≤ C + C' → 0 ≤ d → ‖w‖ ≤ 2 * d → x ≤ D * ‖w‖ ^ (1 / 2 : ℝ) → x ≤ 2 * (C + C') * d ^ (1 / 2 : ℝ) := by
      intro D d w x hD hDC hd hw hx
      have h2 : ‖w‖ ^ (1 / 2 : ℝ) ≤ 2 * d ^ (1 / 2 : ℝ) := by
        refine (Real.rpow_le_rpow (norm_nonneg w) hw (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) hd]
        have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        gcongr
      calc x ≤ D * ‖w‖ ^ (1 / 2 : ℝ) := hx
        _ ≤ (C + C') * (2 * d ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    refine ⟨2 * (C + C'), min 1 (min (δ / 2) (δ' / 2)), by positivity, by positivity, min_le_left _ _, fun p hp => ?_⟩
    obtain ⟨s, t⟩ := p
    have hs : (0 : ℝ) ≤ s := hp.1.1
    have ht : t ∈ Icc 0 Real.pi := hp.1.2
    constructor
    · intro hr
      have hr2 : 2 * dist ((s, t) : ℝ × ℝ) (0, 0) ≤ δ := by
        have := hr.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
      have n1 : ‖up (s, t)‖ ≤ 2 * dist ((s, t) : ℝ × ℝ) (0, 0) := norm_le_two_dist s t 0 (by simp [up]) (by simp [up])
      have n2 : ‖dn (s, t)‖ ≤ 2 * dist ((s, t) : ℝ × ℝ) (0, 0) := norm_le_two_dist s t 0 (by simp [dn]) (by simp [dn])
      have ne1 : up (s, t) ≠ 0 := slitPlane_ne_zero (slit_of_Om (hmem _ hp).1)
      have ne2 : dn (s, t) ≠ 0 := slitPlane_ne_zero (slit_of_Om (hmem _ hp).2)
      have k1 := key hC (by linarith) dist_nonneg n1 (h0 _ (by simpa [up] using hs) ne1 (n1.trans hr2))
      have k2 := key hC (by linarith) dist_nonneg n2 (h0 _ (by simpa [dn] using hs) ne2 (n2.trans hr2))
      exact abs_half k2 k1
    · intro hr
      have hr2 : 2 * dist ((s, t) : ℝ × ℝ) (0, Real.pi) ≤ δ' := by
        have := hr.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
      set a : ℂ := s + (t - Real.pi) * I with ha
      set b : ℂ := s + (Real.pi - t) * I with hb
      have ea : up (s, t) = a + Real.pi * I := by simp only [up, ha]; ring
      have eb : dn (s, t) = b - Real.pi * I := by simp only [dn, hb]; ring
      have ra : a.re = s := by simp [ha]
      have rb : b.re = s := by simp [hb]
      have ia : a.im = t - Real.pi := by simp [ha]
      have ib : b.im = Real.pi - t := by simp [hb]
      have n1 : ‖a‖ ≤ 2 * dist ((s, t) : ℝ × ℝ) (0, Real.pi) := norm_le_two_dist s t _ ra (by rw [ia])
      have n2 : ‖b‖ ≤ 2 * dist ((s, t) : ℝ × ℝ) (0, Real.pi) := norm_le_two_dist s t _ rb (by rw [ib, abs_sub_comm])
      have ne1 : a ≠ 0 := fun h => hp.2.2 (Prod.ext (by rw [h] at ra; exact ra.symm) (by rw [h] at ia; simp only [zero_im] at ia ⊢; linarith))
      have ne2 : b ≠ 0 := fun h => hp.2.2 (Prod.ext (by rw [h] at rb; exact rb.symm) (by rw [h] at ib; simp only [zero_im] at ib ⊢; linarith))
      have k1 := key hC' (by linarith) dist_nonneg n1 ((h1 a (by rwa [ra]) ne1 (n1.trans hr2)).1 (by rw [ia]; linarith [ht.2]))
      have k2 := key hC' (by linarith) dist_nonneg n2 ((h1 b (by rwa [rb]) ne2 (n2.trans hr2)).2 (by rw [ib]; linarith [ht.2]))
      rw [← ea] at k1
      rw [← eb] at k2
      exact abs_half k2 k1

theorem LeftEnd.scale {φ ψ : ℝ × ℝ → ℝ} (h : LeftEnd φ ψ) (a : ℝ) : LeftEnd (fun p => a * φ p) fun p => a * ψ p := by
  refine ⟨fun t ht => by simp only [h.left t ht, mul_zero], ?_⟩
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h.corner
  have k : ∀ x y : ℝ, |x| ≤ C * y → |a * x| ≤ |a| * C * y := fun x y hx => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  exact ⟨|a| * C, r, by positivity, hr, hr1, fun p hp => ⟨fun h2 => ⟨k _ _ ((h1 p hp).1 h2).1, k _ _ ((h1 p hp).1 h2).2⟩,
    fun h2 => ⟨k _ _ ((h1 p hp).2 h2).1, k _ _ ((h1 p hp).2 h2).2⟩⟩⟩

theorem right_of_kk (inf : ∃ C X, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → |kk f g w| ≤ C * Real.exp (-w.re)) (a : ℝ) :
    RightEnd (fun p => a * od (kk f g) p) fun p => a * ev (kk f g) p := by
  obtain ⟨C, X, h⟩ := inf
  refine ⟨|a| * C, X, fun p hp hX => ?_⟩
  have hp2 : |p.2| ≤ Real.pi := by rw [abs_of_nonneg hp.2.1]; exact hp.2.2
  have k1 := h (up p) (by simpa [up] using hX) (by simpa [up] using hp2)
  have k2 := h (dn p) (by simpa [dn] using hX) (by simpa [dn] using hp2)
  rw [show (up p).re = p.1 by simp [up]] at k1
  rw [show (dn p).re = p.1 by simp [dn]] at k2
  obtain ⟨c1, c2⟩ := abs_half k2 k1
  rw [abs_mul, abs_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left c1 (abs_nonneg _), mul_le_mul_of_nonneg_left c2 (abs_nonneg _)⟩

end LevelCrossing.ThirdKey
