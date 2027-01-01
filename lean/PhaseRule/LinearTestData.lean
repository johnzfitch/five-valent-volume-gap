/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the odd and even parts of `K = Im (f ḡ)` have
all the properties of `Prof`, if `K` is invariant under the half-turn, periodic up to a sign, and has the right size at the corners and at infinity.
-/
import PhaseRule.LinearTestK
import PhaseRule.LinearTestProf

namespace PhaseRule.LinearTest

open Complex Filter Topology Set ComplexConjugate HalfStrip

theorem norm_le_two_dist (s t t₀ : ℝ) {w : ℂ} (h1 : w.re = s) (h2 : |w.im| = |t - t₀|) : ‖w‖ ≤ 2 * dist ((s, t) : ℝ × ℝ) (0, t₀) := by
  have h3 := norm_le_abs_re_add_abs_im w
  rw [h1, h2] at h3
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  have h4 := le_max_left |s| |t - t₀|
  have h5 := le_max_right |s| |t - t₀|
  simp only at h4 h5 ⊢
  linarith

theorem abs_half {x y b : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) : |(x - y) / 2| ≤ b ∧ |(y + x) / 2| ≤ b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h3, h4⟩ := abs_le.1 hy
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

variable {m n lam c e : ℝ} {E : ℂ} {f g : ℂ → ℂ} {closed : Prop}

theorem prof_of_kk (hf : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) f) (hg : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) g)
    (hz : ∀ w ∉ Om, f w = 0) (turn : ∀ w ∈ Lo, kk f g (-w) = kk f g w) (per : ∀ w ∈ Rp, kk f g (w + 2 * Real.pi * I) = e * kk f g w)
    (he1 : closed → e = 1) (he2 : ¬closed → e = -1)
    (b0 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → |kk f g w| ≤ C * ‖w‖ ^ (1 / 2 : ℝ))
    (b1 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → (w.im ≤ 0 → |kk f g (w + Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) ∧
      (0 ≤ w.im → |kk f g (w - Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)))
    (inf : ∃ C X, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → |kk f g w| ≤ C * Real.exp (-w.re)) :
    Prof (potential m n lam c) (4 * E.im) closed (od (kk f g)) (ev (kk f g)) (od (kx f g)) (ev (kx f g)) := by
  have hpi := Real.pi_pos
  have hmem : ∀ p ∈ Dm, up p ∈ Om ∧ dn p ∈ Om := fun p hp => up_dn_mem hp.1 hp.2.1 hp.2.2
  have hd := fun p hp => od_ev_deriv hf hg (hmem p hp).1 (hmem p hp).2
  have hK := contOn_kk hf hg
  have hKx := contOn_kx hf hg
  have cU : ∀ {A : ℂ → ℝ}, ContinuousOn A Om → ContinuousOn (fun p => A (up p)) Dm := fun h => h.comp cont_up.continuousOn fun p hp => (hmem p hp).1
  have cD : ∀ {A : ℂ → ℝ}, ContinuousOn A Om → ContinuousOn (fun p => A (dn p)) Dm := fun h => h.comp cont_dn.continuousOn fun p hp => (hmem p hp).2
  have hz' : ∀ w ∉ Om, kk f g w = 0 := fun w hw => by simp [kk, hz w hw]
  have hpm : ((Real.pi : ℂ) * I) ∉ Om ∧ (-(Real.pi * I) : ℂ) ∉ Om := by
    constructor <;> rintro (h | h | h)
    · simp [Rp] at h
    · have := h.2; simp at this
    · have := h.2; simp at this; linarith
    · simp [Rp] at h
    · have := h.1; simp at this; linarith
    · have := h.1; simp at this
  -- the wall `t = π`
  have wall : ∀ s : ℝ, 0 < s → kk f g (up (s, Real.pi)) = e * kk f g (dn (s, Real.pi)) := fun s hs => by
    rw [← per _ (by simpa [Rp, dn] using hs)]; congr 1; simp only [up, dn]; ring
  have mk := fun p hp => (hd p hp)
  refine ⟨fun p hp => (hd p hp).1, fun p hp => (hd p hp).2.1, fun p hp => (hd p hp).2.2.1, fun p hp => (hd p hp).2.2.2,
    ((cD hK).sub (cU hK)).div_const 2, ((cU hK).add (cD hK)).div_const 2, ((cD hKx).sub (cU hKx)).div_const 2,
    ((cU hKx).add (cD hKx)).div_const 2, fun t ht => ?_, fun s hs => ?_, fun hcl s hs => ?_, fun hcl s hs => ?_, ?_, ?_⟩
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
  · simp [od, up, dn]
  · rcases hs.eq_or_lt with rfl | hs
    · have e1 : up (0, Real.pi) = Real.pi * I := by simp [up]
      have e2 : dn (0, Real.pi) = -(Real.pi * I) := by simp [dn]
      rw [od, e1, e2, hz' _ hpm.1, hz' _ hpm.2]; simp
    · rw [od, wall s hs, he1 hcl, one_mul, sub_self, zero_div]
  · rw [ev, wall s hs, he2 hcl]; ring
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
  · obtain ⟨C, X, h⟩ := inf
    refine ⟨C, X, fun p hp hX => ?_⟩
    have hp2 : |p.2| ≤ Real.pi := by rw [abs_of_nonneg hp.2.1]; exact hp.2.2
    have k1 := h (up p) (by simpa [up] using hX) (by simpa [up] using hp2)
    have k2 := h (dn p) (by simpa [dn] using hX) (by simpa [dn] using hp2)
    rw [show (up p).re = p.1 by simp [up]] at k1
    rw [show (dn p).re = p.1 by simp [dn]] at k2
    exact abs_half k2 k1

/-- The odd part does not vanish on the open strip. -/
theorem od_ne_zero (hf : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) f) (hg : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) g) (hE : E.im ≠ 0)
    (hW : ∀ w ∈ Om, wr f g w ≠ 0) : ∃ p ∈ strip, od (kk f g) p ≠ 0 := by
  by_contra hno
  push Not at hno
  have hs : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have hmem : ∀ p ∈ strip, up p ∈ Om ∧ dn p ∈ Om := fun p hp =>
    up_dn_mem (strip_sub hp).1 (strip_sub hp).2.1 (strip_sub hp).2.2
  have near1 : ∀ p ∈ strip, ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ strip := fun p hp =>
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually_mem (hs.mem_nhds hp)
  have near2 : ∀ p ∈ strip, ∀ᶠ t in 𝓝 p.2, (p.1, t) ∈ strip := fun p hp =>
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem (hs.mem_nhds hp)
  have z1 : ∀ p ∈ strip, od (kx f g) p = 0 := fun p hp =>
    (od_ev_deriv hf hg (hmem p hp).1 (hmem p hp).2).1.unique ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq ((near1 p hp).mono fun s h => hno _ h))
  have z2 : ∀ p ∈ strip, ev (kk f g) p = 0 := fun p hp => by
    have h1 := (od_ev_deriv hf hg (hmem p hp).1 (hmem p hp).2).2.2.1.unique
      ((hasDerivAt_const p.2 (0 : ℝ)).congr_of_eventuallyEq ((near2 p hp).mono fun s h => z1 _ h))
    rw [hno p hp] at h1
    have h2 : E.im * ev (kk f g) p = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left hE
  have z3 : ∀ p ∈ strip, ev (kx f g) p = 0 := fun p hp =>
    (od_ev_deriv hf hg (hmem p hp).1 (hmem p hp).2).2.1.unique ((hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq ((near1 p hp).mono fun s h => z2 _ h))
  have hU : ∀ A : ℂ → ℝ, ∀ p, od A p = 0 → ev A p = 0 → A (up p) = 0 := fun A p h1 h2 => by unfold od at h1; unfold ev at h2; linarith
  have hp : ((1, 1) : ℝ × ℝ) ∈ strip := ⟨mem_Ioi.2 one_pos, one_pos, by linarith [Real.pi_gt_three]⟩
  have hw := (hmem _ hp).1
  refine hW _ hw (wr_zero_of_kk (hU _ _ (hno _ hp) (z2 _ hp)) (hU _ _ (z1 _ hp) (z3 _ hp)) ?_)
  -- the derivative in `t`
  have b1 : HasDerivAt (fun t : ℝ => up (1, t)) I 1 := ray_im ((1 : ℝ) : ℂ) I 1
  have h1 := im_ray (hf.ray b1 hw).1 (hg.ray b1 hw).1
  have h2 := h1.unique ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ((near2 _ hp).mono fun t h => hU (kk f g) _ (hno _ h) (z2 _ h)))
  rw [← h2, map_mul, conj_I]
  congr 1; ring

end PhaseRule.LinearTest
