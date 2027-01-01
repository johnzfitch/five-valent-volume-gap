/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the left end: the odd and even parts of `Im (f ḡ)` have the traces and the size at the corners. The proof is
that of `PhaseRule.LinearTest` without the behaviour at infinity, so that `c = 0` is allowed.
-/
import PhaseRule.LinearTest

namespace ZeroWaves.LeftA

open MeasureTheory Complex Filter Topology Set ComplexConjugate HalfStrip HalfStrip.Corner PhaseRule PhaseRule.LinearTest

/-- The data of a pair, without the behaviour at infinity. -/
structure Pt (V : ℝ × ℝ → ℝ) (σ : ℝ) (closed : Prop) (F G Fs Gs : ℝ × ℝ → ℝ) : Prop where
  dF : ∀ p ∈ Dm, HasDerivAt (fun s => F (s, p.2)) (Fs p) p.1
  dG : ∀ p ∈ Dm, HasDerivAt (fun s => G (s, p.2)) (Gs p) p.1
  dFt : ∀ p ∈ Dm, HasDerivAt (fun t => Fs (p.1, t)) ((σ * G p - V p * F p) / 2) p.2
  dGt : ∀ p ∈ Dm, HasDerivAt (fun t => Gs (p.1, t)) ((σ * F p - V p * G p) / 2) p.2
  cF : ContinuousOn F Dm
  cG : ContinuousOn G Dm
  cFs : ContinuousOn Fs Dm
  cGs : ContinuousOn Gs Dm
  left : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0
  low : ∀ s, 0 ≤ s → F (s, 0) = 0
  high : closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0
  free : ¬closed → ∀ s, 0 < s → G (s, Real.pi) = 0
  corner : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ Dm,
    (dist p (0, 0) ≤ r → |F p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
    (dist p (0, Real.pi) ≤ r → |F p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ))

variable {m n lam c e : ℝ} {E : ℂ} {f g : ℂ → ℂ} {closed : Prop}

theorem pt_of_kk (hf : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) f) (hg : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) g)
    (hz : ∀ w ∉ Om, f w = 0) (turn : ∀ w ∈ Lo, kk f g (-w) = kk f g w) (per : ∀ w ∈ Rp, kk f g (w + 2 * Real.pi * I) = e * kk f g w)
    (he1 : closed → e = 1) (he2 : ¬closed → e = -1)
    (b0 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → |kk f g w| ≤ C * ‖w‖ ^ (1 / 2 : ℝ))
    (b1 : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → (w.im ≤ 0 → |kk f g (w + Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) ∧
      (0 ≤ w.im → |kk f g (w - Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ))) :
    Pt (potential m n lam c) (4 * E.im) closed (od (kk f g)) (ev (kk f g)) (od (kx f g)) (ev (kx f g)) := by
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
    ((cU hKx).add (cD hKx)).div_const 2, fun t ht => ?_, fun s hs => ?_, fun hcl s hs => ?_, fun hcl s hs => ?_, ?_⟩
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

/-- The data at the corners of two solutions with the multipliers `e^{πiκ}`, `e^{-πiκ}` and the same singular coefficient. -/
theorem left_data {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (c : ℝ) {R : ℕ} (hR : R % 2 = dn % 2) {p : ℝ}
    (hp : 0 < p) {E : ℂ} {f g : ℂ → ℂ} (hf : IsSol m (dn / 2) lam (c ^ 2) E f) (hg : IsSol m (dn / 2) lam (c ^ 2) E g)
    (hf1 : HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f) (hg1 : HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g)
    (hf2 : SingularAt m f 1) (hg2 : SingularAt m g 1) :
    ∃ F G : ℂ → ℂ, EqOn F f Rp ∧ EqOn G g Rp ∧
      Pt (potential m (dn / 2) lam c) (4 * E.im) (Even dn) (od (kk F G)) (ev (kk F G)) (od (kx F G)) (ev (kx F G)) := by
  obtain ⟨ω, s, e, t, r, hω, hωn, hωe, hμ, hs, hs1, he, ht, -, hαβ, -, he1, he2⟩ := exists_param (m := m) hpar hR hp
  set μ := exp (Real.pi * I * (R / 2 + p * I)) with hμd
  set μ' := exp (-(Real.pi * I * (R / 2 + p * I))) with hμd'
  have hμμ : μ * μ' = 1 := by rw [hμd, hμd', ← exp_add, add_neg_cancel, exp_zero]
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hμ' : μ' = e * ω / s := by
    rw [hμ] at hμμ
    rw [eq_div_iff hsC]
    refine mul_left_cancel₀ hω ?_
    linear_combination hμμ - hωe
  have hne : μ ≠ μ' := fun h => by
    rw [hμ, hμ', mul_comm (e : ℂ), mul_div_assoc] at h
    have h1 := mul_left_cancel₀ hω h
    rw [eq_div_iff hsC] at h1
    have h2 : s * s = e := by exact_mod_cast h1
    refine hs1 ?_
    have h3 : (e - 1) * (e + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h3 with h3 | h3
    · linear_combination h2 + h3
    · nlinarith [mul_self_nonneg s]
  have hμc : μ * conj μ' = e := by
    have h1 : ω * conj ω = 1 := by rw [mul_conj, hωn, ofReal_one]
    rw [hμ, hμ', map_div₀, map_mul, conj_ofReal, conj_ofReal]
    field_simp
    linear_combination (e : ℂ) * h1
  have heabs : |e| = 1 := by
    have : |e| ^ 2 = 1 := by rw [sq_abs, he]
    nlinarith [abs_nonneg e]
  -- the solutions on the larger domain
  have hq := differentiableOn_coeff (m := m) (n := dn / 2) (lam := lam) (ρ := c ^ 2) (E := E)
  obtain ⟨F, sF, eF, zF⟩ := exists_extension hq (show Sol Rp _ f from hf)
  obtain ⟨G, sG, eG, -⟩ := exists_extension hq (show Sol Rp _ g from hg)
  have hsh : ∀ w ∈ Rp, w + 2 * Real.pi * I ∈ Rp := fun w hw => by simpa [Rp] using hw
  have mF : ∀ w ∈ Rp, F (w + 2 * Real.pi * I) = μ * F w := fun w hw => by rw [eF (hsh w hw), eF hw]; exact hf1 w hw
  have mG : ∀ w ∈ Rp, G (w + 2 * Real.pi * I) = μ' * G w := fun w hw => by rw [eG (hsh w hw), eG hw]; exact hg1 w hw
  have hF2 := SingularAt.congr hf2 eF
  have hG2 := SingularAt.congr hg2 eG
  have P : Pair m (dn / 2) lam (c ^ 2) E μ μ' F G :=
    ⟨sF, sG, mF, mG, wr_ne_of_multipliers hq sF sG hne mF mG (exists_ne_of_singular hF2) (exists_ne_of_singular hG2)⟩
  -- the first corner
  obtain ⟨Y, h₁, δ, hY⟩ := exists_reg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (dn / 2) lam (c ^ 2) E
  have hsing := SingularAt.sub hF2 hG2
  rw [sub_self] at hsing
  have hFG : EqOn (fun w => F w - G w) (fun w => 1 * F w + -1 * G w) Om := fun w _ => by simp only; ring
  have sFG := (sF.comb sG isOpen_Om 1 (-1)).congr isOpen_Om hFG
  obtain ⟨a, ha⟩ := prop_of_singular hq hY sFG hsing
  set α := exp (Real.pi * I * (1 / 2 + ((m : ℝ) : ℂ))) with hα
  have hα1 : α = I * (-1) ^ m := by rw [hα, mul_add, exp_add, exp_half, ofReal_natCast, exp_pi_nat]
  have hα2 : α ^ 2 = -1 := by rw [hα1, mul_pow, I_sq, ← pow_mul, mul_comm m 2, pow_mul]; simp
  have hαn : normSq α = 1 := by rw [hα1]; simp
  obtain ⟨h, hT⟩ := P.turn_first hα2 ha hY.turn
  -- the second corner
  obtain ⟨F', sF', eF1, eF2⟩ := exists_sharp sF mF
  obtain ⟨G', sG', eG1, eG2⟩ := exists_sharp sG mG
  have hn0 : (0 : ℝ) ≤ dn / 2 := by positivity
  obtain ⟨Y', h₂, δ', hY'⟩ := exists_reg hn0 m (-lam) (c ^ 2) E
  have hY0 : ∃ w ∈ Om, Y' w ≠ 0 := by
    have hδ := hY'.pos
    have h1 : ((δ' / 2 : ℝ) : ℂ) ∈ Om := Or.inl (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
    exact ⟨_, h1, hY'.ne h1 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith)⟩
  obtain ⟨hh, a₁, a₂, ha1, ha2, ha3⟩ := P.second hT sF' eF1 eF2 sG' eG1 eG2 hY'.sol hY0 hY'.turn hω hμ hμμ hωe hαβ hs hs1 ht he
  have him : ∀ x y : ℂ, (μ * x * conj (μ' * y)).im = e * (x * conj y).im := fun x y => by
    rw [map_mul, show μ * x * (conj μ' * conj y) = μ * conj μ' * (x * conj y) by ring, hμc, im_ofReal_mul]
  refine ⟨F, G, eF, eG, pt_of_kk (closed := Even dn) (e := e) sF sG zF
    (fun w hw => by unfold kk; rw [(hT w hw).1, (hT w hw).2]; exact turn_im hαn hh)
    (fun w hw => by unfold kk; rw [mF w hw, mG w hw]; exact him _ _) he1 he2 ?_ ?_⟩
  · obtain ⟨C, hC, hb⟩ := corner_bound (Nat.cast_nonneg m) hY sF sG (a := a) (a₁ := 1) (a₂ := -1) (by simp) (Or.inl one_ne_zero)
      fun w hw => (ha hw).symm.trans (hFG hw)
    exact ⟨C, δ / 2, hC, half_pos hY.pos, hb⟩
  · obtain ⟨C, hC, hb⟩ := corner_bound hn0 hY' sF' sG' (a := 1) ha1 ha2 fun w hw => by
      simp only [one_mul]; exact ha3 hw
    refine ⟨C, δ' / 2, hC, half_pos hY'.pos, fun w b1 b2 b3 => ?_⟩
    have h1 := hb w b1 b2 b3
    have hsm : |w.im| < Real.pi := by
      have := (abs_im_le_norm w).trans b3
      linarith [hY'.le, hY'.pos, Real.pi_gt_three]
    obtain ⟨c1, c2⟩ := abs_lt.1 hsm
    have hcase : 0 < w.re ∨ w.im ≠ 0 := by
      rcases b1.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · exact Or.inr fun h3 => b2 (Complex.ext h2.symm h3)
    constructor
    · intro hi
      have hm : w ∈ Rp ∪ Lo := hcase.imp id fun h2 => ⟨c1, lt_of_le_of_ne hi h2⟩
      unfold kk at h1 ⊢
      rwa [eF1 w hm, eG1 w hm] at h1
    · intro hi
      have hm : w ∈ Rp ∪ Up := hcase.imp id fun h2 => ⟨lt_of_le_of_ne hi (Ne.symm h2), c2⟩
      unfold kk at h1 ⊢
      rwa [eF2 w hm, eG2 w hm, him, abs_mul, heabs, one_mul] at h1

end ZeroWaves.LeftA
