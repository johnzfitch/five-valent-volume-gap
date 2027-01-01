/-
Each joint pair of the strip is the pair of a matrix that satisfies the linear test, with the ordinary parameter given by the value `μ`.
-/
import Separation.GroCount

namespace Separation.Lab

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq Separation.Walls PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext Matrix Complex
  Separation.Copy Separation.Gro

variable {m dn : ℕ} {lam : ℤ} {c σ : ℝ}

lemma pow_near {d a a' C : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) (h : a ≤ a') (ha : 0 < a) : C * d ^ a' ≤ |C| * d ^ a := by
  rcases hd.eq_or_lt with rfl | h0
  · rw [Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le h).ne']; simp
  · exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_ge h0 h1 h) (by positivity) (abs_nonneg _)

lemma cell_strip (s t : ℝ) (ht : t ≤ Real.pi) : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), p ∈ strip := by
  have h1 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ Real.pi := by
    have : volume ((univ : Set ℝ) ×ˢ ({Real.pi} : Set ℝ)) = 0 := by rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    have h2 : {p : ℝ × ℝ | ¬ p.2 ≠ Real.pi} ⊆ (univ : Set ℝ) ×ˢ ({Real.pi} : Set ℝ) := fun p hp => ⟨trivial, not_not.1 hp⟩
    exact ae_iff.2 (measure_mono_null h2 this)
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p a1 a2
  exact ⟨a2.1.1, a2.2.1, lt_of_le_of_ne (a2.2.2.trans ht) a1⟩

/-- The description of the domain is linear. -/
lemma inD_comb {m n lam c : ℝ} {cl : Prop} {q r : H × H} (hq : InDomain m n lam c cl q) (hr : InDomain m n lam c cl r) (a b : ℝ) : InDomain m n lam c cl (a • q + b • r) := by
  obtain ⟨F, f1, f2, f3, f4, f5, ⟨α, f6, C, f7⟩, f8⟩ := hq
  obtain ⟨K, k1, k2, k3, k4, k5, ⟨β, k6, D, k7⟩, k8⟩ := hr
  have sm := Tst.isOpen_strip.measurableSet
  have e : ∀ (u v : H), (a • u + b • v : H) =ᵐ[volume.restrict strip] fun p => a * u p + b * v p := fun u v => by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v] with p h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  refine ⟨fun p => a * F p + b * K p, (f1.const_smul a).add (k1.const_smul b), ?_, fun t ht => by simp only [f3 t ht, k3 t ht]; ring, fun s hs => by simp only [f4 s hs, k4 s hs]; ring,
    fun h s hs => by simp only [f5 h s hs, k5 h s hs]; ring, ⟨min α β, lt_min f6 k6, |a| * |C| + |b| * |D|, fun p hp => ?_⟩, fun s t hs ht => ?_⟩
  · filter_upwards [e q.1 r.1, f2, k2] with p h1 h2 h3
    rw [← h2, ← h3]; exact h1
  · have comb : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → |F p| ≤ C * d ^ α → |K p| ≤ D * d ^ β → |a * F p + b * K p| ≤ (|a| * |C| + |b| * |D|) * d ^ min α β := fun d d0 d1 h1 h2 => by
      have h3 := h1.trans (pow_near d0 d1 (min_le_left α β) (lt_min f6 k6))
      have h4 := h2.trans (pow_near d0 d1 (min_le_right α β) (lt_min f6 k6))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    exact ⟨fun h => comb _ dist_nonneg h ((f7 p hp).1 h) ((k7 p hp).1 h), fun h => comb _ dist_nonneg h ((f7 p hp).2 h) ((k7 p hp).2 h)⟩
  · obtain ⟨g1, g2⟩ := f8 s t hs ht
    obtain ⟨g3, g4⟩ := k8 s t hs ht
    have hae : (fun p => a * (q.2 p - potential m n lam c p * F p) + b * (r.2 p - potential m n lam c p * K p)) =ᵐ[volume.restrict (Ioc 0 s ×ˢ Ioc 0 t)]
        fun p => (a • q + b • r).2 p - potential m n lam c p * (a * F p + b * K p) := by
      have h1 := ae_restrict_of_ae (s := Ioc 0 s ×ˢ Ioc 0 t) ((ae_restrict_iff' sm).1 (e q.2 r.2))
      filter_upwards [h1, cell_strip s t ht.2] with p h2 h3
      rw [show (a • q + b • r).2 p = a * q.2 p + b * r.2 p from h2 h3]; ring
    have hi := (g1.const_mul a).add (g3.const_mul b)
    refine ⟨hi.congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_add (g1.const_mul a) (g3.const_mul b), integral_const_mul, integral_const_mul]
    dsimp only
    rw [g2, g4]; ring

/-- The pairs with the description of the domain. -/
def inD (m n lam c : ℝ) (cl : Prop) : Submodule ℝ (H × H) where
  carrier := {q | q = 0 ∨ InDomain m n lam c cl q}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro q r (rfl | hq) (rfl | hr)
    · left; simp
    · right; simpa using hr
    · right; simpa using hq
    · right; simpa using inD_comb hq hr 1 1
  smul_mem' := by
    rintro a q (rfl | hq)
    · left; simp
    · right; simpa using inD_comb hq hq a 0

/-- The eigenspaces consist of such pairs. -/
theorem ES_inD (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) : ES m dn lam c σ ≤ inD m (dn / 2) lam c (Even dn) := by
  intro q hq
  have := fin_ES (m := m) hpar hc hσ
  set W := ES m dn lam c σ ⊓ inD m (dn / 2) lam c (Even dn) with hW
  have hle : W ≤ ES m dn lam c σ := inf_le_left
  have hfW : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hle
  let P : Submodule ℝ H := W.map (LinearMap.fst ℝ H H)
  obtain ⟨w, hw, hwe⟩ : P.starProjection q.1 ∈ P := P.starProjection_apply_mem q.1
  have hwe : w.1 = P.starProjection q.1 := hwe
  have hd : q - w ∈ ES m dn lam c σ := Submodule.sub_mem _ hq (hle hw)
  have horth : ∀ p ∈ P, inner ℝ p (q - w).1 = 0 := fun p hp => by
    have := P.sub_starProjection_mem_orthogonal q.1
    rw [Prod.fst_sub, hwe]; exact this p hp
  by_cases h0 : (q - w).1 = 0
  · have h1 := hd.1
    rw [show q - w = (0, (q - w).2) from Prod.ext h0 rfl] at h1
    have h2 := stripGraph_closable _ _ _ _ _ h1
    rw [sub_eq_zero.1 (Prod.ext h0 h2 : q - w = 0)]; exact hw.2
  · exfalso
    obtain ⟨x, y, μ, a1, a2, -, a4, a5⟩ := exists_joint hpar hc h0 ((scale hσ).2 hd)
    exact a4 (horth x ⟨(x, y), ⟨⟨a1.mem_stripGraph hc, a2⟩, Or.inr a1⟩, rfl⟩)

/-- **The parameter of a joint pair.** This is `Forward.pair_of_joint` with the value of `E`. -/
theorem pair_at (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) {z : H × H} (hz : z ∈ JS m dn lam (cL L) σ μ) (hz0 : z ≠ 0) {F : Fin 2 → ℂ → ℂ}
    (hF : Basis m (dn / 2) lam (cL L ^ 2) (EE m dn lam L σ μ) F) : ∃ C, IsTest m dn lam (cL L ^ 2) (EE m dn lam L σ μ) F C ∧
      (∀ᵐ p, p ∈ strip → z.1 p = odd C F p) ∧ ∀ᵐ p, p ∈ strip → σ⁻¹ * z.2 p = even C F p := by
  have hc := cL_pos L
  have hD : InDomain m (dn / 2) lam (cL L) (Even dn) (z.1, z.2) := (ES_inD hpar hc hσ hz.1).resolve_left hz0
  have h := JS.weak hz
  have ha : ∀ p ∈ stripGraph m (dn / 2) lam (cL L) (Even dn), inner ℝ p.2 z.2 = σ ^ 2 * inner ℝ p.1 z.1 := hz.1.2
  set E : ℂ := EE m dn lam L σ μ with hEd
  have hE : 4 * E = ((μ - Tst.c0 m (dn / 2) lam (cL L) : ℝ) : ℂ) + I * σ := by rw [hEd, EE]; ring
  have hE0 : E.im ≠ 0 := by rw [hEd, EE_im]; positivity
  obtain ⟨R, hR⟩ := TestLine.exists_turn hF
  obtain ⟨M, hM⟩ := TestLine.exists_trans hF
  obtain ⟨C, C', hC, hC', h1, h2⟩ := exists_pair hσ hF hE hz.1.1 hz.1.2 h
  obtain ⟨hx, hy, hRC, hcl⟩ := exists_one hc hE0 hF hC hC' h1 h2 hD hR hM
  have hMC : M.conjTranspose * C * M = (-1 : ℂ) ^ dn • C := by
    rcases Nat.even_or_odd dn with he | ho
    · rw [he.neg_one_pow, one_smul]; exact hcl he
    · rw [ho.neg_one_pow]
      have hn : (Even dn) = False := eq_false (Nat.not_even_iff_odd.2 ho)
      rw [hn] at ha
      exact Free.turn_free hc hE0 hC hσ hF hx hy ha hM
  have sm := Tst.isOpen_strip.measurableSet
  -- the form is square integrable
  have hSq : NullCols.Sq C F := by
    have k := (Lp.memLp (σ⁻¹ • z.2 - z.1 : H)).integrable_norm_pow (by norm_num)
    refine k.congr ?_
    filter_upwards [(ae_restrict_iff' sm).2 h1, Lp.coeFn_sub (σ⁻¹ • z.2) z.1, Lp.coeFn_smul σ⁻¹ z.2] with p e1 e2 e3
    rw [e2, Pi.sub_apply, e3, Pi.smul_apply, smul_eq_mul, e1]
    have e4 : fm C F (wc p) = (((fm C F (wc p)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [fm_im hC, ofReal_im])
    show _ = ‖fm C F (wc p)‖ ^ _
    conv_rhs => rw [e4, norm_real]
  obtain ⟨hG, hU⟩ := NullCols.inf_cols (by positivity) hF hSq
  have pr : ∀ s t : ℝ, product F C s t = (fm C F (wc (s, t))).re := fun s t => rfl
  have test : IsTest m dn lam (cL L ^ 2) E F C := by
    refine ⟨fun a => (hF.sol a).mono Rp_sub, fun u hu => ?_, hC, ⟨R, hRC, fun t ht => ⟨fun a => F a (-(t * I)), fun a => ?_⟩⟩, ⟨M, hMC, fun w hw a => hM w hw a⟩, NullCols.zero_col hF hR hRC hSq,
      NullCols.pi_col hF hR hRC hM hMC hSq, hG, hU⟩
    · obtain ⟨a, b⟩ := comb_zero hF isOpen_Rp Rp_sub (w₀ := 1) (by simp [Rp]) (x := u 0) (y := u 1) fun w hw => by rw [← hu w hw, Fin.sum_univ_two]
      funext i; fin_cases i
      exacts [a, b]
    · have hl : (-(t * I) : ℂ) ∈ Lo := by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨ht.2, ht.1⟩
      have hu : (t * I : ℂ) ∈ Up := by simpa [Up] using ht
      have lim : ∀ z ∈ Om, Tendsto (fun s : ℝ => F a (s + z)) (𝓝[>] 0) (𝓝 (F a z)) := fun z hz => by
        have h1 : ContinuousAt (F a) z := (hF.sol a).1.continuousOn.continuousAt (isOpen_Om.mem_nhds hz)
        have h2 : Tendsto (fun s : ℝ => (s + z : ℂ)) (𝓝[>] 0) (𝓝 z) := by
          have : Continuous fun s : ℝ => (s + z : ℂ) := by fun_prop
          have := this.tendsto 0
          rw [ofReal_zero, zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h1.tendsto.comp h2
      refine ⟨lim _ (Lo_sub hl), ?_⟩
      rw [← hR _ hl a, neg_neg]
      exact lim _ (Up_sub hu)
  exact ⟨C, test, hx, hy⟩

end Separation.Lab
