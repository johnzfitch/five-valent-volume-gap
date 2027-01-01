/-
The transform, part 24: the part `N` of the kernel of `T` that is orthogonal to the kernel of `Ω` is invariant.
-/
import WaveTransform.TransformOp
import WaveTransform.TransformInj

namespace WaveTransform.Op

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Wave WaveTransform.Ker WaveTransform.Nice WaveTransform.Iso WaveTransform.Mover WaveTransform.Syn Omega WaveTransform.Vec ZeroWaves.Wall

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R : ℕ} {c : ℝ → ℝ} {B : ℝ}

/-- The change of the sign of the energy. -/
theorem refl (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ σ p, u1 E U R (-σ) p = -ε * u1 E U R σ p ∧ u2 E U R (-σ) p = ε * u2 E U R σ p := by
  obtain ⟨Θ, k, c, h⟩ := Overlap.compare hE hU
  obtain ⟨P, k1, s1, c1, t1, v1⟩ := h R hR
  refine ⟨Good.eps E R, ?_, fun σ p => ?_⟩
  · rcases Good.eps_or E R with h | h <;> rw [h] <;> norm_num
  · by_cases hp : p ∈ cyl E.rad
    · simp only [u1, u2, indicator_of_mem hp]
      rw [(v1 _ p (in_box hp)).1, (v1 _ p (in_box hp)).2, (v1 _ p (in_box hp)).1, (v1 _ p (in_box hp)).2]
      obtain ⟨a, b⟩ := P.reflect hp.1 p.2 σ
      rw [a, b]
      constructor <;> ring
    · simp only [u1, u2, indicator_of_notMem hp]; simp

theorem co_neg (h : Co c B) : Co (fun σ => c (-σ)) B := ⟨h.meas.comp measurable_neg, fun x => h.le _, fun x hx => h.zero _ (by rwa [abs_neg])⟩

/-- The graph contains the test vectors. -/
theorem dom_sn {η : ℝ → ℝ} {n d : ℝ} (h : Tst E η n d) (hR : E.Freq R) : ∃ z, Om E.graph (WithLp.toLp 2 (vec E.rad η (sn R), 0) : P2 E) z := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sn R) := by unfold sn; fun_prop
  have hV := memV h (sn_cont R)
  set y : Cyl E.rad := (R : ℝ) • vec E.rad (deriv η) (cs R) + hV.toLp _ with hy
  have e : y =ᵐ[volume.restrict (cyl E.rad)] endOp E.pot fun p => η p.1 * sn R p.2 := by
    filter_upwards [Lp.coeFn_add ((R : ℝ) • vec E.rad (deriv η) (cs R)) (hV.toLp _), Lp.coeFn_smul (R : ℝ) (vec E.rad (deriv η) (cs R)), ae_cs' h R, hV.coeFn_toLp,
      ae_restrict_mem (CutW.meas E)] with p e1 e2 e3 e4 hp
    rw [hy, e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, Wall.op_tst h hs hp, smul_eq_mul]
    unfold sn cs
    rw [Test.ds]; ring
  refine ⟨WithLp.toLp 2 (0, y), Wall.mem_graph (x := (vec E.rad η (sn R), y)) h hs (by simp [sn]) (fun hI => Test.sin_pi R (hR.2.2 hI)) (ae_sn h R) e, fun x _ => ?_⟩
  change inner ℝ x.2 (0 : Cyl E.rad) = inner ℝ x.1 (0 : Cyl E.rad)
  rw [inner_zero_right, inner_zero_right]

theorem dom_cs {η : ℝ → ℝ} {n d : ℝ} (h : Tst E η n d) (hR : Even R ↔ E.Integral) : ∃ z, Om E.graph (WithLp.toLp 2 (0, vec E.rad η (cs R)) : P2 E) z := by
  have hV := memV h (cs_cont R)
  refine ⟨WithLp.toLp 2 (-((R : ℝ) • vec E.rad (deriv η) (sn R)) + hV.toLp _, 0), E.graph.zero_mem, fun x hx => ?_⟩
  have sk : Sk E.graph (WithLp.toLp 2 (x.1, 0) : P2 E) (WithLp.toLp 2 (0, -x.2)) := by
    refine ⟨?_, fun z _ => ?_⟩
    · change (x.1, - -x.2) ∈ E.graph
      rw [neg_neg]; exact hx
    · change inner ℝ z.2 (0 : Cyl E.rad) = inner ℝ z.1 (0 : Cyl E.rad)
      rw [inner_zero_right, inner_zero_right]
  have := skew_cs h hR sk
  change inner ℝ (-x.2) _ = R * inner ℝ x.1 _ - ∫ p in cyl E.rad, x.1 p * _ at this
  change inner ℝ x.2 (vec E.rad η (cs R)) = inner ℝ x.1 (-((R : ℝ) • vec E.rad (deriv η) (sn R)) + hV.toLp _)
  rw [inner_neg_left] at this
  rw [inner_add_right, inner_neg_right, inner_smul_right, inner_fun hV.coeFn_toLp]
  linarith

/-- The domain of `Ω` is dense. -/
theorem dom_dense (h : P2 E) (h0 : ∀ y z, Om E.graph y z → inner ℝ h y = 0) : h = 0 := by
  have t : ∀ {n : ℝ} (hn : n ∈ E.rad), ∀ v ∈ tests E hn, inner ℝ h v = 0 := fun {n} hn v ⟨d, S, a, b, e, hv⟩ => by
    have a1 : ∀ {η : ℝ → ℝ} {R : ℕ}, Tst E η n d → E.Freq R → inner ℝ h.fst (vec E.rad η (sn R)) = 0 := fun {η R} hη hR => by
      obtain ⟨z, hz⟩ := dom_sn hη hR
      have := h0 _ _ hz
      rw [inner_pair] at this
      change inner ℝ h.fst (vec E.rad η (sn R)) + inner ℝ h.snd (0 : Cyl E.rad) = 0 at this
      rwa [inner_zero_right, add_zero] at this
    have a2 : ∀ {η : ℝ → ℝ} {R : ℕ}, Tst E η n d → (Even R ↔ E.Integral) → inner ℝ h.snd (vec E.rad η (cs R)) = 0 := fun {η R} hη hR => by
      obtain ⟨z, hz⟩ := dom_cs hη hR
      have := h0 _ _ hz
      rw [inner_pair] at this
      change inner ℝ h.fst (0 : Cyl E.rad) + inner ℝ h.snd (vec E.rad η (cs R)) = 0 at this
      rwa [inner_zero_right, zero_add] at this
    rw [inner_pair, hv.fst, hv.snd, inner_add_right, SF, SC, inner_sum, inner_sum, Finset.sum_eq_zero fun R hR => a1 (hv.fa.tst R) (hv.freq R hR),
      Finset.sum_eq_zero fun R hR => a2 (hv.fb.tst R) (hv.freq R hR).2]
    by_cases hI : E.Integral
    · rw [a2 hv.fe (by simp [hI])]; simp
    · rw [hv.e0 hI, vec_zero _ _ (cs_cont 0), inner_zero_right]; simp
  have z : ∀ q : ℚ, ∀ᵐ p ∂volume.restrict (cyl E.rad), (q : ℝ) ∈ E.rad → (q : ℝ) < p.1 → h.fst p = 0 ∧ h.snd p = 0 := fun q => by
    by_cases hq : (q : ℝ) ∈ E.rad
    · obtain ⟨y, y1, y2⟩ := exists_ind (q : ℝ) h
      have hy := dual hq y1 y2 le_rfl fun v hv => by rw [t hq v hv, zero_mul]
      rw [norm_le_zero_iff.1 hy] at y1 y2
      filter_upwards [y1, y2, Lp.coeFn_zero ℝ 2 (volume.restrict (cyl E.rad))] with p e1 e2 e3 _ hp
      have hp' : p ∈ Ioi (q : ℝ) ×ˢ (univ : Set ℝ) := ⟨hp, trivial⟩
      rw [indicator_of_mem hp'] at e1 e2
      exact ⟨e1.symm.trans e3, e2.symm.trans e3⟩
    · exact .of_forall fun p h => absurd h hq
  have hz : ∀ᵐ p ∂volume.restrict (cyl E.rad), h.fst p = 0 ∧ h.snd p = 0 := by
    filter_upwards [ae_all_iff.2 z, ae_restrict_mem (CutW.meas E)] with p h1 h2
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (Fun.rad_open E) p.1 h2.1
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show p.1 - e < p.1 by linarith)
    exact h1 q (hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) h4
  have h2 : ‖h‖ ^ 2 = 0 := by
    rw [norm_pair, norm_sq, norm_sq, integral_eq_zero_of_ae, integral_eq_zero_of_ae, add_zero]
    · filter_upwards [hz] with p hp; simp [hp.2]
    · filter_upwards [hz] with p hp; simp [hp.1]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- The kernel of `T`, without the kernel of `Ω`. -/
noncomputable def Nn (hE : E.Adm) (hU : IsWaveFamily E U θ) : Submodule ℝ (P2 E) where
  carrier := {u | T hE hU u = 0 ∧ ∀ z, Om E.graph z 0 → inner ℝ u z = 0}
  add_mem' a b := ⟨by rw [map_add, a.1, b.1, add_zero], fun z hz => by rw [inner_add_left, a.2 z hz, b.2 z hz, add_zero]⟩
  zero_mem' := ⟨map_zero _, fun z _ => inner_zero_left _⟩
  smul_mem' r a h := ⟨by rw [map_smul, h.1, smul_zero], fun z hz => by rw [real_inner_smul_left, h.2 z hz, mul_zero]⟩

theorem zero_ae (R : {R : ℕ // E.Freq R}) : ((0 : Sp E) R : ℝ → ℝ) =ᵐ[volume] 0 := (ms_aeeq (wt_pos R.2)).1 (Lp.coeFn_zero _ _ _)

theorem ext_ae {x y : Sp E} (h : ∀ R, x R =ᵐ[volume] y R) : x = y := lp.ext (funext fun R => Lp.ext ((ms_aeeq (wt_pos R.2)).2 (h R)))

theorem T_flip (hE : E.Adm) (hU : IsWaveFamily E U θ) {u : P2 E} (hu : T hE hU u = 0) : T hE hU (flip u) = 0 := by
  rw [T_zero_iff] at hu ⊢
  intro R hR d
  obtain ⟨ε, hε, hr⟩ := refl hE hU hR
  obtain ⟨B, c, hc, e⟩ := d.2
  obtain ⟨d', hd'⟩ : ∃ d : nice (wt R), d =ᵐ[ms (wt R)] fun σ => c (-σ) := ⟨⟨_, toLp_mem (co_neg hc)⟩, (co_memLp (co_neg hc)).coeFn_toLp⟩
  obtain ⟨a1, a2⟩ := V0_ae hE hU hR d
  obtain ⟨b1, b2⟩ := V0_ae hE hU hR d'
  rw [(s_eq hR e).1] at a1
  rw [(s_eq hR e).2] at a2
  rw [(s_eq hR hd').1] at b1
  rw [(s_eq hR hd').2] at b2
  have f1 : ∀ p, sup (u1 E U R) (fun σ => c (-σ)) p = -ε * sup (u1 E U R) c p := fun p => by
    rw [sup, ← integral_neg_eq_self, sup, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by simp only [neg_neg, (hr σ p).1]; ring)
  have f2 : ∀ p, sup (u2 E U R) (fun σ => c (-σ)) p = ε * sup (u2 E U R) c p := fun p => by
    rw [sup, ← integral_neg_eq_self, sup, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by simp only [neg_neg, (hr σ p).2]; ring)
  have g1 : (V0 hE hU hR d').fst = (-ε) • (V0 hE hU hR d).fst := Lp.ext (by
    filter_upwards [a1, b1, Lp.coeFn_smul (-ε) (V0 hE hU hR d).fst] with p h1 h2 h3
    rw [h3, Pi.smul_apply, h2, h1, f1, smul_eq_mul]; ring)
  have g2 : (V0 hE hU hR d').snd = ε • (V0 hE hU hR d).snd := Lp.ext (by
    filter_upwards [a2, b2, Lp.coeFn_smul ε (V0 hE hU hR d).snd] with p h1 h2 h3
    rw [h3, Pi.smul_apply, h2, h1, f2, smul_eq_mul]; ring)
  have h1 := hu R hR d'
  rw [inner_pair, g1, g2, inner_smul_right, inner_smul_right] at h1
  rw [inner_pair, flip_fst, flip_snd, inner_neg_left]
  linear_combination (-ε) * h1 - (inner ℝ u.fst (V0 hE hU hR d).fst - inner ℝ u.snd (V0 hE hU hR d).snd) * hε

theorem ker_T (hE : E.Adm) (hU : IsWaveFamily E U θ) {z : P2 E} (hz : Om E.graph z 0) : T hE hU z = 0 := by
  refine ext_ae fun R => ?_
  have h1 := inter hE hU R.2 hz
  rw [map_zero] at h1
  have h0 : ∀ᵐ σ : ℝ, σ ≠ 0 := by simp [ae_iff]
  filter_upwards [h1, zero_ae R, h0] with σ a b c'
  rw [b] at a ⊢
  exact (mul_eq_zero.1 a.symm).resolve_left c'

theorem inv (hE : E.Adm) (hU : IsWaveFamily E U θ) : Inv E.graph (Nn hE hU) where
  closed := by
    have : ((Nn hE hU : Submodule ℝ (P2 E)) : Set (P2 E)) = {u | T hE hU u = 0} ∩ ⋂ z, ⋂ _ : Om E.graph z 0, {u | inner ℝ u z = 0} := by
      ext u; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]; rfl
    rw [this]
    exact (isClosed_eq (T hE hU).continuous continuous_const).inter (isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  om u hu v huv := by
    refine ⟨ext_ae fun R => ?_, fun z hz => ?_⟩
    · filter_upwards [inter hE hU R.2 huv, zero_ae R] with σ a b
      rw [a, hu.1, b]; simp
    · rw [huv.symm hz, inner_zero_right]
  res h hh v w h1 h2 := by
    refine ⟨ext_ae fun R => ?_, fun z hz => ?_⟩
    · have h3 := inter hE hU R.2 h2
      rw [map_sub, hh.1, zero_sub] at h3
      have h4 : ((-T hE hU v : Sp E) R : ℝ → ℝ) =ᵐ[volume] fun σ => -T hE hU v R σ := (ms_aeeq (wt_pos R.2)).1 (Lp.coeFn_neg _)
      filter_upwards [inter hE hU R.2 h1, h3, h4, zero_ae R] with σ a b c' d
      rw [d]
      rw [c'] at b
      change -(T hE hU v R σ) = σ * T hE hU w R σ at b
      change T hE hU w R σ = σ * T hE hU v R σ at a
      rw [a] at b
      have : (1 + σ ^ 2) * T hE hU v R σ = 0 := by linear_combination -b
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    · have h3 := h2.symm hz
      rw [inner_zero_right, inner_sub_left, hh.2 z hz] at h3
      linarith
  flip u hu := by
    refine ⟨T_flip hE hU hu.1, fun z hz => ?_⟩
    have hz' : Om E.graph (flip z) 0 := ⟨hz.1, fun x hx => by
      have := hz.2 x hx
      rw [flip_snd, inner_neg_right, this]
      change -inner ℝ x.1 (0 : Cyl E.rad) = inner ℝ x.1 (0 : Cyl E.rad)
      rw [inner_zero_right, neg_zero]⟩
    have := hu.2 _ hz'
    rw [inner_pair, flip_fst, flip_snd] at this ⊢
    rwa [inner_neg_left, ← inner_neg_right]
  ker u hu h0 := by
    have := hu.2 u h0
    exact inner_self_eq_zero.1 this
  dense := dom_dense

end WaveTransform.Op
