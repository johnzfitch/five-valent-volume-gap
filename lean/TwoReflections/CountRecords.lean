/-
"Two Reflections at Fixed Common Spin", the predictions of the records for a long grid: leading terms, separation by a power of `1 / log M`, numbering in
the eventual order. As `PhaseRule/Rule{Root,Sep}.lean`, with `phase - 2 gammaPhase` in place of `phase`.
-/
import TwoReflections.CountList
import TwoReflections.GlueGerms
import PhaseRule.RuleSep

namespace TwoReflections.Count

open Filter Topology Set PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ}

/-- The phase of a record at the common spin `S / 2`. -/
noncomputable def psi (S m dn : ℕ) (lam : ℤ) (R : ℕ) (p : ℝ) : ℝ := phase (triple m dn lam) (R / 2) p - 2 * gammaPhase (S / 2) p

lemma psi_facts (S m dn : ℕ) (lam : ℤ) (R : ℕ) : psi S m dn lam R 0 = 0 ∧ Continuous (psi S m dn lam R) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |psi S m dn lam R p' - psi S m dn lam R p| ≤ M * |p' - p| := by
  obtain ⟨h0, hc, K, hK0, hK⟩ := Rule.phase_facts (triple m dn lam) (R / 2)
  obtain ⟨h0', hc', K', hK0', hK'⟩ := Prediction.primitive_facts (Prediction.continuous_rate (J := S / 2) (by positivity))
  refine ⟨?_, hc.sub (hc'.const_mul 2), K + 2 * K', by positivity, fun p hp p' hp' => ?_⟩
  · unfold psi gammaPhase
    rw [h0, h0']; ring
  · have h1 := abs_le.1 (hK p hp p' hp')
    have h2 := abs_le.1 (hK' p hp p' hp')
    unfold psi gammaPhase
    exact abs_le.2 ⟨by nlinarith [h1.1, h2.2], by nlinarith [h1.2, h2.1]⟩

/-- The prediction as an equation in `L = log M`. -/
lemma prediction_iff {L y : ℝ} {q : ℕ × ℕ} : IsPrediction S m dn lam (Real.exp L) q y ↔
    ∃ p ∈ Ioo (0 : ℝ) 1, y = q.1 * p ∧ p * L + psi S m dn lam q.1 p = target m dn lam q := by
  unfold IsPrediction psi target
  rw [Real.log_exp]
  refine exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

open Classical in
/-- The prediction of a record, for large `L`. -/
noncomputable def pred (S m dn : ℕ) (lam : ℤ) (L : ℝ) (q : ℕ × ℕ) : ℝ :=
  if h : ∃ y, IsPrediction S m dn lam (Real.exp L) q y then h.choose else 0

lemma pred_spec (q : ℕ × ℕ) : ∀ᶠ L in atTop, IsPrediction S m dn lam (Real.exp L) q (pred S m dn lam L q) ∧
    ∀ y, IsPrediction S m dn lam (Real.exp L) q y → y = pred S m dn lam L q := by
  obtain ⟨h0, hc, M, -, hM⟩ := psi_facts S m dn lam q.1
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  filter_upwards [eventually_gt_atTop (M + target m dn lam q)] with L hL
  obtain ⟨p, hp, h1⟩ := root_exists hc h0 hM hT hL
  have hex : ∃ y, IsPrediction S m dn lam (Real.exp L) q y := ⟨_, prediction_iff.2 ⟨p, hp, rfl, h1⟩⟩
  have h2 : IsPrediction S m dn lam (Real.exp L) q (pred S m dn lam L q) := by
    rw [pred, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨h2, fun y hy => ?_⟩
  obtain ⟨p₁, hp₁, h3, h4⟩ := prediction_iff.1 h2
  obtain ⟨p₂, hp₂, h5, h6⟩ := prediction_iff.1 hy
  rw [h3, h5, root_unique hM (by linarith) hp₁ hp₂ h4 h6]

/-- The prediction through its root: the equation and the leading term. -/
lemma pred_root (q : ℕ × ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in atTop, ∃ p ∈ Ioo (0 : ℝ) 1, pred S m dn lam L q = q.1 * p ∧
    p * L + psi S m dn lam q.1 p = target m dn lam q ∧ |p * L - target m dn lam q| ≤ M / L := by
  obtain ⟨h0, hc, M, hM0, hM⟩ := psi_facts S m dn lam q.1
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  refine ⟨M * (2 * target m dn lam q), by positivity, ?_⟩
  filter_upwards [pred_spec q, eventually_gt_atTop (2 * M)] with L hs hL
  obtain ⟨p, hp, h1, h2⟩ := prediction_iff.1 hs.1
  have h3 := root_bound h0 hM hp h2
  refine ⟨p, hp, h1, h2, h3.trans ?_⟩
  have hL0 : 0 < L := by linarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hL0).2 ?_) hM0.le
  have h4 := (abs_le.1 h3).2
  nlinarith [hp.1]

/-- The limit `2π` times the leading value. -/
noncomputable def lead (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := q.1 * target m dn lam q

lemma lead_eq (q : ℕ × ℕ) : lead m dn lam q = 2 * Real.pi * leading m dn lam q := by
  unfold lead target leading; ring

lemma lead_pos {q : ℕ × ℕ} (hq : IsFixedRecord S q) : 0 < lead m dn lam q := mul_pos (by exact_mod_cast hq.1) (target_pos q)

lemma tendsto_pred (q : ℕ × ℕ) : Tendsto (fun L => L * pred S m dn lam L q) atTop (𝓝 (lead m dn lam q)) := by
  obtain ⟨M, hM, h⟩ := pred_root (S := S) (m := m) (dn := dn) (lam := lam) q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun L : ℝ => q.1 * (M / L)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (q.1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with L hs
  obtain ⟨p, -, h2, -, h3⟩ := hs
  rw [h2, lead, Real.norm_eq_abs, show L * (q.1 * p) - q.1 * target m dn lam q = q.1 * (p * L - target m dn lam q) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

/-- `2r ψ_r(y / 2r)`. -/
noncomputable def germ (S m dn : ℕ) (lam : ℤ) (R : ℕ) (y : ℝ) : ℝ := R * psi S m dn lam R (y / R)

lemma germ_analytic (R : ℕ) : AnalyticAt ℝ (germ S m dn lam R) 0 := by
  obtain ⟨g, h1, -, h3, -⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R / 2)
  have h4 : germ S m dn lam R = fun y : ℝ => (R : ℝ) * (g (y / R) - 2 * gammaPhase (S / 2) (y / R)) := funext fun y => by rw [germ, psi, h3]
  rw [h4]
  exact analyticAt_const.mul ((AnalyticAt.comp (g := g) (f := fun y : ℝ => y / R) (h1 _) (by fun_prop)).sub
    (analyticAt_const.mul (AnalyticAt.comp (g := gammaPhase (S / 2)) (f := fun y : ℝ => y / R) (GlueGerms.analyticAt_gammaPhase (by positivity) _)
      (by fun_prop))))

lemma pred_germ {q : ℕ × ℕ} (hq : IsFixedRecord S q) :
    ∀ᶠ L in atTop, L * pred S m dn lam L q + germ S m dn lam q.1 (pred S m dn lam L q) = lead m dn lam q := by
  obtain ⟨M, -, h⟩ := pred_root (S := S) (m := m) (dn := dn) (lam := lam) q
  filter_upwards [h] with L hs
  obtain ⟨p, -, h1, h2, -⟩ := hs
  have hR : (q.1 : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne'
  rw [lead, ← h2, h1, germ, mul_div_cancel_left₀ _ hR]
  ring

theorem sep_records (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) {q q' : ℕ × ℕ} (hq : IsFixedRecord S q) (hq' : IsFixedRecord S q') (hne : q ≠ q') :
    Sep (pred S m dn lam) q q' ∨ Sep (pred S m dn lam) q' q := by
  have hlt : ∀ q q' : ℕ × ℕ, lead m dn lam q < lead m dn lam q' → Sep (pred S m dn lam) q q' := fun q q' h => by
    refine ⟨1, (lead m dn lam q' - lead m dn lam q) / 2, by linarith, ?_⟩
    have h1 := (tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) q').sub (tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) q)
    filter_upwards [h1.eventually_const_lt (show (lead m dn lam q' - lead m dn lam q) / 2 < lead m dn lam q' - lead m dn lam q by linarith),
      eventually_gt_atTop 0] with L h2 h3
    rw [pow_one, ← le_sub_iff_add_le', div_le_iff₀ h3]
    linarith
  rcases lt_trichotomy (lead m dn lam q) (lead m dn lam q') with h | h | h
  · exact .inl (hlt _ _ h)
  · have hR : q.1 ≠ q'.1 := fun hR => by
      rw [lead, lead, target, target, ← hR] at h
      have h1 : (0 : ℝ) < q.1 := by exact_mod_cast hq.1
      have h2 := mul_left_cancel₀ Real.pi_pos.ne' (mul_left_cancel₀ h1.ne' h)
      exact hne (Prod.ext hR (by exact_mod_cast (show (q.2 : ℝ) = q'.2 by linarith)))
    refine sep_of_germs (germ_analytic (S := S) (m := m) (dn := dn) (lam := lam) q.1) (germ_analytic (S := S) (m := m) (dn := dn) (lam := lam) q'.1)
      (fun hev => ?_) (lead_pos hq) (pred_germ hq) (h ▸ pred_germ hq') (tendsto_pred q) (h ▸ tendsto_pred q')
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨y, hy, h2⟩ := GlueGerms.fixed_germs (S := S) (m := m) hq.1 hq'.1 hR hε
    exact h2 (sub_eq_zero.1 (h1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)))
  · exact .inr (hlt _ _ h)

lemma finite_lead (S m dn : ℕ) (lam : ℤ) (x : ℝ) : {q | IsFixedRecord S q ∧ lead m dn lam q ≤ x}.Finite := by
  refine (((finite_Iic ⌊x⌋₊).prod (finite_Iic ⌊x⌋₊))).subset fun q hq => ?_
  obtain ⟨hq, hx⟩ := hq
  have h1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  have h2 := le_target (m := m) (dn := dn) (lam := lam) q
  have h3 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  rw [lead] at hx
  exact ⟨Nat.le_floor (by nlinarith), Nat.le_floor (by nlinarith)⟩

lemma infinite_record (hS : 0 < S) : Infinite {q // IsFixedRecord S q} :=
  Infinite.of_injective (fun j : ℕ => (⟨(S, j), hS, le_rfl, rfl⟩ : {q // IsFixedRecord S q})) fun a b h => congrArg (fun q => q.1.2) h

/-- The numbering of the records in the eventual order of their predictions. -/
theorem exists_records (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) : ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧
    (Monotone fun i => lead m dn lam (e i)) ∧ ∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j := by
  have := infinite_record hS
  exact exists_numbering (α := {q // IsFixedRecord S q}) (Y := fun L q => pred S m dn lam L q) (β := fun q => lead m dn lam q)
    (fun x => ((finite_lead S m dn lam x).preimage Subtype.val_injective.injOn).subset fun q hq => ⟨q.2, hq⟩)
    (fun q => tendsto_pred q.1) fun q q' h => sep_records hn hpar q.2 q'.2 fun h' => h (Subtype.ext h')

lemma tendsto_lead {e : ℕ → {q // IsFixedRecord S q}} (he : Function.Bijective e) (hm : Monotone fun i => lead m dn lam (e i)) :
    Tendsto (fun i => lead m dn lam (e i)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hm fun x => ?_
  by_contra! h
  have h1 : (range fun i => (e i : ℕ × ℕ)).Finite := (finite_lead S m dn lam x).subset (by
    rintro _ ⟨i, rfl⟩
    exact ⟨(e i).2, (h i).le⟩)
  exact (infinite_range_of_injective (Subtype.val_injective.comp he.1)) h1

/-- The leading level is the one of the record number `i`. -/
theorem leadingLevel_eq {e : ℕ → {q // IsFixedRecord S q}} (he : Function.Bijective e) (hm : Monotone fun i => lead m dn lam (e i)) (i : ℕ) :
    2 * Real.pi * leadingLevel S m dn lam i = lead m dn lam (e i) := by
  have hpi := Real.two_pi_pos
  have hle : ∀ q q' : ℕ × ℕ, leading m dn lam q ≤ leading m dn lam q' ↔ lead m dn lam q ≤ lead m dn lam q' := fun q q' => by
    rw [lead_eq, lead_eq, mul_le_mul_iff_right₀ hpi]
  have h : leadingLevel S m dn lam i = leading m dn lam (e i) := by
    refine sInf_encard (e := fun k => (e k : ℕ × ℕ)) (Subtype.val_injective.comp he.1) (fun x hx k hk => ⟨(e k).2, ((hle _ _).2 (hm hk)).trans hx⟩) fun x hx q hq => ?_
    obtain ⟨k, hk⟩ := he.2 ⟨q, hq.1⟩
    have hk : (e k : ℕ × ℕ) = q := by rw [hk]
    refine ⟨k, ?_, hk⟩
    by_contra h2
    have h3 := (hle _ _).2 (hm (not_lt.1 (mem_Iio.not.1 h2)))
    exact absurd (h3.trans ((congrArg _ hk).trans_le hq.2)) (not_le.2 hx)
  rw [h, lead_eq]

/-- The number `i` among the predictions is the one of the record number `i`. -/
theorem predictedLevel_eq {e : ℕ → {q // IsFixedRecord S q}} (he : Function.Bijective e) (hm : Monotone fun i => lead m dn lam (e i))
    (hsep : ∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) (i : ℕ) :
    ∀ᶠ L in atTop, predictedLevel S m dn lam (Real.exp L) i = pred S m dn lam L (e i) := by
  have hlead : ∀ q : ℕ × ℕ, leading m dn lam q ≤ leadingLevel S m dn lam i ↔ lead m dn lam q ≤ lead m dn lam (e i) := fun q => by
    rw [← leadingLevel_eq he hm i, lead_eq, mul_le_mul_iff_right₀ Real.two_pi_pos]
  have hfin := finite_lead S m dn lam (lead m dn lam (e i))
  have h1 := (Filter.eventually_all_finite hfin).2 fun q _ => pred_spec (S := S) (m := m) (dn := dn) (lam := lam) q
  have hfin' : {k | lead m dn lam (e k) ≤ lead m dn lam (e i)}.Finite :=
    (hfin.preimage (Subtype.val_injective.comp he.1).injOn).subset fun k hk => ⟨(e k).2, hk⟩
  have h2 : ∀ᶠ L in atTop, ∀ k ∈ {k | lead m dn lam (e k) ≤ lead m dn lam (e i)},
      (k < i → pred S m dn lam L (e k) < pred S m dn lam L (e i)) ∧ (i < k → pred S m dn lam L (e i) < pred S m dn lam L (e k)) :=
    (Filter.eventually_all_finite hfin').2 fun k _ =>
      (Filter.eventually_imp_distrib_left.2 fun h => (hsep k i h).lt).and (Filter.eventually_imp_distrib_left.2 fun h => (hsep i k h).lt)
  filter_upwards [h1, h2] with L h3 h4
  have hle : ∀ k ≤ i, lead m dn lam (e k) ≤ lead m dn lam (e i) := fun k hk => hm hk
  refine sInf_encard (e := fun k => (e k : ℕ × ℕ)) (Subtype.val_injective.comp he.1) (fun x hx k hk => ?_) fun x hx q hq => ?_
  · refine ⟨(e k).2, (hlead _).2 (hle k hk), _, ?_, (h3 _ ⟨(e k).2, hle k hk⟩).1⟩
    rcases hk.lt_or_eq with h | rfl
    · exact ((h4 k (hle k hk)).1 h).le.trans hx
    · exact hx
  · obtain ⟨h5, h6, y, h7, h8⟩ := hq
    rw [hlead] at h6
    obtain ⟨k, hk⟩ := he.2 ⟨q, h5⟩
    have hk : (e k : ℕ × ℕ) = q := by rw [hk]
    subst hk
    refine ⟨k, ?_, rfl⟩
    rw [(h3 _ ⟨h5, h6⟩).2 y h8] at h7
    by_contra hik
    rcases (not_lt.1 (mem_Iio.not.1 hik)).lt_or_eq with h | rfl
    · exact absurd ((h4 k h6).2 h) (not_lt.2 (h7.trans hx.le))
    · exact absurd hx (not_lt.2 h7)

end TwoReflections.Count
