/-
The approximate levels of different records separate by a power of `1 / L`; the first theorem on the approximate levels, and the numbering of the
records in the eventual order.
-/
import PhaseRule.RuleRoot

namespace PhaseRule.Rule

open Filter Topology Set FreeEnd

variable {m dn : ℕ} {lam : ℤ}

/-- `2r φ_r(y / 2r)`. -/
noncomputable def germ (m dn : ℕ) (lam : ℤ) (R : ℕ) (y : ℝ) : ℝ := R * phase (triple m dn lam) (R / 2) (y / R)

lemma germ_analytic (R : ℕ) : AnalyticAt ℝ (germ m dn lam R) 0 := by
  obtain ⟨g, h1, -, h3, -⟩ := PhaseAux.exists_odd_extension (triple m dn lam) (R / 2)
  have h4 : germ m dn lam R = fun y : ℝ => (R : ℝ) * g (y / R) := funext fun y => by rw [germ, h3]
  rw [h4]
  exact analyticAt_const.mul (AnalyticAt.comp (g := g) (f := fun y : ℝ => y / R) (h1 _) (by fun_prop))

/-- The equation of the approximate level, for the level itself. -/
lemma approx_germ {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∀ᶠ L in atTop, L * approx m dn lam L q + germ m dn lam q.1 (approx m dn lam L q) = beta m dn lam q := by
  obtain ⟨M, -, h⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  filter_upwards [h] with L hs
  obtain ⟨p, -, h1, h2, -⟩ := hs
  have hR : (q.1 : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne'
  rw [beta_eq, ← h2, h1, germ, mul_div_cancel_left₀ _ hR]
  ring

theorem sep_records (hpar : (lam - dn) % 2 = 0) {q q' : ℕ × ℕ} (hq : IsRecord dn q) (hq' : IsRecord dn q') (hne : q ≠ q') :
    Sep (approx m dn lam) q q' ∨ Sep (approx m dn lam) q' q := by
  have hlt : ∀ q q' : ℕ × ℕ, beta m dn lam q < beta m dn lam q' → Sep (approx m dn lam) q q' := fun q q' h => by
    refine ⟨1, (beta m dn lam q' - beta m dn lam q) / 2, by linarith, ?_⟩
    have h1 := (tendsto_approx (m := m) (dn := dn) (lam := lam) q').sub (tendsto_approx (m := m) (dn := dn) (lam := lam) q)
    filter_upwards [h1.eventually_const_lt (show (beta m dn lam q' - beta m dn lam q) / 2 < beta m dn lam q' - beta m dn lam q by linarith),
      eventually_gt_atTop 0] with L h2 h3
    rw [pow_one, ← le_sub_iff_add_le', div_le_iff₀ h3]
    linarith
  rcases lt_trichotomy (beta m dn lam q) (beta m dn lam q') with h | h | h
  · exact .inl (hlt _ _ h)
  · have hR : q.1 ≠ q'.1 := fun hR => by
      rw [beta, beta, ← hR] at h
      have h1 : (0 : ℝ) < Real.pi * q.1 := mul_pos Real.pi_pos (by exact_mod_cast hq.1)
      have h2 := mul_left_cancel₀ h1.ne' h
      exact hne (Prod.ext hR (by exact_mod_cast (show (q.2 : ℝ) = q'.2 by linarith)))
    refine sep_of_germs (germ_analytic (m := m) (dn := dn) (lam := lam) q.1) (germ_analytic (m := m) (dn := dn) (lam := lam) q'.1) (fun hev => ?_)
      (beta_pos hq) (approx_germ hq) (h ▸ approx_germ hq') (tendsto_approx q) (h ▸ tendsto_approx q')
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨y, hy, h2⟩ := phase_germs (m := m) hpar hq.1 hq'.1 hq.2 hq'.2 hR hε
    exact h2 (sub_eq_zero.1 (h1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)))
  · exact .inr (hlt _ _ h)

theorem approx_unique_aux (hpar : (lam - dn) % 2 = 0) (x : ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀,
    (∀ q, IsRecord dn q → beta m dn lam q ≤ x → ∃! y, IsApprox m dn lam L q y) ∧
      ∀ q q' y, IsRecord dn q → IsRecord dn q' → beta m dn lam q ≤ x → beta m dn lam q' ≤ x → IsApprox m dn lam L q y →
        IsApprox m dn lam L q' y → q = q' := by
  have hfin := finite_beta (m := m) (dn := dn) (lam := lam) x
  have h1 := (Filter.eventually_all_finite hfin).2 fun q _ => approx_spec (m := m) (dn := dn) (lam := lam) q
  have h2 : ∀ᶠ L in atTop, ∀ q ∈ {q | IsRecord dn q ∧ beta m dn lam q ≤ x}, ∀ q' ∈ {q | IsRecord dn q ∧ beta m dn lam q ≤ x}, q ≠ q' →
      approx m dn lam L q ≠ approx m dn lam L q' := by
    refine (Filter.eventually_all_finite hfin).2 fun q hq => (Filter.eventually_all_finite hfin).2 fun q' hq' => ?_
    by_cases h : q = q'
    · exact Eventually.of_forall fun L h' => absurd h h'
    · rcases sep_records (m := m) hpar hq.1 hq'.1 h with h3 | h3
      · exact h3.lt.mono fun L h4 _ => h4.ne
      · exact h3.lt.mono fun L h4 _ => h4.ne'
  obtain ⟨L₀, h3⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨L₀, fun L hL => ⟨fun q hq hx => ⟨_, ((h3 L hL).1 q ⟨hq, hx⟩).1, ((h3 L hL).1 q ⟨hq, hx⟩).2⟩, ?_⟩⟩
  intro q q' y hq hq' hx hx' hy hy'
  by_contra hne
  refine (h3 L hL).2 q ⟨hq, hx⟩ q' ⟨hq', hx'⟩ hne ?_
  rw [← ((h3 L hL).1 q ⟨hq, hx⟩).2 y hy, ← ((h3 L hL).1 q' ⟨hq', hx'⟩).2 y hy']

/-- The numbering of the records in the eventual order of their approximate levels. -/
theorem exists_records (hpar : (lam - dn) % 2 = 0) : ∃ e : ℕ → {q // IsRecord dn q}, Function.Bijective e ∧
    (Monotone fun i => beta m dn lam (e i)) ∧ ∀ i j, i < j → Sep (fun L k => approx m dn lam L (e k)) i j := by
  have := infinite_record dn
  exact exists_numbering (α := {q // IsRecord dn q}) (Y := fun L q => approx m dn lam L q) (β := fun q => beta m dn lam q)
    (fun x => ((finite_beta x).preimage Subtype.val_injective.injOn).subset fun q hq => ⟨q.2, hq⟩)
    (fun q => tendsto_approx q.1) fun q q' h => sep_records hpar q.2 q'.2 fun h' => h (Subtype.ext h')

/-- The number `i` among the approximate levels is the one of the record number `i`. -/
theorem approxLevel_eq {e : ℕ → {q // IsRecord dn q}} (he : Function.Bijective e) (hm : Monotone fun i => beta m dn lam (e i))
    (hsep : ∀ i j, i < j → Sep (fun L k => approx m dn lam L (e k)) i j) (i : ℕ) :
    ∀ᶠ L in atTop, approxLevel m dn lam L i = approx m dn lam L (e i) := by
  have hfin := finite_beta (m := m) (dn := dn) (lam := lam) (endLevel m dn lam i)
  have h1 := (Filter.eventually_all_finite hfin).2 fun q _ => approx_spec (m := m) (dn := dn) (lam := lam) q
  have hfin' : {k | beta m dn lam (e k) ≤ endLevel m dn lam i}.Finite :=
    (hfin.preimage (Subtype.val_injective.comp he.1).injOn).subset fun k hk => ⟨(e k).2, hk⟩
  have h2 : ∀ᶠ L in atTop, ∀ k ∈ {k | beta m dn lam (e k) ≤ endLevel m dn lam i},
      (k < i → approx m dn lam L (e k) < approx m dn lam L (e i)) ∧ (i < k → approx m dn lam L (e i) < approx m dn lam L (e k)) :=
    (Filter.eventually_all_finite hfin').2 fun k _ =>
      (Filter.eventually_imp_distrib_left.2 fun h => (hsep k i h).lt).and (Filter.eventually_imp_distrib_left.2 fun h => (hsep i k h).lt)
  filter_upwards [h1, h2] with L h3 h4
  have hle : ∀ k ≤ i, beta m dn lam (e k) ≤ endLevel m dn lam i := fun k hk => (hm hk).trans_eq (endLevel_eq he hm i).symm
  refine sInf_encard (e := fun k => (e k : ℕ × ℕ)) (Subtype.val_injective.comp he.1) (fun x hx k hk => ?_) fun x hx q hq => ?_
  · refine ⟨(e k).2, hle k hk, _, ?_, (h3 _ ⟨(e k).2, hle k hk⟩).1⟩
    rcases hk.lt_or_eq with h | rfl
    · exact ((h4 k (hle k hk)).1 h).le.trans hx
    · exact hx
  · obtain ⟨h5, h6, y, h7, h8⟩ := hq
    obtain ⟨k, hk⟩ := he.2 ⟨q, h5⟩
    have hk : (e k : ℕ × ℕ) = q := by rw [hk]
    subst hk
    refine ⟨k, ?_, rfl⟩
    rw [(h3 _ ⟨h5, h6⟩).2 y h8] at h7
    by_contra hik
    rcases (not_lt.1 (mem_Iio.not.1 hik)).lt_or_eq with h | rfl
    · exact absurd ((h4 k h6).2 h) (not_lt.2 (h7.trans hx.le))
    · exact absurd hx (not_lt.2 h7)

end PhaseRule.Rule
