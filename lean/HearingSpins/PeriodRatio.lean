/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Theorem 3.1: the exact length derivative.
-/
import HearingSpins.PeriodDefs
import HearingSpins.PeriodDeriv
import PhaseRule.ConnectionAssemble

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

variable {n lam ρ : ℝ} {m : ℕ} {E κ : ℂ} {f g : ℂ → ℂ}

theorem avg_congr {D D' : ℂ → ℂ} (h : EqOn D D' RH) : avg D 2 = avg D' 2 := intervalIntegral.integral_congr fun t _ => h (line_mem t)

theorem avg_smul (a : ℂ) (D : ℂ → ℂ) : avg (fun w => a * D w) 2 = a * avg D 2 := intervalIntegral.integral_const_mul _ _

theorem ne_of_data (h : (f ((1 : ℝ) : ℂ), deriv f ((1 : ℝ) : ℂ)) ≠ 0) : ∃ w ∈ RH, f w ≠ 0 := by
  by_contra! h0
  refine h (Prod.mk_eq_zero.2 ⟨h0 _ (real_mem one_pos), ?_⟩)
  rw [deriv_eqOn (f := f) (g := fun _ => (0 : ℂ)) (fun w hw => h0 w hw) (real_mem one_pos)]
  exact deriv_const _ _

theorem norm_mu (hκ : κ.im ≠ 0) : ‖exp (Real.pi * I * κ)‖ ≠ 1 := by
  rw [norm_exp, Ne, Real.exp_eq_one_iff]
  simp [hκ, Real.pi_pos.ne']

theorem mu_mul (κ : ℂ) : exp (Real.pi * I * κ) * exp (-(Real.pi * I * κ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- The ratio is the same for all pairs of solutions with the given multipliers. -/
theorem ratio_unique (hκ : κ.im ≠ 0) {b b' B B' : ℂ} (hf : IsSol m n lam ρ E f) (hg : IsSol m n lam ρ E g) (mf : HasMultiplier (exp (Real.pi * I * κ)) f)
    (mg : HasMultiplier (exp (-(Real.pi * I * κ))) g) (sf : SingularAt m f b) (sg : SingularAt m g b') (gf : GrowsLike lam ρ f B) (gg : GrowsLike lam ρ g B')
    (hf0 : (f ((1 : ℝ) : ℂ), deriv f ((1 : ℝ) : ℂ)) ≠ 0) (hg0 : (g ((1 : ℝ) : ℂ), deriv g ((1 : ℝ) : ℂ)) ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (hB' : B' ≠ 0) (y : ℂ) :
    IsRatio m n lam ρ E κ y ↔ y = B / b / (B' / b') := by
  constructor
  · rintro ⟨F, G, c, c', C, C', sF, sG, mF, mG, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    obtain ⟨a, ha⟩ := mult_prop (mu_mul κ) (norm_mu hκ) hf sF hg mf mF mg hf0 hg0
    obtain ⟨a', ha'⟩ := mult_prop (by rw [mul_comm]; exact mu_mul κ) (norm_ne_swap (mu_mul κ) (norm_mu hκ)) hg sG hf mg mG mf hg0 hf0
    have e1 : c = a * b := tendsto_nhds_unique h1 (SingularAt.eqOn (f := fun w => a * f w) ((sf.const_mul a).congr fun x => (mul_div_assoc _ _ _).symm) ha)
    have e2 : c' = a' * b' := tendsto_nhds_unique h2 (SingularAt.eqOn (f := fun w => a' * g w) ((sg.const_mul a').congr fun x => (mul_div_assoc _ _ _).symm) ha')
    have e3 : C = a * B := tendsto_nhds_unique h3 (GrowsLike.eventually (f := fun w => a * f w) (X := 0) ((gf.const_mul a).congr fun x => (mul_div_assoc _ _ _).symm)
      fun x hx => ha (real_mem hx))
    have e4 : C' = a' * B' := tendsto_nhds_unique h4 (GrowsLike.eventually (f := fun w => a' * g w) (X := 0) ((gg.const_mul a').congr fun x => (mul_div_assoc _ _ _).symm)
      fun x hx => ha' (real_mem hx))
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (e1 ▸ h5)
    have ha0' : a' ≠ 0 := left_ne_zero_of_mul (e2 ▸ h6)
    rw [e1, e2, e3, e4]
    field_simp
  · rintro rfl
    exact ⟨f, g, b, b', B, B', hf, hg, mf, mg, sf, sg, gf, gg, hb, hb', hB', rfl⟩

theorem trace_mu {q : ℂ} (h : q = 2 * cos (Real.pi * κ)) : q = exp (Real.pi * I * κ) + exp (-(Real.pi * I * κ)) := by
  rw [h, two_cos, show (Real.pi * κ * I : ℂ) = Real.pi * I * κ by ring, show (-(Real.pi * κ) * I : ℂ) = -(Real.pi * I * κ) by ring]

/-- The quotient of the ratios at the two lengths, for two pairs of solutions. -/
theorem ratio_step (hκ : κ.im ≠ 0) (hρ : 0 < ρ) {E₁ : ℂ} {f₁ g₁ : ℂ → ℂ} {δ : ℝ} (hδ : |δ| ≤ 1 / 2)
    (hf : Sol (qL m n lam ρ E) f) (hg : Sol (qL m n lam ρ E) g) (mf : HasMultiplier (exp (Real.pi * I * κ)) f)
    (mg : HasMultiplier (exp (-(Real.pi * I * κ))) g) (hf0 : (f ((1 : ℝ) : ℂ), deriv f ((1 : ℝ) : ℂ)) ≠ 0) (hg0 : (g ((1 : ℝ) : ℂ), deriv g ((1 : ℝ) : ℂ)) ≠ 0)
    (hf₁ : Sol (qL m n lam (ρ * Real.exp δ) E₁) f₁) (hg₁ : Sol (qL m n lam (ρ * Real.exp δ) E₁) g₁) (mf₁ : HasMultiplier (exp (Real.pi * I * κ)) f₁)
    (mg₁ : HasMultiplier (exp (-(Real.pi * I * κ))) g₁) (hf₁0 : (f₁ ((1 : ℝ) : ℂ), deriv f₁ ((1 : ℝ) : ℂ)) ≠ 0) (hg₁0 : (g₁ ((1 : ℝ) : ℂ), deriv g₁ ((1 : ℝ) : ℂ)) ≠ 0) :
    ∃ r r₁ : ℂ, r ≠ 0 ∧ (∀ y, IsRatio m n lam ρ E κ y ↔ y = r) ∧ (∀ y, IsRatio m n lam (ρ * Real.exp δ) E₁ κ y ↔ y = r₁) ∧
      r₁ * (avg (fun w => g₁ (w - δ) * f w) 2 * avg (fun w => f₁ w * g w) 2) = r * (avg (fun w => f₁ (w - δ) * g w) 2 * avg (fun w => g₁ w * f w) 2) := by
  have hμμ := mu_mul κ
  have hμ1 := norm_mu hκ
  obtain ⟨F, G, b, b', B, B', eF, eG, P, hb, hb', hB, hB', s1, s2, s3, s4⟩ := full_pair hρ hμμ hμ1 hf hg mf mg (ne_of_data hf0) (ne_of_data hg0)
  obtain ⟨F₁, G₁, b₁, b₁', B₁, B₁', eF₁, eG₁, P₁, hb₁, hb₁', hB₁, hB₁', t1, t2, t3, t4⟩ :=
    full_pair (by positivity) hμμ hμ1 hf₁ hg₁ mf₁ mg₁ (ne_of_data hf₁0) (ne_of_data hg₁0)
  have tr : ∀ {ρ' : ℝ} {u v : ℂ → ℂ} {c : ℂ}, GrowsLike lam ρ' u c → EqOn u v RH → GrowsLike lam ρ' v c := fun h h' =>
    GrowsLike.eventually (X := 0) h fun x hx => (h' (real_mem hx)).symm
  refine ⟨B / b / (B' / b'), B₁ / b₁ / (B₁' / b₁'), by positivity, ratio_unique hκ hf hg mf mg (SingularAt.eqOn s1 eF.symm) (SingularAt.eqOn s2 eG.symm) (tr s3 eF) (tr s4 eG) hf0 hg0 hb hb' hB',
    ratio_unique hκ hf₁ hg₁ mf₁ mg₁ (SingularAt.eqOn t1 eF₁.symm) (SingularAt.eqOn t2 eG₁.symm) (tr t3 eF₁) (tr t4 eG₁) hf₁0 hg₁0 hb₁ hb₁' hB₁', ?_⟩
  obtain ⟨h1, h2⟩ := ratio_formula (s := 2) hρ hμμ hμ1 P P₁ hb hb' hb₁ hb₁' hB hB' hB₁ hB₁' s1 s2 t1 t2 s3 s4 t3 t4 (by linarith)
  have hsl : ∀ t : ℝ, ((2 : ℝ) : ℂ) + t * I - δ ∈ RH := fun t => by
    have := slide_mem t δ 1 ⟨zero_le_one, le_rfl⟩
    rwa [cut_eq hδ, ofReal_one, one_mul] at this
  have c1 : avg (fun w => F₁ w * G w) 2 = avg (fun w => f₁ w * g w) 2 := avg_congr fun w hw => by rw [eF₁ hw, eG hw]
  have c2 : avg (fun w => F w * G₁ w) 2 = avg (fun w => g₁ w * f w) 2 := avg_congr fun w hw => by rw [eF hw, eG₁ hw, mul_comm]
  have c3 : avg (fun w => F₁ (w - δ) * G w) 2 = avg (fun w => f₁ (w - δ) * g w) 2 := intervalIntegral.integral_congr fun t _ => by
    simp only; rw [eF₁ (hsl t), eG (line_mem t)]
  have c4 : avg (fun w => F w * G₁ (w - δ)) 2 = avg (fun w => g₁ (w - δ) * f w) 2 := intervalIntegral.integral_congr fun t _ => by
    simp only; rw [eG₁ (hsl t), eF (line_mem t), mul_comm]
  rw [c1, c2] at h1
  rw [c3, c4] at h2
  field_simp
  linear_combination (-(avg (fun w => f₁ w * g w) 2 * (b * b₁'))) * h2 + avg (fun w => f₁ (w - δ) * g w) 2 * (B * B₁') * h1

/-- **Theorem 3.1**, the exact length derivative. -/
theorem length (hκ : κ.im ≠ 0) {L : ℝ} {E : ℂ → ℝ → ℂ} (hE : ContinuousAt (fun q : ℂ × ℝ => E q.1 q.2) (κ, L))
    (htr : ∀ᶠ q : ℂ × ℝ in 𝓝 (κ, L), periodTrace m n lam (Real.exp (-q.2)) (E q.1 q.2) = 2 * cos (Real.pi * q.1))
    (hne : deriv (periodTrace m n lam (Real.exp (-L))) (E κ L) ≠ 0) :
    ∃ (E' : ℂ) (R : ℝ → ℂ), HasDerivAt (fun z => E z L) E' κ ∧ R L ≠ 0 ∧ HasDerivAt R (2 * E' * R L) L ∧
      ∀ᶠ x in 𝓝 L, ∀ y, IsRatio m n lam (Real.exp (-x)) (E κ x) κ y ↔ y = R x := by
  set μ := exp (Real.pi * I * κ) with hμ
  set μ' := exp (-(Real.pi * I * κ)) with hμ'
  have hμμ : μ * μ' = 1 := mu_mul κ
  have hμ1 : ‖μ‖ ≠ 1 := norm_mu hκ
  have hμ1' := norm_ne_swap hμμ hμ1
  have hμμ' : μ' * μ = 1 := by rw [mul_comm]; exact hμμ
  have hnemu := ne_of_norm hμμ hμ1
  -- the path of the parameters
  let p : ℝ → ℝ × ℂ := fun x => (Real.exp (-x), E κ x)
  have hEx : ContinuousAt (fun x : ℝ => E κ x) L := ContinuousAt.comp (f := fun x : ℝ => (κ, x)) (g := fun q : ℂ × ℝ => E q.1 q.2) hE (by fun_prop)
  have hEz : ContinuousAt (fun z : ℂ => E z L) κ := ContinuousAt.comp (f := fun z : ℂ => (z, L)) (g := fun q : ℂ × ℝ => E q.1 q.2) hE (by fun_prop)
  have hp : ContinuousAt p L := ContinuousAt.prodMk (by fun_prop) hEx
  have htx : ∀ᶠ x in 𝓝 L, TR m n lam one_pos (p x).1 (p x).2 = μ + μ' :=
    ((show ContinuousAt (fun x : ℝ => (κ, x)) L by fun_prop).eventually htr).mono fun x hx => trace_mu hx
  have htz : ∀ᶠ z in 𝓝 κ, TR m n lam one_pos (Real.exp (-L)) (E z L) = 2 * cos (Real.pi * z) :=
    (show ContinuousAt (fun z : ℂ => (z, L)) κ by fun_prop).eventually htr
  -- the solutions
  obtain ⟨e, he⟩ := exists_dir (m := m) (n := n) (lam := lam) hnemu htx.self_of_nhds
  obtain ⟨d, hd⟩ := exists_dir (m := m) (n := n) (lam := lam) hnemu.symm (htx.self_of_nhds.trans (add_comm _ _))
  let f : ℝ × ℂ → ℂ → ℂ := fun q => eig m n lam e (q, μ')
  let g : ℝ × ℂ → ℂ → ℂ := fun q => eig m n lam d (q, μ)
  have cf : Cont f := ⟨(eig_cont m n lam e).1.comp (f := fun q : (ℝ × ℂ) × ℂ => ((q.1, μ'), q.2)) (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩,
    (eig_cont m n lam e).2.comp (f := fun q : (ℝ × ℂ) × ℂ => ((q.1, μ'), q.2)) (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩⟩
  have cg : Cont g := ⟨(eig_cont m n lam d).1.comp (f := fun q : (ℝ × ℂ) × ℂ => ((q.1, μ), q.2)) (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩,
    (eig_cont m n lam d).2.comp (f := fun q : (ℝ × ℂ) × ℂ => ((q.1, μ), q.2)) (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩⟩
  have sf : ∀ q, Sol (qL m n lam q.1 q.2) (f q) := fun q => eig_sol e (q, μ')
  have sg : ∀ q, Sol (qL m n lam q.1 q.2) (g q) := fun q => eig_sol d (q, μ)
  have mf : ∀ q : ℝ × ℂ, TR m n lam one_pos q.1 q.2 = μ + μ' → HasMultiplier μ (f q) := fun q hq => eig_mult hμμ hq
  have mg : ∀ q : ℝ × ℂ, TR m n lam one_pos q.1 q.2 = μ + μ' → HasMultiplier μ' (g q) := fun q hq => eig_mult hμμ' (hq.trans (add_comm _ _))
  have hpL : (((Real.exp (-L), E κ L), μ') : (ℝ × ℂ) × ℂ) = (p L, μ') := rfl
  have nf : ∀ᶠ x in 𝓝 L, (f (p x) ((1 : ℝ) : ℂ), deriv (f (p x)) ((1 : ℝ) : ℂ)) ≠ 0 := by
    obtain ⟨c1, c2⟩ := cf.at (real_mem one_pos)
    refine ((c1.prodMk c2).continuousAt.comp hp).eventually_ne ?_
    show (eig m n lam e (p L, μ') ((1 : ℝ) : ℂ), deriv (eig m n lam e (p L, μ')) ((1 : ℝ) : ℂ)) ≠ 0
    rw [(eig_data e (p L, μ')).1, (eig_data e (p L, μ')).2]; exact he
  have ng : ∀ᶠ x in 𝓝 L, (g (p x) ((1 : ℝ) : ℂ), deriv (g (p x)) ((1 : ℝ) : ℂ)) ≠ 0 := by
    obtain ⟨c1, c2⟩ := cg.at (real_mem one_pos)
    refine ((c1.prodMk c2).continuousAt.comp hp).eventually_ne ?_
    show (eig m n lam d (p L, μ) ((1 : ℝ) : ℂ), deriv (eig m n lam d (p L, μ)) ((1 : ℝ) : ℂ)) ≠ 0
    rw [(eig_data d (p L, μ)).1, (eig_data d (p L, μ)).2]; exact hd
  -- the solutions at `L`
  set f₀ := f (p L) with hf₀
  set g₀ := g (p L) with hg₀
  have tL := htx.self_of_nhds
  have hq := qL_diff m n lam (p L).1 (p L).2
  have h2 := real_mem two_pos
  have hW := wronskian_ne_zero hq (sf (p L)) (sg (p L)) (mf _ tL) (mg _ tL) hnemu h2
    (data_ne hq (sf (p L)) (real_mem one_pos) h2 nf.self_of_nhds) (data_ne hq (sg (p L)) (real_mem one_pos) h2 ng.self_of_nhds)
  obtain ⟨E', hE', hEA⟩ := energy_deriv hκ (Ek := fun z => E z L) hEz htz hne e (sg (p L)) (mg _ tL)
  set W := deriv f₀ ((2 : ℝ) : ℂ) * g₀ ((2 : ℝ) : ℂ) - f₀ ((2 : ℝ) : ℂ) * deriv g₀ ((2 : ℝ) : ℂ) with hWdef
  have hW0 : W ≠ 0 := fun h => hW (by linear_combination -h)
  set A := avg (fun w => f₀ w * g₀ w) 2 with hA
  replace hEA : E' * A = Real.pi * W := hEA
  have hA0 : A ≠ 0 := by
    intro h; rw [h, mul_zero] at hEA
    exact mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hW0 hEA.symm
  -- the ratio as a function
  let R : ℝ → ℂ := fun x => Classical.epsilon fun y => IsRatio m n lam (Real.exp (-x)) (E κ x) κ y
  have hR : ∀ {x : ℝ} {r : ℂ}, (∀ y, IsRatio m n lam (Real.exp (-x)) (E κ x) κ y ↔ y = r) → R x = r := fun {x r} h =>
    (h _).1 (Classical.epsilon_spec (p := fun y => IsRatio m n lam (Real.exp (-x)) (E κ x) κ y) ⟨r, (h r).2 rfl⟩)
  have near : ∀ᶠ x in 𝓝 L, |L - x| ≤ 1 / 2 := by
    have : Tendsto (fun x : ℝ => |L - x|) (𝓝 L) (𝓝 |L - L|) := (continuous_const.sub continuous_id).abs.continuousAt
    rw [sub_self, abs_zero] at this
    exact (this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun x hx => hx.le
  have step : ∀ᶠ x in 𝓝 L, R L ≠ 0 ∧ (∀ y, IsRatio m n lam (Real.exp (-x)) (E κ x) κ y ↔ y = R x) ∧
      R x * (avg (fun w => g (p x) (w - (L - x : ℝ)) * f₀ w) 2 * avg (fun w => f (p x) w * g₀ w) 2) =
        R L * (avg (fun w => f (p x) (w - (L - x : ℝ)) * g₀ w) 2 * avg (fun w => g (p x) w * f₀ w) 2) := by
    filter_upwards [htx, nf, ng, near] with x a1 a2 a3 a4
    have hex : Real.exp (-L) * Real.exp (L - x) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
    obtain ⟨r, r₁, b0, b1, b2, b3⟩ := ratio_step (m := m) (n := n) (lam := lam) (E := E κ L) (E₁ := E κ x) hκ (Real.exp_pos (-L)) a4 (sf (p L)) (sg (p L)) (mf _ tL) (mg _ tL)
      nf.self_of_nhds ng.self_of_nhds (by rw [hex]; exact sf (p x)) (by rw [hex]; exact sg (p x)) (mf _ a1) (mg _ a1) a2 a3
    rw [hex] at b2
    rw [hR b1, hR b2]
    exact ⟨b0, b2, b3⟩
  refine ⟨E', R, hE', step.self_of_nhds.1, ?_, step.mono fun x hx => hx.2.1⟩
  -- the limit
  have c0f := (sf (p L)).1.continuousOn
  have c0g := (sg (p L)).1.continuousOn
  obtain ⟨J, j1, j2, j3⟩ := slide_limit cf (fun q => (sf q).1) c0g
  obtain ⟨K, k1, k2, k3⟩ := slide_limit cg (fun q => (sg q).1) c0f
  have hpd : ContinuousAt (fun x : ℝ => (p x, L - x)) L := hp.prodMk (by fun_prop)
  have lJ : Tendsto (fun x => J (p x, L - x)) (𝓝 L) (𝓝 (J (p L, 0))) := by
    have := (j1.continuousAt (x := (p L, L - L))).comp (f := fun x : ℝ => (p x, L - x)) hpd
    simpa [ContinuousAt, Function.comp_def] using this
  have lK : Tendsto (fun x => K (p x, L - x)) (𝓝 L) (𝓝 (K (p L, 0))) := by
    have := (k1.continuousAt (x := (p L, L - L))).comp (f := fun x : ℝ => (p x, L - x)) hpd
    simpa [ContinuousAt, Function.comp_def] using this
  have l4 : Tendsto (fun x => avg (fun w => f (p x) w * g₀ w) 2) (𝓝 L) (𝓝 A) := (avg_cont cf c0g).continuousAt.comp hp
  have l2 : Tendsto (fun x => avg (fun w => g (p x) w * f₀ w) 2) (𝓝 L) (𝓝 A) := by
    have h3 : A = avg (fun w => g₀ w * f₀ w) 2 := avg_congr fun w _ => mul_comm _ _
    rw [h3]; exact (avg_cont cg c0f).continuousAt.comp hp
  have l3 : Tendsto (fun x => avg (fun w => g (p x) (w - (L - x : ℝ)) * f₀ w) 2) (𝓝 L) (𝓝 A) := by
    have h3 : Tendsto (fun x : ℝ => avg (fun w => g (p x) w * f₀ w) 2 + -((L - x : ℝ) : ℂ) * K (p x, L - x)) (𝓝 L) (𝓝 (A + -((L - L : ℝ) : ℂ) * K (p L, 0))) :=
      l2.add (Tendsto.mul ((by fun_prop : Continuous fun x : ℝ => -((L - x : ℝ) : ℂ)).tendsto L) lK)
    rw [sub_self, ofReal_zero, neg_zero, zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [near] with x hx
    rw [← k3 (p x) (L - x) hx]; ring
  have hconst : J (p L, 0) - K (p L, 0) = 2 * Real.pi * W := by
    rw [j2, k2]
    have i1 : Continuous fun t : ℝ => deriv f₀ (((2 : ℝ) : ℂ) + t * I) * g₀ (((2 : ℝ) : ℂ) + t * I) :=
      (((sf (p L)).1.deriv isOpen_RH).continuousOn.comp_continuous (by fun_prop) line_mem).mul (c0g.comp_continuous (by fun_prop) line_mem)
    have i2 : Continuous fun t : ℝ => deriv g₀ (((2 : ℝ) : ℂ) + t * I) * f₀ (((2 : ℝ) : ℂ) + t * I) :=
      (((sg (p L)).1.deriv isOpen_RH).continuousOn.comp_continuous (by fun_prop) line_mem).mul (c0f.comp_continuous (by fun_prop) line_mem)
    refine (intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)).symm.trans ?_
    have i3 : ∀ t : ℝ, deriv f₀ (((2 : ℝ) : ℂ) + t * I) * g₀ (((2 : ℝ) : ℂ) + t * I) - deriv g₀ (((2 : ℝ) : ℂ) + t * I) * f₀ (((2 : ℝ) : ℂ) + t * I) = W := fun t => by
      have := wronskian_const isOpen_RH convex_RH.isPreconnected (sf (p L)).1 (sg (p L)).1 (sf (p L)).2 (sg (p L)).2 (line_mem t) h2
      rw [hWdef]; linear_combination -this
    simp only [i3]
    simp
  have hval : 2 * E' * R L = R L * (J (p L, 0) * A - K (p L, 0) * A) / (A * A) := by
    rw [← sub_mul, hconst, mul_div_assoc, mul_div_mul_right _ _ hA0, eq_comm, mul_div_assoc', div_eq_iff hA0]
    linear_combination (-2 * R L) * hEA
  rw [hasDerivAt_iff_tendsto_slope, hval]
  have hlim := (((lJ.mul l2).sub (lK.mul l4)).const_mul (R L)).div (l3.mul l4) (mul_ne_zero hA0 hA0)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds step, nhdsWithin_le_nhds near, self_mem_nhdsWithin, nhdsWithin_le_nhds (l3.eventually_ne hA0), nhdsWithin_le_nhds (l4.eventually_ne hA0)] with
    x a1 a2 a3 a4 a5
  have a6 := j3 (p x) (L - x) a2
  have a7 := k3 (p x) (L - x) a2
  have a8 : ((x - L : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 a3)
  have a9 := a1.2.2
  simp only [Pi.div_apply]
  rw [slope_def_module, real_smul, ofReal_inv, div_eq_iff (mul_ne_zero a4 a5), inv_mul_eq_div, div_mul_eq_mul_div, eq_div_iff a8]
  have b1 : avg (fun w => f (p x) (w - (L - x : ℝ)) * g₀ w) 2 = avg (fun w => f (p x) w * g₀ w) 2 + ((x - L : ℝ) : ℂ) * J (p x, L - x) := by push_cast at a6 ⊢; linear_combination a6
  have b2 : avg (fun w => g (p x) (w - (L - x : ℝ)) * f₀ w) 2 = avg (fun w => g (p x) w * f₀ w) 2 + ((x - L : ℝ) : ℂ) * K (p x, L - x) := by push_cast at a7 ⊢; linear_combination a7
  rw [b1, b2] at a9
  rw [b2]
  linear_combination -a9

end HearingSpins.Period
