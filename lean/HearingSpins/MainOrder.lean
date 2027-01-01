/-
For Theorem 1.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the strict order of two levels, from the approximate levels where these
differ, and from the first exponentially small term for a reflected pair. The estimate of that term is the hypothesis `Second` here.
-/
import HearingSpins.MainBracket
import SixCoefficients.MainShape

namespace HearingSpins.MainOrder

open HalfStrip FixedDifferences FreeEnd PhaseRule PhaseRule.Rule Set Filter Topology
open SixCoefficients.MainLevel (Close)
open SixCoefficients.MainShape

/-- The bracket of Theorem 5.1. -/
noncomputable def br (m dn : ℕ) (lam : ℤ) (L : ℝ) (R : ℕ) (p : ℝ) : ℝ :=
  (1 / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1)).im -
    R / (L + phaseDeriv (triple m dn lam) (R / 2) p) * (((R : ℂ) / 2 + p * Complex.I) / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1) ^ 2).im

/-- The level `i` is given by the record `q` to second order. -/
def Second (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) (i : ℕ) : Prop := ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, ∃ p ∈ Ioo (0 : ℝ) 1,
  IsApprox m dn lam (len c) q (q.1 * p) ∧
    |sigma m (dn / 2) lam (Even dn) c i - (q.1 * p + c ^ 2 * (tau8 m dn lam / 8) * br m dn lam (len c) q.1 p)| ≤ C * c ^ 4 * len c ^ N

theorem exists_c₀ {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), P c) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, P c := by
  obtain ⟨c₀, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨c₀, h0, fun c hc => h1 hc⟩

/-- A power of `1 / L` between the approximate levels orders the levels. -/
theorem lt_of_gap {m dn m' dn' : ℕ} {lam lam' : ℤ} {q q' : ℕ × ℕ} {s s' : ℝ → ℝ} (hs : Close m dn lam q s) (hs' : Close m' dn' lam' q' s')
    (h : ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m dn lam L q + a / L ^ n ≤ approx m' dn' lam' L q') : ∀ᶠ c in 𝓝[>] (0 : ℝ), s c < s' c := by
  obtain ⟨N, C, h1⟩ := hs
  obtain ⟨N', C', h1'⟩ := hs'
  obtain ⟨n, a, ha, h2⟩ := h
  filter_upwards [h1, h1', len_atTop.eventually h2, len_atTop.eventually (eventually_small C N n (half_pos ha)),
    len_atTop.eventually (eventually_small C' N' n (half_pos ha)), len_atTop.eventually_gt_atTop 0] with c h3 h4 h5 h6 h7 h8
  have h9 : a / 2 / len c ^ n + a / 2 / len c ^ n = a / len c ^ n := by ring
  have := (abs_le.1 h3).2
  have := (abs_le.1 h4).1
  linarith

/-- Different leading numbers or different germs separate the approximate levels. -/
theorem gap_or {m dn m' dn' : ℕ} {lam lam' : ℤ} {q q' : ℕ × ℕ} (hq : IsRecord dn q) (hq' : IsRecord dn' q')
    (h : beta m dn lam q = beta m' dn' lam' q' → ¬∀ᶠ y in 𝓝 (0 : ℝ), germ m dn lam q.1 y - germ m' dn' lam' q'.1 y = 0) :
    (∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m dn lam L q + a / L ^ n ≤ approx m' dn' lam' L q') ∨
      ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m' dn' lam' L q' + a / L ^ n ≤ approx m dn lam L q := by
  have hlt : ∀ {m dn m' dn' : ℕ} {lam lam' : ℤ} {q q' : ℕ × ℕ}, beta m dn lam q < beta m' dn' lam' q' →
      ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m dn lam L q + a / L ^ n ≤ approx m' dn' lam' L q' := fun {m dn m' dn' lam lam' q q'} h => by
    refine ⟨1, (beta m' dn' lam' q' - beta m dn lam q) / 2, by linarith, ?_⟩
    have h1 := (tendsto_approx (m := m') (dn := dn') (lam := lam') q').sub (tendsto_approx (m := m) (dn := dn) (lam := lam) q)
    filter_upwards [h1.eventually_const_lt (show (beta m' dn' lam' q' - beta m dn lam q) / 2 < beta m' dn' lam' q' - beta m dn lam q by linarith),
      eventually_gt_atTop 0] with L h2 h3
    rw [pow_one, ← le_sub_iff_add_le', div_le_iff₀ h3]
    linarith
  rcases lt_trichotomy (beta m dn lam q) (beta m' dn' lam' q') with h1 | h1 | h1
  · exact .inl (hlt h1)
  · exact sep_of_germs (germ_analytic q.1) (germ_analytic q'.1) (h h1) (beta_pos hq) (approx_germ hq) (h1 ▸ approx_germ hq') (tendsto_approx q)
      (h1 ▸ tendsto_approx q')
  · exact .inr (hlt h1)

/-- Equal germs give the frequency and the differences. -/
theorem of_germs {m dn m' dn' : ℕ} {lam lam' : ℤ} {q q' : ℕ × ℕ} (hpar : (lam - dn) % 2 = 0) (hpar' : (lam' - dn') % 2 = 0) (hq : IsRecord dn q)
    (hq' : IsRecord dn' q') (h : ∀ᶠ y in 𝓝 (0 : ℝ), germ m dn lam q.1 y - germ m' dn' lam' q'.1 y = 0) :
    q.1 = q'.1 ∧ diffs m dn lam = diffs m' dn' lam' := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 h
  exact phase_determines hpar hpar' hq.1 hq.2 hq'.1 hq'.2 hε fun y hy =>
    sub_eq_zero.1 (h1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2))

variable {m dn : ℕ} {lam : ℤ}

theorem br_neg (hpar : (lam - dn) % 2 = 0) (L : ℝ) {q : ℕ × ℕ} (hq : IsRecord dn q) {p : ℝ} (hp : 0 < p) :
    br m dn (-lam) L q.1 p = br m dn lam L q.1 p := by
  have e : (fun i => (Slope.signedD m dn (-lam) i).natAbs) = fun i => (Slope.signedD m dn lam i).natAbs := by
    rw [SixCoefficients.Corr.twoD_eq, SixCoefficients.Corr.twoD_eq, SixCoefficients.twoD, SixCoefficients.twoD, Int.natAbs_neg]
  rw [br, br, Slope.phaseDeriv_eq_holo (by omega) hq.2 hp, Slope.phaseDeriv_eq_holo hpar hq.2 hp, e]

/-- For integral common spin and a reflected pair the pattern with `τ > 0` has the smaller level. -/
theorem lt_of_tau (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) {q : ℕ × ℕ} (hq : IsRecord dn q) {i : ℕ} (h1 : Second m dn lam q i)
    (h2 : Second m dn (-lam) q i) (ht : 0 < tau8 m dn lam) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) ((-lam : ℤ) : ℝ) (Even dn) c i := by
  obtain ⟨N, C, c₀, h0, h1⟩ := h1
  obtain ⟨N', C', c₀', h0', h2⟩ := h2
  obtain ⟨a, ha, h3⟩ := MainBracket.bracket_le (m := m) (lam := lam) hq
  have hR : (0 : ℝ) < q.1 := by exact_mod_cast hq.1
  have ht' : (0 : ℝ) < tau8 m dn lam / 8 := by have : (0 : ℝ) < tau8 m dn lam := by exact_mod_cast ht
                                               positivity
  set t : ℝ := tau8 m dn lam / 8 with htd
  have ht2 : (tau8 m dn (-lam) : ℝ) / 8 = -t := by rw [htd, tau8, tau8]; push_cast; ring
  filter_upwards [Ioo_mem_nhdsGT h0, Ioo_mem_nhdsGT h0', len_atTop.eventually h3, len_atTop.eventually (approx_spec (m := m) (dn := dn) (lam := lam) q),
    len_atTop.eventually (eventually_small C N 1 (mul_pos ht' ha)), len_atTop.eventually (eventually_small C' N' 1 (mul_pos ht' ha)),
    len_atTop.eventually_gt_atTop 0, self_mem_nhdsWithin] with c hc hc' h4 h5 h6 h7 h8 h9
  obtain ⟨p, hp, h10, h11⟩ := h1 c hc
  obtain ⟨p', hp', h12, h13⟩ := h2 c hc'
  have h12 := (isApprox_neg hpar hdn (len c) hq _).1 h12
  obtain rfl : p = p' := mul_left_cancel₀ hR.ne' ((h5.2 _ h10).trans (h5.2 _ h12).symm)
  rw [ht2, br_neg hpar _ hq hp.1] at h13
  have h14 : br m dn lam (len c) q.1 p ≤ -(a / len c) := h4 p hp h10
  have hc2 : 0 < c ^ 2 := by have : 0 < c := h9
                             positivity
  rw [pow_one, ← sq_eq_exp h9] at h6 h7
  have h15 : c ^ 2 * (C * len c ^ N * c ^ 2) < c ^ 2 * (t * a / len c) := by gcongr
  have h16 : c ^ 2 * (C' * len c ^ N' * c ^ 2) < c ^ 2 * (t * a / len c) := by gcongr
  have h17 : c ^ 2 * t * br m dn lam (len c) q.1 p ≤ c ^ 2 * t * -(a / len c) := by gcongr
  have h18 : c ^ 2 * t * -(a / len c) = -(c ^ 2 * (t * a / len c)) := by ring
  have h19 := (abs_le.1 h11).2
  have h20 := (abs_le.1 h13).1
  have h21 : C * c ^ 4 * len c ^ N = c ^ 2 * (C * len c ^ N * c ^ 2) := by ring
  have h22 : C' * c ^ 4 * len c ^ N' = c ^ 2 * (C' * len c ^ N' * c ^ 2) := by ring
  rw [h21] at h19
  rw [h22] at h20
  linarith

/-- The hypothesis on the first exponentially small term, for all patterns. -/
def AllSecond : Prop := ∀ (m dn : ℕ) (lam : ℤ) (e : ℕ → {q // IsRecord dn q}), (lam - dn) % 2 = 0 → (Even dn → 2 * m ≤ dn) → Numbering m dn lam e →
  ∀ i, Second m dn lam (e i) i

theorem congr_shape {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) (i : ℕ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o c i = sigma m (dn / 2) lam (Even dn) c i := by
  filter_upwards [self_mem_nhdsWithin] with c hc using spinSigma_eq π h hc i

/-- The reflected pair for integral common spin. -/
theorem refl_lt (H : AllSecond) {o o' : Fin 4 → ℕ} {π τ : Equiv.Perm (Fin 4)} (hπ : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (hτ : HasPattern m dn (-lam) (o' (τ 0)) (o' (τ 1)) (o' (τ 2)) (o' (τ 3))) (hmn : 2 * m ≤ dn) (hdn : Even dn) (i : ℕ) (ht : 0 < tau8 m dn lam) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o c i < spinSigma o' c i := by
  have hpar := parity_of_pattern hπ
  have hpar' := parity_of_pattern hτ
  obtain ⟨e, he⟩ := exists_numbering hpar fun _ => hmn
  obtain ⟨e₂, he₂⟩ := exists_numbering hpar' fun _ => hmn
  obtain rfl := numbering_unique he he₂ fun L q hq => approx_neg hpar hdn L hq
  filter_upwards [congr_shape π hπ i, congr_shape τ hτ i, lt_of_tau hpar hdn (e i).2 (H m dn lam e hpar (fun _ => hmn) he i)
    (H m dn (-lam) e hpar' (fun _ => hmn) he₂ i) ht] with c h1 h2 h3
  rwa [h1, h2]

theorem ordered (H : AllSecond) (o o' : Fin 4 → ℕ) (i i' : ℕ) (h : ¬(SameShape o o' ∧ i = i')) :
    (∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o c i < spinSigma o' c i') ∨ ∀ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o' c i' < spinSigma o c i := by
  obtain ⟨m, dn, lam, π, hπ, hmn⟩ := RulesFirst.exists_pattern' o
  have hpar := parity_of_pattern hπ
  obtain ⟨e, he⟩ := exists_numbering hpar hmn
  have hs := he.spin π hπ i
  by_cases h1 : SameShape o o'
  · obtain ⟨τ, hτ⟩ := pattern_same h1 π hπ
    have hs' := he.spin τ hτ i'
    rcases Nat.lt_or_gt_of_ne (fun h2 => h ⟨h1, h2⟩) with h2 | h2
    · exact .inl (lt_of_gap hs hs' (he.sep _ _ h2))
    · exact .inr (lt_of_gap hs' hs (he.sep _ _ h2))
  by_cases h2 : ReflectedShape o o'
  · obtain ⟨τ, hτ⟩ := pattern_reflected h2 π hπ
    have hpar' := parity_of_pattern hτ
    obtain ⟨e₂, he₂⟩ := exists_numbering hpar' hmn
    have hs' := he₂.spin τ hτ i'
    by_cases hdn : Even dn
    · by_cases hi : i = i'
      · subst hi
        have ht : tau8 m dn lam ≠ 0 := fun h0 => h1 <| by
          obtain ⟨t, τ', e⟩ := shape_of_tau (o := o ∘ π) (o' := o' ∘ τ) hπ hτ (by simp [diffs]) (by rw [h0]; unfold tau8 at h0 ⊢; linarith)
          exact ⟨t, (τ.symm.trans τ').trans π, fun r => by simpa using e (τ.symm r)⟩
        rcases ht.lt_or_gt with h3 | h3
        · refine .inr (refl_lt H (lam := -lam) hτ (by rwa [neg_neg]) (hmn hdn) hdn i ?_)
          unfold tau8 at h3 ⊢; linarith
        · exact .inl (refl_lt H hπ hτ (hmn hdn) hdn i h3)
      · obtain rfl := numbering_unique he he₂ fun L q hq => approx_neg hpar hdn L hq
        have hc : ∀ j k, j < k → ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m dn lam L (e j) + a / L ^ n ≤ approx m dn (-lam) L (e k) := fun j k hjk => by
          simp_rw [approx_neg hpar hdn _ (e k).2]
          exact he.sep j k hjk
        have hc' : ∀ j k, j < k → ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, approx m dn (-lam) L (e j) + a / L ^ n ≤ approx m dn lam L (e k) := fun j k hjk => by
          simp_rw [approx_neg hpar hdn _ (e j).2]
          exact he.sep j k hjk
        rcases Nat.lt_or_gt_of_ne hi with h3 | h3
        · exact .inl (lt_of_gap hs hs' (hc _ _ h3))
        · exact .inr (lt_of_gap hs' hs (hc' _ _ h3))
    · have ho := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hdn)
      refine (gap_or (e i).2 (e₂ i').2 fun hb hg => ?_).imp (lt_of_gap hs hs') (lt_of_gap hs' hs)
      have h5 := (of_germs hpar hpar' (e i).2 (e₂ i').2 hg).1
      have h7 := (index_eq (e i).2.1 h5 hb).2
      rw [← h5] at h7
      exact delta_neg_odd (m := m) (dn := dn) (lam := lam) (by omega) ((e i).2.2.trans ho) h7.symm
  · obtain ⟨m', dn', lam', π', hπ', hmn'⟩ := RulesFirst.exists_pattern' o'
    have hpar' := parity_of_pattern hπ'
    obtain ⟨e', he'⟩ := exists_numbering hpar' hmn'
    have hs' := he'.spin π' hπ' i'
    exact (gap_or (e i).2 (e' i').2 fun _ hg => (shape_cases π π' hπ hπ' (of_germs hpar hpar' (e i).2 (e' i').2 hg).2).elim h1 h2).imp
      (lt_of_gap hs hs') (lt_of_gap hs' hs)

end HearingSpins.MainOrder
