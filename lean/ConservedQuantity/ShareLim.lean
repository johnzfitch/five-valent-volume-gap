/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 2: the left solutions with the normalised waves converge at every site if the
frequency tends to zero.
-/
import ConservedQuantity.ShareFam
import TwoReflections.LowRefl
import TwoReflections.ModeLeftGrid

namespace ConservedQuantity.Share

open TwoReflections TwoReflections.Left Polynomial Filter Topology

variable {S R : ℕ}

/-- A common factor `X^m` can be removed from a family of polynomials. -/
lemma remove_factor {Q : ℤ → ℤ → ℂ[X]} (h : ∃ i k, Q i k ≠ 0) : ∃ (m : ℕ) (Q' : ℤ → ℤ → ℂ[X]), (∀ i k, Q i k = X ^ m * Q' i k) ∧ ∃ i k, (Q' i k).eval 0 ≠ 0 := by
  classical
  have hex : ∃ n, ∃ i k, (Q i k).coeff n ≠ 0 := by
    obtain ⟨i, k, h⟩ := h
    by_contra! hc
    exact h (Polynomial.ext fun n => by rw [hc n i k, coeff_zero])
  have hd : ∀ i k, X ^ Nat.find hex ∣ Q i k := fun i k => X_pow_dvd_iff.2 fun d hd => by
    by_contra h1
    exact Nat.find_min hex hd ⟨i, k, h1⟩
  choose Q' hQ using hd
  refine ⟨_, Q', hQ, ?_⟩
  obtain ⟨i, k, h1⟩ := Nat.find_spec hex
  refine ⟨i, k, fun h2 => h1 ?_⟩
  rw [hQ i k, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, h2]

/-- The left solutions with the waves of the quasi-mode, up to `F N^{-3/4}`. -/
def Near (S R : ℕ) (F p : ℝ) (g : Fun) : Prop := IsLeft S (-(0 : ℕ)) (0 : ℕ) R (p * Complex.I) g ∧
  ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 g i k - Mode.waveL S 0 0 R p (diag S i k) (rowN S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ)

/-- The limit of the waves. -/
noncomputable def w0 (S R n : ℕ) : ℂ := profile S R n * (1 + (-1) ^ n)

lemma row_pos {i k : ℤ} (h : OnGrid S (-(0 : ℕ)) (0 : ℕ) i k) : 0 < rowN S i k := by
  obtain ⟨o1, o2, -, -⟩ := Mode.onGrid_real h
  have e : rowN S i k = (i + Mode.tv S k + 1) / 2 := by unfold rowN Mode.tv; ring
  push_cast at o1 o2
  rw [e]; linarith

lemma sqrt_gsq_pos {i k : ℤ} (h : OnGrid S (-(0 : ℕ)) (0 : ℕ) i k) : 0 < √(Mode.gsq S 0 0 i (Mode.tv S k)) := by
  obtain ⟨o1, o2, o3, -⟩ := Mode.onGrid_real h
  exact Real.sqrt_pos.2 (Mode.gsq_pos o1 o2 o3)

/-- The reflection coefficient at the frequency zero. -/
lemma tendsto_reflLeft (hR0 : 0 < R) (hR2 : Even R) : Tendsto (reflLeft S 0 0 R) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨r, hr⟩ := hR2
  have h1 := Low.tendsto_WV (J := S / 2) (r := R / 2) (by positivity) (by positivity)
  have h2 := Low.tendsto_gammaH_int (-(r : ℤ))
  have h3 := Low.tendsto_gammaH_int (r : ℤ)
  have h4 := h1.neg.div ((h2.mul h3).mul (h2.mul h3)) (by
    have : ∀ a : ℤ, (Low.hs a : ℂ) ≠ 0 := fun a => by unfold Low.hs; split_ifs <;> simp
    exact mul_ne_zero (mul_ne_zero (this _) (this _)) (mul_ne_zero (this _) (this _)))
  have e : ∀ a : ℤ, (Low.hs a : ℂ) * Low.hs a = 1 := fun a => by
    unfold Low.hs
    split_ifs
    · simp
    · push_cast; rw [← mul_pow]; norm_num
  rw [show (Low.hs (-(r : ℤ)) : ℂ) * Low.hs r * (Low.hs (-(r : ℤ)) * Low.hs r) = (Low.hs (-(r : ℤ)) * Low.hs (-(r : ℤ))) * (Low.hs r * Low.hs r) by ring, e, e, one_mul, div_one] at h4
  refine h4.congr fun p => ?_
  have hr' : (R : ℝ) / 2 = r := by rw [hr]; push_cast; ring
  unfold reflLeft
  simp only [Pi.div_apply, hr']
  norm_num

/-- The waves at a fixed row, for the frequency zero. -/
lemma tendsto_waveL (hS2 : Even S) (hR0 : 0 < R) (hR2 : Even R) {n : ℕ} (hn : n ≤ S) {N : ℝ} (hN : 0 < N) :
    Tendsto (fun p => Mode.waveL S 0 0 R p n N) (𝓝[>] 0) (𝓝 (w0 S R n)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have c1 : Tendsto (fun p : ℝ => (N : ℂ) ^ (-(p * Complex.I))) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun p : ℝ => (N : ℂ) ^ (-(p * Complex.I)) := Continuous.const_cpow (by fun_prop) (Or.inl hN')
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun p : ℝ => (N : ℂ) ^ (p * Complex.I)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun p : ℝ => (N : ℂ) ^ (p * Complex.I) := Continuous.const_cpow (by fun_prop) (Or.inl hN')
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (c1.add ((((tendsto_reflLeft (S := S) hR0 hR2).const_mul ((-1 : ℂ) ^ (S + 1))).mul_const ((-1 : ℂ) ^ (S - n))).mul c2)).const_mul (profile S R n : ℂ)
  have e : (-1 : ℂ) ^ (S + 1) * -1 * (-1) ^ (S - n) * 1 = (-1) ^ n := by
    have h1 : (-1 : ℂ) ^ S = 1 := hS2.neg_one_pow
    have h2 : (-1 : ℂ) ^ (S - n) * (-1) ^ n = 1 := by rw [← pow_add, Nat.sub_add_cancel hn, h1]
    have h3 : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [pow_succ, h1]
    linear_combination (-1) ^ n * h2 - (-1) ^ (S - n) * h3
  rw [e] at h
  exact h

/-- One family with a value that is not zero at the frequency zero. -/
lemma exists_family (hS2 : Even S) (hR0 : 0 < R) (hRS : R ≤ S) (hR2 : Even R) : ∃ Q : ℤ → ℤ → ℂ[X],
    (∃ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k ∧ (Q i k).eval 0 ≠ 0) ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ g, IsLeft S (-(0 : ℕ)) (0 : ℕ) R (p * Complex.I) g → ∃ c : ℂ, ∀ i k, g i k = c * (Q i k).eval (p * Complex.I) := by
  classical
  obtain ⟨s, hs⟩ := hS2
  obtain ⟨r, hr⟩ := hR2
  obtain ⟨Q, hQ⟩ := polyFam (R := R) (a := 0) (dn := 0) hR0 (by omega) (s - r)
  rw [show R + 2 * (s - r) = S by omega] at hQ
  let Q₁ : ℤ → ℤ → ℂ[X] := fun i k => if OnGrid S (-(0 : ℕ)) (0 : ℕ) i k then Q i k else 0
  have e1 : ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ i k, (Q₁ i k).eval (p * Complex.I) = (Q i k).eval (p * Complex.I) := fun p hp hp1 i k => by
    by_cases h : OnGrid S (-(0 : ℕ)) (0 : ℕ) i k
    · simp only [Q₁]; rw [ite_eq_left h]
    · simp only [Q₁]; rw [ite_eq_right h, eval_zero]; exact ((hQ p hp hp1).1.support i k h).symm
  obtain ⟨m, Q', h1, i₀, k₀, h2⟩ := remove_factor (Q := Q₁) (by
    by_contra! h
    refine (hQ 1 one_pos le_rfl).2 (funext fun i => funext fun k => ?_)
    rw [← e1 1 one_pos le_rfl, h i k, eval_zero]; rfl)
  refine ⟨Q', ⟨i₀, k₀, ?_, h2⟩, fun p hp hp1 g hg => ?_⟩
  · by_contra h
    have h3 := h1 i₀ k₀
    simp only [Q₁] at h3
    rw [ite_eq_right h] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    rw [h4, eval_zero] at h2
    exact h2 rfl
  · obtain ⟨c, hc⟩ := left_unique hR0 hp (by omega) (by omega) _ g (hQ p hp hp1).1 hg (hQ p hp hp1).2
    refine ⟨c * (p * Complex.I) ^ m, fun i k => ?_⟩
    rw [sub_eq_zero.1 (hc i k), ← e1 p hp hp1, h1, eval_mul, eval_pow, eval_X]; ring

lemma tendsto_eval (P : ℂ[X]) : Tendsto (fun p : ℝ => P.eval (p * Complex.I)) (𝓝[>] 0) (𝓝 (P.eval 0)) := by
  have : Continuous fun p : ℝ => P.eval (p * Complex.I) := P.continuous.comp (by fun_prop)
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The limit along an ultrafilter. -/
lemma ultra_limit (hS2 : Even S) (hR0 : 0 < R) (hR2 : Even R) {Q : ℤ → ℤ → ℂ[X]} (h1 : ∃ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k ∧ (Q i k).eval 0 ≠ 0)
    (h2 : ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ g, IsLeft S (-(0 : ℕ)) (0 : ℕ) R (p * Complex.I) g → ∃ c : ℂ, ∀ i k, g i k = c * (Q i k).eval (p * Complex.I))
    {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ 𝓝[>] 0) {F : ℝ} {g : ℝ → Fun} (hg : ∀ᶠ p in (u : Filter ℝ), Near S R F p (g p)) :
    ∃ c : ℂ, (∀ i k, Tendsto (fun p => g p i k) u (𝓝 (c * (Q i k).eval 0))) ∧
      ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 (fun i k => c * (Q i k).eval 0) i k - w0 S R (diag S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ) := by
  have h01 : ∀ᶠ p : ℝ in (u : Filter ℝ), 0 < p ∧ p ≤ 1 := hu (Ioc_mem_nhdsGT one_pos)
  have hex : ∀ p : ℝ, ∃ c : ℂ, 0 < p ∧ p ≤ 1 → Near S R F p (g p) → ∀ i k, g p i k = c * (Q i k).eval (p * Complex.I) := fun p => by
    by_cases h : (0 < p ∧ p ≤ 1) ∧ Near S R F p (g p)
    · obtain ⟨c, hc⟩ := h2 p h.1.1 h.1.2 _ h.2.1
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose c hc using hex
  have hc' : ∀ᶠ p in (u : Filter ℝ), ∀ i k, g p i k = c p * (Q i k).eval (p * Complex.I) := by filter_upwards [h01, hg] with p a b using hc p a b
  have hdS : ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → diag S i k ≤ S := fun i k h => (Mode.diag_real h).2
  obtain ⟨i₀, k₀, hon, hq⟩ := h1
  have hs := sqrt_gsq_pos hon
  set s := √(Mode.gsq S 0 0 i₀ (Mode.tv S k₀)) with hsd
  have hbd : ∃ B : ℝ, ∀ᶠ p in (u : Filter ℝ), ‖c p‖ ≤ B := by
    have a1 := ((tendsto_waveL hS2 hR0 hR2 (hdS _ _ hon) (row_pos hon)).norm.mono_left hu).eventually (gt_mem_nhds (lt_add_one _))
    have a2 := ((tendsto_eval (Q i₀ k₀)).norm.mono_left hu).eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hq)))
    set q := ‖(Q i₀ k₀).eval 0‖ / 2 with hqd
    have hq0 : 0 < q := half_pos (norm_pos_iff.2 hq)
    refine ⟨(F * rowN S i₀ k₀ ^ (-(3 / 4) : ℝ) + (‖w0 S R (diag S i₀ k₀)‖ + 1)) / (s * q), ?_⟩
    filter_upwards [a1, a2, hg, hc'] with p b1 b2 b3 b4
    have b5 := b3.2 _ _ hon
    have b6 := norm_le_norm_sub_add (Mode.lat S 0 0 (g p) i₀ k₀) (Mode.waveL S 0 0 R p (diag S i₀ k₀) (rowN S i₀ k₀))
    have b7 : ‖Mode.lat S 0 0 (g p) i₀ k₀‖ = s * (‖c p‖ * ‖(Q i₀ k₀).eval (p * Complex.I)‖) := by
      unfold Mode.lat; rw [b4, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    rw [le_div_iff₀ (by positivity)]
    have b8 : ‖c p‖ * (s * q) ≤ s * (‖c p‖ * ‖(Q i₀ k₀).eval (p * Complex.I)‖) := by
      rw [show ‖c p‖ * (s * q) = s * (‖c p‖ * q) by ring]
      gcongr
    linarith
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨c₀, -, hc₀⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (u.map c) (le_principal_iff.2 (hB.mono fun p h => mem_closedBall_zero_iff.2 h))
  have hlim : ∀ i k, Tendsto (fun p => g p i k) u (𝓝 (c₀ * (Q i k).eval 0)) := fun i k =>
    ((show Tendsto c u (𝓝 c₀) from hc₀).mul ((tendsto_eval (Q i k)).mono_left hu)).congr' (hc'.mono fun p h => (h i k).symm)
  refine ⟨c₀, hlim, fun i k h => ?_⟩
  have a1 := (((hlim i k).const_mul ((√(Mode.gsq S 0 0 i (Mode.tv S k)) : ℝ) : ℂ)).sub ((tendsto_waveL hS2 hR0 hR2 (hdS _ _ h) (row_pos h)).mono_left hu)).norm
  exact le_of_tendsto a1 (hg.mono fun p hp => hp.2 i k h)

/-- The factor is determined by the waves. -/
lemma factor_unique (hS2 : Even S) {q : ℤ → ℤ → ℂ} {c c' : ℂ} {F F' : ℝ}
    (h : ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 (fun i k => c * q i k) i k - w0 S R (diag S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ))
    (h' : ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 (fun i k => c' * q i k) i k - w0 S R (diag S i k)‖ ≤ F' * rowN S i k ^ (-(3 / 4) : ℝ)) : c = c' := by
  obtain ⟨s, hs⟩ := hS2
  have hon : ∀ K : ℕ, OnGrid S (-(0 : ℕ)) (0 : ℕ) K (K + s : ℤ) := fun K => by
    refine ⟨by simp, by simp only [Nat.cast_zero, abs_zero]; omega, abs_le.2 ⟨by omega, by omega⟩, by omega⟩
  have hdi : ∀ K : ℕ, diag S K (K + s : ℤ) = 0 := fun K => by unfold diag; omega
  have h2 : w0 S R 0 = 2 := by
    have : profile S R 0 = 1 := by simp [profile, coeff_zero_eq_eval_zero]
    unfold w0; rw [this]; norm_num
  have hrow : Tendsto (fun K : ℕ => rowN S K (K + s : ℤ) ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_mono (fun K => ?_) tendsto_natCast_atTop_atTop)
    unfold rowN; push_cast
    have : (0 : ℝ) ≤ ((S % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    push_cast at *; linarith
  have key : ∀ {c : ℂ} {F : ℝ}, (∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 (fun i k => c * q i k) i k - w0 S R (diag S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ)) →
      Tendsto (fun K : ℕ => c * Mode.lat S 0 0 q K (K + s : ℤ)) atTop (𝓝 2) := fun {c F} h => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 := hrow.const_mul F
    rw [mul_zero] at h3
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) h3
    have h4 := h _ _ (hon K)
    rw [hdi, h2] at h4
    refine le_of_eq_of_le ?_ h4
    congr 2
    unfold Mode.lat; push_cast; ring
  have a1 := (key h).const_mul c'
  have a2 := (key h').const_mul c
  have a3 := tendsto_nhds_unique a1 (a2.congr fun K => by ring)
  exact (mul_right_cancel₀ two_ne_zero a3).symm

/-- **The left solutions converge** if the frequency tends to zero. -/
theorem left_limit (hS2 : Even S) (hR0 : 0 < R) (hRS : R ≤ S) (hR2 : Even R) : ∃ t : Fun,
    (∀ F : ℝ, ∀ i k, ∀ ε > (0 : ℝ), ∀ᶠ p in 𝓝[>] 0, ∀ g, Near S R F p g → ‖g i k - t i k‖ < ε) ∧
      ∃ F : ℝ, 0 ≤ F ∧ (∀ᶠ p in 𝓝[>] 0, ∃ g, Near S R F p g) ∧
        ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 t i k - w0 S R (diag S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ) := by
  obtain ⟨Q, h1, h2⟩ := exists_family hS2 hR0 hRS hR2
  obtain ⟨F, hF, hL⟩ := Mode.left_data (S := S) (R := R) (a := 0) (dn := 0) (by have := Nat.even_iff.1 hS2; omega) hR0 hRS
    (by rw [Nat.even_iff.1 hS2, Nat.even_iff.1 hR2])
  have hN : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∃ g, Near S R F p g := by
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with p hp
    obtain ⟨g, g1, g2⟩ := hL p hp
    exact ⟨g, g1, fun i k h => (g2 i k h).2.2⟩
  have hN' : ∀ p : ℝ, ∃ g, (∃ g, Near S R F p g) → Near S R F p g := fun p => by
    by_cases h : ∃ g, Near S R F p g
    · obtain ⟨g, hg⟩ := h; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g₀ hg₀ using hN'
  obtain ⟨c, c1, c2⟩ := ultra_limit hS2 hR0 hR2 h1 h2 (Ultrafilter.of_le (𝓝[>] (0 : ℝ))) ((hN.mono hg₀).filter_mono (Ultrafilter.of_le _))
  refine ⟨fun i k => c * (Q i k).eval 0, fun F' i k ε hε => ?_, F, hF, hN, c2⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨A, hA⟩ : ∃ A : Set ℝ, A = {p : ℝ | ¬∀ g, Near S R F' p g → ‖g i k - c * (Q i k).eval 0‖ < ε} := ⟨_, rfl⟩
  have hne : (𝓝[>] (0 : ℝ) ⊓ 𝓟 A).NeBot := by rw [hA]; exact frequently_mem_iff_neBot.1 hcon
  have hu := Ultrafilter.of_le (𝓝[>] (0 : ℝ) ⊓ 𝓟 A)
  set u := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ 𝓟 A)
  have h3 : ∀ p : ℝ, ∃ g, p ∈ A → Near S R F' p g ∧ ε ≤ ‖g i k - c * (Q i k).eval 0‖ := fun p => by
    by_cases h : p ∈ A
    · have h' := h
      simp only [hA, Set.mem_ofPred_eq, not_forall, not_lt] at h'
      obtain ⟨g, a, b⟩ := h'
      exact ⟨g, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using h3
  have h4 : ∀ᶠ p in (u : Filter ℝ), p ∈ A := le_principal_iff.1 (hu.trans inf_le_right)
  obtain ⟨c', d1, d2⟩ := ultra_limit hS2 hR0 hR2 h1 h2 (hu.trans inf_le_left) (h4.mono fun p h => (hg p h).1)
  rw [← factor_unique hS2 c2 d2] at d1
  have d3 := ((d1 i k).sub_const (c * (Q i k).eval 0)).norm
  rw [sub_self, norm_zero] at d3
  obtain ⟨p, e1, e2⟩ := ((d3.eventually (gt_mem_nhds hε)).and h4).exists
  exact absurd e1 (not_lt.2 (hg p e2).2)

end ConservedQuantity.Share
