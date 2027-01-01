/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.4: the value of the digamma sum on a state (`digamma_value`). The test vector is the part of the state in a large
window of the pair `(1, 2)`; there the half sum acts as the number `L + tauP`, and the exchange of the pairs `(1, 2)` and `(3, 4)` gives the other half.
-/
import ConservedQuantity.DigamMass
import ConservedQuantity.DigammaState
import ConservedQuantity.ReadReduce

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ThreePairings PairingMeasurements PairingMeasurements.Radial PairingMeasurements.State PairingMeasurements.StateSite Filter Topology

variable {a : Fin 5 → ℕ}

/-- `half_sum` with the action of the exchange on the functions of the first pair spin. -/
theorem half_sum_swap (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (h0 : ψ ≠ 0) {t : ℂ}
    (ht : toEuclideanLin (opT a) ψ = t • ψ) (hs : ∀ φ ∈ invariantSpace a, toEuclideanLin (opT a) φ = t • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ (e : ℝ) (V : Op a) (c : ℂ), toEuclideanLin (digammaSum a) ψ = (e : ℂ) • ψ ∧ Vᴴ * V = 1 ∧ ‖c‖ = 1 ∧ toEuclideanLin V ψ = c • ψ ∧
      (∀ φ ∈ invariantSpace a, toEuclideanLin V φ ∈ invariantSpace a) ∧ (∀ f : ℝ → ℂ, V * pairFun a 1 2 f = pairFun a 3 4 f * V) ∧
      ∀ f, (e : ℂ) * inner ℂ f ψ = inner ℂ (toEuclideanLin (halfSum a) f) ψ + c * inner ℂ (toEuclideanLin (halfSum a) (toEuclideanLin V f)) ψ := by
  obtain ⟨V, hV, htot, hT, hf⟩ := exists_pairSwap h2 h3 h4
  have mul : ∀ (A B : Op a) (φ : EuclideanSpace ℂ (SpinIndex a)), toEuclideanLin (A * B) φ = toEuclideanLin A (toEuclideanLin B φ) := fun A B φ => by
    rw [toLpLin_mul_same]; rfl
  obtain ⟨hm, hcT, -⟩ := digammaSum_comm_opT_opQ a h2 h3 h4 hψ
  obtain ⟨e, he⟩ := hs _ hm (by rw [← hcT, ht, map_smul])
  have hVm : ∀ φ ∈ invariantSpace a, toEuclideanLin V φ ∈ invariantSpace a := fun φ hφ => by
    rw [mem_invariantSpace] at hφ ⊢
    intro k
    have := hφ k
    rw [← mul, ← htot k, mul, this, map_zero]
  obtain ⟨c, hc⟩ := hs _ (hVm ψ hψ) (by rw [← mul, ← hT, mul, ht, map_smul])
  have hiso : ∀ f g, inner ℂ (toEuclideanLin V f) (toEuclideanLin V g) = inner ℂ f g := fun f g => by
    rw [inner_adjoint, ← mul, hV, toLpLin_one]; rfl
  have hn : (inner ℂ ψ ψ : ℂ) ≠ 0 := inner_self_ne_zero.2 h0
  have hc1 : ‖c‖ = 1 := by
    have h1 := hiso ψ ψ
    rw [hc, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul'] at h1
    have h2 : ((‖c‖ : ℂ)) ^ 2 = 1 := mul_right_cancel₀ hn (by rw [h1, one_mul])
    have h3 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg c]
  have her : (starRingEnd ℂ) e = e := by
    have h1 := inner_adjoint (A := digammaSum a) ψ ψ
    rw [digammaSum_isHermitian, he, inner_smul_left, inner_smul_right] at h1
    exact (mul_right_cancel₀ hn h1).symm
  obtain ⟨e', he'⟩ := Complex.conj_eq_iff_real.1 her
  refine ⟨e', V, c, by rw [he, he'], hV, hc1, hc, hVm, fun f => (hf f).2.2, fun f => ?_⟩
  have hsplit : V * digammaSum a = V * halfSum a + halfSum a * V := by
    unfold digammaSum halfSum
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [(hf _).1, (hf _).2.1]
    abel
  have h1 : inner ℂ (toEuclideanLin V f) (toEuclideanLin (V * digammaSum a) ψ) = (e' : ℂ) * c * inner ℂ (toEuclideanLin V f) ψ := by
    rw [mul, he, map_smul, hc, smul_smul, inner_smul_right, he']
  have h2 : inner ℂ (toEuclideanLin V f) ψ * c = inner ℂ f ψ := by
    rw [← hiso f ψ, hc, inner_smul_right, mul_comm]
  have h3 : inner ℂ (toEuclideanLin V f) (toEuclideanLin (V * digammaSum a) ψ) =
      inner ℂ (toEuclideanLin (halfSum a) f) ψ + c * inner ℂ (toEuclideanLin (halfSum a) (toEuclideanLin V f)) ψ := by
    rw [hsplit, map_add, LinearMap.add_apply, inner_add_right, mul, hiso, inner_adjoint, halfSum_isHermitian, mul, hc, map_smul, inner_smul_right, inner_adjoint, halfSum_isHermitian]
  rw [← h3, h1, ← h2]
  ring

/-- The states are simple. -/
lemma simple {S : ℕ} (hS : 0 < S) (hS2 : Even S) (i : ℕ) : ∀ᶠ b in atTop, ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S 0 b) (s * q S 0 b i) ψ →
    ∀ φ ∈ invariantSpace (spins S 0 b), (8 : ℂ) • toEuclideanLin (opT (spins S 0 b)) φ = ((s * q S 0 b i : ℝ) : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
  have hp : IsPatternOf S 0 0 0 0 := by
    refine ⟨hS, by simpa using hS2, ?_, by simp, 1, ?_⟩
    · obtain ⟨k, hk⟩ := hS2; omega
    · simp [HalfStrip.HasPattern]
  obtain ⟨π, hπ⟩ := hp.eventually
  obtain ⟨B₁, hsim⟩ := IsPatternOf.simple hp.1 hp.2.2.1 hp.parity hp.2.2.2.1 i
  filter_upwards [hπ B₁] with b hb s hs ψ hψ φ hφ hφt
  have h := hsim _ _ _ _ hb.1 hb.2.1
  rw [hb.2.2.2 i] at h
  exact ⟨_, inv_simple (a := spins S 0 b) (simple_signs hS h (by simpa using hs)) hψ.1 hφ hψ.2.1 hψ.2.2 hφt⟩

lemma half_resid (τ : ℝ) (g ψ : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (toEuclideanLin (halfSum a) g) ψ = inner ℂ g (resid a τ ψ) + (τ : ℂ) * inner ℂ g ψ := by
  have h1 : inner ℂ (toEuclideanLin (halfSum a) g) ψ = inner ℂ g (toEuclideanLin (halfSum a) ψ) := by rw [inner_adjoint, halfSum_isHermitian]
  have h2 : toEuclideanLin (halfSum a) ψ = resid a τ ψ + (τ : ℂ) • ψ := by
    unfold resid
    rw [sub_add_cancel]
    unfold halfSum
    rw [map_add]; rfl
  rw [h1, h2, inner_add_right, inner_smul_right]

lemma win_shrink {x z A : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hA : 1 ≤ A) (l : ℝ) : win (x / A) (A * z) l * win x z l = win x z l := by
  by_cases h : win x z l = 0
  · rw [h, mul_zero]
  · obtain ⟨h1, h2⟩ := win_supp h
    have : win (x / A) (A * z) l = 1 := by
      unfold win
      exact ite_eq_left ⟨(div_le_self hx hA).trans h1, h2.trans (le_mul_of_one_le_left hz hA)⟩
    rw [this, one_mul]

lemma win_idem (I K : Fin 5) (x z : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : op a I K (win x z) (op a I K (win x z) v) = op a I K (win x z) v := by
  rw [op_mul]
  exact congrArg (fun g => op a I K g v) (funext fun l => by unfold win; split_ifs <;> simp)

lemma win_wide {x z A : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hA : 1 ≤ A) (v : EuclideanSpace ℂ (SpinIndex a)) : op a 1 2 (win (x / A) (A * z)) (op a 1 2 (win x z) v) = op a 1 2 (win x z) v := by
  rw [op_mul]
  exact congrArg (fun g => op a 1 2 g v) (funext fun l => win_shrink hx hz hA l)

/-- The square of the norm of a window. -/
lemma win_inner (x z : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (op a 1 2 (win x z) v) v = ((‖op a 1 2 (win x z) v‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [← win_idem, ← inner_op]
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- The mass in the window. -/
lemma win_mass {x z : ℝ} {ψ : EuclideanSpace ℂ (SpinIndex a)} (hn : ‖ψ‖ = 1) (hm : ‖inner ℂ ψ (op a 1 2 (fun l => 1 - win x z l) ψ)‖ ≤ 1 / 2) : 1 / 2 ≤ ‖op a 1 2 (win x z) ψ‖ ^ 2 := by
  have h5 : op a 1 2 (fun l => 1 - win x z l) ψ = ψ - op a 1 2 (win x z) ψ := by
    have h6 := op_add a 1 2 (fun l => 1 - win x z l) (win x z) ψ
    simp only [sub_add_cancel] at h6
    rw [op_const, Complex.ofReal_one, one_smul] at h6
    exact eq_sub_of_add_eq h6.symm
  have h7 : inner ℂ ψ (op a 1 2 (win x z) ψ) = ((‖op a 1 2 (win x z) ψ‖ ^ 2 : ℝ) : ℂ) := by rw [← inner_conj_symm, win_inner, Complex.conj_ofReal]
  have h8 : inner ℂ ψ ψ = ((1 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  rw [h5, inner_sub_right, h7, h8, ← Complex.ofReal_sub, Complex.norm_real] at hm
  linarith [(abs_le.1 hm).2]

lemma iso_of {V : Op a} (hV : Vᴴ * V = 1) (g h : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (toEuclideanLin V g) (toEuclideanLin V h) = inner ℂ g h := by
  have : toEuclideanLin Vᴴ (toEuclideanLin V g) = g := by
    have h1 : toEuclideanLin Vᴴ (toEuclideanLin V g) = toEuclideanLin (Vᴴ * V) g := by rw [toLpLin_mul_same]; rfl
    rw [h1, hV, toLpLin_one]; rfl
  rw [inner_adjoint, this]

lemma swap_win {V : Op a} (hVf : ∀ f : ℝ → ℂ, V * pairFun a 1 2 f = pairFun a 3 4 f * V) (x z : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    op a 3 4 (win x z) (toEuclideanLin V (op a 1 2 (win x z) v)) = toEuclideanLin V (op a 1 2 (win x z) v) := by
  have h5 : ∀ g, op a 3 4 (win x z) (toEuclideanLin V g) = toEuclideanLin V (op a 1 2 (win x z) g) := fun g => by
    have h6 := congrArg (fun B : Op a => toEuclideanLin B g) (hVf fun l => (win x z l : ℂ))
    simp only [toLpLin_mul_same] at h6
    exact h6.symm
  rw [h5, win_idem]

/-- **The eigenvalue from the two estimates.** -/
lemma value_bound (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (hn : ‖ψ‖ = 1) {t : ℂ}
    (ht : toEuclideanLin (opT a) ψ = t • ψ) (hs : ∀ φ ∈ invariantSpace a, toEuclideanLin (opT a) φ = t • φ → ∃ c : ℂ, φ = c • ψ) {x z τ E : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hE : ∀ φ ∈ invariantSpace a, ‖φ‖ ≤ 1 → op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) φ = φ → ‖inner ℂ φ (resid a τ ψ)‖ ≤ E)
    (hm : ‖inner ℂ ψ (op a 1 2 (fun l => 1 - win x z l) ψ)‖ ≤ 1 / 2) : ∃ e : ℝ, toEuclideanLin (digammaSum a) ψ = (e : ℂ) • ψ ∧ |e - 2 * τ| ≤ 4 * E := by
  have h0 : ψ ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨e, V, c, he, hV, hc, hVψ, hVm, hVf, hval⟩ := half_sum_swap h2 h3 h4 hψ h0 ht hs
  refine ⟨e, he, ?_⟩
  have hA : (1 : ℝ) ≤ 1 + a 0 := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hf1 : ‖op a 1 2 (win x z) ψ‖ ≤ 1 := by
    have := op_le_const (a := a) (I := 1) (K := 2) (by decide) zero_le_one (f := win x z) (fun l _ => win_abs x z l) ψ
    rwa [one_mul, hn] at this
  have hfm : op a 1 2 (win x z) ψ ∈ invariantSpace a := (isScalar_pairFun 1 2 _).mem hψ
  have w1 := win_wide (a := a) hx hz hA ψ
  have w2 := win_other a (hVm _ hfm) (swap_win hVf x z ψ)
  have hff := win_inner (a := a) x z ψ
  have hmass := win_mass hn hm
  generalize op a 1 2 (win x z) ψ = f at *
  have hiso := iso_of hV
  have hVf1 : ‖toEuclideanLin V f‖ ≤ 1 := by
    have h5 : ‖toEuclideanLin V f‖ ^ 2 = ‖f‖ ^ 2 := by
      have := hiso f f
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      exact_mod_cast this
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5]; exact hf1
  have hVψf : c * inner ℂ (toEuclideanLin V f) ψ = inner ℂ f ψ := by rw [← inner_smul_right, ← hVψ, hiso]
  have key : ((e - 2 * τ : ℝ) : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f (resid a τ ψ) + c * inner ℂ (toEuclideanLin V f) (resid a τ ψ) := by
    have h5 := hval f
    rw [half_resid τ, half_resid τ, mul_add, mul_left_comm, hVψf, hff] at h5
    push_cast at h5 ⊢
    linear_combination h5
  have h5 : ‖((e - 2 * τ : ℝ) : ℂ) * ((‖f‖ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * E := by
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hc, one_mul]
    linarith [hE f hfm hf1 w1, hE _ (hVm f hfm) hVf1 w2]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖f‖)] at h5
  have := mul_le_mul_of_nonneg_left hmass (abs_nonneg (e - 2 * τ))
  linarith

/-- **Theorem 1.4.** -/
theorem digamma_value {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : ThreePairings.IsRecordOf S 0 0 0 0 i r) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ b : ℕ in atTop, ∃ p, IsFrequency S 0 0 0 (b + 1) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, ThreePairings.IsUnitEigen (ThreePairings.spins S 0 b) (s * ThreePairings.q S 0 b i) ψ →
        ∃ e : ℝ, toEuclideanLin (digammaSum (ThreePairings.spins S 0 b)) ψ = (e : ℂ) • ψ ∧
          |e - (2 * Real.log (b + 1) + 2 * (logDeriv Complex.Gamma ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2)).re)| ≤ C * ((b : ℝ) + 1) ^ (-η) := by
  obtain ⟨hR0, hR, hR2, Cg, hCg, hg⟩ := wave_grid hS hS2 hr
  obtain ⟨p, hg⟩ : ∃ p : ℕ → ℝ, ∀ᶠ b in atTop, GridWave S i r Cg b (p b) := Filter.skolem.1 hg
  obtain ⟨C₁, hC₁, h1⟩ := state_local hS hS2 hR0 hR hR2 hCg hg
  obtain ⟨C₂, hC₂, h2⟩ := state_mass hS hS2 hR0 hR hR2 hCg hg
  -- the size of the window
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (16 * (1 + C₂)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε8 : 8 * ε ≤ 1 := by rw [hε, mul_one_div, div_le_one (by positivity)]; linarith
  have hεC : C₂ * (4 * ε) ≤ 1 / 4 := by
    rw [hε, show C₂ * (4 * (1 / (16 * (1 + C₂)))) = C₂ / (4 * (1 + C₂)) by field_simp; norm_num, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨ε / 2, by positivity, 500 * C₁, ?_⟩
  have hL : Tendsto (bigL 0) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto 0)
  have hsmall : Tendsto (fun x : ℝ => x ^ (3 : ℝ) * Real.exp (-(ε / 2) * x)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (ε / 2) (by positivity)
  have hM : Tendsto (fun b : ℕ => ((b : ℝ) + 1) ^ ε) atTop atTop := (tendsto_rpow_atTop hε0).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hg, h1, h2, simple hS hS2 i, hL.eventually_ge_atTop (1 + 4 * C₂), (hsmall.comp hL).eventually_le_const one_pos, hM.eventually_ge_atTop 2] with b hgb h1b h2b hsb hLb hsm hu
  refine ⟨p b, hgb.1, fun s hs ψ hψ => ?_⟩
  have hst : IsState S 0 b i ψ := by
    rcases hs with rfl | hs
    · left; rwa [one_mul] at hψ
    · right; rw [Set.mem_singleton_iff.1 hs, neg_one_mul] at hψ; exact hψ
  have hM0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hM1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [(b.cast_nonneg : (0 : ℝ) ≤ b)]
  have hLe : bigL 0 b = Real.log ((b : ℝ) + 1) := by unfold bigL; rw [bigM_zero]
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = ((b : ℝ) + 1) ^ ε := ⟨_, rfl⟩
  rw [← hud] at hu
  have hu0 : 0 < u := by linarith
  have hu8 : u ^ 8 ≤ (b : ℝ) + 1 := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    calc _ ≤ ((b : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith)
      _ = _ := Real.rpow_one _
  have hlu : Real.log (u ^ 4) = 4 * ε * bigL 0 b := by rw [Real.log_pow, hud, Real.log_rpow hM0, hLe]; push_cast; ring
  have hL1 : 1 ≤ bigL 0 b := by linarith
  obtain ⟨h3, h4, h5⟩ := hψ
  have ht : toEuclideanLin (opT (spins S 0 b)) ψ = ((8 : ℂ)⁻¹ * ((s * q S 0 b i : ℝ) : ℂ)) • ψ := by
    rw [mul_smul, ← h5, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  obtain ⟨e, he, hb⟩ := value_bound (a := spins S 0 b) (x := u ^ 4) (z := ((b : ℝ) + 1) / u ^ 4) (τ := bigL 0 b + tauP r (p b)) (E := C₁ * (4 + bigL 0 b) ^ 3 / u) rfl rfl rfl h3 h4 ht
    (fun φ hφ hφt => hsb s hs ψ ⟨h3, h4, h5⟩ φ hφ (by rw [hφt, smul_smul, mul_inv_cancel_left₀ (by norm_num)])) (by positivity) (by positivity)
    (fun φ hφ hφ1 hw => h1b u hu hu8 ψ hst φ hφ hφ1 (by rw [mul_div_assoc]; exact hw)) (by
      refine (h2b (u ^ 4) (one_le_pow₀ (by linarith)) ψ hst).trans ?_
      rw [hlu, div_le_iff₀ (by linarith)]
      nlinarith)
  refine ⟨e, he, ?_⟩
  have e1 : 2 * Real.log ((b : ℝ) + 1) + 2 * (logDeriv Complex.Gamma ((1 + (r.1 / 2 : ℝ) + Complex.I * p b) / 2)).re = 2 * (bigL 0 b + tauP r (p b)) := by rw [hLe]; unfold tauP; ring
  rw [e1]
  refine hb.trans ?_
  have hsm' : bigL 0 b ^ 3 * Real.exp (-(ε / 2) * bigL 0 b) ≤ 1 := by
    have : bigL 0 b ^ (3 : ℝ) * Real.exp (-(ε / 2) * bigL 0 b) ≤ 1 := hsm
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have e2 : ((b : ℝ) + 1) ^ (-(ε / 2)) = Real.exp (-(ε / 2) * bigL 0 b) := by rw [Real.rpow_def_of_pos hM0, hLe, mul_comm]
  have e3 : 1 / u = Real.exp (-(ε / 2) * bigL 0 b) * Real.exp (-(ε / 2) * bigL 0 b) := by
    rw [hud, one_div, ← Real.rpow_neg hM0.le, Real.rpow_def_of_pos hM0, ← hLe, ← Real.exp_add]; congr 1; ring
  rw [e2]
  have h6 : (4 + bigL 0 b) ^ 3 ≤ (5 * bigL 0 b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  set X := Real.exp (-(ε / 2) * bigL 0 b) with hX
  have hX0 : 0 < X := Real.exp_pos _
  calc 4 * (C₁ * (4 + bigL 0 b) ^ 3 / u) = 4 * C₁ * (4 + bigL 0 b) ^ 3 * (1 / u) := by ring
    _ ≤ 4 * C₁ * (5 * bigL 0 b) ^ 3 * (X * X) := by rw [e3]; gcongr
    _ = 500 * C₁ * X * (bigL 0 b ^ 3 * X) := by ring
    _ ≤ 500 * C₁ * X * 1 := mul_le_mul_of_nonneg_left hsm' (by positivity)
    _ = _ := mul_one _

end ConservedQuantity.Digam
