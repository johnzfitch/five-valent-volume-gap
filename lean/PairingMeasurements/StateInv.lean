/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the statement that a state is a wave in the pair `(1, 2)` of every sector does not depend on the order of the first
three outer spins (`near_rev`, `near_swp`).
-/
import PairingMeasurements.StateTurnB
import PairingMeasurements.StateCarry
import PairingMeasurements.StateEnergyD
import PairingMeasurements.StateCross
import ThreePairings.WordScale
import ThreePairings.WaveOrder

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.StateTurn
open PairingMeasurements.Wave (ew Par)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The change of the order on the states. -/
lemma carry_state {a a' : Fin 5 → ℕ} {J L : Fin 5} {s : ℂ} {U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')} (hU : Carry a a' J L s U) (hs : s = 1 ∨ s = -1) {q : ℝ}
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (h : IsUnitEigen a q ψ ∨ IsUnitEigen a (-q) ψ) : IsUnitEigen a' q (U ψ) ∨ IsUnitEigen a' (-q) (U ψ) := by
  have key : ∀ q : ℝ, IsUnitEigen a q ψ → toEuclideanLin (opT a') (U ψ) = s • U (toEuclideanLin (opT a) ψ) ∧ (8 : ℂ) • U (toEuclideanLin (opT a) ψ) = (q : ℂ) • U ψ := fun q h => by
    refine ⟨hU.tee ψ h.1, ?_⟩
    rw [← map_smul, h.2.2, map_smul]
  have hn : ∀ q : ℝ, IsUnitEigen a q ψ → U ψ ∈ invariantSpace a' ∧ ‖U ψ‖ = 1 := fun q h => ⟨hU.inv ψ h.1, (hU.norm ψ).trans h.2.1⟩
  rcases hs with rfl | rfl <;> rcases h with h | h <;> obtain ⟨k1, k2⟩ := key _ h <;> obtain ⟨n1, n2⟩ := hn _ h
  · exact Or.inl ⟨n1, n2, by rw [k1, one_smul, k2]⟩
  · exact Or.inr ⟨n1, n2, by rw [k1, one_smul, k2]⟩
  · exact Or.inr ⟨n1, n2, by rw [k1, neg_one_smul, smul_neg, k2]; push_cast; rw [neg_smul]⟩
  · exact Or.inl ⟨n1, n2, by rw [k1, neg_one_smul, smul_neg, k2]; push_cast; rw [neg_smul, neg_neg]⟩

/-- The image of the basis of a sector. -/
lemma carry_basis {a a' : Fin 5 → ℕ} {J L : Fin 5} (hJL : J ≠ L) {s : ℂ} {U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')} (hU : Carry a a' J L s U) {y : ℕ} {D D' : Dat} {Y : Op a} {Y' : Op a'}
    {e : ℕ → SpinIndex a → ℂ} {e' : ℕ → SpinIndex a' → ℂ} (hF : Frame a y (pairCas a 1 2) Y D e) (hF' : Frame a' y (pairCas a' J L) Y' D' e') (hn : D'.n = D.n) (hal : D'.al = D.al)
    (h5 : ∀ i, i + 1 < D.n → star (U (WithLp.toLp 2 (e i))).ofLp ⬝ᵥ (Y' *ᵥ (U (WithLp.toLp 2 (e (i + 1)))).ofLp) = star (e i) ⬝ᵥ (Y *ᵥ e (i + 1))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i < D.n, U (WithLp.toLp 2 (e i)) = u • WithLp.toLp 2 (e' i) := by
  have hell : ∀ i, D'.ell i = D.ell i := fun i => by unfold Dat.ell; rw [hal]
  suffices h : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i < D'.n, (fun i => (U (WithLp.toLp 2 (e i))).ofLp) i = u • e' i by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, fun i hi => (WithLp.ofLp_injective 2) (h i (by rw [hn]; exact hi))⟩
  refine frame_unique (pairCas_isHermitian a' J L) hF' (fun i hi => ?_) (fun i hi k => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · rw [hn] at hi
    rw [hU.dot]; exact (hF.orth i hi i hi).trans (ite_eq_left rfl)
  · rw [hn] at hi
    have h0 : WithLp.toLp 2 (e i) ∈ invariantSpace a := by
      rw [mem_invariantSpace]; exact fun k => congrArg (WithLp.toLp 2) (hF.inv i hi k)
    exact congrArg WithLp.ofLp (mem_invariantSpace.1 (hU.inv _ h0) k)
  · rw [hn] at hi
    have h0 : toEuclideanLin (pairCas a 0 4) (WithLp.toLp 2 (e i)) = ((rcas y : ℝ) : ℂ) • WithLp.toLp 2 (e i) := congrArg (WithLp.toLp 2) (hF.sec i hi)
    have h1 := hU.sec (fun l => l * (l + 1)) (WithLp.toLp 2 (e i))
    rw [pairFun_cas _ (by decide), pairFun_cas _ (by decide), h0, map_smul] at h1
    exact congrArg WithLp.ofLp h1
  · rw [hn] at hi
    have h0 : toEuclideanLin (pairCas a 1 2) (WithLp.toLp 2 (e i)) = ((D.ell i * (D.ell i + 1) : ℝ) : ℂ) • WithLp.toLp 2 (e i) := congrArg (WithLp.toLp 2) (hF.diag i hi)
    have h1 := hU.one (fun l => l * (l + 1)) (WithLp.toLp 2 (e i))
    rw [pairFun_cas _ hJL, pairFun_cas _ (by decide), h0, map_smul] at h1
    rw [hell]
    exact congrArg WithLp.ofLp h1
  · rw [hn] at hi
    refine ⟨tri D i (i + 1), tri_neg D hi, (h5 i hi).trans ?_⟩
    rw [hF.trid i (by omega), sum_eq_single_of_mem (i + 1) (mem_range.2 hi) fun j hj hne => by
      rw [hF.orth j (mem_range.1 hj) (i + 1) hi, ite_eq_right hne, mul_zero], hF.orth (i + 1) hi (i + 1) hi, ite_eq_left rfl, mul_one]

/-- The exchange of the first two spins in the data of a sector. -/
lemma dat_swap {c b₁ b₂ y : ℕ} (F : Fits c b₁ b₂ y) (F' : Fits c b₂ b₁ y) : (dat c b₂ b₁ y F').n = (dat c b₁ b₂ y F).n ∧ (dat c b₂ b₁ y F').al = (dat c b₁ b₂ y F).al ∧
    (dat c b₂ b₁ y F').C - (dat c b₂ b₁ y F').A = (dat c b₁ b₂ y F).C - (dat c b₁ b₂ y F).A ∧ (dat c b₂ b₁ y F').be = -(dat c b₁ b₂ y F).be := by
  have h1 : (dat c b₂ b₁ y F').al = (dat c b₁ b₂ y F).al := by
    rw [al_eq, al_eq, low_real, low_real, abs_sub_comm (b₂ : ℝ)]
  have h2 : (dat c b₂ b₁ y F').n = (dat c b₁ b₂ y F).n := by
    have h3 : (dat c b₂ b₁ y F').A = (dat c b₁ b₂ y F).A := by rw [A_eq, A_eq, add_comm (b₂ : ℝ)]
    unfold Dat.A at h3
    exact_mod_cast (by linarith : ((dat c b₂ b₁ y F').n : ℝ) = (dat c b₁ b₂ y F).n)
  refine ⟨h2, h1, by rw [CA_eq, CA_eq, add_comm (b₂ : ℝ)], ?_⟩
  have h4 := al_mul_be F; have h5 := al_mul_be F'
  rw [h1] at h5
  have h6 : (dat c b₁ b₂ y F).al * ((dat c b₂ b₁ y F').be + (dat c b₁ b₂ y F).be) = 0 := by linear_combination h4 + h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · have h8 := (dat c b₂ b₁ y F').hbe; have h9 := (dat c b₁ b₂ y F).hbe
    rw [h1, h7] at h8; rw [h7] at h9
    rw [abs_nonpos_iff.1 h8, abs_nonpos_iff.1 h9, neg_zero]
  · linarith

lemma scl_exp {b n : ℕ} (h1 : (b : ℝ) ≤ 2 * n) (hn : 1 ≤ n) : Real.exp (scl b) ≤ 3 * n := by
  unfold scl
  rw [Real.exp_log (by positivity)]
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma scl_nonneg (b : ℕ) : 0 ≤ scl b := Real.log_nonneg (by linarith [b.cast_nonneg (α := ℝ)])

/-- **The exchange of the edges 1 and 2.** -/
theorem near_swp (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (h : NearState S (d ∘ Equiv.swap 0 1) i) : NearState S d i := by
  obtain ⟨θ, C₁, A, hθ, hθ1, hC₁, hA, h⟩ := h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 1) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
      |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
    obtain ⟨_, _, _, _, -, -, -, -, hmod'⟩ := model_par (even_comp (Equiv.swap 0 1) hev) hH
    obtain ⟨C, n₀, hC, hcar⟩ := near_carry al be (-be) Δ A 3 hbe (by rw [abs_neg]; exact hbe) hA (by norm_num)
    refine ⟨C * C₁, by positivity, ?_⟩
    filter_upwards [h, hmod (max n₀ 1), hmod' 1, hL.eventually_ge_atTop 1] with b hb hm hm' hL1 ψ hψ m
    obtain ⟨p1, p2, -, -, p5⟩ := hm.2 m
    obtain ⟨m'⟩ := hm'.1
    obtain ⟨U, hU, hlink⟩ : ∃ U, Carry (spins S d b) (spins S (d ∘ Equiv.swap 0 1) b) 1 2 1 U ∧ ∀ (l c : ℝ) (v w : EuclideanSpace ℂ (SpinIndex (spins S d b))), 0 ≤ l → w ∈ invariantSpace (spins S d b) →
        pairCas (spins S d b) 1 2 *ᵥ v.ofLp = ((l * (l + 1) : ℝ) : ℂ) • v.ofLp → pairCas (spins S d b) 1 2 *ᵥ w.ofLp = (((l + 1) * (l + 1 + 1) : ℝ) : ℂ) • w.ofLp → pairCas (spins S d b) 0 4 *ᵥ w.ofLp = (c : ℂ) • w.ofLp →
          star v.ofLp ⬝ᵥ w.ofLp = 0 → star (U v).ofLp ⬝ᵥ (pairCas (spins S (d ∘ Equiv.swap 0 1) b) 2 3 *ᵥ (U w).ofLp) = star v.ofLp ⬝ᵥ (pairCas (spins S d b) 2 3 *ᵥ w.ofLp) := by
      rw [spins_comp]; exact exists_swp _
    have hst : IsState S (d ∘ Equiv.swap 0 1) b i (U ψ) := by
      have := carry_state hU (Or.inl rfl) (q := q S d b i) hψ
      unfold IsState; rw [q_comp]; exact this
    obtain ⟨t, c, ht, hN⟩ := hb (U ψ) hst H hH m'
    rw [hLL] at ht hN
    obtain ⟨s1, s2, s3, s4⟩ : (dat _ _ _ _ m'.F).n = (dat _ _ _ _ m.F).n ∧ (dat _ _ _ _ m'.F).al = (dat _ _ _ _ m.F).al ∧ (dat _ _ _ _ m'.F).C - (dat _ _ _ _ m'.F).A = (dat _ _ _ _ m.F).C - (dat _ _ _ _ m.F).A ∧
        (dat _ _ _ _ m'.F).be = -(dat _ _ _ _ m.F).be := dat_swap m.F m'.F
    have hF := m.he; have hF' : Frame (spins S (d ∘ Equiv.swap 0 1) b) (yy d b H) (pairCas _ 1 2) (pairCas _ 2 3) (dat _ _ _ _ m'.F) m'.e := m'.he
    have hN : Near (spins S (d ∘ Equiv.swap 0 1) b) 1 2 (dat _ _ _ _ m'.F) m'.e θ (scl b) (C₁ / √(bigL d b)) t c (U (pr (spins S d b) (yy d b H) ψ)) := by
      have : pr (spins S (d ∘ Equiv.swap 0 1) b) (yy d b H) (U ψ) = U (pr (spins S d b) (yy d b H) ψ) := hU.sec _ ψ
      rw [← this]; exact hN
    have hD' : Par al (-be) Δ (dat _ _ _ _ m'.F) := ⟨s2.trans p1.al, by rw [s4, p1.be], s3.trans p1.CA⟩
    generalize dat _ _ _ _ m.F = D at *
    generalize dat _ _ _ _ m'.F = D' at *
    obtain ⟨u, hu, hue⟩ := carry_basis (by decide) hU hF hF' s1 s2 (fun j hj => hlink (D.ell j) (rcas (yy d b H)) _ _ (D.ell_nonneg j) (by rw [mem_invariantSpace]; exact fun k => congrArg (WithLp.toLp 2) (hF.inv _ hj k))
      (hF.diag j (by omega)) (by have := hF.diag (j + 1) hj; rw [D.ell_succ] at this; exact this) (hF.sec _ hj) ((hF.orth j (by omega) (j + 1) hj).trans (ite_eq_right (by omega))))
    have ht2 : |t| ≤ A := by nlinarith [abs_nonneg t]
    obtain ⟨c₂, hc₂⟩ := hcar _ _ _ _ 1 2 1 2 D D' _ _ m.e m'.e U u hF hF' p1 hD' s1 ((le_max_left _ _).trans p2) hU.norm (fun f v => hU.one _ v) hu hue θ (scl b) (C₁ / √(bigL d b)) t c _ hθ.le hθ1 (scl_nonneg b)
      (by positivity) (scl_exp p5 ((le_max_right _ _).trans p2)) ht2 hN
    exact ⟨t, c₂, ht, by rw [mul_div_assoc]; exact hc₂⟩
  choose! C hC hk using key
  refine ⟨θ, ∑ H ∈ sectors S, C H, A, hθ, hθ1, sum_nonneg hC, hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH m
  obtain ⟨t, c, h1, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1, near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))⟩

end PairingMeasurements.StateSite
