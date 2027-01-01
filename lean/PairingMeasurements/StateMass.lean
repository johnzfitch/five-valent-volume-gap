/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the masses of the bands of a vector near a wave (`near_mass`), and the powers of the spin of the pair from
these masses (`op_bands`).
-/
import PairingMeasurements.StateOrder
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip
open PairingMeasurements.Wave (ew Par)

/-- One band of a wave has a bounded mass. -/
lemma ew_band (al be Δ A : ℝ) (hbe : |be| ≤ al) (hA : 0 ≤ A) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (y : ℕ) (D : Dat) (e : ℕ → SpinIndex a → ℂ) (Y : Op a) (I K : Fin 5), Frame a y (pairCas a I K) Y D e →
    Par al be Δ D → n₀ ≤ D.n → ∀ t, |t| ≤ A → ∀ k : ℕ, ‖op a I K (hat k) (SectorRow.vec D e (ew D t))‖ ≤ C := by
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨c, C, n₀, hc, hC, h⟩ := ew_near al be Δ A hbe hA
  refine ⟨√((4 * C) ^ 2 * (2 * (1 + al) * Real.exp 4)), n₀, Real.sqrt_nonneg _, fun a y D e Y I K hF hD hn t ht k => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨κ, -, h2, h3⟩ := h D hD hn t ht
  have hv : op a I K (hat k) (SectorRow.vec D e (ew D t)) = SectorRow.vec D e fun i => (hat k (D.ell i) : ℂ) * ew D t i := by rw [← opc_real]; exact opA_vec hF _ _
  rw [hv, norm_vec hF, ← hD.al]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_mass D k) (sq_nonneg (4 * C)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.1 hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hin : (1 : ℝ) + i ≤ D.n := by exact_mod_cast (by omega : 1 + i ≤ D.n)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hat_nonneg _ _)]
  by_cases h0 : hat k (D.ell i) = 0
  · rw [h0, zero_mul, zero_pow two_ne_zero]; split_ifs <;> positivity
  · rw [ite_eq_left ((hat_supp h0).trans one_lt_two)]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (√(1 + (i : ℝ)))⁻¹ := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    have hr2 : r ^ 2 = 1 / (1 + (i : ℝ)) := by rw [hr, inv_pow, Real.sq_sqrt (by positivity), one_div]
    have h4 := h3 i hi'
    rw [← hr] at h4
    have h5 : 1 / (1 + (i : ℝ)) + 1 / √(D.n : ℝ) + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2 ≤ 3 := by
      have q1 : 1 / (1 + (i : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have q2 : 1 / √(D.n : ℝ) ≤ 1 := by rw [div_le_one (Real.sqrt_pos.2 (by linarith)), Real.one_le_sqrt]; linarith
      have q3 : (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (pow_pos (by linarith) 2)]; exact pow_le_pow_left₀ (by positivity) hin 2
      linarith
    have h6 : ‖κ * (((r : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ)))‖ ≤ C * r := by
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_right h2 hr0
    have h7 : ‖ew D t i‖ ≤ 4 * C * r := by
      have := norm_le_norm_add_norm_sub' (ew D t i) (κ * (((r : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ))))
      have h8 := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      linarith
    have h9 : hat k (D.ell i) * ‖ew D t i‖ ≤ 4 * C * r := (mul_le_of_le_one_left (norm_nonneg _) (hat_le_one _ _)).trans h7
    rw [← hr2, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hat_nonneg _ _) (norm_nonneg _)) h9 2

/-- Every band has the mass `C / log M` at most. -/
def BandState (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ H ∈ sectors S, ∀ k : ℕ,
  ‖op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ)‖ ≤ C / √(bigL d b)

lemma ep_le {θ X : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (hX : 0 ≤ X) {k : ℕ} (hk : (k : ℝ) ≤ X + 4) : ep θ X k ≤ 2 + Real.exp 1 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : Real.exp (-(k : ℝ) * θ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : Real.exp ((k - X) * θ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
  have h3 : Real.exp (-X * (θ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  unfold ep; linarith

/-- A band above all spins of the pair. -/
lemma band_top {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) {X : ℝ} (hX : Real.log (1 + ((a I : ℝ) + a K) / 2) ≤ X + 1) {k : ℕ} (hk : X + 2 ≤ k) (v : EuclideanSpace ℂ (SpinIndex a)) : op a I K (hat k) v = 0 := by
  rw [op_congr hIK (g := fun _ => 0) (fun l hl hl' => ?_), op_const, Complex.ofReal_zero, zero_smul]
  by_contra h
  have h1 := abs_lt.1 (hat_supp h)
  have h2 : Real.log (1 + l) ≤ Real.log (1 + ((a I : ℝ) + a K) / 2) := Real.log_le_log (by linarith) (by linarith)
  linarith

theorem near_mass {S : ℕ} {d : Fin 4 → ℕ} (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (h : NearState S d i) : BandState S d i := by
  obtain ⟨θ, C₁, A, hθ, hθ1, hC₁, hA, h⟩ := h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ k : ℕ, ‖op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ)‖ ≤ C / √(bigL d b) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, hτ, hmod⟩ := model_par hev hH
    obtain ⟨C, n₀, hC, hw⟩ := ew_band al be Δ A hbe hA
    refine ⟨C₁ * (2 + Real.exp 1) + C₁ * C, by positivity, ?_⟩
    filter_upwards [h, hmod (max n₀ 1), hL.eventually_ge_atTop 1, eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3)))] with b k1 k3 k4 k5 ψ hψ k
    obtain ⟨m⟩ := k3.1
    obtain ⟨p1, p2, p3, p4, p5⟩ := k3.2 m
    obtain ⟨t, c, ht1, hc, hN⟩ := k1 ψ hψ H hH m
    have hsz := size_near (S := S) d hC₀ k5 p4 ((le_max_right _ _).trans p2) p3
    have hF := m.he
    generalize dat _ _ _ _ m.F = D at *
    have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
    rcases le_or_gt (k : ℝ) (scl b + 4) with hk | hk
    · have e1 : op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ) = op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ - c • SectorRow.vec D m.e (ew D t)) +
          c • op (spins S d b) 1 2 (hat k) (SectorRow.vec D m.e (ew D t)) := by
        unfold op; rw [map_sub, map_smul]; abel
      have ht3 : |t| ≤ A := by nlinarith [abs_nonneg t]
      have h1 := hw _ _ D m.e _ 1 2 hF p1 ((le_max_left _ _).trans p2) t ht3 k
      have h2 := (hN k hk).trans (mul_le_mul_of_nonneg_left (ep_le hθ hθ1 hsz.pos hk) (by positivity))
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      have h3 := mul_le_mul hc h1 (norm_nonneg _) (by positivity)
      refine (add_le_add h2 h3).trans (le_of_eq (by ring))
    · rw [band_top (by decide) hsz.high (by linarith), norm_zero]; positivity
  choose! C hC hk using key
  refine ⟨∑ H ∈ sectors S, C H, sum_nonneg hC, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH k
  exact (hb H hH ψ hψ k).trans (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))

/-- A power of the spin of the pair, from the masses of the bands. -/
lemma op_bands {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) {X δ : ℝ} (hX0 : 0 ≤ X) (hδ : 0 ≤ δ) (hX : Real.log (1 + ((a I : ℝ) + a K) / 2) ≤ X + 1) {v : EuclideanSpace ℂ (SpinIndex a)}
    (h : ∀ k : ℕ, ‖op a I K (hat k) v‖ ≤ δ) {p : ℕ} (hp : 1 ≤ p) {g : ℝ → ℝ} (hg : ∀ l, 0 ≤ l → |g l| ≤ (1 + l) ^ p) : ‖op a I K g v‖ ≤ 2 * Real.exp (4 * p) * Real.exp (p * X) * δ := by
  obtain ⟨N, hN1, hN2⟩ := exists_top hX0
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : op a I K g v = ∑ k ∈ range N, op a I K g (op a I K (hat k) v) := by
    have := sum_hat hIK (a := a) (by linarith : Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N) v
    conv_lhs => rw [← this]
    unfold op; rw [map_sum]
  have h2 : ∀ k : ℕ, ‖op a I K g (op a I K (hat k) v)‖ ≤ Real.exp p ^ (k + 1) * δ := fun k => by
    rw [op_mul]
    refine (op_le hIK (g := fun l => Real.exp p ^ (k + 1) * hat k l) (fun l hl => ?_) v).trans ?_
    · rw [abs_mul, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)]
      by_cases h0 : hat k l = 0
      · rw [h0, abs_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ((hg l hl).trans ?_) (abs_nonneg _)
        have h3 := (abs_lt.1 (hat_supp h0)).2
        have h4 : 1 + l ≤ Real.exp (k + 1) := (Real.log_le_iff_le_exp (by linarith)).1 (by linarith)
        refine (pow_le_pow_left₀ (by linarith) h4 p).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    · rw [← op_mul a I K (fun _ => Real.exp p ^ (k + 1)), op_const, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_pos (Real.exp_pos _) _).le]
      exact mul_le_mul_of_nonneg_left (h k) (pow_pos (Real.exp_pos _) _).le
  have hr : (2 : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp (p : ℝ)]
  have h3 : ∀ n : ℕ, ∑ k ∈ range n, Real.exp p ^ (k + 1) ≤ 2 * Real.exp p ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      nlinarith [pow_pos (Real.exp_pos (p : ℝ)) n]
  rw [h1]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => h2 k).trans ?_)
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ((h3 N).trans ?_) hδ
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) zero_le_two

end PairingMeasurements.StateSite
