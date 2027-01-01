/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in a good order of the outer spins an eigenvector is, in every sector, an exact wave in the pair `(1, 2)`, up to
a small error in the bands (`start_near`).
-/
import PairingMeasurements.StateGrid

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip
open ConservedQuantity.Middle (nu)
open PairingMeasurements.Wave (ew)

/-- The scale of the bands. -/
noncomputable def scl (b : ℕ) : ℝ := Real.log (b + 1)

/-- `v` is a wave in the pair `(1, 2)` in every sector: the statement for the states at the level `i`. -/
def NearState (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) : Prop := ∃ θ C A : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ H ∈ sectors S, ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
  |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ)

/-- The bound in one sector. -/
def SecNear (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) (H : ℤ) (θ C A : ℝ) : Prop := ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
  |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (bigL d b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ)

lemma near_mono {a : Fin 5 → ℕ} {I K : Fin 5} {D : Dat} {e : ℕ → SpinIndex a → ℂ} {θ X δ δ' t : ℝ} {c : ℂ} {v : EuclideanSpace ℂ (SpinIndex a)} (h : Near a I K D e θ X δ t c v) (hδ : δ ≤ δ') : Near a I K D e θ X δ' t c v :=
  ⟨h.1.trans hδ, fun k hk => (h.2 k hk).trans (mul_le_mul_of_nonneg_right hδ (ep_pos _ _ _).le)⟩

/-- A smaller scale. -/
lemma near_scale {a : Fin 5 → ℕ} {I K : Fin 5} {D : Dat} {e : ℕ → SpinIndex a → ℂ} {θ X X' δ t : ℝ} {c : ℂ} {v : EuclideanSpace ℂ (SpinIndex a)} (h : Near a I K D e θ X δ t c v) (hθ : 0 ≤ θ) (hX : X' ≤ X) (hδ : 0 ≤ δ) :
    Near a I K D e θ X' δ t c v := by
  refine ⟨h.1, fun k hk => (h.2 k (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hδ)⟩
  unfold ep
  refine add_le_add (add_le_add le_rfl ?_) ?_ <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith

lemma scl_le (d : Fin 4 → ℕ) (b : ℕ) : scl b ≤ bigL d b := by
  have h : ((b : ℕ) : ℝ) ≤ secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast le_secondSmallest
  unfold scl bigL bigM
  exact Real.log_le_log (by positivity) (by linarith)

/-- Finitely many sectors. -/
lemma near_of_sec {S : ℕ} {d : Fin 4 → ℕ} {i : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (h : ∀ H ∈ sectors S, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ SecNear S d i H θ C A) : NearState S d i := by
  choose! C A hC hA h using h
  refine ⟨θ, ∑ H ∈ sectors S, C H, ∑ H ∈ sectors S, A H, hθ, hθ1, sum_nonneg hC, sum_nonneg hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 h] with b hb ψ hψ H hH m
  obtain ⟨t, c, h1, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1.trans (single_le_sum hA hH), near_scale (near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))) hθ.le (scl_le d b) (div_nonneg (sum_nonneg hC) (Real.sqrt_nonneg _))⟩

lemma norm_pr (a : Fin 5 → ℕ) (y : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖pr a y v‖ ≤ ‖v‖ := by
  have := op_le_const (a := a) (I := 0) (K := 4) (f := fun l => if 2 * l = y then 1 else 0) (by decide) zero_le_one (fun l _ => by split_ifs <;> simp) v
  rw [one_mul] at this; exact this

lemma vec_sub (D : Dat) {a : Fin 5 → ℕ} (e : ℕ → SpinIndex a → ℂ) (u w : ℕ → ℂ) : SectorRow.vec D e (fun i => u i - w i) = SectorRow.vec D e u - SectorRow.vec D e w := by
  have h := vec_add (D := D) (e := e) u fun i => (-1) * w i
  rw [State.vec_smul, neg_one_smul, ← sub_eq_add_neg] at h
  rw [← h]; congr 1; funext i; ring

lemma er_mono {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (h : N ≤ 4 * M) (i : ℕ) : er M i ≤ 2 * er N i := by
  have h1 : √N ≤ 2 * √M := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hM.le]; linarith
  have h2 : 1 / √M ≤ 2 * (1 / √N) := by
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 hM) (Real.sqrt_pos.2 hN)]; linarith
  have h3 : 0 ≤ 1 / (1 + (i : ℝ)) := by positivity
  unfold er; linarith

lemma ew_er {n i : ℕ} (hi : i < n) : (√(1 + (i : ℝ)))⁻¹ * (1 / (1 + (i : ℝ)) + 1 / √(n : ℝ) + (1 + (i : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ 2 * er n i := by
  have hn : (1 : ℝ) + i ≤ n := by exact_mod_cast (by omega : 1 + i ≤ n)
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + (i : ℝ)) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 1 + i := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith
  have hrn : r ≤ √n := by rw [hr]; exact Real.sqrt_le_sqrt hn
  have hq2 := Real.sq_sqrt hn0.le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(n : ℝ) := ⟨_, rfl⟩
  rw [← hq] at hrn hq2
  have hq0 : 0 < q := by linarith
  have h1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have h2 : r⁻¹ * ((1 + (i : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤ 1 / q := by
    rw [← hr2, ← hq2, show r⁻¹ * ((r ^ 2) ^ 2 / (q ^ 2) ^ 2) = r ^ 3 / q ^ 4 by field_simp, div_le_div_iff₀ (by positivity) hq0]
    have := pow_le_pow_left₀ (by linarith) hrn 3
    nlinarith
  have h3 : 0 ≤ 1 / (1 + (i : ℝ)) + 1 / q := by positivity
  have h4 : 0 ≤ 1 / (1 + (i : ℝ)) := by positivity
  unfold er
  rw [← hr, ← hq, mul_add]
  have := mul_le_of_le_one_left h3 h1
  linarith

/-- The rest is small against every power of the logarithm. -/
lemma rest_small (d : Fin 4 → ℕ) (C : ℝ) : ∀ᶠ b in atTop, C * bigM d b ^ (-(1 / 4) : ℝ) ≤ (1 / √(bigL d b) * Real.exp (-(bigL d b) * (1 / 16))) ^ 2 := by
  have hM := ThreePairings.Word.bigM_tendsto d
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp hM
  have h1 : Tendsto (fun x : ℝ => |C| * (x ^ (1 : ℝ) * Real.exp (-(1 / 8) * x))) atTop (𝓝 (|C| * 0)) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 8) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  filter_upwards [(h1.comp hL).eventually_le_const one_pos, hL.eventually_ge_atTop 1, hM.eventually_gt_atTop 0] with b h2 h3 h4
  have h5 : bigM d b = Real.exp (bigL d b) := (Real.exp_log h4).symm
  simp only [Function.comp_apply, Real.rpow_one] at h2
  generalize bigL d b = L at *
  have hL0 : 0 < L := by linarith
  rw [h5, ← Real.exp_mul, mul_pow, div_pow, one_pow, Real.sq_sqrt hL0.le, ← Real.exp_nat_mul, one_div_mul_eq_div, le_div_iff₀ hL0]
  have e1 : Real.exp (L * (-(1 / 4))) = Real.exp (-(1 / 8) * L) * Real.exp (((2 : ℕ) : ℝ) * (-L * (1 / 16))) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e1]
  have h6 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (((2 : ℕ) : ℝ) * (-L * (1 / 16)))).le
  rw [one_mul] at h6
  refine le_trans ?_ h6
  have h7 : 0 ≤ Real.exp (-(1 / 8) * L) * Real.exp (((2 : ℕ) : ℝ) * (-L * (1 / 16))) * L := by positivity
  calc _ = C * (Real.exp (-(1 / 8) * L) * Real.exp (((2 : ℕ) : ℝ) * (-L * (1 / 16))) * L) := by ring
    _ ≤ |C| * (Real.exp (-(1 / 8) * L) * Real.exp (((2 : ℕ) : ℝ) * (-L * (1 / 16))) * L) := mul_le_mul_of_nonneg_right (le_abs_self C) h7
    _ = _ := by ring

/-- **The start.** -/
theorem start_near {S : ℕ} {d : Fin 4 → ℕ} (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (hw : WaveOnGrid S d i) : NearState S d i := by
  obtain ⟨R, Cg, A, hR0, hR, hR2, hCg, hA, hg⟩ := hw
  refine near_of_sec (θ := 1 / 4) (by norm_num) le_rfl fun H hH => ?_
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨C₁, hC₁, h1⟩ := wave_coef S hS (1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) al Cg (by positivity) hal hCg
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, h2⟩ := ew_near al be Δ 1 hbe zero_le_one
  obtain ⟨C₃, hC₃, h3⟩ := band_coef al 4 hal (by norm_num)
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 * C₁ + C₁ / c₂ * (2 * C₂) + 1 := ⟨_, rfl⟩
  have hC50 : 1 ≤ C₅ := by rw [hC₅]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨C₁ / c₂ + C₃ * C₅, A, by positivity, hA, ?_⟩
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  filter_upwards [hg, hmod (max n₂ 1), eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3))), hL.eventually_ge_atTop 1, rest_small d Cg] with b hb hbm hb8 hL1 hrest ψ hψ mo
  obtain ⟨hF, hM1, hM2⟩ := fam_spins S d hb8
  obtain ⟨hD, hn0, -, hn1, hn2⟩ := hbm.2 mo
  obtain ⟨P, P', hP⟩ := model_pair mo
  obtain ⟨U, w, hU, hX, hW, hw⟩ := exists_iso (spins S d b) hS
  obtain ⟨σ, p, α, β, g, F, hσ, hp1, hpL, hα, hβ, hgn, hFw, hψF⟩ := hb ψ hψ U hU
  have hev' : Even (spins S d b 0 + spins S d b 1 + spins S d b 2 + spins S d b 3 + spins S d b 4) := by
    change Even (S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3))
    rw [show S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3) = (S + d 0 + d 1 + d 2 + d 3) + 2 * (2 * b) by ring]
    exact hev.add (even_two_mul _)
  have hy : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + H := by
    have h4 : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast mo.hy
    rw [h4]; change _ = (((b + d 3 : ℕ) : ℝ)) + H; push_cast; ring
  generalize hDD : dat _ _ _ _ mo.F = D at *
  have hnp : (1 : ℝ) ≤ D.n := by exact_mod_cast (le_max_right _ _).trans hn0
  have hn00 : (0 : ℝ) < D.n := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hM0 : 0 < bigM d b := by linarith
  have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
  have hinv : ψ - g • U F ∈ invariantSpace (spins S d b) := Submodule.sub_mem _ (by rcases hψ with h | h <;> exact h.1) (Submodule.smul_mem _ _ (hU.mem _))
  have hexp : Real.exp (bigL d b) ≤ 4 * D.n := by unfold bigL; rw [Real.exp_log hM0]; linarith
  -- the rest
  let ρ : ℕ → ℝ := fun i => ‖co mo.e (ψ - g • U F) i‖
  have hρ : ∑ i ∈ range D.n, ρ i ^ 2 ≤ (1 / √(bigL d b) * C₅ * Real.exp (-(bigL d b) * (1 / 16))) ^ 2 := by
    have q1 := norm_co hP.frame (pr_mem (y := (yy d b H : ℕ)) hinv)
    have q2 : ∑ i ∈ range D.n, ρ i ^ 2 = ∑ i ∈ range D.n, ‖co mo.e (pr (spins S d b) (yy d b H : ℕ) (ψ - g • U F)) i‖ ^ 2 := sum_congr rfl fun i hi => by rw [co_pr hP.frame _ (mem_range.1 hi)]
    rw [q2, ← q1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_pr _ _ _) 2).trans (hψF.trans (hrest.trans ?_))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) hC50
  have hco : ∀ i, co mo.e ψ i = g * co mo.e (U F) i + co mo.e (ψ - g • U F) i := fun i => by
    simp only [co_inner, inner_sub_right, inner_smul_right]; ring
  have hera : ∀ i, er (bigM d b) i ≤ 2 * er D.n i := fun i => er_mono hM0 hn00 (by linarith) i
  -- the conclusion from the coordinates
  have hfin : ∀ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A → ‖c‖ ≤ C₁ / c₂ / √(bigL d b) → (∀ i < D.n, ‖co mo.e ψ i - c * ew D t i‖ ≤ 1 / √(bigL d b) * C₅ * er D.n i + ρ i) →
      ∃ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 D mo.e (1 / 4) (bigL d b) ((C₁ / c₂ + C₃ * C₅) / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun t c ht hc hz => by
    refine ⟨t, c, ht, hc.trans ?_, fun k hk => ?_⟩
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsL.le
    · have hv : pr (spins S d b) (yy d b H) ψ - c • SectorRow.vec D mo.e (ew D t) = SectorRow.vec D mo.e fun i => co mo.e ψ i - c * ew D t i := by
        rw [vec_sub, State.vec_smul]
        congr 1
        rw [← vec_co hP.frame (pr_mem (y := (yy d b H : ℕ)) (by rcases hψ with h | h <;> exact h.1))]
        exact (vec_congr fun i hi => (co_pr hP.frame _ hi).symm).symm
      rw [hv]
      refine (h3 _ _ D mo.e _ 1 2 hP.frame hD.al (bigL d b) (1 / √(bigL d b) * C₅) D.n (by linarith) (by positivity) hexp hn00 _ ρ hz (fun i _ => norm_nonneg _) hρ k hk).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (ep_pos _ _ _).le
      rw [add_div, show C₃ * (1 / √(bigL d b) * C₅) = C₃ * C₅ / √(bigL d b) by ring]
      exact le_add_of_nonneg_left (by positivity)
  -- a sector with a wave
  have hmatch : ∀ q : ℝ, |q| ≤ 1 → |q| * bigL d b ≤ A → (∃ c : ℂ, ‖c‖ ≤ C₁ ∧ ∀ i < D.n, ‖co mo.e (U F) i - c * wf q (1 + i)‖ ≤ C₁ * er (bigM d b) i) →
      ∃ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 D mo.e (1 / 4) (bigL d b) ((C₁ / c₂ + C₃ * C₅) / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun q hq hqL hc => by
    obtain ⟨c, hc1, hc3⟩ := hc
    have hq2 : |q / 2| ≤ |q| := by rw [abs_div, abs_two]; linarith [abs_nonneg q]
    obtain ⟨κ, hκ1, hκ2, hκ⟩ := h2 D hD ((le_max_left _ _).trans hn0) (q / 2) (hq2.trans hq)
    have hκ0 : κ ≠ 0 := norm_pos_iff.1 (hc₂.trans_le hκ1)
    have hcn : ‖g * c / κ‖ ≤ C₁ / c₂ / √(bigL d b) := by
      rw [norm_div, norm_mul, div_div, mul_comm c₂, ← div_div, div_eq_mul_one_div C₁, mul_comm C₁]
      exact div_le_div₀ (by positivity) (mul_le_mul hgn hc1 (norm_nonneg _) (by positivity)) hc₂ hκ1
    refine hfin (q / 2) (g * c / κ) ((mul_le_mul_of_nonneg_right hq2 (by linarith)).trans hqL) hcn fun i hi => ?_
    have e1 : ((√(1 + (i : ℝ)))⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(2 * (q / 2) * Real.log (1 + i)) : ℝ) : ℂ)) = wf q (1 + i) := by
      unfold wf Middle.ph; congr 2; push_cast; ring
    have h5 := hκ i hi
    rw [e1, mul_assoc] at h5
    replace h5 := h5.trans (mul_le_mul_of_nonneg_left (ew_er hi) hC₂)
    have h6 := (hc3 i hi).trans (mul_le_mul_of_nonneg_left (hera i) hC₁)
    have e2 : co mo.e ψ i - g * c / κ * ew D (q / 2) i = g * (co mo.e (U F) i - c * wf q (1 + i)) - g * c / κ * (ew D (q / 2) i - κ * wf q (1 + i)) + co mo.e (ψ - g • U F) i := by
      rw [hco i]; field_simp; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h7 := mul_le_mul hgn h6 (norm_nonneg _) (by positivity)
    have h8 := mul_le_mul hcn h5 (norm_nonneg _) (by positivity)
    have h9 : 0 ≤ 1 / √(bigL d b) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]
    linear_combination h7 + h8 + h9
  by_cases hy1 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 - σ * R
  · exact hmatch p hp1 hpL ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).1 hy1)
  by_cases hy2 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + σ * R
  · have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    refine hmatch (-p) (by rw [abs_neg]; exact hp1) (by rw [abs_neg]; exact hpL)
      ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 (-σ) hσ' (-p) (by rw [abs_neg]; exact hp1) β α hβ hα F (fun q => ?_) _ D mo.e hD.al hP.frame hP.pres).1 (by rw [hy2]; ring))
    rw [neg_neg, neg_neg, add_comm (β * _ * _)]; exact hFw q
  · refine hfin 0 0 (by rw [abs_zero, zero_mul]; exact hA) (by rw [norm_zero]; positivity) fun i hi => ?_
    have h6 := ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).2 hy1 hy2 i hi).trans (mul_le_mul_of_nonneg_left (hera i) hC₁)
    rw [zero_mul, sub_zero, hco i]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    have h7 := mul_le_mul hgn h6 (norm_nonneg _) (by positivity)
    have h9 : 0 ≤ 1 / √(bigL d b) * (C₁ / c₂ * (2 * C₂) + 1) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]; linarith

end PairingMeasurements.StateSite
