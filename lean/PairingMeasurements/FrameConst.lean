/-
The choice of the constants for the frame bound.
-/
import PairingMeasurements.FrameBound

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

/-- The frequency with the number `s`. -/
noncomputable def ys (L : ℝ) (s : ℕ) : ℝ := Real.pi * s / (2 * L)

/-- The transform of a vector. -/
noncomputable def Tr (D : Dat) (L : ℝ) (v : ℕ → ℂ) (s : ℕ) : ℂ := ∑ i ∈ range D.n, (us D (ys L s) (pha D (ys L s)) i : ℂ) * v i

/-- The constants. -/
structure Cst (al be Δ E Cw c₁ C₁ K₁ cJ CJ θ ε₁ η₀ Y C₂ Cm G lam μ ε : ℝ) (k K l : ℕ) : Prop where
  hCw : 0 < Cw
  hc₁ : 0 < c₁
  hcJ : 0 < cJ
  hθ : 0 < θ
  hθ4 : θ ≤ 1 / 4
  hε₁ : 0 < ε₁
  hε₁8 : ε₁ ≤ 1 / 8
  hη₀ : 0 < η₀
  hη₀4 : η₀ ≤ 1 / 4
  hη₀K : η₀ ≤ 1 / (2 ^ K * 2 ^ k)
  hK0 : (0 : ℝ) < K
  hY : 0 < Y
  dY : Y = Real.pi * θ / η₀
  hC₂ : 0 ≤ C₂
  hCm : 0 < Cm
  hG : 0 < G
  dG : G = 9 * Real.exp (8 * Y ^ 2)
  hμ : 0 < μ
  hμ2 : μ ≤ η₀ ^ 2 / 4
  hlam : 0 ≤ lam
  hμe : Real.exp (-lam) = μ
  dl : l = ⌈Real.exp (lam + 2)⌉₊
  hε : 0 < ε
  hε4 : ε ≤ 1 / 4
  k1 : 12 * Cw * (Real.exp (Real.pi * θ) - 1) ^ 2 ≤ c₁ ^ 2 / 32 / 8
  k2 : 3 * (Cw * ε₁) ≤ c₁ ^ 2 / 32 / 8
  k3 : 4 * C₁ ^ 2 / 2 ^ k ≤ c₁ ^ 2 / 8 * θ ^ 2
  k4 : 16 / K * ((E + CJ) / cJ) ≤ ε₁
  k5 : G * (2 * θ / η₀) * (2 * C₂ ^ 2 * Cw) * μ ≤ c₁ ^ 2 / 32 / 8
  k6 : 4 * Real.exp 1 / (2 ^ k * (η₀ / 2)) * μ ≤ 1
  k7 : G * (2 * θ / η₀) * (Cm * (l + 32)) * ε ≤ c₁ ^ 2 / 32 / 8
  hK₁η : K₁ ^ 2 * η₀ ^ 2 ≤ c₁ ^ 2 / 8 * θ ^ 2
  w1 : ∀ D, Par al be Δ D → ∀ i < D.n, w0 D i ^ 2 ≤ Cw / (1 + i)
  w2 : ∀ D, Par al be Δ D → D.Weight (wgt D) → ∀ m ≤ D.n, (∀ i < m, D.ell i ≤ D.A / 2) → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ r : ℕ,
    Real.exp (-(r * η)) ≤ η ^ 2 → ((r + 1) * η ≤ Real.log (1 + (m : ℝ)) → c₁ * η ≤ Wb D m η r ∧ Wb D m η r ≤ C₁ * η) ∧ ((r + 1 + 1) * η ≤ Real.log (1 + (m : ℝ)) → |Wb D m η (r + 1) - Wb D m η r| ≤ K₁ * η ^ 2)
  w3 : ∀ D P, Par al be Δ D → D.Sys (wgt D) P → ∀ L ≤ Real.log D.n + 1, ∀ m ≤ D.n, (∀ i < m, D.ell i ≤ D.A / 2) → ∀ v, cJ * J m v ≤ En D P L v + CJ * nsq D v
  w4 : ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → ∀ i < D.n,
    |us D y (pha D y) i - Real.exp (lr D y D.n) * (w0 D i * Real.sin (2 * y * Real.log (1 + (i : ℝ))))| ≤ C₂ * (|w0 D i| / (1 + i)) ∧ |lr D y D.n| ≤ 4 * Y ^ 2
  w5 : ∀ D, Par al be Δ D → ∀ y, |y| ≤ Y → ∀ i < D.n, md D y i ^ 2 ≤ Cm / (1 + i)

lemma exists_cst (al be Δ E : ℝ) (hbe : |be| ≤ al) (hE : 0 ≤ E) : ∃ (Cw c₁ C₁ K₁ cJ CJ θ ε₁ η₀ Y C₂ Cm G lam μ ε : ℝ) (k K l : ℕ), Cst al be Δ E Cw c₁ C₁ K₁ cJ CJ θ ε₁ η₀ Y C₂ Cm G lam μ ε k K l := by
  have hpi := Real.pi_pos
  obtain ⟨_, Cw, _, hCw, w1⟩ := w0_bounds al be Δ hbe
  obtain ⟨c₁, C₁, K₁, hc₁, hC₁, hK₁, w2⟩ := Wb_bounds al be Δ hbe
  obtain ⟨cJ, CJ, hcJ, hCJ, w3⟩ := energy_jump al be Δ hbe
  -- the frequency cut
  obtain ⟨θ₀, hθ₀, t1⟩ := tiny (X := 768 * Cw) (b := c₁ ^ 2 / 32 / 8) (by positivity) (by positivity)
  obtain ⟨θ, dθ⟩ : ∃ x, x = min (1 / 4) θ₀ := ⟨_, rfl⟩
  have hθ : 0 < θ := dθ ▸ lt_min (by norm_num) hθ₀
  have hθ4 : θ ≤ 1 / 4 := dθ ▸ min_le_left _ _
  have k1 : 12 * Cw * (Real.exp (Real.pi * θ) - 1) ^ 2 ≤ c₁ ^ 2 / 32 / 8 := by
    have b0 : Real.pi * θ ≤ 1 := by nlinarith [Real.pi_lt_four]
    have b1 := (abs_le.1 (Real.abs_exp_sub_one_le (x := Real.pi * θ) (by rwa [abs_of_pos (by positivity)]))).2
    rw [abs_of_pos (by positivity)] at b1
    have b2 : Real.exp (Real.pi * θ) - 1 ≤ 8 * θ := by nlinarith [Real.pi_lt_four]
    have b3 : 0 ≤ Real.exp (Real.pi * θ) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
    have b4 := t1 θ hθ.le (dθ ▸ min_le_right _ _)
    calc _ ≤ 12 * Cw * (8 * θ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b3 b2 2) (by positivity)
      _ = 768 * Cw * θ * θ := by ring
      _ ≤ 768 * Cw * θ * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith
  -- the scales
  obtain ⟨ε₀, hε₀, t2⟩ := tiny (X := 3 * Cw) (b := c₁ ^ 2 / 32 / 8) (by positivity) (by positivity)
  obtain ⟨ε₁, dε₁⟩ : ∃ x, x = min (1 / 8) ε₀ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := dε₁ ▸ lt_min (by norm_num) hε₀
  have k2 : 3 * (Cw * ε₁) ≤ c₁ ^ 2 / 32 / 8 := by linarith [t2 ε₁ hε₁.le (dε₁ ▸ min_le_right _ _)]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * C₁ ^ 2 / (c₁ ^ 2 / 8 * θ ^ 2)) (show (1 : ℝ) < 2 by norm_num)
  have k3 : 4 * C₁ ^ 2 / 2 ^ k ≤ c₁ ^ 2 / 8 * θ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hk
    rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * ((E + CJ) / cJ) / ε₁)
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have k4 : 16 / K * ((E + CJ) / cJ) ≤ ε₁ := by
    rw [div_lt_iff₀ hε₁] at hK
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]; linarith
  obtain ⟨e₀, he₀, t3⟩ := tiny (X := K₁ ^ 2) (b := c₁ ^ 2 / 8 * θ ^ 2) (by positivity) (by positivity)
  obtain ⟨η₀, dη₀⟩ : ∃ x, x = min (1 / 4) (min e₀ (1 / (2 ^ K * 2 ^ k))) := ⟨_, rfl⟩
  have hη₀ : 0 < η₀ := dη₀ ▸ lt_min (by norm_num) (lt_min he₀ (by positivity))
  obtain ⟨Y, dY⟩ : ∃ x, x = Real.pi * θ / η₀ := ⟨_, rfl⟩
  have hη₀4 : η₀ ≤ 1 / 4 := dη₀ ▸ min_le_left _ _
  have hη₀e : η₀ ≤ e₀ := dη₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη₀K : η₀ ≤ 1 / (2 ^ K * 2 ^ k) := dη₀ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hK₁η : K₁ ^ 2 * η₀ ^ 2 ≤ c₁ ^ 2 / 8 * θ ^ 2 := t3 (η₀ ^ 2) (by positivity) (by nlinarith)
  have hY : 0 < Y := by rw [dY]; positivity
  obtain ⟨C₂, hC₂, w4⟩ := us_sine al be Y
  obtain ⟨_, Cm, _, hCm, w5⟩ := md_bounds al be Δ Y hbe
  obtain ⟨G, dG⟩ : ∃ x, x = 9 * Real.exp (8 * Y ^ 2) := ⟨_, rfl⟩
  have hG : 0 < G := by rw [dG]; positivity
  -- the left end
  obtain ⟨m₁, hm₁, t4⟩ := tiny (X := G * (2 * θ / η₀) * (2 * C₂ ^ 2 * Cw)) (b := c₁ ^ 2 / 32 / 8) (by positivity) (by positivity)
  obtain ⟨m₂, hm₂, t5⟩ := tiny (X := 4 * Real.exp 1 / (2 ^ k * (η₀ / 2))) (b := 1) (by positivity) one_pos
  obtain ⟨μ, dμ⟩ : ∃ x, x = min (min 1 (η₀ ^ 2 / 4)) (min m₁ m₂) := ⟨_, rfl⟩
  have hμ : 0 < μ := dμ ▸ lt_min (lt_min one_pos (by positivity)) (lt_min hm₁ hm₂)
  have hμ1 : μ ≤ 1 := dμ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ η₀ ^ 2 / 4 := dμ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have k5 := t4 μ hμ.le (dμ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have k6 := t5 μ hμ.le (dμ ▸ (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨lam, dlam⟩ : ∃ x, x = -Real.log μ := ⟨_, rfl⟩
  have hlam : 0 ≤ lam := dlam ▸ neg_nonneg.2 (Real.log_nonpos hμ.le hμ1)
  have hμe : Real.exp (-lam) = μ := by rw [dlam, neg_neg, Real.exp_log hμ]
  obtain ⟨l, dl⟩ : ∃ x, x = ⌈Real.exp (lam + 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨e₁, he₁, t6⟩ := tiny (X := G * (2 * θ / η₀) * (Cm * (l + 32))) (b := c₁ ^ 2 / 32 / 8) (by positivity) (by positivity)
  obtain ⟨ε, dε⟩ : ∃ x, x = min (1 / 4) e₁ := ⟨_, rfl⟩
  have hε : 0 < ε := dε ▸ lt_min (by norm_num) he₁
  have k7 := t6 ε hε.le (dε ▸ min_le_right _ _)
  exact ⟨Cw, c₁, C₁, K₁, cJ, CJ, θ, ε₁, η₀, Y, C₂, Cm, G, lam, μ, ε, k, K, l, hCw, hc₁, hcJ, hθ, hθ4, hε₁, dε₁ ▸ min_le_left _ _, hη₀, hη₀4, hη₀K, hK0, hY, dY, hC₂, hCm, hG, dG, hμ, hμ2, hlam, hμe, dl, hε, dε ▸ min_le_left _ _,
    k1, k2, k3, k4, k5, k6, k7, hK₁η, fun D hD i hi => (w1 D hD i hi).1, w2, w3, w4, fun D hD y hy i hi => (w5 D hD y hy i hi).1⟩

/-- The number of the blocks and of the frequencies. -/
lemma grid {θ η₀ L : ℝ} {k K : ℕ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hη₀ : 0 < η₀) (hη₀4 : η₀ ≤ 1 / 4) (hη₀K : η₀ ≤ 1 / (2 ^ K * 2 ^ k)) (hLθ : η₀ / θ < L) :
    ∃ (R S : ℕ) (η : ℝ), 0 < η ∧ L = η * R ∧ η₀ / 2 ≤ η ∧ η ^ 2 ≤ η₀ ^ 2 ∧ η₀ ^ 2 / 4 ≤ η ^ 2 ∧ η ≤ 1 / 4 ∧ 2 ^ K * (2 ^ k * η) ≤ 1 ∧ 2 ^ k * η ≤ 1 ∧ 0 < S ∧ (S : ℝ) ≤ θ * R ∧ θ * R ≤ 2 * S ∧ S ≤ R ∧ (S : ℝ) ≤ 2 * θ / η₀ * L := by
  have hL0 : 0 < L := lt_trans (by positivity) hLθ
  rw [div_lt_iff₀ hθ] at hLθ
  have hLη : η₀ ≤ L := by nlinarith
  -- the blocks
  obtain ⟨R, dR⟩ : ∃ x, x = ⌈L / η₀⌉₊ := ⟨_, rfl⟩
  have hR : 0 < R := dR ▸ Nat.ceil_pos.2 (by positivity)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨η, dη⟩ : ∃ x, x = L / R := ⟨_, rfl⟩
  have hη : 0 < η := by rw [dη]; positivity
  have hLR : L = η * R := by rw [dη]; field_simp
  have hη1 : η ≤ η₀ := by
    have := Nat.le_ceil (L / η₀)
    rw [← dR] at this
    rw [div_le_iff₀ hη₀] at this
    rw [dη, div_le_iff₀ hR0]; linarith
  have hη2 : η₀ / 2 ≤ η := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ L / η₀ by positivity)
    rw [← dR] at a1
    have a2 : (R : ℝ) * η₀ ≤ 2 * L := by
      have a3 := mul_lt_mul_of_pos_right a1 hη₀
      rw [add_mul, div_mul_cancel₀ _ hη₀.ne'] at a3
      linarith
    rw [dη, div_le_div_iff₀ (by norm_num) hR0]; linarith
  have hηsq : η ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hη.le hη1 2
  have hηsq2 : η₀ ^ 2 / 4 ≤ η ^ 2 := by have := pow_le_pow_left₀ (by positivity) hη2 2; linarith [this, show (η₀ / 2) ^ 2 = η₀ ^ 2 / 4 by ring]
  have hη4 : η ≤ 1 / 4 := hη1.trans hη₀4
  have hKk : 2 ^ K * (2 ^ k * η) ≤ 1 := by
    have : η ≤ 1 / (2 ^ K * 2 ^ k) := hη1.trans hη₀K
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hkη : 2 ^ k * η ≤ 1 := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans hKk
  obtain ⟨S, dS⟩ : ∃ x, x = ⌊θ * R⌋₊ := ⟨_, rfl⟩
  have hθR : 1 ≤ θ * R := by
    have := Nat.le_ceil (L / η₀)
    rw [← dR] at this
    have h1 : 1 / θ ≤ L / η₀ := by rw [div_le_div_iff₀ hθ hη₀]; linarith
    have h2 := mul_le_mul_of_nonneg_left (h1.trans this) hθ.le
    rwa [mul_one_div_cancel hθ.ne'] at h2
  have hS : 0 < S := dS ▸ Nat.floor_pos.2 hθR
  have hS1 : (S : ℝ) ≤ θ * R := dS ▸ Nat.floor_le (by positivity)
  have hS2 : θ * R ≤ 2 * S := by
    have := Nat.lt_floor_add_one (θ * R)
    have h1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    rw [← dS] at this
    linarith
  have hSR : S ≤ R := by
    have : (S : ℝ) ≤ R := hS1.trans (by nlinarith)
    exact_mod_cast this
  have hSL : (S : ℝ) ≤ 2 * θ / η₀ * L := by
    have h1 : (R : ℝ) * η₀ ≤ 2 * L := by rw [hLR]; nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hη₀]
    nlinarith
  exact ⟨R, S, η, hη, hLR, hη2, hηsq, hηsq2, hη4, hKk, hkη, hS, hS1, hS2, hSR, hSL⟩

end PairingMeasurements.Frame
