/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the value `r² - p²` of `𝒬` from the wave in its cluster (`read_core`).
-/
import ConservedQuantity.ReadValue

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle Filter

variable {S m dn : ℕ} {lam : ℤ}

theorem gv_chi {x y z w : ℕ} (v : ℤ × ℤ → ℂ) : (gv fun s : gridSite S x y z w => chi S s * v s) = vec fun s : gridSite S x y z w => v s := by
  unfold gv
  refine congrArg _ (funext fun s => ?_)
  have e : star (chi S s) * chi S s = 1 := chi_unit _
  linear_combination v s * e

/-- The wave in its cluster: all data at one vertex. -/
structure Cluster (S x y z w R₁ : ℕ) (lam : ℤ) (J : Finset ℕ) (r : ℕ → ℕ) (C M p μ : ℝ) (v : ℤ × ℤ → ℂ) (a : ℂ) (b : ℕ → ℂ) (u : ℕ → gridSite S x y z w → ℂ) (W : ℤ × ℤ → ℂ) : Prop where
  wave : IsWave S x y z w R₁ lam C M p μ W
  others : ∀ j ∈ J, ∃ (q ν : ℝ) (W' : ℤ × ℤ → ℂ), IsWave S x y z w (r j) lam C M q ν W' ∧ ν ≠ μ ∧ (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u j s' = ν * u j s) ∧ ∑ s, ‖u j s‖ ^ 2 = 1
  coef : ∀ j ∈ J, b j = ∑ s : gridSite S x y z w, (starRingEnd ℂ) (u j s) * W s
  eig : ∀ s : gridSite S x y z w, ∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * (chi S s' * v s') = μ * (chi S s * v s)
  unit : ∑ s : gridSite S x y z w, ‖v s‖ ^ 2 = 1
  rest : ∑ s : gridSite S x y z w, ‖W s - (a * (chi S s * v s) + ∑ j ∈ J, b j * u j s)‖ ^ 2 ≤ C * M ^ (-(1 / 2) : ℝ) * Real.log M ^ 6

variable {x y z w R₁ : ℕ} {J : Finset ℕ} {r : ℕ → ℕ} {C M p μ : ℝ} {v : ℤ × ℤ → ℂ} {a : ℂ} {b : ℕ → ℂ} {u : ℕ → gridSite S x y z w → ℂ} {W : ℤ × ℤ → ℂ}

theorem Cluster.split (h : Cluster S x y z w R₁ lam J r C M p μ v a b u W) (hC : 0 ≤ C) (hM : 0 < M) (hL : 0 ≤ Real.log M) : ∃ ρ : EuclideanSpace ℂ (gridSite S x y z w),
    ‖ρ‖ ≤ √C * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3) ∧ (gv fun s => W s) = a • (vec fun s : gridSite S x y z w => v s) + ∑ j ∈ J, b j • gv (u j) + ρ := by
  have h1 := cluster_split (W := W) (v := fun s => chi S s * v s) (u := u) (J := J) a b (q := √C * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3)) (by positivity) (by
    refine h.rest.trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt hC, (quarter hM).2]; ring)
  rwa [gv_chi] at h1

theorem Cluster.unit_vec (h : Cluster S x y z w R₁ lam J r C M p μ v a b u W) : ∑ s : gridSite S x y z w, ‖chi S s * v s‖ ^ 2 = 1 := by
  rw [← h.unit]
  refine sum_congr rfl fun s _ => ?_
  have : ‖chi S s.1‖ = 1 := by rw [← norm_star]; exact norm_chi _
  rw [norm_mul, this, one_mul]

theorem Cluster.coef_le (h : Cluster S x y z w R₁ lam J r C M p μ v a b u W) (hC : 0 ≤ C) (hM : 0 < M) (hL : 1 + C ≤ Real.log M) (j : ℕ) (hj : j ∈ J) :
    ‖b j‖ ≤ √(2 * TwoReflections.Mode.kappa S R₁ + C) * √C * (Real.log M * M ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨q, ν, W', -, k2, k3, k4⟩ := h.others j hj
  rw [h.coef j hj]
  exact h.wave.coef hC hM hL k2 k3 k4 h.eig h.unit_vec

theorem Cluster.unit_other (h : Cluster S x y z w R₁ lam J r C M p μ v a b u W) (j : ℕ) (hj : j ∈ J) : ‖gv (u j)‖ = 1 := by
  obtain ⟨q, ν, W', -, -, -, k4⟩ := h.others j hj
  have := gv_norm (u j)
  rw [k4] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

open Classical in
/-- The scalar products of a packet with the other levels. -/
theorem others_small (hS : 0 < S) (hn : dn % 2 = S % 2) (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) (J : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ j ∈ J, r j ≤ S ∧ r j % 2 = S % 2 ∧ R₁ ≠ r j) (C : ℝ) (hC : 0 ≤ C) : ∃ K₃ K₄ C₀ : ℝ, 0 ≤ K₃ ∧ 0 ≤ K₄ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      ∀ M : ℝ, M = secondSmallest x y z w + 1 → 1 ≤ M → 1 + C ≤ Real.log M → C₀ ≤ M ^ (7 / 16 : ℝ) → 5 * M ^ (7 / 16 : ℝ) ≤ M →
        ∀ (p μ : ℝ) (v : ℤ × ℤ → ℂ) (a : ℂ) (b : ℕ → ℂ) (u : ℕ → gridSite S x y z w → ℂ) (W : ℤ × ℤ → ℂ), Cluster S x y z w R₁ lam J r C M p μ v a b u W →
          ‖cut (win (M ^ (7 / 16 : ℝ))) ((gv fun s : gridSite S x y z w => W s) - gv fun s => TwoReflections.Mode.flat S R₁ lam p M s)‖ ≤ √(48 * (S + 1) * C) * (M ^ (-(1 / 8) : ℝ)) ^ 2 ∧
          ∀ (k : ℝ → ℂ) (B : ℝ), Prof k B → ‖pv S x y z w R₁ k (M ^ (7 / 16 : ℝ)) p‖ ≤ K₃ * B ∧ ∀ j ∈ J, ‖inner ℂ (pv S x y z w R₁ k (M ^ (7 / 16 : ℝ)) p) (gv (u j))‖ ≤
            K₃ * B * (√C * M ^ (-(1 / 8) : ℝ)) + (K₃ * B * (√(48 * (S + 1) * C) * (M ^ (-(1 / 8) : ℝ)) ^ 2) + K₄ * B * M ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨K₃, c3, h3, -, hnorm⟩ := pv_norm (m := m) (lam := lam) hS hn R₁
  obtain ⟨c4, -, hwin⟩ := IsWave.window (m := m) (lam := lam) hS hn
  have hex : ∀ j, ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ (j ∈ J → ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → ∀ R : ℝ, c ≤ R → 5 * R ≤ M →
      ∀ (k : ℝ → ℂ) (B : ℝ), Prof k B → ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ p' ∈ Set.Ioo (0 : ℝ) 1,
        ‖inner ℂ (pv S x y z w R₁ k R p) (gv fun s => TwoReflections.Mode.flat S (r j) lam p' M s)‖ ≤ K * B / R) := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨K, c, k1, k2, k3⟩ := pv_other (m := m) (lam := lam) hS hn hR0 hRS hR₁ (hr j hj).1 (hr j hj).2.1 (hr j hj).2.2
      exact ⟨K, c, k1, by linarith, fun _ => k3⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun h => absurd h hj⟩
  choose K c hK hc hoth using hex
  refine ⟨K₃, ∑ j ∈ J, K j, |c3| + |c4| + ∑ j ∈ J, c j, h3, sum_nonneg fun j _ => hK j, fun x y z w hp M hM hM1 hL hR h5 p μ v a b u W h => ?_⟩
  have hM0 : 0 < M := by linarith
  have hcs : 0 ≤ ∑ j ∈ J, c j := sum_nonneg fun j _ => hc j
  have r3 : c3 ≤ M ^ (7 / 16 : ℝ) := by linarith [le_abs_self c3, abs_nonneg c4]
  have r4 : c4 ≤ M ^ (7 / 16 : ℝ) := by linarith [le_abs_self c4, abs_nonneg c3]
  refine ⟨hwin x y z w hp M hM r4 h5 R₁ C p μ W hC h.wave, fun k B hk => ?_⟩
  have hY := hnorm x y z w hp (M ^ (7 / 16 : ℝ)) r3 (hM ▸ h5) k B p hk
  refine ⟨hY, fun j hj => ?_⟩
  obtain ⟨q, ν, W', k1, -, k3, k4⟩ := h.others j hj
  have r5 : c j ≤ M ^ (7 / 16 : ℝ) := by
    have := single_le_sum (f := c) (fun j _ => hc j) hj
    linarith [abs_nonneg c3, abs_nonneg c4]
  have hX := hoth j hj x y z w hp M hM _ r5 h5 k B hk p h.wave.hp q k1.hp
  have hX' : K j * B / M ^ (7 / 16 : ℝ) ≤ (∑ j ∈ J, K j) * B * M ^ (-(1 / 8) : ℝ) := by
    have e1 : (M ^ (7 / 16 : ℝ))⁻¹ ≤ M ^ (-(1 / 8) : ℝ) := by rw [← Real.rpow_neg hM0.le]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    rw [div_eq_mul_inv]
    have hB := hk.nonneg
    have := single_le_sum (f := K) (fun j _ => hK j) hj
    exact mul_le_mul (mul_le_mul_of_nonneg_right this hB) e1 (by positivity) (mul_nonneg ((hK j).trans this) hB)
  exact k1.other hC hM0 hL k3 k4 (fun s hs => pv_zero hk hS (Real.one_le_rpow hM1 (by norm_num)) s hs) hY (hwin x y z w hp M hM r4 h5 (r j) C q ν W' hC k1) (hX.trans hX')

theorem vec_comb (a : ℂ) (f g : ℤ × ℤ → ℂ) : a • (vec fun s : gridSite S x y z w => f s) - (vec fun s : gridSite S x y z w => g s) = vec fun s : gridSite S x y z w => a * f s - g s := by
  ext s; rfl

open Classical in
theorem cut_sum (R : ℝ) (f : ℤ × ℤ → ℂ) : ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), ‖f q‖ ^ 2 = ‖cut (win R) (vec fun s : gridSite S x y z w => f s)‖ ^ 2 := by
  rw [norm_cut, sum_filter, sum_filter, ← sum_coe_sort]
  refine sum_congr rfl fun s _ => ?_
  by_cases hw : R / 2 ≤ nu s ∧ nu s ≤ 3 * R
  · rw [ite_eq_left hw, ite_eq_left (show win R s from hw)]
  · rw [ite_eq_right hw, ite_eq_right (show ¬win R s from hw)]

open Classical in
/-- Both inputs of the test, at one vertex. `g` is the explicit wave with real links. -/
theorem core_point (h : Cluster S x y z w R₁ lam J r C M p μ v a b u W) (hS : 0 < S) (hC : 0 ≤ C) (hM : 1 ≤ M) (hL1 : 1 + C ≤ Real.log M) {K₂ K₃ K₄ R : ℝ} (hR : 1 ≤ R)
    (k2 : 0 ≤ K₂) (k3 : 0 ≤ K₃) (k4 : 0 ≤ K₄) {g : ℤ × ℤ → ℂ}
    (w1 : ‖cut (win R) ((gv fun s : gridSite S x y z w => W s) - vec fun s : gridSite S x y z w => g s)‖ ≤ K₂ * (M ^ (-(1 / 8) : ℝ)) ^ 2)
    (w2 : ∀ (k : ℝ → ℂ) (B : ℝ), Prof k B → ‖pv S x y z w R₁ k R p‖ ≤ K₃ * B ∧ ∀ j ∈ J, ‖inner ℂ (pv S x y z w R₁ k R p) (gv (u j))‖ ≤
      K₃ * B * (√C * M ^ (-(1 / 8) : ℝ)) + (K₃ * B * (K₂ * (M ^ (-(1 / 8) : ℝ)) ^ 2) + K₄ * B * M ^ (-(1 / 8) : ℝ))) {K₁ : ℝ} (hK₁ : √(2 * TwoReflections.Mode.kappa S R₁ + C) * √C = K₁) :
    (∀ (k : ℝ → ℂ) (B : ℝ), Prof k B → ‖∑ q : gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * (a * v q - g q)‖ ≤
        B * ((K₃ * K₂ + #J * (K₁ * (K₃ * √C + K₃ * K₂ + K₄)) + K₃ * √C) * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3))) ∧
      ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), ‖a * v q - g q‖ ^ 2 ≤ ((K₂ + #J * K₁ + √C) * (Real.log M ^ 3 * M ^ (-(1 / 8) : ℝ))) ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ Real.log M := by linarith
  have hτ : 0 ≤ M ^ (-(1 / 8) : ℝ) := by positivity
  have hτ1 : M ^ (-(1 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have p1 : 0 ≤ K₁ := by rw [← hK₁]; positivity
  obtain ⟨ρ, r1, r2⟩ := h.split hC hM0 (by linarith)
  have hb := h.coef_le hC hM0 hL1
  rw [hK₁] at hb
  constructor
  · intro k B hk
    obtain ⟨y1, y2⟩ := w2 k B hk
    have := core_inner r2 (fun s hs => pv_zero hk hS hR s hs) y1 w1 r1 hb y2 (by positivity)
    rw [vec_comb, inner_vec] at this
    exact this.trans (book_inner (Nat.cast_nonneg _) hk.nonneg hτ hτ1 hL p1 k2 k3 k4 (Real.sqrt_nonneg C) rfl rfl rfl le_rfl)
  · have h1 := core_window r2 w1 r1 h.unit_other hb
    have h2 := h1.trans (book_window (Nat.cast_nonneg _) hτ hτ1 hL p1 k2 (Real.sqrt_nonneg C) rfl rfl)
    rw [vec_comb] at h2
    rw [cut_sum R fun q => a * v q - g q]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- The conditions on the size of `M`. -/
theorem sizes {C C₀ c₀ D₀ K₆ K₇ δ₀ : ℝ} (hC : 0 ≤ C) (h6 : 0 ≤ K₆) (h7 : 0 ≤ K₇) (hδ : 0 < δ₀) (hC₀ : 0 ≤ C₀) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → 1 ≤ M ∧ 1 + C ≤ Real.log M ∧ C₀ ≤ M ^ (7 / 16 : ℝ) ∧
    c₀ ≤ M ^ (7 / 16 : ℝ) ∧ 5 * M ^ (7 / 16 : ℝ) ≤ M ∧ 1 ≤ M ^ (7 / 16 : ℝ) ∧ C₀ * M ^ (7 / 16 : ℝ) ≤ M / 2 ∧ D₀ ≤ M / 2 ∧
      K₆ * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3) ≤ δ₀ ∧ K₇ * (Real.log M ^ 3 * M ^ (-(1 / 8) : ℝ)) ≤ 1 := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (large (1 + C + K₆ + K₇) (C₀ + |c₀|) (5 + 2 * C₀) (2 * D₀) (ε := min 1 δ₀) (by positivity))
  refine ⟨M₀, fun M hMM => ?_⟩
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM₀ M hMM
  have hM0 : 0 < M := by linarith
  set L := Real.log M with hLd
  set τ := M ^ (-(1 / 8) : ℝ) with hτd
  set R := M ^ (7 / 16 : ℝ) with hRd
  have hτ : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos m1 (by norm_num)
  have hL : 1 ≤ L := by linarith
  have hR0' : 0 < R := by positivity
  have hLτ : 0 ≤ L ^ 3 * τ := by positivity
  have hCR : 0 ≤ C₀ * R := by positivity
  have s1 : K₆ * (L ^ 3 * τ) ≤ δ₀ := by
    have : K₆ * (L ^ 3 * τ) ≤ (1 + C + K₆ + K₇) * (L ^ 3 * τ) := mul_le_mul_of_nonneg_right (by linarith) hLτ
    exact this.trans (m6.trans (min_le_right _ _))
  have s2 : K₇ * (L ^ 3 * τ) ≤ 1 := by
    have : K₇ * (L ^ 3 * τ) ≤ (1 + C + K₆ + K₇) * (L ^ 3 * τ) := mul_le_mul_of_nonneg_right (by linarith) hLτ
    exact this.trans (m6.trans (min_le_left _ _))
  have s3 : τ ^ 2 * L ^ 3 ≤ L ^ 3 * τ := by
    have : τ ^ 2 ≤ τ := by nlinarith
    calc τ ^ 2 * L ^ 3 ≤ τ * L ^ 3 := by gcongr
      _ = _ := mul_comm _ _
  exact ⟨m1, by linarith, by linarith [abs_nonneg c₀], by linarith [le_abs_self c₀], by linarith, Real.one_le_rpow m1 (by norm_num), by linarith, by linarith,
    (mul_le_mul_of_nonneg_left s3 h6).trans s1, s2⟩

theorem last_bound {E M A Ct K₆ : ℝ} (t1 : 0 ≤ Ct) (hM : 1 ≤ M) (hL : 1 ≤ Real.log M) (hA : M / 2 ≤ A)
    (key : E ≤ Ct * (err A (M ^ (7 / 16 : ℝ)) + K₆ * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3))) : E ≤ Ct * (7 + K₆) * (M ^ (-(1 / 4) : ℝ) * Real.log M ^ 3) := by
  refine key.trans ?_
  rw [(quarter (by linarith)).1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ t1
  have e1 := err_scale hM hA
  have e2 : (M ^ (-(1 / 8) : ℝ)) ^ 2 ≤ (M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  linarith

/-- **The value of `𝒬`** at an eigenvector whose level belongs to the wave `W`, if the rest of `W` in its cluster belongs to levels with other leg spins. -/
theorem read_core (hS : 0 < S) (hn : dn % 2 = S % 2) (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) (J : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ j ∈ J, r j ≤ S ∧ r j % 2 = S % 2 ∧ R₁ ≠ r j) (C : ℝ) (hC : 0 ≤ C) : ∃ D M₀ : ℝ, 0 ≤ D ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      ∀ M : ℝ, M = secondSmallest x y z w + 1 → M₀ ≤ M → ∀ (p μ : ℝ) (v : ℤ × ℤ → ℂ) (a : ℂ) (b : ℕ → ℂ) (u : ℕ → gridSite S x y z w → ℂ) (W : ℤ × ℤ → ℂ),
        Cluster S x y z w R₁ lam J r C M p μ v a b u W → ∀ e : ℝ, (∀ q : gridSite S x y z w, act S x y z w v q = e * v q) →
          |e - ((R₁ / 2 : ℝ) ^ 2 - p ^ 2)| ≤ D * (M ^ (-(1 / 4) : ℝ) * Real.log M ^ 3) := by
  classical
  obtain ⟨Ct, C₀, δ₀, t1, t2, t3, ht⟩ := test (m := m) (lam := lam) hS hn hR0 hRS hR₁
  obtain ⟨K₃, K₄, c₀, k3, k4, hsmall⟩ := others_small (m := m) (lam := lam) hS hn hR0 hRS hR₁ J r hr C hC
  obtain ⟨D₀, d0, hD₀⟩ := scA_near m dn lam
  set K₁ := √(2 * TwoReflections.Mode.kappa S R₁ + C) * √C with hK₁
  set K₂ := √(48 * (S + 1) * C) with hK₂
  set K₆ := K₃ * K₂ + #J * (K₁ * (K₃ * √C + K₃ * K₂ + K₄)) + K₃ * √C with hK₆
  set K₇ := K₂ + #J * K₁ + √C with hK₇
  have p1 : 0 ≤ K₁ := by positivity
  have p2 : 0 ≤ K₂ := by positivity
  have p6 : 0 ≤ K₆ := by positivity
  have p7 : 0 ≤ K₇ := by positivity
  obtain ⟨M₀, hM₀⟩ := sizes (c₀ := c₀) (D₀ := D₀) hC p6 p7 t3 (by linarith : 0 ≤ C₀)
  refine ⟨Ct * (7 + K₆), M₀, by positivity, fun x y z w hp M hM hMM p μ v a b u W h e he => ?_⟩
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := hM₀ M hMM
  have hA := abs_le.1 (hD₀ x y z w hp)
  rw [← hM] at hA
  have hA2 : M / 2 ≤ scA x y z w := by linarith [hA.1]
  obtain ⟨w1, w2⟩ := hsmall x y z w hp M hM m1 m2 m4 m5 p μ v a b u W h
  rw [gv_flat hS R₁ p (by linarith)] at w1
  obtain ⟨q1, q2⟩ := core_point h hS hC m1 m2 m6 p2 k3 k4 w1 w2 hK₁.symm
  have hL0 : 0 ≤ Real.log M := by linarith
  exact last_bound t1 m1 (by linarith) hA2 (ht x y z w hp _ m3 (m7.trans hA2) (by rw [← hM]; exact m5) p ⟨by linarith [h.wave.hp.1], h.wave.hp.2.le⟩
    _ _ (norm_alphaW S R₁ lam h.wave.hp.1 M) (norm_betaW p M).le (fun q => a * v q) e (K₆ * ((M ^ (-(1 / 8) : ℝ)) ^ 2 * Real.log M ^ 3))
    (fun q => by rw [act_smul, he]; ring) (by positivity) m9
    (fun k k' B d1 d2 d3 d4 => q1 k B ⟨⟨k', d1, d3⟩, d2, d4⟩) (q2.trans (pow_le_one₀ (by positivity) m10)))

end ConservedQuantity.Read
