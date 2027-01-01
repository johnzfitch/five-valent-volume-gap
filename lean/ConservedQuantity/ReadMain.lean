/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3 from the wave in its cluster.
-/
import TwoReflections.CountCluster
import ConservedQuantity.ReadTest
import ConservedQuantity.ReadReduce

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle Filter ThreePairings PhaseRule

variable {S m dn : ℕ} {lam : ℤ}

/-- The errors of the two values together. -/
theorem value_error {x x' q A M p t D C E L Rr : ℝ} {D₀ : ℝ} (hs : t = 1 ∨ t = -1) (hM : 1 ≤ M) (hL : 1 ≤ L) (hA : M / 2 ≤ A) (hAM : |A - M| ≤ D₀) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hD₀ : 0 ≤ D₀)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hR : 0 ≤ Rr) (h1 : |x - x'| ≤ E / A) (h2 : |x' - ((Rr / 2) ^ 2 - p ^ 2)| ≤ D * (M ^ (-(1 / 4) : ℝ) * L ^ 3)) (h3 : |q / (2 * M) - Rr * p| ≤ C * M ^ (-(1 / 4) : ℝ)) :
    ‖((x : ℂ) + Complex.I * ((t * q / (2 * A) : ℝ) : ℂ)) - ((Rr / 2 : ℝ) + Complex.I * (t * p : ℝ)) ^ 2‖ ≤ (2 * E + D + C + 2 * (Rr + C) * D₀) * M ^ (-(1 / 4) : ℝ) * L ^ 4 := by
  have hM0 : 0 < M := by linarith
  have hA0 : 0 < A := by linarith
  have ht : t ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hta : |t| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set X := M ^ (-(1 / 4) : ℝ) with hX
  have hX0 : 0 < X := by positivity
  have hXM : 1 / M ≤ X := by rw [hX, one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have hX1 : X ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  have e : ((x : ℂ) + Complex.I * ((t * q / (2 * A) : ℝ) : ℂ)) - ((Rr / 2 : ℝ) + Complex.I * (t * p : ℝ)) ^ 2 =
      ((x - ((Rr / 2) ^ 2 - p ^ 2) : ℝ) : ℂ) + Complex.I * ((t * (q / (2 * A) - Rr * p) : ℝ) : ℂ) := by
    have ht' : (t : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg Complex.ofReal ht
    push_cast
    linear_combination (-(p : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq + (p : ℂ) ^ 2 * ht'
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hta, one_mul]
  have hAi : 1 / A ≤ 2 * X := by
    have : 1 / A ≤ 2 * (1 / M) := by rw [div_le_iff₀ hA0]; have : 2 * (1 / M) * (M / 2) = 1 := by field_simp
                                     nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * (1 / M))]
    linarith
  have a1 : |x - ((Rr / 2) ^ 2 - p ^ 2)| ≤ 2 * E * X + D * (X * L ^ 3) := by
    have b1 : E / A ≤ 2 * E * X := by rw [div_eq_mul_one_div]; nlinarith [mul_le_mul_of_nonneg_left hAi hE]
    calc _ = |(x - x') + (x' - ((Rr / 2) ^ 2 - p ^ 2))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h1.trans b1) h2)
  have a2 : |q / (2 * A) - Rr * p| ≤ C * X + 2 * (Rr + C) * D₀ * X := by
    have b1 : |q / (2 * M)| ≤ Rr + C := by
      have c1 : |Rr * p| ≤ Rr := by rw [abs_mul, abs_of_nonneg hR, abs_of_pos hp.1]; exact mul_le_of_le_one_right hR hp.2.le
      have c2 : C * X ≤ C := mul_le_of_le_one_right hC hX1
      calc |q / (2 * M)| = |(q / (2 * M) - Rr * p) + Rr * p| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have b2 : q / (2 * A) - q / (2 * M) = q / (2 * M) * ((M - A) * (1 / A)) := by field_simp
    have b3 : |q / (2 * A) - q / (2 * M)| ≤ (Rr + C) * (D₀ * (2 * X)) := by
      rw [b2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / A), abs_sub_comm]
      gcongr
    calc _ = |(q / (2 * A) - q / (2 * M)) + (q / (2 * M) - Rr * p)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have l3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have l4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hZ : 0 ≤ (2 * E + C + 2 * (Rr + C) * D₀) * X := by positivity
  have c1 : D * (X * L ^ 3) ≤ D * (X * L ^ 4) := by gcongr
  have c2 : (2 * E + C + 2 * (Rr + C) * D₀) * X ≤ (2 * E + C + 2 * (Rr + C) * D₀) * X * L ^ 4 := le_mul_of_one_le_right hZ l4
  linarith

/-- `𝒯` at a level. -/
theorem calT_value {a : Fin 5 → ℕ} {t : ℝ} {ψ : EuclideanSpace ℂ (SpinIndex a)} (h : IsUnitEigen a t ψ) : Matrix.toEuclideanLin (calT a) ψ = ((t / (2 * scaleA a) : ℝ) : ℂ) • ψ := by
  have h1 : Matrix.toEuclideanLin (opT a) ψ = ((t / 8 : ℝ) : ℂ) • ψ := by
    have h2 := congrArg (fun φ => (8 : ℂ)⁻¹ • φ) h.2.2
    simp only [smul_smul] at h2
    rw [inv_mul_cancel₀ (by norm_num), one_smul] at h2
    rw [h2]; congr 1; push_cast; ring
  unfold calT
  rw [map_smul, LinearMap.smul_apply, h1, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have := one_le_scaleA a
  field_simp; ring

theorem tendsto_bigM (d : Fin 4 → ℕ) : Tendsto (bigM d) atTop atTop := by
  refine tendsto_atTop_mono (f := fun b : ℕ => (b : ℝ)) (fun b => ?_) tendsto_natCast_atTop_atTop
  have h : ((b : ℕ) : ℝ) ≤ secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast le_secondSmallest
  unfold bigM; linarith

/-- The data of the cluster at one vertex. -/
theorem exists_cluster {x y z w i : ℕ} {J : Finset ℕ} {e : ℕ → ℕ} {C Ci M p : ℝ} (N : ℕ) (hij : i ∉ J) (hiN : i ≤ N) (hJN : ∀ j ∈ J, j ≤ N) (hC : Ci ≤ C) (hS : 0 < S) (hM : 1 ≤ M)
    (hlev : ∀ k ≤ N, level (gridMatrix 2 2 S x y z w) k < level (gridMatrix 2 2 S x y z w) (k + 1)) {W : ℤ × ℤ → ℂ}
    (hW : IsWave S x y z w (e i) lam Ci M p (level (gridMatrix 2 2 S x y z w) i) W)
    (hW' : ∀ j ∈ J, ∃ (q : ℝ) (W' : ℤ × ℤ → ℂ), IsWave S x y z w (e j) lam C M q (level (gridMatrix 2 2 S x y z w) j) W')
    (hcl : ∀ u : ℕ → gridSite S x y z w → ℂ, (∀ j ∈ insert i J, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u j s' = level (gridMatrix 2 2 S x y z w) j * u j s) ∧ ∑ s, ‖u j s‖ ^ 2 = 1) →
      ∑ s : gridSite S x y z w, ‖W s - ∑ j ∈ insert i J, (∑ s' : gridSite S x y z w, (starRingEnd ℂ) (u j s') * W s') * u j s‖ ^ 2 ≤ Ci * M ^ (-(1 / 2) : ℝ) * Real.log M ^ 6)
    {v : ℤ × ℤ → ℂ} (hv : ∑ s : gridSite S x y z w, ‖v s‖ ^ 2 = 1)
    (hev : ∀ s : gridSite S x y z w, ∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * (chi S s' * v s') = level (gridMatrix 2 2 S x y z w) i * (chi S s * v s)) :
    ∃ (a : ℂ) (b : ℕ → ℂ) (u : ℕ → gridSite S x y z w → ℂ), Cluster S x y z w (e i) lam J e C M p (level (gridMatrix 2 2 S x y z w) i) v a b u W := by
  classical
  have hex : ∀ j, ∃ u : gridSite S x y z w → ℂ, j ∈ J → (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) j * u s) ∧ ∑ s, ‖u s‖ ^ 2 = 1 := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨u, h1, h2⟩ := exists_unit_vector (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)) (i := j) fun k hk => hlev k (hk.trans (hJN j hj))
      exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose u hu using hex
  have hM0 : 0 < M := by linarith
  have hunit : ∑ s : gridSite S x y z w, ‖chi S s * v s‖ ^ 2 = 1 := by
    rw [← hv]
    refine sum_congr rfl fun s _ => ?_
    have : ‖chi S s.1‖ = 1 := by rw [← norm_star]; exact norm_chi _
    rw [norm_mul, this, one_mul]
  have h1 := hcl (fun j => if j = i then fun s => chi S s * v s else u j) fun j hj => by
    rcases mem_insert.1 hj with rfl | hj
    · simp only [ite_true]; exact ⟨hev, hunit⟩
    · have hne : j ≠ i := fun h => hij (h ▸ hj)
      simp only [hne, ite_false]; exact hu j hj
  have h2 : ∀ s : gridSite S x y z w, ∑ j ∈ insert i J, (∑ s' : gridSite S x y z w, (starRingEnd ℂ) ((if j = i then fun s : gridSite S x y z w => chi S s * v s else u j) s') * W s') *
      (if j = i then fun s : gridSite S x y z w => chi S s * v s else u j) s =
        (∑ s' : gridSite S x y z w, (starRingEnd ℂ) (chi S s' * v s') * W s') * (chi S s * v s) + ∑ j ∈ J, (∑ s' : gridSite S x y z w, (starRingEnd ℂ) (u j s') * W s') * u j s := fun s => by
    rw [sum_insert hij]
    congr 1
    · simp only [ite_true]
    · refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun h => hij (h ▸ hj)
      simp only [hne, ite_false]
  simp only [h2] at h1
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM
  refine ⟨_, fun j => ∑ s' : gridSite S x y z w, (starRingEnd ℂ) (u j s') * W s', u, hW.mono hC hS hM0, fun j hj => ?_, fun j _ => rfl, hev, hv, h1.trans (by gcongr)⟩
  obtain ⟨q, W', h3⟩ := hW' j hj
  exact ⟨q, _, W', h3, levels_ne hlev hiN (hJN j hj) fun h => hij (h ▸ hj), (hu j hj).1, (hu j hj).2⟩

/-- **Theorem 1.3**, with the third power of the logarithm. -/
theorem reading_of_cluster {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) :
    ∃ C : ℝ, ∀ᶠ b in atTop, ∃ p, IsFrequency S m dn lam (bigM d b) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S d b) (s * q S d b i) ψ →
        ∃ x y : ℝ, Matrix.toEuclideanLin (calQ (spins S d b)) ψ = (x : ℂ) • ψ ∧ Matrix.toEuclideanLin (calT (spins S d b)) ψ = (y : ℂ) • ψ ∧
          ‖(x + Complex.I * y) - ((r.1 / 2 : ℝ) + Complex.I * (s * p : ℝ)) ^ 2‖ ≤ C * bigM d b ^ (-(1 / 4) : ℝ) * Real.log (bigM d b) ^ 4 := by
  classical
  have hS := hp.1
  have hn := hp.2.2.1
  obtain ⟨π, E, hE, hred⟩ := reduce hp i
  obtain ⟨e, -, hrec, hcl⟩ := TwoReflections.Count.cluster_wave (m := m) (lam := lam) hS hn hp.parity hp.2.2.2.1
  have hri : r = (e i).1 := hrec i r hr.1 ((tendsto_bigM d).frequently hr.2.frequently)
  choose J hJ C hC B hB using hcl
  have hij : i ∉ J i := fun h => hJ i i h rfl
  -- a bound of the indices and the constants
  set N := i + (J i).sup id with hN
  have hJN : ∀ j ∈ J i, j ≤ N := fun j hj => (le_sup (f := id) hj).trans (Nat.le_add_left _ _)
  set K : ℝ := C i + ∑ j ∈ J i, C j with hK
  have hsum : 0 ≤ ∑ j ∈ J i, C j := sum_nonneg fun j _ => hC j
  have hK0 : 0 ≤ K := add_nonneg (hC i) hsum
  have hCj : ∀ j ∈ J i, C j ≤ K := fun j hj => (single_le_sum (f := C) (fun j _ => hC j) hj).trans (by linarith [hC i])
  obtain ⟨D, M₀, hD, hcore⟩ := read_core (m := m) (lam := lam) hS hn (e i).2.1 (e i).2.2.1 (e i).2.2.2 (J i) (fun j => (e j).1.1)
    (fun j hj => ⟨(e j).2.2.1, (e j).2.2.2, (hJ i j hj).symm⟩) K hK0
  obtain ⟨D₀, d0, hD₀⟩ := scA_near m dn lam
  choose Bs hBs using TwoReflections.Count.fixed_levels_simple (m := m) (lam := lam) hS hn hp.parity hp.2.2.2.1
  refine ⟨2 * E + D + C i + 2 * ((e i).1.1 + C i) * D₀, ?_⟩
  filter_upwards [hred (B i + (J i).sup B + (range (N + 1)).sup Bs), (tendsto_bigM d).eventually_ge_atTop (max (max M₀ 1) (2 * D₀))] with b hb hbM
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
  set M := bigM d b with hM
  have g1 : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hbM)
  have g2 : 1 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hbM)
  have g3 : 2 * D₀ ≤ M := (le_max_right _ _).trans hbM
  obtain ⟨hL, p, hp0, hph, hlv, W, W1, -, -, W4, W5, W6⟩ := hB i _ _ _ _ h1 (by omega) M h3.symm
  have hwave : ∀ j, B j ≤ secondSmallest (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) → ∃ (q : ℝ) (W' : ℤ × ℤ → ℂ),
      IsWave S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) (e j).1.1 lam (C j) M q (level (gridMatrix 2 2 S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3))) j) W' := fun j hj => by
    obtain ⟨-, q, hq0, -, -, W', V1, -, -, V4, V5, -⟩ := hB j _ _ _ _ h1 hj M h3.symm
    exact ⟨q, W', hq0, V1, V4, V5⟩
  have hfreq : IsFrequency S m dn lam M r p := ⟨hp0, by rw [hri]; exact hph⟩
  refine ⟨p, hfreq, fun s hs ψ hψ => ?_⟩
  obtain ⟨x, x', v, v1, v2, v3, v4, v5⟩ := h6 s hs ψ hψ
  refine ⟨x, s * q S d b i / (2 * scaleA (spins S d b)), v1, calT_value hψ, ?_⟩
  obtain ⟨a, bb, u, hclu⟩ := exists_cluster (e := fun j => (e j).1.1) (C := K) N hij (Nat.le_add_right _ _) hJN (by linarith) hS g2
    (fun k hk => hBs k _ _ _ _ h1 ((le_sup (f := Bs) (mem_range.2 (Nat.lt_succ_of_le hk))).trans ((Nat.le_add_left _ _).trans h2)))
    ⟨hp0, W1, W4, W5⟩ (fun j hj => by
      obtain ⟨q', W', h7⟩ := hwave j ((le_sup (f := B) hj).trans (by omega))
      exact ⟨q', W', h7.mono (hCj j hj) hS (by linarith)⟩) W6 v3 v5
  have hx' := hcore _ _ _ _ h1 M h3.symm g1 p _ v a bb u W hclu x' v4
  have hAM := hD₀ _ _ _ _ h1
  rw [h3, h5] at hAM
  rw [h4] at hlv
  have hA2 : M / 2 ≤ scaleA (spins S d b) := by linarith [(abs_le.1 hAM).1]
  rw [hri]
  exact value_error (by simpa using hs) g2 hL hA2 hAM (hC i) hD hE d0 hp0 (Nat.cast_nonneg _) v2 hx' hlv

end ConservedQuantity.Read
