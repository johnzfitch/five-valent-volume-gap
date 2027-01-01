/-
"What the Three Pairings Measure" (`digammas.tex`), Proposition 8.1: the functions of two of the operators `D̂_i` agree in the limit on every sector (`func_zero`) and on the invariant space
(`same_functions`).
-/
import PairingMeasurements.ModeAlg
import PairingMeasurements.ModeDefs
import PairingMeasurements.StateSame

namespace PairingMeasurements.ModeP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings Filter Topology PairingMeasurements.JointP

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The rescaled level of `D_k`. -/
noncomputable def lv (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 3) (H : ℤ) (s : ℕ) : ℝ :=
  bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H) * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)

lemma lv_mono (b : ℕ) (k : Fin 3) (H : ℤ) {i j : ℕ} (hij : i ≤ j) (hj : j < finrank ℂ (sectorSpace (spins S d b) H)) : lv S d b k H i ≤ lv S d b k H j := by
  have h := low_mono (A := toEuclideanLin (opD (spins S d b) (bigL d b) k)) (W := sectorSpace (spins S d b) H) (Matrix.isSymmetric_toEuclideanLin_iff.2 (Ordered.opD_herm _ _ k)) (fun v hv => D_mem (bigL d b) k hv) hij hj
  have hc := boxC_pos d k H
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by positivity)

/-- A function of `D̂_k` on an eigenvector. -/
lemma fun_lev {b : ℕ} {k : Fin 3} {H : ℤ} (hH : H ∈ sectors S) {s : ℕ} {φ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hφ : Lev S d b k H s φ) (f : ℝ → ℂ) : act (matFun (opHat_herm S d b k) f) φ = f (lv S d b k H s) • φ := by
  have h : act (opHat S d b k) φ = ((lv S d b k H s : ℝ) : ℂ) • φ := by
    rw [hat_sector k hH hφ.1, hφ.2.2, ← sub_smul, smul_smul]
    congr 1; unfold lv; push_cast; ring
  exact congrArg (WithLp.toLp 2) (matFun_mulVec_of_eigen (opHat_herm S d b k) (congrArg WithLp.ofLp h) f)

/-- Two functions that agree on the levels. -/
lemma fun_congr {b : ℕ} {k : Fin 3} {H : ℤ} (hH : H ∈ sectors S) {f g : ℝ → ℂ} (h : ∀ j < finrank ℂ (sectorSpace (spins S d b) H), f (lv S d b k H j) = g (lv S d b k H j)) {v : EuclideanSpace ℂ (SpinIndex (spins S d b))}
    (hv : v ∈ sectorSpace (spins S d b) H) : act (matFun (opHat_herm S d b k) f) v = act (matFun (opHat_herm S d b k) g) v := by
  obtain ⟨φ, hφ, hL⟩ := exists_lev (S := S) (d := d) b k H
  rw [expand hφ (fun j => (hL j).1) hv, Ordered.act_sum, Ordered.act_sum]
  exact sum_congr rfl fun j _ => by rw [Ordered.act_smul, Ordered.act_smul, fun_lev hH (hL j), fun_lev hH (hL j), h j j.2]

/-- The agreement of the eigenvectors, for `Lev`. -/
lemma same_lev (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) (k : Fin 3) : ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ φ φ', Lev S d b 0 H s φ → Lev S d b k H s φ' → 1 - ε < ‖(inner ℂ φ φ' : ℂ)‖ ^ 2 :=
  fun _ hε => (StateSite.same_levels hS hd hH 0 k s hε).mono fun _ hb φ φ' h1 h2 => hb φ h1.1 φ' h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2

/-- All levels above a fixed one are large. -/
lemma lv_large (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (N : ℕ) {X : ℝ} (hX : X < (N + 1 : ℝ) ^ 2) :
    ∀ᶠ b in atTop, ∀ j, N ≤ j → j < finrank ℂ (sectorSpace (spins S d b) H) → X < lv S d b k H j := by
  filter_upwards [(hat_level hS hd hH k N).eventually (lt_mem_nhds hX)] with b hb j h1 h2
  exact lt_of_lt_of_le hb (lv_mono b k H h1 h2)

/-- A continuous function with the limit `0`, on the half line, is bounded. -/
lemma cut_bound {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖f (max x 0)‖ ≤ K := by
  obtain ⟨X, hX⟩ := (Metric.tendsto_atTop.1 h0 1 one_pos)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max X 0)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun x => ?_⟩
  by_cases h : max x 0 ≤ max X 0
  · exact (hC _ ⟨le_max_right _ _, h⟩).trans (le_max_left _ _)
  · have h1 := hX (max x 0) ((le_max_left X 0).trans (not_le.1 h).le)
    rw [dist_zero_right] at h1
    exact h1.le.trans (le_max_right _ _)

/-- **Functions of `D̂₀` and `D̂_k` in a sector.** -/
theorem func_zero (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ v ∈ sectorSpace (spins S d b) H, ‖act (matFun (opHat_herm S d b 0) f) v - act (matFun (opHat_herm S d b k) f) v‖ ≤ ε * ‖v‖ := by
  obtain ⟨K, hK, hKb⟩ := cut_bound hf h0
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x => f (max x 0) := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hgK : ∀ x, ‖g x‖ ≤ K := fun x => by rw [hg]; exact hKb x
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.1 h0 (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max X 0)
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hXN : max X 0 < ((N : ℝ) + 1) ^ 2 := by nlinarith
  have hgX : ∀ x, max X 0 < x → ‖g x‖ ≤ ε / 4 := fun x hx => by
    have h1 := hX (max x 0) ((le_max_left X 0).trans (hx.le.trans (le_max_left _ _)))
    rw [dist_zero_right] at h1
    rw [hg]; exact h1.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (N + 1) * (K + 2)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hsum : N * (2 * δ) + N * (δ * K) + 2 * (ε / 4) ≤ ε := by
    have h1 : δ * (2 * (N + 1) * (K + 2)) = ε := by rw [hδ]; field_simp
    have h2 : 0 ≤ δ * (K + 2) := by positivity
    nlinarith
  have e0 := (eventually_all_finset (range N)).2 fun s _ => fix_D hS hd hH 0 (same_lev hS hd hH s 0) hgc hgK δ hδ0
  have ek := (eventually_all_finset (range N)).2 fun s _ => fix_D hS hd hH k (same_lev hS hd hH s k) hgc hgK δ hδ0
  have es := (eventually_all_finset (range N)).2 fun s _ => same_lev hS hd hH s k (δ ^ 2) (by positivity)
  filter_upwards [e0, ek, es, lv_large hS hd hH 0 N hXN, lv_large hS hd hH k N hXN, lv_large hS hd hH 0 0 (X := 0) (by norm_num), lv_large hS hd hH k 0 (X := 0) (by norm_num)] with b c0 ck cs l0 lk p0 pk v hv
  have hfg : ∀ x : ℝ, 0 < x → f x = g x := fun x hx => by rw [hg]; exact congrArg f (max_eq_left hx.le).symm
  rw [fun_congr hH (g := g) (fun j hj => hfg _ (p0 j (Nat.zero_le _) hj)) hv, fun_congr hH (g := g) (fun j hj => hfg _ (pk j (Nat.zero_le _) hj)) hv]
  obtain ⟨φ, hφ, hL⟩ := exists_lev (S := S) (d := d) b 0 H
  obtain ⟨χ, hχ, hM⟩ := exists_lev (S := S) (d := d) b k H
  refine (near_ops (N := N) (η := ε / 4) (δ := δ) (K := K) hφ hχ (T := toEuclideanLin (matFun (opHat_herm S d b 0) g)) (T' := toEuclideanLin (matFun (opHat_herm S d b k) g)) (fun j => fun_lev hH (hL j) g) (fun j => fun_lev hH (hM j) g)
    (by positivity) hδ0.le hK (fun j hj => hgX _ (l0 j hj j.2)) (fun j hj => hgX _ (lk j hj j.2)) (fun j => hgK _) (fun j hj => ?_) (fun j hj => cs j (mem_range.2 hj) _ _ (hL j) (hM j)) (fun u hu => ?_)
    (expand hφ (fun j => (hL j).1) hv)).trans (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
  · have a1 := c0 j (mem_range.2 hj) _ (hL j)
    have a2 := ck j (mem_range.2 hj) _ (hL j)
    rw [norm_sub_rev] at a2
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  · exact expand hχ (fun j => (hM j).1) (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (hL j).1) hu)

/-- Functions of two of the operators in a sector. -/
theorem func_sector (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ v ∈ sectorSpace (spins S d b) H, ‖act (matFun (opHat_herm S d b k) f) v - act (matFun (opHat_herm S d b k') f) v‖ ≤ ε * ‖v‖ := by
  filter_upwards [func_zero hS hd hH k hf h0 (half_pos hε), func_zero hS hd hH k' hf h0 (half_pos hε)] with b h1 h2 v hv
  have a1 := h1 v hv
  rw [norm_sub_rev] at a1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1 (h2 v hv)).trans (by linarith))

/-- A vector of the invariant space in a sector. -/
lemma sector_mem {b : ℕ} (H : ℤ) {ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hψ : ψ ∈ invariantSpace (spins S d b)) : act (sector (spins S d b) H) ψ ∈ sectorSpace (spins S d b) H := by
  refine mem_sector.2 ⟨(isScalar_pairFun 0 4 _ : IsScalar (spins S d b) (sector (spins S d b) H)).mem hψ, ?_⟩
  have h : act (sector (spins S d b) H) (act (sector (spins S d b) H) ψ) = act (sector (spins S d b) H * sector (spins S d b) H) ψ := (Word.act_mul _ _ _).symm
  rw [h, Ordered.sector_mul, ite_eq_left rfl]

/-- **Proposition 8.1**, functions: for a continuous function that vanishes at infinity, the functions of the three rescaled operators agree in the limit, in operator norm on the invariant space. -/
theorem same_functions (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (k k' : Fin 3) {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b), ‖act (matFun (opHat_herm S d b k) f) ψ - act (matFun (opHat_herm S d b k') f) ψ‖ ≤ ε * ‖ψ‖ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((sectors S).card : ℝ) + 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  filter_upwards [(eventually_all_finset (sectors S)).2 fun H hH => func_sector hS hd hH k k' hf h0 (ε := ε / c) (by positivity), eventually_ge_atTop S] with b hb hbS ψ hψ
  have e : act (matFun (opHat_herm S d b k) f) ψ - act (matFun (opHat_herm S d b k') f) ψ =
      ∑ H ∈ sectors S, (act (matFun (opHat_herm S d b k) f) (act (sector (spins S d b) H) ψ) - act (matFun (opHat_herm S d b k') f) (act (sector (spins S d b) H) ψ)) := by
    rw [sum_sub_distrib, ← Ordered.act_sum, ← Ordered.act_sum, Ordered.sum_sector hbS]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (ε / c * ‖ψ‖) fun H hH => (hb H hH _ (sector_mem H hψ)).trans (mul_le_mul_of_nonneg_left (Ordered.sector_bound H ψ) (by positivity))).trans ?_)
  rw [nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_div_assoc', div_le_iff₀ hc0, hc]
  nlinarith

end PairingMeasurements.ModeP
