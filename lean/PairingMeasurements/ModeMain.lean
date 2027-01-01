/-
"What the Three Pairings Measure" (`digammas.tex`), Section 8: for large spins the projection onto a level of `D_i` is a continuous function of `D̂_i` (`mode_fun`). Hence the projections onto the
levels with the same index agree in the limit (`same_projections`), and the joint law holds with such projections among the factors (`joint_modes`).
-/
import PairingMeasurements.ModeFun
import PairingMeasurements.JointLaw

namespace PairingMeasurements.ModeP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology PairingMeasurements.JointP

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- A continuous function that is `1` near `(s + 1)²` and `0` away from it. -/
noncomputable def bump (s : ℕ) (x : ℝ) : ℂ := ((max 0 (min 1 (2 - 4 * |x - (s + 1 : ℝ) ^ 2|)) : ℝ) : ℂ)

lemma bump_cont (s : ℕ) : Continuous (bump s) := by unfold bump; fun_prop

lemma bump_le (s : ℕ) (x : ℝ) : ‖bump s x‖ ≤ 1 := by
  unfold bump
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma bump_one {s : ℕ} {x : ℝ} (h : |x - (s + 1 : ℝ) ^ 2| ≤ 1 / 4) : bump s x = 1 := by
  unfold bump
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

lemma bump_zero {s : ℕ} {x : ℝ} (h : 1 / 2 ≤ |x - (s + 1 : ℝ) ^ 2|) : bump s x = 0 := by
  unfold bump
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero]

lemma bump_lim (s : ℕ) : Tendsto (bump s) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ((s + 1 : ℝ) ^ 2 + 1)] with x hx
  exact (bump_zero (by rw [abs_of_nonneg (by linarith)]; linarith)).symm

lemma bump_val (s t : ℕ) : bump s ((t + 1 : ℝ) ^ 2) = if t = s then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact bump_one (by rw [sub_self, abs_zero]; norm_num)
  · refine bump_zero ?_
    have hs : (0 : ℝ) ≤ s := s.cast_nonneg
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · have h2 : (t : ℝ) + 1 ≤ s := by exact_mod_cast h1
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith
    · have h2 : (s : ℝ) + 1 ≤ t := by exact_mod_cast h1
      rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- The levels and the bump: only the level `s` counts. -/
lemma bump_lv (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    ∀ᶠ b in atTop, s < finrank ℂ (sectorSpace (spins S d b) H) ∧ ∀ j < finrank ℂ (sectorSpace (spins S d b) H), (j = s → bump s (lv S d b k H j) = 1) ∧ (j ≠ s → bump s (lv S d b k H j) = 0 ∧ lv S d b k H j ≠ lv S d b k H s) := by
  have h1 := Metric.tendsto_nhds.1 (hat_level hS hd hH k s) (1 / 4) (by norm_num)
  have h2 := (hat_level hS hd hH k (s - 1)).eventually (gt_mem_nhds (show ((s - 1 : ℕ) + 1 : ℝ) ^ 2 < ((s - 1 : ℕ) + 1 : ℝ) ^ 2 + 1 by linarith))
  filter_upwards [sector_dim hd hH (s + 1), h1, h2, lv_large hS hd hH k (s + 1) (X := (s + 1 : ℝ) ^ 2 + 1) (by push_cast; nlinarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])] with b b1 b2 b3 b4
  refine ⟨b1, fun j hj => ?_⟩
  rw [Real.dist_eq] at b2
  change |lv S d b k H s - _| < _ at b2
  change lv S d b k H (s - 1) < _ at b3
  refine ⟨fun h => by rw [h]; exact bump_one b2.le, fun h => ?_⟩
  have b5 := abs_lt.1 b2
  rcases Nat.lt_or_gt_of_ne h with h3 | h3
  · have h4 := lv_mono (S := S) (d := d) b k H (show j ≤ s - 1 by omega) (by omega)
    have h5 : ((s - 1 : ℕ) + 1 : ℝ) = s := by rw [← Nat.cast_succ]; congr 1; omega
    rw [h5] at b3
    have h6 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    exact ⟨bump_zero (by rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]; nlinarith), by intro h7; rw [h7] at h4; nlinarith⟩
  · have h4 := b4 j h3 hj
    exact ⟨bump_zero (by rw [abs_of_nonneg (by linarith)]; linarith), by intro h7; rw [h7] at h4; linarith⟩

/-- **The projection onto a level is a function of `D̂_k`**, on its sector, for large spins. -/
theorem mode_fun (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    ∀ᶠ b in atTop, ∀ v ∈ sectorSpace (spins S d b) H, (levelSpace S d b k H s).starProjection v = act (matFun (opHat_herm S d b k) (bump s)) v := by
  filter_upwards [bump_lv hS hd hH k s] with b ⟨hs, hb⟩ v hv
  obtain ⟨φ, hφ, hL⟩ := exists_lev (S := S) (d := d) b k H
  rw [expand hφ (fun j => (hL j).1) hv, Ordered.act_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Ordered.act_smul, map_smul, fun_lev hH (hL j)]
  congr 1
  by_cases h : (j : ℕ) = s
  · rw [(hb j j.2).1 h, one_smul]
    refine Submodule.starProjection_eq_self_iff.2 ?_
    rw [← h]
    exact Submodule.mem_inf.2 ⟨(hL j).1, Module.End.mem_eigenspace_iff.2 (hL j).2.2⟩
  · obtain ⟨h1, h2⟩ := (hb j j.2).2 h
    rw [h1, zero_smul]
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h3 := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hu).2
    have h4 := (Matrix.isSymmetric_toEuclideanLin_iff.2 (Ordered.opD_herm (spins S d b) (bigL d b) k)) u (φ j)
    have h5 : toEuclideanLin (opD (spins S d b) (bigL d b) k) (φ j) = _ := (hL j).2.2
    rw [h3, h5, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h4
    have h6 : ((lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) - lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) j) * (inner ℂ u (φ j) : ℂ) = 0 := by
      rw [sub_mul, h4, sub_self]
    refine (mul_eq_zero.1 h6).resolve_left fun h7 => h2 ?_
    have h8 : lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s = lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) j := by exact_mod_cast sub_eq_zero.1 h7
    unfold lv; rw [h8]

lemma level_le (b : ℕ) (k : Fin 3) (H : ℤ) (s : ℕ) : levelSpace S d b k H s ≤ sectorSpace (spins S d b) H := inf_le_left

/-- The projection onto a level sees only the sector. -/
lemma proj_sector {b : ℕ} (k : Fin 3) (H : ℤ) (s : ℕ) (v : EuclideanSpace ℂ (SpinIndex (spins S d b))) :
    (levelSpace S d b k H s).starProjection v = (levelSpace S d b k H s).starProjection ((sectorSpace (spins S d b) H).starProjection v) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.orthogonal_le (level_le b k H s) (Submodule.sub_starProjection_mem_orthogonal v))

/-- **Proposition 8.1**: the projections onto the level with the index `s` in a sector agree in the limit, in operator norm. -/
theorem same_projections (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) (s : ℕ) :
    Tendsto (fun b => ‖(levelSpace S d b k H s).starProjection - (levelSpace S d b k' H s).starProjection‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [mode_fun hS hd hH k s, mode_fun hS hd hH k' s, func_sector hS hd hH k k' (bump_cont s) (bump_lim s) (half_pos hε)] with b h1 h2 h3
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v => ?_) (half_lt_self hε)
  have hQ : (sectorSpace (spins S d b) H).starProjection v ∈ sectorSpace (spins S d b) H := Submodule.starProjection_apply_mem _ v
  rw [_root_.sub_apply, proj_sector k, proj_sector k', h1 _ hQ, h2 _ hQ]
  exact (h3 _ hQ).trans (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ v) (half_pos hε).le)

/-- The factor as a function of `D̂_k` or of `H`. -/
noncomputable def toMeas : Item → Meas
  | .meas x => x
  | .mode k s => .D k (bump s)

lemma toMeas_allowed {x : Item} (hx : x.Allowed) : (toMeas x).Allowed := by
  match x, hx with
  | .meas _, hx => exact hx
  | .mode _ s, _ => exact ⟨bump_cont s, 1, bump_le s⟩

lemma toMeas_val (H : ℤ) (t : ℕ) (x : Item) : (toMeas x).val H ((t + 1 : ℝ) ^ 2) = x.val H t := by
  match x with
  | .meas _ => rfl
  | .mode _ s => exact bump_val s t

/-- The operators of the factors keep the invariant space. -/
lemma meas_mem {b : ℕ} (x : Meas) {ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hψ : ψ ∈ invariantSpace (spins S d b)) : act (x.op S d b) ψ ∈ invariantSpace (spins S d b) := by
  have hs : ∀ H, IsScalar (spins S d b) (sector (spins S d b) H) := fun H => isScalar_pairFun 0 4 _
  have hsum : ∀ f : ℤ → Op (spins S d b), (∀ H, IsScalar (spins S d b) (f H)) → IsScalar (spins S d b) (∑ H ∈ sectors S, f H) := fun f hf j => by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun H _ => hf H j
  match x with
  | .D k f =>
    have h1 : IsScalar (spins S d b) (opHat S d b k) := hsum _ fun H => (((scalar_D _ _ k).sub (isScalar_one.smul _)).mul (hs H)).smul _
    have h2 : IsScalar (spins S d b) (matFun (opHat_herm S d b k) f) := fun j => (matFun_commute (opHat_herm S d b k) (h1 j).symm f).symm
    exact h2.mem hψ
  | .H g =>
    have h1 : IsScalar (spins S d b) (∑ H ∈ sectors S, g H • sector (spins S d b) H) := hsum _ fun H => (hs H).smul _
    exact h1.mem hψ

/-- The factors agree on the invariant space for large spins. -/
lemma item_op (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (x : Item) : ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b), x.op S d b ψ = act ((toMeas x).op S d b) ψ := by
  match x with
  | .meas x => exact .of_forall fun b ψ _ => rfl
  | .mode k s =>
    filter_upwards [(eventually_all_finset (sectors S)).2 fun H hH => mode_fun hS hd hH k s, eventually_ge_atTop S] with b hb hbS ψ hψ
    change (∑ H ∈ sectors S, ((levelSpace S d b k H s).starProjection : EuclideanSpace ℂ (SpinIndex (spins S d b)) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b)))) ψ = act (matFun (opHat_herm S d b k) (bump s)) ψ
    rw [LinearMap.sum_apply]
    conv_rhs => rw [← Ordered.sum_sector hbS ψ, Ordered.act_sum]
    refine sum_congr rfl fun H hH => ?_
    rw [← hb H hH _ (sector_mem H hψ)]
    change (levelSpace S d b k H s).starProjection ψ = _
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.orthogonal_le (level_le b k H s) ?_)
    rw [Submodule.mem_orthogonal]
    intro u hu
    have h1 : (sector (spins S d b) H)ᴴ = sector (spins S d b) H := Ordered.pair_herm 0 4 fun x => by split_ifs <;> simp
    have h2 := Word.inner_act (sector (spins S d b) H) u ψ
    have h3 : toEuclideanLin (sector (spins S d b) H) u = u := (mem_sector.1 hu).2
    rw [h1, h3] at h2
    rw [inner_sub_right, h2, sub_self]

lemma word_op (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) : ∀ w : List Item, ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b),
    (w.map (Item.op S d b)).prod ψ = act ((w.map toMeas).map (Meas.op S d b)).prod ψ ∧ act ((w.map toMeas).map (Meas.op S d b)).prod ψ ∈ invariantSpace (spins S d b)
  | [] => .of_forall fun b ψ hψ => by
    have h : act (1 : Op (spins S d b)) ψ = ψ := Word.act_one ψ
    change ψ = act (1 : Op (spins S d b)) ψ ∧ act (1 : Op (spins S d b)) ψ ∈ _
    rw [h]; exact ⟨rfl, hψ⟩
  | x :: w => by
    filter_upwards [item_op hS hd x, word_op hS hd w] with b h1 h2 ψ hψ
    obtain ⟨g1, g2⟩ := h2 ψ hψ
    have h3 : act (((x :: w).map toMeas).map (Meas.op S d b)).prod ψ = act ((toMeas x).op S d b) (act ((w.map toMeas).map (Meas.op S d b)).prod ψ) := by
      rw [List.map_cons, List.map_cons, List.prod_cons]; exact Word.act_mul _ _ _
    rw [h3, ← h1 _ g2, ← g1, List.map_cons, List.prod_cons]
    refine ⟨rfl, ?_⟩
    rw [g1, h1 _ g2]; exact meas_mem _ g2

/-- **Theorem 8.2** with the projections onto fixed mode numbers among the factors. -/
theorem joint_modes (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Item} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ ((w.map (Item.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' t : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) t : ℂ) * (w.map (Item.val H t)).prod‖ < ε := by
  have hw' : ∀ x ∈ w.map toMeas, x.Allowed := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact toMeas_allowed (hw y hy)
  have h := JointP.joint_law (fun hp _ _ hr _ hH s _ hε => StateSite.box_probability_state hp hr hH s hε) (fun hS hd _ hH k k' s _ hε => StateSite.same_levels hS hd hH k k' s hε) hp hr hw' hε
  filter_upwards [h, word_op hp.1 hp.2.1 w] with b h1 h2 ψ hψ
  have hinv : ψ ∈ invariantSpace (spins S d b) := by rcases hψ with h | h <;> exact h.1
  have h3 := h1 ψ hψ
  rw [← (h2 ψ hinv).1] at h3
  have e : ∀ (H : ℤ) (t : ℕ), ((w.map toMeas).map (Meas.val H ((t + 1 : ℝ) ^ 2))).prod = (w.map (Item.val H t)).prod := fun H t => by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun x _ => toMeas_val H t x
  simp only [e] at h3
  exact h3

end PairingMeasurements.ModeP
