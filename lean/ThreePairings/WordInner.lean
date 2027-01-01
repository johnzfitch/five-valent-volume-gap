/-
"The Three Pairings on One State", Section 4, the interior interval: a state with `X₂₃ ≤ β` and, up to a small error, `X₃₄ ≤ β`, where
`β < (1 + s) / 2`, has `Z₂₄ ≤ s` up to a small error (`interior`).
-/
import ThreePairings.WordOver

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The size of a Casimir value of an outer spin. -/
lemma cas_size (b : ℕ) (hM : (dsum d + 2 : ℝ) ≤ bigM d b) {j : Fin 5} (hj : j ≠ 0) :
    ((bigM d b - dsum d - 1) / 2) ^ 2 ≤ casR (spins S d b j) ∧ casR (spins S d b j) ≤ bigM d b ^ 2 := by
  have h := outer_real S d b hj
  have hD : (0 : ℝ) ≤ dsum d := Nat.cast_nonneg _
  unfold casR
  constructor <;> nlinarith

/-- The constant of the sum rule is of the order of `M`. -/
lemma const_size (b : ℕ) (hM : (dsum d + 2 : ℝ) ≤ bigM d b) :
    top S d b 4 * (top S d b 4 + 1) - (casR (spins S d b 1) + casR (spins S d b 2) + casR (spins S d b 3)) -
      (casR (spins S d b 4) - 2 * √(casR S) * √(casR (spins S d b 4))) ≤ (5 * dsum d + 3 + 2 * √(casR S)) * bigM d b := by
  have h1 := cas_size (S := S) b hM (j := 1) (by decide)
  have h2 := cas_size (S := S) b hM (j := 2) (by decide)
  have h3 := cas_size (S := S) b hM (j := 3) (by decide)
  have h4 := cas_size (S := S) b hM (j := 4) (by decide)
  have h5 := top_bounds S d b 4
  have hD : (0 : ℝ) ≤ dsum d := Nat.cast_nonneg _
  have h6 : √(casR (spins S d b 4)) ≤ bigM d b := Real.sqrt_le_iff.2 ⟨by linarith, h4.2⟩
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (casR S))
  have h8 : top S d b 4 * (top S d b 4 + 1) ≤ (bigM d b + dsum d) * (bigM d b + dsum d + 1) :=
    mul_le_mul h5.2 (by linarith) (by linarith) (by linarith)
  nlinarith

/-- The cutoff lies between `0` and `1`. -/
lemma cutoff_mem (b : ℕ) {H : ℝ} (hH0 : 0 < H) (i : SpinIndex (spins S d b)) : 0 ≤ cutoff H (sval (spins S d b) 2 3 i) ∧ cutoff H (sval (spins S d b) 2 3 i) ≤ 1 ∧
      1 - cutoff H (sval (spins S d b) 2 3 i) ≤ sval (spins S d b) 2 3 i * (sval (spins S d b) 2 3 i + 1) / H ^ 2 := by
  have h0 := sval_nonneg (a := spins S d b) (I := 2) (K := 3) (by decide) i
  set y := sval (spins S d b) 2 3 i * (sval (spins S d b) 2 3 i + 1) / H ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : cutoff H (sval (spins S d b) 2 3 i) = (1 + y)⁻¹ := rfl
  rw [h1]
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  have h2 : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
  rw [h2]
  exact div_le_self hy0 (by linarith)

/-- The cutoff changes a state with `X₃₄ ≤ β` by little. -/
lemma cutoff_close {b : ℕ} (hM1 : 1 < bigM d b) {β ρ ε : ℝ} (hε : 0 < ε) (r1 : bigM d b ^ (-ρ) ≤ ε / 2) {φ : Sp (spins S d b)} (hφ1 : ‖φ‖ ≤ 1) :
    ‖φ - toEuclideanLin (pairFun (spins S d b) 2 3 fun l => (cutoff (bigM d b ^ (β + ρ / 2)) l : ℂ)) φ‖ ≤ ε / 2 + ‖φ - G S d b 1 (le β) φ‖ := by
  set M := bigM d b with hMdef
  have hM0 : 0 < M := by linarith
  set H := M ^ (β + ρ / 2) with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos hM0 _
  have hcut := cutoff_mem (S := S) (d := d) b hH0
  have e1 : ∀ v : Sp (spins S d b), v - toEuclideanLin (pairFun (spins S d b) 2 3 fun l => (cutoff H l : ℂ)) v =
      toEuclideanLin (pairFun (spins S d b) 2 3 fun l => ((1 - cutoff H l : ℝ) : ℂ)) v := fun v => by
    rw [sub_eq_iff_eq_add, ← act_add, pairFun_add]
    have : (pairFun (spins S d b) 2 3 fun l => ((1 - cutoff H l : ℝ) : ℂ) + (cutoff H l : ℂ)) = 1 := by
      rw [← one_smul ℂ (1 : Op (spins S d b)), ← pairFun_const (spins S d b) 2 3]
      refine congrArg _ (funext fun l => ?_)
      rw [← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
    rw [this, act_one]
  have e2 : φ = G S d b 1 (le β) φ + (φ - G S d b 1 (le β) φ) := by abel
  rw [e1]
  conv_lhs => rw [e2]
  rw [map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have e3 : toEuclideanLin (pairFun (spins S d b) 2 3 fun l => ((1 - cutoff H l : ℝ) : ℂ)) (G S d b 1 (le β) φ) =
        toEuclideanLin (pairFun (spins S d b) 2 3 fun l => ((1 - cutoff H l : ℝ) : ℂ) * le β (observable (spins S d b) M 1 l)) φ := by
      rw [← pairFun_mul, act_mul]; rfl
    rw [e3]
    refine (norm_pairFun_le_const (spins S d b) 2 3 (C := ε / 2) (fun i => ?_) (half_pos hε).le φ).trans (by nlinarith [norm_nonneg φ])
    have h0 := sval_mem S d b 1 i
    obtain ⟨c0, c1, c2⟩ := hcut i
    set l := sval (spins S d b) 2 3 i
    rcases le_or_gt (observable (spins S d b) M 1 l) β with h2 | h2
    · have h3 : 1 + l ≤ M ^ β := (obs_le_iff S d hM1 1 h0.1 h0.2 β).1 h2
      have h0' : 0 ≤ l := h0.1
      rw [le_of_le h2, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine c2.trans (le_trans ?_ r1)
      rw [div_le_iff₀ (by positivity)]
      have h4 : M ^ (-ρ) * H ^ 2 = (M ^ β) ^ 2 := by
        rw [hH, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hM0.le, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; congr 1; ring
      rw [h4]
      nlinarith
    · rw [le_of_lt h2, mul_zero, norm_zero]; exact (half_pos hε).le
  · refine (norm_pairFun_le_const (spins S d b) 2 3 (C := 1) (fun i => ?_) zero_le_one _).trans (by rw [one_mul])
    obtain ⟨c0, c1, -⟩ := hcut i
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

/-- The four powers of `M` in the energy bound against `M ^ (1 + s)`. -/
lemma powers {M s ρ β K κ : ℝ} (hM0 : 0 < M) (hK0 : 0 < K) (hβ : β = (1 + s) / 2 - ρ) (r2 : M ^ (-s) ≤ κ / K) (r3 : M ^ (-(2 * ρ)) ≤ κ)
    (r4 : M ^ (-(2 * s) + ρ) ≤ κ / 4) (r5 : M ^ (-ρ) ≤ κ) :
    K * M + (M ^ β) ^ 2 + 4 * (M ^ 2 / (M ^ (β + ρ / 2)) ^ 2) + (M ^ (β + ρ / 2)) ^ 2 ≤ 4 * (κ * (M ^ s * M)) := by
  set H := M ^ (β + ρ / 2) with hH
  set P := M ^ s * M with hP
  have hP0 : 0 < P := by positivity
  have p0 : M ^ (-s) * M ^ s = 1 := by rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
  have p1 : K * M ≤ κ * P := by
    have : M ^ (-s) * P = M := by rw [hP, ← mul_assoc, p0, one_mul]
    rw [le_div_iff₀ hK0] at r2
    calc K * M = (M ^ (-s) * K) * P := by rw [mul_right_comm, this, mul_comm]
      _ ≤ κ * P := mul_le_mul_of_nonneg_right r2 hP0.le
  have hP' : P = M ^ (s + 1) := by rw [Real.rpow_add hM0, Real.rpow_one]
  have p2 : (M ^ β) ^ 2 ≤ κ * P := by
    have : (M ^ β) ^ 2 = M ^ (-(2 * ρ)) * P := by
      rw [hP', ← Real.rpow_two, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; congr 1; rw [hβ]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right r3 hP0.le
  have p3 : 4 * (M ^ 2 / H ^ 2) ≤ κ * P := by
    have : M ^ 2 / H ^ 2 = M ^ (-(2 * s) + ρ) * P := by
      rw [hP', hH, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0, ← Real.rpow_sub hM0]; congr 1; rw [hβ]; ring
    rw [this]; nlinarith
  have p4 : H ^ 2 ≤ κ * P := by
    have : H ^ 2 = M ^ (-ρ) * P := by
      rw [hP', hH, ← Real.rpow_two, ← Real.rpow_mul hM0.le, ← Real.rpow_add hM0]; congr 1; rw [hβ]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right r5 hP0.le
  linarith

/-- The energy of a state with `X₂₃ ≤ β`. -/
lemma energy_low {b : ℕ} (hM1 : 1 < bigM d b) {β : ℝ} {φ : Sp (spins S d b)} (hφβ : G S d b 0 (le β) φ = φ) (hφ2 : ‖φ‖ ^ 2 ≤ 1) :
    nq (fun k => spinOn (spins S d b) 1 k + spinOn (spins S d b) 2 k) φ ^ 2 ≤ (bigM d b ^ β) ^ 2 := by
  set M := bigM d b with hMdef
  rw [nq_pair_sq, re_inner_cas (by decide)]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg (M ^ β)) hφ2)
  rw [← sum_wt (spins S d b) 1 2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := sval_mem S d b 0 i
  have e : wt (spins S d b) 1 2 φ i = ‖le β (observable (spins S d b) M 0 (sval (spins S d b) 1 2 i))‖ ^ 2 * wt (spins S d b) 1 2 φ i := by
    conv_lhs => rw [← hφβ]
    exact wt_pairFun (spins S d b) 1 2 (fun l => le β (observable (spins S d b) M 0 l)) φ i
  have h0' : 0 ≤ sval (spins S d b) 1 2 i := h0.1
  rcases le_or_gt (observable (spins S d b) M 0 (sval (spins S d b) 1 2 i)) β with h2 | h2
  · have h3 : 1 + sval (spins S d b) 1 2 i ≤ M ^ β := (obs_le_iff S d hM1 0 h0.1 h0.2 β).1 h2
    exact mul_le_mul_of_nonneg_right (by nlinarith) (wt_nonneg ..)
  · rw [le_of_lt h2] at e
    rw [e]; simp

theorem interior {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hρs : ρ < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ ∈ invariantSpace (spins S d b), ‖φ‖ ≤ 1 → G S d b 0 (le ((1 + s) / 2 - ρ)) φ = φ →
      ‖G S d b 4 (gt s) φ‖ ≤ ε + ‖φ - G S d b 1 (le ((1 + s) / 2 - ρ)) φ‖ := by
  set β := (1 + s) / 2 - ρ with hβ
  set K := 5 * (dsum d : ℝ) + 3 + 2 * √(casR S) with hK
  have hK0 : 0 < K := by have := Real.sqrt_nonneg (casR S); positivity
  set κ := (ε / 2) ^ 2 / 16 with hκ
  have hκ0 : 0 < κ := by positivity
  filter_upwards [fine_ev S d, (bigM_tendsto d).eventually_ge_atTop (2 * dsum d + 2 : ℝ), rpow_small (d := d) (p := -ρ) (by linarith) (half_pos hε),
    rpow_small (d := d) (p := -s) (by linarith) (ε := κ / K) (by positivity), rpow_small (d := d) (p := -(2 * ρ)) (by linarith) hκ0,
    rpow_small (d := d) (p := -(2 * s) + ρ) (by linarith) (ε := κ / 4) (by positivity), rpow_small (d := d) (p := -ρ) (by linarith) hκ0,
    rpow_small (d := d) (p := -s) (by linarith) (ε := 1 / 2) (by norm_num)] with b hb hD r1 r2 r3 r4 r5 r6 φ hφ hφ1 hφβ
  set M := bigM d b with hMdef
  have hM1 : 1 < M := hb.1
  have hM0 : 0 < M := by linarith
  have hD0 : (0 : ℝ) ≤ dsum d := Nat.cast_nonneg _
  have hDM : (dsum d + 2 : ℝ) ≤ M := by linarith
  set H := M ^ (β + ρ / 2) with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos hM0 _
  set η := toEuclideanLin (pairFun (spins S d b) 2 3 fun l => (cutoff H l : ℂ)) φ with hη
  have hcut := cutoff_mem (S := S) (d := d) b hH0
  have h1 : ‖φ - η‖ ≤ ε / 2 + ‖φ - G S d b 1 (le β) φ‖ := cutoff_close hM1 hε r1 hφ1
  -- the energies
  have hη1 : ‖η‖ ≤ 1 := by
    refine (norm_pairFun_le_const (spins S d b) 2 3 (C := 1) (fun i => ?_) zero_le_one φ).trans (by rw [one_mul]; exact hφ1)
    rw [Complex.norm_real, Real.norm_of_nonneg (hcut i).1]; exact (hcut i).2.1
  have hηi : η ∈ invariantSpace (spins S d b) := (isScalar_pairFun _ _ _).mem hφ
  have hη2 : ‖η‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hη1
  have hφ2 : ‖φ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hφ1
  have en1 := cutoff_energy (a := spins S d b) (I := 1) (K := 2) (L := 3) (by decide) (by decide) (by decide) hH0 φ
  have en2 := cutoff_energy' (a := spins S d b) (K := 2) (L := 3) (by decide) hH0 φ
  rw [← hη] at en1 en2
  have en3 := energy_low hM1 hφβ hφ2
  obtain ⟨f, e1, f1, f2⟩ := cut_form (S := S) (d := d) b 4 (gt s)
  have hs1 := one_le_rpow' hM1 hs.le
  have key := deficit_bound (a := spins S d b) (I := 1) (L := 3) (K := 2) (N := 4) (Compl.closed (k := 4) (k' := 5) (by unfold Compl; tauto) _) hηi
    (δ := M ^ s - 1) (by linarith) (f := f) (f1 1 zero_le_one (norm_gt_le s)) (fun l hl => by
      obtain ⟨h3, h4, h5⟩ := f2 l hl
      have h6 := (not_congr (obs_le_iff S d hM1 4 h3 h4 s)).1 (not_le.2 (gt_ne h5))
      change ¬ (1 + top S d b 4 - l ≤ M ^ s) at h6
      change l ≤ top S d b 4 - (M ^ s - 1)
      linarith)
  have hc := const_size (S := S) (d := d) b hDM
  change (M ^ s - 1) * top S d b 4 * ‖toEuclideanLin (pairFun (spins S d b) (pairOf 4).1 (pairOf 4).2 f) η‖ ^ 2 ≤ (top S d b 4 * (top S d b 4 + 1) -
    (casR (spins S d b 1) + casR (spins S d b 2) + casR (spins S d b 3)) - (casR (spins S d b 4) - 2 * √(casR S) * √(casR (spins S d b 4)))) * ‖η‖ ^ 2 +
      _ + _ at key
  rw [← e1] at key
  change _ * ‖G S d b 4 (gt s) η‖ ^ 2 ≤ _ at key
  have hcη := (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖η‖)).trans (mul_le_of_le_one_right (show 0 ≤ K * M by positivity) hη2)
  have c2 := (cas_size (S := S) b hDM (j := 2) (by decide)).2
  have c3 := (cas_size (S := S) b hDM (j := 3) (by decide)).2
  have en4 : 2 * (casR (spins S d b 2) + casR (spins S d b 3)) / H ^ 2 * ‖η‖ ^ 2 ≤ 4 * (M ^ 2 / H ^ 2) := by
    have h5 : 0 ≤ 2 * (casR (spins S d b 2) + casR (spins S d b 3)) / H ^ 2 := by
      have := casR_nonneg (spins S d b 2); have := casR_nonneg (spins S d b 3); positivity
    refine (mul_le_of_le_one_right h5 hη2).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have en5 := mul_le_of_le_one_right (sq_nonneg H) hφ2
  have tot : (M ^ s - 1) * top S d b 4 * ‖G S d b 4 (gt s) η‖ ^ 2 ≤ K * M + (M ^ β) ^ 2 + 4 * (M ^ 2 / H ^ 2) + H ^ 2 := by linarith
  -- the powers of `M`
  set P := M ^ s * M with hP
  have hP0 : 0 < P := by positivity
  have pw : K * M + (M ^ β) ^ 2 + 4 * (M ^ 2 / H ^ 2) + H ^ 2 ≤ 4 * (κ * P) := powers hM0 hK0 hβ r2 r3 r4 r5
  have p5 : P / 4 ≤ (M ^ s - 1) * top S d b 4 := by
    have h5 := (top_bounds S d b 4).1
    have p0 : M ^ (-s) * M ^ s = 1 := by rw [← Real.rpow_add hM0, neg_add_cancel, Real.rpow_zero]
    have h6 : M ^ s / 2 ≤ M ^ s - 1 := by
      have := mul_le_mul_of_nonneg_right r6 (show 0 ≤ M ^ s by linarith)
      linarith
    have h7 : M / 2 ≤ top S d b 4 := by linarith
    calc P / 4 = M ^ s / 2 * (M / 2) := by rw [hP]; ring
      _ ≤ _ := mul_le_mul h6 h7 (by positivity) (by linarith)
  have h2 : ‖G S d b 4 (gt s) η‖ ≤ ε / 2 := by
    refine le_of_sq_le_sq ?_ (half_pos hε).le
    have h5 := (mul_le_mul_of_nonneg_right p5 (sq_nonneg ‖G S d b 4 (gt s) η‖)).trans (tot.trans pw)
    have h6 : P / 4 * ‖G S d b 4 (gt s) η‖ ^ 2 ≤ P / 4 * (ε / 2) ^ 2 := by
      rw [show (ε / 2) ^ 2 = 16 * κ by rw [hκ]; ring]
      exact h5.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h3 : ‖G S d b 4 (gt s) (φ - η)‖ ≤ ‖φ - η‖ := by
    have := hb.le_const (k := 4) zero_le_one (fun t _ => norm_gt_le s t) (φ - η)
    rwa [one_mul] at this
  have e2 : G S d b 4 (gt s) φ = G S d b 4 (gt s) η + G S d b 4 (gt s) (φ - η) := by rw [← map_add, add_sub_cancel]
  rw [e2]
  exact (norm_add_le _ _).trans (by linarith)

end ThreePairings.Word
