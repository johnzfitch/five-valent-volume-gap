/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the bound by the
first row, the interpolation bound and the case `m = 1`, for a finite second chain `y`. The proofs are
those of `ThreeSpin/InverseRow.lean`, `InverseInterp.lean` and `InverseOne.lean`.
-/
import SharpSlope.FiniteRay

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- An eigenbasis of the second chain. -/
theorem gen_basis {a : ℕ} {y : ℕ → ℝ} (hy : NodeChain a y) :
    ∃ χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ, EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ := by
  obtain ⟨-, χ, h1, h2, h3⟩ := hy
  exact ⟨_, EigBasis.of_family (jacobi_isHermitian _ _)
    (fun k => by rw [h1, starkNode_eq_nd]) h2 h3⟩

section Row

variable {a b m : ℕ} {y : ℕ → ℝ}

lemma genZ_genSolve (hab : a < b) (hpar : a % 2 = b % 2)
    {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    genZ y b m a (raySolve hab ξ χ (genZ y b m a ψ₀) h) = genZ y b m a ψ₀ :=
  sumOp_solve hξ hχ (nodeMatch hab hpar) ψ₀ h

lemma sqn_genSolve_le (hab : a < b) (hpar : a % 2 = b % 2)
    {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    sqn (raySolve hab ξ χ r h) ≤ 1 / 4 * sqn r + ∑ l, h l ^ 2 :=
  sqn_solve_le hξ hχ (nodeMatch hab hpar) r h

/-- **The bound (11).** -/
theorem gen_row (hy : NodeChain a y) (hab : a < b) (hpar : a % 2 = b % 2) {M : ℤ} {R : ℝ}
    (hR : ∀ y ∈ nodes a, (rayR b m y : ℝ) ≤ R) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    2 * (m : ℝ) + 1 ≤ (R + 1 / 4) * μ ^ 2 := by
  have hM := gen_parity hμ
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b m
  obtain ⟨χ, hχ⟩ := gen_basis hy
  have hR0 : 0 ≤ R := by
    refine le_trans ?_ (hR a (by rw [mem_nodes]; omega))
    have := rayR_eq b m ⟨(a + b) / 2, by omega⟩
    rw [show (2 * (((⟨(a + b) / 2, by omega⟩ : Fin (b + 1)) : ℕ) : ℤ) - b) = a by
      dsimp only; omega] at this
    rw [this]
    exact sum_nonneg fun k _ => div_nonneg (wR_pos (nd_abs_le k.2)).le
      (mul_nonneg (sq_nonneg _) (wR_pos (nd_abs_le (by omega))).le)
  rw [← sizeP_mul_sizeS_succ]
  refine gen_bound (by linarith) (sizeS_pos (by omega)) (fun ψ₀ hψ₀ => ?_) hμ h0
  obtain ⟨h, h1, h2⟩ := zeroRow hab hpar hc hξ0 hR (invHat ξ χ (genZ y b m a ψ₀))
  set ψ := raySolve hab ξ χ (genZ y b m a ψ₀) h with hψ
  have hrow : ∀ j, ψ 0 j = 0 := fun j => by
    rw [hψ, raySolve, solve_apply]
    exact sum_eq_zero fun l _ => by rw [h1 l, mul_zero]
  obtain ⟨φ, p1, p2, p3⟩ := gen_solution hM hψ₀ (genZ_genSolve hab hpar hξ hχ ψ₀ h) fun j _ _ => hrow j
  refine ⟨φ, p1, p2, fun i j hij => ?_, ?_⟩
  · have hs : Src m a M i j := by by_contra hs; exact hij (p1 i j hs)
    have hi : i ≠ 0 := fun hi => hij (by
      have := p3 0 j; rw [← hψ, hrow j, zero_pow two_ne_zero] at this; rw [hi]; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
    have hi' : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h)
    exact (sizeS_mono (by omega) (by omega)).trans (wt_src_ge hM hs).2
  · refine (sqn_le_of_sq_le p3).trans ((sqn_genSolve_le hab hpar hξ hχ _ h).trans ?_)
    rw [sqn_hat hξ hχ] at h2
    linarith

end Row

section Interp

variable {a b m : ℕ} {M : ℤ} {y : ℕ → ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

/-- The weighted norm of the solution. -/
theorem gen_weighted_le (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, ξ k 0 ≠ 0)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hh : ∑ l, h l ^ 2 ≤ L ^ 2 * sqn r) :
    ∑ i : Fin (b + 1), ∑ j, raySolve hab ξ χ r h i j ^ 2 / cas m i ≤
      (L + cp) ^ 2 * sqn r / Dlt b m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < Dlt b m := by unfold Dlt; positivity
  set q : Fin (b + 1) → Fin (a + 1) → ℝ := fun k l => invHat ξ χ r k l / (nd b k + nd a l) with hq
  set ν := matchIx hab with hν
  have hr := sqn_nonneg r
  have e0 : ∀ i : Fin (b + 1), 0 < cas m i := fun i => cas_pos hm i
  -- the two parts
  have hu : ∑ p : Fin (b + 1) × Fin (a + 1), (ξ (ν p.2) p.1 * h p.2 / √(cas m p.1)) ^ 2 ≤
      (L * √(sqn r / Dlt b m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type_right]
    calc _ = ∑ l, h l ^ 2 * (1 / Dlt b m) := by
          refine sum_congr rfl fun l _ => ?_
          rw [← casimir_inv hm hξ h0 (ν l), mul_sum]
          refine sum_congr rfl fun i _ => ?_
          dsimp only
          rw [div_pow, Real.sq_sqrt (e0 i).le]; unfold cas; ring
      _ = (∑ l, h l ^ 2) * (1 / Dlt b m) := by rw [sum_mul]
      _ ≤ (L ^ 2 * sqn r) * (1 / Dlt b m) := by gcongr
      _ = _ := by ring
  have hv : ∑ p : Fin (b + 1) × Fin (a + 1),
      ((∑ k ∈ univ.erase (ν p.2), ξ k p.1 * q k p.2) / √(cas m p.1)) ^ 2 ≤
      (cp * √(sqn r / Dlt b m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type_right, cp_sq]
    calc _ ≤ ∑ l, (Real.pi ^ 2 / 12 * ∑ k, invHat ξ χ r k l ^ 2) / Dlt b m := by
          refine sum_le_sum fun l _ => ?_
          have h1 := column_sum_le hm hξ h0 (univ.erase (ν l)) (fun k => q k l)
          refine le_trans (le_of_eq ?_) (h1.trans ?_)
          · refine sum_congr rfl fun i _ => ?_
            dsimp only
            rw [div_pow, Real.sq_sqrt (e0 i).le]
          · gcongr
            have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase (ν l))
              (fun k : Fin (b + 1) => 1 / |nd b k - nd b (ν l)|) (fun k => |invHat ξ χ r k l|)
            have hy : nd a l = -nd b (ν l) := by rw [hν, nd_matchIx hab hpar, neg_neg]
            calc (∑ k ∈ univ.erase (ν l), |q k l|) ^ 2 = (∑ k ∈ univ.erase (ν l),
                  1 / |nd b k - nd b (ν l)| * |invHat ξ χ r k l|) ^ 2 := by
                  congr 1
                  refine sum_congr rfl fun k _ => ?_
                  rw [hq]; dsimp only; rw [hy, ← sub_eq_add_neg, abs_div]; ring
              _ ≤ _ := hcs
              _ ≤ _ := by
                  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                  · refine le_trans (le_of_eq ?_) (sum_inv_sq_le (ν l))
                    exact sum_congr rfl fun k _ => by rw [div_pow, sq_abs, one_pow]
                  · simp_rw [sq_abs]
                    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
      _ = Real.pi ^ 2 / 12 * sqn (invHat ξ χ r) / Dlt b m := by
          rw [← sum_div, ← mul_sum, sum_comm]; rfl
      _ = _ := by rw [sqn_hat hξ hχ]; ring
  have key := minkowski univ _ _ (by positivity) (mul_nonneg cp_pos.le (Real.sqrt_nonneg _)) hu hv
  rw [← add_mul, mul_pow, Real.sq_sqrt (by positivity), Fintype.sum_prod_type] at key
  rw [mul_div_assoc]
  refine le_trans (le_of_eq ?_) key
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div, raySolve, sum_row_solve hχ, sum_div]
  refine sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← add_div, div_pow, Real.sq_sqrt (e0 i).le]

/-- **Lemma 4.1**, the bound (13) in the eighth power. -/
theorem gen_interp (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, ξ k 0 ≠ 0)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ) {L : ℝ} (hL : 0 ≤ L)
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ → ∃ h : Fin (a + 1) → ℝ,
      (∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j →
        raySolve hab ξ χ (genZ y b m a ψ₀) h 0 j = 0) ∧
      ∑ l, h l ^ 2 ≤ L ^ 2 * sqn (genZ y b m a ψ₀)) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * m) a M)) μ) (hμ0 : μ ≠ 0) :
    sizeP m ^ 4 * bSq m * Dlt b m ≤ (L ^ 2 + 1 / 4) ^ 3 * (L + cp) ^ 2 * μ ^ 8 := by
  have hM := gen_parity hμ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < Dlt b m := by unfold Dlt; positivity
  have hP := sizeP_pos m
  have hB : 0 < bSq m := by
    unfold bSq; have : 0 < 3 * (m : ℝ) - 3 / 4 := by linarith
    positivity
  have hcp := cp_pos
  set K := (L ^ 2 + 1 / 4) ^ 3 * (L + cp) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set E := sizeP m ^ 4 * bSq m * Dlt b m with hE
  have hE0 : 0 < E := by positivity
  set κ := √√(K / E) with hκ
  have hκ4 : κ ^ 4 = K / E := by
    rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, hκ, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have key := gen_inverse (κ := κ) (fun ψ₀ hψ₀ => ?_) hμ hμ0
  · have h1 : 1 ≤ (κ * μ ^ 2) ^ 4 := one_le_pow₀ key
    rw [mul_pow, hκ4, div_mul_eq_mul_div, le_div_iff₀ hE0] at h1
    linarith [show (μ ^ 2) ^ 4 = μ ^ 8 by ring, show K * (μ ^ 2) ^ 4 = K * μ ^ 8 by ring]
  obtain ⟨h, h1, h2⟩ := H ψ₀ hψ₀
  obtain ⟨φ, p1, p2, p3⟩ := gen_solution hM hψ₀ (genZ_genSolve hab hpar hξ hχ ψ₀ h) h1
  refine ⟨φ, p1, p2, ?_⟩
  have hR := gen_sizeP_le (y := y) (b := b) (m := m) hM hψ₀
  set r := genZ y b m a ψ₀ with hr
  have hr0 := sqn_nonneg r
  set W := ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * r i j ^ 2 with hW
  have n1 : sqn φ ≤ (L ^ 2 + 1 / 4) * sqn r :=
    (sqn_le_of_sq_le p3).trans ((sqn_genSolve_le hab hpar hξ hχ r h).trans (by linarith))
  have n2 : ∑ p : Fin (b + 1) × Fin (a + 1), φ p.1 p.2 ^ 2 * (1 / invWt m a M p.1 p.2) ^ 4 ≤
      1 / bSq m * ((L + cp) ^ 2 * sqn r / Dlt b m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (gen_weighted_le hab hpar hm hξ h0 hχ r h hL h2) (by positivity))
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hs : Src m a M i j
    · have hw := wt_src_pow hM hm hs
      have hc := cas_pos hm i
      have hw0 : 0 < bSq m * cas m i := by positivity
      dsimp only
      rw [div_pow, one_pow]
      calc φ i j ^ 2 * (1 / invWt m a M i j ^ 4) ≤
            raySolve hab ξ χ r h i j ^ 2 * (1 / (bSq m * cas m i)) :=
            mul_le_mul (p3 i j) (one_div_le_one_div_of_le hw0 hw)
              (one_div_nonneg.2 (hw0.le.trans hw)) (sq_nonneg _)
        _ = _ := by field_simp
    · dsimp only
      rw [p1 i j hs]
      have := cas_pos hm i
      have := div_nonneg (sq_nonneg (raySolve hab ξ χ r h i j)) this.le
      rw [zero_pow two_ne_zero, zero_mul]; positivity
  have n3 := holder_four univ (fun p : Fin (b + 1) × Fin (a + 1) => φ p.1 p.2 ^ 2)
    (fun p => 1 / invWt m a M p.1 p.2) fun _ _ => sq_nonneg _
  have e1 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), φ i j ^ 2 / invWt m a M i j =
      ∑ p : Fin (b + 1) × Fin (a + 1), φ p.1 p.2 ^ 2 * (1 / invWt m a M p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : ∑ p : Fin (b + 1) × Fin (a + 1), φ p.1 p.2 ^ 2 = sqn φ := by
    rw [Fintype.sum_prod_type]; rfl
  rw [e1]
  rw [e2] at n3
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := le_trans (by positivity) hR
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (n3.trans ?_)
  calc sqn φ ^ 3 * _ ≤ ((L ^ 2 + 1 / 4) * sqn r) ^ 3 *
        (1 / bSq m * ((L + cp) ^ 2 * sqn r / Dlt b m)) :=
        mul_le_mul (pow_le_pow_left₀ (sqn_nonneg _) n1 3) n2
          (sum_nonneg fun p _ => by positivity) (by positivity)
    _ = K / E * (sizeP m * sqn r) ^ 4 := by rw [hK, hE]; field_simp
    _ ≤ K / E * W ^ 4 := by gcongr
    _ = _ := by rw [mul_pow, hκ4]

end Interp

/-- **Proposition 4.2.** -/
theorem gen_one_sq {a b : ℕ} {y : ℕ → ℝ} (hy : NodeChain a y) (hab : a < b) (hpar : a % 2 = b % 2) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * 1) a M)) μ) (h0 : μ ≠ 0) : 25 / 16 < μ ^ 2 := by
  have hpi := pi_sq_lt
  have hl2 := Real.log_two_lt_d9
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  rcases le_or_gt (b : ℝ) 64 with hb | hb
  · have h1 : hSum b ≤ 5.16 := by
      have h2 := hSum_le_log b
      have h3 := Real.log_le_log (by linarith) hb
      linarith
    have := gen_row hy hab hpar (R := 3 / 2) (fun y hy => (rayR_one_le hab hpar hy).trans (by linarith))
      hμ h0
    push_cast at this
    linarith
  -- `b = 64 s⁸`
  set s : ℝ := (b / 64) ^ (1 / 8 : ℝ) with hs
  have hs8 : s ^ 8 = b / 64 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : Real.log b ≤ Real.log 64 + 8 * (s - 1) := by
    have e : (b : ℝ) = 64 * s ^ 8 := by rw [hs8]; ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    push_cast; linarith
  have hR : ∀ y ∈ nodes a, (rayR b 1 y : ℝ) ≤ (1.23 * s) ^ 2 := fun y hy => by
    refine (rayR_one_le hab hpar hy).trans ?_
    have h2 := hSum_le_log b
    nlinarith
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b 1
  obtain ⟨χ, hχ⟩ := gen_basis hy
  have key := gen_interp hab hpar le_rfl hξ (fun k => (hξ0 k).1.ne') hχ (L := 1.23 * s)
    (by positivity) (fun ψ₀ _ => by
      obtain ⟨h, h1, h2⟩ := zeroRow hab hpar hc hξ0 hR (invHat ξ χ (genZ y b 1 a ψ₀))
      refine ⟨h, fun j _ _ => ?_, by rwa [sqn_hat hξ hχ] at h2⟩
      rw [raySolve, solve_apply]
      exact sum_eq_zero fun l _ => by rw [h1 l, mul_zero]) hμ h0
  have hP : 2.62 ≤ sizeP 1 ^ 4 := by
    rw [sizeP_one, div_pow, le_div_iff₀ (by positivity)]
    have : Real.pi ^ 4 ≤ 9.87 ^ 2 := by
      rw [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hpi.le 2
    nlinarith
  have hB : bSq 1 = 81 / 32 := by unfold bSq; norm_num
  have hD : 64 * s ^ 8 ≤ Dlt b 1 := by rw [hs8]; unfold Dlt; push_cast; linarith
  have hcp := cp_lt
  have hcp0 := cp_pos
  have hs0 : 0 < s := by linarith
  have lo : 420 * s ^ 8 ≤ sizeP 1 ^ 4 * bSq 1 * Dlt b 1 := by
    rw [hB]
    calc 420 * s ^ 8 ≤ 2.62 * (81 / 32) * (64 * s ^ 8) := by nlinarith [pow_pos hs0 8]
      _ ≤ _ := by gcongr
  have up : ((1.23 * s) ^ 2 + 1 / 4) ^ 3 * (1.23 * s + cp) ^ 2 ≤ 27 * s ^ 8 := by
    have u1 : (1.23 * s) ^ 2 + 1 / 4 ≤ 1.77 * s ^ 2 := by nlinarith
    have u2 : 1.23 * s + cp ≤ 2.14 * s := by nlinarith
    calc _ ≤ (1.77 * s ^ 2) ^ 3 * (2.14 * s) ^ 2 := by gcongr
      _ = (1.77 ^ 3 * 2.14 ^ 2) * s ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  have h8 : μ ^ 8 ≤ (25 / 16) ^ 4 := by
    rw [show μ ^ 8 = (μ ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (not_lt.1 hcon) 4
  have : 420 * s ^ 8 ≤ 27 * s ^ 8 * (25 / 16) ^ 4 :=
    lo.trans (key.trans (mul_le_mul up h8 (by positivity) (by positivity)))
  nlinarith [pow_pos hs0 8]

end SharpSlope
