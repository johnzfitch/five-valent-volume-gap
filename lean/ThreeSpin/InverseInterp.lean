/-
Helper for Section 4.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": Lemma 4.1, the
interpolation bound (13), without roots.

* `weighted_solve_le`: `‖Q^{-1/2} ψ‖² ≤ (L + π/√12)² ‖r‖² / Δ`;
* `ray_interp`: if each `r` in the range has a preimage with resonant part at most `L ‖r‖`, vanishing at
  the exterior source sites of the first row, then
  `d_m⁴ b_m² Δ ≤ (L² + 1/4)³ (L + π/√12)² μ⁸`.
-/
import ThreeSpin.InverseCasimir
import ThreeSpin.InverseRow

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- `π / √12`. -/
noncomputable def cp : ℝ := Real.pi / √12

lemma cp_pos : 0 < cp := by unfold cp; positivity

lemma cp_sq : cp ^ 2 = Real.pi ^ 2 / 12 := by
  unfold cp; rw [div_pow, Real.sq_sqrt (by norm_num)]

lemma cp_lt : cp < 91 / 100 := by
  have h1 := Real.pi_lt_d4
  have h2 := Real.pi_pos
  have := cp_pos
  have h3 := cp_sq
  nlinarith

lemma minkowski {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ i ∈ s, u i ^ 2 ≤ A ^ 2) (hv : ∑ i ∈ s, v i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, (u i + v i) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq s u v
  have h1 : ∑ i ∈ s, u i * v i ≤ A * B := by
    refine le_of_sq_le_sq (hcs.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have : ∑ i ∈ s, (u i + v i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, u i * v i + ∑ i ∈ s, v i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]; nlinarith

/-- `(∑ x s)⁴ ≤ (∑ x)³ ∑ x s⁴` for nonnegative `x`. -/
lemma holder_four {ι : Type*} (S : Finset ι) (x s : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, x i * s i) ^ 4 ≤ (∑ i ∈ S, x i) ^ 3 * ∑ i ∈ S, x i * s i ^ 4 := by
  have cs : ∀ t : ι → ℝ, (∑ i ∈ S, x i * t i) ^ 2 ≤ (∑ i ∈ S, x i) * ∑ i ∈ S, x i * t i ^ 2 :=
    fun t => by
    have := sum_mul_sq_le_sq_mul_sq S (fun i => √(x i)) (fun i => √(x i) * t i)
    have e1 : ∑ i ∈ S, √(x i) * (√(x i) * t i) = ∑ i ∈ S, x i * t i :=
      sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hx i hi)]
    have e2 : ∑ i ∈ S, √(x i) ^ 2 = ∑ i ∈ S, x i := sum_congr rfl fun i hi => Real.sq_sqrt (hx i hi)
    have e3 : ∑ i ∈ S, (√(x i) * t i) ^ 2 = ∑ i ∈ S, x i * t i ^ 2 :=
      sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hx i hi)]
    rwa [e1, e2, e3] at this
  have h1 := cs s
  have h2 := cs fun i => s i ^ 2
  have h0 : 0 ≤ ∑ i ∈ S, x i := sum_nonneg hx
  simp only [← pow_mul] at h2
  calc (∑ i ∈ S, x i * s i) ^ 4 = ((∑ i ∈ S, x i * s i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ S, x i) * ∑ i ∈ S, x i * s i ^ 2) ^ 2 := by gcongr
    _ = (∑ i ∈ S, x i) ^ 2 * (∑ i ∈ S, x i * s i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ S, x i) ^ 2 * ((∑ i ∈ S, x i) * ∑ i ∈ S, x i * s i ^ 4) := by gcongr
    _ = _ := by ring

section Interp

variable {a b m : ℕ} {M : ℤ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

/-- `ℓ (ℓ + 1)`. -/
noncomputable def cas (m i : ℕ) : ℝ := ((m : ℝ) + i) * (m + i + 1)

lemma cas_pos (hm : 1 ≤ m) (i : ℕ) : 0 < cas m i := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold cas; positivity

/-- A sum of columns of `Q^{-1/2}` by the triangle inequality. -/
lemma column_sum_le (hm : 1 ≤ m) (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (h0 : ∀ k, ξ k 0 ≠ 0) (S : Finset (Fin (b + 1))) (q : Fin (b + 1) → ℝ) :
    ∑ i : Fin (b + 1), (∑ k ∈ S, ξ k i * q k) ^ 2 / cas m i ≤ (∑ k ∈ S, |q k|) ^ 2 / Dlt b m := by
  have h1 : ∀ i, (∑ k ∈ S, ξ k i * q k) ^ 2 ≤ (∑ k ∈ S, |q k|) * ∑ k ∈ S, |q k| * ξ k i ^ 2 :=
    fun i => by
    have := sum_mul_sq_le_sq_mul_sq S (fun k => √|q k|) (fun k => √|q k| * |ξ k i|)
    have e1 : ∑ k ∈ S, √|q k| * (√|q k| * |ξ k i|) = ∑ k ∈ S, |ξ k i * q k| :=
      sum_congr rfl fun k _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul, mul_comm]
    have e2 : ∑ k ∈ S, √|q k| ^ 2 = ∑ k ∈ S, |q k| :=
      sum_congr rfl fun k _ => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∑ k ∈ S, (√|q k| * |ξ k i|) ^ 2 = ∑ k ∈ S, |q k| * ξ k i ^ 2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [e1, e2, e3] at this
    refine le_trans ?_ this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs (fun k => ξ k i * q k) S) 2
  calc _ ≤ ∑ i : Fin (b + 1), (∑ k ∈ S, |q k|) * ∑ k ∈ S, |q k| * (ξ k i ^ 2 / cas m i) := by
        refine sum_le_sum fun i _ => ?_
        rw [div_le_iff₀ (cas_pos hm i)]
        refine (h1 i).trans (le_of_eq ?_)
        have hc := (cas_pos hm i).ne'
        have e : (∑ k ∈ S, |q k| * (ξ k i ^ 2 / cas m i)) * cas m i =
            ∑ k ∈ S, |q k| * ξ k i ^ 2 := by
          rw [sum_mul]
          exact sum_congr rfl fun k _ => by field_simp
        rw [mul_assoc, e]
    _ = (∑ k ∈ S, |q k|) * ∑ k ∈ S, |q k| * (1 / Dlt b m) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_sum, ← casimir_inv hm hξ h0 k]; rfl
    _ = _ := by rw [← sum_mul]; ring

/-- The weighted norm of the solution. -/
theorem weighted_solve_le (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, ξ k 0 ≠ 0)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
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
theorem ray_interp (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, ξ k 0 ≠ 0)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ) {L : ℝ} (hL : 0 ≤ L)
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ → ∃ h : Fin (a + 1) → ℝ,
      (∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j →
        raySolve hab ξ χ (rayZ' b m a ψ₀) h 0 j = 0) ∧
      ∑ l, h l ^ 2 ≤ L ^ 2 * sqn (rayZ' b m a ψ₀)) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (hμ0 : μ ≠ 0) :
    sizeP m ^ 4 * bSq m * Dlt b m ≤ (L ^ 2 + 1 / 4) ^ 3 * (L + cp) ^ 2 * μ ^ 8 := by
  have hM := ray_parity hμ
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
  have key := ray_inverse (κ := κ) (fun ψ₀ hψ₀ => ?_) hμ hμ0
  · have h1 : 1 ≤ (κ * μ ^ 2) ^ 4 := one_le_pow₀ key
    rw [mul_pow, hκ4, div_mul_eq_mul_div, le_div_iff₀ hE0] at h1
    linarith [show (μ ^ 2) ^ 4 = μ ^ 8 by ring, show K * (μ ^ 2) ^ 4 = K * μ ^ 8 by ring]
  obtain ⟨h, h1, h2⟩ := H ψ₀ hψ₀
  obtain ⟨φ, p1, p2, p3⟩ := ray_solution hM hψ₀ (rayZ'_raySolve hab hpar hξ hχ ψ₀ h) h1
  refine ⟨φ, p1, p2, ?_⟩
  have hR := sizeP_mul_sqn_le (b := b) (m := m) hM hψ₀
  set r := rayZ' b m a ψ₀ with hr
  have hr0 := sqn_nonneg r
  set W := ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * r i j ^ 2 with hW
  have n1 : sqn φ ≤ (L ^ 2 + 1 / 4) * sqn r :=
    (sqn_le_of_sq_le p3).trans ((sqn_raySolve_le hab hpar hξ hχ r h).trans (by linarith))
  have n2 : ∑ p : Fin (b + 1) × Fin (a + 1), φ p.1 p.2 ^ 2 * (1 / invWt m a M p.1 p.2) ^ 4 ≤
      1 / bSq m * ((L + cp) ^ 2 * sqn r / Dlt b m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (weighted_solve_le hab hpar hm hξ h0 hχ r h hL h2) (by positivity))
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

end ThreeSpin
