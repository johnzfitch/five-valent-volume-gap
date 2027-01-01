/-
The exact ground state and the form: `Ψ_s(l) + Ψ_{σ-s}(k) - τ(s)` is a sum of squares of differences with nonnegative weights.
-/
import PairingMeasurements.BoxPositive

namespace PairingMeasurements.Positive

open Finset Radial

variable {D : Dat} {W : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

/-- A symmetric matrix that annihilates a vector `ω`. -/
lemma jump_form {n : ℕ} {M : ℕ → ℕ → ℝ} {w : ℕ → ℝ} (hs : ∀ i < n, ∀ j < n, M i j = M j i) (h0 : ∀ i < n, ∑ j ∈ range n, M i j * w j = 0) (f : ℕ → ℂ) :
    ∑ i ∈ range n, ∑ j ∈ range n, M i j * (star (w i * f i : ℂ) * (w j * f j)).re = -(1 / 2) * ∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f i - f j‖ ^ 2 := by
  have e : ∀ i j, (star (w i * f i : ℂ) * (w j * f j)).re = w i * w j * ((‖f i‖ ^ 2 + ‖f j‖ ^ 2 - ‖f i - f j‖ ^ 2) / 2) := fun i j => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have a1 : ∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f i‖ ^ 2 = 0 := sum_eq_zero fun i hi => by
    have : ∀ j ∈ range n, M i j * (w i * w j) * ‖f i‖ ^ 2 = w i * ‖f i‖ ^ 2 * (M i j * w j) := fun j _ => by ring
    rw [sum_congr rfl this, ← mul_sum, h0 i (mem_range.1 hi), mul_zero]
  have a2 : ∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f j‖ ^ 2 = 0 := by
    rw [sum_comm, ← a1]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs j (mem_range.1 hj) i (mem_range.1 hi)]; ring
  have a3 : ∑ i ∈ range n, ∑ j ∈ range n, M i j * (star (w i * f i : ℂ) * (w j * f j)).re = 1 / 2 * (∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f i‖ ^ 2) +
      1 / 2 * (∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f j‖ ^ 2) - 1 / 2 * ∑ i ∈ range n, ∑ j ∈ range n, M i j * (w i * w j) * ‖f i - f j‖ ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [e]; ring
  rw [a3, a1, a2]; ring

lemma z_pos {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) (i : ℕ) : 0 < D.z i s := by
  have hb := abs_le.1 D.hbe
  unfold Dat.z
  refine mul_pos (prod_pos fun j _ => ?_) (prod_pos fun j _ => ?_) <;>
  · have := j.cast_nonneg (α := ℝ)
    linarith

/-- The transform to the basis of the second pair. -/
noncomputable def trans (D : Dat) (W : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (u : ℕ → ℂ) (κ : ℕ) : ℂ := ∑ i ∈ range D.n, ((√(W i) * P κ i : ℝ) : ℂ) * u i

/-- The matrix of a function of the second pair spin. -/
lemma trans_form (g : ℝ → ℝ) (u : ℕ → ℂ) : ∑ κ ∈ range D.n, g (D.kay κ) * ‖trans D W P u κ‖ ^ 2 =
    ∑ i ∈ range D.n, ∑ j ∈ range D.n, √(W i) * √(W j) * D.ent P g i j * (star (u i) * u j).re := by
  have h : ∀ κ, ‖trans D W P u κ‖ ^ 2 = ∑ i ∈ range D.n, ∑ j ∈ range D.n, √(W i) * P κ i * (√(W j) * P κ j) * (star (u i) * u j).re := fun κ => by
    have h1 : ((‖trans D W P u κ‖ ^ 2 : ℝ) : ℂ) = star (trans D W P u κ) * trans D W P u κ := by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h2
    rw [h2]
    unfold trans
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.re_ofReal_mul]
    congr 1; push_cast; ring
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold Dat.ent
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun κ _ => by ring

/-- The matrix of `Ψ_s(l) + Ψ_{σ-s}(k) - τ(s)`. -/
noncomputable def mat (D : Dat) (W : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (s : ℝ) (i j : ℕ) : ℝ :=
  (if i = j then Psi s (D.ell i) - D.tau s else 0) + √(W i) * √(W j) * D.ent P (Psi (D.sig - s)) i j

lemma mat_ground (h : D.Sys W P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) {i : ℕ} (hi : i < D.n) : ∑ j ∈ range D.n, mat D W P s i j * (√(W j) * D.z j s) = 0 := by
  have hW : ∀ j ∈ range D.n, √(W j) * √(W j) = W j := fun j hj => Real.mul_self_sqrt (h.weight.pos j (mem_range.1 hj)).le
  have e1 : ∑ j ∈ range D.n, √(W i) * √(W j) * D.ent P (Psi (D.sig - s)) i j * (√(W j) * D.z j s) =
      √(W i) * ∑ κ ∈ range D.n, P κ i * ∑ j ∈ range D.n, W j * P κ j * D.z j s * Psi (D.sig - s) (D.kay κ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    unfold Dat.ent
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun κ _ => ?_
    linear_combination √(W i) * (Psi (D.sig - s) (D.kay κ) * P κ i * P κ j) * D.z j s * hW j hj
  have e2 : ∀ κ ∈ range D.n, ∑ j ∈ range D.n, W j * P κ j * D.z j s * Psi (D.sig - s) (D.kay κ) = ∑ j ∈ range D.n, W j * P κ j * D.z j s * (D.tau s - Psi s (D.ell j)) := fun κ hκ => by
    have := Dat.ground h.weight (h.eig κ (mem_range.1 hκ)) h1 h2
    rw [← sub_eq_zero, ← sum_sub_distrib, ← this]
    exact sum_congr rfl fun j _ => by ring
  have e3 : ∑ κ ∈ range D.n, P κ i * ∑ j ∈ range D.n, W j * P κ j * D.z j s * (D.tau s - Psi s (D.ell j)) = D.z i s * (D.tau s - Psi s (D.ell i)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ j ∈ range D.n, ∑ κ ∈ range D.n, P κ i * (W j * P κ j * D.z j s * (D.tau s - Psi s (D.ell j))) = if i = j then D.z j s * (D.tau s - Psi s (D.ell j)) else 0 := fun j hj => by
      have h3 := h.complete i j hi (mem_range.1 hj)
      calc _ = (W j * ∑ κ ∈ range D.n, P κ i * P κ j) * (D.z j s * (D.tau s - Psi s (D.ell j))) := by
            rw [mul_sum, sum_mul]; exact sum_congr rfl fun κ _ => by ring
        _ = _ := by rw [h3]; split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left (mem_range.2 hi)]
  unfold mat
  simp_rw [add_mul, ite_mul, zero_mul]
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_range.2 hi), e1, sum_congr rfl fun κ hκ => by rw [e2 κ hκ], e3]
  ring

lemma mat_offdiag (h : D.Sys W P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) (hij : i ≠ j) : mat D W P s i j ≤ 0 := by
  unfold mat
  rw [ite_eq_right hij, zero_add]
  have hC := D.hC
  have hb := abs_le.1 D.hbe
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (offdiag h (abs_lt.2 ⟨?_, ?_⟩) hi hj hij) <;>
  · unfold Dat.kay Dat.sig Dat.A; push_cast; linarith

/-- **The form as a sum of squares**: for `u = ω f`, `ω_i = √W_i z_i(s)`. -/
theorem form_eq (h : D.Sys W P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) (f : ℕ → ℂ) :
    let u : ℕ → ℂ := fun i => ((√(W i) * D.z i s : ℝ) : ℂ) * f i
    ∑ i ∈ range D.n, Psi s (D.ell i) * ‖u i‖ ^ 2 + ∑ κ ∈ range D.n, Psi (D.sig - s) (D.kay κ) * ‖trans D W P u κ‖ ^ 2 - D.tau s * ∑ i ∈ range D.n, ‖u i‖ ^ 2 =
      1 / 2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, -mat D W P s i j * (√(W i) * D.z i s * (√(W j) * D.z j s)) * ‖f i - f j‖ ^ 2 := by
  intro u
  have h3 := jump_form (M := mat D W P s) (w := fun i => √(W i) * D.z i s) (n := D.n) (fun i _ j _ => by
    unfold mat; rw [Dat.ent_symm]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring) (fun i hi => mat_ground h h1 h2 hi) f
  have h4 : ∑ i ∈ range D.n, ∑ j ∈ range D.n, mat D W P s i j * (star (u i) * u j).re =
      ∑ i ∈ range D.n, Psi s (D.ell i) * ‖u i‖ ^ 2 + ∑ κ ∈ range D.n, Psi (D.sig - s) (D.kay κ) * ‖trans D W P u κ‖ ^ 2 - D.tau s * ∑ i ∈ range D.n, ‖u i‖ ^ 2 := by
    rw [trans_form, mul_sum, add_sub_right_comm, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold mat
    simp_rw [add_mul, ite_mul, zero_mul]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi]
    have : (star (u i) * u i).re = ‖u i‖ ^ 2 := by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [this]; ring
  rw [← h4]
  change ∑ i ∈ range D.n, ∑ j ∈ range D.n, mat D W P s i j * (star (((√(W i) * D.z i s : ℝ) : ℂ) * f i) * (((√(W j) * D.z j s : ℝ) : ℂ) * f j)).re = _
  rw [h3, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- **The exact lower bound**: `Ψ_s(l) + Ψ_{σ-s}(k) ≥ τ(s)` for `β < s < α + 1`. -/
theorem exact_lower (h : D.Sys W P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) (u : ℕ → ℂ) :
    D.tau s * ∑ i ∈ range D.n, ‖u i‖ ^ 2 ≤ ∑ i ∈ range D.n, Psi s (D.ell i) * ‖u i‖ ^ 2 + ∑ κ ∈ range D.n, Psi (D.sig - s) (D.kay κ) * ‖trans D W P u κ‖ ^ 2 := by
  have hw : ∀ i ∈ range D.n, 0 < √(W i) * D.z i s := fun i hi => mul_pos (Real.sqrt_pos.2 (h.weight.pos i (mem_range.1 hi))) (z_pos h1 h2 i)
  have h3 := form_eq h h1 h2 fun i => u i / ((√(W i) * D.z i s : ℝ) : ℂ)
  have e : ∀ i ∈ range D.n, ((√(W i) * D.z i s : ℝ) : ℂ) * (u i / ((√(W i) * D.z i s : ℝ) : ℂ)) = u i := fun i hi => mul_div_cancel₀ _ (by exact_mod_cast (hw i hi).ne')
  have e2 : ∀ κ, trans D W P (fun i => ((√(W i) * D.z i s : ℝ) : ℂ) * (u i / ((√(W i) * D.z i s : ℝ) : ℂ))) κ = trans D W P u κ := fun κ => sum_congr rfl fun i hi => by dsimp only; rw [e i hi]
  dsimp only at h3
  simp only [e2] at h3
  have e3 : ∀ g : ℕ → ℝ, ∑ i ∈ range D.n, g i * ‖((√(W i) * D.z i s : ℝ) : ℂ) * (u i / ((√(W i) * D.z i s : ℝ) : ℂ))‖ ^ 2 = ∑ i ∈ range D.n, g i * ‖u i‖ ^ 2 := fun g =>
    sum_congr rfl fun i hi => by rw [e i hi]
  have e4 := e3 fun _ => 1
  simp only [one_mul] at e4
  rw [e3 fun i => Psi s (D.ell i), e4] at h3
  have h4 : 0 ≤ 1 / 2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, -mat D W P s i j * (√(W i) * D.z i s * (√(W j) * D.z j s)) *
      ‖u i / ((√(W i) * D.z i s : ℝ) : ℂ) - u j / ((√(W j) * D.z j s : ℝ) : ℂ)‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => sum_nonneg fun j hj => ?_)
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (mul_nonneg (neg_nonneg.2 (mat_offdiag h h1 h2 (mem_range.1 hi) (mem_range.1 hj) hij)) (mul_pos (hw i hi) (hw j hj)).le) (sq_nonneg _)
  linarith

/-- The logarithms are larger than the digamma functions. -/
lemma Psi_le_log {t x : ℝ} (ht : |t| < x + 1) : Psi t x ≤ Real.log (1 + x) := by
  have h1 := abs_lt.1 ht
  have a := PhaseRule.PhaseAux.psi_le_log (show 0 < x + 1 - t by linarith)
  have b := PhaseRule.PhaseAux.psi_le_log (show 0 < x + 1 + t by linarith)
  have c : Real.log (x + 1 - t) + Real.log (x + 1 + t) ≤ 2 * Real.log (1 + x) := by
    rw [← Real.log_mul (by linarith) (by linarith), ← Real.log_rpow (by linarith)]
    refine Real.log_le_log (mul_pos (by linarith) (by linarith)) ?_
    rw [Real.rpow_two]; nlinarith [sq_nonneg t]
  unfold Psi dg
  linarith

/-- The logarithms of the two spins are at least `τ(s)`. -/
theorem log_lower (h : D.Sys W P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) (u : ℕ → ℂ) :
    D.tau s * ∑ i ∈ range D.n, ‖u i‖ ^ 2 ≤ ∑ i ∈ range D.n, Real.log (1 + D.ell i) * ‖u i‖ ^ 2 + ∑ κ ∈ range D.n, Real.log (1 + D.kay κ) * ‖trans D W P u κ‖ ^ 2 := by
  have hb := abs_le.1 D.hbe
  have hC := D.hC
  refine (exact_lower h h1 h2 u).trans (add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun κ _ => ?_)) <;>
    refine mul_le_mul_of_nonneg_right (Psi_le_log (abs_lt.2 ⟨?_, ?_⟩)) (sq_nonneg _)
  · unfold Dat.ell; linarith [i.cast_nonneg (α := ℝ)]
  · unfold Dat.ell; linarith [i.cast_nonneg (α := ℝ)]
  · unfold Dat.kay Dat.sig Dat.A; linarith [κ.cast_nonneg (α := ℝ)]
  · unfold Dat.kay Dat.sig Dat.A; linarith [κ.cast_nonneg (α := ℝ)]

end PairingMeasurements.Positive
