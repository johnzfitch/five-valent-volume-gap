/-
"The Volume Gap at Five-Valent Vertices", Theorem 11.2: the eigenvalues `(a - b)/2`, `a + b = 2s`, of
`J_x(s)`. The eigenvector has the entries `p_k / √(N choose k)` with the coefficients `p_k` of
`p = (1 + X)^a (1 - X)^b`, `N = a + b`; the eigenvalue equation is `(1 - X²) p' = ((a - b) - N X) p`.
-/
import VolumeGap.LadderSplitDefs

namespace VolumeGap

open Matrix Finset Module.End Polynomial

/-- The polynomial `(1 + X)^a (1 - X)^b`. -/
noncomputable def jxPoly (a b : ℕ) : ℝ[X] := (1 + X) ^ a * (1 - X) ^ b

lemma jxPoly_derivative (a b : ℕ) : (1 - X ^ 2) * derivative (jxPoly a b) =
    (C ((a : ℝ) - b) - C ((a : ℝ) + b) * X) * jxPoly a b := by
  have h1 : (1 + X) * derivative ((1 + X : ℝ[X]) ^ a) = C (a : ℝ) * (1 + X) ^ a := by
    rcases a with _ | a
    · simp
    · rw [derivative_pow_succ]; simp; ring
  have h2 : (1 - X) * derivative ((1 - X : ℝ[X]) ^ b) = -C (b : ℝ) * (1 - X) ^ b := by
    rcases b with _ | b
    · simp
    · rw [derivative_pow_succ]; simp; ring
  unfold jxPoly
  rw [derivative_mul]
  rw [C_sub, C_add]
  linear_combination ((1 - X) * (1 - X) ^ b) * h1 + ((1 + X) * (1 + X) ^ a) * h2

/-- The three-term recursion of the coefficients. -/
lemma jxPoly_coeff (a b k : ℕ) : ((k : ℝ) + 1) * (jxPoly a b).coeff (k + 1) +
    (if k = 0 then 0 else ((a : ℝ) + b - k + 1) * (jxPoly a b).coeff (k - 1)) =
      ((a : ℝ) - b) * (jxPoly a b).coeff k := by
  have h := congrArg (fun q : ℝ[X] => q.coeff k) (jxPoly_derivative a b)
  have e1 : (1 - X ^ 2 : ℝ[X]) * derivative (jxPoly a b) =
      derivative (jxPoly a b) - derivative (jxPoly a b) * X * X := by ring
  have e2 : (C ((a : ℝ) - b) - C ((a : ℝ) + b) * X) * jxPoly a b =
      C ((a : ℝ) - b) * jxPoly a b - C ((a : ℝ) + b) * (jxPoly a b * X) := by ring
  simp only [e1, e2, coeff_sub, coeff_C_mul] at h
  rcases k with _ | _ | k
  · simp [coeff_derivative] at h ⊢; linarith
  · simp only [coeff_mul_X, coeff_derivative, mul_coeff_zero, coeff_X_zero, mul_zero] at h
    simp at h ⊢
    norm_num at h ⊢
    linarith
  · simp only [coeff_mul_X, coeff_derivative] at h
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    push_cast at h ⊢
    linarith

/-- **The eigenvalues of `J_x(s)`**: `(a - b)/2` for `a + b = 2s`. -/
theorem jxChain_hasEigenvalue (a b : ℕ) :
    HasEigenvalue (toLin' (jxChain (a + b))) (((a : ℝ) - b) / 2) := by
  set N := a + b with hN
  set p := jxPoly a b with hp
  let w : ℕ → ℝ := fun k => (√(N.choose k : ℝ))⁻¹
  let Y : ℕ → ℝ := fun k => if k ≤ N then p.coeff k * w k else 0
  -- the two products of a link and a weight
  have lk : ∀ k < N, jxLink ((N : ℝ) / 2) (((k + 1 : ℕ) : ℝ) - 1 - N / 2) * w (k + 1) =
      ((k : ℝ) + 1) / 2 * w k ∧ jxLink ((N : ℝ) / 2) (((k + 1 : ℕ) : ℝ) - 1 - N / 2) * w k =
      ((N : ℝ) - k) / 2 * w (k + 1) := by
    intro k hk
    have hk' : (0 : ℝ) < N - k := by
      have : (k : ℝ) < N := by exact_mod_cast hk
      linarith
    have hc : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk.le
    have hc' : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * (N - k) := by
      have := Nat.choose_succ_right_eq N k
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast this
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have e : jxLink ((N : ℝ) / 2) (((k + 1 : ℕ) : ℝ) - 1 - N / 2) = √(N - k) * √(k + 1) / 2 := by
      unfold jxLink
      rw [← Real.sqrt_mul hk'.le]
      congr 2; push_cast; ring
    have e2 : √(N.choose (k + 1) : ℝ) = √(N.choose k : ℝ) * √(N - k) / √(k + 1) := by
      rw [← Real.sqrt_mul hc.le, ← hc', Real.sqrt_mul (by positivity), mul_div_assoc,
        div_self (Real.sqrt_pos.2 hk1).ne', mul_one]
    have s1 := Real.sqrt_pos.2 hk'
    have s2 := Real.sqrt_pos.2 hk1
    have s3 := Real.sqrt_pos.2 hc
    have t1 := Real.mul_self_sqrt hk'.le
    have t2 := Real.mul_self_sqrt hk1.le
    simp only [w]
    rw [e, e2]
    constructor
    · field_simp
      rw [sq, t2]
    · field_simp
      rw [sq, t1]
  have hY : ∀ k, N + 1 ≤ k → Y k = 0 := fun k hk => ite_eq_right (by omega)
  refine hasEigenvalue_iff_mulVec.2 ⟨fun i => Y i, fun h => ?_, funext fun i => ?_⟩
  · have h0 := congrFun h ⟨0, by omega⟩
    have : p.coeff 0 = 1 := by simp [hp, jxPoly, coeff_zero_eq_eval_zero]
    simp [Y, w, this] at h0
  · unfold jxChain
    rw [jacobi_mulVec_apply _ hY i, Pi.smul_apply, smul_eq_mul]
    obtain ⟨i, hi⟩ := i
    dsimp only
    have hr := jxPoly_coeff a b i
    rw [← hp] at hr
    have hNR : (N : ℝ) = a + b := by rw [hN]; push_cast; rfl
    have t1 : (if i = 0 then 0 else jxLink ((N : ℝ) / 2) ((i : ℝ) - 1 - N / 2) * Y (i - 1)) =
        (if i = 0 then 0 else ((a : ℝ) + b - i + 1) * p.coeff (i - 1)) / 2 * w i := by
      rcases i with _ | j
      · simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
        simp only [Y]
        rw [ite_eq_left (by omega), mul_left_comm, (lk j (by omega)).2, hNR]
        push_cast; ring
    have t2 : jxLink ((N : ℝ) / 2) (((i + 1 : ℕ) : ℝ) - 1 - N / 2) * Y (i + 1) =
        ((i : ℝ) + 1) * p.coeff (i + 1) / 2 * w i := by
      rcases Nat.lt_or_ge i N with h | h
      · simp only [Y]
        rw [ite_eq_left (by omega), mul_left_comm, (lk i h).1]; ring
      · obtain rfl : i = N := by omega
        have hz : p.coeff (N + 1) = 0 := by
          refine coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ?_)
          refine natDegree_mul_le.trans (add_le_add ?_ ?_)
          · refine natDegree_pow_le.trans ?_
            have : (1 + X : ℝ[X]).natDegree ≤ 1 := by compute_degree
            nlinarith
          · refine natDegree_pow_le.trans ?_
            have : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree
            nlinarith
        rw [hY _ le_rfl, hz]; ring
    have Yi : Y i = p.coeff i * w i := ite_eq_left (by omega)
    rw [t1, t2, Yi]
    linear_combination (w i / 2) * hr

end VolumeGap
