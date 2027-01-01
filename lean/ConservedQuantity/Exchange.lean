/-
Proposition 2.1 of "The Other Conserved Quantity": the unitary operator that exchanges two sites
(`exchangeOp_unitary`, `exchangeOp_lax`), and for equal spins the commutator of `ψ(1 + l)` with the product of two
sites (`psi_lax`).
-/
import ConservedQuantity.Block

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

variable {n : ℕ} (a : Fin n → ℕ) {I K : Fin n}

/-- The function in `exchangeOp`. -/
noncomputable def exFun (m s l : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((l - m : ℝ) : ℂ)) *
    (Complex.Gamma (1 + l - Complex.I * s) / Complex.Gamma (1 + l + Complex.I * s))

lemma exchangeOp_eq (I K : Fin n) (s : ℝ) :
    exchangeOp a I K s = pairFun a I K (exFun |(a I : ℝ) / 2 - (a K : ℝ) / 2| s) := rfl

lemma exFun_unit (m s : ℝ) {l : ℝ} (hl : 0 ≤ l) : star (exFun m s l) * exFun m s l = 1 := by
  have h1 : (starRingEnd ℂ) (Complex.Gamma (1 + l - Complex.I * s)) = Complex.Gamma (1 + l + Complex.I * s) := by
    rw [← Complex.Gamma_conj]; congr 1; simp
  have h2 : (starRingEnd ℂ) (Complex.Gamma (1 + l + Complex.I * s)) = Complex.Gamma (1 + l - Complex.I * s) := by
    rw [← h1, Complex.conj_conj]
  have g1 : Complex.Gamma (1 + l + Complex.I * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g2 : Complex.Gamma (1 + l - Complex.I * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h3 : (starRingEnd ℂ) (Complex.exp (Real.pi * Complex.I * ((l - m : ℝ) : ℂ))) *
      Complex.exp (Real.pi * Complex.I * ((l - m : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [exFun, Complex.star_def, map_mul, map_div₀, h1, h2]
  field_simp
  exact h3

/-- The ratio of consecutive values. -/
lemma exFun_step (m s : ℝ) {l : ℝ} (hl : 0 < l) :
    exFun m s l * (s - Complex.I * l) = (s + Complex.I * l) * exFun m s (l - 1) := by
  have hI := Complex.I_mul_I
  have n1 : (l : ℂ) - Complex.I * s ≠ 0 := fun h => hl.ne' (by simpa using congrArg Complex.re h)
  have n2 : (l : ℂ) + Complex.I * s ≠ 0 := fun h => hl.ne' (by simpa using congrArg Complex.re h)
  have g1 : Complex.Gamma (l + Complex.I * s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hl)
  have e1 : Complex.Gamma (1 + l - Complex.I * s) = (l - Complex.I * s) * Complex.Gamma (l - Complex.I * s) := by
    rw [← Complex.Gamma_add_one _ n1]; congr 1; ring
  have e2 : Complex.Gamma (1 + l + Complex.I * s) = (l + Complex.I * s) * Complex.Gamma (l + Complex.I * s) := by
    rw [← Complex.Gamma_add_one _ n2]; congr 1; ring
  have e3 : Complex.exp (Real.pi * Complex.I * ((l - m : ℝ) : ℂ)) =
      -Complex.exp (Real.pi * Complex.I * ((l - 1 - m : ℝ) : ℂ)) := by
    rw [show (Real.pi * Complex.I * ((l - m : ℝ) : ℂ)) = Real.pi * Complex.I * ((l - 1 - m : ℝ) : ℂ) + Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  unfold exFun
  rw [e1, e2, e3, show (1 : ℂ) + ((l - 1 : ℝ) : ℂ) - Complex.I * s = l - Complex.I * s by push_cast; ring,
    show (1 : ℂ) + ((l - 1 : ℝ) : ℂ) + Complex.I * s = l + Complex.I * s by push_cast; ring]
  field_simp
  linear_combination (-2 * (l : ℂ) * s * Complex.Gamma (l - Complex.I * s)) * hI

lemma lam_nonneg (hIK : I ≠ K) (i : SpinIndex a) : 0 ≤ lam a I K i := by
  obtain ⟨x, hx, -⟩ := lam_spec a hIK i; rw [hx]; positivity

theorem exchangeOp_unitary (hIK : I ≠ K) (s : ℝ) :
    (exchangeOp a I K s)ᴴ * exchangeOp a I K s = 1 ∧ exchangeOp a I K s * (exchangeOp a I K s)ᴴ = 1 := by
  have h : (exchangeOp a I K s)ᴴ * exchangeOp a I K s = 1 := by
    rw [exchangeOp_eq, pairFun_conjTranspose, pairFun_mul]
    rw [show (1 : Op a) = pairFun a I K fun _ => 1 by rw [pairFun_const, one_smul]]
    exact matFun_congr _ fun i => exFun_unit _ s (lam_nonneg a hIK i)
  exact ⟨h, mul_eq_one_comm.1 h⟩

/-- The vector parts are exchanged. -/
lemma exchange_vec (hIK : I ≠ K) (s : ℝ) (k : Fin 3) :
    exchangeOp a I K s * ((s / 2 : ℂ) • (spinOn a I - spinOn a K) k + cross (spinOn a I) (spinOn a K) k) =
      ((s / 2 : ℂ) • (spinOn a I - spinOn a K) k - cross (spinOn a I) (spinOn a K) k) * exchangeOp a I K s := by
  rw [exchangeOp_eq]
  refine matFun_intertwine _ fun i j => ?_
  change exFun _ s (lam a I K i) * _ = _ * exFun _ s (lam a I K j)
  rw [eig_add, eig_sub, eig_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hi := lam_nonneg a hIK i
  have hj := lam_nonneg a hIK j
  rcases block_cases a hIK k i j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1]; ring
  · have h3 := exFun_step |(a I : ℝ) / 2 - (a K : ℝ) / 2| s (l := lam a I K i) (by linarith)
    rw [show lam a I K i - 1 = lam a I K j by linarith] at h3
    rw [h2]
    linear_combination (1 / 2 * eig (pairCas_isHermitian a I K) ((spinOn a I - spinOn a K) k) i j) * h3
  · have h3 := exFun_step |(a I : ℝ) / 2 - (a K : ℝ) / 2| s (l := lam a I K j) (by linarith)
    rw [show lam a I K j - 1 = lam a I K i by linarith] at h3
    rw [h2]
    linear_combination (-1 / 2 * eig (pairCas_isHermitian a I K) ((spinOn a I - spinOn a K) k) i j) * h3
  · rw [h1, h2]; ring

lemma pairFun_comm_dot (hIK : I ≠ K) (f : ℝ → ℂ) :
    pairFun a I K f * dot (spinOn a I) (spinOn a K) = dot (spinOn a I) (spinOn a K) * pairFun a I K f := by
  refine pairFun_commute a I K ?_ f
  rw [pairCas_eq a hIK]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

lemma pairFun_comm_add (hIK : I ≠ K) (f : ℝ → ℂ) (k : Fin 3) :
    pairFun a I K f * (spinOn a I + spinOn a K) k = (spinOn a I + spinOn a K) k * pairFun a I K f :=
  pairFun_commute a I K (pairCas_comm_add a hIK k) f

lemma cross_swap (hIK : I ≠ K) (k : Fin 3) :
    cross (spinOn a K) (spinOn a I) k = -cross (spinOn a I) (spinOn a K) k := by
  simp only [cross, spinComm a hIK.symm _ _]; abel

theorem exchangeOp_lax (hIK : I ≠ K) (s : ℝ) (u : ℂ) (p q : Fin 2) :
    exchangeOp a I K s * (lax a I (u + s / 2) * lax a K (u - s / 2)) p q * (exchangeOp a I K s)ᴴ =
      (lax a K (u - s / 2) * lax a I (u + s / 2)) p q := by
  have hU := (exchangeOp_unitary a hIK s).2
  have key : exchangeOp a I K s * (lax a I (u + s / 2) * lax a K (u - s / 2)) p q =
      (lax a K (u - s / 2) * lax a I (u + s / 2)) p q * exchangeOp a I K s := by
    have e1 : lax a I (u + s / 2) * lax a K (u - s / 2) = _ := site_mul (a := spinOn a I) (b := spinOn a K) _ _
    have e2 : lax a K (u - s / 2) * lax a I (u + s / 2) = _ := site_mul (a := spinOn a K) (b := spinOn a I) _ _
    have h1 := pairFun_comm_dot a hIK (exFun |(a I : ℝ) / 2 - (a K : ℝ) / 2| s)
    have h2 := pairFun_comm_add a hIK (exFun |(a I : ℝ) / 2 - (a K : ℝ) / 2| s)
    rw [← exchangeOp_eq] at h1 h2
    have h3 : ∀ k, exchangeOp a I K s * ((u - s / 2) • spinOn a I k + (u + s / 2) • spinOn a K k -
        cross (spinOn a I) (spinOn a K) k) = ((u + s / 2) • spinOn a K k + (u - s / 2) • spinOn a I k -
        cross (spinOn a K) (spinOn a I) k) * exchangeOp a I K s := by
      intro k
      have h4 := exchange_vec a hIK s k
      have h5 : (u - s / 2) • spinOn a I k + (u + s / 2) • spinOn a K k - cross (spinOn a I) (spinOn a K) k =
          u • (spinOn a I + spinOn a K) k - ((s / 2 : ℂ) • (spinOn a I - spinOn a K) k + cross (spinOn a I) (spinOn a K) k) := by
        simp only [Pi.add_apply, Pi.sub_apply]; module
      have h6 : (u + s / 2) • spinOn a K k + (u - s / 2) • spinOn a I k - cross (spinOn a K) (spinOn a I) k =
          u • (spinOn a I + spinOn a K) k - ((s / 2 : ℂ) • (spinOn a I - spinOn a K) k - cross (spinOn a I) (spinOn a K) k) := by
        rw [cross_swap a hIK]; simp only [Pi.add_apply, Pi.sub_apply]; module
      rw [h5, h6, mul_sub, sub_mul, h4, mul_smul_comm, smul_mul_assoc, h2]
    rw [e1, e2, svec, svec, ← dot_comm (spinComm a hIK), mul_comm (u - s / 2 : ℂ), mul_add (exchangeOp a I K s),
      add_mul _ _ (exchangeOp a I K s), mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc, h3]
    congr 1
    split_ifs
    · rw [mul_sub, sub_mul, h1]; simp
    · simp
  rw [key, mul_assoc, hU, mul_one]

/-! ### The commutator with the digamma function -/

lemma psi_step {l : ℝ} (hl : 0 < l) : psi (1 + l) = psi l + 1 / l := by
  have hd : DifferentiableAt ℝ Real.Gamma l := Real.differentiableAt_Gamma fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hd' : DifferentiableAt ℝ Real.Gamma (l + 1) := Real.differentiableAt_Gamma fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h1 : deriv (fun x => Real.Gamma (x + 1)) l = deriv Real.Gamma (l + 1) := deriv_comp_add_const _ _ _
  have h2 : (fun x => Real.Gamma (x + 1)) =ᶠ[nhds l] fun x => x * Real.Gamma x := by
    filter_upwards [lt_mem_nhds hl] with x hx
    exact Real.Gamma_add_one hx.ne'
  have h3 : deriv (fun x => x * Real.Gamma x) l = 1 * Real.Gamma l + l * deriv Real.Gamma l := by
    have := ((hasDerivAt_id l).mul hd.hasDerivAt).deriv
    exact this
  have hG := (Real.Gamma_pos_of_pos hl).ne'
  rw [psi, psi, logDeriv_apply, logDeriv_apply, add_comm 1 l, ← h1, h2.deriv_eq, h3, Real.Gamma_add_one hl.ne']
  field_simp
  ring

/-- `[ψ(1 + l), J_I × J_K] = -(i / 2) (J_I - J_K)` for equal spins. -/
lemma psi_cross (hIK : I ≠ K) (hs : a I = a K) (k : Fin 3) :
    pairFun a I K (fun l => psi (1 + l)) * cross (spinOn a I) (spinOn a K) k -
      cross (spinOn a I) (spinOn a K) k * pairFun a I K (fun l => psi (1 + l)) =
        -(Complex.I / 2) • (spinOn a I - spinOn a K) k := by
  refine eig_injective (pairCas_isHermitian a I K) ?_
  ext i j
  rw [eig_sub, eig_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  unfold pairFun
  rw [eig_matFun_mul, eig_mul_matFun]
  change ((psi (1 + lam a I K i) : ℝ) : ℂ) * _ - _ * ((psi (1 + lam a I K j) : ℝ) : ℂ) = _
  have hi := lam_nonneg a hIK i
  have hj := lam_nonneg a hIK j
  rcases block_cases a hIK k i j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, block_diag a hIK hs k h1]; ring
  · have h3 : 0 < lam a I K i := by linarith
    have h4 : (lam a I K i : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    rw [h2, psi_step h3, show 1 + lam a I K j = lam a I K i by linarith]
    push_cast; field_simp; ring
  · have h3 : 0 < lam a I K j := by linarith
    have h4 : (lam a I K j : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    rw [h2, psi_step h3, show 1 + lam a I K i = lam a I K j by linarith]
    push_cast; field_simp; ring
  · rw [h1, h2]; ring

/-- **The local commutator.** -/
theorem psi_lax (hIK : I ≠ K) (hs : a I = a K) (u : ℂ) (p q : Fin 2) :
    pairFun a I K (fun l => psi (1 + l)) * (lax a I u * lax a K u) p q -
      (lax a I u * lax a K u) p q * pairFun a I K (fun l => psi (1 + l)) =
        (Complex.I / 2) • (lax a I u p q - lax a K u p q) := by
  have e1 : lax a I u * lax a K u = _ := site_mul (a := spinOn a I) (b := spinOn a K) u u
  have h1 := pairFun_comm_dot a hIK (fun l => psi (1 + l))
  have h2 := pairFun_comm_add a hIK (fun l => psi (1 + l))
  have h3 := psi_cross a hIK hs
  generalize pairFun a I K (fun l => psi (1 + l)) = F at h1 h2 h3 ⊢
  have h4 : ∀ k, F * (u • spinOn a I k + u • spinOn a K k - cross (spinOn a I) (spinOn a K) k) =
      (u • spinOn a I k + u • spinOn a K k - cross (spinOn a I) (spinOn a K) k) * F +
        (Complex.I / 2) • (spinOn a I - spinOn a K) k := by
    intro k
    have h5 := h2 k
    rw [Pi.add_apply] at h5
    rw [← smul_add, mul_sub, sub_mul, mul_smul_comm, h5, smul_mul_assoc, sub_eq_iff_eq_add.1 (h3 k)]
    module
  rw [e1, svec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, h4, lax, smul_add, Finset.sum_add_distrib]
  have h6 : F * (if p = q then (u * u) • (1 : Op a) - dot (spinOn a I) (spinOn a K) else 0) =
      (if p = q then (u * u) • (1 : Op a) - dot (spinOn a I) (spinOn a K) else 0) * F := by
    split_ifs
    · rw [mul_sub, sub_mul, h1]; simp
    · simp
  rw [h6]
  simp only [Pi.sub_apply, Fin.sum_univ_three]
  module

end ConservedQuantity
