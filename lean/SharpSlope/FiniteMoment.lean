/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the second
moment test for a finite second chain `starkLink (c + 1) n` with `n ≥ 498 c`. The proof is that of
`ThreeSpin/WideMoment.lean` with the moments of `SharpSlope/FiniteBasis.lean`.
-/
import SharpSlope.FiniteBasis
import ThreeSpin.WideMoment

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- Cauchy, with the loss `0.99`. -/
lemma fin_moment_arith {C M D K : ℝ} (hD : 0 < D)
    (h : C ^ 2 ≤ (K - 102 / 100) * D) : (C + M) ^ 2 ≤ K * (D + 99 / 100 * M ^ 2) := by
  have h2 : (C + M) ^ 2 * D ≤ (C ^ 2 + 102 / 100 * D) * (D + 99 / 100 * M ^ 2) := by
    nlinarith [sq_nonneg (99 / 100 * C * M - D), mul_nonneg hD.le (sq_nonneg M), sq_nonneg (C * M),
      sq_nonneg D]
  have h3 : (C ^ 2 + 102 / 100 * D) * (D + 99 / 100 * M ^ 2) ≤ K * D * (D + 99 / 100 * M ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ hD
  linarith

variable {a c k : ℕ} {M : ℤ} {ξ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
  {χ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}

/-- The mass of a kernel vector off the sources. -/
lemma fin_mass_off {n : ℝ} (hc : 1 ≤ c) (hn : 498 * (c : ℝ) ≤ n) (hac : a < c) (hpar : a % 2 = c % 2) (hk : 1 ≤ k) (hM : ((c : ℤ) + M) % 2 = 0)
    (hξ : EigBasis (stark (a + 1) k) (fun u => nd a u) ξ) (h0 : ∀ u, ξ u 0 ≠ 0)
    (hχ : EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun u => nd c u) χ)
    {C : ℝ} (hC : 0 < C)
    (hχ0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k)) (h : Fin (a + 1) → ℝ)
    [∀ i j, Decidable (Src k c M i j)] :
    (98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - casG a k + 99 / 100 * ((M : ℝ) / 2) ^ 2) *
        ∑ u, h u ^ 2 ≤ ((c : ℝ) / 2 + |(M : ℝ) / 2|) ^ 2 * ∑ i : Fin (a + 1), ∑ j : Fin (c + 1),
        if Src k c M i j then 0 else kerVec hac ξ χ h i j ^ 2 := by
  set φ := kerVec hac ξ χ h with hφ
  set g : Fin (c + 1) → ℝ := fun j => (2 * (j : ℝ) - c - M) / 2 with hg
  have e1 : ∑ i : Fin (a + 1), ∑ j, cas k i * φ i j ^ 2 =
      ∑ u, h u ^ 2 * (casG a k - nd a u ^ 2 / 2) := by
    simp_rw [← mul_sum, hφ, ker_row hac hpar hχ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← casimir_diag hk hξ h0 u, mul_sum]
    exact sum_congr rfl fun i _ => by unfold cas; ring
  have e2 : ∑ u, h u ^ 2 * (98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - nd a u ^ 2 / 8 +
      99 / 100 * ((M : ℝ) / 2) ^ 2) ≤ ∑ i : Fin (a + 1), ∑ j, g j ^ 2 * φ i j ^ 2 := by
    rw [sum_comm]
    simp_rw [← mul_sum, hφ, ker_col hac hξ, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun u _ => ?_
    obtain ⟨m1, m2⟩ := fin_moments hc hn hχ hC hχ0 (dualIx hac u)
    have m0 : ∑ j, χ (dualIx hac u) j ^ 2 = 1 := by
      simp_rw [sq]; rw [eig_orth hχ, ite_eq_left rfl]
    have hd : ((dualIx hac u : ℕ) : ℝ) = ((c : ℝ) - nd a u) / 2 := by
      have : 2 * ((dualIx hac u : ℕ) : ℤ) = a + c - 2 * u := by
        unfold dualIx; have := u.2; dsimp only; omega
      have h2 : 2 * ((dualIx hac u : ℕ) : ℝ) = a + c - 2 * u := by exact_mod_cast this
      unfold nd; linarith
    have e : ∑ j, g j ^ 2 * (h u ^ 2 * χ (dualIx hac u) j ^ 2) =
        h u ^ 2 * (1 / 4 * ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) ^ 2 * χ (dualIx hac u) j ^ 2 -
          M / 2 * ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) * χ (dualIx hac u) j ^ 2 +
          (M : ℝ) ^ 2 / 4 * ∑ j, χ (dualIx hac u) j ^ 2) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by rw [hg]; ring
    rw [e, m0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have m3 : (M : ℝ) * ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) * χ (dualIx hac u) j ^ 2 ≤
        ((M : ℝ) ^ 2 + (c : ℝ) ^ 2) / 800 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left m1 (abs_nonneg _)).trans ?_
      have := sq_abs (M : ℝ)
      nlinarith [sq_nonneg (|(M : ℝ)| - c)]
    rw [hd] at m2
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith [sq_nonneg (nd a u)]
  have lower : (98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - casG a k + 99 / 100 * ((M : ℝ) / 2) ^ 2) *
      ∑ u, h u ^ 2 ≤ ∑ i : Fin (a + 1), ∑ j, (g j ^ 2 - cas k i) * φ i j ^ 2 := by
    have : ∑ i : Fin (a + 1), ∑ j, (g j ^ 2 - cas k i) * φ i j ^ 2 =
        ∑ i : Fin (a + 1), ∑ j, g j ^ 2 * φ i j ^ 2 -
          ∑ i : Fin (a + 1), ∑ j, cas k i * φ i j ^ 2 := by
      simp_rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, e1]
    refine le_trans ?_ (sub_le_sub_right e2 _)
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun u _ => ?_
    nlinarith [mul_nonneg (sq_nonneg (h u)) (sq_nonneg (nd a u))]
  refine lower.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hgi : g j = ((idxG c M j : ℤ) : ℝ) / 2 := by rw [hg]; unfold idxG; push_cast; ring
  have hcas := cas_pos hk i
  split_ifs with hs
  · -- on the sources `|g| ≤ ℓ`
    obtain ⟨s1, s2, -⟩ := hs
    have s1' : ((idxG c M j : ℤ) : ℝ) ≤ 2 * k + 2 * i := by exact_mod_cast s1
    have s2' : -((idxG c M j : ℤ) : ℝ) ≤ 2 * k + 2 * i := by exact_mod_cast s2
    have : g j ^ 2 ≤ cas k i := by
      rw [hgi]; unfold cas
      have h0 : (0 : ℝ) ≤ (k : ℝ) + i := by positivity
      nlinarith
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : |g j| ≤ (c : ℝ) / 2 + |(M : ℝ) / 2| := by
      have hj : (j : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h1 := neg_abs_le ((M : ℝ) / 2)
      have h2 := le_abs_self ((M : ℝ) / 2)
      rw [hg, abs_le]; constructor <;> dsimp only <;> linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this
    linarith

/-- **Proposition 6.1.** -/
theorem fin_moment_sq {n : ℝ} (hn : 498 * (c : ℝ) ≤ n) (hac : a < c) (hpar : a % 2 = c % 2) (hk : 1 ≤ k)
    (h : ((c : ℝ) / 2) ^ 2 ≤ (5 * k - 102 / 100) * (98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - casG a k)) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix (starkLink (c + 1) n) a (a + 2 * k) c M)) μ) (hμ0 : μ ≠ 0) :
    8 / 5 ≤ μ ^ 2 := by
  classical
  have hM := gen_parity hμ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  obtain ⟨ξ, hξ, _, _, hξ0⟩ := inv_ray_basis a k
  obtain ⟨χ, hχ, ⟨C, hC, hχ0⟩, -⟩ := fin_basis c (n := n) (by linarith)
  set D := 98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - casG a k with hD
  have hD0 : 0 < D := by
    by_contra hneg
    have : (5 * (k : ℝ) - 102 / 100) * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    nlinarith
  have key := gen_bound (K := 5 * k / 4) (s := sizeS k) (by positivity) (sizeS_pos hk)
    (fun ψ hψ => ⟨ψ, hψ, rfl, fun i j hij => ?_, ?_⟩) hμ hμ0
  · rw [sizeP_mul_sizeS hk] at key
    have : (0 : ℝ) < k := by linarith
    refine le_of_mul_le_mul_left ?_ this
    linarith
  · have hs : Src k c M i j := by by_contra hs; exact hij (hψ i j hs)
    exact (sizeS_mono (by omega) (by omega)).trans (wt_src_ge hM hs).2
  -- the projection on the kernel
  set p := invHat ξ χ ψ with hp
  set t : Fin (a + 1) → ℝ := fun u => p u (dualIx hac u) with ht
  set φ := kerVec hac ξ χ t with hφ
  have hN0 : 0 ≤ ∑ u, t u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hin : ∑ u, t u ^ 2 = ∑ i, ∑ j, φ i j * ψ i j := by
    have e : ∀ u, t u = ∑ i, ∑ j, ξ u i * χ (dualIx hac u) j * ψ i j := fun u => by
      rw [ht, hp]
      unfold invHat
      dsimp only
      rw [Matrix.mul_apply, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun i _ => by rw [transpose_apply]; ring
    calc _ = ∑ u, ∑ i, ∑ j, t u * (ξ u i * χ (dualIx hac u) j * ψ i j) := by
          refine sum_congr rfl fun u _ => ?_
          rw [sq]; nth_rw 2 [e u]
          simp_rw [mul_sum]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [hφ, kerVec, of_apply, sum_mul]
          exact sum_congr rfl fun u _ => by ring
  have hoff := fin_mass_off (M := M) (by omega) hn hac hpar hk hM hξ (fun u => (hξ0 u).1.ne') hχ hC hχ0 t
  rw [← hφ] at hoff
  set O := ∑ i : Fin (a + 1), ∑ j : Fin (c + 1), if Src k c M i j then 0 else φ i j ^ 2 with hO
  set I := ∑ i : Fin (a + 1), ∑ j : Fin (c + 1), if Src k c M i j then φ i j ^ 2 else 0 with hI
  have hO0 : 0 ≤ O := sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity
  have hIO : I + O = ∑ u, t u ^ 2 := by
    rw [← ker_norm hac hpar hξ hχ t, hI, hO, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [hφ]
  have harith := fin_moment_arith (K := 5 * k) (M := |(M : ℝ) / 2|) hD0 h
  rw [sq_abs] at harith
  have hO1 : ∑ u, t u ^ 2 ≤ 5 * k * O := by
    have hpos : 0 < D + 99 / 100 * ((M : ℝ) / 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_left (hoff.trans ((mul_le_mul_of_nonneg_right harith hO0).trans
      (le_of_eq ?_))) hpos
    ring
  have hcs : (∑ u, t u ^ 2) ^ 2 ≤ I * sqn ψ := by
    rw [hin]
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (a + 1) × Fin (c + 1)))
      (fun q => if Src k c M q.1 q.2 then φ q.1 q.2 else 0) (fun q => ψ q.1 q.2)
    simp only [Fintype.sum_prod_type] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with hs
      · rfl
      · rw [hψ i j hs]; ring
    · congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  have hproj : 5 * k * ∑ u, t u ^ 2 ≤ (5 * k - 1) * sqn ψ := by
    have hS := sqn_nonneg ψ
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact mul_nonneg (by linarith) hS
    refine le_of_mul_le_mul_left ?_ h0
    have h5 : 5 * k * I ≤ (5 * k - 1) * ∑ u, t u ^ 2 := by nlinarith
    calc (∑ u, t u ^ 2) * (5 * k * ∑ u, t u ^ 2) = 5 * k * (∑ u, t u ^ 2) ^ 2 := by ring
      _ ≤ 5 * k * (I * sqn ψ) := by gcongr
      _ = 5 * k * I * sqn ψ := by ring
      _ ≤ (5 * k - 1) * (∑ u, t u ^ 2) * sqn ψ := by gcongr
      _ = _ := by ring
  -- the image
  have himg : 4 * (sqn ψ - ∑ u, t u ^ 2) ≤ sqn (genZ (starkLink (c + 1) n) a k c ψ) := by
    rw [← sqn_hat hξ hχ (genZ (starkLink (c + 1) n) a k c ψ), ← sqn_hat hξ hχ ψ, ← hp]
    unfold sqn
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun u _ => ?_
    have e : ∀ l, invHat ξ χ (genZ (starkLink (c + 1) n) a k c ψ) u l = (nd a u + nd c l) * p u l := fun l =>
      hat_sumOp hξ hχ ψ u l
    simp_rw [e]
    rw [← add_sum_erase _ _ (mem_univ (dualIx hac u)), ← add_sum_erase _ _ (mem_univ (dualIx hac u))]
    have : t u = p u (dualIx hac u) := rfl
    rw [this, add_sub_cancel_left, mul_sum]
    refine (sum_le_sum fun l hl => ?_).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hd : nd a u = -nd c (dualIx hac u) := by
      have : 2 * ((dualIx hac u : ℕ) : ℤ) = a + c - 2 * u := by
        unfold dualIx; have := u.2; dsimp only; omega
      have h2 : 2 * ((dualIx hac u : ℕ) : ℝ) = a + c - 2 * u := by exact_mod_cast this
      unfold nd; linarith
    have h4 := nd_sub_sq_ge (b := c) fun h' : (l : ℕ) = dualIx hac u =>
      (mem_erase.1 hl).1 (Fin.ext h')
    rw [mul_pow, hd, neg_add_eq_sub]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  change sqn ψ ≤ 5 * k / 4 * sqn (genZ (starkLink (c + 1) n) a k c ψ)
  nlinarith

end SharpSlope
