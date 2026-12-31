/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Theorem 7.1 (symmetric form of the pencil),
Theorem A.1 (the rank away from the lattice), Theorem B.1 (the arithmetic spectrum).

The doubled spins are `a = (2B, 2C, 2A)` in this order, `M` stands for twice the weight, `S = 2s`,
`R = a 0 + a 1 + a 2 = 2R₀`.
-/
import ThreeSpin.Defs
import ThreeSpin.PencilFormSpec
import ThreeSpin.PencilFormArith
import ThreeSpin.PencilFormExample

namespace ThreeSpin

open Matrix Finset Module VolumeGap

variable (a : Fin 3 → ℕ)

/-! ### FROZEN definitions -/

/-- `G² = 𝐆·𝐆`. -/
noncomputable def gSq : Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ k, gTot a k * gTot a k

/-- `K = J_B·(J_C × J_A)`. -/
noncomputable def kTriple : Matrix (SpinIndex a) (SpinIndex a) ℂ := tripleProduct a 0 1 2

/-- The vectors of weight `M/2`. -/
noncomputable def wSpace (M : ℤ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  LinearMap.ker (toEuclideanLin (gTot a 2) - ((M : ℂ) / 2) • LinearMap.id)

/-- The block of total spin `γ/2` in the weight `M/2`. -/
noncomputable def gBlock (M : ℤ) (γ : ℕ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  wSpace a M ⊓ LinearMap.ker (toEuclideanLin (gSq a) - (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • LinearMap.id)

/-- The blocks `g ≤ 2s - M` together. -/
noncomputable def pencilBlocks (S : ℕ) (M : ℤ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  ⨆ γ : ℕ, ⨆ _ : (γ : ℤ) ≤ 2 * S - M, gBlock a M γ

/-- `H_s = 2s + 1 - M`. -/
noncomputable def hParam (S : ℕ) (M : ℤ) : ℝ := (S : ℝ) + 1 - M / 2

/-- `N = K - (1/2)[G², U_z]`. -/
noncomputable def nMatrix : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  kTriple a - (1 / 2 : ℂ) • (gSq a * uTot a 2 - uTot a 2 * gSq a)

/-- `ℒ(H) = H U_z + N`. -/
noncomputable def lMatrix (H : ℂ) : Matrix (SpinIndex a) (SpinIndex a) ℂ := H • uTot a 2 + nMatrix a

/-- The rank of a matrix on the weight space. -/
noncomputable def wRank (M : ℤ) (X : Matrix (SpinIndex a) (SpinIndex a) ℂ) : ℕ :=
  finrank ℂ ↥((wSpace a M).map (toEuclideanLin X))

/-! ### Helpers -/

section Helpers

open PForm

lemma wSpace_eq (M : ℤ) : wSpace a M = V a M := rfl
lemma gBlock_eq (M : ℤ) (γ : ℕ) : gBlock a M γ = W a M γ := rfl
lemma pencilBlocks_eq (S : ℕ) (M : ℤ) : pencilBlocks a S M = PB a M (2 * S - M) := rfl
lemma lMatrix_eq (H : ℂ) : lMatrix a H = lM a H := by
  rw [lMatrix, nMatrix, uTot_eq]; rfl

end Helpers

/-! ### FROZEN statements -/

variable {a}

/-- **Theorem 7.1 (symmetric form of the pencil).** `T = J₁·(J₂ × J₃ + J₄ × J₅)` at the doubled spins
`(S, 2B, 2C, 2A, S - M)`. A Hermitian `h` with the blocks (20) on the total spins `g ≤ 2s - M` has there the
spectrum of `-2T` with multiplicities. If `H_s > R₀` all blocks occur and (21) holds; `u` is any bound for
the norm of `U_z` on the weight space. -/
theorem symmetric_pencil {S a₅ : ℕ} {M : ℤ} (hM : (a₅ : ℤ) = S - M) :
    ∃ h : Matrix (SpinIndex a) (SpinIndex a) ℂ, h.IsHermitian ∧
      (∀ v ∈ pencilBlocks a S M, toEuclideanLin h v ∈ pencilBlocks a S M) ∧
      (∀ γ γ' : ℕ, (γ : ℤ) ≤ 2 * S - M → (γ' : ℤ) ≤ 2 * S - M → ∀ v ∈ gBlock a M γ, ∀ w ∈ gBlock a M γ',
        inner ℂ w (toEuclideanLin h v) =
          if γ = γ' then (hParam S M : ℂ) * inner ℂ w (toEuclideanLin (uTot a 2) v) +
            inner ℂ w (toEuclideanLin (kTriple a) v)
          else if γ = γ' + 2 ∨ γ' = γ + 2 then
            ((√(hParam S M ^ 2 - ((max γ γ' : ℕ) / 2 : ℝ) ^ 2) : ℝ) : ℂ) *
              inner ℂ w (toEuclideanLin (uTot a 2) v)
          else 0) ∧
      (∀ μ : ℝ, finrank ℂ ↥(pencilBlocks a S M ⊓
          LinearMap.ker (toEuclideanLin h - (μ : ℂ) • LinearMap.id)) =
        finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
          LinearMap.ker (toEuclideanLin ((-2 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
            tripleProduct (pencilSpins S a₅ a) 0 3 4)) - (μ : ℂ) • LinearMap.id))) ∧
      (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 < hParam S M → pencilBlocks a S M = wSpace a M ∧
        ∀ u : ℝ, (∀ w ∈ wSpace a M, ‖toEuclideanLin (uTot a 2) w‖ ≤ u * ‖w‖) → ∀ v ∈ wSpace a M,
          ‖toEuclideanLin (h - (hParam S M : ℂ) • uTot a 2 - kTriple a) v‖ ≤
            (hParam S M - √(hParam S M ^ 2 - (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2) ^ 2)) * u * ‖v‖) := by
  have hH : 2 * hParam S M = ((2 * S - M : ℤ) : ℝ) + 2 := by unfold hParam; push_cast; ring
  have hHc : ((hParam S M : ℝ) : ℂ) = PForm.hParam' S M := by unfold hParam PForm.hParam'; push_cast; rfl
  have hΓ : ((2 * S - M : ℤ) - M) % 2 = 0 := by omega
  have hop : toEuclideanLin ((toEuclideanLin (𝕜 := ℂ)).symm (PForm.hOp a M (hParam S M))) =
      PForm.hOp a M (hParam S M) := LinearEquiv.apply_symm_apply _ _
  refine ⟨(toEuclideanLin (𝕜 := ℂ)).symm (PForm.hOp a M (hParam S M)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← isSymmetric_toEuclideanLin_iff, hop]
    exact fun x y => PForm.hOp_symm _ x y
  · intro v hv
    rw [hop]
    exact PForm.hOp_PB hH hΓ hv
  · intro γ γ' _ _ v hv w hw
    rw [hop, PForm.inner_hOp _ hv hw, uTot_eq, PForm.hco]
    by_cases h0 : γ = γ'
    · subst h0; simp only [ite_true]; rfl
    · rw [ite_eq_right h0, ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h0), add_zero, ite_mul, zero_mul]
      simp only [or_comm]
  · intro μ
    rw [hop, pencilBlocks_eq, PForm.finrank_similar hH hΓ, hHc]
    have h1 := PForm.finrank_pencil_blocks (a := a) hM (-(μ / 2))
    have e1 : (-2 * ((-(μ / 2) : ℝ) : ℂ)) = μ := by push_cast; ring
    rw [e1] at h1
    rw [h1]
    have e2 : ∀ (P : Submodule ℂ (EuclideanSpace ℂ (SpinIndex (pencilSpins S a₅ a)))) T,
        P ⊓ LinearMap.ker (toEuclideanLin T - ((-(μ / 2) : ℝ) : ℂ) • LinearMap.id) =
          P ⊓ LinearMap.ker (toEuclideanLin ((-2 : ℂ) • T) - (μ : ℂ) • LinearMap.id) := by
      intro P T
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · rw [h]; push_cast; module
      · have h3 := congrArg (fun x => (-(1 / 2) : ℂ) • x) h
        simp only [smul_smul] at h3
        have c1 : (-(1 / 2) * -2 : ℂ) = 1 := by norm_num
        have c2 : (-(1 / 2) * μ : ℂ) = ((-(μ / 2) : ℝ) : ℂ) := by push_cast; ring
        rwa [c1, c2, one_smul] at h3
    rw [e2]
  · intro hR
    have hPB : pencilBlocks a S M = wSpace a M := by
      refine le_antisymm PForm.PB_le fun v hv => PForm.mem_PB hv fun γ hγ w hw => ?_
      by_cases h0 : w = 0
      · rw [h0, inner_zero_left]
      obtain ⟨r, hr⟩ := PForm.W_parity hw h0
      have h1 := mem_range.1 (PForm.lt_nB hw h0)
      have h2 : ((2 * S - M : ℤ) : ℝ) + 2 ≤ γ := by
        have : (2 * S - M : ℤ) + 2 ≤ γ := by omega
        exact_mod_cast this
      have h3 : (γ : ℝ) ≤ ((a 0 + a 1 + a 2 : ℕ) : ℝ) := by
        have : γ ≤ a 0 + a 1 + a 2 := by simp only [PForm.nB] at h1; omega
        exact_mod_cast this
      linarith
    refine ⟨hPB, fun u hu v hv => ?_⟩
    set H := hParam S M
    set R := a 0 + a 1 + a 2 with hRdef
    have hR0 : (0 : ℝ) ≤ (R : ℝ) / 2 := by positivity
    set θ : ℕ → ℝ := fun n => if n + 2 ≤ R then √(H ^ 2 - (((n + 2 : ℕ) : ℝ) / 2) ^ 2) - H else 0 with hθ
    have hsq : √(H ^ 2 - ((R : ℝ) / 2) ^ 2) ≤ H := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ H)]
      refine Real.sqrt_le_sqrt ?_
      rw [Real.sqrt_sq (by linarith : 0 ≤ H)]
      nlinarith [sq_nonneg ((R : ℝ) / 2)]
    have hbound : ∀ n, |θ n| ≤ H - √(H ^ 2 - ((R : ℝ) / 2) ^ 2) := by
      intro n
      simp only [hθ]
      split_ifs with hn
      · have hn' : ((n + 2 : ℕ) : ℝ) ≤ R := by exact_mod_cast hn
        have hn0 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / 2 := by positivity
        have h1 : √(H ^ 2 - ((R : ℝ) / 2) ^ 2) ≤ √(H ^ 2 - (((n + 2 : ℕ) : ℝ) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have h2 : √(H ^ 2 - (((n + 2 : ℕ) : ℝ) / 2) ^ 2) ≤ H :=
          Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        rw [abs_le]; constructor <;> linarith
      · rw [abs_zero]; linarith
    have e : toEuclideanLin ((toEuclideanLin (𝕜 := ℂ)).symm (PForm.hOp a M H) - (H : ℂ) • uTot a 2 -
        kTriple a) v = PForm.mul M (toEuclideanLin (PencilAux.uT a 2)) (PForm.lc θ) v := by
      rw [map_sub, map_sub, hop, map_smul, uTot_eq]
      refine PForm.ext_blocks (f := PForm.hOp a M H - (H : ℂ) • toEuclideanLin (PencilAux.uT a 2) -
        toEuclideanLin (kTriple a)) (fun v hv => ?_) (fun v _ => PForm.mul_mem _ _ _)
        (fun γ γ' v hv w hw => ?_) hv
      · exact Submodule.sub_mem _ (Submodule.sub_mem _ (PForm.hOp_mem _ _)
          (Submodule.smul_mem _ _ (PForm.U_mem hv))) (PForm.K_mem hv)
      · rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_right, inner_sub_right, LinearMap.smul_apply,
          inner_smul_right, PForm.inner_hOp _ hv hw, PForm.inner_mul _ _ hw hv, PForm.hco, PForm.lc]
        by_cases h0 : w = 0
        · rw [h0]; simp
        by_cases h1 : v = 0
        · rw [h1]; simp
        have b1 := mem_range.1 (PForm.lt_nB hw h0)
        have b2 := mem_range.1 (PForm.lt_nB hv h1)
        simp only [PForm.nB] at b1 b2
        by_cases c0 : γ' = γ
        · subst c0
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          change _ - _ - inner ℂ w (toEuclideanLin (tripleProduct a 0 1 2) v) = _
          ring
        have hK : inner ℂ w (toEuclideanLin (kTriple a) v) = 0 := PForm.W_orth c0 hw (PForm.K_block hv)
        rw [ite_eq_right c0, ite_eq_right c0, hK]
        by_cases c1 : γ' = γ + 2
        · subst c1
          rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, max_eq_right (by omega)]
          simp only [hθ]
          rw [ite_eq_left (by omega), Complex.ofReal_sub]
          ring
        by_cases c2 : γ = γ' + 2
        · subst c2
          rw [ite_eq_left (Or.inr rfl), ite_eq_right c1, ite_eq_left rfl, max_eq_left (by omega)]
          simp only [hθ]
          rw [ite_eq_left (by omega), Complex.ofReal_sub]
          ring
        · rw [PForm.U_select hv hw (Ne.symm c0) c2 c1]; ring
    rw [e, mul_assoc]
    exact PForm.norm_mul_le (by linarith) (fun w hw => by rw [← uTot_eq]; exact hu w hw) hv θ hbound

/-- **Theorem A.1 (the rank away from the lattice)**, `C - B` integral. -/
theorem rank_away {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0) (H : ℂ) :
    wRank a M (lMatrix a H) ≤ wRank a M (uTot a 2) ∧
      ((¬∃ k : ℕ, k ≤ a 0 + a 1 + a 2 ∧ H = -((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 + k) →
        wRank a M (lMatrix a H) = wRank a M (uTot a 2)) := by
  rw [lMatrix_eq, uTot_eq]
  change finrank ℂ ↥((PForm.V a M).map _) ≤ finrank ℂ ↥((PForm.V a M).map _) ∧
    (_ → finrank ℂ ↥((PForm.V a M).map _) = finrank ℂ ↥((PForm.V a M).map _))
  refine ⟨PForm.rank_upper hpar H, fun hH => le_antisymm (PForm.rank_upper hpar H) ?_⟩
  by_cases h : (a 2 + a 0) % 2 = 1
  · exact PForm.rank_of_off (fun M _ hO => PForm.rank_mixed hpar h M hO) M hH
  · exact PForm.rank_of_off (fun M _ hO => PForm.rank_equal' hpar (by omega) M hO) M hH

/-- **Theorem A.1**, the example `(B, C, A) = (1, 1, 1/2)`, weight `1/2`, `H = 5/2`: rank `4` falls to `3`. -/
theorem rank_example : wRank ![2, 2, 1] 1 (uTot ![2, 2, 1] 2) = 4 ∧
    wRank ![2, 2, 1] 1 (lMatrix ![2, 2, 1] (5 / 2)) = 3 := by
  rw [lMatrix_eq, uTot_eq]
  exact ⟨PForm.ex₁', PForm.ex₁⟩

/-- **Theorem B.1 (the arithmetic spectrum)**, the criterion: for an occurring weight and `C - B ≥ 0`
integral, `U_z` is injective on the weight space exactly in mixed parities with `C ≥ A + B + |M|`. -/
theorem uz_invertible_iff {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0) (hBC : a 0 ≤ a 1)
    (hM : wSpace a M ≠ ⊥) :
    wSpace a M ⊓ LinearMap.ker (toEuclideanLin (uTot a 2)) = ⊥ ↔
      (a 0 + a 2) % 2 = 1 ∧ (a 2 : ℤ) + a 0 + |M| ≤ a 1 := by
  rw [uTot_eq]
  exact PForm.uz_inj_iff ha hpar hBC hM

/-- **Theorem B.1**, the spectrum with multiplicities of `-X₀⁻¹ N`: the eigenvalues are
`±(C - A - B + 1 + i + 2j)`, `0 ≤ i ≤ 2p`, `0 ≤ j ≤ t - 1/2`, where `P = 2p` is the even and `Q = 2t` the odd one of
`2A`, `2B`. The dimensions add up to that of the weight space, so the matrix is diagonalisable. -/
theorem arithmetic_spectrum {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0)
    (hM : wSpace a M ≠ ⊥) (hmix : (a 0 + a 2) % 2 = 1) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1)
    {P Q : ℕ} (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : Even P) (z : ℂ) :
    finrank ℂ ↥(wSpace a M ⊓ LinearMap.ker (toEuclideanLin (nMatrix a + z • uTot a 2))) =
        ((range (P + 1) ×ˢ range ((Q + 1) / 2) ×ˢ ({1, -1} : Finset ℤ)).filter fun x =>
          z = x.2.2 * (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + x.1 + 2 * x.2.1)).card ∧
      finrank ℂ ↥(wSpace a M) = (P + 1) * (Q + 1) := by
  have hS := PForm.site_of_V hM
  have hp : (a 0 + a 1 + a 2 + M) % 2 = 0 := by
    obtain ⟨p, hp⟩ := hS
    rw [PForm.mem_sSite, mem_pairSite] at hp
    omega
  have h01 : a 0 ≤ a 1 := by have := abs_nonneg M; omega
  have hU := (PForm.uz_inj_iff ha hpar h01 hM).2 ⟨hmix, hrect⟩
  have e : nMatrix a + z • uTot a 2 = PForm.lM a z := by rw [add_comm]; exact lMatrix_eq a z
  rw [e]
  exact PForm.arith hpar hp (by omega) hrect hU hPQ (Nat.even_iff.1 hP) z

/-- "The Volume Gap at Five-Valent Vertices", Theorem 7.2, first sentence: on `(1/2 ⊗ 1 ⊗ 1)` at the weight
`1/2` the characteristic polynomial of `U_z` is `x (4x⁴ - 20x² + 7)/4`. -/
theorem uz_charpoly : ∃ h : ∀ v ∈ wSpace ![1, 2, 2] 1,
    toEuclideanLin (uTot ![1, 2, 2] 2) v ∈ wSpace ![1, 2, 2] 1,
    ((toEuclideanLin (uTot ![1, 2, 2] 2)).restrict h).charpoly =
      Polynomial.C (1 / 4) * (Polynomial.X * (4 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 7)) := by
  rw [uTot_eq]
  exact ⟨fun v hv => PForm.U_mem hv, PForm.ex₂ _⟩

end ThreeSpin
