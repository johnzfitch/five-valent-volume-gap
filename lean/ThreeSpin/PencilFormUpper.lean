/-
Helpers for `ThreeSpin.PencilForm`: the first claim of Theorem A.1, `rank ℒ(H) ≤ rank U_z` for all `H`
(`rank_upper`). At the physical parameters of large spins the ranks agree by Proposition 2.2.
-/
import ThreeSpin.PencilFormRank
import ThreeSpin.PencilFormBasis
import ThreeSpin.Rank
import ThreeSpin.GridBasis
import VolumeGap.OperatorGrid

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

/-- The rank and the dimension from an isometry onto a subspace. -/
lemma rank_of_iso {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {V : Matrix n ι ℂ}
    (h1 : Vᴴ * V = 1) {P : Submodule ℂ (EuclideanSpace ℂ n)} (h2 : ∀ w, WithLp.toLp 2 (V *ᵥ w) ∈ P)
    (h3 : ∀ φ ∈ P, ∃ w, WithLp.ofLp φ = V *ᵥ w) {X : Matrix n n ℂ} {N : Matrix ι ι ℂ} (h4 : X * V = V * N) :
    finrank ℂ ↥(P.map (op X)) = N.rank ∧ finrank ℂ ↥P = Fintype.card ι := by
  let t : ι → EuclideanSpace ℂ n := fun q => WithLp.toLp 2 fun i => V i q
  have hsum : ∀ w : ι → ℂ, ∑ q, w q • t q = WithLp.toLp 2 (V *ᵥ w) := by
    intro w
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_congr rfl fun q _ => mul_comm _ _
  have hind : LinearIndependent ℂ t := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h : V *ᵥ g = 0 := by rw [hsum] at hg; exact congrArg WithLp.ofLp hg
    have : g = 0 := by rw [← one_mulVec g, ← h1, ← mulVec_mulVec, h, mulVec_zero]
    rw [this]; rfl
  have hspan : Submodule.span ℂ (Set.range t) = P := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun φ hφ => ?_
    · rintro _ ⟨q, rfl⟩
      have := h2 (Pi.single q 1)
      rw [mulVec_single_one] at this
      exact this
    · obtain ⟨w, hw⟩ := h3 φ hφ
      have : φ = ∑ q, w q • t q := by rw [hsum]; exact WithLp.ofLp_injective 2 hw
      rw [this]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  refine ⟨finrank_map_basis hind hspan (op X) N fun q => ?_, ?_⟩
  · rw [hsum fun p => N p q]
    have := congrArg (fun Y : Matrix n ι ℂ => fun i => Y i q) h4
    exact congrArg (WithLp.toLp 2) this
  · rw [← hspan, finrank_span_eq_card hind]

/-- The nullity of `T` on the invariant space through the grid. -/
lemma nullity_grid (b : Fin 5 → ℕ) :
    finrank ℂ ↥(invariantSpace b ⊓ LinearMap.ker (op (tripleProduct b 0 1 2 + tripleProduct b 0 3 4) -
          (((0 : ℝ) : ℂ)) • LinearMap.id)) + (gridMatrix 1 1 (b 0) (b 1) (b 2) (b 3) (b 4)).rank =
      (gridSite (b 0) (b 1) (b 2) (b 3) (b 4)).card := by
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_grid_basis 1 1 b
  obtain ⟨r1, r2⟩ := rank_of_iso (P := invariantSpace b) w1
    (fun w => mem_invariantSpace.2 fun k => by
      refine congrArg (WithLp.toLp 2) (?_ : tot b k *ᵥ (W *ᵥ w) = 0)
      rw [mulVec_mulVec, w2, zero_mulVec])
    (fun φ hφ => w3 _ fun k => congrArg WithLp.ofLp (mem_invariantSpace.1 hφ k)) w4
  rw [rank_ofReal] at r1
  have h := finrank_map_ker (op (Complex.I • normalForm 1 1 b)) (invariantSpace b)
  rw [r1, r2, Fintype.card_coe] at h
  have hk : LinearMap.ker (op (tripleProduct b 0 1 2 + tripleProduct b 0 3 4) - (((0 : ℝ) : ℂ)) • LinearMap.id) =
      LinearMap.ker (op (Complex.I • normalForm 1 1 b)) := by
    have e : Complex.I • normalForm 1 1 b = (4 : ℂ) • (tripleProduct b 0 1 2 + tripleProduct b 0 3 4) := by
      rw [normalForm, smul_smul, Complex.ofReal_one, one_smul, one_smul]
      congr 1
      linear_combination (-4 : ℂ) * Complex.I_mul_I
    ext v
    rw [e, map_smul, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Complex.ofReal_zero, zero_smul, sub_zero, smul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left (by norm_num)⟩
  rw [hk, add_comm]
  exact h

lemma nullity_T (S a₅ : ℕ) (a : Fin 3 → ℕ) :
    finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
        LinearMap.ker (op (tripleProduct (pencilSpins S a₅ a) 0 1 2 + tripleProduct (pencilSpins S a₅ a) 0 3 4) -
          (((0 : ℝ) : ℂ)) • LinearMap.id)) + (gridMatrix 1 1 S (a 0) (a 1) (a 2) a₅).rank =
      (gridSite S (a 0) (a 1) (a 2) a₅).card := nullity_grid (pencilSpins S a₅ a)

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- The rank of `U_z` on the weight space. -/
lemma rank_uT (hbc : (a 0 + a 1) % 2 = 0) :
    finrank ℂ ↥((V a M).map (op (uT a 2))) = (rayMatrix (a 0) (a 1) (a 2) M).rank ∧
      finrank ℂ ↥(V a M) = (raySite (a 0) (a 1) (a 2) M).card := by
  obtain ⟨Em, e1, e2, e3, e4⟩ := exists_ray_matrix a M hbc
  have hz : gT a 2 = totZ a := rfl
  obtain ⟨r1, r2⟩ := rank_of_iso (P := V a M) e1
    (fun w => mem_V.2 (by
      rw [hz]
      refine congrArg (WithLp.toLp 2) (?_ : totZ a *ᵥ (Em *ᵥ w) = _)
      rw [mulVec_mulVec, e2, smul_mulVec]; rfl))
    (fun φ hφ => e3 _ (congrArg WithLp.ofLp (mem_V.1 hφ))) e4
  rw [rank_ofReal] at r1
  refine ⟨?_, by rw [r2, Fintype.card_coe]⟩
  rw [← r1]
  have : uz a = uT a 2 := rfl
  rw [this, map_smul, Submodule.map_smul (op (uT a 2)) (V a M) (2 : ℂ) two_ne_zero]

lemma PB_eq_V {Γ : ℤ} (h : ((a 0 + a 1 + a 2 : ℕ) : ℤ) ≤ Γ) : PB a M Γ = V a M := by
  refine le_antisymm PB_le ?_
  rw [← iSup_W]
  refine iSup_le fun γ => ?_
  by_cases hγ : (γ : ℤ) ≤ Γ
  · exact W_le_PB hγ
  · rw [W_large (by omega)]; exact bot_le

/-- At the physical parameters of large spins the ranks agree. -/
lemma rank_physical (hbc : (a 0 + a 1) % 2 = 0) (hpar : (a 2 + a 0 + a 1 + M) % 2 = 0) {S a₅ : ℕ}
    (h5 : (a₅ : ℤ) = S - M) (h1 : (a 2 + a 0 + a 1 : ℤ) ≤ 2 * S - M) (h2 : a 2 ≤ a₅) :
    finrank ℂ ↥((V a M).map (op (lM a (hParam' S M)))) = finrank ℂ ↥((V a M).map (op (uT a 2))) := by
  have e1 := finrank_pencil_blocks (a := a) h5 0
  rw [PB_eq_V (by push_cast; linarith)] at e1
  have e0 : (-2 * ((0 : ℝ) : ℂ)) = 0 := by simp
  rw [e0, zero_smul, sub_zero] at e1
  have e2 := nullity_T S a₅ a
  rw [← e1] at e2
  have e3 := finrank_map_ker (op (lM a (hParam' S M))) (V a M)
  obtain ⟨e4, e5⟩ := rank_uT (M := M) hbc
  have e6 := finite_nullity (a 0) (a 1) (a 2) M hbc hpar h5 h1 h2
  have e7 : (gridMatrix 1 1 S (a 0) (a 1) (a 2) a₅).rank +
      finrank ℝ (LinearMap.ker (toLin' (gridMatrix 1 1 S (a 0) (a 1) (a 2) a₅))) =
      (gridSite S (a 0) (a 1) (a 2) a₅).card := by
    have h := (toLin' (gridMatrix 1 1 S (a 0) (a 1) (a 2) a₅)).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h
  have e8 : (rayMatrix (a 0) (a 1) (a 2) M).rank +
      finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) =
      (raySite (a 0) (a 1) (a 2) M).card := by
    have h := (toLin' (rayMatrix (a 0) (a 1) (a 2) M)).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h
  have e11 : (raySite (a 0) (a 1) (a 2) M).card = (gridSite S (a 0) (a 1) (a 2) a₅).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (shiftEquiv hbc hpar h5 h1 h2)
  rw [e6] at e7
  rw [e4]
  have e12 : finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a (hParam' S M)))) =
      finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) := Nat.add_right_cancel (e2.trans (e7.symm.trans (Nat.add_comm _ _)))
  rw [e12, e5] at e3
  exact Nat.add_right_cancel (e3.trans e8.symm)

lemma V_eq_bot_of_parity (h : (a 2 + a 0 + a 1 + M) % 2 ≠ 0) : V a M = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_V, card_eq_zero, eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := mem_sSite.1 hp
  rw [mem_pairSite] at h1
  omega

/-- **Theorem A.1**, the bound. -/
theorem rank_upper (hbc : (a 0 + a 1) % 2 = 0) (H : ℂ) :
    finrank ℂ ↥((V a M).map (op (lM a H))) ≤ finrank ℂ ↥((V a M).map (op (uT a 2))) := by
  by_cases hpar : (a 2 + a 0 + a 1 + M) % 2 = 0
  swap
  · rw [V_eq_bot_of_parity hpar, Submodule.map_bot, Submodule.map_bot]
  have e : ∀ H, op (lM a H) = op (nM a) + H • op (uT a 2) := by
    intro H; rw [lM, map_add, map_smul, add_comm]
  let K : ℕ := (a 2 + a 0 + a 1) + M.natAbs
  let s : Set ℂ := Set.range fun n : ℕ => hParam' (K + n) M
  have hs : s.Infinite := by
    refine Set.infinite_range_of_injective fun n n' h => ?_
    unfold hParam' at h
    push_cast at h
    have : (n : ℂ) = n' := by linear_combination h
    exact_mod_cast this
  rw [e]
  refine finrank_line_le (V a M) _ _ hs ?_ H
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [← e]
  obtain ⟨a₅, h5⟩ : ∃ a₅ : ℕ, (a₅ : ℤ) = (K + n : ℕ) - M := ⟨((K + n : ℕ) - M).toNat, by omega⟩
  exact (rank_physical hbc hpar h5 (by omega) (by omega)).le

end PForm

end ThreeSpin
