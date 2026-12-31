/-
Helpers for `ThreeSpin.Intercept`: the rank of `ℒ(H)` for every order of the three spins, and the vanishing of
the compression of `K` to `ker U_z`.
-/
import ThreeSpin.InterceptDefs

namespace ThreeSpin

open Matrix Finset Module VolumeGap VolumeGap.PencilAux Filter Topology

namespace Icpt

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- Two of three integers have the same parity. -/
lemma exists_perm_parity (a : Fin 3 → ℕ) : ∃ σ : Equiv.Perm (Fin 3), ((a ∘ σ) 0 + (a ∘ σ) 1) % 2 = 0 := by
  by_cases h1 : (a 0 + a 1) % 2 = 0
  · exact ⟨1, h1⟩
  by_cases h2 : (a 0 + a 2) % 2 = 0
  · exact ⟨Equiv.swap 1 2, h2⟩
  · refine ⟨Equiv.swap 0 2, ?_⟩
    change (a 2 + a 1) % 2 = 0
    omega

/-- `rank ℒ(H) ≤ rank U_z` in every order. -/
lemma rank_le_any (a : Fin 3 → ℕ) (M : ℤ) (H : ℂ) :
    finrank ℂ ↥((PForm.V a M).map (op (PForm.lM a H))) ≤ finrank ℂ ↥((PForm.V a M).map (op (uT a 2))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_parity a
  have h := PForm.same_perm σ a M
  rw [← h.1 H, ← h.2]
  exact PForm.rank_upper hσ H

/-- `rank ℒ(H) = rank U_z` in every order, away from the lattice. -/
lemma rank_eq_any (ha : ∀ i, 1 ≤ a i) (H : ℂ)
    (hH : ¬∃ k : ℕ, k ≤ a 0 + a 1 + a 2 ∧ H = -((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 + k) :
    finrank ℂ ↥((PForm.V a M).map (op (PForm.lM a H))) = finrank ℂ ↥((PForm.V a M).map (op (uT a 2))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_parity a
  have h := PForm.same_perm σ a M
  have hs : (a ∘ σ) 0 + (a ∘ σ) 1 + (a ∘ σ) 2 = a 0 + a 1 + a 2 := by
    have := Equiv.sum_comp σ a
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
    exact this
  have h1 := (rank_away (a := a ∘ σ) (M := M) (fun i => ha _) hσ H).2 (by rw [hs]; exact hH)
  rw [lMatrix_eq, uTot_eq] at h1
  rw [← h.1 H, ← h.2]
  exact h1

/-- `N` maps `ker U_z` into the range of `U_z`, on every weight space. -/
lemma nM_range {v : PForm.E a} (hv : v ∈ PForm.V a M) (h0 : op (uT a 2) v = 0) :
    op (PForm.nM a) v ∈ (PForm.V a M).map (op (uT a 2)) := by
  set R := (PForm.V a M).map (op (uT a 2)) with hR
  by_contra hcon
  set b := finBasis ℂ R with hb
  have hpre : ∀ i, ∃ e ∈ PForm.V a M, op (uT a 2) e = (b i : PForm.E a) := fun i => (b i).2
  choose e he1 he2 using hpre
  have hli : LinearIndependent ℂ (Fin.cons (op (PForm.nM a) v) fun i => (b i : PForm.E a) :
      Fin (finrank ℂ R + 1) → PForm.E a) := by
    rw [linearIndependent_finCons]
    refine ⟨b.linearIndependent.map' R.subtype R.ker_subtype, fun h => hcon ?_⟩
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨i, rfl⟩; exact (b i).2
  let F : ℂ → Fin (finrank ℂ R + 1) → PForm.E a := fun t =>
    Fin.cons (op (PForm.nM a) v) fun i => (b i : PForm.E a) + t • op (PForm.nM a) (e i)
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · change Continuous fun t : ℂ => (b j : PForm.E a) + t • op (PForm.nM a) (e j)
      fun_prop
  have hF0 : F 0 = Fin.cons (op (PForm.nM a) v) fun i => (b i : PForm.E a) := by
    simp only [F, zero_smul, add_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), LinearIndependent ℂ (F t) := by
    have h1 := LinearIndependent.eventually hli
    rw [← hF0] at h1
    exact hF.continuousAt.eventually h1
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (F t) ∧ t ∈ ({0}ᶜ : Set ℂ)).exists
  have ht0' : t ≠ 0 := ht0
  have hmem : ∀ i, F t i ∈ (PForm.V a M).map (op (PForm.lM a t⁻¹)) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨v, hv, ?_⟩
      change op (PForm.lM a t⁻¹) v = op (PForm.nM a) v
      rw [PForm.lM, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, smul_zero, zero_add]
    · refine ⟨t • e j, Submodule.smul_mem _ _ (he1 j), ?_⟩
      change op (PForm.lM a t⁻¹) (t • e j) = (b j : PForm.E a) + t • op (PForm.nM a) (e j)
      rw [map_smul, PForm.lM, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, he2, smul_add, smul_smul,
        mul_inv_cancel₀ ht0', one_smul]
  have h1 : finrank ℂ R + 1 ≤ finrank ℂ ↥((PForm.V a M).map (op (PForm.lM a t⁻¹))) := by
    have h2 := finrank_span_eq_card ht
    rw [Fintype.card_fin] at h2
    rw [← h2]
    exact Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i))
  have h2 := rank_le_any a M t⁻¹
  rw [← hR] at h2
  omega

/-- On one weight space. -/
lemma compression_weight {v w : PForm.E a} (hv : v ∈ PForm.V a M)
    (hv0 : op (uT a 2) v = 0) (hw0 : op (uT a 2) w = 0) : inner ℂ w (op (tripleProduct a 0 1 2) v) = 0 := by
  obtain ⟨z, -, hz⟩ := nM_range hv hv0
  have h1 : inner ℂ w (op (PForm.nM a) v) = 0 := by
    rw [← hz, ← PForm.U_symm, hw0, inner_zero_left]
  have h2 : op (PForm.nM a) v = op (tripleProduct a 0 1 2) v + (1 / 2 : ℂ) • op (uT a 2) (op (PForm.sq a) v) := by
    simp only [PForm.nM, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, op_mul, hv0, map_zero]
    module
  rw [h2, inner_add_right, inner_smul_right, ← PForm.U_symm, hw0, inner_zero_left, mul_zero, add_zero] at h1
  exact h1

/-! ### All weights together -/

/-- Twice the weight of a state. -/
def wtOf (a : Fin 3 → ℕ) (p : SpinIndex a) : ℤ := (a 0 + a 1 + a 2 : ℕ) - 2 * ((∑ I, (p I : ℕ) : ℕ) : ℤ)

lemma gz_diag (v : PForm.E a) (p : SpinIndex a) : (op (gT a 2) v) p = ((wtOf a p : ℂ) / 2) * v p := by
  rw [PForm.gz_apply, wtOf]; push_cast; ring

/-- The part of the weight `M/2`. -/
noncomputable def wtPart (M : ℤ) (v : PForm.E a) : PForm.E a := WithLp.toLp 2 fun p => if wtOf a p = M then v p else 0

lemma wtPart_mem (M : ℤ) (v : PForm.E a) : wtPart M v ∈ PForm.V a M := by
  rw [PForm.mem_V]
  ext p
  rw [gz_diag]
  change _ = ((M : ℂ) / 2) * wtPart M v p
  change ((wtOf a p : ℂ) / 2) * (if wtOf a p = M then v p else 0) = ((M : ℂ) / 2) * (if wtOf a p = M then v p else 0)
  split_ifs with h
  · rw [h]
  · simp

lemma wt_link {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : gT a 2 * X = X * gT a 2) {p q : SpinIndex a}
    (hX : X p q ≠ 0) : wtOf a p = wtOf a q := by
  have h1 := congrArg (fun Y => op Y (EuclideanSpace.single q 1) p) h
  simp only [op_mul] at h1
  have e1 : op (gT a 2) (EuclideanSpace.single q (1 : ℂ)) = ((wtOf a q : ℂ) / 2) • EuclideanSpace.single q (1 : ℂ) := by
    ext r
    rw [gz_diag]
    change _ = ((wtOf a q : ℂ) / 2) * (EuclideanSpace.single q (1 : ℂ) : PForm.E a) r
    by_cases hr : r = q
    · rw [hr]
    · simp [hr]
  have e2 : (op X (EuclideanSpace.single q (1 : ℂ))) p = X p q := by
    simp
  rw [gz_diag, e1, map_smul] at h1
  change _ = ((wtOf a q : ℂ) / 2) * (op X (EuclideanSpace.single q (1 : ℂ))) p at h1
  rw [e2] at h1
  have h2 := mul_right_cancel₀ hX h1
  have h3 : (wtOf a p : ℂ) = wtOf a q := by linear_combination 2 * h2
  exact_mod_cast h3

lemma wtPart_op {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : gT a 2 * X = X * gT a 2) (M : ℤ) (v : PForm.E a) :
    op X (wtPart M v) = wtPart M (op X v) := by
  ext p
  change ∑ q, X p q * (if wtOf a q = M then v q else 0) = if wtOf a p = M then ∑ q, X p q * v q else 0
  by_cases hp : wtOf a p = M
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun q _ => ?_
    by_cases hX : X p q = 0
    · rw [hX, zero_mul, zero_mul]
    · rw [ite_eq_left ((wt_link h hX).symm.trans hp)]
  · rw [ite_eq_right hp]
    refine sum_eq_zero fun q _ => ?_
    by_cases hX : X p q = 0
    · rw [hX, zero_mul]
    · rw [ite_eq_right fun hq => hp ((wt_link h hX).trans hq), mul_zero]

lemma sum_wtPart (v : PForm.E a) : ∃ s : Finset ℤ, ∑ M ∈ s, wtPart M v = v := by
  refine ⟨univ.image (wtOf a), ?_⟩
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ M ∈ univ.image (wtOf a), (if wtOf a p = M then v p else 0) = v p
  rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ p))]

lemma V_orth {M M' : ℤ} (h : M ≠ M') {v w : PForm.E a} (hv : v ∈ PForm.V a M) (hw : w ∈ PForm.V a M') :
    inner ℂ w v = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun p _ => ?_
  by_cases h1 : v p = 0
  · rw [h1, inner_zero_right]
  by_cases h2 : w p = 0
  · rw [h2, inner_zero_left]
  exact absurd ((PForm.wt_of_ne hv h1).symm.trans (PForm.wt_of_ne hw h2)) h

/-- The compression of `K` to the whole kernel of `U_z` vanishes. -/
theorem compression_zero {v w : PForm.E a} (hv : op (uT a 2) v = 0) (hw : op (uT a 2) w = 0) :
    inner ℂ w (op (tripleProduct a 0 1 2) v) = 0 := by
  obtain ⟨s, hs⟩ := sum_wtPart v
  obtain ⟨s', hs'⟩ := sum_wtPart w
  rw [← hs, ← hs', map_sum, sum_inner]
  refine sum_eq_zero fun M' _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun M _ => ?_
  have z : ∀ (M : ℤ) {v : PForm.E a}, op (uT a 2) v = 0 → op (uT a 2) (wtPart M v) = 0 := fun M v h => by
    rw [wtPart_op PForm.U_comm, h]
    ext p; change (if _ then (0 : ℂ) else 0) = 0; simp
  by_cases h : M = M'
  · subst h
    exact compression_weight (wtPart_mem _ _) (z _ hv) (z _ hw)
  · exact V_orth h (PForm.K_mem (wtPart_mem _ _)) (wtPart_mem _ _)

end Icpt

end ThreeSpin
