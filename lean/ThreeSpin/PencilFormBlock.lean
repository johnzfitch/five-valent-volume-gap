/-
Helpers for `ThreeSpin.PencilForm`: the splitting of a weight space of three spins into the blocks of the
total spin (`exists_block_sum`), the scalar of the second matrix of the pencil on a block, and the
operators on the blocks.
-/
import ThreeSpin.PencilFormAlg
import VolumeGap.SpinHalf

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable (a : Fin 3 → ℕ)

/-- `G²`. -/
noncomputable abbrev sq : Matrix (SpinIndex a) (SpinIndex a) ℂ := dot (gT a) (gT a)

/-- The vectors of weight `M / 2`. -/
noncomputable def V (M : ℤ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  LinearMap.ker (op (gT a 2) - ((M : ℂ) / 2) • LinearMap.id)

/-- The block of the total spin `γ / 2`. -/
noncomputable def W (M : ℤ) (γ : ℕ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  V a M ⊓ LinearMap.ker (op (sq a) - (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • LinearMap.id)

variable {a} {M : ℤ}

abbrev E (a : Fin 3 → ℕ) := EuclideanSpace ℂ (SpinIndex a)

lemma mem_V {v : E a} : v ∈ V a M ↔ op (gT a 2) v = ((M : ℂ) / 2) • v := by
  rw [V, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

lemma mem_W {γ : ℕ} {v : E a} : v ∈ W a M γ ↔ v ∈ V a M ∧
    op (sq a) v = (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v := by
  rw [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

/-- An operator that commutes with `G_z` preserves the weight. -/
lemma V_stable {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : gT a 2 * X = X * gT a 2) {v : E a}
    (hv : v ∈ V a M) : op X v ∈ V a M := by
  rw [mem_V] at hv ⊢
  rw [← op_mul, h, op_mul, hv, map_smul]

lemma U_comm : gT a 2 * uT a 2 = uT a 2 * gT a 2 := (uT_isVec a 2).1

lemma U_mem {v : E a} (hv : v ∈ V a M) : op (uT a 2) v ∈ V a M := V_stable U_comm hv
lemma sq_mem {v : E a} (hv : v ∈ V a M) : op (sq a) v ∈ V a M := V_stable (gsq_comm a 2) hv
lemma K_mem {v : E a} (hv : v ∈ V a M) : op (tripleProduct a 0 1 2) v ∈ V a M :=
  V_stable (triple_comm a 2) hv

lemma sq_herm : (sq a)ᴴ = sq a := by
  rw [sq, dot, conjTranspose_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_mul, ((gT_isRep a).herm k).eq]

lemma K_herm : (tripleProduct a 0 1 2)ᴴ = tripleProduct a 0 1 2 :=
  tripleProduct_isHermitian a (by decide) (by decide) (by decide)

/-- The weights of the standard basis. -/
lemma gz_apply (v : E a) (p : SpinIndex a) : (op (gT a 2) v) p =
    (((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 - ((∑ I, (p I : ℕ) : ℕ) : ℂ)) * v p := by
  have e : gT a 2 = diagonal fun p : SpinIndex a =>
      (((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 - ((∑ I, (p I : ℕ) : ℕ) : ℂ)) := by
    ext p q
    rw [gT, Matrix.sum_apply, diagonal_apply]
    by_cases h : p = q
    · subst h
      rw [ite_eq_left rfl]
      simp only [spinOn, spinMat_two, diagonal_apply_eq, spinWeight, implies_true, ite_true,
        Fin.sum_univ_three]
      push_cast; ring
    · rw [ite_eq_right h]
      refine sum_eq_zero fun I _ => ?_
      unfold spinOn
      split_ifs with h1
      · rw [spinMat_two, diagonal_apply_ne]
        intro h2
        exact h (funext fun L => by
          by_cases hL : L = I
          · subst hL; exact h2
          · exact h1 L hL)
      · rfl
  rw [e]
  exact mulVec_diagonal _ _ _

lemma wt_of_ne {v : E a} (hv : v ∈ V a M) {p : SpinIndex a} (hp : v p ≠ 0) :
    ((a 0 + a 1 + a 2 : ℕ) : ℤ) - 2 * ((∑ I, (p I : ℕ) : ℕ) : ℤ) = M := by
  have h := congrArg (fun x : E a => x p) (mem_V.1 hv)
  dsimp only at h
  rw [gz_apply, PiLp.smul_apply, smul_eq_mul] at h
  have h1 := mul_right_cancel₀ hp h
  have : ((a 0 + a 1 + a 2 : ℕ) : ℂ) - 2 * ((∑ I, (p I : ℕ) : ℕ) : ℂ) = M := by linear_combination 2 * h1
  exact_mod_cast this

lemma exists_ne {v : E a} (hv : v ≠ 0) : ∃ p, v p ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (by ext p; exact h p)

/-- The Casimir operator through the ladder. -/
lemma sq_ladder (v : E a) : op (sq a) v = op (jMinus (gT a)) (op (jPlus (gT a)) v) +
    op (gT a 2) (op (gT a 2) v) + op (gT a 2) v := by
  have e : sq a = jMinus (gT a) * jPlus (gT a) + gT a 2 * gT a 2 + gT a 2 := by
    have h1 := (gT_isRep a).ang.r10
    rw [sq, dot_eq]
    simp only [jMinus, jPlus, mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, h1]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  rw [e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, op_mul, op_mul]

/-- The eigenvalues of `G²` on a weight space are `g (g + 1)`. -/
lemma eigen_sq {v : E a} (hv : v ∈ V a M) (h0 : v ≠ 0) {κ : ℂ} (hκ : op (sq a) v = κ • v) :
    ∃ γ : ℕ, γ ≤ a 0 + a 1 + a 2 ∧ (∃ r : ℕ, (γ : ℤ) = M + 2 * r) ∧ v ∈ W a M γ := by
  classical
  have hs := sl2_of_isAng (gT_isRep a).ang
  have hadj := op_adj' (jPlus_star (gT_isRep a).herm)
  set P : Module.End ℂ (E a) := op (jPlus (gT a)) with hP
  have hnil : (P ^ (a 0 + a 1 + a 2 + 1)) v = 0 := by
    rw [hP, ← op_pow, gPlus_nil, map_zero, LinearMap.zero_apply]
  have hex : ∃ n, (P ^ n) v = 0 := ⟨_, hnil⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 => h0 (by
    have := Nat.find_spec hex; rw [h1] at this; simpa using this)
  have hr1 : P ((P ^ r) v) = 0 := by rw [← psucc, ← hr]; exact Nat.find_spec hex
  have hr0 : (P ^ r) v ≠ 0 := Nat.find_min hex (by omega)
  have hw := hs.weight_up (mem_V.1 hv) r
  have hw' : op (gT a 2) ((P ^ r) v) = (((M : ℝ) / 2 + r : ℝ) : ℂ) • (P ^ r) v := by
    rw [hw]; push_cast; rfl
  have hpos := hs.weight_nonneg hadj hw' hr1 hr0
  have hpos' : 0 ≤ M + 2 * r := by
    have : (0 : ℝ) ≤ M + 2 * r := by linarith
    exact_mod_cast this
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, (γ : ℤ) = M + 2 * r := ⟨(M + 2 * r).toNat, by omega⟩
  have hγ' : (γ : ℂ) = M + 2 * r := by exact_mod_cast hγ
  have hcomm : ∀ k, op (sq a) ((P ^ k) v) = κ • (P ^ k) v := by
    intro k
    induction k with
    | zero => simpa using hκ
    | succ k ih =>
      have e : sq a * jPlus (gT a) = jPlus (gT a) * sq a := by
        rw [jPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← gsq_comm, ← gsq_comm]
      rw [psucc, hP, ← op_mul, e, op_mul, ← hP, ih, map_smul]
  have hκ2 : κ = ((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1) := by
    have h1 := hcomm r
    rw [sq_ladder, ← hP, hr1, map_zero, zero_add, hw, map_smul, hw, smul_smul, ← add_smul] at h1
    rw [← smul_left_injective ℂ hr0 h1, hγ']; ring
  refine ⟨γ, ?_, ⟨r, hγ⟩, mem_W.2 ⟨hv, by rw [hκ, hκ2]⟩⟩
  obtain ⟨p, hp⟩ := exists_ne hr0
  have h2 : (P ^ r) v ∈ V a γ := mem_V.2 (by
    rw [hw, hγ]; push_cast; congr 1; ring)
  have := wt_of_ne h2 hp
  omega

/-- The blocks span the weight space. -/
lemma iSup_W : ⨆ γ, W a M γ = V a M := by
  refine le_antisymm (iSup_le fun γ => inf_le_left) ?_
  set S := ⨆ γ, W a M γ with hS
  by_contra hne
  have hdec : ∃ z ∈ V a M ⊓ Sᗮ, z ≠ 0 := by
    obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 hne
    obtain ⟨y, hy, z, hz, rfl⟩ := S.exists_add_mem_mem_orthogonal v
    have hyV : y ∈ V a M := (iSup_le fun γ => inf_le_left : S ≤ V a M) hy
    refine ⟨z, ⟨by simpa using (V a M).sub_mem hv hyV, hz⟩, fun h => hvS ?_⟩
    rw [h, add_zero]; exact hy
  have hmap : ∀ z ∈ V a M ⊓ Sᗮ, op (sq a) z ∈ V a M ⊓ Sᗮ := by
    rintro z ⟨h1, h2⟩
    refine ⟨sq_mem h1, (Submodule.mem_orthogonal _ _).2 fun u hu => ?_⟩
    rw [← op_adj' sq_herm]
    refine (Submodule.mem_orthogonal _ _).1 h2 _ ?_
    refine Submodule.iSup_induction _ (motive := fun u => op (sq a) u ∈ S) hu (fun γ x hx => ?_) ?_ ?_
    · rw [(mem_W.1 hx).2]
      exact S.smul_mem _ (Submodule.mem_iSup_of_mem γ hx)
    · rw [map_zero]; exact S.zero_mem
    · intro x y hx hy; rw [map_add]; exact S.add_mem hx hy
  obtain ⟨z, hz, hz0⟩ := hdec
  have : Nontrivial ↥(V a M ⊓ Sᗮ) := ⟨⟨⟨z, hz⟩, 0, fun h => hz0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨κ, hκ⟩ := Module.End.exists_eigenvalue ((op (sq a)).restrict hmap)
  obtain ⟨x, hx⟩ := hκ.exists_hasEigenvector
  have h1 : op (sq a) x.1 = κ • x.1 := congrArg Subtype.val hx.apply_eq_smul
  have h2 : x.1 ≠ 0 := fun h => hx.2 (Subtype.ext h)
  obtain ⟨γ, -, -, hγ⟩ := eigen_sq x.2.1 h2 h1
  have h3 := (Submodule.mem_orthogonal _ _).1 x.2.2 _ (Submodule.mem_iSup_of_mem γ hγ)
  exact h2 (inner_self_eq_zero.1 h3)

lemma cas_inj {γ γ' : ℕ} (h : ((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1) = ((γ' : ℂ) / 2) * ((γ' : ℂ) / 2 + 1)) :
    γ = γ' := by
  have h1 : ((γ : ℂ) - γ') * (γ + γ' + 2) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact_mod_cast sub_eq_zero.1 h2
  · have : ((γ + γ' + 2 : ℕ) : ℂ) = 0 := by push_cast; exact h2
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)

lemma W_orth {γ γ' : ℕ} (h : γ ≠ γ') {v w : E a} (hv : v ∈ W a M γ) (hw : w ∈ W a M γ') :
    inner ℂ v w = 0 := by
  have h1 := op_adj' (sq_herm (a := a)) v w
  rw [(mem_W.1 hv).2, (mem_W.1 hw).2, inner_smul_left, inner_smul_right] at h1
  have e : (starRingEnd ℂ) (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) = ((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1) := by
    have : ((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1) = (((γ : ℝ) / 2 * ((γ : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.conj_ofReal]
  rw [e, ← sub_eq_zero, ← sub_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left fun h2 => h (cas_inj (sub_eq_zero.1 h2))

lemma W_large {γ : ℕ} (h : a 0 + a 1 + a 2 < γ) : W a M γ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  by_contra h0
  obtain ⟨γ', h1, -, h2⟩ := eigen_sq (mem_W.1 hv).1 h0 (mem_W.1 hv).2
  have h3 : γ = γ' := by
    by_contra hne
    exact h0 (inner_self_eq_zero.1 (W_orth hne hv h2))
  omega

/-- A block that occurs has the parity of `M`. -/
lemma W_parity {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) (h0 : v ≠ 0) : ∃ r : ℕ, (γ : ℤ) = M + 2 * r := by
  obtain ⟨γ', -, h1, h2⟩ := eigen_sq (mem_W.1 hv).1 h0 (mem_W.1 hv).2
  have h3 : γ = γ' := by
    by_contra hne
    exact h0 (inner_self_eq_zero.1 (W_orth hne hv h2))
  rwa [h3]

/-! ### The projections onto the blocks -/

variable (a M) in
/-- The orthogonal projection onto a block. -/
noncomputable def pr (γ : ℕ) : Module.End ℂ (E a) := ((W a M γ).starProjection : E a →L[ℂ] E a)

lemma pr_mem (γ : ℕ) (v : E a) : pr a M γ v ∈ W a M γ := Submodule.starProjection_apply_mem _ _

lemma pr_self {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) : pr a M γ v = v :=
  Submodule.starProjection_eq_self_iff.2 hv

lemma pr_symm (γ : ℕ) (v w : E a) : inner ℂ (pr a M γ v) w = inner ℂ v (pr a M γ w) :=
  Submodule.inner_starProjection_left_eq_right _ _ _

lemma pr_other {γ γ' : ℕ} (h : γ ≠ γ') {v : E a} (hv : v ∈ W a M γ') : pr a M γ v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), pr_symm, pr_self (pr_mem _ _)]
  exact W_orth h.symm hv (pr_mem _ _)

lemma inner_pr {γ : ℕ} {w : E a} (hw : w ∈ W a M γ) (v : E a) : inner ℂ w (pr a M γ v) = inner ℂ w v := by
  rw [← pr_symm, pr_self hw]

/-- The projections add up to the identity of the weight space. -/
lemma sum_pr {v : E a} (hv : v ∈ V a M) : ∑ γ ∈ range (a 0 + a 1 + a 2 + 1), pr a M γ v = v := by
  rw [← iSup_W] at hv
  refine Submodule.iSup_induction _
    (motive := fun v => ∑ γ ∈ range (a 0 + a 1 + a 2 + 1), pr a M γ v = v) hv (fun γ x hx => ?_) ?_ ?_
  · by_cases h : γ ∈ range (a 0 + a 1 + a 2 + 1)
    · rw [sum_eq_single_of_mem γ h fun γ' _ h' => pr_other h' hx, pr_self hx]
    · have h0 : x = 0 := by
        rw [W_large (by simpa using h)] at hx; simpa using hx
      simp [h0]
  · simp
  · intro x y hx hy
    simp only [map_add, sum_add_distrib, hx, hy]

/-- An operator on a weight space that commutes with `G²` preserves the blocks. -/
lemma K_block {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) : op (tripleProduct a 0 1 2) v ∈ W a M γ := by
  obtain ⟨h1, h2⟩ := mem_W.1 hv
  refine mem_W.2 ⟨K_mem h1, ?_⟩
  rw [← op_mul, triple_gsq, op_mul, h2, map_smul]

/-- **The selection rule**: `U_z` changes the total spin by at most one. -/
lemma U_select {γ γ' : ℕ} {v w : E a} (hv : v ∈ W a M γ) (hw : w ∈ W a M γ') (h0 : γ ≠ γ')
    (h1 : γ ≠ γ' + 2) (h2 : γ' ≠ γ + 2) : inner ℂ w (op (uT a 2) v) = 0 := by
  obtain ⟨v1, v2⟩ := mem_W.1 hv
  obtain ⟨w1, w2⟩ := mem_W.1 hw
  have e := congrArg (fun X => inner ℂ w (op X v)) (double_three a)
  set κ : ℂ := ((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1) with hκ
  set κ' : ℂ := ((γ' : ℂ) / 2) * ((γ' : ℂ) / 2 + 1) with hκ'
  have cl : ∀ x : E a, inner ℂ w (op (sq a) x) = κ' * inner ℂ w x := by
    intro x
    rw [← op_adj' sq_herm, w2, inner_smul_left]
    congr 1
    have : κ' = (((γ' : ℝ) / 2 * ((γ' : ℝ) / 2 + 1) : ℝ) : ℂ) := by rw [hκ']; push_cast; ring
    rw [this, Complex.conj_ofReal]
  have h3 : inner ℂ w (op (gT a 2 * tripleProduct a 0 1 2) v) = 0 := by
    rw [op_mul, mem_V.1 (K_mem v1), inner_smul_right, W_orth h0.symm hw (K_block hv), mul_zero]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    inner_sub_right, inner_add_right, inner_smul_right, mul_sub, sub_mul] at e
  rw [h3] at e
  simp only [op_mul, v2, map_smul, inner_smul_right, cl] at e
  set t := inner ℂ w (op (uT a 2) v)
  have e' : ((κ' - κ) ^ 2 - 2 * (κ' + κ)) * t = 0 := by linear_combination e
  refine (mul_eq_zero.1 e').resolve_left fun h => ?_
  have h5 : (((γ' : ℂ) - γ) ^ 2 - 4) * (((γ' : ℂ) + γ + 2) ^ 2 - 4) = 0 := by
    rw [hκ, hκ'] at h; linear_combination 16 * h
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have h7 : ((γ' : ℤ) - γ) ^ 2 - 4 = 0 := by exact_mod_cast h6
    have h8 : ((γ' : ℤ) - γ - 2) * ((γ' : ℤ) - γ + 2) = 0 := by linear_combination h7
    rcases mul_eq_zero.1 h8 with h9 | h9 <;> omega
  · have h7 : ((γ' : ℤ) + γ + 2) ^ 2 - 4 = 0 := by exact_mod_cast h6
    have h8 : ((γ' : ℤ) + γ) * ((γ' : ℤ) + γ + 4) = 0 := by linear_combination h7
    rcases mul_eq_zero.1 h8 with h9 | h9 <;> omega

end PForm

end ThreeSpin
