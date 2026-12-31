/-
The recoupling basis of Appendix H (the basis `𝔅₂`) on the space of the six-valent vertex with the spins
`2j = (1, 1, n, n, n+1, n+1)`: an orthonormal basis of the invariant space, numbered by the row `ρ`
(`true` is `c₊`), the block `i ≤ n` and the side `s` (`false` is `L`, `true` is `R`), of joint eigenvectors of
`(J₁ + J₃)²`, `(J₄ + J₅)²` and `(J₂ + J₄ + J₅)²`.
-/
import VolumeGap.SixSpace

namespace VolumeGap

open Matrix Finset
open scoped Kronecker

/-- The doubled spins `(1, 1, n, n, n + 1, n + 1)` (a copy of `sixSpins`). -/
def sixSp (n : ℕ) : Fin 6 → ℕ := ![1, 1, n, n, n + 1, n + 1]

section Transfer

variable (a : Fin 6 → ℕ)

/-- The states of the vertex as an iterated product. -/
def sixEquiv : SpinIndex a ≃ SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) where
  toFun p := (((p 0, p 2), (p 1, (p 3, p 4))), p 5)
  invFun q := fun I => match I with
    | 0 => q.1.1.1
    | 1 => q.1.2.1
    | 2 => q.1.1.2
    | 3 => q.1.2.2.1
    | 4 => q.1.2.2.2
    | 5 => q.2
  left_inv p := by funext I; fin_cases I <;> rfl
  right_inv q := rfl

lemma six_on0 (k : Fin 3) : spinOn a 0 k =
    ((((spinMat (a 0) k ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1 : Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix
      (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, Fin.forall_fin_succ]
  by_cases h1 : p 1 = q 1 <;> by_cases h2 : p 2 = q 2 <;> by_cases h3 : p 3 = q 3 <;>
    by_cases h4 : p 4 = q 4 <;> by_cases h5 : p 5 = q 5 <;> simp [h1, h2, h3, h4, h5]

lemma six_on1 (k : Fin 3) : spinOn a 1 k =
    (((1 ⊗ₖ (spinMat (a 1) k ⊗ₖ 1)) ⊗ₖ 1 : Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix
      (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, Fin.forall_fin_succ]
  by_cases h1 : p 0 = q 0 <;> by_cases h2 : p 2 = q 2 <;> by_cases h3 : p 3 = q 3 <;>
    by_cases h4 : p 4 = q 4 <;> by_cases h5 : p 5 = q 5 <;> simp [h1, h2, h3, h4, h5]

lemma six_on2 (k : Fin 3) : spinOn a 2 k =
    ((((1 ⊗ₖ spinMat (a 2) k) ⊗ₖ 1) ⊗ₖ 1 : Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix
      (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, Fin.forall_fin_succ]
  by_cases h1 : p 0 = q 0 <;> by_cases h2 : p 1 = q 1 <;> by_cases h3 : p 3 = q 3 <;>
    by_cases h4 : p 4 = q 4 <;> by_cases h5 : p 5 = q 5 <;> simp [h1, h2, h3, h4, h5]

lemma six_on3 (k : Fin 3) : spinOn a 3 k =
    (((1 ⊗ₖ (1 ⊗ₖ (spinMat (a 3) k ⊗ₖ 1))) ⊗ₖ 1 :
      Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, Fin.forall_fin_succ]
  by_cases h1 : p 0 = q 0 <;> by_cases h2 : p 1 = q 1 <;> by_cases h3 : p 2 = q 2 <;>
    by_cases h4 : p 4 = q 4 <;> by_cases h5 : p 5 = q 5 <;> simp [h1, h2, h3, h4, h5]

lemma six_on4 (k : Fin 3) : spinOn a 4 k =
    (((1 ⊗ₖ (1 ⊗ₖ (1 ⊗ₖ spinMat (a 4) k))) ⊗ₖ 1 :
      Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, mul_ite, mul_one, mul_zero, Fin.forall_fin_succ]
  by_cases h1 : p 0 = q 0 <;> by_cases h2 : p 1 = q 1 <;> by_cases h3 : p 2 = q 2 <;>
    by_cases h4 : p 3 = q 3 <;> by_cases h5 : p 5 = q 5 <;> simp [h1, h2, h3, h4, h5]

lemma six_on5 (k : Fin 3) : spinOn a 5 k =
    ((1 ⊗ₖ spinMat (a 5) k : Matrix (SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) _ ℂ)).submatrix
      (sixEquiv a) (sixEquiv a) := by
  ext p q
  simp only [spinOn, submatrix_apply, kroneckerMap_apply, one_apply, sixEquiv, Equiv.coe_fn_mk,
    Prod.mk.injEq, Fin.forall_fin_succ]
  by_cases h1 : p 0 = q 0 <;> by_cases h2 : p 1 = q 1 <;> by_cases h3 : p 2 = q 2 <;>
    by_cases h4 : p 3 = q 3 <;> by_cases h5 : p 4 = q 4 <;> simp [h1, h2, h3, h4, h5]

lemma six_pair13 (k : Fin 3) : spinOn a 0 k + spinOn a 2 k =
    (six13 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k).submatrix (sixEquiv a) (sixEquiv a) := by
  rw [six_on0, six_on2, six13, tens, add_kronecker, add_kronecker]; rfl

lemma six_pair45 (k : Fin 3) : spinOn a 3 k + spinOn a 4 k =
    (six45 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k).submatrix (sixEquiv a) (sixEquiv a) := by
  rw [six_on3, six_on4, six45, tens, kronecker_add, kronecker_add, add_kronecker]; rfl

lemma six_three (k : Fin 3) : spinOn a 1 k + spinOn a 3 k + spinOn a 4 k =
    (six245 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k).submatrix (sixEquiv a) (sixEquiv a) := by
  rw [add_assoc, six_pair45, six_on1, six245, tens, kronecker_add, add_kronecker]; rfl

lemma six_total (k : Fin 3) : ∑ I, spinOn a I k =
    (sixTotal (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k).submatrix (sixEquiv a) (sixEquiv a) := by
  have h : ∑ I, spinOn a I k = (spinOn a 0 k + spinOn a 2 k) + (spinOn a 1 k + spinOn a 3 k + spinOn a 4 k) +
      spinOn a 5 k := by rw [Fin.sum_univ_six]; abel
  rw [h, six_pair13, six_three, six_on5]
  have : sixTotal (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k = six13 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k +
      six245 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) k + 1 ⊗ₖ spinMat (a 5) k := by
    rw [sixTotal, tens, tens, six13, six245, add_kronecker]
  rw [this]; rfl

/-- The basis of `exists_six_dec` on the space of the vertex. -/
theorem exists_six_basis :
    ∃ e : SixIdx (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) → SpinIndex a → ℂ,
      (∀ t, sixDim _ _ _ _ _ _ t = 0 → ∀ k, (∑ I, spinOn a I k) *ᵥ e t = 0) ∧
      (∀ t, star (e t) ⬝ᵥ e t = 1) ∧ (∀ t s, t ≠ s → star (e t) ⬝ᵥ e s = 0) ∧
      (∀ φ, (∀ k, (∑ I, spinOn a I k) *ᵥ φ = 0) →
        φ = ∑ t with sixDim _ _ _ _ _ _ t = 0, (star (e t) ⬝ᵥ φ) • e t) ∧
      (∀ t, casimir (spinOn a 0 + spinOn a 2) *ᵥ e t = cas (a 0 + a 2 - 2 * t.1.1.1.1.2.1) • e t) ∧
      (∀ t, casimir (spinOn a 3 + spinOn a 4) *ᵥ e t = cas (a 3 + a 4 - 2 * t.1.1.1.2.1.2.2.1) • e t) ∧
      (∀ t, casimir (spinOn a 1 + spinOn a 3 + spinOn a 4) *ᵥ e t =
        cas (a 1 + (a 3 + a 4 - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1) • e t) := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_dec (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  have hm : ∀ (M : Matrix _ _ ℂ) (v : SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) → ℂ),
      M.submatrix (sixEquiv a) (sixEquiv a) *ᵥ (v ∘ sixEquiv a) = (M *ᵥ v) ∘ sixEquiv a := by
    intro M v
    rw [submatrix_mulVec_equiv]
    congr 2
  have hd : ∀ v w : SixSpace (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) → ℂ,
      star (v ∘ sixEquiv a) ⬝ᵥ (w ∘ sixEquiv a) = star v ⬝ᵥ w := fun v w =>
    Equiv.sum_comp (sixEquiv a) fun x => star v x * w x
  have hc : ∀ (M : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ) (N : Fin 3 → Matrix _ _ ℂ),
      (∀ k, M k = (N k).submatrix (sixEquiv a) (sixEquiv a)) →
      casimir M = (casimir N).submatrix (sixEquiv a) (sixEquiv a) := by
    intro M N h
    simp only [casimir, h, submatrix_mul_equiv, Fin.sum_univ_three]
    rfl
  refine ⟨fun p => e p ∘ sixEquiv a, fun p hp k => ?_, fun p => ?_, fun p q hpq => ?_,
    fun φ hφ => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [six_total, hm, h1 p hp]; rfl
  · rw [hd, h2]
  · rw [hd, h3 p q hpq]
  · have hφ' : φ = (φ ∘ (sixEquiv a).symm) ∘ sixEquiv a := by ext x; simp
    have h7 := h4 (φ ∘ (sixEquiv a).symm) fun k => by
      have := hφ k
      rw [six_total, hφ', hm] at this
      ext x
      have := congrFun this ((sixEquiv a).symm x)
      simpa using this
    have h8 : ∀ p, star (e p ∘ sixEquiv a) ⬝ᵥ φ = star (e p) ⬝ᵥ (φ ∘ (sixEquiv a).symm) :=
      fun p => by conv_lhs => rw [hφ', hd]
    simp only [h8]
    conv_lhs => rw [hφ', h7]
    ext x
    simp [Finset.sum_apply]
  · rw [hc (spinOn a 0 + spinOn a 2) _ (six_pair13 a), hm, h5]; rfl
  · rw [hc (spinOn a 3 + spinOn a 4) _ (six_pair45 a), hm, h6]; rfl
  · rw [hc (spinOn a 1 + spinOn a 3 + spinOn a 4) _ (six_three a), hm, h7]; rfl

end Transfer

/-! ### The labels of the ladder -/

/-- The row `ρ`, the block `i` and the side `s`. -/
abbrev SixSite : Type := Bool × ℕ × Bool

/-- The sites that exist: `L₋(0)` and `R₋(n)` do not. -/
def SixValid (n : ℕ) (p : SixSite) : Prop :=
  p.2.1 ≤ n ∧ (p.1 = false → (p.2.2 = false → 1 ≤ p.2.1) ∧ (p.2.2 = true → p.2.1 < n))

instance (n : ℕ) (p : SixSite) : Decidable (SixValid n p) := by unfold SixValid; infer_instance

/-- All sites up to the block `n`. -/
def sixBox (n : ℕ) : Finset SixSite := univ ×ˢ range (n + 1) ×ˢ univ

/-- The doubled spin `2c` of the edges `1`, `3`. -/
def sixC (n : ℕ) (ρ : Bool) : ℕ := if ρ then n + 1 else n - 1

/-- The doubled spin `2h` of the edges `2`, `4`, `5`. -/
def sixH (i : ℕ) (s : Bool) : ℕ := if s then 2 * i + 2 else 2 * i

/-- The site of a label. -/
def sixSiteOf (n : ℕ) (t : SixIdx 1 1 n n (n + 1) (n + 1)) : SixSite :=
  (decide (t.1.1.1.1.2.1 = 0), n - t.1.1.1.2.1.2.2.1, decide (t.1.1.1.2.2.1 = 0))

lemma sixSiteOf_spec {n : ℕ} (hn : 1 ≤ n) (t) (ht : sixDim 1 1 n n (n + 1) (n + 1) t = 0) :
    SixValid n (sixSiteOf n t) ∧ 1 + n - 2 * t.1.1.1.1.2.1 = sixC n (sixSiteOf n t).1 ∧
      n + (n + 1) - 2 * t.1.1.1.2.1.2.2.1 = 2 * (sixSiteOf n t).2.1 + 1 ∧
      1 + (n + (n + 1) - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1 =
        sixH (sixSiteOf n t).2.1 (sixSiteOf n t).2.2 := by
  obtain ⟨r1, r2, r3, r4, r5, C, E, H, k, hC, hE, hH, g⟩ := sixNum_spec t ht
  simp only [sixNum, Prod.mk.injEq] at k
  obtain ⟨k1, k2, k3, -, -⟩ := k
  simp only [sixSiteOf, k1, k2, k3, SixValid, sixC, sixH, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨by omega, fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩, ?_, by omega, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

lemma sixSiteOf_inj {n : ℕ} (t s) (ht : sixDim 1 1 n n (n + 1) (n + 1) t = 0)
    (hs : sixDim 1 1 n n (n + 1) (n + 1) s = 0) (h : sixSiteOf n t = sixSiteOf n s) : t = s := by
  obtain ⟨r1, r2, r3, r4, r5, C, E, H, k, hC, hE, hH, g⟩ := sixNum_spec t ht
  obtain ⟨r1', r2', r3', r4', r5', C', E', H', k', hC', hE', hH', g'⟩ := sixNum_spec s hs
  have k0 := k
  have k0' := k'
  simp only [sixNum, Prod.mk.injEq] at k k'
  simp only [sixSiteOf, k.1, k.2.1, k.2.2.1, k'.1, k'.2.1, k'.2.2.1, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨i1, i2, i3⟩ := h
  have hr : r1 = r1' ∧ r2 = r2' ∧ r3 = r3' := by
    clear ht hs k k' k0 k0'
    refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨j1, j2, j3⟩ := hr
  subst j1 j2 j3
  have hr' : r4 = r4' ∧ r5 = r5' := by
    clear ht hs k k' k0 k0'
    constructor <;> omega
  obtain ⟨j4, j5⟩ := hr'
  subst j4 j5
  exact sixNum_injective (k0.trans k0'.symm)

lemma sixSiteOf_surj {n : ℕ} (hn : 1 ≤ n) (p : SixSite) (hp : SixValid n p) :
    ∃ t, sixDim 1 1 n n (n + 1) (n + 1) t = 0 ∧ sixSiteOf n t = p := by
  obtain ⟨ρ, i, s⟩ := p
  obtain ⟨hi, hv⟩ := hp
  dsimp only at hi hv
  have hC : ∃ r1, r1 ≤ 1 ∧ 1 + n - 2 * r1 = sixC n ρ ∧ decide (r1 = 0) = ρ := by
    cases ρ
    · exact ⟨1, le_rfl, by simp [sixC]; omega, by simp⟩
    · exact ⟨0, by omega, by simp [sixC]; omega, by simp⟩
  have hH : ∃ r3, r3 ≤ 1 ∧ 1 + (2 * i + 1) - 2 * r3 = sixH i s ∧ decide (r3 = 0) = s := by
    cases s
    · exact ⟨1, le_rfl, by simp [sixH]; omega, by simp⟩
    · exact ⟨0, by omega, by simp [sixH]; omega, by simp⟩
  obtain ⟨r1, a1, a2, a3⟩ := hC
  obtain ⟨r3, b1, b2, b3⟩ := hH
  have hr4 : ∃ r4, r4 ≤ sixC n ρ ∧ r4 ≤ sixH i s ∧ sixC n ρ + sixH i s - 2 * r4 = n + 1 := by
    revert hv; clear * - hi hn
    cases ρ <;> cases s <;> simp only [sixC, sixH, forall_const, Bool.false_eq_true, ite_false, ite_true,
      reduceCtorEq, false_imp_iff, and_true, true_and]
    · intro hv; exact ⟨i - 1, by omega, by omega, by omega⟩
    · intro hv; exact ⟨i, by omega, by omega, by omega⟩
    · exact ⟨i, by omega, by omega, by omega⟩
    · exact ⟨i + 1, by omega, by omega, by omega⟩
  obtain ⟨r4, c1, c2, c3⟩ := hr4
  obtain ⟨t, t1, t2⟩ := exists_sixIdx (b₀ := 1) (b₁ := 1) (b₂ := n) (b₃ := n) (b₄ := n + 1) (b₅ := n + 1)
    (r1 := r1) (r2 := n - i) (r3 := r3) (r4 := r4) (C := sixC n ρ) (E := 2 * i + 1) (H := sixH i s)
    a2.symm (by omega) b2.symm a1 (by omega) (by omega) (by omega) b1 (by omega) c1 c2 c3
  refine ⟨t, t1, ?_⟩
  simp only [sixNum, Prod.mk.injEq] at t2
  simp only [sixSiteOf, t2.1, t2.2.1, t2.2.2.1, a3, b3, Prod.mk.injEq, true_and, and_true]
  omega

/-- **The basis `𝔅₂`.** The vectors at sites that do not exist are zero. -/
theorem exists_six_sites {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : SixSite → SpinIndex (sixSp n) → ℂ,
      (∀ p, ¬ SixValid n p → e p = 0) ∧
      (∀ p k, (∑ I, spinOn (sixSp n) I k) *ᵥ e p = 0) ∧
      (∀ p q, star (e p) ⬝ᵥ e q = if p = q ∧ SixValid n p then 1 else 0) ∧
      (∀ φ, (∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) →
        φ = ∑ p ∈ sixBox n, (star (e p) ⬝ᵥ φ) • e p) ∧
      (∀ p, casimir (spinOn (sixSp n) 0 + spinOn (sixSp n) 2) *ᵥ e p = cas (sixC n p.1) • e p) ∧
      (∀ p, casimir (spinOn (sixSp n) 3 + spinOn (sixSp n) 4) *ᵥ e p = cas (2 * p.2.1 + 1) • e p) ∧
      (∀ p, casimir (spinOn (sixSp n) 1 + spinOn (sixSp n) 3 + spinOn (sixSp n) 4) *ᵥ e p =
        cas (sixH p.2.1 p.2.2) • e p) := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_basis (sixSp n)
  choose! g hg1 hg2 using sixSiteOf_surj hn
  refine ⟨fun p => if SixValid n p then e (g p) else 0, fun p hp => by simp [hp], fun p k => ?_, fun p q => ?_,
    fun φ hφ => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · dsimp only
    split_ifs with hp
    · exact h1 _ (hg1 p hp) k
    · rw [mulVec_zero]
  · dsimp only
    by_cases hp : SixValid n p
    · by_cases hq : SixValid n q
      · by_cases hpq : p = q
        · subst hpq; simp only [hp, ite_true, and_self]; exact h2 _
        · have : g p ≠ g q := fun h => hpq (by rw [← hg2 p hp, ← hg2 q hq, h])
          simp [hp, hq, hpq, h3 _ _ this]
      · have : ¬ (p = q ∧ SixValid n p) := fun h => hq (h.1 ▸ h.2)
        simp [hq, this]
    · simp [hp]
  · refine (h4 φ hφ).trans ?_
    refine Finset.sum_of_injOn (sixSiteOf n) (fun t ht s hs h => sixSiteOf_inj t s (mem_filter.1 ht).2 (mem_filter.1 hs).2 h)
      (fun t ht => ?_) (fun p _ hp => ?_) (fun t ht => ?_)
    · have := (sixSiteOf_spec hn t (mem_filter.1 ht).2).1.1
      simp only [sixBox, coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, and_true, coe_range,
        Set.mem_Iio]
      omega
    · have hp' : ¬ SixValid n p := fun h => hp ⟨g p, mem_coe.2 (mem_filter.2 ⟨mem_univ _, hg1 p h⟩), hg2 p h⟩
      simp [hp']
    · have ht := (mem_filter.1 ht).2
      have hv := (sixSiteOf_spec hn t ht).1
      have : g (sixSiteOf n t) = t := sixSiteOf_inj _ _ (hg1 _ hv) ht (hg2 _ hv)
      simp only [hv, ite_true, this]
  · dsimp only
    split_ifs with hp
    · have := h5 (g p)
      have e1 := (sixSiteOf_spec hn _ (hg1 p hp)).2.1
      rw [hg2 p hp] at e1
      rw [this, ← e1]; rfl
    · rw [mulVec_zero, smul_zero]
  · dsimp only
    split_ifs with hp
    · have := h6 (g p)
      have e1 := (sixSiteOf_spec hn _ (hg1 p hp)).2.2.1
      rw [hg2 p hp] at e1
      rw [this, ← e1]; rfl
    · rw [mulVec_zero, smul_zero]
  · dsimp only
    split_ifs with hp
    · have := h7 (g p)
      have e1 := (sixSiteOf_spec hn _ (hg1 p hp)).2.2.2
      rw [hg2 p hp] at e1
      rw [this, ← e1]; rfl
    · rw [mulVec_zero, smul_zero]

end VolumeGap
