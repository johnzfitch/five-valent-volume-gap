/-
Helper for Proposition 2.2: the nullity of a symmetric matrix whose links join two colours,
`nullity = |P| - |S| + 2 dim (kernel on S)`.
-/
import VolumeGap.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The kernel vectors that vanish on the colour `true`. -/
def classKer (T : Matrix ι ι ℝ) (col : ι → Bool) : Submodule ℝ (ι → ℝ) where
  carrier := {w | (∀ i, col i = true → w i = 0) ∧ T *ᵥ w = 0}
  add_mem' := fun h h' => ⟨fun i hi => by simp [h.1 i hi, h'.1 i hi],
    by rw [mulVec_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, mulVec_zero _⟩
  smul_mem' := fun c w h => ⟨fun i hi => by simp [h.1 i hi], by rw [mulVec_smul, h.2, smul_zero]⟩

omit [DecidableEq ι] in
/-- Rank and nullity on one colour. -/
lemma rank_add_finrank_classKer {T : Matrix ι ι ℝ} {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → T i j = 0) :
    (T.submatrix (Subtype.val : {i // col i = true} → ι) (Subtype.val : {i // col i = false} → ι)).rank +
      Module.finrank ℝ (classKer T col) = Fintype.card {i // col i = false} := by
  set B := T.submatrix (Subtype.val : {i // col i = true} → ι) (Subtype.val : {i // col i = false} → ι)
    with hB
  have hsum : ∀ (w : ι → ℝ), (∀ i, col i = true → w i = 0) → ∀ p : {i // col i = true},
      (T *ᵥ w) p = (B *ᵥ fun s => w s) p := fun w hw p => by
    have key : ∀ g : ι → ℝ, (∀ i, col i = true → g i = 0) →
        ∑ j, g j = ∑ s : {i // col i = false}, g s := fun g hg => by
      rw [← Finset.sum_subtype (univ.filter fun i => col i = false) (by simp) g, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · exact hg j (by simpa using h)
    exact key (fun j => T p j * w j) fun i hi => by simp only [hw i hi, mul_zero]
  let R : classKer T col →ₗ[ℝ] LinearMap.ker B.mulVecLin :=
    { toFun := fun w => ⟨fun s => w.1 s, by
        rw [LinearMap.mem_ker]
        funext p
        change (B *ᵥ fun s => w.1 s) p = 0
        rw [← hsum w.1 w.2.1 p, w.2.2]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Bijective R := by
    constructor
    · rintro ⟨w, hw⟩ ⟨w', hw'⟩ h
      refine Subtype.ext (funext fun i => ?_)
      cases hi : col i
      · exact congrFun (congrArg Subtype.val h) ⟨i, hi⟩
      · exact (hw.1 i hi).trans (hw'.1 i hi).symm
    · rintro ⟨v, hv⟩
      have h0 : ∀ i, col i = true → (fun i => if h : col i = false then v ⟨i, h⟩ else 0) i = 0 :=
        fun i hi => dite_eq_right (by simp [hi])
      have hv' : (fun s : {i // col i = false} =>
          (fun i => if h : col i = false then v ⟨i, h⟩ else 0) s.1) = v :=
        funext fun s => dite_eq_left s.2
      refine ⟨⟨fun i => if h : col i = false then v ⟨i, h⟩ else 0, h0, funext fun i => ?_⟩,
        Subtype.ext hv'⟩
      cases hi : col i
      · exact mulVec_eq_zero_of_class hcol h0 hi
      · rw [hsum _ h0 ⟨i, hi⟩, hv']
        exact congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
  rw [(LinearEquiv.ofBijective R hR).finrank_eq]
  have := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact this

/-- **The nullity of a bipartite matrix**: `nullity + |S| = |P| + 2 dim ker_S`. -/
theorem nullity_of_class {T : Matrix ι ι ℝ} (hT : T.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → T i j = 0) :
    Module.finrank ℝ (LinearMap.ker (toLin' T)) + Fintype.card {i // col i = false} =
      Fintype.card {i // col i = true} + 2 * Module.finrank ℝ (classKer T col) := by
  have hcol' : ∀ i j, (!col i) = (!col j) → T i j = 0 := fun i j h => hcol i j (by simpa using h)
  have h1 := rank_add_finrank_classKer hcol
  have h2 := rank_add_finrank_classKer hcol'
  -- the two blocks are transposes of each other
  have h3 : (T.submatrix (Subtype.val : {i // (!col i) = true} → ι)
      (Subtype.val : {i // (!col i) = false} → ι)).rank = (T.submatrix
        (Subtype.val : {i // col i = true} → ι) (Subtype.val : {i // col i = false} → ι)).rank := by
    rw [← rank_transpose]
    have e : ∀ i, (!col i) = true ↔ col i = false := fun i => by simp
    have e' : ∀ i, (!col i) = false ↔ col i = true := fun i => by simp
    rw [← rank_submatrix (T.submatrix (Subtype.val : {i // col i = true} → ι)
      (Subtype.val : {i // col i = false} → ι)) (Equiv.subtypeEquivRight e') (Equiv.subtypeEquivRight e)]
    congr 1
    ext i j
    have := hT.apply i.1 j.1
    simp only [star_trivial] at this
    exact this
  have h4 : Fintype.card {i // (!col i) = false} = Fintype.card {i // col i = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
  rw [h3, h4] at h2
  -- the kernel is the direct sum
  have h5 : classKer T col ⊔ classKer T (fun i => !col i) = LinearMap.ker (toLin' T) := by
    refine le_antisymm (sup_le (fun w hw => ?_) fun w hw => ?_) fun w hw => ?_
    · rw [LinearMap.mem_ker, toLin'_apply]; exact hw.2
    · rw [LinearMap.mem_ker, toLin'_apply]; exact hw.2
    · rw [LinearMap.mem_ker, toLin'_apply] at hw
      set u : ι → ℝ := fun i => if col i = true then 0 else w i with hu
      set v : ι → ℝ := fun i => if col i = true then w i else 0 with hv
      have huv : u + v = w := by
        funext i; simp only [hu, hv, Pi.add_apply]; split_ifs <;> simp
      have hu1 : ∀ i, col i = true → u i = 0 := fun i hi => ite_eq_left hi
      have hv1 : ∀ i, (!col i) = true → v i = 0 := fun i hi => by
        have : col i = false := by simpa using hi
        simp [hv, this]
      have hadd : ∀ i, (T *ᵥ u) i + (T *ᵥ v) i = 0 := fun i => by
        have := congrFun hw i
        rwa [← huv, mulVec_add] at this
      have hz : ∀ i, (T *ᵥ u) i = 0 ∧ (T *ᵥ v) i = 0 := fun i => by
        cases hi : col i
        · have := mulVec_eq_zero_of_class hcol hu1 hi
          exact ⟨this, by have h := hadd i; rwa [this, zero_add] at h⟩
        · have := mulVec_eq_zero_of_class (col := fun i => !col i) hcol' hv1 (i := i) (by simp [hi])
          exact ⟨by have h := hadd i; rwa [this, add_zero] at h, this⟩
      rw [← huv]
      exact Submodule.add_mem_sup ⟨hu1, funext fun i => (hz i).1⟩ ⟨hv1, funext fun i => (hz i).2⟩
  have h6 : classKer T col ⊓ classKer T (fun i => !col i) = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hw, hw'⟩
    refine (Submodule.mem_bot ℝ).2 (funext fun i => ?_)
    cases hi : col i
    · exact hw'.1 i (by simp [hi])
    · exact hw.1 i hi
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (classKer T col) (classKer T fun i => !col i)
  rw [h5, h6, finrank_bot] at h7
  omega

end ThreeSpin
