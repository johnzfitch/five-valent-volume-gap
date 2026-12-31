/-
"The Volume Gap at Five-Valent Vertices", Proposition 4.2 (orbits of sign configurations): the ten
signs of five tangents in general position, up to relabelling.

The edges are numbered from `0`. A sign vector `e : SignVec` gives a sign to each of the ten triples
`I < K < L`; `true` is `+1`.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import VolumeGap.SignOrbitsCheck

namespace VolumeGap

open Finset

/-! ### FROZEN definitions -/

/-- Ten signs, one for each triple; `true` is `+1`. -/
abbrev SignVec : Type := Fin 10 → Bool

/-- The ten triples `I < K < L` of the five edges, in lexicographic order. -/
def edgeTriple : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4),
    (1, 3, 4), (2, 3, 4)]

/-- The sign of a triple as an integer. -/
def signVal (e : SignVec) (t : Fin 10) : ℤ := if e t then 1 else -1

/-- The alternating extension `χ_ε(I, K, L)` to all ordered triples; `0` if two edges agree. -/
def chi (e : SignVec) (I K L : Fin 5) : ℤ :=
  ∑ t, let x := (edgeTriple t).1; let y := (edgeTriple t).2.1; let z := (edgeTriple t).2.2
    if (I, K, L) = (x, y, z) ∨ (I, K, L) = (y, z, x) ∨ (I, K, L) = (z, x, y) then signVal e t
    else if (I, K, L) = (y, x, z) ∨ (I, K, L) = (x, z, y) ∨ (I, K, L) = (z, y, x) then -signVal e t
    else 0

/-- The three-term Grassmann-Plücker relations as sign conditions: in
`χ(a,b,c) χ(a,d,f) - χ(a,b,d) χ(a,c,f) + χ(a,b,f) χ(a,c,d) = 0` the three terms are all zero or two
of them have opposite signs. -/
def IsChirotope (e : SignVec) : Prop :=
  ∀ a b c d f : Fin 5,
    let x := chi e a b c * chi e a d f
    let y := -(chi e a b d * chi e a c f)
    let z := chi e a b f * chi e a c d
    (x = 0 ∧ y = 0 ∧ z = 0) ∨ ((0 < x ∨ 0 < y ∨ 0 < z) ∧ (x < 0 ∨ y < 0 ∨ z < 0))

instance : DecidablePred IsChirotope := fun e => by unfold IsChirotope; infer_instance

/-- The relabelled sign vector: `χ_{ε^π}(I, K, L) = χ_ε(π I, π K, π L)`. -/
def relabel (π : Equiv.Perm (Fin 5)) (e : SignVec) : SignVec := fun t =>
  decide (chi e (π (edgeTriple t).1) (π (edgeTriple t).2.1) (π (edgeTriple t).2.2) = 1)

/-- The orbit of a sign vector under relabelling. -/
def signOrbit (e : SignVec) : Finset SignVec := univ.image fun π => relabel π e

/-- The reduced signs `(σ₁₂₃, σ₁₂₄, σ₁₃₄, σ₂₃₄)` of (3), after the last edge is eliminated:
`σ(IKL) = ε(IKL) - ε(IK5) + ε(IL5) - ε(KL5)`. -/
def reducedSign (e : SignVec) : Fin 4 → ℤ := fun i =>
  let T : Fin 5 × Fin 5 × Fin 5 := (![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] : Fin 4 → _) i
  chi e T.1 T.2.1 T.2.2 - chi e T.1 T.2.1 4 + chi e T.1 T.2.2 4 - chi e T.2.1 T.2.2 4

/-- The signs of five vectors in space: `ε(IKL)` is the sign of the determinant. -/
noncomputable def signOfVectors (v : Fin 5 → Fin 3 → ℝ) : SignVec := fun t =>
  decide (0 < Matrix.det ![v (edgeTriple t).1, v (edgeTriple t).2.1, v (edgeTriple t).2.2])

/-- General position: no three of the five vectors are coplanar. -/
def GeneralPosition (v : Fin 5 → Fin 3 → ℝ) : Prop :=
  ∀ t, Matrix.det ![v (edgeTriple t).1, v (edgeTriple t).2.1, v (edgeTriple t).2.2] ≠ 0

/-! ### Sign vectors as numbers -/

open SignCode

/-- The sign vector with the code `n`. -/
def ofCode (n : ℕ) : SignVec := fun t => n.testBit t

lemma exists_code (e : SignVec) : ∃ n < 1024, ofCode n = e := by
  have h := testBit_bits (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9)
  refine ⟨_, h.1, ?_⟩
  unfold ofCode
  rw [h.2]
  funext t
  fin_cases t <;> rfl

lemma ofCode_injOn : ∀ m < 1024, ∀ n < 1024, ofCode m = ofCode n → m = n := by
  intro m hm n hn h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 10
  · exact congrFun h ⟨i, hi⟩
  · have h2 : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- `(I, K, L)` is an even rearrangement of `(x, y, z)`. -/
abbrev IsEven (I K L : Fin 5) (T : Fin 5 × Fin 5 × Fin 5) : Prop :=
  (I, K, L) = (T.1, T.2.1, T.2.2) ∨ (I, K, L) = (T.2.1, T.2.2, T.1) ∨
    (I, K, L) = (T.2.2, T.1, T.2.1)

/-- `(I, K, L)` is an odd rearrangement of `(x, y, z)`. -/
abbrev IsOdd (I K L : Fin 5) (T : Fin 5 × Fin 5 × Fin 5) : Prop :=
  (I, K, L) = (T.2.1, T.1, T.2.2) ∨ (I, K, L) = (T.1, T.2.2, T.2.1) ∨
    (I, K, L) = (T.2.2, T.2.1, T.1)

lemma chi_eq (e : SignVec) (I K L : Fin 5) : chi e I K L =
    ∑ t, if IsEven I K L (edgeTriple t) then signVal e t
      else if IsOdd I K L (edgeTriple t) then -signVal e t else 0 := rfl

lemma even_or_odd : ∀ I K L : Fin 5, ((I = K ∨ K = L ∨ I = L) ∧ entry I K L = 20) ∨
    ∃ t : Fin 10, (IsEven I K L (edgeTriple t) ∧ entry I K L = 2 * t) ∨
      (IsOdd I K L (edgeTriple t) ∧ entry I K L = 2 * t + 1) := by
  decide +kernel

lemma entry_of_even : ∀ (I K L : Fin 5) (t : Fin 10), IsEven I K L (edgeTriple t) →
    entry I K L = 2 * t := by
  decide +kernel

lemma entry_of_odd : ∀ (I K L : Fin 5) (t : Fin 10), IsOdd I K L (edgeTriple t) →
    entry I K L = 2 * t + 1 := by
  decide +kernel

/-- `χ` vanishes on repeated edges and is `±ε(t)` on the rearrangements of the triple `t`. -/
lemma chi_cases (e : SignVec) (I K L : Fin 5) :
    ((I = K ∨ K = L ∨ I = L) ∧ entry I K L = 20 ∧ chi e I K L = 0) ∨
    ∃ t : Fin 10, (IsEven I K L (edgeTriple t) ∧ entry I K L = 2 * t ∧ chi e I K L = signVal e t) ∨
      (IsOdd I K L (edgeTriple t) ∧ entry I K L = 2 * t + 1 ∧ chi e I K L = -signVal e t) := by
  have h0 : ∀ s : Fin 10, entry I K L ≠ 2 * s → entry I K L ≠ 2 * s + 1 →
      (if IsEven I K L (edgeTriple s) then signVal e s
        else if IsOdd I K L (edgeTriple s) then -signVal e s else 0) = 0 := fun s h1 h2 => by
    rw [ite_eq_right fun h => h1 (entry_of_even _ _ _ _ h),
      ite_eq_right fun h => h2 (entry_of_odd _ _ _ _ h)]
  have hs : ∀ t : Fin 10, entry I K L = 2 * t ∨ entry I K L = 2 * t + 1 →
      chi e I K L = if IsEven I K L (edgeTriple t) then signVal e t
        else if IsOdd I K L (edgeTriple t) then -signVal e t else 0 := fun t ht => by
    rw [chi_eq]
    exact Finset.sum_eq_single t (fun s _ hst => h0 s (by omega) (by omega))
      (fun h => absurd (Finset.mem_univ t) h)
  rcases even_or_odd I K L with ⟨h, h20⟩ | ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine Or.inl ⟨h, h20, ?_⟩
    rw [chi_eq]
    exact Finset.sum_eq_zero fun s _ => h0 s (by omega) (by omega)
  · exact Or.inr ⟨t, Or.inl ⟨h1, h2, by rw [hs t (Or.inl h2), ite_eq_left h1]⟩⟩
  · refine Or.inr ⟨t, Or.inr ⟨h1, h2, ?_⟩⟩
    have h3 : ¬ IsEven I K L (edgeTriple t) := fun h => by
      have := entry_of_even _ _ _ _ h
      omega
    rw [hs t (Or.inr h2), ite_eq_right h3, ite_eq_left h1]

lemma chi_ofCode (n : ℕ) (I K L : Fin 5) : chi (ofCode n) I K L = (chiVal n I K L : ℤ) - 1 := by
  rcases chi_cases (ofCode n) I K L with ⟨-, h, h'⟩ | ⟨t, ⟨-, h, h'⟩ | ⟨-, h, h'⟩⟩
  · simp [h', chiVal, h]
  · have h20 : ¬ (2 * (t : ℕ) = 20) := by omega
    have hd : 2 * (t : ℕ) / 2 = t := by omega
    have hm : 2 * (t : ℕ) % 2 = 0 := by omega
    rw [h', chiVal, pos, h, hd, hm]
    cases hb : n.testBit t <;> simp [signVal, ofCode, hb, h20]
  · have h19 : ¬ (2 * (t : ℕ) = 19) := by omega
    have hd : (2 * (t : ℕ) + 1) / 2 = t := by omega
    have hm : (2 * (t : ℕ) + 1) % 2 = 1 := by omega
    rw [h', chiVal, pos, h, hd, hm]
    cases hb : n.testBit t <;> simp [signVal, ofCode, hb, h19]

lemma chi_eq_one_iff (n : ℕ) (I K L : Fin 5) :
    decide (chi (ofCode n) I K L = 1) = isOne n I K L := by
  rw [chi_ofCode, isOne, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  omega

lemma chi_ofCode_ne (n : ℕ) (I K L : Fin 5) (h : entry I K L ≠ 20) :
    chi (ofCode n) I K L = if pos n I K L then 1 else -1 := by
  rw [chi_ofCode, chiVal, ite_eq_right (by simpa using h)]
  split_ifs <;> rfl

/-! ### The relations -/

lemma rel_of_isChirotope {n : ℕ} (h : IsChirotope (ofCode n)) (a b c d f : Fin 5)
    (h1 : entry a b c ≠ 20) (h2 : entry a d f ≠ 20) (h3 : entry a b d ≠ 20)
    (h4 : entry a c f ≠ 20) (h5 : entry a b f ≠ 20) (h6 : entry a c d ≠ 20) :
    rel n a b c d f = true := by
  have h := h a b c d f
  simp only [chi_ofCode_ne n _ _ _ h1, chi_ofCode_ne n _ _ _ h2, chi_ofCode_ne n _ _ _ h3,
    chi_ofCode_ne n _ _ _ h4, chi_ofCode_ne n _ _ _ h5, chi_ofCode_ne n _ _ _ h6] at h
  unfold rel
  revert h
  generalize pos n a b c = x1
  generalize pos n a d f = x2
  generalize pos n a b d = x3
  generalize pos n a c f = x4
  generalize pos n a b f = x5
  generalize pos n a c d = x6
  revert x1 x2 x3 x4 x5 x6
  decide +kernel

lemma ok_of_isChirotope {n : ℕ} (h : IsChirotope (ofCode n)) : ok n = true := by
  unfold ok
  simp only [Bool.and_eq_true]
  exact ⟨rel_of_isChirotope h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    rel_of_isChirotope h 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    rel_of_isChirotope h 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    rel_of_isChirotope h 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    rel_of_isChirotope h 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)⟩

lemma det_rows (x y z : Fin 3 → ℝ) : Matrix.det ![x, y, z] =
    x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
      x 2 * y 1 * z 0 := Matrix.det_fin_three _

/-- For vectors in general position `χ` is the sign of the determinant, for any three edges. -/
theorem chi_signOfVectors {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) (I K L : Fin 5) :
    chi (signOfVectors v) I K L = (SignType.sign (Matrix.det ![v I, v K, v L]) : ℤ) := by
  have key : ∀ t, signVal (signOfVectors v) t = (SignType.sign (Matrix.det
      ![v (edgeTriple t).1, v (edgeTriple t).2.1, v (edgeTriple t).2.2]) : ℤ) := by
    intro t
    unfold signVal signOfVectors
    rcases lt_or_gt_of_ne (hv t) with h | h
    · simp [sign_neg h, not_lt.2 h.le]
    · simp [sign_pos h, h]
  have cyc : ∀ x y z : Fin 3 → ℝ, Matrix.det ![y, z, x] = Matrix.det ![x, y, z] := by
    intro x y z; simp only [det_rows]; ring
  have swp : ∀ x y z : Fin 3 → ℝ, Matrix.det ![y, x, z] = -Matrix.det ![x, y, z] := by
    intro x y z; simp only [det_rows]; ring
  rcases chi_cases (signOfVectors v) I K L with ⟨h, -, h'⟩ | ⟨t, ⟨h, -, h'⟩ | ⟨h, -, h'⟩⟩
  · have : Matrix.det ![v I, v K, v L] = 0 := by
      rcases h with rfl | rfl | rfl <;> rw [det_rows] <;> ring
    simp [h', this]
  · rw [h', key]
    rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
    · rfl
    · rw [← cyc]
    · rw [cyc]
  · rw [h', key, ← Int.cast_id (n := -_)]
    have : Matrix.det ![v I, v K, v L] = -Matrix.det
        ![v (edgeTriple t).1, v (edgeTriple t).2.1, v (edgeTriple t).2.2] := by
      rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
      · rw [swp]
      · rw [← cyc, swp, ← cyc, ← cyc (v (edgeTriple t).2.2)]
      · rw [swp, cyc]
    rw [this, Left.sign_neg]
    simp

lemma sign_relation {X Y Z : ℝ} (h : X + Y + Z = 0) :
    ((SignType.sign X : ℤ) = 0 ∧ (SignType.sign Y : ℤ) = 0 ∧ (SignType.sign Z : ℤ) = 0) ∨
      ((0 < (SignType.sign X : ℤ) ∨ 0 < (SignType.sign Y : ℤ) ∨ 0 < (SignType.sign Z : ℤ)) ∧
        ((SignType.sign X : ℤ) < 0 ∨ (SignType.sign Y : ℤ) < 0 ∨ (SignType.sign Z : ℤ) < 0)) := by
  rcases lt_trichotomy X 0 with hx | hx | hx <;> rcases lt_trichotomy Y 0 with hy | hy | hy <;>
    rcases lt_trichotomy Z 0 with hz | hz | hz <;>
    first
    | (exfalso; linarith)
    | simp [hx, hy, hz, sign_pos, sign_neg]

lemma isChirotope_of_vectors {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    IsChirotope (signOfVectors v) := by
  intro a b c d f
  simp only [chi_signOfVectors hv]
  have h := sign_relation (X := Matrix.det ![v a, v b, v c] * Matrix.det ![v a, v d, v f])
    (Y := -(Matrix.det ![v a, v b, v d] * Matrix.det ![v a, v c, v f]))
    (Z := Matrix.det ![v a, v b, v f] * Matrix.det ![v a, v c, v d])
    (by simp only [det_rows]; ring)
  simpa only [Left.sign_neg, sign_mul, SignType.coe_mul, SignType.coe_neg] using h

/-! ### The realisations -/

lemma hasSign_iff {x : ℤ} {b : Bool} : hasSign x b = true ↔ x ≠ 0 ∧ decide (0 < x) = b := by
  simp [hasSign]

lemma realises_spec {w n : ℕ} (h : realises w n = true) (t : Fin 10) :
    vdet w (edgeTriple t).1 (edgeTriple t).2.1 (edgeTriple t).2.2 ≠ 0 ∧
      decide (0 < vdet w (edgeTriple t).1 (edgeTriple t).2.1 (edgeTriple t).2.2) = n.testBit t := by
  simp only [realises, Bool.and_eq_true, hasSign_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  fin_cases t
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

lemma det_vec (w : ℕ) (I K L : Fin 5) :
    Matrix.det ![fun k : Fin 3 => ((vec w I k : ℤ) : ℝ), fun k : Fin 3 => ((vec w K k : ℤ) : ℝ),
      fun k : Fin 3 => ((vec w L k : ℤ) : ℝ)] = ((vdet w I K L : ℤ) : ℝ) := by
  rw [det_rows, vdet]; push_cast; rfl

lemma realised_of_realises {w n : ℕ} (h : realises w n = true) :
    GeneralPosition (fun (i : Fin 5) (k : Fin 3) => ((vec w i k : ℤ) : ℝ)) ∧
      signOfVectors (fun (i : Fin 5) (k : Fin 3) => ((vec w i k : ℤ) : ℝ)) = ofCode n := by
  constructor
  · intro t
    rw [det_vec]
    exact_mod_cast (realises_spec h t).1
  · funext t
    unfold signOfVectors
    rw [det_vec]
    simpa [ofCode] using (realises_spec h t).2

lemma exists_witness {n : ℕ} (hn : n < 1024) (h : ok n = true) : ∃ x ∈ witnessTable, x.1 = n := by
  rw [ok_iff_mem n hn] at h
  simpa using h

lemma vec_abs_le (w i k : ℕ) : |vec w i k| ≤ 4 := by
  have : w / 9 ^ (3 * i + k) % 9 < 9 := Nat.mod_lt _ (by norm_num)
  rw [vec, abs_le]
  omega

lemma ok_realised {n : ℕ} (hn : n < 1024) (h : ok n = true) :
    ∃ v : Fin 5 → Fin 3 → ℤ, (∀ i k, |v i k| ≤ 4) ∧ GeneralPosition (fun i k => (v i k : ℝ)) ∧
      signOfVectors (fun i k => (v i k : ℝ)) = ofCode n := by
  obtain ⟨x, hx, rfl⟩ := exists_witness hn h
  exact ⟨fun i k => vec x.2.1 i k, fun i k => vec_abs_le _ _ _,
    realised_of_realises (witness_realises x hx)⟩

lemma isChirotope_ofCode {n : ℕ} (hn : n < 1024) : IsChirotope (ofCode n) ↔ ok n = true := by
  refine ⟨ok_of_isChirotope, fun h => ?_⟩
  obtain ⟨v, -, hv, hs⟩ := ok_realised hn h
  rw [← hs]
  exact isChirotope_of_vectors hv

/-- A set of sign vectors that is given by a test on the codes. -/
lemma card_of_code {s : Finset SignVec} (p : ℕ → Bool)
    (h : ∀ n < 1024, ofCode n ∈ s ↔ p n = true) :
    s.card = ((List.range 1024).filter p).length := by
  have hs : s = ((List.range 1024).filter p).toFinset.image ofCode := by
    ext e
    obtain ⟨n, hn, rfl⟩ := exists_code e
    rw [h n hn, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨n, by simp [hn, hp], rfl⟩
    · rintro ⟨m, hm, hmn⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hm
      rw [← ofCode_injOn m hm.1 n hn hmn]
      exact hm.2
  rw [hs, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  intro m hm n hn hmn
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_range] at hm hn
  exact ofCode_injOn m hm.1 n hn.1 hmn

/-! ### Relabelling -/

/-- The code `p` describes the permutation `π`. -/
def IsCode (p : ℕ) (π : Equiv.Perm (Fin 5)) : Prop := ∀ i : Fin 5, ((π i : Fin 5) : ℕ) = dig p i

lemma exists_perm {p : ℕ} (hp : p ∈ permTable) : ∃ π, IsCode p π := by
  have hinj : Function.Injective fun i : Fin 5 => (⟨dig p i, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) :=
    fun i j h => perm_inj p hp i j (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun i => rfl⟩

lemma exists_permCode (π : Equiv.Perm (Fin 5)) : ∃ p ∈ permTable, IsCode p π := by
  have hne : ∀ i j, i ≠ j → π i ≠ π j := fun i j h h' => h (π.injective h')
  refine ⟨_, perm_mem (π 0) (π 1) (π 2) (π 3) (π 4) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)), ?_⟩
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  have h2 := (π 2).isLt
  have h3 := (π 3).isLt
  have h4 := (π 4).isLt
  intro i
  fin_cases i <;> simp only [dig, Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    norm_num <;> omega

lemma relabel_ofCode {p n : ℕ} {π : Equiv.Perm (Fin 5)} (h : IsCode p π) :
    relabel π (ofCode n) = ofCode (relabelCode p n) := by
  unfold ofCode relabelCode
  rw [(testBit_bits _ _ _ _ _ _ _ _ _ _).2]
  funext t
  change decide (chi (ofCode n) _ _ _ = 1) = _
  rw [chi_eq_one_iff, h, h, h]
  fin_cases t <;> rfl

lemma relabelCode_lt (p n : ℕ) : relabelCode p n < 1024 := (testBit_bits _ _ _ _ _ _ _ _ _ _).1

lemma mem_signOrbit (i : Fin 4) {n : ℕ} (hn : n < 1024) :
    ofCode n ∈ signOrbit (ofCode (orbitRep i)) ↔ (orbitMask i).testBit n = true := by
  rw [orbitMask_eq, testBit_foldl, Nat.zero_testBit, signOrbit, Finset.mem_image]
  constructor
  · rintro ⟨π, -, h⟩
    obtain ⟨p, hp, hπ⟩ := exists_permCode π
    rw [relabel_ofCode hπ] at h
    exact Or.inr ⟨p, hp, ofCode_injOn _ (relabelCode_lt _ _) _ hn h⟩
  · rintro (h | ⟨p, hp, h⟩)
    · simp at h
    · obtain ⟨π, hπ⟩ := exists_perm hp
      exact ⟨π, Finset.mem_univ _, by rw [relabel_ofCode hπ, h]⟩

/-! ### Reduced signs -/

/-- The reduced vector with the code `c`. -/
def redOf (c : ℕ) : Fin 4 → ℤ := fun k => (redDig c k : ℤ) - 4

lemma chiVal_le (n I K L : ℕ) : chiVal n I K L ≤ 2 := by
  unfold chiVal; split_ifs <;> norm_num

lemma redOne_spec (n I K L : ℕ) : redOne n I K L < 9 ∧ (redOne n I K L : ℤ) - 4 =
    ((chiVal n I K L : ℤ) - 1) - ((chiVal n I K 4 : ℤ) - 1) + ((chiVal n I L 4 : ℤ) - 1) -
      ((chiVal n K L 4 : ℤ) - 1) := by
  have h1 := chiVal_le n I K L
  have h2 := chiVal_le n I K 4
  have h3 := chiVal_le n I L 4
  have h4 := chiVal_le n K L 4
  unfold redOne
  omega

lemma reducedSign_ofCode (n : ℕ) : reducedSign (ofCode n) = redOf (redCode n) := by
  have h0 := redOne_spec n 0 1 2
  have h1 := redOne_spec n 0 1 3
  have h2 := redOne_spec n 0 2 3
  have h3 := redOne_spec n 1 2 3
  funext k
  unfold reducedSign redOf redCode redDig
  simp only [chi_ofCode]
  fin_cases k
  · refine h0.2.symm.trans ?_
    norm_num; omega
  · refine h1.2.symm.trans ?_
    norm_num; omega
  · refine h2.2.symm.trans ?_
    norm_num; omega
  · refine h3.2.symm.trans ?_
    norm_num; omega

lemma redCode_lt (n : ℕ) : redCode n < 9 ^ 4 := by
  have h0 := (redOne_spec n 0 1 2).1
  have h1 := (redOne_spec n 0 1 3).1
  have h2 := (redOne_spec n 0 2 3).1
  have h3 := (redOne_spec n 1 2 3).1
  unfold redCode
  omega

lemma redOf_inj {c d : ℕ} (hc : c < 9 ^ 4) (hd : d < 9 ^ 4) (h : redOf c = redOf d) : c = d := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [redOf, redDig, Fin.isValue, Fin.coe_ofNat_eq_mod] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3 hc hd
  omega

lemma hasFour_iff (c : ℕ) : hasFour c = true ↔ ∃ k, |redOf c k| = 4 := by
  have hd : ∀ k, redDig c k < 9 := fun k => Nat.mod_lt _ (by norm_num)
  have key : ∀ k : Fin 4, |redOf c k| = 4 ↔ (redDig c k = 0 ∨ redDig c k = 8) := by
    intro k
    have := hd k
    rw [redOf, abs_eq (by norm_num)]
    omega
  simp only [key, hasFour, Bool.or_eq_true, beq_iff_eq, Fin.exists_fin_succ]
  simp

lemma image_reducedSign (i : Fin 4) :
    (signOrbit (ofCode (orbitRep i))).image reducedSign =
      ((redList i).map Prod.fst).toFinset.image redOf := by
  ext s
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨n, hn, rfl⟩ := exists_code e
    exact ⟨_, red_mem i n hn ((mem_signOrbit i hn).1 he), (reducedSign_ofCode n).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := red_witness i x hx
    exact ⟨ofCode x.2, (mem_signOrbit i h1).2 h2, by rw [reducedSign_ofCode, h3]⟩

lemma redList_lt (i : Fin 4) {c : ℕ} (hc : c ∈ (redList i).map Prod.fst) : c < 9 ^ 4 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  rw [← (red_witness i x hx).2.2]
  exact redCode_lt _

/-! ### FROZEN statements -/

/-- **Proposition 4.2**, the count: exactly `384` sign vectors satisfy the relations. -/
theorem card_chirotope : (univ.filter IsChirotope).card = 384 := by
  rw [card_of_code ok fun n hn => by simp [isChirotope_ofCode hn], ok_count]

/-- The signs of five vectors in general position satisfy the relations. -/
theorem isChirotope_signOfVectors {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    IsChirotope (signOfVectors v) := by
  exact isChirotope_of_vectors hv

/-- **Proposition 4.2**, realisation: each is the sign vector of integer vectors with entries in
`[-4, 4]`. -/
theorem chirotope_realised {e : SignVec} (he : IsChirotope e) :
    ∃ v : Fin 5 → Fin 3 → ℤ, (∀ i k, |v i k| ≤ 4) ∧ GeneralPosition (fun i k => (v i k : ℝ)) ∧
      signOfVectors (fun i k => (v i k : ℝ)) = e := by
  obtain ⟨n, hn, rfl⟩ := exists_code e
  exact ok_realised hn ((isChirotope_ofCode hn).1 he)

/-- **Proposition 4.2**, the orbits: four orbits of sizes `24, 120, 120, 120`, each closed under
`ε ↦ -ε`; they give `1, 20, 30, 120` reduced vectors, no reduced vector occurs in two orbits, the
reduced vector of the first orbit is `0`, and the reduced vectors that contain `±4` are exactly those of the last orbit. -/
theorem sign_orbits : ∃ e : Fin 4 → SignVec,
    (univ.filter IsChirotope = univ.biUnion fun i => signOrbit (e i)) ∧
    (∀ i j, i ≠ j → Disjoint (signOrbit (e i)) (signOrbit (e j))) ∧
    (fun i => (signOrbit (e i)).card) = ![24, 120, 120, 120] ∧
    (∀ i, ∀ x ∈ signOrbit (e i), (fun t => !x t) ∈ signOrbit (e i)) ∧
    (fun i => ((signOrbit (e i)).image reducedSign).card) = ![1, 20, 30, 120] ∧
    (∀ i j, i ≠ j →
      Disjoint ((signOrbit (e i)).image reducedSign) ((signOrbit (e j)).image reducedSign)) ∧
    (∀ x ∈ signOrbit (e 0), reducedSign x = 0) ∧
    (∀ i, ∀ x ∈ signOrbit (e i), (∃ k, |reducedSign x k| = 4) ↔ i = 3) := by
  have hred : ∀ i, ∀ x ∈ signOrbit (ofCode (orbitRep i)), ∃ y ∈ redList i,
      reducedSign x = redOf y.1 := by
    intro i x hx
    have h := Finset.mem_image_of_mem reducedSign hx
    rw [image_reducedSign, Finset.mem_image] at h
    obtain ⟨c, hc, hcx⟩ := h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    exact ⟨y, hy, hcx.symm⟩
  refine ⟨fun i => ofCode (orbitRep i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    obtain ⟨n, hn, rfl⟩ := exists_code e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      isChirotope_ofCode hn, mem_signOrbit _ hn]
    exact ok_iff_orbit n hn
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hi hj
    obtain ⟨n, hn, rfl⟩ := exists_code e
    have h := congrArg (fun m => m.testBit n) (orbit_disjoint i j hij)
    simp only [Nat.testBit_and, (mem_signOrbit _ hn).1 hi, (mem_signOrbit _ hn).1 hj] at h
    simp at h
  · funext i
    exact (card_of_code _ fun n hn => mem_signOrbit i hn).trans (orbit_count i)
  · intro i x hx
    obtain ⟨n, hn, rfl⟩ := exists_code x
    have h : (fun t => !ofCode n t) = ofCode (1023 - n) :=
      funext fun t => (testBit_neg n hn t).symm
    rw [h]
    exact (mem_signOrbit i (by omega)).2 (orbit_neg i n hn ((mem_signOrbit i hn).1 hx))
  · funext i
    change (Finset.image reducedSign (signOrbit (ofCode (orbitRep i)))).card = _
    rw [image_reducedSign, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (red_nodup i),
      red_count]
    intro c hc d hd h
    exact redOf_inj (redList_lt i (List.mem_toFinset.1 hc)) (redList_lt i (List.mem_toFinset.1 hd)) h
  · intro i j hij
    rw [image_reducedSign, image_reducedSign, Finset.disjoint_left]
    intro s hi hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨d, hd, h⟩ := Finset.mem_image.1 hj
    rw [List.mem_toFinset] at hc hd
    rw [redOf_inj (redList_lt j hd) (redList_lt i hc) h] at hd
    exact red_disjoint i j hij c hc hd
  · intro x hx
    obtain ⟨y, hy, h⟩ := hred 0 x hx
    rw [h, red_zero y hy]
    funext k
    fin_cases k <;> rfl
  · intro i x hx
    obtain ⟨y, hy, h⟩ := hred i x hx
    rw [h, ← hasFour_iff, red_four i y hy, beq_iff_eq]

/-- The combinatorial half of **Theorem 1.1**: every sign vector in general position has a
relabelling with the reduced signs `(α, β, β, 0)`, where `(α, β)` is `(0, 0)`, `(2, 0)`, `(2, 2)` or
`(4, 2)`, and it is `(4, 2)` exactly when the reduced signs contain `±4`. -/
theorem exists_relabel_normal {e : SignVec} (he : IsChirotope e) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℤ),
      (α, β) ∈ ({(0, 0), (2, 0), (2, 2), (4, 2)} : Finset (ℤ × ℤ)) ∧
      reducedSign (relabel π e) = ![α, β, β, 0] ∧
      ((α, β) = (4, 2) ↔ ∃ k, |reducedSign e k| = 4) := by
  obtain ⟨n, hn, rfl⟩ := exists_code e
  obtain ⟨⟨m, w, p, j⟩, hx, hm⟩ := exists_witness hn ((isChirotope_ofCode hn).1 he)
  obtain ⟨hp, hj, hr, h4⟩ := witness_normal _ hx
  obtain ⟨π, hπ⟩ := exists_perm hp
  dsimp only at hm hp hj hr h4 hπ
  subst hm
  rw [reducedSign_ofCode, ← hasFour_iff, ← h4]
  refine ⟨π, ?_⟩
  rw [relabel_ofCode hπ, reducedSign_ofCode, hr]
  interval_cases j
  · exact ⟨0, 0, by decide, by decide, by decide⟩
  · exact ⟨2, 0, by decide, by decide, by decide⟩
  · exact ⟨2, 2, by decide, by decide, by decide⟩
  · exact ⟨4, 2, by decide, by decide, by decide⟩

end VolumeGap
