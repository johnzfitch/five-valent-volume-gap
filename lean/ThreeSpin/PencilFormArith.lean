/-
Helpers for `ThreeSpin.PencilForm`: the arithmetic spectrum. The kernel of `ℒ(H)` at the physical points
`H = (C - A - B) + 1 + d` is bounded below by the excess of one colour of the grid (`null_lower`); the
dimensions add up to that of the weight space, so the bounds are equalities (`arith`).
-/
import ThreeSpin.PencilFormCount

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped ComplexConjugate

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

lemma mrank_add_le {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a bipartite matrix is at most twice the size of one colour. -/
lemma rank_bip_le {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P]
    (h : ∀ p q, (P p ↔ P q) → N p q = 0) : N.rank ≤ 2 * (univ.filter P).card := by
  let D : Matrix ι ι ℝ := diagonal fun p => if P p then 1 else 0
  have hD : D.rank = (univ.filter P).card := by
    rw [rank_diagonal, Fintype.card_subtype]
    congr 1
    exact filter_congr fun p _ => by simp
  have e : N = N * D + D * N := by
    ext p q
    rw [Matrix.add_apply, mul_diagonal, diagonal_mul]
    by_cases h1 : P p <;> by_cases h2 : P q
    · simp [h p q (iff_of_true h1 h2)]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h p q (iff_of_false h1 h2)]
  calc N.rank = (N * D + D * N).rank := by rw [← e]
    _ ≤ (N * D).rank + (D * N).rank := mrank_add_le _ _
    _ ≤ D.rank + D.rank := add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _)
    _ = _ := by rw [hD]; ring

lemma card_add_le {α β : Type*} [DecidableEq β] {s : Finset α} {m : Finset (ℕ × ℕ)} {t : Finset β} (F : α → β) (G : ℕ × ℕ → β)
    (h1 : ∀ p ∈ s, F p ∈ t) (h2 : ∀ p ∈ s, ∀ q ∈ s, F p = F q → p = q) (h3 : ∀ p ∈ m, G p ∈ t)
    (h4 : ∀ p ∈ m, ∀ q ∈ m, G p = G q → p = q) (h5 : ∀ p ∈ s, ∀ q ∈ m, F p ≠ G q) : s.card + m.card ≤ t.card := by
  have e1 : (s.image F).card = s.card := card_image_of_injOn h2
  have e2 : (m.image G).card = m.card := card_image_of_injOn h4
  rw [← e1, ← e2, ← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_)
    · intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact h1 p hp
    · intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact h3 p hp
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, e⟩ := mem_image.1 hy
    exact h5 p hp q hq e.symm

/-- The pairs `i + 2 j = d`. -/
def mult (P Q d : ℕ) : Finset (ℕ × ℕ) := (range (P + 1) ×ˢ range ((Q + 1) / 2)).filter fun x => x.1 + 2 * x.2 = d

lemma mem_mult {P Q d : ℕ} {x : ℕ × ℕ} : x ∈ mult P Q d ↔ (x.1 ≤ P ∧ x.2 < (Q + 1) / 2) ∧ x.1 + 2 * x.2 = d := by
  rw [mult, mem_filter, mem_product, mem_range, mem_range]; omega

set_option maxHeartbeats 800000 in
lemma excess₁ (hmix : (a 2 + a 0) % 2 = 1) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) (hP : a 0 % 2 = 0) {S a₅ d : ℕ}
    (hS : (2 * S : ℤ) = a 1 - a 2 - a 0 + M + 2 * d) (h5 : (2 * a₅ : ℤ) = a 1 - a 2 - a 0 - M + 2 * d)
    {w : ℤ} (hw : (a 1 : ℤ) - a 0 + a 2 - M = 2 * w) :
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => ¬(p.1 + p.2 - S) / 2 % 2 = (w + d) % 2).card +
      (mult (a 0) (a 2) d).card ≤
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => (p.1 + p.2 - S) / 2 % 2 = (w + d) % 2).card := by
  have hM1 : M ≤ |M| := le_abs_self M
  have hM2 : -M ≤ |M| := neg_le_abs M
  have hr1 : (a 2 : ℤ) + a 0 + M ≤ a 1 := by omega
  have hr2 : (a 2 : ℤ) + a 0 - M ≤ a 1 := by omega
  clear hrect hM1 hM2
  refine card_add_le (fun p => (p.1, if ((a₅ : ℤ) + a 2 - p.2) / 2 % 2 = 0 then p.2 - 2 else p.2 + 2))
    (fun x => ((a 1 : ℤ) - a 0 + 2 * x.1, (a₅ : ℤ) + a 2 - 4 * x.2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun x hx => ?_) (fun x hx y hy h => ?_) (fun p hp x hx h => ?_)
  · rw [mem_filter, mem_gridSite] at hp ⊢
    dsimp only
    obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, c5⟩ := hp
    split_ifs <;> omega
  · rw [mem_filter, mem_gridSite] at hp hq
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    obtain ⟨⟨⟨-, -, a3, a4⟩, ⟨b1, b2, b3, b4⟩, -⟩, -⟩ := hp
    obtain ⟨⟨⟨-, -, a3', a4'⟩, ⟨b1', b2', b3', b4'⟩, -⟩, -⟩ := hq
    refine Prod.ext e1 ?_
    split_ifs at e2 <;> omega
  · rw [mem_mult] at hx
    rw [mem_filter, mem_gridSite]
    dsimp only
    omega
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    exact Prod.ext (by omega) (by omega)
  · rw [mem_filter, mem_gridSite] at hp
    rw [mem_mult] at hx
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, c5⟩ := hp
    split_ifs at e2 <;> omega

set_option maxHeartbeats 800000 in
lemma excess₂ (hmix : (a 2 + a 0) % 2 = 1) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) (hP : a 2 % 2 = 0) {S a₅ d : ℕ}
    (hS : (2 * S : ℤ) = a 1 - a 2 - a 0 + M + 2 * d) (h5 : (2 * a₅ : ℤ) = a 1 - a 2 - a 0 - M + 2 * d)
    {w : ℤ} (hw : (a 1 : ℤ) - a 0 + a 2 - M = 2 * w) :
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => ¬(p.1 + p.2 - S) / 2 % 2 = (w + d) % 2).card +
      (mult (a 2) (a 0) d).card ≤
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => (p.1 + p.2 - S) / 2 % 2 = (w + d) % 2).card := by
  have hM1 : M ≤ |M| := le_abs_self M
  have hM2 : -M ≤ |M| := neg_le_abs M
  have hr1 : (a 2 : ℤ) + a 0 + M ≤ a 1 := by omega
  have hr2 : (a 2 : ℤ) + a 0 - M ≤ a 1 := by omega
  clear hrect hM1 hM2
  refine card_add_le (fun p => (if (p.1 - ((a 1 : ℤ) - a 0)) / 2 % 2 = 0 then p.1 + 2 else p.1 - 2, p.2))
    (fun x => ((a 1 : ℤ) - a 0 + 4 * x.2, (a₅ : ℤ) + a 2 - 2 * x.1)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun x hx => ?_) (fun x hx y hy h => ?_) (fun p hp x hx h => ?_)
  · rw [mem_filter, mem_gridSite] at hp ⊢
    dsimp only
    obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, c5⟩ := hp
    split_ifs <;> omega
  · rw [mem_filter, mem_gridSite] at hp hq
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    obtain ⟨⟨⟨-, -, a3, a4⟩, -⟩, -⟩ := hp
    obtain ⟨⟨⟨-, -, a3', a4'⟩, -⟩, -⟩ := hq
    refine Prod.ext ?_ e2
    split_ifs at e1 <;> omega
  · rw [mem_mult] at hx
    rw [mem_filter, mem_gridSite]
    dsimp only
    omega
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    exact Prod.ext (by omega) (by omega)
  · rw [mem_filter, mem_gridSite] at hp
    rw [mem_mult] at hx
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, c5⟩ := hp
    split_ifs at e1 <;> omega

/-- The excess of one colour of the grid. -/
lemma excess (hmix : (a 2 + a 0) % 2 = 1) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) {P Q : ℕ}
    (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : P % 2 = 0) {S a₅ d : ℕ}
    (hS : (2 * S : ℤ) = a 1 - a 2 - a 0 + M + 2 * d) (h5 : (2 * a₅ : ℤ) = a 1 - a 2 - a 0 - M + 2 * d) :
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => ¬(p.1 + p.2 - S) / 2 % 2 = ((a 1 - a 0 + a 2 - M) / 2 + d) % 2).card +
      (mult P Q d).card ≤
    ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p => (p.1 + p.2 - S) / 2 % 2 = ((a 1 - a 0 + a 2 - M) / 2 + d) % 2).card := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (a 1 : ℤ) - a 0 + a 2 - M = 2 * w := ⟨S - M - d + a 2, by omega⟩
  have hw' : ((a 1 : ℤ) - a 0 + a 2 - M) / 2 = w := by omega
  rw [hw']
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact excess₁ hmix hrect hP hS h5 hw
  · exact excess₂ hmix hrect hP hS h5 hw

/-- The nullity at the physical points. -/
theorem null_lower (hpar : (a 0 + a 1 + a 2 + M) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1)
    (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) {P Q : ℕ}
    (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : P % 2 = 0) (d : ℕ) :
    (mult P Q d).card ≤
      finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)))) := by
  have hM1 : M ≤ |M| := le_abs_self M
  have hM2 : -M ≤ |M| := neg_le_abs M
  obtain ⟨S, hS⟩ : ∃ S : ℕ, (2 * S : ℤ) = a 1 - a 2 - a 0 + M + 2 * d :=
    ⟨((a 1 - a 2 - a 0 + M + 2 * d : ℤ) / 2).toNat, by omega⟩
  obtain ⟨a₅, h5⟩ : ∃ a₅ : ℕ, (2 * a₅ : ℤ) = a 1 - a 2 - a 0 - M + 2 * d :=
    ⟨((a 1 - a 2 - a 0 - M + 2 * d : ℤ) / 2).toNat, by omega⟩
  have hz : ((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d = hParam' S M := by
    have : (2 * S : ℂ) = a 1 - a 2 - a 0 + M + 2 * d := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hS
    unfold hParam'; linear_combination -this / 2
  have e1 := finrank_pencil_blocks (a := a) (S := S) (a₅ := a₅) (M := M) (by omega) 0
  have e2 := nullity_T S a₅ a
  rw [← e1] at e2
  have e0 : (-2 * ((0 : ℝ) : ℂ)) = 0 := by simp
  rw [e0, zero_smul, sub_zero, ← hz] at e2
  have h1 : finrank ℂ ↥(PB a M (2 * S - M) ⊓ LinearMap.ker (op (lM a (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)))) ≤
      finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)))) :=
    Submodule.finrank_mono (inf_le_inf_right _ PB_le)
  refine le_trans ?_ h1
  have e3 := excess hmix hrect hPQ hP hS h5
  have e4 := rank_bip_le (gridMatrix 1 1 S (a 0) (a 1) (a 2) a₅)
    (fun p => ¬(p.1.1 + p.1.2 - S) / 2 % 2 = (((a 1 : ℤ) - a 0 + a 2 - M) / 2 + d) % 2) (fun p q h => by
      refine gridMatrix_eq_zero_of_colour p q ?_
      simp only [gridColour, decide_eq_decide]
      omega)
  have e5 : (univ.filter fun p : gridSite S (a 0) (a 1) (a 2) a₅ =>
      ¬(p.1.1 + p.1.2 - S) / 2 % 2 = (((a 1 : ℤ) - a 0 + a 2 - M) / 2 + d) % 2).card =
      ((gridSite S (a 0) (a 1) (a 2) a₅).filter fun p =>
        ¬(p.1 + p.2 - S) / 2 % 2 = ((a 1 - a 0 + a 2 - M) / 2 + d) % 2).card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨q, h, rfl⟩; exact ⟨q.2, h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨p, h⟩, h', rfl⟩
  rw [e5] at e4
  have e6 := card_filter_add_card_filter_not (s := gridSite S (a 0) (a 1) (a 2) a₅)
    fun p => (p.1 + p.2 - S) / 2 % 2 = (((a 1 : ℤ) - a 0 + a 2 - M) / 2 + d) % 2
  rw [← e6] at e2
  clear e6 e5 e1 h1 hz e0
  generalize finrank ℂ ↥(PB a M (2 * S - M) ⊓ LinearMap.ker (op (lM a (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)))) = X at *
  omega

/-- The dimension of the weight space. -/
lemma dim_rect (hpar : (a 0 + a 1 + a 2 + M) % 2 = 0) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) :
    finrank ℂ ↥(V a M) = (a 0 + 1) * (a 2 + 1) := by
  have hM1 : M ≤ |M| := le_abs_self M
  have hM2 : -M ≤ |M| := neg_le_abs M
  rw [finrank_V, ← card_range (a 0 + 1), ← card_range (a 2 + 1), ← card_product]
  symm
  refine card_bij (fun q _ => ((a 1 : ℤ) - a 0 + 2 * q.1, M - a 2 + 2 * q.2)) (fun q hq => ?_) (fun q _ q' _ h => ?_)
    fun p hp => ?_
  · rw [mem_product, mem_range, mem_range] at hq
    rw [mem_sSite, mem_pairSite]
    dsimp only; omega
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    dsimp only at e1 e2
    exact Prod.ext (by omega) (by omega)
  · rw [mem_sSite, mem_pairSite] at hp
    refine ⟨(((p.1 - (a 1 - a 0)) / 2).toNat, ((p.2 - (M - a 2)) / 2).toNat), ?_, ?_⟩
    · rw [mem_product, mem_range, mem_range]; dsimp only; omega
    · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- The nullity at the reflected points. -/
theorem null_lower_neg (hpar : (a 0 + a 1 + a 2 + M) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1)
    (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) {P Q : ℕ}
    (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : P % 2 = 0) (d : ℕ) :
    (mult P Q d).card ≤
      finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a (-(((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d))))) := by
  have hrect' : (a 2 : ℤ) + a 0 + |-M| ≤ a 1 := by rwa [abs_neg]
  have h1 := null_lower (a := a) (M := -M) (by omega) hmix hrect' hPQ hP d
  have h2 := rank_reflect (a := a) (M := M) (-(((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d))
  have hc : -conj (-(((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)) = ((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d := by
    simp only [map_neg, map_add, map_sub, map_div₀, Complex.conj_natCast, map_one, neg_neg]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  rw [hc] at h2
  have h3 := finrank_map_ker (op (lM a (-(((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d)))) (V a M)
  have h4 := finrank_map_ker (op (lM a (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + d))) (V a (-M))
  rw [dim_rect hpar hrect, h2] at h3
  rw [dim_rect (by omega) hrect', ← h3] at h4
  rwa [Nat.add_left_cancel h4] at h1

/-- The kernels of a regular pencil are independent. -/
lemma sum_null_le (hU : V a M ⊓ LinearMap.ker (op (uT a 2)) = ⊥) (Z : Finset ℂ) :
    ∑ z ∈ Z, finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a z))) ≤ finrank ℂ ↥(V a M) := by
  classical
  let U' : V a M →ₗ[ℂ] V a M := (op (uT a 2)).restrict fun v hv => U_mem hv
  let N' : V a M →ₗ[ℂ] V a M := (op (nM a)).restrict fun v hv => by
    have := lM_mem (a := a) 0 hv
    rwa [lM, zero_smul, zero_add] at this
  have hinj : Function.Injective U' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : op (uT a 2) v.1 = 0 := congrArg Subtype.val hv
    have : v.1 ∈ V a M ⊓ LinearMap.ker (op (uT a 2)) := ⟨v.2, h1⟩
    rw [hU] at this
    exact Subtype.ext this
  let e : V a M ≃ₗ[ℂ] V a M := LinearEquiv.ofInjectiveEndo U' hinj
  have he : ∀ v, e v = U' v := fun v => rfl
  let T : Module.End ℂ (V a M) := e.symm.toLinearMap ∘ₗ N'
  have hT : ∀ z, finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a z))) = finrank ℂ ↥(T.eigenspace (-z)) := by
    intro z
    have h1 : V a M ⊓ LinearMap.ker (op (lM a z)) = (T.eigenspace (-z)).map (V a M).subtype := by
      ext v
      have key : ∀ w : V a M, w ∈ T.eigenspace (-z) ↔ op (lM a z) w.1 = 0 := by
        intro w
        rw [Module.End.mem_eigenspace_iff]
        have h2 : op (lM a z) w.1 = z • (U' w).1 + (N' w).1 := by
          rw [lM, map_add, map_smul]; rfl
        rw [h2]
        change e.symm (N' w) = -z • w ↔ _
        rw [LinearEquiv.symm_apply_eq, map_smul, he]
        constructor
        · intro h; rw [h]; simp
        · intro h
          refine Subtype.ext ?_
          have := eq_neg_of_add_eq_zero_right h
          rw [this]; simp
      constructor
      · rintro ⟨hv, h0⟩; exact ⟨⟨v, hv⟩, (key _).2 h0, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, (key w).1 hw⟩
    rw [h1]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (V a M).subtype_injective _)).symm
  have hind := (Module.End.eigenspaces_iSupIndep T).comp (neg_injective (G := ℂ))
  have key : ∀ Z : Finset ℂ, ∑ z ∈ Z, finrank ℂ ↥(T.eigenspace (-z)) = finrank ℂ ↥(⨆ z ∈ Z, T.eigenspace (-z)) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      have h0 : (⨆ z ∈ (∅ : Finset ℂ), T.eigenspace (-z)) = ⊥ :=
        iSup₂_eq_bot.2 fun z hz => absurd hz (Finset.notMem_empty z)
      rw [h0, finrank_bot, sum_empty]
    | insert z Z hz ih =>
      rw [sum_insert hz, ih, Finset.iSup_insert]
      have h1 : Disjoint (T.eigenspace (-z)) (⨆ z ∈ Z, T.eigenspace (-z)) :=
        hind.disjoint_biSup (x := z) (y := (Z : Set ℂ)) (by simpa using hz)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (T.eigenspace (-z)) (⨆ z ∈ Z, T.eigenspace (-z))
      rw [h1.eq_bot, finrank_bot, add_zero] at h2
      exact h2.symm
  rw [sum_congr rfl fun z _ => hT z, key]
  exact Submodule.finrank_le _

/-- **The arithmetic spectrum.** -/
theorem arith (hbc : (a 0 + a 1) % 2 = 0) (hpar : (a 0 + a 1 + a 2 + M) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1)
    (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1) (hU : V a M ⊓ LinearMap.ker (op (uT a 2)) = ⊥) {P Q : ℕ}
    (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : P % 2 = 0) (z : ℂ) :
    finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a z))) =
        ((range (P + 1) ×ˢ range ((Q + 1) / 2) ×ˢ ({1, -1} : Finset ℤ)).filter fun x =>
          z = x.2.2 * (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + x.1 + 2 * x.2.1)).card ∧
      finrank ℂ ↥(V a M) = (P + 1) * (Q + 1) := by
  classical
  have hdim : finrank ℂ ↥(V a M) = (P + 1) * (Q + 1) := by
    rw [dim_rect hpar hrect]
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  refine ⟨?_, hdim⟩
  set I := range (P + 1) ×ˢ range ((Q + 1) / 2) ×ˢ ({1, -1} : Finset ℤ) with hI
  let f : ℕ × ℕ × ℤ → ℂ := fun x => x.2.2 * (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + x.1 + 2 * x.2.1)
  let c : ℂ → ℕ := fun z => (I.filter fun x => z = f x).card
  let n : ℂ → ℕ := fun z => finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (lM a z)))
  have hQ : Q % 2 = 1 := by rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- the values are real, and the sign decides
  have hreal : ∀ i j : ℕ, ∀ ε : ℤ, f (i, j, ε) = ((ε * (((a 1 : ℝ) - a 2 - a 0) / 2 + 1 + i + 2 * j) : ℝ) : ℂ) := by
    intro i j ε; simp only [f]; push_cast; ring
  have hL : (0 : ℝ) ≤ (a 1 : ℝ) - a 2 - a 0 := by
    have h1 : (a 2 : ℤ) + a 0 ≤ a 1 := by have := abs_nonneg M; omega
    have h2 : (a 2 : ℝ) + a 0 ≤ a 1 := by exact_mod_cast h1
    linarith
  have hinjf : ∀ i j i' j' : ℕ, ∀ ε ε' : ℤ, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) → f (i, j, ε) = f (i', j', ε') →
      ε = ε' ∧ i + 2 * j = i' + 2 * j' := by
    intro i j i' j' ε ε' h1 h2 h
    rw [hreal, hreal] at h
    have h := Complex.ofReal_injective h
    have p1 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have p2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have p3 : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
    have p4 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> push_cast at h
    · refine ⟨rfl, ?_⟩
      have : (i : ℝ) + 2 * j = i' + 2 * j' := by linarith
      exact_mod_cast this
    · exfalso; linarith
    · exfalso; linarith
    · refine ⟨rfl, ?_⟩
      have : (i : ℝ) + 2 * j = i' + 2 * j' := by linarith
      exact_mod_cast this
  have hcn : ∀ z, c z ≤ n z := by
    intro z
    by_cases h0 : (I.filter fun x => z = f x).Nonempty
    swap
    · simp only [c]; rw [not_nonempty_iff_eq_empty.1 h0, card_empty]; exact Nat.zero_le _
    obtain ⟨⟨i, j, ε⟩, hx⟩ := h0
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    simp only [hI, mem_product, mem_insert, mem_singleton] at hx1
    have h1 : c z ≤ (mult P Q (i + 2 * j)).card := by
      refine card_le_card_of_injOn (fun x => (x.1, x.2.1)) (fun y hy => ?_) fun y hy y' hy' h => ?_
      · obtain ⟨y1, y2, ε'⟩ := y
        obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hy)
        simp only [hI, mem_product, mem_insert, mem_singleton] at g1
        have := (hinjf _ _ _ _ _ _ g1.2.2 hx1.2.2 (g2.symm.trans hx2)).2
        rw [mem_coe, mult, mem_filter, mem_product]
        exact ⟨⟨g1.1, g1.2.1⟩, this⟩
      · obtain ⟨y1, y2, ε'⟩ := y
        obtain ⟨y1', y2', ε''⟩ := y'
        obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hy)
        obtain ⟨g1', g2'⟩ := mem_filter.1 (mem_coe.1 hy')
        simp only [hI, mem_product, mem_insert, mem_singleton] at g1 g1'
        have := (hinjf _ _ _ _ _ _ g1.2.2 g1'.2.2 (g2.symm.trans g2')).1
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2, this⟩
    refine h1.trans ?_
    simp only [n]
    rcases hx1.2.2 with rfl | rfl
    · have e : z = ((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + (i + 2 * j : ℕ) := by
        rw [hx2]; simp only [f]; push_cast; ring
      rw [e]
      exact null_lower hpar hmix hrect hPQ hP _
    · have e : z = -(((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + (i + 2 * j : ℕ)) := by
        rw [hx2]; simp only [f]; push_cast; ring
      rw [e]
      exact null_lower_neg hpar hmix hrect hPQ hP _
  let Z : Finset ℂ := insert z (I.image f)
  have h1 : ∑ z ∈ Z, c z = (P + 1) * (Q + 1) := by
    have h2 : I.card = ∑ z ∈ Z, (I.filter fun x => f x = z).card :=
      card_eq_sum_card_fiberwise fun x hx => mem_coe.2 (mem_insert_of_mem (mem_image_of_mem f hx))
    have h3 : I.card = (P + 1) * (Q + 1) := by
      rw [hI, card_product, card_product, card_range, card_range]
      have : ({1, -1} : Finset ℤ).card = 2 := by decide
      rw [this]
      congr 1; omega
    rw [← h3, h2]
    refine sum_congr rfl fun z _ => ?_
    simp only [c, eq_comm]
  have h2 : ∑ z ∈ Z, n z ≤ (P + 1) * (Q + 1) := by rw [← hdim]; exact sum_null_le hU Z
  have h3 := (sum_eq_sum_iff_of_le fun z _ => hcn z).1 (le_antisymm (sum_le_sum fun z _ => hcn z) (h2.trans h1.ge))
  exact (h3 z (mem_insert_self _ _)).symm

end PForm

end ThreeSpin
