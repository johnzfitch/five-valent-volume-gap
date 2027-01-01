/-
The three differences of the pair sums and their signed product, computed from the gaps of the sorted spins; for the lemmas on shapes in
`HearingSpins/Phases.lean`.
-/
import FixedDifferences.Spins

namespace HearingSpins.Shapes

open HalfStrip FixedDifferences

/-- The spins with the gaps `l, h, b`. -/
def spins (x l h b : ℕ) : Fin 4 → ℕ := ![x, x + l, x + l + h, x + l + h + b]

theorem exists_sorted (o : Fin 4 → ℕ) : ∃ (x l h b : ℕ) (π : Equiv.Perm (Fin 4)), ∀ r, o (π r) = spins x l h b r := by
  have hm := Tuple.monotone_sort o
  have h1 := hm (show (0 : Fin 4) ≤ 1 by decide)
  have h2 := hm (show (1 : Fin 4) ≤ 2 by decide)
  have h3 := hm (show (2 : Fin 4) ≤ 3 by decide)
  simp only [Function.comp_apply] at h1 h2 h3
  refine ⟨o (Tuple.sort o 0), o (Tuple.sort o 1) - o (Tuple.sort o 0), o (Tuple.sort o 2) - o (Tuple.sort o 1),
    o (Tuple.sort o 3) - o (Tuple.sort o 2), Tuple.sort o, fun r => ?_⟩
  fin_cases r <;> simp [spins] <;> omega

/-- Three numbers in some order. -/
theorem multiset_three {a b c x y z : ℕ} (h : a = x ∧ b = y ∧ c = z ∨ a = x ∧ b = z ∧ c = y ∨ a = y ∧ b = x ∧ c = z ∨
    a = y ∧ b = z ∧ c = x ∨ a = z ∧ b = x ∧ c = y ∨ a = z ∧ b = y ∧ c = x) : ({a, b, c} : Multiset ℕ) = {x, y, z} := by
  have h1 : ∀ u v w : ℕ, ({u, v, w} : Multiset ℕ) = {v, u, w} := fun u v w => Multiset.cons_swap u v {w}
  have h2 : ∀ u v w : ℕ, ({u, v, w} : Multiset ℕ) = {u, w, v} := fun u v w => congrArg (u ::ₘ ·) (Multiset.cons_swap v w 0)
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · rfl
  · exact h2 ..
  · exact h1 ..
  · rw [h2, h1]
  · rw [h1, h2]
  · rw [h1, h2, h1]

/-- Try the six orders. -/
macro "three" : tactic => `(tactic| first
  | exact multiset_three (Or.inl ⟨by omega, by omega, by omega⟩)
  | exact multiset_three (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  | exact multiset_three (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  | exact multiset_three (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
  | exact multiset_three (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))
  | exact multiset_three (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))))

/-- The three differences do not depend on the order: the pattern of any four numbers, with the first two and the last two paired. -/
theorem pattern_eq {m dn : ℕ} {lam : ℤ} {a b c d : ℕ} (hp : HasPattern m dn lam a b c d) :
    ({2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs} : Multiset ℕ) =
      {((a : ℤ) + b - c - d).natAbs, ((a : ℤ) + c - b - d).natAbs, ((a : ℤ) + d - b - c).natAbs} ∧
      lam * ((2 * m : ℤ) ^ 2 - (dn : ℤ) ^ 2) = ((a : ℤ) + b - c - d) * ((a : ℤ) + c - b - d) * ((a : ℤ) + d - b - c) := by
  obtain ⟨h1, h2, h3⟩ := hp
  constructor
  · rcases (abs_eq (by positivity)).1 h1 with h1 | h1 <;> rcases (abs_eq (by positivity)).1 h2 with h2 | h2 <;> three
  · rw [← h1, ← h2, ← h3, sq_abs, sq_abs]
    ring

/-- The three absolute differences of the pair sums. -/
def absDiffs (o : Fin 4 → ℕ) : Multiset ℕ :=
  {((o 0 : ℤ) + o 1 - o 2 - o 3).natAbs, ((o 0 : ℤ) + o 2 - o 1 - o 3).natAbs, ((o 0 : ℤ) + o 3 - o 1 - o 2).natAbs}

/-- The product of the three signed differences with `o 0` on the first side. -/
def signedProd (o : Fin 4 → ℕ) : ℤ := ((o 0 : ℤ) + o 1 - o 2 - o 3) * ((o 0 : ℤ) + o 2 - o 1 - o 3) * ((o 0 : ℤ) + o 3 - o 1 - o 2)

theorem symmetric_of_swap (o : Fin 4 → ℕ) (x y : Fin 4) (hxy : x < y) :
    absDiffs (o ∘ Equiv.swap x y) = absDiffs o ∧ signedProd (o ∘ Equiv.swap x y) = signedProd o := by
  have h : (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by omega
  have v : ∀ a b r : Fin 4, (o ∘ Equiv.swap a b) r = if r = a then o b else if r = b then o a else o r := fun a b r => by
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> rfl
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> (constructor; · (simp only [absDiffs, v, reduceIte, Fin.reduceEq]; three)) <;>
    (simp only [signedProd, v, reduceIte, Fin.reduceEq]; ring)

theorem symmetric (o : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) : absDiffs (o ∘ π) = absDiffs o ∧ signedProd (o ∘ π) = signedProd o := by
  induction π using Equiv.Perm.swap_induction_on generalizing o with
  | one => exact ⟨rfl, rfl⟩
  | swap_mul f x y hxy ih =>
    have h1 : o ∘ (Equiv.swap x y * f) = (o ∘ Equiv.swap x y) ∘ f := rfl
    have key : absDiffs (o ∘ Equiv.swap x y) = absDiffs o ∧ signedProd (o ∘ Equiv.swap x y) = signedProd o := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact symmetric_of_swap o x y h
      · rw [Equiv.swap_comm]; exact symmetric_of_swap o y x h
    rw [h1]
    exact ⟨(ih _).1.trans key.1, (ih _).2.trans key.2⟩

/-- The differences and the product for a pattern of the sorted spins, in any order. -/
theorem sorted_pattern {m dn : ℕ} {lam : ℤ} {x l h b : ℕ} (π : Equiv.Perm (Fin 4))
    (hp : HasPattern m dn lam (spins x l h b (π 0)) (spins x l h b (π 1)) (spins x l h b (π 2)) (spins x l h b (π 3))) :
    ({2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs} : Multiset ℕ) = {(l - b : ℤ).natAbs, l + b, l + b + 2 * h} ∧
      lam * ((2 * m : ℤ) ^ 2 - (dn : ℤ) ^ 2) = (l + b + 2 * h) * (l + b) * (b - l) := by
  have h1 := pattern_eq hp
  have h2 := symmetric (spins x l h b) π
  simp only [absDiffs, signedProd, Function.comp_apply] at h2
  rw [h1.1, h1.2, h2.1, h2.2]
  simp only [spins, Matrix.cons_val]
  constructor
  · push_cast; three
  · push_cast; ring

/-- A pattern of any four spins, by the gaps of the sorted spins. -/
theorem of_sorted {m dn : ℕ} {lam : ℤ} {o : Fin 4 → ℕ} {x l h b : ℕ} {π : Equiv.Perm (Fin 4)} (hp : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3))
    (e : ∀ r, o (π r) = spins x l h b r) : ({2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs} : Multiset ℕ) = {(l - b : ℤ).natAbs, l + b, l + b + 2 * h} ∧
      lam * ((2 * m : ℤ) ^ 2 - (dn : ℤ) ^ 2) = (l + b + 2 * h) * (l + b) * (b - l) := by
  have e' : ∀ r, o r = spins x l h b (π.symm r) := fun r => by rw [← e, Equiv.apply_symm_apply]
  exact sorted_pattern π.symm (by rw [← e', ← e', ← e', ← e']; exact hp)

theorem prod_of_sorted {m dn : ℕ} {lam : ℤ} {o : Fin 4 → ℕ} {x l h b : ℕ} {π : Equiv.Perm (Fin 4)}
    (hp : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (e : ∀ r, o (π r) = spins x l h b r) :
    lam * ((2 * m : ℤ) ^ 2 - (dn : ℤ) ^ 2) = (l + b + 2 * h) * (l + b) * (b - l) := (of_sorted hp e).2

/-- The middle gap and the two outer gaps, up to their order, from the differences. -/
theorem gaps_of_diffs {m dn m' dn' : ℕ} {lam lam' : ℤ} {o o' : Fin 4 → ℕ} {x l h b x' l' h' b' : ℕ} {π π' : Equiv.Perm (Fin 4)}
    (hp : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (e : ∀ r, o (π r) = spins x l h b r)
    (hp' : HasPattern m' dn' lam' (o' 0) (o' 1) (o' 2) (o' 3)) (e' : ∀ r, o' (π' r) = spins x' l' h' b' r)
    (hd : ({2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs} : Multiset ℕ) = {2 * m' + dn', (2 * m' - dn' : ℤ).natAbs, lam'.natAbs}) :
    h = h' ∧ l + b = l' + b' ∧ ((l = l' ∧ b = b') ∨ (l = b' ∧ b = l')) := by
  rw [(of_sorted hp e).1, (of_sorted hp' e').1] at hd
  have s1 : List.SortedLE [(l - b : ℤ).natAbs, l + b, l + b + 2 * h] := by simp [List.sortedLE_iff_pairwise]; omega
  have s2 : List.SortedLE [(l' - b' : ℤ).natAbs, l' + b', l' + b' + 2 * h'] := by simp [List.sortedLE_iff_pairwise]; omega
  have h1 : [(l - b : ℤ).natAbs, l + b, l + b + 2 * h] = [(l' - b' : ℤ).natAbs, l' + b', l' + b' + 2 * h'] :=
    (Multiset.coe_eq_coe.1 hd).eq_of_pairwise (fun _ _ _ _ => le_antisymm) s1.pairwise s2.pairwise
  simp only [List.cons.injEq, and_true] at h1
  omega

theorem sameShape_of_sorted {o o' : Fin 4 → ℕ} {x l h b x' : ℕ} {π π' : Equiv.Perm (Fin 4)} (e : ∀ r, o (π r) = spins x l h b r)
    (e' : ∀ r, o' (π' r) = spins x' l h b r) : SameShape o o' := by
  refine ⟨(x : ℤ) - x', π'.symm.trans π, fun r => ?_⟩
  have h2 := e' (π'.symm r)
  rw [Equiv.apply_symm_apply] at h2
  rw [Equiv.trans_apply, e, h2]
  generalize π'.symm r = j
  fin_cases j <;> simp [spins] <;> ring

theorem reflected_of_sorted {o o' : Fin 4 → ℕ} {x l h b x' : ℕ} {π π' : Equiv.Perm (Fin 4)} (e : ∀ r, o (π r) = spins x l h b r)
    (e' : ∀ r, o' (π' r) = spins x' b h l r) : ∃ (C : ℤ) (π : Equiv.Perm (Fin 4)), ∀ r, (o (π r) : ℤ) = C - o' r := by
  refine ⟨(x : ℤ) + x' + l + h + b, (π'.symm.trans Fin.revPerm).trans π, fun r => ?_⟩
  have h2 := e' (π'.symm r)
  rw [Equiv.apply_symm_apply] at h2
  rw [Equiv.trans_apply, Equiv.trans_apply, e, h2]
  generalize π'.symm r = j
  fin_cases j <;> simp [spins, Fin.rev] <;> ring

end HearingSpins.Shapes
