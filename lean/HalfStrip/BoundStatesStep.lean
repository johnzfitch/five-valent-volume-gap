/-
The induction step for the bound states, as linear algebra: a real vector space with a semidefinite form `ip`, and ladder operators
`A`, `B` with `A B = H + μ²`, `B A = H' + μ²` and `B = A*`. See section 1 of `CORNER.md`.
-/
import Mathlib

namespace HalfStrip.BoundStates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `u` is an orthonormal family of eigenvectors of `H` for the energies `-(E j)²`, and `H` is nonnegative once these energies are removed. -/
structure Good (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (H : V →ₗ[ℝ] V) (E : ℕ → ℝ) {m : ℕ} (u : Fin m → V) : Prop where
  eig : ∀ j, H (u j) = -(E j ^ 2) • u j
  orth : ∀ i j, ip (u i) (u j) = if i = j then 1 else 0
  pos : ∀ f, 0 ≤ ip (H f) f + ∑ j : Fin m, E j ^ 2 * ip f (u j) ^ 2

/-- Bessel's inequality for a finite orthonormal family and a semidefinite form. -/
theorem bessel (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, ip x y = ip y x) (nonneg : ∀ x, 0 ≤ ip x x) {m : ℕ} (u : Fin m → V)
    (orth : ∀ i j, ip (u i) (u j) = if i = j then 1 else 0) (x : V) : ∑ j, ip x (u j) ^ 2 ≤ ip x x := by
  have h := nonneg (x - ∑ j, ip x (u j) • u j)
  have h1 : ip x (∑ j, ip x (u j) • u j) = ∑ j, ip x (u j) ^ 2 := by
    simp [map_sum, sq]
  have h2 : ip (∑ j, ip x (u j) • u j) (∑ j, ip x (u j) • u j) = ∑ j, ip x (u j) ^ 2 := by
    simp [map_sum, LinearMap.sum_apply, orth, sq]
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h2, symm (∑ j, ip x (u j) • u j) x, h1] at h
  linarith

/-- The induction step: from `H` with `m` bound states to `H'` with `m + 1`. -/
theorem Good.step {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (symm : ∀ x y, ip x y = ip y x) (nonneg : ∀ x, 0 ≤ ip x x)
    {A B H H' : V →ₗ[ℝ] V} {E : ℕ → ℝ} {m : ℕ} (hAB : ∀ x, A (B x) = H x + E m ^ 2 • x) (hBA : ∀ x, B (A x) = H' x + E m ^ 2 • x)
    (adj : ∀ x y, ip (B x) y = ip x (A y)) (hE : ∀ j < m, E j ^ 2 < E m ^ 2) {s : V} (hs : A s = 0) (hs1 : ip s s = 1)
    (hsurj : ∀ f, ip f s = 0 → ∃ g, f = B g) {u : Fin m → V} (hu : Good ip H E u) :
    Good ip H' E (Fin.snoc (fun j => (√(E m ^ 2 - E j ^ 2))⁻¹ • B (u j)) s : Fin (m + 1) → V) := by
  have hpos : ∀ j : Fin m, 0 < E m ^ 2 - E j ^ 2 := fun j => sub_pos.2 (hE j j.2)
  have hHB : ∀ x, H' (B x) = B (H x) := fun x => by
    have h := hBA (B x)
    rw [hAB, map_add, map_smul] at h
    exact (add_right_cancel h).symm
  have hH's : H' s = -(E m ^ 2) • s := by
    have h := hBA s
    rw [hs, map_zero] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h.symm
  have hHsymm : ∀ x y, ip (H x) y = ip x (H y) := fun x y => by
    have h1 : ip (A (B x)) y = ip x (A (B y)) := by rw [symm, ← adj, ← adj, symm]
    rw [hAB, hAB] at h1
    simpa using h1
  have hABu : ∀ j, A (B (u j)) = (E m ^ 2 - E j ^ 2) • u j := fun j => by
    rw [hAB, hu.eig]; module
  have hBs : ∀ x, ip (B x) s = 0 := fun x => by rw [adj, hs, map_zero]
  have hsq : ∀ j : Fin m, (√(E m ^ 2 - E j ^ 2))⁻¹ ^ 2 * (E m ^ 2 - E j ^ 2) = 1 := fun j => by
    rw [inv_pow, Real.sq_sqrt (hpos j).le, inv_mul_cancel₀ (hpos j).ne']
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hH's
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, map_smul, hHB, hu.eig]
      module
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hs1
    · simp [symm s, hBs, (Fin.castSucc_lt_last j).ne']
    · simp [hBs, (Fin.castSucc_lt_last i).ne]
    · simp only [Fin.snoc_castSucc, map_smul, LinearMap.smul_apply, smul_eq_mul, adj, hABu, hu.orth, Fin.castSucc_inj]
      split_ifs with h
      · subst h; linear_combination hsq i
      · simp
  · intro f
    set a := ip f s
    obtain ⟨g, hg⟩ := hsurj (f - a • s) (by simp [a, hs1])
    have hf : f = B g + a • s := by rw [← hg]; abel
    have hfu : ∀ j, ip f (B (u j)) = (E m ^ 2 - E j ^ 2) * ip g (u j) := fun j => by
      rw [hf, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, symm s, hBs, adj, hABu]; simp
    have hform : ip (H' f) f = ip (H g) (H g) + E m ^ 2 * ip (H g) g - E m ^ 2 * a ^ 2 := by
      have h1 : ip (B (H g)) (B g) = ip (H g) (H g) + E m ^ 2 * ip (H g) g := by rw [adj, hAB]; simp
      have h2 : H' f = B (H g) + a • (-(E m ^ 2) • s) := by rw [hf, map_add, map_smul, hHB, hH's]
      rw [h2, hf]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, hBs, symm s (B _), hs1]
      ring
    have hb := bessel ip symm nonneg u hu.orth (H g)
    have hb' : ∑ j : Fin m, ip (H g) (u j) ^ 2 = ∑ j : Fin m, E j ^ 4 * ip g (u j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hHsymm, hu.eig, map_smul, smul_eq_mul]; ring
    have hp := mul_nonneg (sq_nonneg (E m)) (hu.pos g)
    rw [Fin.sum_univ_castSucc, hform]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, map_smul, smul_eq_mul, hfu]
    have hterm : ∑ j : Fin m, E j ^ 2 * ((√(E m ^ 2 - E j ^ 2))⁻¹ * ((E m ^ 2 - E j ^ 2) * ip g (u j))) ^ 2 =
        E m ^ 2 * ∑ j : Fin m, E j ^ 2 * ip g (u j) ^ 2 - ∑ j : Fin m, E j ^ 4 * ip g (u j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination E j ^ 2 * (E m ^ 2 - E j ^ 2) * ip g (u j) ^ 2 * hsq j
    rw [hterm]
    change 0 ≤ _ + (_ + E m ^ 2 * a ^ 2)
    nlinarith

end HalfStrip.BoundStates
