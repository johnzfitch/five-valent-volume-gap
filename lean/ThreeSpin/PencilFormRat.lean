/-
Helpers for `ThreeSpin.PencilForm`: the characteristic polynomial of the column operator of the pencil for a
complex parameter (`cP_node`), by rational continuation from the Stark matrices, and the three-term
recursion of an eigenvector (`cP_zero`).
-/
import UniformGap.FreeRowChain

namespace ThreeSpin

namespace PForm

open Finset Polynomial VolumeGap UniformGap UniformGap.FreeRowAux

/-- The monic polynomials of a zero-diagonal tridiagonal matrix with the link products `s 1, s 2, …`. -/
def cP (s : ℕ → ℂ) (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => x
  | i + 2 => x * cP s x (i + 1) - s (i + 1) * cP s x i

lemma cP_two (s : ℕ → ℂ) (x : ℂ) (i : ℕ) : cP s x (i + 2) = x * cP s x (i + 1) - s (i + 1) * cP s x i := by
  rw [cP]

/-- The link products of the column operator. -/
noncomputable def sY (a : ℕ) (D : ℂ) (i : ℕ) : ℂ :=
  i * (a + 1 - i) * (D + 1 - i - a) * (D + 2 - i) / ((D + 2 - 2 * i) ^ 2 - 1)

lemma cP_real {s : ℕ → ℝ} {t : ℕ → ℂ} (h : ∀ i, t i = s i) (x : ℝ) (i : ℕ) :
    cP t x i = ((monoPoly s i).eval x : ℝ) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [cP]
  | one => simp [cP]
  | more i h0 h1 => rw [cP_two, h0, h1, h, eval_monoPoly_add_two]; push_cast; ring

/-- The denominators. -/
noncomputable def dd (l : ℕ) : ℂ[X] := if l = 0 then 1 else (X + C (2 - 2 * (l : ℂ))) ^ 2 - 1

lemma cP_cleared (a : ℕ) (x : ℂ) (i : ℕ) : ∃ Z : ℂ[X], ∀ D : ℂ, (∀ l < i, (dd l).eval D ≠ 0) →
    Z.eval D = cP (sY a D) x i * ∏ l ∈ range i, (dd l).eval D := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨1, fun D _ => by simp [cP]⟩
  | one => exact ⟨C x, fun D _ => by simp [cP, dd]⟩
  | more i h0 h1 =>
    obtain ⟨Z0, h0⟩ := h0
    obtain ⟨Z1, h1⟩ := h1
    refine ⟨C x * Z1 * dd (i + 1) - C (((i + 1 : ℕ) : ℂ) * (a + 1 - (i + 1 : ℕ))) *
      (X + C (1 - ((i + 1 : ℕ) : ℂ) - a)) * (X + C (2 - ((i + 1 : ℕ) : ℂ))) * Z0 * dd i, fun D hD => ?_⟩
    have e0 := h0 D fun l hl => hD l (by omega)
    have e1 := h1 D fun l hl => hD l (by omega)
    have hd : (dd (i + 1)).eval D = (D + 2 - 2 * ((i + 1 : ℕ) : ℂ)) ^ 2 - 1 := by
      rw [dd, ite_eq_right (by omega)]; simp; ring
    have hd0 := hD (i + 1) (by omega)
    have hs : sY a D (i + 1) * (dd (i + 1)).eval D = ((i + 1 : ℕ) : ℂ) * (a + 1 - (i + 1 : ℕ)) *
        (D + 1 - (i + 1 : ℕ) - a) * (D + 2 - (i + 1 : ℕ)) := by
      rw [sY, ← hd, div_mul_cancel₀ _ hd0]
    simp only [eval_sub, eval_mul, eval_C, eval_add, eval_X]
    rw [prod_range_succ] at e1
    rw [e0, e1, cP_two, prod_range_succ _ (i + 1), prod_range_succ _ i]
    linear_combination ((cP (sY a D) x i * (∏ l ∈ range i, (dd l).eval D) * (dd i).eval D)) * hs

/-- **The polynomial of the column operator is the product over the nodes.** -/
theorem cP_node (a : ℕ) {D : ℂ} (hD : ∀ i : ℕ, 1 ≤ i → i ≤ a → (D + 2 - 2 * i) ^ 2 - 1 ≠ 0) (x : ℝ) :
    cP (sY a D) x (a + 1) = ((∏ k ∈ range (a + 1), (x - starkNode (a + 1) k) : ℝ) : ℂ) := by
  obtain ⟨Z, hZ⟩ := cP_cleared a x (a + 1)
  set c : ℂ := ((∏ k ∈ range (a + 1), (x - starkNode (a + 1) k) : ℝ) : ℂ) with hc
  have hdd : ∀ D : ℂ, ∀ l, 1 ≤ l → (dd l).eval D = (D + 2 - 2 * l) ^ 2 - 1 := fun D l hl => by
    rw [dd, ite_eq_right (by omega)]; simp; ring
  have hdd0 : ∀ D : ℂ, (dd 0).eval D = 1 := fun D => by rw [dd, ite_eq_left rfl]; simp
  have hzero : Z - C c * ∏ l ∈ range (a + 1), dd l = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.infinite_range_of_injective (f := fun m : ℕ => (-2 * m - 2 : ℂ)) fun m m' h => by
        have : (m : ℂ) = m' := by dsimp only at h; linear_combination (-1 / 2 : ℂ) * h
        exact_mod_cast this))
    rintro _ ⟨m, rfl⟩
    have hne : ∀ l < a + 1, (dd l).eval (-2 * m - 2 : ℂ) ≠ 0 := by
      intro l _
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [hdd0]; exact one_ne_zero
      · rw [hdd _ _ hl]
        have h1 : ((-2 * m - 2 + 2 - 2 * l : ℂ)) ^ 2 - 1 = (((2 * m + 2 * l) ^ 2 - 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, Complex.ofReal_ne_zero]
        have h2 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    have h := hZ _ hne
    have hs : ∀ i, sY a (-2 * m - 2) i = ((starkS ((m : ℝ) + (a + 1 : ℕ)) m i : ℝ) : ℂ) := by
      intro i
      rw [sY, starkS, starkSq]
      push_cast
      congr 1 <;> ring
    rw [cP_real hs, monoPoly_eq_prod (a + 1) (Nat.cast_nonneg m) x, ← hc] at h
    change IsRoot _ _
    rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, h, sub_self]
  have hne : ∀ l < a + 1, (dd l).eval D ≠ 0 := by
    intro l hl'
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hdd0]; exact one_ne_zero
    · rw [hdd _ _ hl]; exact hD l hl (by omega)
  have h1 := hZ D hne
  have h2 := congrArg (eval D) hzero
  rw [eval_sub, eval_mul, eval_C, eval_prod, h1, eval_zero, sub_eq_zero] at h2
  exact mul_right_cancel₀ (prod_ne_zero_iff.2 fun l hl => hne l (mem_range.1 hl)) h2

/-- An eigenvector of a tridiagonal matrix is determined by its polynomials. -/
theorem cP_zero {n : ℕ} {lo up : ℕ → ℂ} {x : ℂ} {g : ℕ → ℂ} (hg : g (n + 1) = 0)
    (h0 : x * g 0 = lo 0 * g 1) (h1 : ∀ j, j + 1 ≤ n → x * g (j + 1) = up j * g j + lo (j + 1) * g (j + 2))
    (hlo : ∀ j < n, lo j ≠ 0) (hx : cP (fun i => lo (i - 1) * up (i - 1)) x (n + 1) ≠ 0) :
    ∀ j ≤ n, g j = 0 := by
  have key : ∀ j, j ≤ n + 1 → g j * ∏ i ∈ range j, lo i = cP (fun i => lo (i - 1) * up (i - 1)) x j * g 0 := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => intro _; simp [cP]
    | one => intro _; simp only [cP, prod_range_one]; rw [h0]; ring
    | more i e0 e1 =>
      intro hi
      have a0 := e0 (by omega)
      have a1 := e1 (by omega)
      have a2 := h1 i (by omega)
      rw [cP_two, prod_range_succ, prod_range_succ]
      rw [prod_range_succ] at a1
      simp only [Nat.add_sub_cancel]
      linear_combination x * a1 - lo i * up i * a0 - (∏ i ∈ range i, lo i) * lo i * a2
  have h2 := key (n + 1) le_rfl
  rw [hg, zero_mul] at h2
  have g0 : g 0 = 0 := (mul_eq_zero.1 h2.symm).resolve_left hx
  intro j hj
  have h3 := key j (by omega)
  rw [g0, mul_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_right (prod_ne_zero_iff.2 fun i hi => hlo i (by have := mem_range.1 hi; omega))

end PForm

end ThreeSpin
