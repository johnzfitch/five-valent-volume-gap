/-
The two matrices of the example in coordinates, and their characteristic polynomials.
-/
import VolumeGap.Grid

namespace AngularModes.Mat

open VolumeGap Matrix Polynomial

theorem charpoly_eq_of_eval {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {p : ℝ[X]} (h : ∀ x : ℝ, (Matrix.scalar (Fin n) x - M).det = p.eval x) :
    M.charpoly = p :=
  Polynomial.funext fun x => by rw [← h, Matrix.eval_charpoly]

theorem charpoly_five (a b c d e : ℝ) :
    (!![0, 0, 0, a, 0; 0, 0, 0, b, c; 0, 0, 0, d, e; a, b, d, 0, 0; 0, c, e, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ).charpoly =
      X * (X ^ 4 - C (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) * X ^ 2 +
        C (a ^ 2 * c ^ 2 + a ^ 2 * e ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2 - 2 * b * c * d * e)) := by
  refine charpoly_eq_of_eval fun x => ?_
  have h : Matrix.scalar (Fin 5) x - !![0, 0, 0, a, 0; 0, 0, 0, b, c; 0, 0, 0, d, e; a, b, d, 0, 0; 0, c, e, 0, 0] =
      !![x, 0, 0, -a, 0; 0, x, 0, -b, -c; 0, 0, x, -d, -e; -a, -b, -d, x, 0; 0, -c, -e, 0, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem charpoly_six (a b c d e g : ℝ) :
    (!![0, 0, 0, a, 0, 0; 0, 0, 0, b, c, 0; 0, 0, 0, d, e, g; a, b, d, 0, 0, 0; 0, c, e, 0, 0, 0; 0, 0, g, 0, 0, 0] :
      Matrix (Fin 6) (Fin 6) ℝ).charpoly =
      X ^ 6 - C (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + g ^ 2) * X ^ 4 +
        C (a ^ 2 * c ^ 2 + a ^ 2 * e ^ 2 + a ^ 2 * g ^ 2 + b ^ 2 * e ^ 2 + b ^ 2 * g ^ 2 + c ^ 2 * d ^ 2 + c ^ 2 * g ^ 2 -
          2 * b * c * d * e) * X ^ 2 - C (a ^ 2 * c ^ 2 * g ^ 2) := by
  refine charpoly_eq_of_eval fun x => ?_
  have h : Matrix.scalar (Fin 6) x - !![0, 0, 0, a, 0, 0; 0, 0, 0, b, c, 0; 0, 0, 0, d, e, g; a, b, d, 0, 0, 0; 0, c, e, 0, 0, 0; 0, 0, g, 0, 0, 0] =
      !![x, 0, 0, -a, 0, 0; 0, x, 0, -b, -c, 0; 0, 0, x, -d, -e, -g; -a, -b, -d, x, 0, 0; 0, -c, -e, 0, x, 0; 0, 0, -g, 0, 0, x] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem sites_one {p : ℤ × ℤ} : p ∈ gridSite 3 2 2 1 2 ↔ p = (0, 3) ∨ p = (2, 1) ∨ p = (4, 3) ∨ p = (2, 3) ∨ p = (4, 1) := by
  obtain ⟨b, c⟩ := p
  rw [mem_gridSite]
  simp only [Prod.mk.injEq]
  omega

theorem sites_three {p : ℤ × ℤ} :
    p ∈ gridSite 3 3 3 1 2 ↔ p = (0, 3) ∨ p = (2, 1) ∨ p = (4, 3) ∨ p = (2, 3) ∨ p = (4, 1) ∨ p = (6, 3) := by
  obtain ⟨b, c⟩ := p
  rw [mem_gridSite]
  simp only [Prod.mk.injEq]
  omega

def pt : Fin 6 → ℤ × ℤ := ![(0, 3), (2, 1), (4, 3), (2, 3), (4, 1), (6, 3)]

theorem pt_injective : Function.Injective pt := by decide

noncomputable def eOne : Fin 5 ≃ gridSite 3 2 2 1 2 :=
  Equiv.ofBijective (fun i => ⟨pt i.castSucc, sites_one.2 (by fin_cases i <;> simp [pt])⟩)
    ⟨fun i j h => Fin.castSucc_injective _ (pt_injective (congrArg Subtype.val h)), fun ⟨p, hp⟩ => by
      rcases sites_one.1 hp with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]⟩

noncomputable def eThree : Fin 6 ≃ gridSite 3 3 3 1 2 :=
  Equiv.ofBijective (fun i => ⟨pt i, sites_three.2 (by fin_cases i <;> simp [pt])⟩)
    ⟨fun i j h => pt_injective (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      rcases sites_three.1 hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]⟩

theorem matrix_one : (gridMatrix 2 2 3 2 2 1 2).submatrix eOne eOne =
    !![0, 0, 0, 2 * gridX 3 2 2 (2, 3), 0; 0, 0, 0, 2 * gridD 3 1 2 (2, 3), 2 * gridX 3 2 2 (4, 1);
      0, 0, 0, 2 * gridX 3 2 2 (4, 3), 2 * gridD 3 1 2 (4, 3);
      2 * gridX 3 2 2 (2, 3), 2 * gridD 3 1 2 (2, 3), 2 * gridX 3 2 2 (4, 3), 0, 0;
      0, 2 * gridX 3 2 2 (4, 1), 2 * gridD 3 1 2 (4, 3), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gridMatrix, gridEntry, linkKernel, eOne, pt]

theorem matrix_three : (gridMatrix 2 2 3 3 3 1 2).submatrix eThree eThree =
    !![0, 0, 0, 2 * gridX 3 3 3 (2, 3), 0, 0; 0, 0, 0, 2 * gridD 3 1 2 (2, 3), 2 * gridX 3 3 3 (4, 1), 0;
      0, 0, 0, 2 * gridX 3 3 3 (4, 3), 2 * gridD 3 1 2 (4, 3), 2 * gridX 3 3 3 (6, 3);
      2 * gridX 3 3 3 (2, 3), 2 * gridD 3 1 2 (2, 3), 2 * gridX 3 3 3 (4, 3), 0, 0, 0;
      0, 2 * gridX 3 3 3 (4, 1), 2 * gridD 3 1 2 (4, 3), 0, 0, 0; 0, 0, 2 * gridX 3 3 3 (6, 3), 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gridMatrix, gridEntry, linkKernel, eThree, pt]

theorem gridX_nonneg (S a b : ℕ) (p : ℤ × ℤ) : 0 ≤ 2 * gridX S a b p := by unfold gridX; positivity
theorem gridD_nonneg (S a b : ℕ) (p : ℤ × ℤ) : 0 ≤ 2 * gridD S a b p := by unfold gridD; positivity

local macro "link" : tactic => `(tactic| (
  simp only [gridX, gridD, pairLinkSq, gridF, gridG]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num))

theorem charpoly_one : (gridMatrix 2 2 3 2 2 1 2).charpoly = X * (X ^ 4 - C 720 * X ^ 2 + C 37120) := by
  have h : (gridMatrix 2 2 3 2 2 1 2).charpoly = ((gridMatrix 2 2 3 2 2 1 2).submatrix eOne eOne).charpoly :=
    (Matrix.charpoly_reindex eOne.symm (gridMatrix 2 2 3 2 2 1 2)).symm
  rw [h, matrix_one, charpoly_five]
  have ha : (2 * gridX 3 2 2 (2, 3)) ^ 2 = 160 := by link
  have hb : (2 * gridD 3 1 2 (2, 3)) ^ 2 = 80 := by link
  have hc : (2 * gridX 3 2 2 (4, 1)) ^ 2 = 80 := by link
  have hd : (2 * gridX 3 2 2 (4, 3)) ^ 2 = 256 := by link
  have he : (2 * gridD 3 1 2 (4, 3)) ^ 2 = 144 := by link
  have hp : 2 * (2 * gridD 3 1 2 (2, 3)) * (2 * gridX 3 2 2 (4, 1)) * (2 * gridX 3 2 2 (4, 3)) * (2 * gridD 3 1 2 (4, 3)) = 30720 := by
    have h1 := gridX_nonneg 3 2 2 (4, 1)
    have h2 := gridX_nonneg 3 2 2 (4, 3)
    have h3 := gridD_nonneg 3 1 2 (2, 3)
    have h4 := gridD_nonneg 3 1 2 (4, 3)
    refine (sq_eq_sq₀ (by positivity) (by norm_num)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow 2 (2 * gridD 3 1 2 (2, 3)), hb, hc, hd, he]
    norm_num
  rw [hp, ha, hb, hc, hd, he]
  norm_num

theorem charpoly_three : (gridMatrix 2 2 3 3 3 1 2).charpoly = X ^ 6 - C 1784 * X ^ 4 + C 416016 * X ^ 2 - C 26127360 := by
  have h : (gridMatrix 2 2 3 3 3 1 2).charpoly = ((gridMatrix 2 2 3 3 3 1 2).submatrix eThree eThree).charpoly :=
    (Matrix.charpoly_reindex eThree.symm (gridMatrix 2 2 3 3 3 1 2)).symm
  rw [h, matrix_three, charpoly_six]
  have ha : (2 * gridX 3 3 3 (2, 3)) ^ 2 = 300 := by link
  have hb : (2 * gridD 3 1 2 (2, 3)) ^ 2 = 80 := by link
  have hc : (2 * gridX 3 3 3 (4, 1)) ^ 2 = 192 := by link
  have hd : (2 * gridX 3 3 3 (4, 3)) ^ 2 = 3072 / 5 := by link
  have he : (2 * gridD 3 1 2 (4, 3)) ^ 2 = 144 := by link
  have hg : (2 * gridX 3 3 3 (6, 3)) ^ 2 = 2268 / 5 := by link
  have hp : 2 * (2 * gridD 3 1 2 (2, 3)) * (2 * gridX 3 3 3 (4, 1)) * (2 * gridX 3 3 3 (4, 3)) * (2 * gridD 3 1 2 (4, 3)) = 73728 := by
    have h1 := gridX_nonneg 3 3 3 (4, 1)
    have h2 := gridX_nonneg 3 3 3 (4, 3)
    have h3 := gridD_nonneg 3 1 2 (2, 3)
    have h4 := gridD_nonneg 3 1 2 (4, 3)
    refine (sq_eq_sq₀ (by positivity) (by norm_num)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow 2 (2 * gridD 3 1 2 (2, 3)), hb, hc, hd, he]
    norm_num
  rw [hp, ha, hb, hc, hd, he, hg]
  norm_num

end AngularModes.Mat
