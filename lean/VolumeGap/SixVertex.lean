/-
Six-valent vertex: the signs of the tangents of Section 8 and the elimination of the edge 6
(equation (3) at valence six) on the invariant space.
-/
import VolumeGap.NormalFormAlgebra

namespace VolumeGap

open Matrix Finset

/-- The tangents of Section 8 (a copy of `sixTangent`). -/
def sixTan : Fin 6 → Fin 3 → ℤ :=
  ![![-1, 2, -3], ![-2, 4, 1], ![2, -1, -4], ![-3, 1, 4], ![-4, 3, 3], ![-2, -3, 2]]

/-- The sign of three of the tangents (a copy of `sixSign`). -/
def sixSgn (I K L : Fin 6) : ℤ := (Matrix.det ![sixTan I, sixTan K, sixTan L]).sign

lemma sixSgn_ne : ∀ I K L : Fin 6, I < K → K < L → sixSgn I K L ≠ 0 := by
  simp only [sixSgn]
  decide +kernel

lemma sixSgn_table :
    sixSgn 0 1 2 = 1 ∧
    sixSgn 0 1 3 = -1 ∧
    sixSgn 0 1 4 = -1 ∧
    sixSgn 0 1 5 = -1 ∧
    sixSgn 0 2 3 = 1 ∧
    sixSgn 0 2 4 = 1 ∧
    sixSgn 0 2 5 = 1 ∧
    sixSgn 0 3 4 = 1 ∧
    sixSgn 0 3 5 = -1 ∧
    sixSgn 0 4 5 = -1 ∧
    sixSgn 1 2 3 = 1 ∧
    sixSgn 1 2 4 = 1 ∧
    sixSgn 1 2 5 = 1 ∧
    sixSgn 1 3 4 = -1 ∧
    sixSgn 1 3 5 = -1 ∧
    sixSgn 1 4 5 = -1 ∧
    sixSgn 2 3 4 = 1 ∧
    sixSgn 2 3 5 = -1 ∧
    sixSgn 2 4 5 = -1 ∧
    sixSgn 3 4 5 = 1 := by
  simp only [sixSgn]
  decide +kernel

theorem six_reduce (a : Fin 6 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (volumeQ a fun I K L => (sixSgn I K L : ℝ)) ψ =
      toEuclideanLin ((-8 * Complex.I) • (tripleProduct a 0 1 2 - tripleProduct a 1 3 4)) ψ := by
  have closure : ∀ I K : Fin 6, I ≠ K → _ := fun I K h => sum_tripleProduct_ne (a := a) h hψ
  have c01 := closure 0 1 (by decide)
  have c02 := closure 0 2 (by decide)
  have c03 := closure 0 3 (by decide)
  have c04 := closure 0 4 (by decide)
  have c12 := closure 1 2 (by decide)
  have c13 := closure 1 3 (by decide)
  have c14 := closure 1 4 (by decide)
  have c23 := closure 2 3 (by decide)
  have c24 := closure 2 4 (by decide)
  have c34 := closure 3 4 (by decide)
  simp only [Fin.sum_univ_six] at c01 c02 c03 c04 c12 c13 c14 c23 c24 c34
  rw [tripleProduct_swap a (show (2 : Fin 6) ≠ 1 by decide)] at c02
  rw [tripleProduct_swap a (show (3 : Fin 6) ≠ 1 by decide),
    tripleProduct_swap a (show (3 : Fin 6) ≠ 2 by decide)] at c03
  rw [tripleProduct_swap a (show (4 : Fin 6) ≠ 1 by decide),
    tripleProduct_swap a (show (4 : Fin 6) ≠ 2 by decide),
    tripleProduct_swap a (show (4 : Fin 6) ≠ 3 by decide)] at c04
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 1 by decide) (show (0 : Fin 6) ≠ 2 by decide)] at c12
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 1 by decide) (show (0 : Fin 6) ≠ 3 by decide),
    tripleProduct_swap a (show (3 : Fin 6) ≠ 2 by decide)] at c13
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 1 by decide) (show (0 : Fin 6) ≠ 4 by decide),
    tripleProduct_swap a (show (4 : Fin 6) ≠ 2 by decide),
    tripleProduct_swap a (show (4 : Fin 6) ≠ 3 by decide)] at c14
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 2 by decide) (show (0 : Fin 6) ≠ 3 by decide),
    ← tripleProduct_cycle a (show (1 : Fin 6) ≠ 2 by decide) (show (1 : Fin 6) ≠ 3 by decide)] at c23
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 2 by decide) (show (0 : Fin 6) ≠ 4 by decide),
    ← tripleProduct_cycle a (show (1 : Fin 6) ≠ 2 by decide) (show (1 : Fin 6) ≠ 4 by decide),
    tripleProduct_swap a (show (4 : Fin 6) ≠ 3 by decide)] at c24
  rw [← tripleProduct_cycle a (show (0 : Fin 6) ≠ 3 by decide) (show (0 : Fin 6) ≠ 4 by decide),
    ← tripleProduct_cycle a (show (1 : Fin 6) ≠ 3 by decide) (show (1 : Fin 6) ≠ 4 by decide),
    ← tripleProduct_cycle a (show (2 : Fin 6) ≠ 3 by decide) (show (2 : Fin 6) ≠ 4 by decide)] at c34
  simp at c01 c02 c03 c04 c12 c13 c14 c23 c24 c34
  have hQ : volumeQ a (fun I K L => (sixSgn I K L : ℝ)) = (-4 * Complex.I) •
      ((1 : ℂ) • tripleProduct a 0 1 2 +
        (-1 : ℂ) • tripleProduct a 0 1 3 +
        (-1 : ℂ) • tripleProduct a 0 1 4 +
        (-1 : ℂ) • tripleProduct a 0 1 5 +
        (1 : ℂ) • tripleProduct a 0 2 3 +
        (1 : ℂ) • tripleProduct a 0 2 4 +
        (1 : ℂ) • tripleProduct a 0 2 5 +
        (1 : ℂ) • tripleProduct a 0 3 4 +
        (-1 : ℂ) • tripleProduct a 0 3 5 +
        (-1 : ℂ) • tripleProduct a 0 4 5 +
        (1 : ℂ) • tripleProduct a 1 2 3 +
        (1 : ℂ) • tripleProduct a 1 2 4 +
        (1 : ℂ) • tripleProduct a 1 2 5 +
        (-1 : ℂ) • tripleProduct a 1 3 4 +
        (-1 : ℂ) • tripleProduct a 1 3 5 +
        (-1 : ℂ) • tripleProduct a 1 4 5 +
        (1 : ℂ) • tripleProduct a 2 3 4 +
        (-1 : ℂ) • tripleProduct a 2 3 5 +
        (-1 : ℂ) • tripleProduct a 2 4 5 +
        (1 : ℂ) • tripleProduct a 3 4 5) := by
    obtain ⟨t012, t013, t014, t015, t023, t024, t025, t034, t035, t045, t123, t124, t125, t134, t135, t145, t234, t235, t245, t345⟩ := sixSgn_table
    simp [volumeQ, Fin.sum_univ_six, t012, t013, t014, t015, t023, t024, t025, t034, t035, t045, t123, t124, t125, t134, t135, t145, t234, t235, t245, t345]
    module
  rw [hQ]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  linear_combination (norm := module)
    ((-4 * Complex.I) * (-1 : ℂ)) • c01 +
    ((-4 * Complex.I) * (1 : ℂ)) • c02 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c03 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c04 +
    ((-4 * Complex.I) * (1 : ℂ)) • c12 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c13 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c14 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c23 +
    ((-4 * Complex.I) * (-1 : ℂ)) • c24 +
    ((-4 * Complex.I) * (1 : ℂ)) • c34

end VolumeGap
