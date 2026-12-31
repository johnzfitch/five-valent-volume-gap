/-
"The Three-Spin Limit of the Five-Valent Volume Operator": definitions.

Three spins `A, B, C` are given by their doubles `a, b, c : ℕ`, the weight `M` by its double `M : ℤ`.
A site of the grid of Lemma 2.1 is `p = (2ℓ, 2g)`; in the paper's pairing `(B, C)` with the spectator
`A` the labels `ℓ`, `g` are integers.
-/
import VolumeGap.Operator
import VolumeGap.SharpSlopeFamily

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### FROZEN definitions: the operator -/

/-- The `z`-component of `J_I × J_K`. -/
noncomputable def crossZ (a : Fin 3 → ℕ) (I K : Fin 3) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  spinOn a I 0 * spinOn a K 1 - spinOn a I 1 * spinOn a K 0

/-- `U_z`, the `z`-component of `U = J₁ × J₂ + J₁ × J₃ + J₂ × J₃` on three spins. -/
noncomputable def uz (a : Fin 3 → ℕ) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  crossZ a 0 1 + crossZ a 0 2 + crossZ a 1 2

/-- The space of the vectors of weight `M/2` of three spins. -/
noncomputable def weightSpace (a : Fin 3 → ℕ) (M : ℤ) :
    Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  LinearMap.ker (toEuclideanLin (∑ I, spinOn a I 2) - ((M : ℂ) / 2) • LinearMap.id)

/-- `μ` is an eigenvalue of `U_z` on the weight `M/2`. -/
def IsUzEigenvalue (a : Fin 3 → ℕ) (M : ℤ) (μ : ℝ) : Prop :=
  ∃ ψ ∈ weightSpace a M, ψ ≠ 0 ∧ toEuclideanLin (uz a) ψ = (μ : ℂ) • ψ

/-! ### FROZEN definitions: the grid of the limit -/

/-- The sites `(2ℓ, 2g)`: `|B - C| ≤ ℓ ≤ B + C`, `-A - M ≤ g ≤ A - M`, `|g| ≤ ℓ`. -/
def raySite (b c a : ℕ) (M : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (0 : ℤ) (b + c)) ×ˢ Icc (-(a : ℤ) - M) (a - M)).filter fun p =>
    (b : ℤ) - c ≤ p.1 ∧ (c : ℤ) - b ≤ p.1 ∧ (p.1 - b - c) % 2 = 0 ∧ (p.2 - a - M) % 2 = 0 ∧
      p.2 ≤ p.1 ∧ -p.2 ≤ p.1 ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0

/-- The horizontal link `x_ℓ √(ℓ² - g²)` of (5), at its upper end `(2ℓ, 2g)`. -/
noncomputable def rayX (b c : ℕ) (p : ℤ × ℤ) : ℝ :=
  √(pairLinkSq b c ((p.1 : ℝ) / 2)) * √(((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2)

/-- The vertical link `y_g √((ℓ + g)(ℓ - g + 1))` of (5), at its upper end `(2ℓ, 2g)`. -/
noncomputable def rayY (a : ℕ) (M : ℤ) (p : ℤ × ℤ) : ℝ :=
  √(((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - (p.2 : ℝ) / 2) * ((a : ℝ) / 2 + (M : ℝ) / 2 + (p.2 : ℝ) / 2)) *
    √((((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1))

/-- **Lemma 2.1**, the matrix of `2U_z` on the grid. -/
noncomputable def rayMatrix (b c a : ℕ) (M : ℤ) :
    Matrix (raySite b c a M) (raySite b c a M) ℝ := fun p q => linkKernel (rayX b c) (rayY a M) p q

/-- The sources `S`: the sites with `ℓ + g` odd. -/
def raySource (b c a : ℕ) (M : ℤ) : Finset (ℤ × ℤ) :=
  (raySite b c a M).filter fun p => (p.1 + p.2) / 2 % 2 = 1

/-- The targets `P`: the sites with `ℓ + g` even. -/
def rayTarget (b c a : ℕ) (M : ℤ) : Finset (ℤ × ℤ) :=
  (raySite b c a M).filter fun p => (p.1 + p.2) / 2 % 2 = 0

/-- `h` of Proposition 2.2: the number of the integers `g ∈ [-A - M, A - M]` with `|g| < m = C - B`
and `m + g` odd (here doubled). -/
def rayH (b c a : ℕ) (M : ℤ) : ℕ :=
  ((Icc (-(a : ℤ) - M) (a - M)).filter fun g => g % 2 = 0 ∧ |g| < (c : ℤ) - b ∧
    (((c : ℤ) - b + g) / 2) % 2 = 1).card

/-- The extremal case of Theorem 1.1: the spins `1/2, 1, 1` in any order and `|M| = 1/2`. -/
def RayExtremal (a : Fin 3 → ℕ) (M : ℤ) : Prop :=
  (∃ σ : Equiv.Perm (Fin 3), a ∘ σ = ![1, 2, 2]) ∧ |M| = 1

/-! ### FROZEN definitions: the tests of Sections 4 to 6, with doubled nodes `x = 2u`, `y = 2v` -/

/-- The doubled nodes `-b, -b + 2, …, b`. -/
def nodes (b : ℕ) : Finset ℤ := (Icc (-(b : ℤ)) b).filter fun x => (x - b) % 2 = 0

/-- `W(x) = ∏_{j=1}^m ((b + 2j)² - x²)`, which is `4^m w(x/2)`. -/
def rayW (b m : ℕ) (x : ℤ) : ℚ := ∏ j ∈ Icc 1 m, (((b : ℚ) + 2 * j) ^ 2 - (x : ℚ) ^ 2)

/-- The sum over `u ≠ v` whose maximum over `v` is `R`. -/
def rayR (b m : ℕ) (y : ℤ) : ℚ :=
  ∑ x ∈ (nodes b).erase y, rayW b m x / (((x : ℚ) - y) ^ 2 * rayW b m y)

/-- The binomial weight `Z(y) = binom(a, (a + y)/2)`. -/
def rayZ (a : ℕ) (y : ℤ) : ℚ := (Nat.choose a ((a + y) / 2).toNat : ℚ)

/-- The monic orthogonal polynomials of an even weight `W` on a finite set of nodes, by the recurrence
`P_{i+1} = x P_i - (h_i / h_{i-1}) P_{i-1}`, as functions on the nodes. -/
def monicOP (N : Finset ℤ) (W : ℤ → ℚ) : ℕ → ℤ → ℚ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | i + 2 => fun x => x * monicOP N W (i + 1) x -
      (∑ y ∈ N, W y * monicOP N W (i + 1) y ^ 2) / (∑ y ∈ N, W y * monicOP N W i y ^ 2) *
        monicOP N W i x

/-- The squared norm `h_i` of the monic orthogonal polynomial. -/
def normOP (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : ℚ := ∑ y ∈ N, W y * monicOP N W i y ^ 2

/-- The test (18) in the integer form of Section 6.3, at the degree `r`, for `b = 2B`, `m = C - B`,
`a = 2A`, with the list `t` of real coefficients; `Δ = m n`, `n = B + C + 1`. -/
def ShellTest (b m a r : ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ y ∈ nodes a, ((monicOP (nodes a) (fun x => rayW b m x * rayZ a x) r y : ℚ) : ℝ) =
    ∑ i ∈ range (r / 2 + 1), t i * ((monicOP (nodes b) (rayW b m) i y *
      monicOP (nodes a) (rayZ a) (r - i) y : ℚ) : ℝ)) ∧
  (∑ i ∈ range (r / 2 + 1), ((m : ℝ) + i) * (m + i + 1) * t i ^ 2 *
      ((normOP (nodes b) (rayW b m) i * normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ)) ^ 4 ≤
    ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) ^ 4 *
      ((m : ℝ) * (b + m + 1)) ^ 5 * m ^ 2

/-- The same with all degrees `i ≤ r` allowed, the form (18) and (1.2) of the sharp-slope paper. -/
def ShellTestFull (b m a r : ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ y ∈ nodes a, ((monicOP (nodes a) (fun x => rayW b m x * rayZ a x) r y : ℚ) : ℝ) =
    ∑ i ∈ range (r + 1), t i * ((monicOP (nodes b) (rayW b m) i y *
      monicOP (nodes a) (rayZ a) (r - i) y : ℚ) : ℝ)) ∧
  (∑ i ∈ range (r + 1), ((m : ℝ) + i) * (m + i + 1) * t i ^ 2 *
      ((normOP (nodes b) (rayW b m) i * normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ)) ^ 4 ≤
    ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) ^ 4 *
      ((m : ℝ) * (b + m + 1)) ^ 5 * m ^ 2

/-- The test (15) for `A < B < C`: `(5k - 1)(C(C+1)/2 - A(A+1) - B(B+1)) ≥ C²`, `k = B - A`. -/
def MomentTest (a b c : ℕ) : Prop :=
  ((c : ℚ) / 2) ^ 2 ≤ (5 * (((b : ℚ) - a) / 2) - 1) * ((c : ℚ) / 2 * (c / 2 + 1) / 2 -
    (a : ℚ) / 2 * (a / 2 + 1) - (b : ℚ) / 2 * (b / 2 + 1))

/-- The test (12): `w(0)/w(A) ≤ (3/2) m`. -/
def WedgeTest (a b m : ℕ) : Prop := rayW b m 0 ≤ 3 / 2 * m * rayW b m a

/-- The test by (11): `(R + 1/4)/(2m + 1) < 16/25`. -/
def RowTest (a b m : ℕ) : Prop :=
  ∀ y ∈ nodes a, (rayR b m y + 1 / 4) / (2 * m + 1) < 16 / 25

/-- The finite calculation of Section 6.3 (the program `shells.py`), as a proposition: every candidate
with `2A ≤ 40` passes one of the four tests. It is a hypothesis of `three_spin_small` below. -/
def FiniteShells : Prop :=
  ∀ a b m : ℕ, 1 ≤ a → a ≤ 40 → a + 2 ≤ b → 2 * b < a ^ 2 → b % 2 = a % 2 → 3 ≤ m → m < b →
    MomentTest a b (b + 2 * m) ∨ WedgeTest a b m ∨ RowTest a b m ∨
      ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest b m a r fun i => (t i : ℝ)

end ThreeSpin
