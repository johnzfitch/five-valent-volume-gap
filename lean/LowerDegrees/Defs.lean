/-
"The Cost of Lower Degrees in the Five-Spin Problem": definitions.

Doubled labels as in `ThreeSpin/Defs.lean` and `SharpSlope/Defs.lean`: `a = 2A`, `b = 2B`, `m = C - B`,
`d = 2D`. The grids of nodes are doubled and the weights are rescaled by constants; orthonormal
polynomials enter only through ratios that do not see either change.
-/
import SharpSlope.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

/-! ### FROZEN definitions: the layered minimum -/

/-- The orthonormal polynomial of degree `i` of the weight `W` on the nodes `N`, at `y`. -/
noncomputable def orthoOP (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (y : ℤ) : ℝ :=
  ((monicOP N W i y : ℚ) : ℝ) / √((normOP N W i : ℚ) : ℝ)

/-- `ω_i = (m + i)(m + i + 1)`. -/
def omega (m i : ℕ) : ℝ := ((m : ℝ) + i) * (m + i + 1)

/-- The constraint of (1): `F_r = √(2B + 1) ∑_{l < L} ∑_{i ≤ r - 2l} x_{i,l} P_i Q_{r-i-2l}` on the smaller
grid. The layers with `2l > r` are empty. -/
def LayerFeasible (b m a r L : ℕ) (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ y ∈ nodes a, orthoOP (nodes a) (fun s => rayW b m s * rayZ a s) r y =
    ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
      √((b : ℝ) + 1) * x i l * orthoOP (nodes b) (rayW b m) i y *
        orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y

/-- The cost of (1). -/
noncomputable def layerCost (m r L : ℕ) (x : ℕ → ℕ → ℝ) : ℝ :=
  ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), omega m i * x i l ^ 2

/-- `E_L(r)`, the minimum of (1). `E_∞(r)` is `E_{r+1}(r)`, since all layers are then present. -/
noncomputable def layerMin (b m a r L : ℕ) : ℝ :=
  sInf {e | ∃ x, LayerFeasible b m a r L x ∧ e = layerCost m r L x}

/-- `N_r = B / (√(C² - (A + 1/2)²) + |r - A - 1/2|)`. -/
noncomputable def layerScale (b m a r : ℕ) : ℝ :=
  ((b : ℝ) / 2) / (√(((b : ℝ) / 2 + m) ^ 2 - ((a + 1 : ℝ) / 2) ^ 2) + |(r : ℝ) - (a + 1) / 2|)

/-- The parameters of the paper: `0 < A < B`, `A ≡ B` modulo one, `0 ≤ r ≤ 2A`. -/
def Admissible (b a r : ℕ) : Prop := 1 ≤ a ∧ a < b ∧ (b - a) % 2 = 0 ∧ r ≤ a

/-! ### FROZEN definitions: the limit problem on the disk (Proposition 5.1) -/

/-- `d_j = (m + 1/2)_j / j!`. -/
noncomputable def diskD (m j : ℕ) : ℝ := (∏ k ∈ range j, ((m : ℝ) + 1 / 2 + k)) / j.factorial

/-- `c_i = √((i + λ) i! / (λ (2λ)_i))`, `λ = m + 1/2`. -/
noncomputable def diskC (m i : ℕ) : ℝ :=
  √(((i : ℝ) + m + 1 / 2) * i.factorial / (((m : ℝ) + 1 / 2) * ∏ k ∈ range i, (2 * (m : ℝ) + 1 + k)))

/-- `M = (1/2) ∫_{-1}^1 (1 - y²)^m dy`. -/
noncomputable def diskM (m : ℕ) : ℝ := 1 / 2 * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ m

/-- The coefficient of `z^n` in `Θ_i(z) = (1 - z)^m ℋ_i(z) / (2^m √(M ω_i))`,
`ℋ_i(z) = c_i ∑_{j ≤ i} d_j d_{i-j} z^j`. -/
noncomputable def diskTheta (m i n : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), (-1) ^ k * (m.choose k : ℝ) *
    (if n - k ≤ i then diskC m i * diskD m (n - k) * diskD m (i - (n - k)) else 0)) /
      (2 ^ m * √(diskM m * omega m i))

/-- `∑_i Θ_i f_i = 1` on the disk, coefficient by coefficient; `f i l` is the coefficient of `z^l` in `f_i`.
The coefficients are real: the real part of a feasible complex array is feasible and does not cost
more. -/
def DiskFeasible (m : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ n, HasSum (fun i => ∑ j ∈ range (n + 1), diskTheta m i j * f i (n - j)) (if n = 0 then 1 else 0)

/-- `ℰ_m`, the minimum of `∑_i ‖f_i‖²` in `H²`. -/
noncomputable def diskMin (m : ℕ) : ℝ :=
  sInf {e | ∃ f, DiskFeasible m f ∧ HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) e}

/-! ### FROZEN definitions: the certificates of Section 8 for `m = 1` -/

/-- `d_j = (3/2)_j / j!` as a rational number. -/
def certD (j : ℕ) : ℚ := (∏ k ∈ range j, ((3 : ℚ) / 2 + k)) / j.factorial

/-- `B_{ij} = d_j d_{i-j} / (2 (i + 1)(i + 2))`, zero past the degree. -/
def certB (i j : ℕ) : ℚ := if j ≤ i then certD j * certD (i - j) / (2 * (i + 1) * (i + 2)) else 0

/-- The lower bound of Section 8 for the dual vector `y_0, …, y_b`, with the first `I + 1` rows. -/
def certLower (b I : ℕ) (y : ℕ → ℚ) : ℚ :=
  2 * ∑ j ∈ range (b + 1), y j -
    ∑ i ∈ range (I + 1), (2 * (i : ℚ) + 3) *
      ∑ l ∈ range (b + 1), (∑ j ∈ range (b - l + 1), certB i j * y (j + l)) ^ 2 -
    2 / (3 * ((I : ℚ) + 2)) * ∑ l ∈ range (b + 1), (∑ j ∈ range (b - l + 1), certD j * |y (j + l)|) ^ 2

/-- `T_{i,l} = 2i³/(i + l)²` for `i ≥ 1`. -/
def certT (i l : ℕ) : ℚ := if i = 0 then 0 else 2 * (i : ℚ) ^ 3 / ((i : ℚ) + l) ^ 2

/-- The reference solution `X_{i,l}`. -/
def certX (i l : ℕ) : ℚ :=
  (if l = 0 then 1 else 0) + certT i l + (if l = 0 then 0 else certT i (l - 1)) -
    (if i = 0 then 0 else ((i : ℚ) + 2) / (i + 1 / 2) * certT (i - 1) l) -
    (if l = 0 then 0 else ((i : ℚ) + 1) / (i + 5 / 2) * certT (i + 1) (l - 1))

/-- The trial entries `x_{i,l} = (2i + 3) ∑_{j ≤ i} B_{ij} t_{j+l}`. -/
def certx (t : ℕ → ℚ) (i l : ℕ) : ℚ := (2 * (i : ℚ) + 3) * ∑ j ∈ range (i + 1), certB i j * t (j + l)

/-- `V = ∑_{i+l ≤ H} x_{i,l}² / (2i + 3)`. -/
def certV (H : ℕ) (t : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range (H + 1), ∑ l ∈ range (H - i + 1), certx t i l ^ 2 / (2 * i + 3)

/-- The squared norm of `e(z) = ∑_{i+l ≤ H} (X_{i,l} - x_{i,l}) z^l B_i(z)`. -/
def certE (H : ℕ) (t : ℕ → ℚ) : ℚ :=
  ∑ n ∈ range (H + 1), (∑ l ∈ range (n + 1), ∑ i ∈ range (H - l + 1),
    (certX i l - certx t i l) * certB i (n - l)) ^ 2

/-- The upper bound of Section 8. -/
noncomputable def certUpper (H : ℕ) (t : ℕ → ℚ) : ℝ :=
  (√(certV H t : ℝ) + 4 * √(certE H t : ℝ) / √3) ^ 2 + 5 / H

/-- **The two certificates of Section 8** (`disk.py`, `lower.txt`, `upper.txt`), as a proposition. -/
def DiskCertificates : Prop :=
  (∃ y, 2471 / 1000 < certLower 192 8192 y) ∧ ∃ t, certUpper 1280 t < 2485 / 1000

end LowerDegrees
