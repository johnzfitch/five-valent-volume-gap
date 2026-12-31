/-
Appendix H of "The Volume Gap at Five-Valent Vertices": the definitions between Proposition H.1 and Lemma H.4.
The signs that the paper leaves open are a parameter `s : Signs`, over which every statement quantifies.
Rows: `true` is `c₊`, `false` is `c₋`. A site is `(ρ, i, side)` with side `false` for `L`, `true` for `R`.
-/
import VolumeGap.SixLinks

namespace VolumeGap.AppH

open Matrix Finset

/-! ### The entries -/

/-- `|α_±(i)|` of Proposition H.1. -/
noncomputable def alpha (n : ℕ) (ρ : Bool) (i : ℕ) : ℝ :=
  if ρ then √(((n : ℝ) + 1 - i) / (2 * n + 4)) else √(((n : ℝ) + 2 + i) * i / (n * (2 * i + 2)))

/-- `|β_±(i)|` of Proposition H.1. -/
noncomputable def beta (n : ℕ) (ρ : Bool) (i : ℕ) : ℝ :=
  if ρ then √(((n : ℝ) + 3 + i) / (2 * n + 4)) else √(((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)))

/-- `y_h = ¼ √((n+1-h)(n+2+h)h(h+1))`. -/
noncomputable def yh (n h : ℕ) : ℝ := 1 / 4 * √(((n : ℝ) + 1 - h) * (n + 2 + h) * h * (h + 1))

/-- `x = ¼ √(n(n+2))`. -/
noncomputable def xh (n : ℕ) : ℝ := 1 / 4 * √((n : ℝ) * (n + 2))

/-- A choice of the signs that Proposition H.1 leaves open: those of the two components of `u_±(i)` and
those of the links of `Y`. -/
structure Signs where
  a : Bool → ℕ → ℤˣ
  b : Bool → ℕ → ℤˣ
  y : Bool → ℕ → ℤˣ

variable (n : ℕ) (s : Signs)

/-- The component `±|α_ρ(i)|` of `u_ρ(i)`. -/
noncomputable def uA (ρ : Bool) (i : ℕ) : ℝ := ((s.a ρ i : ℤ) : ℝ) * alpha n ρ i
/-- The component `±|β_ρ(i)|` of `u_ρ(i)`. -/
noncomputable def uB (ρ : Bool) (i : ℕ) : ℝ := ((s.b ρ i : ℤ) : ℝ) * beta n ρ i
/-- The link `±y_h` in the row `ρ`. -/
noncomputable def dY (ρ : Bool) (h : ℕ) : ℝ := ((s.y ρ h : ℤ) : ℝ) * yh n h

/-! ### The matrices -/

/-- The sites that exist; `L₋(0)` and `R₋(n)` do not. -/
abbrev Site (n : ℕ) : Type := {p : SixSite // SixValid n p}

instance : Fintype (Site n) :=
  Fintype.subtype ((sixBox n).filter (SixValid n)) fun _ =>
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨IsSixBasis.mem_box h, h⟩⟩

/-- The vector `u_ρ(i) = ±|α_ρ| L_ρ(i) ± |β_ρ| R_ρ(i)`. -/
noncomputable def uVec (ρ : Bool) (i : ℕ) : Site n → ℝ := fun p =>
  if p.1.1 = ρ ∧ p.1.2.1 = i then (if p.1.2.2 then uB n s ρ i else uA n s ρ i) else 0

/-- `X_r = ∑_i x (u₊(i) u₋(i)ᵀ - u₋(i) u₊(i)ᵀ)`. -/
noncomputable def ladX : Matrix (Site n) (Site n) ℝ :=
  ∑ i ∈ range (n + 1), xh n • (vecMulVec (uVec n s true i) (uVec n s false i) -
    vecMulVec (uVec n s false i) (uVec n s true i))

/-- `Y_r`: the antisymmetric matrix with the single links `R_ρ(h-1)`--`L_ρ(h)`, of value `±y_h`. -/
noncomputable def ladY : Matrix (Site n) (Site n) ℝ := fun p q =>
  if p.1.1 = q.1.1 ∧ p.1.2.2 = true ∧ q.1.2.2 = false ∧ q.1.2.1 = p.1.2.1 + 1 then dY n s q.1.1 q.1.2.1
  else if p.1.1 = q.1.1 ∧ p.1.2.2 = false ∧ q.1.2.2 = true ∧ p.1.2.1 = q.1.2.1 + 1 then -dY n s p.1.1 p.1.2.1
  else 0

/-- `𝖪 = X_r - Y_r`. -/
noncomputable def ladK : Matrix (Site n) (Site n) ℝ := ladX n s - ladY n s

/-! ### The components of a vector -/

variable {n} in
/-- `ψ(p)`, and `0` at a site that does not exist. -/
def comp (ψ : Site n → ℝ) (p : SixSite) : ℝ := if h : SixValid n p then ψ ⟨p, h⟩ else 0

variable {n}

/-- `a_i = ψ(L₋(i))`. -/
def aC (ψ : Site n → ℝ) (i : ℕ) : ℝ := comp ψ (false, i, false)
/-- `b_i = ψ(R₋(i))`. -/
def bC (ψ : Site n → ℝ) (i : ℕ) : ℝ := comp ψ (false, i, true)
/-- `p_i = ψ(L₊(i))`. -/
def pC (ψ : Site n → ℝ) (i : ℕ) : ℝ := comp ψ (true, i, false)
/-- `r_i = ψ(R₊(i))`. -/
def rC (ψ : Site n → ℝ) (i : ℕ) : ℝ := comp ψ (true, i, true)
/-- `m_i = ⟨u₋(i), ψ⟩`. -/
noncomputable def mC (ψ : Site n → ℝ) (i : ℕ) : ℝ := uVec n s false i ⬝ᵥ ψ
/-- `P_i = ⟨u₊(i), ψ⟩`. -/
noncomputable def PC (ψ : Site n → ℝ) (i : ℕ) : ℝ := uVec n s true i ⬝ᵥ ψ
/-- `W_i = (P_i, r_i)`. -/
noncomputable def WC (ψ : Site n → ℝ) (i : ℕ) : Fin 2 → ℝ := ![PC s ψ i, rC ψ i]
/-- `U_i = (m_i, b_i)`. -/
noncomputable def UC (ψ : Site n → ℝ) (i : ℕ) : Fin 2 → ℝ := ![mC s ψ i, bC ψ i]

/-! ### The steps and the transfer matrix -/

variable (n)

/-- The entries of `M₁(i)`. -/
noncomputable def a1 (i : ℕ) : ℝ := -(dY n s true (i + 1) / (xh n * uA n s true (i + 1)))
noncomputable def b1 (i : ℕ) : ℝ :=
  xh n * uA n s false (i + 1) * uB n s false i / (dY n s false (i + 1) * uB n s false (i + 1))
noncomputable def c1 (i : ℕ) : ℝ := a1 n s i / uB n s false (i + 1)
/-- The entries of `M₂(i)`. -/
noncomputable def a2 (i : ℕ) : ℝ := dY n s false (i + 1) / (xh n * uA n s false (i + 1))
noncomputable def b2 (i : ℕ) : ℝ :=
  -(xh n * uA n s true (i + 1) * uB n s true i / (dY n s true (i + 1) * uB n s true (i + 1)))
noncomputable def c2 (i : ℕ) : ℝ := a2 n s i / uB n s true (i + 1)

/-- The step `W_i ↦ U_{i+1}`. -/
noncomputable def M1 (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, a1 n s i; b1 n s i, c1 n s i]
/-- The step `U_i ↦ W_{i+1}`. -/
noncomputable def M2 (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, a2 n s i; b2 n s i, c2 n s i]
/-- The two-step factor `N(i) = M₂(i+1) M₁(i)`. -/
noncomputable def NN (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := M2 n s (i + 1) * M1 n s i

/-- The product of the first `k` steps of the second chain, `⋯ M₂(3) M₁(2) M₂(1) M₁(0)`. -/
noncomputable def steps : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => (if Even k then M1 n s k else M2 n s k) * steps k

/-- `𝖳 = M₂(n-2) M₁(n-3) ⋯ M₂(1) M₁(0)`. -/
noncomputable def TT : Matrix (Fin 2) (Fin 2) ℝ := steps n s (n - 1)

/-- `N(2k) ⋯ N(4) N(2)`. -/
noncomputable def pairs : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => NN n s (2 * (k + 1)) * pairs k

/-- `𝖳_rest = N(n-3) ⋯ N(4) N(2)`. -/
noncomputable def Trest : Matrix (Fin 2) (Fin 2) ℝ := pairs n s ((n - 3) / 2)

/-- `ε₁(i) = |𝖻₁/𝖼₁|`, with the entries of `M₁(i)`. -/
noncomputable def eps1 (i : ℕ) : ℝ := |b1 n s i| / |c1 n s i|
/-- `ε₂(i) = |𝖻₂ 𝖺₁| / |𝖼₂ 𝖼₁|`, with the entries of `M₁(i)` and of `M₂(i+1)`. -/
noncomputable def eps2 (i : ℕ) : ℝ := |b2 n s (i + 1) * a1 n s i| / |c2 n s (i + 1) * c1 n s i|

/-! ### Norms and singular values -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean norm of a real vector. -/
noncomputable def vnorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

/-- The operator norm `‖M‖` for the Euclidean norms. -/
noncomputable def opNorm (M : Matrix ι ι ℝ) : ℝ := ‖(toEuclideanLin M).toContinuousLinearMap‖

/-- The smallest singular value `s_min(M)`: the last one of Mathlib's decreasing list. -/
noncomputable def smin (M : Matrix ι ι ℝ) : ℝ := (toEuclideanLin M).singularValues (Fintype.card ι - 1)

/-- The quasimode of Lemma H.2: the components at `R` in the block `i`. The vector `steps i *ᵥ v` is `W_i` for
even `i` and `U_i` for odd `i`. -/
noncomputable def qR (v : Fin 2 → ℝ) (i : ℕ) : ℝ := (steps n s i *ᵥ v) 1

/-- The components of the quasimode at `L`: from `P_0` in the block `0`, and from the equation at `R(i)` in the
block `i + 1`. -/
noncomputable def qL (v : Fin 2 → ℝ) : ℕ → ℝ
  | 0 => (v 0 - uB n s true 0 * v 1) / uA n s true 0
  | i + 1 => if Even i then -(xh n * uB n s false i * (steps n s i *ᵥ v) 0 / dY n s false (i + 1))
      else xh n * uB n s true i * (steps n s i *ᵥ v) 0 / dY n s true (i + 1)

/-- The vector `ψ` built from `W_0 = v`: the second chain runs from `v`, the first chain is zero. -/
noncomputable def quasimode (v : Fin 2 → ℝ) : Site n → ℝ := fun p =>
  if p.1.1 = sixRow p.1.2.1 then (if p.1.2.2 then qR n s v p.1.2.1 else qL n s v p.1.2.1) else 0

end VolumeGap.AppH
