/-
Helper for Proposition 2.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": both the grid
of the limit and the grid of the finite operator in the indices `(i, j)` of the two chains,
`ℓ = m + i`, `g = -A - M + j`.

* `idxSites`, `idxCol`: the retained sites `|g| ≤ ℓ` and their colour (`true` on `P`);
* `idxOp N m y`: the operator `X ⊗ 1 + 1 ⊗ Y` on functions of two indices;
* `GridModel`: a matrix `D Z D` on lattice sites which in the indices is `D (X ⊗ 1 + 1 ⊗ Y) D`;
* `rayModel`, `gridModel`: the matrix of `2 U_z` and the matrix of `4T` are such matrices, with the
  second chains `spinLink a` and `starkLink (a + 1) ((a₅ - a)/2)`.
-/
import ThreeSpin.RankChain
import ThreeSpin.RankSize
import UniformGap.Diagonal
import UniformGap.FreeRowGrid

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- The number of sites `B + C - |B - C| + 1` of the first chain. -/
def idxN (b c : ℕ) : ℕ := min b c + 1

/-- `m = |B - C|`. -/
noncomputable def idxM (b c : ℕ) : ℝ := |(b : ℝ) - c| / 2

/-- `2ℓ` at the index `i`. -/
def idxL (b c i : ℕ) : ℤ := |(b : ℤ) - c| + 2 * i

/-- `2g` at the index `j`. -/
def idxG (a : ℕ) (M : ℤ) (j : ℕ) : ℤ := -(a : ℤ) - M + 2 * j

/-- The retained sites in indices. -/
def idxSites (b c a : ℕ) (M : ℤ) : Finset (ℕ × ℕ) :=
  (range (idxN b c) ×ˢ range (a + 1)).filter fun q =>
    idxG a M q.2 ≤ idxL b c q.1 ∧ -idxG a M q.2 ≤ idxL b c q.1

/-- The colour: `true` on the targets `P`, `false` on the sources `S`. -/
def idxCol (b c a : ℕ) (M : ℤ) (q : ℕ × ℕ) : Bool :=
  decide ((idxL b c q.1 + idxG a M q.2) / 2 % 2 = 0)

lemma mem_idxSites {b c a : ℕ} {M : ℤ} {i j : ℕ} : (i, j) ∈ idxSites b c a M ↔
    (i < idxN b c ∧ j < a + 1) ∧ idxG a M j ≤ idxL b c i ∧ -idxG a M j ≤ idxL b c i := by
  simp [idxSites]

lemma idxM_nonneg (b c : ℕ) : 0 ≤ idxM b c := by unfold idxM; positivity

/-- `X ⊗ 1 + 1 ⊗ Y` in indices. -/
noncomputable def idxOp (N : ℕ) (m : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  chainOp (starkLink N m) (fun i => f i j) i + chainOp y (f i) j

/-- A matrix on lattice sites which is `D (X ⊗ 1 + 1 ⊗ Y) D` in the indices. -/
structure GridModel (b c a : ℕ) (M : ℤ) (y : ℕ → ℝ) (A : Finset (ℤ × ℤ)) (T : Matrix A A ℝ)
    (pt : ℕ → ℕ → ℤ × ℤ) (D : ℤ × ℤ → ℝ) : Prop where
  inj : ∀ i j i' j', pt i j = pt i' j' → i = i' ∧ j = j'
  mem : ∀ i j, pt i j ∈ A ↔ (i, j) ∈ idxSites b c a M
  surj : ∀ p ∈ A, ∃ i j, pt i j = p
  pos : ∀ p ∈ A, 0 < D p
  symm : T.IsHermitian
  op : ∀ (w : A → ℝ) (i j : ℕ) (h : pt i j ∈ A), (T *ᵥ w) ⟨pt i j, h⟩ = D (pt i j) *
    idxOp (idxN b c) (idxM b c) y
      (fun i j => if h : pt i j ∈ A then D (pt i j) * w ⟨pt i j, h⟩ else 0) i j

/-- A nearest-neighbour sum over a set of sites, for a function that vanishes outside it. -/
lemma sum_linkKernel_of_support {A : Finset (ℤ × ℤ)} {x y v : ℤ × ℤ → ℝ} (hv : ∀ q ∉ A, v q = 0)
    (p : ℤ × ℤ) : ∑ r ∈ A, linkKernel x y p r * v r = linkOp x y v p := by
  classical
  set B : Finset (ℤ × ℤ) :=
    A ∪ {(p.1 + 2, p.2), (p.1 - 2, p.2), (p.1, p.2 + 2), (p.1, p.2 - 2)} with hB
  rw [← sum_linkKernel_mul (A := B) (x := x) (y := y) (p := p) (fun q hq => ?_) v]
  · exact sum_subset subset_union_left fun q _ hq => by rw [hv q hq, mul_zero]
  · simp only [hB, mem_union, mem_insert, mem_singleton, Prod.ext_iff, not_or] at hq
    unfold linkKernel
    split_ifs <;> first | rfl | omega

/-- Building a model from a `D Z D` form. -/
lemma GridModel.of_DZD {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ} {A : Finset (ℤ × ℤ)} {T : Matrix A A ℝ}
    {pt : ℕ → ℕ → ℤ × ℤ} {D X Y : ℤ × ℤ → ℝ}
    (inj : ∀ i j i' j', pt i j = pt i' j' → i = i' ∧ j = j')
    (mem : ∀ i j, pt i j ∈ A ↔ (i, j) ∈ idxSites b c a M) (surj : ∀ p ∈ A, ∃ i j, pt i j = p)
    (pos : ∀ p ∈ A, 0 < D p) (symm : T.IsHermitian)
    (hT : ∀ p q : A, T p q = D p * linkKernel X Y p q * D q)
    (hop : ∀ (v : ℤ × ℤ → ℝ) (i j : ℕ), linkOp X Y v (pt i j) =
      idxOp (idxN b c) (idxM b c) y (fun i j => v (pt i j)) i j) : GridModel b c a M y A T pt D := by
  refine ⟨inj, mem, surj, pos, symm, fun w i j h => ?_⟩
  have e := hop (fun p => if h : p ∈ A then D p * w ⟨p, h⟩ else 0) i j
  rw [← e, ← sum_linkKernel_of_support (A := A) (fun q hq => by simp [hq]), mul_sum,
    ← Finset.sum_coe_sort]
  refine sum_congr rfl fun r _ => ?_
  change T ⟨pt i j, h⟩ r * w r = _
  rw [hT]
  simp only [r.2, dite_true]
  ring

/-! ### The limit -/

/-- The site of the limit grid with the indices `i`, `j`. -/
def rayPt (b c a : ℕ) (M : ℤ) (i j : ℕ) : ℤ × ℤ := (idxL b c i, idxG a M j)

lemma rayPt_mem {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) (i j : ℕ) :
    rayPt b c a M i j ∈ raySite b c a M ↔ (i, j) ∈ idxSites b c a M := by
  rw [mem_raySite, mem_idxSites]
  unfold rayPt idxL idxG idxN
  dsimp only
  have h := abs_cases ((b : ℤ) - c)
  constructor
  · rintro ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, _, _⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨_, _⟩, _, _⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma rayPt_surj {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySite b c a M) :
    ∃ i j, rayPt b c a M i j = p := by
  rw [mem_raySite] at hp
  have h := abs_cases ((b : ℤ) - c)
  refine ⟨((p.1 - |(b : ℤ) - c|) / 2).toNat, ((p.2 + a + M) / 2).toNat, Prod.ext ?_ ?_⟩ <;>
  · unfold rayPt idxL idxG
    dsimp only
    omega

lemma rayLinkX_pt (b c a i : ℕ) (g : ℤ) :
    rayLinkX b c (idxL b c i, g) = starkLink (idxN b c) (idxM b c) i := by
  have h := Spins.row_linkX_pt ⟨0, b, c, a, 0⟩ i g
  unfold rayLinkX
  rw [pairLinkSq_eq_linkSq]
  exact h

lemma rayLinkY_pt (a : ℕ) (M : ℤ) (j : ℕ) (l : ℤ) : rayLinkY a M (l, idxG a M j) = spinLink a j := by
  unfold rayLinkY spinLink idxG
  congr 1
  push_cast
  ring

lemma ray_op (b c a : ℕ) (M : ℤ) (v : ℤ × ℤ → ℝ) (i j : ℕ) :
    linkOp (rayLinkX b c) (rayLinkY a M) v (rayPt b c a M i j) =
      idxOp (idxN b c) (idxM b c) (spinLink a) (fun i j => v (rayPt b c a M i j)) i j := by
  have hL : ∀ i, idxL b c i + 2 = idxL b c (i + 1) := fun i => by unfold idxL; push_cast; ring
  have hG : ∀ j, idxG a M j + 2 = idxG a M (j + 1) := fun j => by unfold idxG; push_cast; ring
  have hx : rayLinkX b c (idxL b c i, idxG a M j) * v (idxL b c i - 2, idxG a M j) =
      if i = 0 then 0 else starkLink (idxN b c) (idxM b c) i * v (rayPt b c a M (i - 1) j) := by
    rw [rayLinkX_pt b c a]
    rcases i with _ | i
    · rw [Spins.row_starkLink_zero]; simp
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel, ← hL, add_sub_cancel_right]; rfl
  have hy : rayLinkY a M (idxL b c i, idxG a M j) * v (idxL b c i, idxG a M j - 2) =
      if j = 0 then 0 else spinLink a j * v (rayPt b c a M i (j - 1)) := by
    rw [rayLinkY_pt]
    rcases j with _ | j
    · simp [spinLink]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel, ← hG, add_sub_cancel_right]; rfl
  unfold linkOp idxOp chainOp rayPt
  dsimp only
  rw [hx, hy, hL, hG, rayLinkX_pt b c a, rayLinkY_pt]
  unfold rayPt
  ring

/-- **The matrix of `2 U_z`** in the indices of the two chains. -/
theorem rayModel {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) :
    GridModel b c a M (spinLink a) (raySite b c a M) (rayMatrix b c a M) (rayPt b c a M)
      fun p => √(raySq p) :=
  .of_DZD (fun i j i' j' h => by
      unfold rayPt idxL idxG at h; rw [Prod.mk.injEq] at h; constructor <;> omega)
    (rayPt_mem hbc hM) (fun _ hp => rayPt_surj hp) (fun _ hp => Real.sqrt_pos.2 (raySq_pos hp))
    (rayMatrix_isHermitian b c a M) (rayMatrix_eq_DZD b c a M) (ray_op b c a M)

/-! ### The finite operator -/

/-- The site of the grid of the finite operator: `k = s + g`. -/
def finPt (S b c a : ℕ) (M : ℤ) (i j : ℕ) : ℤ × ℤ := (idxL b c i, S + idxG a M j)

lemma finPt_mem {b c a S a₅ : ℕ} {M : ℤ} (h5 : (a₅ : ℤ) = S - M)
    (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) (hbc : (b + c) % 2 = 0)
    (hM : (a + b + c + M) % 2 = 0) (i j : ℕ) :
    finPt S b c a M i j ∈ gridSite S b c a a₅ ↔ (i, j) ∈ idxSites b c a M := by
  rw [mem_gridSite, mem_idxSites]
  unfold finPt idxL idxG idxN
  dsimp only
  have h := abs_cases ((b : ℤ) - c)
  constructor
  · rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨_, _⟩, _, _⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The matrix of `4T`** in the indices of the two chains. -/
theorem gridModel {b c a S a₅ : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0)
    (hM : (a + b + c + M) % 2 = 0) (h5 : (a₅ : ℤ) = S - M)
    (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) :
    GridModel b c a M (starkLink (a + 1) (((a₅ : ℝ) - a) / 2)) (gridSite S b c a a₅)
      (gridMatrix 1 1 S b c a a₅) (finPt S b c a M) fun p => √(Spins.Dsq ⟨S, b, c, a, a₅⟩ p) := by
  set C : Spins := ⟨S, b, c, a, a₅⟩ with hC
  have hpt : ∀ i j, finPt S b c a M i j = C.rowPt i j := fun i j => by
    unfold finPt idxL idxG Spins.rowPt
    have : |(a : ℤ) - a₅| = a₅ - a := by rw [abs_of_nonpos (by omega)]; ring
    simp only [hC, this]
    exact Prod.ext rfl (by dsimp only; omega)
  have hN : C.rowN₂ = a + 1 := by unfold Spins.rowN₂; simp only [hC]; omega
  have hn : C.n = ((a₅ : ℝ) - a) / 2 := by
    have : (a : ℝ) ≤ a₅ := by exact_mod_cast h2
    unfold Spins.n; simp only [hC]
    rw [abs_of_nonpos (by linarith)]; ring
  refine .of_DZD (X := C.linkX) (Y := C.linkY) (fun i j i' j' h => ?_) (finPt_mem h5 h1 h2 hbc hM)
    (fun p hp => ?_) (fun p hp => Real.sqrt_pos.2 (Dsq_pos (c := C) hp)) gridMatrix_isHermitian
    (fun p q => ?_) fun v i j => ?_
  · rw [hpt, hpt] at h
    exact C.row_pt_injective h
  · obtain ⟨i, -, j, -, h⟩ := C.row_sites_eq_pt hp
    exact ⟨i, j, by rw [hpt, h]⟩
  · have := gridMatrix_eq_DZD C 1 1 p q
    simpa using this
  · have := C.row_Z_pt v i j
    rw [hN, hn] at this
    simp only [hpt]
    exact this

end ThreeSpin
