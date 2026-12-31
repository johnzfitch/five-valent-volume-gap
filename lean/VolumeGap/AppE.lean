/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`, the slice `j₁ = 3/2`): the numbered
statements.

* **Lemma E.1** (all-tall pairings): `lemma_E1`.
* **Lemma E.2** (regimes): `lemma_E2`; the one row of the table that needs a correction: `lemma_E2_R4_empty`.
* **Proposition E.3** (the coupling identity): `proposition_E3`; the table of the squared links: `link_table`.
* **Corollary E.4**: `corollary_E4`; for the blocks of `T`: `corollary_E4_T`.
* **Lemma E.5** (CR chains): `lemma_E5`. **Lemma E.6** (RC chains): `lemma_E6`. **Lemma E.7** (tall chains): `lemma_E7`.
* **Lemma E.8** (the sufficient condition): `lemma_E8`; for the blocks of `T`: `lemma_E8_T`.

Spins are doubled natural numbers, and `S = 2 j₁ = 3`. `T` is the matrix of Proposition 4.4 with both weights `1/4`
(`tMatrix`), and its blocks `D₀`, `N`, `D₁` are the `zBlock`s `zigD₀`, `zigN`, `zigD₁`. `λ_min` is the smallest
eigenvalue (`lamMin`), `σ_min(B) = √λ_min(Bᵀ B)` (`smin`), and `λ(T)` is the smallest nonzero eigenvalue modulus (`qmin`).

Where the paper has `1/λ_min(DᵀD)`, it means `∞` when `D` is not injective, and Lean means `0`. So the statements that
assume a bound of `1/λ_min` also assume that `D` is injective; and the chain lemmas prove it. For a matrix with no columns
both conventions give `1/λ_min = 0`.
-/
import VolumeGap.AppETall
import VolumeGap.AppERegimes
import VolumeGap.AppEChainBounds
import VolumeGap.OperatorGrid

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Lemma E.1 -/

/-- **Lemma E.1 (all-tall pairings).** Let `j₁ = 3/2`, let `a` be the doubled spins of the legs `2, …, 5`, and let `b` be the
same spins in some order: the ordered pairing `(b₀ b₁ | b₂ b₃)`. If both zigzags of this pairing have imbalance `0` or `+1`,
then the block `B` of this pairing is injective, and `λ(T) = σ_min(B)`. Here `T` may be taken in the given order `a`, since
its spectrum does not depend on the order. Zero spins are allowed. If there are no columns then `T` has no nonzero
eigenvalue, and both sides are `0` by convention. -/
theorem lemma_E1 (a b : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (hb : b = a ∘ π)
    (h₀ : zigImbalance (b 0) (b 1) (b 2) (b 3) (-3) ∈ ({0, 1} : Set ℤ))
    (h₁ : zigImbalance (b 0) (b 1) (b 2) (b 3) 1 ∈ ({0, 1} : Set ℤ)) :
    Function.Injective (tBlock (b 0) (b 1) (b 2) (b 3)).mulVec ∧
      qmin (tMatrix (a 0) (a 1) (a 2) (a 3)) = smin (tBlock (b 0) (b 1) (b 2) (b 3)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zigImbalance] at h₀ h₁
  norm_num at h₀ h₁
  have h := (tBlock_injective (a₂ := b 0) (a₃ := b 1) (a₄ := b 2) (a₅ := b 3) (by omega) (by omega)).2.2
  refine ⟨h, ?_⟩
  rw [← qmin_tMatrix h, hb, qmin, qmin]
  congr 1
  ext t
  simp only [nonzeroModuli, Set.mem_ofPred_eq, Function.comp_apply]
  exact exists_congr fun μ => and_congr_left' (gridMatrix_perm (1 / 4) 3 a π μ).symm

/-! ### Lemma E.2 -/

/-- The pairing of a regime is a reordering of the four spins. -/
theorem regime_pairing_perm (r : Regime) (a : Fin 4 → ℕ) : ∃ π : Equiv.Perm (Fin 4), r.pairing a = a ∘ π := by
  cases r
  case Tm => exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩
  case R1c => exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  case R4c => exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  case Tp => exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  all_goals exact ⟨Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

/-- **Lemma E.2 (regimes).** Let `j₂ ≤ j₃ ≤ j₄ ≤ j₅` (doubled) with `3/2 + j₂ + … + j₅` an integer.
* `g₁ + g₃ ≡ 1/2` modulo one, and the tuple falls in exactly one of the eight regimes.
* In the pairing of the regime both zigzags have imbalance `0` or `1`.
* A zigzag that has a site is of the type in the table, and its imbalance is that of its type.
* For positive spins, zigzag `0` has a site exactly when `j₅ ≤ j₁ + j₂ + j₃ + j₄`, that is, when the invariant space is not
  zero, and zigzag `1` has a site exactly when `j₅ ≤ j₂ + j₃ + j₄`. An empty zigzag occurs only in the regime R4.
* The families Tm and Tp are `(3/2; j, j + 1/2, j + 1/2, j + 1/2)` and `(3/2; j, j, j, j + 1/2)`.

The paper's table does not mention the empty zigzags, see `lemma_E2_R4_empty`. -/
theorem lemma_E2 {j₂ j₃ j₄ j₅ : ℕ} (h1 : j₂ ≤ j₃) (h2 : j₃ ≤ j₄) (h3 : j₄ ≤ j₅)
    (hpar : (3 + j₂ + j₃ + j₄ + j₅) % 2 = 0) :
    (((j₃ : ℤ) - j₂) + (j₅ - j₄)) % 2 = 1 ∧
    (∃! r : Regime, r.Gaps (j₃ - j₂) (j₄ - j₃) (j₅ - j₄)) ∧
    (∀ r : Regime, r.Gaps (j₃ - j₂) (j₄ - j₃) (j₅ - j₄) → ∀ b, b = r.pairing ![j₂, j₃, j₄, j₅] →
      zigImbalance (b 0) (b 1) (b 2) (b 3) (-3) ∈ ({0, 1} : Set ℤ) ∧
      zigImbalance (b 0) (b 1) (b 2) (b 3) 1 ∈ ({0, 1} : Set ℤ) ∧
      ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) (-3)).Nonempty →
        IsZigType (b 0) (b 1) (b 2) (b 3) (-3) r.type₀ ∧
          zigImbalance (b 0) (b 1) (b 2) (b 3) (-3) = r.type₀.imbalance) ∧
      ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) 1).Nonempty →
        IsZigType (b 0) (b 1) (b 2) (b 3) 1 r.type₁ ∧
          zigImbalance (b 0) (b 1) (b 2) (b 3) 1 = r.type₁.imbalance) ∧
      (0 < j₂ →
        ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) (-3)).Nonempty ↔ j₅ ≤ 3 + j₂ + j₃ + j₄) ∧
        ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) 1).Nonempty ↔ j₅ ≤ j₂ + j₃ + j₄) ∧
        (r ≠ .R4 → j₅ ≤ j₂ + j₃ + j₄))) ∧
    (Regime.Tm.Gaps (j₃ - j₂) (j₄ - j₃) (j₅ - j₄) ↔ j₃ = j₂ + 1 ∧ j₄ = j₂ + 1 ∧ j₅ = j₂ + 1) ∧
    (Regime.Tp.Gaps (j₃ - j₂) (j₄ - j₃) (j₅ - j₄) ↔ j₃ = j₂ ∧ j₄ = j₂ ∧ j₅ = j₂ + 1) := by
  refine ⟨by omega, regime_existsUnique (by omega) (by omega) (by omega) (by omega), fun r hr b hb => ?_, ?_, ?_⟩
  · obtain ⟨n0, n1⟩ := regime_neighbours h1 h2 h3 hpar r hr b hb
    have imb : ∀ δ t, (t = ZigType.CR ∨ t = .RC ∨ t = .RR) → -3 ≤ δ → δ + 2 ≤ 3 →
        ZigNeighbours (b 0) (b 1) (b 2) (b 3) δ t → (zigzagSites 3 (b 0) (b 1) (b 2) (b 3) δ).Nonempty →
        zigImbalance (b 0) (b 1) (b 2) (b 3) δ = t.imbalance := by
      rintro δ t (rfl | rfl | rfl) d1 d2 h hne
      · exact imbalance_CR h
      · exact imbalance_RC h
      · exact imbalance_RR d1 d2 h hne
    have mem : ∀ δ t, (t = ZigType.CR ∨ t = .RC ∨ t = .RR) → -3 ≤ δ → δ + 2 ≤ 3 →
        ZigNeighbours (b 0) (b 1) (b 2) (b 3) δ t →
        zigImbalance (b 0) (b 1) (b 2) (b 3) δ ∈ ({0, 1} : Set ℤ) := by
      intro δ t ht d1 d2 h
      by_cases hne : (zigzagSites 3 (b 0) (b 1) (b 2) (b 3) δ).Nonempty
      · rw [imb δ t ht d1 d2 h hne]
        rcases ht with rfl | rfl | rfl <;> simp [ZigType.imbalance]
      · rw [imbalance_empty hne]; simp
    have t0 : r.type₀ = .CR ∨ r.type₀ = .RC ∨ r.type₀ = .RR := by cases r <;> decide
    have t1 : r.type₁ = .CR ∨ r.type₁ = .RC ∨ r.type₁ = .RR := by cases r <;> decide
    refine ⟨mem _ _ t0 (by norm_num) (by norm_num) n0, mem _ _ t1 (by norm_num) (by norm_num) n1,
      fun hne => ⟨n0.isZigType hne, imb _ _ t0 (by norm_num) (by norm_num) n0 hne⟩,
      fun hne => ⟨n1.isZigType hne, imb _ _ t1 (by norm_num) (by norm_num) n1 hne⟩, fun hpos => ?_⟩
    obtain ⟨e0, e1⟩ := regime_nonempty hpos h1 h2 h3 hpar r hr b hb
    refine ⟨e0, e1, fun hr4 => ?_⟩
    cases r <;> simp only [Regime.Gaps] at hr <;> first | exact absurd rfl hr4 | omega
  · simp only [Regime.Gaps]; omega
  · simp only [Regime.Gaps]; omega

/-- The table of Lemma E.2 as printed fails in the regime R4: for `(3/2; 1/2, 1/2, 1/2, 2)`, whose invariant space has
dimension three, zigzag `1` has no site, so it is not of the type RR, and its imbalance is `0`. -/
theorem lemma_E2_R4_empty :
    Regime.R4.Gaps ((1 : ℕ) - (1 : ℕ)) ((1 : ℕ) - (1 : ℕ)) ((4 : ℕ) - (1 : ℕ)) ∧
      Regime.R4.pairing ![1, 1, 1, 4] = ![1, 1, 1, 4] ∧ (gridSite 3 1 1 1 4).card = 3 ∧
      zigzagSites 3 1 1 1 4 1 = ∅ ∧ ¬IsZigType 1 1 1 4 1 Regime.R4.type₁ ∧ zigImbalance 1 1 1 4 1 = 0 := by
  have h : zigzagSites 3 1 1 1 4 1 = ∅ := by decide +kernel
  refine ⟨by simp [Regime.Gaps], by decide, by decide +kernel, h, ?_, by decide +kernel⟩
  rintro ⟨⟨p, hp, -⟩, -⟩
  have : p ∈ zigzagSites 3 1 1 1 4 1 := mem_union_left _ (by simpa [Regime.type₁, ZigType.rowFirst] using hp)
  rw [h] at this
  exact notMem_empty _ this

/-- The conclusion of Lemmas E.1 and E.2 together: for every tuple with `j₁ = 3/2`, in the pairing of its regime, `B` is
injective and `λ(T) = σ_min(B)`. -/
theorem lambda_eq_smin {j₂ j₃ j₄ j₅ : ℕ} (h1 : j₂ ≤ j₃) (h2 : j₃ ≤ j₄) (h3 : j₄ ≤ j₅)
    (hpar : (3 + j₂ + j₃ + j₄ + j₅) % 2 = 0) (r : Regime) (hr : r.Gaps (j₃ - j₂) (j₄ - j₃) (j₅ - j₄)) (b : Fin 4 → ℕ)
    (hb : b = r.pairing ![j₂, j₃, j₄, j₅]) :
    Function.Injective (tBlock (b 0) (b 1) (b 2) (b 3)).mulVec ∧
      qmin (tMatrix j₂ j₃ j₄ j₅) = smin (tBlock (b 0) (b 1) (b 2) (b 3)) := by
  obtain ⟨m0, m1, -⟩ := (lemma_E2 h1 h2 h3 hpar).2.2.1 r hr b hb
  obtain ⟨π, hπ⟩ := regime_pairing_perm r ![j₂, j₃, j₄, j₅]
  exact lemma_E1 ![j₂, j₃, j₄, j₅] b π (hb.trans hπ) m0 m1

/-! ### Proposition E.3 -/

/-- The table of the squared links of `T` in Appendix E, with `b = B/2`. The links are the entries `tEntry` of `T` between
the named sites. Each formula holds when at least one end of the link is a site of the grid; if the other end is missing,
both sides are zero. -/
theorem link_table (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) (b : ℝ) (hb : b = B / 2) :
    ((B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkQ₀ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₄ a₅ (b + 3 / 2) * (b / (b + 1))) ∧
    ((B, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B + 2, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkP₀ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₂ a₃ (b + 1) * ((2 * b + 5) / (2 * b + 3))) ∧
    ((B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B - 3) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkQ₁ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₄ a₅ (b - 1 / 2) * ((b + 1) / b)) ∧
    ((B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B + 2, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkP₁ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₂ a₃ (b + 1) * ((2 * b - 1) / (2 * b + 1))) ∧
    ((B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkNp a₂ a₃ a₄ a₅ B ^ 2 = pairP a₄ a₅ (b + 1 / 2) * ((2 * b + 3) * (2 * b - 1)) / (16 * b * (b + 1))) ∧
    ((B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B - 2, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
      lkNm a₂ a₃ a₄ a₅ B ^ 2 = pairP a₂ a₃ b * (b ^ 2 - 1) / (4 * b ^ 2 - 1)) :=
  ⟨fun h => lkQ₀_sq h hb, fun h => lkP₀_sq h hb, fun h => lkQ₁_sq h hb, fun h => lkP₁_sq h hb, fun h => lkNp_sq h hb,
    fun h => lkNm_sq h hb⟩

/-- **Proposition E.3 (the coupling identity).** On the columns of zigzag `0`, `Nᵀ N = (4/3) D₀ᵀ D₀ + diag Λ` with
`Λ_c = Λ¹_c + Λ²_c`, where `c = b` is the first label of the column `C_c = (c, c + 1/2)`. At every column, the ends included,
`Λ_c = (n⁺_c)² + (n⁻_{c+1})² - (4/3)(q_c² + p_{c-1}²)`; the links are the entries of `T`, and a link to a missing row is
zero. -/
theorem proposition_E3 (a₂ a₃ a₄ a₅ : ℕ) :
    (zigN a₂ a₃ a₄ a₅)ᵀ * zigN a₂ a₃ a₄ a₅ = (4 / 3 : ℝ) • ((zigD₀ a₂ a₃ a₄ a₅)ᵀ * zigD₀ a₂ a₃ a₄ a₅) +
      diagonal (fun c : gridDiag 3 a₂ a₃ a₄ a₅ (-1) =>
        lam1 a₂ a₃ ((c : ℤ × ℤ).1 / 2) + lam2 a₄ a₅ ((c : ℤ × ℤ).1 / 2)) ∧
    (∀ B : ℤ, (B, B + 1) ∈ gridDiag 3 a₂ a₃ a₄ a₅ (-1) →
      lkNp a₂ a₃ a₄ a₅ B ^ 2 + lkNm a₂ a₃ a₄ a₅ (B + 2) ^ 2 -
          4 / 3 * (lkQ₀ a₂ a₃ a₄ a₅ B ^ 2 + lkP₀ a₂ a₃ a₄ a₅ (B - 2) ^ 2) =
        lam1 a₂ a₃ (B / 2) + lam2 a₄ a₅ (B / 2) ∧
      ((B, B - 1) ∉ gridSite 3 a₂ a₃ a₄ a₅ → lkNp a₂ a₃ a₄ a₅ B = 0) ∧
      ((B + 2, B + 1) ∉ gridSite 3 a₂ a₃ a₄ a₅ → lkNm a₂ a₃ a₄ a₅ (B + 2) = 0) ∧
      ((B, B + 3) ∉ gridSite 3 a₂ a₃ a₄ a₅ → lkQ₀ a₂ a₃ a₄ a₅ B = 0) ∧
      ((B - 2, B + 1) ∉ gridSite 3 a₂ a₃ a₄ a₅ → lkP₀ a₂ a₃ a₄ a₅ (B - 2) = 0)) := by
  refine ⟨coupling_identity a₂ a₃ a₄ a₅, fun B hB => ?_⟩
  have h := (mem_gridDiag.1 hB).1
  have z : ∀ q, q ∉ gridSite 3 a₂ a₃ a₄ a₅ → tEntry 3 a₂ a₃ a₄ a₅ q (B, B + 1) = 0 := fun q hq => by
    rw [tEntry_symm, tEntry_eq_gridEntry]; exact gridEntry_closed h hq
  refine ⟨lambda_eq h rfl, fun hq => z _ hq, fun hq => ?_, fun hq => z _ hq, fun hq => ?_⟩
  · have := z _ hq
    unfold lkNm
    convert this using 2 <;> ring_nf
  · have := z _ hq
    unfold lkP₀
    convert this using 2 <;> ring_nf

/-! ### Corollary E.4 and Lemma E.8 -/

section Block

variable {r₀ c₀ r₁ c₁ : Type*} [Fintype r₀] [Fintype c₀] [DecidableEq c₀] [Fintype r₁] [Fintype c₁]
  [DecidableEq c₁]

/-- **Corollary E.4**, for arbitrary real matrices `D₀`, `N`, `D₁` with `Nᵀ N = (4/3) D₀ᵀ D₀ + diag Λ` and
`B = (D₀ 0; N D₁)`. `IsLambdaBound D₀ Λ C` says `C ≥ sup_{x ≠ 0} xᵀ Λ x / ‖D₀ x‖²`.
1. The bound of `σ_min(B)²`, for every `τ > 0`. `B` must have a column, since `σ_min` of a matrix with no columns has no
   meaning. If `F₀ = 0` or `F₁ = 0` (a chain with no column) then Lean reads the quotient as `0`, and the paper as `∞`.
2. The same bound without division: every `g ≥ 0` with `g F₀ ≤ 1 - τ(4/3 + C_Λ)` and `g (1 + τ) F₁ ≤ τ` obeys
   `g ‖z‖² ≤ ‖B z‖²`. This also covers `F₀ = 0`, `F₁ = 0` and a `B` with no columns.
3. `C_Λ = 0` is allowed if `Λ ≤ 0`.
4. If `D₀` has the left inverse `E` (for a square `D₀` this is `D₀⁻¹`), then `C_Λ = ∑_c Λ_c⁺ R_c` is allowed, for any
   `R_c ≥ ∑_k E_{ck}²`. -/
theorem corollary_E4 {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ} {Λ : c₀ → ℝ}
    (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ) :
    (Nonempty (c₀ ⊕ c₁) → Function.Injective D₀.mulVec → Function.Injective D₁.mulVec →
      ∀ F₀ F₁ C : ℝ, 1 / lamMin (D₀ᵀ * D₀) ≤ F₀ → 1 / lamMin (D₁ᵀ * D₁) ≤ F₁ → IsLambdaBound D₀ Λ C → ∀ τ > 0,
        min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁)) ≤ smin (lowerBlock D₀ N D₁) ^ 2) ∧
    (Function.Injective D₀.mulVec → Function.Injective D₁.mulVec →
      ∀ F₀ F₁ C : ℝ, 1 / lamMin (D₀ᵀ * D₀) ≤ F₀ → 1 / lamMin (D₁ᵀ * D₁) ≤ F₁ → IsLambdaBound D₀ Λ C → ∀ τ > 0,
        ∀ g : ℝ, 0 ≤ g → g * F₀ ≤ 1 - τ * (4 / 3 + C) → g * ((1 + τ) * F₁) ≤ τ →
          ∀ z : c₀ ⊕ c₁ → ℝ, g * ∑ i, z i ^ 2 ≤ ∑ i, (lowerBlock D₀ N D₁ *ᵥ z) i ^ 2) ∧
    ((∀ c, Λ c ≤ 0) → IsLambdaBound D₀ Λ 0) ∧
    (∀ [DecidableEq r₀] (E : Matrix c₀ r₀ ℝ) (R : c₀ → ℝ), E * D₀ = 1 → (∀ c, ∑ k, E c k ^ 2 ≤ R c) →
      IsLambdaBound D₀ Λ (∑ c, max (Λ c) 0 * R c)) :=
  ⟨fun _ h₀ h₁ _ _ _ hF₀ hF₁ hC _ hτ => corollary_E4_smin hN h₀ h₁ hF₀ hF₁ hC hτ,
    fun h₀ h₁ _ _ _ hF₀ hF₁ hC _ hτ _ hg e₀ e₁ z => corollary_E4_form hN h₀ h₁ hF₀ hF₁ hC hτ hg e₀ e₁ z,
    isLambdaBound_zero D₀,
    fun _ _ hE hR => isLambdaBound_of_inverse hE hR Λ⟩

/-- **Lemma E.8**, for arbitrary real matrices as in Corollary E.4. The paper's `C_Λ` is at least `0`; this is used only when
zigzag `0` has no column, where the supremum is over the empty set and any number would bound it. -/
theorem lemma_E8 [Nonempty (c₀ ⊕ c₁)] {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ}
    {Λ : c₀ → ℝ} (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ)
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) {F₀ F₁ C lam : ℝ}
    (hF₀ : 1 / lamMin (D₀ᵀ * D₀) ≤ F₀) (hF₁ : 1 / lamMin (D₁ᵀ * D₁) ≤ F₁) (hC : IsLambdaBound D₀ Λ C)
    (hC₀ : 0 ≤ C ∨ Nonempty c₀) (hlam : lam = (3.7 / 8) ^ 2) (h : lam * (F₀ + 7 / 3 * F₁ + C * F₁) ≤ 1) :
    lam ≤ smin (lowerBlock D₀ N D₁) ^ 2 :=
  lemma_E8_smin hN h₀ h₁ hF₀ hF₁ hC hC₀ (by rw [hlam]; positivity) h

end Block

/-- `Λ` of Proposition E.3 as a function on the columns of zigzag `0`. -/
noncomputable def zigLambda (a₂ a₃ a₄ a₅ : ℕ) (c : gridDiag 3 a₂ a₃ a₄ a₅ (-1)) : ℝ :=
  lam1 a₂ a₃ ((c : ℤ × ℤ).1 / 2) + lam2 a₄ a₅ ((c : ℤ × ℤ).1 / 2)

section T

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- **Corollary E.4** for the block `B` of `T` in a pairing in which no zigzag has a surplus column; the second part is the
bound without division, for chains with no column. -/
theorem corollary_E4_T [Nonempty (gridDiag 3 a₂ a₃ a₄ a₅ (-1) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 3)]
    (h₀ : zigImbalance a₂ a₃ a₄ a₅ (-3) ∈ ({0, 1} : Set ℤ)) (h₁ : zigImbalance a₂ a₃ a₄ a₅ 1 ∈ ({0, 1} : Set ℤ))
    {F₀ F₁ C τ : ℝ} (hF₀ : 1 / lamMin ((zigD₀ a₂ a₃ a₄ a₅)ᵀ * zigD₀ a₂ a₃ a₄ a₅) ≤ F₀)
    (hF₁ : 1 / lamMin ((zigD₁ a₂ a₃ a₄ a₅)ᵀ * zigD₁ a₂ a₃ a₄ a₅) ≤ F₁)
    (hC : IsLambdaBound (zigD₀ a₂ a₃ a₄ a₅) (zigLambda a₂ a₃ a₄ a₅) C) (hτ : 0 < τ) :
    min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁)) ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 ∧
      ∀ g : ℝ, 0 ≤ g → g * F₀ ≤ 1 - τ * (4 / 3 + C) → g * ((1 + τ) * F₁) ≤ τ → g ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zigImbalance] at h₀ h₁
  norm_num at h₀ h₁
  obtain ⟨i0, i1, -⟩ := tBlock_injective (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (by omega) (by omega)
  refine ⟨corollary_E4_smin (coupling_identity a₂ a₃ a₄ a₅) i0 i1 hF₀ hF₁ hC hτ, fun g hg e₀ e₁ => ?_⟩
  rw [smin_sq]
  exact le_lamMin_gram (corollary_E4_form (coupling_identity a₂ a₃ a₄ a₅) i0 i1 hF₀ hF₁ hC hτ hg e₀ e₁)

/-- **Lemma E.8** for the block `B` of `T` in a pairing in which no zigzag has a surplus column, with the consequence
`q ≥ 3.7` for the nonzero eigenvalues of `8 T`. -/
theorem lemma_E8_T [Nonempty (gridDiag 3 a₂ a₃ a₄ a₅ (-1) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 3)]
    (h₀ : zigImbalance a₂ a₃ a₄ a₅ (-3) ∈ ({0, 1} : Set ℤ)) (h₁ : zigImbalance a₂ a₃ a₄ a₅ 1 ∈ ({0, 1} : Set ℤ))
    {F₀ F₁ C : ℝ} (hF₀ : 1 / lamMin ((zigD₀ a₂ a₃ a₄ a₅)ᵀ * zigD₀ a₂ a₃ a₄ a₅) ≤ F₀)
    (hF₁ : 1 / lamMin ((zigD₁ a₂ a₃ a₄ a₅)ᵀ * zigD₁ a₂ a₃ a₄ a₅) ≤ F₁)
    (hC : IsLambdaBound (zigD₀ a₂ a₃ a₄ a₅) (zigLambda a₂ a₃ a₄ a₅) C) (hC₀ : 0 ≤ C)
    (h : (3.7 / 8) ^ 2 * (F₀ + 7 / 3 * F₁ + C * F₁) ≤ 1) :
    (3.7 / 8) ^ 2 ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 ∧ 3.7 ≤ 8 * qmin (tMatrix a₂ a₃ a₄ a₅) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zigImbalance] at h₀ h₁
  norm_num at h₀ h₁
  obtain ⟨i0, i1, i2⟩ := tBlock_injective (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (by omega) (by omega)
  have key : (3.7 / 8 : ℝ) ^ 2 ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 :=
    lemma_E8_smin (coupling_identity a₂ a₃ a₄ a₅) i0 i1 hF₀ hF₁ hC (Or.inl hC₀) (by positivity) h
  refine ⟨key, ?_⟩
  rw [qmin_tMatrix i2]
  have := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3.7 / 8) (smin_nonneg _)).1 key
  linarith

end T

/-! ### The chains -/

/-- **Lemma E.5 (CR chains).** `D = crChain n q p` is the square matrix with `(D x)_b = q_b x_b + p_b x_{b+1}`, `q_b > 0` and
any `p_b`; the paper's `b - lo` runs over `0, …, n - 1`, so `hi - c + 1 = n - c`. `r̄_t = p_t² / q_{t+1}²`, for the rows
`t < hi`, where both links exist.
1. The entries of `D⁻¹`: the formula for `k ≥ c`, and zero for `k < c`.
2. The count form, when every `r̄_t ≤ 1`; `R_c = ∑_k (D⁻¹)_{ck}²`.
3. The exact-product form, for any `0 < ℓ_c ≤ q_c²`: the bound of the entries; the forward recursion, whose `Φ_k` is the sum
   of the bounds over the column `k`; and the backward recursion (`R = 0` beyond the end), which is their sum over the row
   `c`. -/
theorem lemma_E5 {n : ℕ} {q p : ℕ → ℝ} (hq : ∀ b < n, 0 < q b) :
    let D := crChain n q p
    D⁻¹ * D = 1 ∧
    (∀ c k : Fin n, c ≤ k → |D⁻¹ c k| = (q c)⁻¹ * ∏ t ∈ Ico (c : ℕ) k, √(p t ^ 2 / q (t + 1) ^ 2)) ∧
    (∀ c k : Fin n, k < c → D⁻¹ c k = 0) ∧
    ((∀ t, t + 1 < n → p t ^ 2 / q (t + 1) ^ 2 ≤ 1) →
      1 / lamMin (Dᵀ * D) ≤ ∑ c ∈ range n, ((n : ℝ) - c) / q c ^ 2 ∧
      ∀ c : Fin n, ∑ k, D⁻¹ c k ^ 2 ≤ ((n : ℝ) - (c : ℕ)) / q c ^ 2) ∧
    ∀ ℓ : ℕ → ℝ, (∀ c < n, 0 < ℓ c ∧ ℓ c ≤ q c ^ 2) →
      (∀ c k : Fin n, c ≤ k → D⁻¹ c k ^ 2 ≤ (ℓ c)⁻¹ * ∏ t ∈ Ico (c : ℕ) k, (p t ^ 2 / ℓ (t + 1))) ∧
      (∀ Φ : ℕ → ℝ, (0 < n → Φ 0 = 1 / ℓ 0) → (∀ k, k + 1 < n → Φ (k + 1) = (p k ^ 2 * Φ k + 1) / ℓ (k + 1)) →
        (∀ k < n, Φ k = ∑ c ∈ range (k + 1), (ℓ c)⁻¹ * ∏ t ∈ Ico c k, (p t ^ 2 / ℓ (t + 1))) ∧
        (∀ k : Fin n, ∑ c, D⁻¹ c k ^ 2 ≤ Φ k) ∧ 1 / lamMin (Dᵀ * D) ≤ ∑ k ∈ range n, Φ k) ∧
      (∀ R : ℕ → ℝ, R n = 0 → (∀ c < n, R c = (1 + p c ^ 2 * R (c + 1)) / ℓ c) →
        (∀ c < n, R c = ∑ k ∈ Ico c n, (ℓ c)⁻¹ * ∏ t ∈ Ico c k, (p t ^ 2 / ℓ (t + 1))) ∧
        ∀ c : Fin n, ∑ k, D⁻¹ c k ^ 2 ≤ R c) := by
  have hq' : ∀ b < n, q b ≠ 0 := fun b hb => (hq b hb).ne'
  have hinv : ∀ c k : Fin n, (crChain n q p)⁻¹ c k = crInv q p c k := fun c k => by rw [crChain_inv hq', Matrix.of_apply]
  refine ⟨crChain_inv_mul hq', fun c k h => ?_, fun c k h => ?_, fun hr => ⟨?_, crChain_count hq hr⟩, fun ℓ hℓ => ⟨?_, ?_, ?_⟩⟩
  · rw [hinv]; exact crInv_abs hq h k.2
  · rw [hinv, crInv, ite_eq_right (show ¬(c : ℕ) ≤ k by rw [Fin.lt_def] at h; omega)]
  · exact inv_lamMin_le_sum (crChain_inv_mul hq') (R := fun c => ((n : ℝ) - c) / q c ^ 2) (crChain_count hq hr)
  · intro c k h
    have := crInv_sq_le_bound (c := c) hq (fun b hb => (hℓ b hb).1) (fun b hb => (hℓ b hb).2) k.2 (p := p)
    rwa [crBound, ite_eq_left (show (c : ℕ) ≤ k from h), ← hinv] at this
  · intro Φ h0 h
    refine ⟨fun k hk => ?_, crChain_forward hq (fun b hb => (hℓ b hb).1) (fun b hb => (hℓ b hb).2) h0 h,
      crChain_forward_total hq (fun b hb => (hℓ b hb).1) (fun b hb => (hℓ b hb).2) h0 h⟩
    rw [crBound_forward h0 h hk]
    exact sum_congr rfl fun c hc => ite_eq_left (by have := mem_range.1 hc; omega)
  · intro R h0 h
    refine ⟨fun c hc => ?_, crChain_backward hq (fun b hb => (hℓ b hb).1) (fun b hb => (hℓ b hb).2) h0 h⟩
    rw [crBound_backward h0 h hc.le]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_Ico.1 hk).1

/-- **Lemma E.6 (RC chains).** The rows are `R_lo, …, R_hi`, `n = hi - lo + 1`, and each `R_b` is matched to the column
`C_{b+1}` above it by `p_b > 0`. The row `i` stands for `R_{lo+i}`, and the column `j` for `C_{lo+1+j}`; so the paper's `i < c`
is `i ≤ j`, its product over `t = i + 1, …, c - 1` is the one over `Ico (i + 1) (j + 1)`, and `hi - i + 1 = n - i`. The ratios
`r_t = p_t² / q_t²` are those of the rows with two links, `t > lo`; at `t = lo` the link `q` is missing. -/
theorem lemma_E6 {n : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < n, 0 < p i) (hq : ∀ t, 1 ≤ t → t < n → 0 < q t) :
    let D := rcChain n q p
    D⁻¹ * D = 1 ∧
    (∀ j i : Fin n, i ≤ j → |D⁻¹ j i| = (p i)⁻¹ * ∏ t ∈ Ico ((i : ℕ) + 1) (j + 1), q t / p t) ∧
    (∀ j i : Fin n, j < i → D⁻¹ j i = 0) ∧
    ((∀ t, 1 ≤ t → t < n → 1 ≤ p t ^ 2 / q t ^ 2) →
      1 / lamMin (Dᵀ * D) ≤ ∑ i ∈ range n, ((n : ℝ) - i) / p i ^ 2 ∧
      ∀ j : Fin n, ∑ i, D⁻¹ j i ^ 2 ≤ ∑ i ∈ range (j + 1), 1 / p i ^ 2) := by
  have hp' : ∀ i < n, p i ≠ 0 := fun i hi => (hp i hi).ne'
  refine ⟨rcChain_inv_mul hp', fun j i h => rcChain_inv_abs hp hq h, fun j i h => ?_,
    fun hr => ⟨rcChain_total hp hq hr, rcChain_row hp hq hr⟩⟩
  rw [rcChain_inv_apply, crChain_inv hp', Matrix.of_apply, crInv,
    ite_eq_right (show ¬(i : ℕ) ≤ j by rw [Fin.lt_def] at h; omega)]

/-- **Lemma E.7 (tall chains).** The rows are `R_lo, …, R_hi`, `m = hi - lo`, and the columns `C_{lo+1}, …, C_hi`. The row `i`
stands for `R_{lo+i}`, so `hi - i` is `m - i` and `i - lo` is `i`. The interior rows are `1 ≤ t < m`. The paper assumes that
`r_t = p_t² / q_t²` is strictly decreasing there; nonincreasing is enough. `D` is injective. -/
theorem lemma_E7 {m : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < m, 0 < p i) (hq : ∀ i, 1 ≤ i → i ≤ m → 0 < q i)
    (hr : ∀ s t, 1 ≤ s → s < t → t < m → p t ^ 2 / q t ^ 2 ≤ p s ^ 2 / q s ^ 2) :
    let D := tallChain m q p
    Function.Injective D.mulVec ∧
      1 / lamMin (Dᵀ * D) ≤ ∑ i ∈ range m, ((m : ℝ) - i) / p i ^ 2 + ∑ i ∈ Ico 1 (m + 1), (i : ℝ) / q i ^ 2 :=
  ⟨injective_of_form (tallChain_form hp hq hr), tallChain_total hp hq hr⟩

end VolumeGap
