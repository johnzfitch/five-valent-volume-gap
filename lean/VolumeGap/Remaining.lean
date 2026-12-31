/-
"The Volume Gap at Five-Valent Vertices": statements of the paper that no other file states, for the
matrices and the sites of the library.

* **Lemma C.1** (shape of the chain, `appA_chains.tex`): `chain_shape`.
* **Lemma 6.9** (inner and outer pairs, `sec6_tone.tex`): `inner_outer_even`, `inner_outer_odd`.
* **Lemma D.2** (identical pairs, `appB_jone.tex`): `identical_pairs`.
* **Lemma G.1** (structural stability, `appF_bounded.tex`): `structural_stability`.
* **Proposition 6.13** (zigzag structure, `sec6_tone.tex`): `zigzag_structure`.
* **Lemma F.1** (`appE_jtwo.tex`, label `lem:rowdiag`), first formula: `row_diagonal_formula`; the second
  formula is `zBlock_gram_sub` of `Grid.lean`.

Spins are doubled natural numbers. The paper takes them positive; every statement here also holds when
some of them are zero, and no positivity is assumed. The numbers are those of the printed paper.
-/
import VolumeGap.RemainingHalf
import VolumeGap.RemainingPairs
import VolumeGap.RemainingStable
import VolumeGap.RemainingZigzag

namespace VolumeGap

open Matrix Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- **Lemma C.1 (shape of the chain).** Let `j₁ = 1/2`, let the total spin be an integer, and let the
invariant space, whose dimension is the number of sites, have dimension at least two. With the doubled
`m = halfLow`, `n = halfHigh`: the chain has `n - m` sites, and its matrix is the Jacobi matrix whose links
carry the labels `l = m + 1, …, n - 1` in order. Every link is of exactly one type, `X` (it raises `b`, and
its value is that of the first pair) or `D` (it raises `c`, second pair). The types alternate.
`m_X ≢ m_D` and `n_X ≢ n_D` modulo two. The first link has the type that does not own `m`, and the last
link the type that does not own `n`. -/
theorem chain_shape (α β : ℝ) (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0)
    (hdim : 2 ≤ (gridSite 1 a₂ a₃ a₄ a₅).card) :
    (gridSite 1 a₂ a₃ a₄ a₅).card = halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅ ∧
    (gridMatrix α β 1 a₂ a₃ a₄ a₅).submatrix (halfEquiv hpar) (halfEquiv hpar) =
      jacobi (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅)
        (fun k => halfLink α β a₂ a₃ a₄ a₅ (halfLow a₂ a₃ a₄ a₅ + k)) ∧
    (∀ l, halfLow a₂ a₃ a₄ a₅ < l → l < halfHigh a₂ a₃ a₄ a₅ →
      (IsXLink a₂ a₃ l ∧ ¬IsDLink a₂ a₃ l ∧ halfLink α β a₂ a₃ a₄ a₅ l = |α| * halfPairLink a₂ a₃ l) ∨
      (IsDLink a₂ a₃ l ∧ ¬IsXLink a₂ a₃ l ∧ halfLink α β a₂ a₃ a₄ a₅ l = |β| * halfPairLink a₄ a₅ l)) ∧
    (∀ l, halfLow a₂ a₃ a₄ a₅ < l → l + 1 < halfHigh a₂ a₃ a₄ a₅ →
      (IsXLink a₂ a₃ l ↔ IsDLink a₂ a₃ (l + 1)) ∧ (IsDLink a₂ a₃ l ↔ IsXLink a₂ a₃ (l + 1))) ∧
    pairLow a₂ a₃ % 2 ≠ pairLow a₄ a₅ % 2 ∧ pairHigh a₂ a₃ % 2 ≠ pairHigh a₄ a₅ % 2 ∧
    ((IsXLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + 1) ∧ pairLow a₂ a₃ < halfLow a₂ a₃ a₄ a₅ ∧
        pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅) ∨
      (IsDLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + 1) ∧ pairLow a₄ a₅ < halfLow a₂ a₃ a₄ a₅ ∧
        pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅)) ∧
    ((IsXLink a₂ a₃ (halfHigh a₂ a₃ a₄ a₅ - 1) ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₂ a₃ ∧
        pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅) ∨
      (IsDLink a₂ a₃ (halfHigh a₂ a₃ a₄ a₅ - 1) ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₄ a₅ ∧
        pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅)) := by
  have hcard : (gridSite 1 a₂ a₃ a₄ a₅).card = halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅ := by
    have := Fintype.card_congr (halfEquiv hpar)
    rwa [Fintype.card_fin, Fintype.card_coe, eq_comm] at this
  rw [hcard] at hdim
  refine ⟨hcard, halfGrid_eq_jacobi α β hpar, fun l h1 h2 => ?_, fun l h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · rw [isXLink_iff (by omega), isDLink_iff (by omega)]
    unfold halfLink
    by_cases h : (l + a₂ + a₃) % 2 = 0
    · exact Or.inl ⟨h, by omega, ite_eq_left h⟩
    · exact Or.inr ⟨by omega, h, ite_eq_right h⟩
  · rw [isXLink_iff (by omega), isDLink_iff (by omega), isXLink_iff (by omega), isDLink_iff (by omega)]
    omega
  · unfold pairLow; omega
  · unfold pairHigh; omega
  · rw [isXLink_iff (by omega), isDLink_iff (by omega)]
    rcases own_first hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rw [isXLink_iff (by omega), isDLink_iff (by omega)]
    rcases own_last hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩

/-- **Lemma 6.9 (inner and outer pairs), even number of sites.** Let `j₁ = 1/2`, let the total spin be an
integer, and let `N = n - m > 0` be even. The link number `k` has the label `m + k`. The odd-numbered links
are exactly the links of one pair `O`, with `m_O ≤ m - 1` and `n_O ≥ n + 1`, and the other pair owns `m` and
`n`; the two cases are `O = X` and `O = D`. For an even link at the label `L = m + 2τ` followed by an odd
link, the squared links of `8T` satisfy the two inequalities of the lemma; the denominator is positive. -/
theorem inner_outer_even (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0)
    (hmn : halfLow a₂ a₃ a₄ a₅ < halfHigh a₂ a₃ a₄ a₅)
    (hN : Even (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅)) :
    (((∀ k, 1 ≤ k → halfLow a₂ a₃ a₄ a₅ + k < halfHigh a₂ a₃ a₄ a₅ →
          (Odd k → IsXLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k)) ∧
          (Even k → IsDLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k))) ∧
        pairLow a₂ a₃ + 1 ≤ halfLow a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ + 1 ≤ pairHigh a₂ a₃ ∧
        pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅ ∧ pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅) ∨
      ((∀ k, 1 ≤ k → halfLow a₂ a₃ a₄ a₅ + k < halfHigh a₂ a₃ a₄ a₅ →
          (Odd k → IsDLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k)) ∧
          (Even k → IsXLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k))) ∧
        pairLow a₄ a₅ + 1 ≤ halfLow a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ + 1 ≤ pairHigh a₄ a₅ ∧
        pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅ ∧ pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅)) ∧
    ∀ τ L : ℕ, 1 ≤ τ → L = halfLow a₂ a₃ a₄ a₅ + 2 * τ → L + 1 < halfHigh a₂ a₃ a₄ a₅ →
      0 < halfLink 2 2 a₂ a₃ a₄ a₅ (L + 1) ∧
      halfLink 2 2 a₂ a₃ a₄ a₅ L ^ 2 / halfLink 2 2 a₂ a₃ a₄ a₅ (L + 1) ^ 2 ≤
        ((halfHigh a₂ a₃ a₄ a₅ : ℝ) + L) / (halfHigh a₂ a₃ a₄ a₅ + L + 2) *
          (((L : ℝ) - halfLow a₂ a₃ a₄ a₅) / (L - halfLow a₂ a₃ a₄ a₅ + 2)) ∧
      ((halfHigh a₂ a₃ a₄ a₅ : ℝ) + L) / (halfHigh a₂ a₃ a₄ a₅ + L + 2) *
          (((L : ℝ) - halfLow a₂ a₃ a₄ a₅) / (L - halfLow a₂ a₃ a₄ a₅ + 2)) ≤ (τ : ℝ) / (τ + 1) := by
  rw [Nat.even_iff] at hN
  have own : ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 0 ∧ pairLow a₂ a₃ + 1 ≤ halfLow a₂ a₃ a₄ a₅ ∧
      halfHigh a₂ a₃ a₄ a₅ + 1 ≤ pairHigh a₂ a₃ ∧
      pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅ ∧ pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅) ∨
      ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 1 ∧ pairLow a₄ a₅ + 1 ≤ halfLow a₂ a₃ a₄ a₅ ∧
      halfHigh a₂ a₃ a₄ a₅ + 1 ≤ pairHigh a₄ a₅ ∧
      pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅ ∧ pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅) := by
    rcases own_first hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases own_last hpar with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · exact Or.inl ⟨h1, h2, h5, h3, h6⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr ⟨h1, h2, h5, h3, h6⟩
  refine ⟨?_, fun τ L hτ hL hLn => ?_⟩
  · rcases own with ⟨h0, h⟩ | ⟨h0, h⟩
    · refine Or.inl ⟨fun k hk _ => ⟨fun hk' => ?_, fun hk' => ?_⟩, h⟩
      · rw [isXLink_iff (by omega)]; rw [Nat.odd_iff] at hk'; omega
      · rw [isDLink_iff (by omega)]; rw [Nat.even_iff] at hk'; omega
    · refine Or.inr ⟨fun k hk _ => ⟨fun hk' => ?_, fun hk' => ?_⟩, h⟩
      · rw [isDLink_iff (by omega)]; rw [Nat.odd_iff] at hk'; omega
      · rw [isXLink_iff (by omega)]; rw [Nat.even_iff] at hk'; omega
  · have two : |(2 : ℝ)| = 2 := abs_two
    have key : 0 < halfLink 2 2 a₂ a₃ a₄ a₅ (L + 1) ∧
        halfLink 2 2 a₂ a₃ a₄ a₅ L ^ 2 / halfLink 2 2 a₂ a₃ a₄ a₅ (L + 1) ^ 2 ≤
          ((halfHigh a₂ a₃ a₄ a₅ : ℝ) + L) / (halfHigh a₂ a₃ a₄ a₅ + L + 2) *
            (((L : ℝ) - halfLow a₂ a₃ a₄ a₅) / (L - halfLow a₂ a₃ a₄ a₅ + 2)) := by
      unfold halfLink
      rw [two]
      rcases own with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
      · have r := inner_outer_ratio h3 h4 h1 h2 (L := L) (by omega) hLn
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        exact ⟨mul_pos two_pos r.1, r.2⟩
      · have r := inner_outer_ratio h3 h4 h1 h2 (L := L) (by omega) hLn
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        exact ⟨mul_pos two_pos r.1, r.2⟩
    refine ⟨key.1, key.2, ?_⟩
    have e : (L : ℝ) - halfLow a₂ a₃ a₄ a₅ = 2 * τ := by rw [hL]; push_cast; ring
    rw [e]
    have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
    have h1 : (2 * (τ : ℝ)) / (2 * τ + 2) = τ / (τ + 1) := by field_simp
    rw [h1]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-- **Lemma 6.9 (inner and outer pairs), odd number of sites.** If `N = n - m > 0` is odd, the odd-numbered
links belong to the pair that owns `n`, and the even-numbered links to the pair that owns `m`. Each of
`m`, `n` has only one owner. -/
theorem inner_outer_odd (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0)
    (hN : Odd (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅)) :
    ((∀ k, 1 ≤ k → halfLow a₂ a₃ a₄ a₅ + k < halfHigh a₂ a₃ a₄ a₅ →
          (Odd k → IsXLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k)) ∧
          (Even k → IsDLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k))) ∧
        pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₄ a₅ ∧
        pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅ ∧ pairLow a₂ a₃ < halfLow a₂ a₃ a₄ a₅) ∨
      ((∀ k, 1 ≤ k → halfLow a₂ a₃ a₄ a₅ + k < halfHigh a₂ a₃ a₄ a₅ →
          (Odd k → IsDLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k)) ∧
          (Even k → IsXLink a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + k))) ∧
        pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₂ a₃ ∧
        pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅ ∧ pairLow a₄ a₅ < halfLow a₂ a₃ a₄ a₅) := by
  rw [Nat.odd_iff] at hN
  have own : ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 0 ∧
      pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₄ a₅ ∧
        pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅ ∧ pairLow a₂ a₃ < halfLow a₂ a₃ a₄ a₅) ∨
      ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 1 ∧
      pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅ ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₂ a₃ ∧
        pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅ ∧ pairLow a₄ a₅ < halfLow a₂ a₃ a₄ a₅) := by
    rcases own_first hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases own_last hpar with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · exfalso; omega
    · exact Or.inl ⟨h1, h6, h5, h3, h2⟩
    · exact Or.inr ⟨h1, h6, h5, h3, h2⟩
    · exfalso; omega
  rcases own with ⟨h0, h⟩ | ⟨h0, h⟩
  · refine Or.inl ⟨fun k hk _ => ⟨fun hk' => ?_, fun hk' => ?_⟩, h⟩
    · rw [isXLink_iff (by omega)]; rw [Nat.odd_iff] at hk'; omega
    · rw [isDLink_iff (by omega)]; rw [Nat.even_iff] at hk'; omega
  · refine Or.inr ⟨fun k hk _ => ⟨fun hk' => ?_, fun hk' => ?_⟩, h⟩
    · rw [isDLink_iff (by omega)]; rw [Nat.odd_iff] at hk'; omega
    · rw [isXLink_iff (by omega)]; rw [Nat.even_iff] at hk'; omega

/-- **Lemma D.2 (identical pairs).** Let `j₁ = 1` and let the two pairs be identical, `n₁ = n₂` and
`m₁ = m₂ = m > 0`. In the pencil of Proposition 6.11, with its sites `0, …, len - 1` and the edge number `i`
below the site number `i`: `A⁻ ≡ 0`; both ends are free, that is `A⁺` vanishes at the two outer edges, and it
is positive at the interior edges; the kernel of `ℰ` is the constants; and with `τ` the sum of `1/A⁺` over
the interior edges and `𝕄` the total mass, `∑ μ Φ² ≤ 2 τ 𝕄 ℰ(Φ)` for all `Φ` orthogonal to the kernel, so that
every eigenvalue `ν ≠ 0` of the pencil, the second one in particular, is at least `1/(2 τ 𝕄)`. (For one
site `τ = 0` and there is no eigenvalue `ν ≠ 0`.) -/
theorem identical_pairs (h1 : a₂ + a₃ = a₄ + a₅) (h2 : pairLow a₂ a₃ = pairLow a₄ a₅)
    (h3 : 0 < pairLow a₂ a₃) {τ 𝕄 : ℝ}
    (hτ : τ = ∑ i ∈ Ico 1 (pencilLen a₂ a₃ a₄ a₅), 1 / pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i))
    (hM : 𝕄 = ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i)) :
    1 ≤ pencilLen a₂ a₃ a₄ a₅ ∧ (∀ e, pencilMinus a₂ a₃ a₄ a₅ e = 0) ∧
    pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ 0) = 0 ∧
    pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (pencilLen a₂ a₃ a₄ a₅)) = 0 ∧
    (∀ i, 1 ≤ i → i < pencilLen a₂ a₃ a₄ a₅ → 0 < pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i)) ∧
    (∀ Φ, PencilSupp a₂ a₃ a₄ a₅ Φ → (pencilForm a₂ a₃ a₄ a₅ Φ = 0 ↔
      ∃ c, ∀ i, 1 ≤ i → i ≤ pencilLen a₂ a₃ a₄ a₅ → Φ i = c)) ∧
    (∀ Φ, PencilSupp a₂ a₃ a₄ a₅ Φ →
      ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) = 0 →
        pencilNorm a₂ a₃ a₄ a₅ Φ ≤ 2 * τ * 𝕄 * pencilForm a₂ a₃ a₄ a₅ Φ) ∧
    ∀ (ν : ℝ) (Φ : ℕ → ℝ), ν ≠ 0 → PencilSupp a₂ a₃ a₄ a₅ Φ → Φ ≠ 0 →
      (∀ Ψ, PencilSupp a₂ a₃ a₄ a₅ Ψ →
        pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilForm a₂ a₃ a₄ a₅ Φ - pencilForm a₂ a₃ a₄ a₅ Ψ =
          ν * (pencilNorm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilNorm a₂ a₃ a₄ a₅ Φ -
            pencilNorm a₂ a₃ a₄ a₅ Ψ)) →
      1 ≤ 2 * τ * 𝕄 * ν ∧ 1 / (2 * τ * 𝕄) ≤ ν := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := identical_weights h1 h2 h3
  have hform := identical_form h1 h2 h3
  have hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0 := by omega
  have hmass : ∀ i, 0 < pencilMass (pencilL a₂ a₃ a₄ a₅ i) := fun i => pencilMass_pos (pencilL_pos hpar i)
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact sum_nonneg fun i hi => (one_div_pos.2 (w4 i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2)).le
  have hM0 : 0 ≤ 𝕄 := by rw [hM]; exact sum_nonneg fun i _ => (hmass i).le
  have form0 : ∀ Φ, 0 ≤ pencilForm a₂ a₃ a₄ a₅ Φ := fun Φ => by
    rw [hform]
    exact sum_nonneg fun i hi => mul_nonneg (w4 i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2).le (sq_nonneg _)
  have ker : ∀ Φ, (pencilForm a₂ a₃ a₄ a₅ Φ = 0 ↔
      ∃ c, ∀ i, 1 ≤ i → i ≤ pencilLen a₂ a₃ a₄ a₅ → Φ i = c) := by
    intro Φ
    rw [hform]
    constructor
    · intro h
      rw [sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (w4 i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2).le (sq_nonneg _)] at h
      refine ⟨Φ 1, fun i hi => ?_⟩
      induction i, hi using Nat.le_induction with
      | base => intro _; rfl
      | succ i hi ih =>
        intro hi'
        have h4 := (mul_eq_zero.1 (h i (mem_Ico.2 ⟨hi, hi'⟩))).resolve_left (w4 i hi hi').ne'
        rw [← ih (by omega)]
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
    · rintro ⟨c, hc⟩
      refine sum_eq_zero fun i hi => ?_
      rw [mem_Ico] at hi
      rw [hc i hi.1 (by omega), hc (i + 1) (by omega) (by omega), sub_self]
      ring
  have ray : ∀ Φ, ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) = 0 →
      pencilNorm a₂ a₃ a₄ a₅ Φ ≤ 2 * τ * 𝕄 * pencilForm a₂ a₃ a₄ a₅ Φ := by
    intro Φ hΦ
    refine (identical_poincare h1 h2 h3 hΦ).trans ?_
    rw [← hτ, ← hM]
    refine mul_le_mul_of_nonneg_right ?_ (form0 Φ)
    have := mul_nonneg hτ0 hM0
    linarith
  refine ⟨w0, w1, w2, w3, w4, fun Φ _ => ker Φ, fun Φ _ => ray Φ, fun ν Φ hν hs hne hw => ?_⟩
  -- the eigenvector is orthogonal to the constants
  have hmean : ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) = 0 := by
    let Ψ : ℕ → ℝ := fun i => if 1 ≤ i ∧ i ≤ pencilLen a₂ a₃ a₄ a₅ then 1 else 0
    have hΨ1 : ∀ i, 1 ≤ i → i ≤ pencilLen a₂ a₃ a₄ a₅ → Ψ i = 1 := fun i h4 h5 => ite_eq_left ⟨h4, h5⟩
    have h4 := hw Ψ fun i hi => ite_eq_right (by omega)
    have h5 : pencilForm a₂ a₃ a₄ a₅ Ψ = 0 := (ker Ψ).2 ⟨1, hΨ1⟩
    have h6 : pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) = pencilForm a₂ a₃ a₄ a₅ Φ := by
      rw [hform, hform]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_Ico] at hi
      rw [Pi.add_apply, Pi.add_apply, hΨ1 i hi.1 (by omega), hΨ1 (i + 1) (by omega) (by omega)]
      ring
    rw [h5, h6, sub_self, sub_zero, pencilNorm_polar] at h4
    have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h4.symm).resolve_left hν)).resolve_left two_ne_zero
    rw [← h7]
    refine sum_congr rfl fun i hi => ?_
    rw [hΨ1 (i + 1) (by omega) (by have := mem_range.1 hi; omega), mul_one]
  have hE : pencilForm a₂ a₃ a₄ a₅ Φ = ν * pencilNorm a₂ a₃ a₄ a₅ Φ := by
    have := hw Φ hs
    rw [pencilForm_self, pencilNorm_self] at this
    linarith
  have hNpos : 0 < pencilNorm a₂ a₃ a₄ a₅ Φ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hj' : ¬(j = 0 ∨ pencilLen a₂ a₃ a₄ a₅ < j) := fun h => hj (hs j h)
    refine sum_pos' (fun i _ => mul_nonneg (hmass i).le (sq_nonneg _))
      ⟨j - 1, mem_range.2 (by omega), mul_pos (hmass _) ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact sq_pos_of_ne_zero hj
  have h4 := ray Φ hmean
  rw [hE] at h4
  have h5 : 1 ≤ 2 * τ * 𝕄 * ν := by
    refine le_of_mul_le_mul_right ?_ hNpos
    linarith
  have h6 : 0 ≤ 2 * τ * 𝕄 := by positivity
  have h7 : 0 < 2 * τ * 𝕄 := lt_of_le_of_ne h6 fun h => by rw [← h, zero_mul] at h5; linarith
  exact ⟨h5, (div_le_iff₀ h7).2 (by linarith)⟩

/-- **Lemma G.1 (structural stability).** Fix the bounded legs `j₂, j₃, j₄` and `M₀ = j₁ - j₅` (`D = 2 M₀`),
and use the coordinates `(b, γ)`, `c = s + γ`. If `s ≥ M₀ + j₄` and `s ≥ (j₂ + j₃ + M₀ + j₄)/2`, the sites are
the points of `stableSite a₂ a₃ a₄ D`, a set that does not depend on `s`. If moreover `s ≥ |γ| + 1` for all
sites, the links of `T` between two sites are those of the lemma, all factors being positive. (The
condition `s ≥ 1` of the paper follows from the last one.) -/
theorem structural_stability {D : ℤ} (hD : (S : ℤ) = a₅ + D) (h1 : D + a₄ ≤ S)
    (h2 : (a₂ : ℤ) + a₃ + D + a₄ ≤ 2 * S) :
    gridSite S a₂ a₃ a₄ a₅ = (stableSite a₂ a₃ a₄ D).image (fun q => (q.1, (S : ℤ) + q.2)) ∧
    ((∀ q ∈ stableSite a₂ a₃ a₄ D, |q.2| + 2 ≤ S) → ∀ (B g : ℤ) (b γ s j₄ M₀ : ℝ),
      b = B / 2 → γ = g / 2 → s = (S : ℝ) / 2 → j₄ = (a₄ : ℝ) / 2 → M₀ = (D : ℝ) / 2 →
      ((B - 2, g) ∈ stableSite a₂ a₃ a₄ D → (B, g) ∈ stableSite a₂ a₃ a₄ D →
        tEntry S a₂ a₃ a₄ a₅ (B - 2, S + g) (B, S + g) =
          1 / 4 * √(pairLinkSq a₂ a₃ b) * √(b ^ 2 - γ ^ 2) * √((2 * s + 1 + γ) ^ 2 - b ^ 2) ∧
        0 < pairLinkSq a₂ a₃ b ∧ 0 < b ^ 2 - γ ^ 2 ∧ 0 < (2 * s + 1 + γ) ^ 2 - b ^ 2) ∧
      ((B, g - 2) ∈ stableSite a₂ a₃ a₄ D → (B, g) ∈ stableSite a₂ a₃ a₄ D →
        tEntry S a₂ a₃ a₄ a₅ (B, S + g - 2) (B, S + g) =
          1 / 4 * √(stableK j₄ M₀ b γ) * √(stableN j₄ M₀ b γ s / (4 * (s + γ) ^ 2 - 1)) ∧
        0 < stableK j₄ M₀ b γ ∧ 0 < stableN j₄ M₀ b γ s ∧ 0 < 4 * (s + γ) ^ 2 - 1)) := by
  constructor
  · ext p
    rw [mem_image]
    constructor
    · intro hp
      refine ⟨(p.1, p.2 - S), (stable_shift hD h1 h2).1 (by dsimp only; rwa [add_sub_cancel]), ?_⟩
      dsimp only; rw [add_sub_cancel]
    · rintro ⟨q, hq, rfl⟩
      exact (stable_shift hD h1 h2).2 hq
  · rintro hmax B g b γ s j₄ M₀ rfl rfl rfl rfl rfl
    refine ⟨fun hq0 hq => ?_, fun hq0 hq => ?_⟩
    · obtain ⟨l1, -, -⟩ := stable_links hD h1 h2 hq (hmax _ hq)
      have m0 := mem_stableSite.1 hq0
      have m1 := mem_stableSite.1 hq
      dsimp only at m0 m1
      have r1 : -(B : ℝ) + 2 ≤ g := by exact_mod_cast (by omega : -B + 2 ≤ g)
      have r2 : (g : ℝ) + 2 ≤ B := by exact_mod_cast (by omega : g + 2 ≤ B)
      have r3 : (B : ℝ) ≤ 2 * S + g := by exact_mod_cast (by omega : B ≤ 2 * (S : ℤ) + g)
      refine ⟨?_, pairLinkSq_pos (by omega) (by omega) (by omega) (by omega), by nlinarith, by nlinarith⟩
      have e : tEntry S a₂ a₃ a₄ a₅ (B - 2, S + g) (B, S + g) = gridX S a₂ a₃ (B, S + g) / 4 := by
        unfold tEntry
        rw [linkKernel_symm]
        exact linkKernel_left (B, S + g)
      rw [e, l1]; ring
    · obtain ⟨-, l2, l3⟩ := stable_links hD h1 h2 hq (hmax _ hq)
      have m0 := mem_stableSite.1 hq0
      have m1 := mem_stableSite.1 hq
      have m2 := mem_gridSite.1 ((stable_shift hD h1 h2).2 hq0)
      dsimp only at m0 m1 m2
      have r0 : (0 : ℝ) ≤ a₄ := Nat.cast_nonneg _
      have r1 : -(B : ℝ) + 2 ≤ g := by exact_mod_cast (by omega : -B + 2 ≤ g)
      have r2 : (g : ℝ) ≤ B := by exact_mod_cast m1.2.2.2.1
      have r3 : (B : ℝ) + 2 ≤ 2 * S + g := by exact_mod_cast (by omega : B + 2 ≤ 2 * (S : ℤ) + g)
      have r4 : -(D : ℝ) - a₄ + 2 ≤ g := by exact_mod_cast (by omega : -D - a₄ + 2 ≤ g)
      have r5 : (g : ℝ) ≤ a₄ - D := by exact_mod_cast m1.2.1.2.1
      have r6 : (D : ℝ) + a₄ ≤ S := by exact_mod_cast h1
      refine ⟨?_, ?_, ?_, l3⟩
      · have e : tEntry S a₂ a₃ a₄ a₅ (B, S + g - 2) (B, S + g) = gridD S a₄ a₅ (B, S + g) / 4 := by
          unfold tEntry
          rw [linkKernel_symm]
          exact linkKernel_down (B, S + g)
        rw [e, l2]; ring
      · unfold stableK
        exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
      · unfold stableN
        exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- **Proposition 6.13 (zigzag structure).** Let `s = S/2` be a half-integer. The zigzag number `k`,
`0 ≤ k ≤ s - 1/2`, consists of the rows on the diagonal `d_k = -s + 2k` and of the columns on `d_k + 1`
(doubled: `-S + 4k` and `-S + 4k + 2`).
1. Every site lies in exactly one zigzag; two rows, or two columns, are not linked.
2. `B` is block lower-bidiagonal: a row of the zigzag `k` and a column of the zigzag `l` are linked only if
   `l = k` (the block `D_k`) or `l = k - 1` (the block `N_k`).
3. `D_k` is a single path: the sites of the zigzag can be numbered so that `T` on them is a Jacobi matrix
   with positive links, on which rows and columns alternate.
4. The numbers of its rows and columns differ by `-1`, `0` or `1`.
5. For `k ≥ 1`, `N_kᵀ N_k = r_k D_{k-1}ᵀ D_{k-1} + Λ_k` with `r_k = F(d_k - 1/2)/F(d_k - 3/2)` and `Λ_k`
   diagonal. Here `D_{k-1} = Z(d_k - 1, d_k - 2)`, `N_k = Z(d_k - 1, d_k)`. -/
theorem zigzag_structure (hS : S % 2 = 1) :
    (∀ p ∈ gridSite S a₂ a₃ a₄ a₅, ∃! k : ℕ, 2 * k < S ∧
      (p.1 - p.2 = -(S : ℤ) + 4 * k ∨ p.1 - p.2 = -(S : ℤ) + 4 * k + 2)) ∧
    (∀ (k l : ℕ) (p q : ℤ × ℤ),
      (p.1 - p.2 = -(S : ℤ) + 4 * k ∧ q.1 - q.2 = -(S : ℤ) + 4 * l) ∨
        (p.1 - p.2 = -(S : ℤ) + 4 * k + 2 ∧ q.1 - q.2 = -(S : ℤ) + 4 * l + 2) →
      tEntry S a₂ a₃ a₄ a₅ p q = 0) ∧
    (∀ (k l : ℕ) (p q : ℤ × ℤ), p.1 - p.2 = -(S : ℤ) + 4 * k → q.1 - q.2 = -(S : ℤ) + 4 * l + 2 →
      tEntry S a₂ a₃ a₄ a₅ p q ≠ 0 → l = k ∨ l + 1 = k) ∧
    ∀ k : ℕ, 2 * k < S →
      (∃ (N : ℕ) (c : ℕ → ℝ) (e : Fin N ≃ {p : ℤ × ℤ // p ∈ gridSite S a₂ a₃ a₄ a₅ ∧
          (p.1 - p.2 = -(S : ℤ) + 4 * k ∨ p.1 - p.2 = -(S : ℤ) + 4 * k + 2)}),
        (∀ i j, tEntry S a₂ a₃ a₄ a₅ (e i) (e j) = jacobi N c i j) ∧ (∀ i, 1 ≤ i → i < N → 0 < c i) ∧
        ∀ i j : Fin N, (j : ℕ) = i + 1 →
          ((e i : ℤ × ℤ).1 - (e i : ℤ × ℤ).2 = -(S : ℤ) + 4 * k ↔
            (e j : ℤ × ℤ).1 - (e j : ℤ × ℤ).2 = -(S : ℤ) + 4 * k + 2)) ∧
      ((gridDiag S a₂ a₃ a₄ a₅ (-(S : ℤ) + 4 * k)).card : ℤ) -
        (gridDiag S a₂ a₃ a₄ a₅ (-(S : ℤ) + 4 * k + 2)).card ∈ ({-1, 0, 1} : Set ℤ) ∧
      (1 ≤ k → ∀ (d : ℝ) (δ : ℤ), d = -(S : ℝ) / 2 + 2 * k → δ = -(S : ℤ) + 4 * k - 2 →
        (zBlock S a₂ a₃ a₄ a₅ δ (δ + 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ + 2) =
          (gridF (S / 2) (d - 1 / 2) / gridF (S / 2) (d - 3 / 2)) •
            ((zBlock S a₂ a₃ a₄ a₅ δ (δ - 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ - 2)) +
          Matrix.diagonal fun p : gridDiag S a₂ a₃ a₄ a₅ δ => zLambda S a₂ a₃ a₄ a₅ p) := by
  refine ⟨fun p hp => ?_, fun k l p q h => ?_, fun k l p q hp hq h => ?_, fun k hk => ⟨?_, ?_, ?_⟩⟩
  · have h := mem_gridSite.1 hp
    refine ⟨((p.1 - p.2 + S) / 4).toNat, ?_, fun k hk => ?_⟩
    · dsimp only; omega
    · dsimp only at hk; omega
  · exact linkKernel_eq_zero_of_diag (by omega) (by omega)
  · by_contra hne
    exact h (linkKernel_eq_zero_of_diag (by omega) (by omega))
  · obtain ⟨N, c, r, e, e1, e2, e3⟩ := zigzag_path (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
      (δ := -(S : ℤ) + 4 * k) (by omega) (by omega)
    refine ⟨N, c, e.trans (Equiv.subtypeEquivRight fun p => mem_zigzagSites), e1, e2, fun i j hij => ?_⟩
    have h1 := e3 i
    have h2 := e3 j
    rw [hij] at h2
    change ((e i : ℤ × ℤ).1 - (e i : ℤ × ℤ).2 = _ ↔ (e j : ℤ × ℤ).1 - (e j : ℤ × ℤ).2 = _)
    rw [h1, h2]
    push_cast
    split_ifs <;> omega
  · have h := abs_le.1 (zigzag_imbalance (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
      (δ := -(S : ℤ) + 4 * k) (by omega) (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro hk1 d δ rfl hδ
    have h := zBlock_gram_sub S a₂ a₃ a₄ a₅ δ (by omega)
    have e : (δ : ℝ) = -(S : ℝ) + 4 * k - 2 := by rw [hδ]; push_cast; ring
    rw [e, show (-(S : ℝ) + 4 * k - 2) / 2 + 1 / 2 = -(S : ℝ) / 2 + 2 * k - 1 / 2 by ring,
      show (-(S : ℝ) + 4 * k - 2) / 2 - 1 / 2 = -(S : ℝ) / 2 + 2 * k - 3 / 2 by ring] at h
    exact sub_eq_iff_eq_add'.1 h

/-- **Lemma F.1, the first formula**: `‖B x‖² = ∑_ρ ‖Z(ρ - 1, ρ) x_{ρ-1} + Z(ρ + 1, ρ) x_{ρ+1}‖²`, the sum over
the row diagonals `ρ`. `P` selects the row diagonals, for example `P ρ ↔ (ρ + S) / 2 % 2 = 0`; then the left
side is `‖B x‖²` for the block `B` of `T` with these rows, because `T` links only neighbouring diagonals.
With `P` always true it is `‖T x‖²`. The diagonals are doubled. The second formula is `zBlock_gram_sub`. -/
theorem row_diagonal_formula (S a₂ a₃ a₄ a₅ : ℕ) (P : ℤ → Prop) [DecidablePred P] (x : ℤ × ℤ → ℝ) :
    ∑ p ∈ gridSite S a₂ a₃ a₄ a₅ with P (p.1 - p.2),
        (∑ q ∈ gridSite S a₂ a₃ a₄ a₅, tEntry S a₂ a₃ a₄ a₅ p q * x q) ^ 2 =
      ∑ ρ ∈ (Icc (-(S : ℤ)) S).filter P, ∑ r : gridDiag S a₂ a₃ a₄ a₅ ρ,
        ((zBlock S a₂ a₃ a₄ a₅ (ρ - 2) ρ *ᵥ fun q => x q) r +
          (zBlock S a₂ a₃ a₄ a₅ (ρ + 2) ρ *ᵥ fun q => x q) r) ^ 2 :=
  norm_sq_by_diagonals P x

end VolumeGap
