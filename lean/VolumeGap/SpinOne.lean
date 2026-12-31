/-
"The Volume Gap at Five-Valent Vertices", Section 6.4 and Appendix D: the slice `j₁ = 1`.
Proposition 6.11 (the pencil), Lemma D.1 (discrete Hardy inequality), Lemma D.2 (identical pairs) and
Theorem 6.12.

At `j₁ = 1` the pair labels on the middle diagonal `b = c = ℓ` have the residue of `(a₂ + a₃)/2` modulo
one, so `ℓ` and the edges are half-integral in general; here `L = 2ℓ`, `E = 2e` are integers.

The proof of Theorem 6.12 here is not the paper's: it needs neither the estimates of the Hardy product
nor the finite computation, and it gives the constant `4 √2` (`pencil_gap`, `spin_one_gap_sqrt_two`).
See `SpinOneGap.lean`.
-/
import VolumeGap.SpinOneGrid
import VolumeGap.SpinOneGap

namespace VolumeGap

open Matrix Finset Module.End

/-! ### FROZEN definitions -/

/-- `P_i(e) = max(0, (n_i² - e²)(e² - m_i²))` with `n = (a + b)/2 + 1`, `m = |a - b|/2`. -/
noncomputable def pencilP (a b : ℕ) (e : ℝ) : ℝ :=
  max 0 (((((a : ℝ) + b) / 2 + 1) ^ 2 - e ^ 2) * (e ^ 2 - (((a : ℝ) - b) / 2) ^ 2))

/-- `A⁺_e = (√P₁ + √P₂)² / (8e)`. -/
noncomputable def pencilPlus (a₂ a₃ a₄ a₅ : ℕ) (e : ℝ) : ℝ :=
  (√(pencilP a₂ a₃ e) + √(pencilP a₄ a₅ e)) ^ 2 / (8 * e)

/-- `A⁻_e = (√P₁ - √P₂)² / (8e)`. -/
noncomputable def pencilMinus (a₂ a₃ a₄ a₅ : ℕ) (e : ℝ) : ℝ :=
  (√(pencilP a₂ a₃ e) - √(pencilP a₄ a₅ e)) ^ 2 / (8 * e)

/-- `lo = max(m₁, m₂)`, raised to `1` if both are `0`, doubled. -/
def pencilLo (a₂ a₃ a₄ a₅ : ℕ) : ℕ :=
  let l := max ((a₂ - a₃) + (a₃ - a₂)) ((a₄ - a₅) + (a₅ - a₄)); if l = 0 then 2 else l

/-- The number of diagonal sites, `hi - lo + 1` with `hi = min(n₁, n₂) - 1`. -/
def pencilLen (a₂ a₃ a₄ a₅ : ℕ) : ℕ := (min (a₂ + a₃) (a₄ + a₅) + 2 - pencilLo a₂ a₃ a₄ a₅) / 2

/-- `ℓ` at the site number `i`. -/
noncomputable def pencilL (a₂ a₃ a₄ a₅ i : ℕ) : ℝ := (pencilLo a₂ a₃ a₄ a₅ : ℝ) / 2 + i

/-- The mass `μ_ℓ = (2ℓ + 1)/(ℓ(ℓ + 1))`. -/
noncomputable def pencilMass (l : ℝ) : ℝ := (2 * l + 1) / (l * (l + 1))

/-- The form `ℰ(Φ)`: the sum over the edges `e = lo, …, hi + 1` with `Φ_{lo-1} = Φ_{hi+1} = 0`. The
function `Φ : ℕ → ℝ` is indexed by the site number plus one, so `Φ 0 = 0` is the left ghost. -/
noncomputable def pencilForm (a₂ a₃ a₄ a₅ : ℕ) (Φ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅ + 1),
    (pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * (Φ (i + 1) - Φ i) ^ 2 +
      pencilMinus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * (Φ (i + 1) + Φ i) ^ 2)

/-- `∑ μ_ℓ Φ_ℓ²`. -/
noncomputable def pencilNorm (a₂ a₃ a₄ a₅ : ℕ) (Φ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅),
    pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) ^ 2

/-- `Φ` vanishes outside the sites `1, …, len`. -/
def PencilSupp (a₂ a₃ a₄ a₅ : ℕ) (Φ : ℕ → ℝ) : Prop :=
  ∀ i, i = 0 ∨ pencilLen a₂ a₃ a₄ a₅ < i → Φ i = 0

variable {a₂ a₃ a₄ a₅ : ℕ}

/-! ### The labels of the sites and the edges -/

lemma pencilLo_facts (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) :
    1 ≤ pencilLo a₂ a₃ a₄ a₅ ∧ pencilLo a₂ a₃ a₄ a₅ % 2 = (a₂ + a₃) % 2 ∧
      a₂ ≤ pencilLo a₂ a₃ a₄ a₅ + a₃ ∧ a₃ ≤ pencilLo a₂ a₃ a₄ a₅ + a₂ ∧
      a₄ ≤ pencilLo a₂ a₃ a₄ a₅ + a₅ ∧ a₅ ≤ pencilLo a₂ a₃ a₄ a₅ + a₄ ∧
      (pencilLo a₂ a₃ a₄ a₅ = 1 → (a₂ = a₃ + 1 ∨ a₃ = a₂ + 1) ∧ (a₄ = a₅ + 1 ∨ a₅ = a₄ + 1)) ∧
      ((pencilLo a₂ a₃ a₄ a₅ = 2 ∧ a₂ = a₃ ∧ a₄ = a₅) ∨ pencilLo a₂ a₃ a₄ a₅ = a₂ - a₃ + (a₃ - a₂) ∨
        pencilLo a₂ a₃ a₄ a₅ = a₄ - a₅ + (a₅ - a₄)) := by
  unfold pencilLo
  dsimp only
  split_ifs <;> omega

/-- The diagonal sites are the points `(lo + 2 i, lo + 2 i)` with `i < len`. -/
lemma diag_mem_iff (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) (L : ℤ) :
    (L, L) ∈ gridSite 2 a₂ a₃ a₄ a₅ ↔
      ∃ i < pencilLen a₂ a₃ a₄ a₅, L = (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pencilLo_facts hpar
  rw [mem_gridSite]
  unfold pencilLen
  dsimp only
  generalize pencilLo a₂ a₃ a₄ a₅ = l at *
  constructor
  · rintro ⟨⟨c1, c2, c3, c4⟩, ⟨c5, c6, c7, c8⟩, -, -, c9, c10⟩
    clear h7
    have hL : (l : ℤ) ≤ L ∧ (L - l) % 2 = 0 := by
      constructor
      · rcases h8 with h8 | h8 | h8 <;> omega
      · omega
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, L = l + 2 * i := ⟨((L - l) / 2).toNat, by omega⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    clear h7 h8
    have hi' : l + 2 * i ≤ a₂ + a₃ ∧ l + 2 * i ≤ a₄ + a₅ := by omega
    clear hi
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

lemma pencilL_pos (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) (i : ℕ) : 0 < pencilL a₂ a₃ a₄ a₅ i := by
  have h : (1 : ℝ) ≤ pencilLo a₂ a₃ a₄ a₅ := by exact_mod_cast (pencilLo_facts hpar).1
  unfold pencilL
  positivity

lemma pencilMass_pos {l : ℝ} (hl : 0 < l) : 0 < pencilMass l := by
  unfold pencilMass; positivity

/-! ### The links at `s = 1` -/

lemma sqrt_pencilP (a b : ℕ) (e : ℝ) : √(pencilP a b e) =
    √(((((a : ℝ) + b) / 2 + 1) ^ 2 - e ^ 2) * (e ^ 2 - (((a : ℝ) - b) / 2) ^ 2)) := by
  unfold pencilP
  rcases le_total 0 (((((a : ℝ) + b) / 2 + 1) ^ 2 - e ^ 2) * (e ^ 2 - (((a : ℝ) - b) / 2) ^ 2)) with
    h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]

/-- The link of the edge `e` for one pair, after the substitution `φ = z Φ`. -/
noncomputable def edgeK (a b : ℕ) (e : ℝ) : ℝ := √(pencilP a b e) * √(4 / e)

/-- The link from `(L - 2, L)` to the diagonal site `(L, L)`, times `z_ℓ`. -/
lemma link_upper (a b : ℕ) {L : ℤ} (hL : 2 ≤ L) :
    gridX 2 a b (L, L) * √(pencilMass ((L : ℝ) / 2)) = edgeK a b ((L : ℝ) / 2) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (0 : ℝ) < 4 * ((L : ℝ) / 2) ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ gridF ((2 : ℕ) / 2) (((L : ℝ) - L) / 2 - 1 / 2) *
      gridG ((2 : ℕ) / 2) (((L : ℝ) + L) / 2) := by
    unfold gridF gridG; push_cast; nlinarith
  have h3 := (pencilMass_pos (show 0 < (L : ℝ) / 2 by linarith)).le
  unfold gridX edgeK
  dsimp only
  rw [sqrt_pencilP, ← Real.sqrt_mul' _ h2, ← Real.sqrt_mul' _ h3, ← Real.sqrt_mul' _ (by positivity)]
  congr 1
  unfold pairLinkSq gridF gridG pencilMass
  have h4 : (L : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (L : ℝ) + 1 ≠ 0 := by linarith
  have h6 : (L : ℝ) + 2 ≠ 0 := by linarith
  have h7 : (L : ℝ) ≠ 0 := by linarith
  rw [show 4 * ((L : ℝ) / 2) ^ 2 - 1 = (L - 1) * (L + 1) by ring]
  push_cast
  field_simp
  ring

/-- The link from the diagonal site `(L, L)` to `(L + 2, L)`, times `z_ℓ`. -/
lemma link_lower (a b : ℕ) {L : ℤ} (hL : 1 ≤ L) :
    gridX 2 a b (L + 2, L) * √(pencilMass ((L : ℝ) / 2)) = edgeK a b ((L : ℝ) / 2 + 1) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : 0 ≤ gridF ((2 : ℕ) / 2) ((((L + 2 : ℤ) : ℝ) - L) / 2 - 1 / 2) *
      gridG ((2 : ℕ) / 2) ((((L + 2 : ℤ) : ℝ) + L) / 2) := by
    unfold gridF gridG; push_cast; nlinarith
  have h3 := (pencilMass_pos (show 0 < (L : ℝ) / 2 by linarith)).le
  unfold gridX edgeK
  dsimp only
  rw [sqrt_pencilP, ← Real.sqrt_mul' _ h2, ← Real.sqrt_mul' _ h3, ← Real.sqrt_mul' _ (by positivity)]
  congr 1
  unfold pairLinkSq gridF gridG pencilMass
  push_cast
  have h4 : (L : ℝ) + 3 ≠ 0 := by linarith
  have h5 : (L : ℝ) + 1 ≠ 0 := by linarith
  have h6 : (L : ℝ) + 2 ≠ 0 := by linarith
  have h7 : (L : ℝ) ≠ 0 := by linarith
  rw [show 4 * (((L : ℝ) + 2) / 2) ^ 2 - 1 = (L + 1) * (L + 3) by ring]
  field_simp
  ring

/-! ### The rows of the pencil -/

/-- The row of the site number `i` of the matrix of `ℰ`, applied to `Φ`. -/
noncomputable def pencilRow (a₂ a₃ a₄ a₅ : ℕ) (Φ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * (Φ (i + 1) - Φ i) +
      pencilMinus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * (Φ (i + 1) + Φ i)) -
    (pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (i + 1)) * (Φ (i + 2) - Φ (i + 1)) -
      pencilMinus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (i + 1)) * (Φ (i + 2) + Φ (i + 1)))

lemma pencilForm_polar (Φ : ℕ → ℝ) {Ψ : ℕ → ℝ} (hΨ : PencilSupp a₂ a₃ a₄ a₅ Ψ) :
    pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilForm a₂ a₃ a₄ a₅ Φ - pencilForm a₂ a₃ a₄ a₅ Ψ =
      2 * ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilRow a₂ a₃ a₄ a₅ Φ i * Ψ (i + 1) := by
  have h0 := hΨ 0 (Or.inl rfl)
  have hn := hΨ (pencilLen a₂ a₃ a₄ a₅ + 1) (Or.inr (Nat.lt_succ_self _))
  unfold pencilForm pencilRow
  generalize pencilLen a₂ a₃ a₄ a₅ = n at hn ⊢
  generalize pencilL a₂ a₃ a₄ a₅ = l
  generalize pencilPlus a₂ a₃ a₄ a₅ = p
  generalize pencilMinus a₂ a₃ a₄ a₅ = q
  have e : ∑ i ∈ range (n + 1), (p (l i) * (Φ (i + 1) - Φ i) + q (l i) * (Φ (i + 1) + Φ i)) *
        Ψ (i + 1) - ∑ i ∈ range (n + 1), (p (l i) * (Φ (i + 1) - Φ i) -
          q (l i) * (Φ (i + 1) + Φ i)) * Ψ i =
      ∑ i ∈ range n, ((p (l i) * (Φ (i + 1) - Φ i) + q (l i) * (Φ (i + 1) + Φ i)) -
        (p (l (i + 1)) * (Φ (i + 2) - Φ (i + 1)) - q (l (i + 1)) * (Φ (i + 2) + Φ (i + 1)))) *
          Ψ (i + 1) := by
    rw [sum_range_succ, sum_range_succ' (fun i => (p (l i) * (Φ (i + 1) - Φ i) -
      q (l i) * (Φ (i + 1) + Φ i)) * Ψ i), h0, hn, mul_zero, mul_zero, add_zero, add_zero,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [← e, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma pencilNorm_polar (Φ Ψ : ℕ → ℝ) :
    pencilNorm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilNorm a₂ a₃ a₄ a₅ Φ - pencilNorm a₂ a₃ a₄ a₅ Ψ =
      2 * ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅),
        pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) * Ψ (i + 1) := by
  unfold pencilNorm
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- The weak form of the pencil equation is the system of its rows. -/
lemma pencil_weak_iff (Φ : ℕ → ℝ) (ν : ℝ) :
    (∀ Ψ, PencilSupp a₂ a₃ a₄ a₅ Ψ →
        pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilForm a₂ a₃ a₄ a₅ Φ - pencilForm a₂ a₃ a₄ a₅ Ψ =
          ν * (pencilNorm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilNorm a₂ a₃ a₄ a₅ Φ -
            pencilNorm a₂ a₃ a₄ a₅ Ψ)) ↔
      ∀ i < pencilLen a₂ a₃ a₄ a₅, pencilRow a₂ a₃ a₄ a₅ Φ i =
        ν * (pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1)) := by
  constructor
  · intro h i hi
    have hs : PencilSupp a₂ a₃ a₄ a₅ (Pi.single (i + 1) 1) := fun j hj => by
      rw [Pi.single_eq_of_ne (by omega)]
    have h1 := h _ hs
    rw [pencilForm_polar Φ hs, pencilNorm_polar] at h1
    simp only [Pi.single_apply, Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_range, hi, ite_true] at h1
    linarith
  · intro h Ψ hΨ
    rw [pencilForm_polar Φ hΨ, pencilNorm_polar, mul_left_comm, mul_sum _ _ ν]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [h i (mem_range.1 hi)]; ring

/-- The substitution `φ_ℓ = (-1)^i z_ℓ Φ_ℓ` carries `BᵀB` to the rows of the pencil. -/
lemma gridOp_sq_eq_row (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) {φ : ℤ → ℝ} {Φ : ℕ → ℝ} (h0 : Φ 0 = 0)
    (hg : φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) - 2) = 0)
    (hφ : ∀ i : ℕ, φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) =
      (-1) ^ i * √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) * Φ (i + 1)) (i : ℕ) :
    √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) *
        gridOp 2 2 2 a₂ a₃ a₄ a₅ (gridOp 2 2 2 a₂ a₃ a₄ a₅ (onDiag φ))
          ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i, (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) =
      64 * ((-1) ^ i * pencilRow a₂ a₃ a₄ a₅ Φ i) := by
  have hlo := pencilLo_facts hpar
  have hLR : ∀ i : ℕ, (((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i : ℤ) : ℝ) / 2 = pencilL a₂ a₃ a₄ a₅ i :=
    fun i => by unfold pencilL; push_cast; ring
  have hLs : ∀ i : ℕ, pencilL a₂ a₃ a₄ a₅ (i + 1) = pencilL a₂ a₃ a₄ a₅ i + 1 := fun i => by
    unfold pencilL; push_cast; ring
  have hU : ∀ a b : ℕ, (pencilLo a₂ a₃ a₄ a₅ = 1 → a = b + 1 ∨ b = a + 1) → ∀ i : ℕ,
      gridX 2 a b ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i, (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) *
        √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) = edgeK a b (pencilL a₂ a₃ a₄ a₅ i) := by
    intro a b hab i
    by_cases h2 : 2 ≤ (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i
    · rw [← hLR i]; exact link_upper a b h2
    · have h1 : pencilLo a₂ a₃ a₄ a₅ = 1 := by omega
      obtain rfl : i = 0 := by omega
      rw [gridX_eq_zero (by dsimp only; have := hab h1; omega), zero_mul]
      unfold edgeK
      rw [sqrt_pencilP]
      have : pencilL a₂ a₃ a₄ a₅ 0 = 1 / 2 := by unfold pencilL; rw [h1]; norm_num
      rw [this]
      rcases hab h1 with rfl | rfl
      · push_cast
        rw [show ((1 : ℝ) / 2) ^ 2 - (((b : ℝ) + 1 - b) / 2) ^ 2 = 0 by ring]; simp
      · push_cast
        rw [show ((1 : ℝ) / 2) ^ 2 - (((a : ℝ) - (a + 1)) / 2) ^ 2 = 0 by ring]; simp
  have hW : ∀ (a b i : ℕ),
      gridX 2 a b ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i + 2, (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) *
        √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) = edgeK a b (pencilL a₂ a₃ a₄ a₅ (i + 1)) := by
    intro a b i
    rw [hLs, ← hLR i]; exact link_lower a b (by omega)
  -- the three values of `φ` that occur
  have hW' : ∀ a b : ℕ, gridX 2 a b ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i,
        (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i - 2) * φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i - 2) =
      -((-1) ^ i * edgeK a b (pencilL a₂ a₃ a₄ a₅ i) * Φ i) := by
    intro a b
    rcases i with _ | j
    · rw [h0, show (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * (0 : ℕ) - 2 = pencilLo a₂ a₃ a₄ a₅ - 2 by
        push_cast; ring, hg]
      ring
    · have := hW a b j
      rw [show (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * (j + 1 : ℕ) - 2 = pencilLo a₂ a₃ a₄ a₅ + 2 * j by
        push_cast; ring, show (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * (j + 1 : ℕ) =
          pencilLo a₂ a₃ a₄ a₅ + 2 * j + 2 by push_cast; ring, hφ, ← this, pow_succ]
      ring
  have hU' : ∀ a b : ℕ, (pencilLo a₂ a₃ a₄ a₅ = 1 → a = b + 1 ∨ b = a + 1) →
      gridX 2 a b ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i + 2,
        (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i + 2) * φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i + 2) =
      -((-1) ^ i * edgeK a b (pencilL a₂ a₃ a₄ a₅ (i + 1)) * Φ (i + 2)) := by
    intro a b hab
    have := hU a b hab (i + 1)
    rw [show (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i + 2 = pencilLo a₂ a₃ a₄ a₅ + 2 * (i + 1 : ℕ) by
      push_cast; ring, hφ, ← this, pow_succ]
    ring
  have u1 := hU a₂ a₃ (fun h => (hlo.2.2.2.2.2.2.1 h).1) i
  have u2 := hU a₄ a₅ (fun h => (hlo.2.2.2.2.2.2.1 h).2) i
  have w1 := hW a₂ a₃ i
  have w2 := hW a₄ a₅ i
  rw [gridOp_sq_onDiag, hW', hW', hU' a₂ a₃ (fun h => (hlo.2.2.2.2.2.2.1 h).1),
    hU' a₄ a₅ (fun h => (hlo.2.2.2.2.2.2.1 h).2), hφ i]
  have hK : ∀ (a b c d : ℕ) (j : ℕ), edgeK a b (pencilL a₂ a₃ a₄ a₅ j) *
      edgeK c d (pencilL a₂ a₃ a₄ a₅ j) = 4 * (√(pencilP a b (pencilL a₂ a₃ a₄ a₅ j)) *
        √(pencilP c d (pencilL a₂ a₃ a₄ a₅ j))) / pencilL a₂ a₃ a₄ a₅ j := by
    intro a b c d j
    have h1 := pencilL_pos hpar j
    have h2 := Real.mul_self_sqrt (show 0 ≤ 4 / pencilL a₂ a₃ a₄ a₅ j by positivity)
    unfold edgeK
    calc _ = √(pencilP a b (pencilL a₂ a₃ a₄ a₅ j)) * √(pencilP c d (pencilL a₂ a₃ a₄ a₅ j)) *
          (√(4 / pencilL a₂ a₃ a₄ a₅ j) * √(4 / pencilL a₂ a₃ a₄ a₅ j)) := by ring
      _ = _ := by rw [h2]; ring
  have l0 := (pencilL_pos hpar i).ne'
  have l1 := (pencilL_pos hpar (i + 1)).ne'
  trans 4 * (-1) ^ i *
      ((edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) * edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) +
          edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i)) * Φ (i + 1) -
        2 * (edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) * edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i)) * Φ i +
        (edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ (i + 1)) * edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ (i + 1)) +
          edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (i + 1)) * edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (i + 1))) *
            Φ (i + 1) -
        2 * (edgeK a₂ a₃ (pencilL a₂ a₃ a₄ a₅ (i + 1)) *
          edgeK a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (i + 1))) * Φ (i + 2))
  · rw [← u1, ← u2, ← w1, ← w2]; ring
  · rw [hK, hK, hK, hK, hK, hK]
    unfold pencilRow pencilPlus pencilMinus
    field_simp
    ring

/-! ### The lower bound -/

/-- `P` is a polynomial between its zeros. -/
lemma pencilP_eq {a b L : ℕ} (h1 : a ≤ L + b) (h2 : b ≤ L + a) (h3 : L ≤ a + b + 2) :
    pencilP a b ((L : ℝ) / 2) = ((((a : ℝ) + b) / 2 + 1) ^ 2 - ((L : ℝ) / 2) ^ 2) *
      (((L : ℝ) / 2) ^ 2 - (((a : ℝ) - b) / 2) ^ 2) := by
  have h1' : (a : ℝ) ≤ L + b := by exact_mod_cast h1
  have h2' : (b : ℝ) ≤ L + a := by exact_mod_cast h2
  have h3' : (L : ℝ) ≤ a + b + 2 := by exact_mod_cast h3
  unfold pencilP
  refine max_eq_right (mul_nonneg ?_ ?_)
  · nlinarith [mul_nonneg (sub_nonneg.2 h3') (show (0 : ℝ) ≤ a + b + 2 + L by positivity)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2')]

lemma pencilForm_self (Φ : ℕ → ℝ) :
    pencilForm a₂ a₃ a₄ a₅ (Φ + Φ) = 4 * pencilForm a₂ a₃ a₄ a₅ Φ := by
  unfold pencilForm
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

lemma pencilNorm_self (Φ : ℕ → ℝ) :
    pencilNorm a₂ a₃ a₄ a₅ (Φ + Φ) = 4 * pencilNorm a₂ a₃ a₄ a₅ Φ := by
  unfold pencilNorm
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

/-- Every positive eigenvalue of the pencil is at least `1/2`. -/
theorem pencil_gap (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) {ν : ℝ} (hν : 0 < ν) {Φ : ℕ → ℝ}
    (hsupp : PencilSupp a₂ a₃ a₄ a₅ Φ) (hne : Φ ≠ 0)
    (hw : ∀ Ψ, PencilSupp a₂ a₃ a₄ a₅ Ψ →
      pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilForm a₂ a₃ a₄ a₅ Φ - pencilForm a₂ a₃ a₄ a₅ Ψ =
        ν * (pencilNorm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilNorm a₂ a₃ a₄ a₅ Φ -
          pencilNorm a₂ a₃ a₄ a₅ Ψ)) : 1 / 2 ≤ ν := by
  have h0 := hsupp 0 (Or.inl rfl)
  have hn := hsupp (pencilLen a₂ a₃ a₄ a₅ + 1) (Or.inr (Nat.lt_succ_self _))
  -- `ℰ(Φ) = ν ∑ μ Φ²`, and the sum is positive
  have hE : pencilForm a₂ a₃ a₄ a₅ Φ = ν * pencilNorm a₂ a₃ a₄ a₅ Φ := by
    have := hw Φ hsupp
    rw [pencilForm_self, pencilNorm_self] at this
    linarith
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk, hkj⟩ : ∃ k < pencilLen a₂ a₃ a₄ a₅, j = k + 1 := by
    have : ¬(j = 0 ∨ pencilLen a₂ a₃ a₄ a₅ < j) := fun h => hj (hsupp j h)
    exact ⟨j - 1, by omega, by omega⟩
  have hN : 0 < pencilNorm a₂ a₃ a₄ a₅ Φ := by
    have hm := fun i => pencilMass_pos (pencilL_pos (a₂ := a₂) (a₃ := a₃) hpar i)
    refine sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) ⟨k, mem_range.2 hk, ?_⟩
    rw [← hkj]
    exact mul_pos (hm k) (sq_pos_of_ne_zero hj)
  have hrow := (pencil_weak_iff Φ ν).1 hw
  -- the labels
  obtain ⟨f1, f2, f3, f4, f5, f6, -, f8⟩ := pencilLo_facts hpar
  have hlen : pencilLen a₂ a₃ a₄ a₅ =
    (min (a₂ + a₃) (a₄ + a₅) + 2 - pencilLo a₂ a₃ a₄ a₅) / 2 := rfl
  have hr1 : ∀ i ≤ pencilLen a₂ a₃ a₄ a₅, pencilLo a₂ a₃ a₄ a₅ + 2 * i ≤ a₂ + a₃ + 2 := by omega
  have hr2 : ∀ i ≤ pencilLen a₂ a₃ a₄ a₅, pencilLo a₂ a₃ a₄ a₅ + 2 * i ≤ a₄ + a₅ + 2 := by omega
  have hL : ∀ i, pencilL a₂ a₃ a₄ a₅ i = ((pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ) : ℝ) / 2 := fun i => by
    unfold pencilL; push_cast; ring
  have he : ∀ i, 1 / 2 ≤ pencilL a₂ a₃ a₄ a₅ i := fun i => by
    have h1 : (1 : ℝ) ≤ ((pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [hL]; linarith
  have hs : ∀ i, pencilL a₂ a₃ a₄ a₅ (i + 1) = pencilL a₂ a₃ a₄ a₅ i + 1 := fun i => by
    unfold pencilL; push_cast; ring
  have hP1 : ∀ i ≤ pencilLen a₂ a₃ a₄ a₅, pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) =
      ((((a₂ : ℝ) + a₃) / 2 + 1) ^ 2 - pencilL a₂ a₃ a₄ a₅ i ^ 2) *
        (pencilL a₂ a₃ a₄ a₅ i ^ 2 - (((a₂ : ℝ) - a₃) / 2) ^ 2) := fun i hi => by
    rw [hL]; exact pencilP_eq (by omega) (by omega) (hr1 i hi)
  have hP2 : ∀ i ≤ pencilLen a₂ a₃ a₄ a₅, pencilP a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) =
      ((((a₄ : ℝ) + a₅) / 2 + 1) ^ 2 - pencilL a₂ a₃ a₄ a₅ i ^ 2) *
        (pencilL a₂ a₃ a₄ a₅ i ^ 2 - (((a₄ : ℝ) - a₅) / 2) ^ 2) := fun i hi => by
    rw [hL]; exact pencilP_eq (by omega) (by omega) (hr2 i hi)
  have hP0 : ∀ (a b : ℕ) (x : ℝ), 0 ≤ pencilP a b x := fun a b x => le_max_left _ _
  have hfin : 1 / 2 * pencilNorm a₂ a₃ a₄ a₅ Φ ≤ pencilForm a₂ a₃ a₄ a₅ Φ → 1 / 2 ≤ ν := fun h =>
    le_of_mul_le_mul_right (h.trans_eq hE) hN
  by_cases hid : a₂ + a₃ = a₄ + a₅ ∧ |(a₂ : ℤ) - a₃| = |(a₄ : ℤ) - a₅|
  · -- identical pairs
    obtain ⟨hid1, hid2⟩ := hid
    have g1 : (a₂ : ℝ) + a₃ = a₄ + a₅ := by exact_mod_cast hid1
    have g2 : ((a₂ : ℝ) - a₃) ^ 2 = ((a₄ : ℝ) - a₅) ^ 2 := by
      exact_mod_cast (sq_eq_sq_iff_abs_eq_abs _ _).2 hid2
    have hPP : ∀ x, pencilP a₄ a₅ x = pencilP a₂ a₃ x := fun x => by
      unfold pencilP; rw [div_pow _ _ 2, div_pow ((a₂ : ℝ) - a₃), g1, g2]
    have hplus : ∀ i, pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) =
        pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) / (2 * pencilL a₂ a₃ a₄ a₅ i) := fun i => by
      have h1 := Real.sq_sqrt (hP0 a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i))
      have h2 : pencilL a₂ a₃ a₄ a₅ i ≠ 0 := by linarith [he i]
      unfold pencilPlus
      rw [hPP, ← two_mul, mul_pow, h1]; field_simp; ring
    have hminus : ∀ i, pencilMinus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) = 0 := fun i => by
      unfold pencilMinus; rw [hPP, sub_self]; simp
    have hform : pencilForm a₂ a₃ a₄ a₅ Φ = ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅ + 1),
        pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) / (2 * pencilL a₂ a₃ a₄ a₅ i) *
          (Φ (i + 1) - Φ i) ^ 2 :=
      sum_congr rfl fun i _ => by rw [hplus, hminus, zero_mul, add_zero]
    by_cases hm : a₂ = a₃
    · -- `m = 0`
      have hm' : a₄ = a₅ := by
        rw [hm, sub_self, abs_zero, eq_comm, abs_eq_zero] at hid2; omega
      have hlo : pencilLo a₂ a₃ a₄ a₅ = 2 := by omega
      refine hfin ?_
      rw [hform]
      refine chain_gap_zero (N := ((a₂ : ℝ) + a₃) / 2 + 1) (fun i => ?_) (fun i _ => hP0 _ _ _)
        (fun i hi => ?_) h0 hn
      · rw [hL, hlo]; push_cast; ring
      · rw [hP1 i hi, hm]; ring
    · -- `m > 0`
      have hlo : pencilLo a₂ a₃ a₄ a₅ = a₂ - a₃ + (a₃ - a₂) := by
        have h1 : ((a₂ - a₃ + (a₃ - a₂) : ℕ) : ℤ) = |(a₂ : ℤ) - a₃| := by
          rcases abs_cases ((a₂ : ℤ) - a₃) with h | h <;> omega
        have h2 : ((a₄ - a₅ + (a₅ - a₄) : ℕ) : ℤ) = |(a₄ : ℤ) - a₅| := by
          rcases abs_cases ((a₄ : ℤ) - a₅) with h | h <;> omega
        rcases f8 with h | h | h <;> omega
      have h32 : 3 / 2 ≤ ν := by
        refine chain_gap_pos (n := pencilLen a₂ a₃ a₄ a₅) (Φ := Φ) he hs (fun i _ => hP0 a₂ a₃ _)
          hP1 ?_ ?_ h0 hn (fun i hi => ?_) ?_
        · have h1 : (((pencilLo a₂ a₃ a₄ a₅ + 2 * 0 : ℕ) : ℝ)) ^ 2 = ((a₂ : ℝ) - a₃) ^ 2 := by
            have : ((pencilLo a₂ a₃ a₄ a₅ + 2 * 0 : ℕ) : ℤ) ^ 2 = ((a₂ : ℤ) - a₃) ^ 2 := by
              rw [sq_eq_sq_iff_eq_or_eq_neg]; omega
            exact_mod_cast this
          rw [hP1 0 (Nat.zero_le _), hL, div_pow _ _ 2, div_pow ((a₂ : ℝ) - a₃), h1]; ring
        · have h1 : ((pencilLo a₂ a₃ a₄ a₅ + 2 * pencilLen a₂ a₃ a₄ a₅ : ℕ) : ℝ) = a₂ + a₃ + 2 := by
            exact_mod_cast (show pencilLo a₂ a₃ a₄ a₅ + 2 * pencilLen a₂ a₃ a₄ a₅ = a₂ + a₃ + 2 by
              omega)
          rw [hP1 _ le_rfl, hL, h1]; ring
        · have h1 := hrow i hi
          unfold pencilRow at h1
          rw [hplus, hplus, hminus, hminus, zero_mul, zero_mul, add_zero, sub_zero] at h1
          exact h1
        · rw [← hform, hE]; exact mul_pos hν hN
      linarith
  · -- different pairs
    refine hfin ?_
    refine chain_gap_ne (α := (((a₄ : ℝ) + a₅ + 2) ^ 2 + ((a₄ : ℝ) - a₅) ^ 2 -
        ((a₂ : ℝ) + a₃ + 2) ^ 2 - ((a₂ : ℝ) - a₃) ^ 2) / 4)
      (β := (((a₄ : ℝ) + a₅ + 2) ^ 2 * ((a₄ : ℝ) - a₅) ^ 2 -
        ((a₂ : ℝ) + a₃ + 2) ^ 2 * ((a₂ : ℝ) - a₃) ^ 2) / 16)
      he hs (fun i _ => hP0 _ _ _) (fun i _ => hP0 _ _ _) (fun i hi => ?_) (fun i hi => ?_) h0 hn
    · rw [hP1 i hi, hP2 i hi]; ring
    · have r1 := hr1 (i + 1) hi
      have r2 := hr2 (i + 1) hi
      have h1 := pairs_ineq (N₁ := a₂ + a₃ + 2) (N₂ := a₄ + a₅ + 2) (m₁ := |(a₂ : ℤ) - a₃|)
        (m₂ := |(a₄ : ℤ) - a₅|) (L := (pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ)) (abs_nonneg _)
        (abs_nonneg _) (abs_le.2 (by omega)) (abs_le.2 (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (by rcases abs_cases ((a₂ : ℤ) - a₃) with h | h <;> omega)
        (by rcases abs_cases ((a₄ : ℤ) - a₅) with h | h <;> omega)
        (fun h => hid ⟨by omega, h.2⟩)
      rw [sq_abs, sq_abs] at h1
      have h2 : (32 : ℝ) * (((pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ) : ℝ) + 1) ≤
          |((a₄ : ℝ) + a₅ + 2) ^ 2 + ((a₄ : ℝ) - a₅) ^ 2 - ((a₂ : ℝ) + a₃ + 2) ^ 2 -
            ((a₂ : ℝ) - a₃) ^ 2| * (((pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ) : ℝ) *
              (((pencilLo a₂ a₃ a₄ a₅ + 2 * i : ℕ) : ℝ) + 2)) +
          |((a₄ : ℝ) + a₅ + 2) ^ 2 * ((a₄ : ℝ) - a₅) ^ 2 -
            ((a₂ : ℝ) + a₃ + 2) ^ 2 * ((a₂ : ℝ) - a₃) ^ 2| := by exact_mod_cast h1
      rw [hL, abs_div, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
        abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
      linear_combination (1 / 16 : ℝ) * h2

/-! ### FROZEN statements -/

/-- **Proposition 6.11 (the pencil at `j₁ = 1`).** `ν > 0` is a value of `(q/8)²`, that is `±8√ν` are
eigenvalues of `8T`, if and only if `ν` is an eigenvalue of the pencil: there is `Φ ≠ 0` with
`ℰ(Φ, Ψ) = ν ∑ μ Φ Ψ` for all `Ψ`, here in the polarised form. The parity of the spins makes the
grid nonempty. -/
theorem pencil_one (hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0) {ν : ℝ} (hν : 0 < ν) :
    HasEigenvalue (toLin' (gridMatrix 2 2 2 a₂ a₃ a₄ a₅)) (8 * √ν) ↔
      ∃ Φ : ℕ → ℝ, PencilSupp a₂ a₃ a₄ a₅ Φ ∧ Φ ≠ 0 ∧ ∀ Ψ, PencilSupp a₂ a₃ a₄ a₅ Ψ →
        pencilForm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilForm a₂ a₃ a₄ a₅ Φ - pencilForm a₂ a₃ a₄ a₅ Ψ =
          ν * (pencilNorm a₂ a₃ a₄ a₅ (Φ + Ψ) - pencilNorm a₂ a₃ a₄ a₅ Φ -
            pencilNorm a₂ a₃ a₄ a₅ Ψ) := by
  constructor
  · intro h
    obtain ⟨φ, hφ, ⟨L₀, hL₀⟩, he⟩ := (hasEigenvalue_iff_diag (by positivity)).1 h
    have hz : ∀ i, 0 < √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) := fun i =>
      Real.sqrt_pos.2 (pencilMass_pos (pencilL_pos hpar i))
    have hs : ∀ i : ℕ, ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := fun i => by
      rw [← mul_pow]; norm_num
    obtain ⟨Φ, h0, hΦ⟩ : ∃ Φ : ℕ → ℝ, Φ 0 = 0 ∧ ∀ i, Φ (i + 1) =
        (-1) ^ i * φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) /
          √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) :=
      ⟨fun j => Nat.casesOn j 0 fun i => (-1) ^ i * φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) /
          √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)), rfl, fun i => rfl⟩
    have hφ' : ∀ i : ℕ, φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) =
        (-1) ^ i * √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) * Φ (i + 1) := fun i => by
      have h1 := (hz i).ne'
      rw [hΦ]; field_simp; linear_combination -φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) * hs i
    have hg : φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) - 2) = 0 :=
      hφ _ fun hm => by obtain ⟨i, -, hi⟩ := (diag_mem_iff hpar _).1 hm; omega
    refine ⟨Φ, ?_, fun hn => hL₀ ?_, (pencil_weak_iff Φ ν).2 fun i hi => ?_⟩
    · rintro (_ | i) hi
      · exact h0
      · rw [hΦ, hφ _ fun hm => ?_, mul_zero, zero_div]
        obtain ⟨j, hj, hj'⟩ := (diag_mem_iff hpar _).1 hm
        omega
    · by_contra hne
      obtain ⟨i, -, hi⟩ := (diag_mem_iff hpar L₀).1 (by by_contra hm; exact hne (hφ _ hm))
      rw [hi, hφ', hn] at hne
      simp at hne
    · have h1 := gridOp_sq_eq_row hpar h0 hg hφ' i
      rw [he _ ((diag_mem_iff hpar _).2 ⟨i, hi, rfl⟩), hφ', mul_pow, Real.sq_sqrt hν.le] at h1
      have h2 := Real.mul_self_sqrt (pencilMass_pos (pencilL_pos hpar i)).le
      linear_combination (-1 / 64 * (-1) ^ i) * h1 + (ν * Φ (i + 1)) * h2 +
        (ν * √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) * √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) *
          Φ (i + 1) - pencilRow a₂ a₃ a₄ a₅ Φ i) * hs i
  · rintro ⟨Φ, hsupp, hne, hw⟩
    have hw := (pencil_weak_iff Φ ν).1 hw
    have h0 := hsupp 0 (Or.inl rfl)
    have hlo := (pencilLo_facts hpar).1
    obtain ⟨φ, hφd⟩ : ∃ φ : ℤ → ℝ, φ = fun L => if (pencilLo a₂ a₃ a₄ a₅ : ℤ) ≤ L ∧
        (L - pencilLo a₂ a₃ a₄ a₅) % 2 = 0 then
          (-1) ^ ((L - pencilLo a₂ a₃ a₄ a₅) / 2).toNat *
            √(pencilMass (pencilL a₂ a₃ a₄ a₅ ((L - pencilLo a₂ a₃ a₄ a₅) / 2).toNat)) *
              Φ (((L - pencilLo a₂ a₃ a₄ a₅) / 2).toNat + 1) else 0 := ⟨_, rfl⟩
    have hφ' : ∀ i : ℕ, φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i) =
        (-1) ^ i * √(pencilMass (pencilL a₂ a₃ a₄ a₅ i)) * Φ (i + 1) := fun i => by
      rw [hφd]
      dsimp only
      rw [ite_eq_left (by omega), show (((pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i -
        pencilLo a₂ a₃ a₄ a₅) / 2).toNat = i by omega]
    have hg : φ ((pencilLo a₂ a₃ a₄ a₅ : ℤ) - 2) = 0 := by
      rw [hφd]; exact ite_eq_right (by omega)
    refine (hasEigenvalue_iff_diag (by positivity)).2 ⟨φ, fun L hL => ?_, ?_, fun L hL => ?_⟩
    · by_cases hc : (pencilLo a₂ a₃ a₄ a₅ : ℤ) ≤ L ∧ (L - pencilLo a₂ a₃ a₄ a₅) % 2 = 0
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, L = (pencilLo a₂ a₃ a₄ a₅ : ℤ) + 2 * i :=
          ⟨((L - pencilLo a₂ a₃ a₄ a₅) / 2).toNat, by omega⟩
        rw [hφ', hsupp (i + 1) (Or.inr ?_), mul_zero]
        by_contra hi
        exact hL ((diag_mem_iff hpar _).2 ⟨i, by omega, rfl⟩)
      · rw [hφd]; exact ite_eq_right hc
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      rcases j with _ | i
      · exact absurd h0 hj
      · refine ⟨_, (hφ' i).trans_ne ?_⟩
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Real.sqrt_pos.2 (pencilMass_pos (pencilL_pos hpar i))).ne') hj
    · obtain ⟨i, hi, rfl⟩ := (diag_mem_iff hpar L).1 hL
      have hz := Real.sqrt_pos.2 (pencilMass_pos (pencilL_pos hpar i))
      have h1 := gridOp_sq_eq_row hpar h0 hg hφ' i
      rw [hw i hi] at h1
      refine mul_left_cancel₀ hz.ne' (h1.trans ?_)
      rw [hφ', mul_pow, Real.sq_sqrt hν.le]
      linear_combination (-64 * (-1) ^ i * ν * Φ (i + 1)) *
        Real.mul_self_sqrt (pencilMass_pos (pencilL_pos hpar i)).le

/-- **Lemma D.1 (discrete Hardy inequality).** Conductances `A k > 0` between the sites `k` and `k + 1`,
masses `μ k ≥ 0` at the sites `k + 1`, and `Φ 0 = 0` at the ghost site; `Bd` bounds the products
`(∑_{j ≤ k} 1/A_j)(∑_{j ≥ k} μ_j)`. -/
theorem discrete_hardy {n : ℕ} {A μ : ℕ → ℝ} (hA : ∀ k < n, 0 < A k) (hμ : ∀ k < n, 0 ≤ μ k)
    {Bd : ℝ} (hB : ∀ k < n, (∑ j ∈ range (k + 1), 1 / A j) * ∑ j ∈ Ico k n, μ j ≤ Bd)
    {Φ : ℕ → ℝ} (h0 : Φ 0 = 0) :
    ∑ k ∈ range n, μ k * Φ (k + 1) ^ 2 ≤ 4 * Bd * ∑ k ∈ range n, A k * (Φ (k + 1) - Φ k) ^ 2 := by
  exact discrete_hardy_aux hA hμ hB h0

/-- The slice `j₁ = 1` with a better constant: every nonzero eigenvalue of `8T` has modulus at least
`4 √2 = 5.656…`. -/
theorem spin_one_gap_sqrt_two (a₂ a₃ a₄ a₅ : ℕ) :
    GapAtLeast (gridMatrix 2 2 2 a₂ a₃ a₄ a₅) (4 * √2) := by
  have hpos : ∀ μ : ℝ, 0 < μ → HasEigenvalue (toLin' (gridMatrix 2 2 2 a₂ a₃ a₄ a₅)) μ →
      4 * √2 ≤ μ := by
    intro μ hμ h
    have hpar : (a₂ + a₃ + a₄ + a₅) % 2 = 0 := by
      obtain ⟨φ, hφ, ⟨L, hL⟩, -⟩ := (hasEigenvalue_iff_diag hμ).1 h
      have := mem_gridSite.1 (by by_contra hn; exact hL (hφ L hn) :
        (L, L) ∈ gridSite 2 a₂ a₃ a₄ a₅)
      dsimp only at this
      omega
    have e : 8 * √((μ / 8) ^ 2) = μ := by rw [Real.sqrt_sq (by positivity)]; ring
    obtain ⟨Φ, h1, h2, h3⟩ := (pencil_one hpar (ν := (μ / 8) ^ 2) (by positivity)).1 (by rwa [e])
    have h4 := pencil_gap hpar (by positivity) h1 h2 h3
    refine le_of_sq_le_sq ?_ hμ.le
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  intro μ h hμ
  rcases lt_or_gt_of_ne hμ with hneg | hp
  · rw [abs_of_neg hneg]
    exact hpos _ (by linarith) (hasEigenvalue_neg
      (col := fun p : gridSite 2 a₂ a₃ a₄ a₅ => wallColour p) gridMatrix_wallColour h)
  · rw [abs_of_pos hp]; exact hpos μ hp h

/-- **Theorem 6.12 (the slice `j₁ = 1`).** For `j₁ = 1` and all other spins every nonzero eigenvalue of
`8T` satisfies `q ≥ 4.558`. -/
theorem spin_one_gap (a₂ a₃ a₄ a₅ : ℕ) : GapAtLeast (gridMatrix 2 2 2 a₂ a₃ a₄ a₅) 4.558 := by
  intro μ h hμ
  refine le_trans ?_ (spin_one_gap_sqrt_two a₂ a₃ a₄ a₅ μ h hμ)
  have : (1.14 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

end VolumeGap
