/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`, printed letter F): the numbered statements
F.2 to F.6 in their final form.

* Theorem F.2 (ownership): `F2_ownership`.
* Lemma F.3 (chains): `F3_ranges`, `F3_links`, `F3_mirror`, `F3_coupling`, `F3_types`, `F3_wide`.
  The paper's "wide exactly when" needs the extra condition `m₁ + 2 ≤ n₂`: `F3_wide_counterexample`.
* Lemma F.4 (routing): `F4_routing`, `F4_sizes`.
* The constants `S(m)`, `Θ₀` before Lemma F.5: `F5_constants`.
* Lemma F.5 (chain bounds): `F5_chain_bounds`.
* Lemma F.6 (coupling and two stages): `F6_coupling`, `F6_two_stages`.

Lemma F.1 is `row_diagonal_formula` (`Remaining.lean`) and `zBlock_gram_sub` (`Grid.lean`). The computer check in the
running text of the proof of Theorem 6.15 is not here.

Conventions. Spins are doubled: `j₁ = S/2`, here `S = 4`; a site is `(2b, 2c)`; the diagonal `d` is `δ = 2d`. So
`W₋ = zBlock 4 … (-2) (-4)`, `W₊ = zBlock 4 … 2 4`, `M₋ = zBlock 4 … (-2) 0`, `M₊ = zBlock 4 … 2 0`. `EvenSum` is the
even-sum class. `SminSqGe Z c` is `σ_min(Z)² ≥ c`. `n₁ = natN a₂ a₃`, `m₁ = natM a₂ a₃`, `n₂ = natN a₄ a₅`,
`m₂ = natM a₄ a₅`.
-/
import VolumeGap.AppFCouple

namespace VolumeGap

open Matrix Finset

/-- **Theorem F.2 (ownership).** Any `j₁ = S/2`, any spins, a colour class `ε ∈ {0, 1}` of columns. `D` is the set of
column diagonals: any finite set that contains all occupied ones, for example all `|δ| ≤ S` of the class. Every
row diagonal `ρ` follows `OwnRule`: dropped, or owned by a neighbour with `θ_ρ ∈ (0, 1)`, if it touches two column
diagonals; owned with the coefficient `1` if it touches one. -/
theorem F2_ownership {S a₂ a₃ a₄ a₅ : ℕ} {ε : ℤ} (D : Finset ℤ)
    (hD : ∀ p ∈ colourSites S a₂ a₃ a₄ a₅ ε, p.1 - p.2 ∈ D) (own : ℤ → Option ℤ) (θ : ℤ → ℝ)
    (hown : ∀ ρ : ℤ, -(S : ℤ) ≤ ρ → ρ ≤ S → (ρ + S) / 2 % 2 = 1 - ε → OwnRule D own θ ρ) :
    (∀ x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ,
      ∑ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) ≤
        (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) ⬝ᵥ (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x)) ∧
    ∀ lam : ℝ, 0 < lam →
      (∀ δ ∈ D, Matrix.PosSemidef (stage S a₂ a₃ a₄ a₅ D own θ δ - lam • 1)) →
      Function.Injective (bBlock S a₂ a₃ a₄ a₅ ε).mulVec ∧ SminSqGe (bBlock S a₂ a₃ a₄ a₅ ε) lam :=
  ownership D hD own θ hown

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- **Lemma F.3, the rows and the columns** of `W₋` and `M₊`, for integers `n_i`, `m_i`. -/
theorem F3_ranges (h1 : a₂ % 2 = a₃ % 2) (h2 : a₄ % 2 = a₅ % 2) (p : ℤ × ℤ) :
    (p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-4) ↔
      ∃ b ∈ wallRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (b : ℤ), 2 * (b : ℤ) + 4)) ∧
    (p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2) ↔
      ∃ b ∈ wallCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (b : ℤ), 2 * (b : ℤ) + 2)) ∧
    (p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0 ↔
      ∃ e ∈ midRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (e : ℤ), 2 * (e : ℤ))) ∧
    (p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 2 ↔
      ∃ c ∈ midCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * ((c : ℤ) + 1), 2 * (c : ℤ))) :=
  ⟨mem_wallRows h1 h2, mem_wallCols h1 h2, mem_midRows h1 h2, mem_midCols h1 h2⟩

/-- **Lemma F.3, the links**, for all spins and also for half-integral labels. The entries are nonnegative. The row
`(b, b + 2)` of `W₋` has the squared links `q_b²` to `(b, b + 1)` and `p_b²` to `(b + 1, b + 2)`; the row `(e, e)` of
`M₊` has `α_e²` to `(e, e - 1)` and `β_e²` to `(e + 1, e)`; all other entries vanish. (The second label of a site is
given by its diagonal.) -/
theorem F3_links (a₂ a₃ a₄ a₅ : ℕ) :
    (∀ (r : gridDiag 4 a₂ a₃ a₄ a₅ (-4)) (p : gridDiag 4 a₂ a₃ a₄ a₅ (-2)),
      0 ≤ zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) r p ∧ zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) r p ^ 2 =
        if (p : ℤ × ℤ).1 = (r : ℤ × ℤ).1 then wallQ (pairN a₄ a₅) (pairM a₄ a₅) (((r : ℤ × ℤ).1 : ℝ) / 2)
        else if (p : ℤ × ℤ).1 = (r : ℤ × ℤ).1 + 2 then
          wallP (pairN a₂ a₃) (pairM a₂ a₃) (((r : ℤ × ℤ).1 : ℝ) / 2) else 0) ∧
    (∀ (r : gridDiag 4 a₂ a₃ a₄ a₅ 0) (p : gridDiag 4 a₂ a₃ a₄ a₅ 2),
      0 ≤ zBlock 4 a₂ a₃ a₄ a₅ 2 0 r p ∧ zBlock 4 a₂ a₃ a₄ a₅ 2 0 r p ^ 2 =
        if (p : ℤ × ℤ).1 = (r : ℤ × ℤ).1 then midA (pairN a₄ a₅) (pairM a₄ a₅) (((r : ℤ × ℤ).1 : ℝ) / 2)
        else if (p : ℤ × ℤ).1 = (r : ℤ × ℤ).1 + 2 then
          midB (pairN a₂ a₃) (pairM a₂ a₃) (((r : ℤ × ℤ).1 : ℝ) / 2) else 0) := by
  constructor
  all_goals
    intro r p
    have hr := (mem_diag.1 r.2).2
    have hp := (mem_diag.1 p.2).2
    change 0 ≤ tEntry 4 a₂ a₃ a₄ a₅ r p ∧ tEntry 4 a₂ a₃ a₄ a₅ r p ^ 2 = _
    rw [tEntry_down (by omega)]
  · have e := wall_sq r.2
    split_ifs
    · exact ⟨div_nonneg (gridD_nonneg _ _ _ _) (by norm_num), by rw [div_pow, e.1]; ring⟩
    · exact ⟨div_nonneg (gridX_nonneg _ _ _ _) (by norm_num), by rw [div_pow, e.2]; ring⟩
    · exact ⟨le_rfl, by norm_num⟩
  · have e := mid_sq r.2
    split_ifs
    · exact ⟨div_nonneg (gridD_nonneg _ _ _ _) (by norm_num), by rw [div_pow, e.1]; ring⟩
    · exact ⟨div_nonneg (gridX_nonneg _ _ _ _) (by norm_num), by rw [div_pow, e.2]; ring⟩
    · exact ⟨le_rfl, by norm_num⟩

/-- **Lemma F.3, the mirror images**: `W₊` and `M₋` are `W₋` and `M₊` of the exchanged pairs, with the sites
`(b, c)` and `(c, b)` exchanged. -/
theorem F3_mirror (a₂ a₃ a₄ a₅ : ℕ) :
    (∀ (r : gridDiag 4 a₂ a₃ a₄ a₅ 4) (p : gridDiag 4 a₂ a₃ a₄ a₅ 2), zBlock 4 a₂ a₃ a₄ a₅ 2 4 r p =
      zBlock 4 a₄ a₅ a₂ a₃ (-2) (-4) ⟨(r : ℤ × ℤ).swap, swap_mem_diag r.2⟩ ⟨(p : ℤ × ℤ).swap, swap_mem_diag p.2⟩) ∧
    (∀ (r : gridDiag 4 a₂ a₃ a₄ a₅ 0) (p : gridDiag 4 a₂ a₃ a₄ a₅ (-2)), zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 r p =
      zBlock 4 a₄ a₅ a₂ a₃ 2 0 ⟨(r : ℤ × ℤ).swap, swap_mem_diag r.2⟩ ⟨(p : ℤ × ℤ).swap, swap_mem_diag p.2⟩) :=
  ⟨fun _ _ => tEntry_swap _ _, fun _ _ => tEntry_swap _ _⟩

/-- **Lemma F.3, the coupling identity** `M₋ᵀ M₋ = (3/2) W₋ᵀ W₋ + diag Λ` on the diagonal `-1`, with
`Λ_c = 3 N_c / (4 (2c + 1)(2c + 3))`, for all spins. -/
theorem F3_coupling (a₂ a₃ a₄ a₅ : ℕ) :
    (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0)ᵀ * zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 =
      (3 / 2 : ℝ) • ((zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))ᵀ * zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) +
        Matrix.diagonal fun p : gridDiag 4 a₂ a₃ a₄ a₅ (-2) =>
          lamC (pairN a₂ a₃) (pairM a₂ a₃) (pairN a₄ a₅) (pairM a₄ a₅) (((p : ℤ × ℤ).1 : ℝ) / 2) :=
  gram_two a₂ a₃ a₄ a₅

/-- **Lemma F.3, the types** of a chain `W₋` that has at least one site. The four cases are exhaustive and exclusive,
and wide is the same as type CC. -/
theorem F3_types (h : EvenSum a₂ a₃ a₄ a₅) (hne : ¬NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    (TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅) ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧
    (TypeCR 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1) ∧ natN a₂ a₃ + 2 ≤ natN a₄ a₅) ∧
    (TypeRR 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅) ∧ natN a₂ a₃ + 2 ≤ natN a₄ a₅) ∧
    (TypeCC 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1 ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧
    (Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔ TypeCC 4 a₂ a₃ a₄ a₅ (-2) (-4)) :=
  wall_types h hne

/-- **Lemma F.3, last sentence, for every chain.** The paper omits `m₁ + 2 ≤ n₂`; without it the chain has no site. -/
theorem F3_wide (h : EvenSum a₂ a₃ a₄ a₅) : Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    (1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1 ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧
      natM a₂ a₃ + 2 ≤ natN a₄ a₅ :=
  wide_iff h

/-- The spins `(2; 1, 4, 1, 1)`, `(n₁, m₁, n₂, m₂) = (6, 3, 3, 0)`: the three conditions of the paper hold, the grid is
not empty, and `W₋` has neither rows nor columns, so it is not wide. -/
theorem F3_wide_counterexample : EvenSum 2 8 2 2 ∧ (gridSite 4 2 8 2 2).Nonempty ∧
    (1 ≤ natM 2 8 ∧ natM 2 2 ≤ natM 2 8 + 1 ∧ natN 2 2 ≤ natN 2 8 + 1) ∧
    NoChain 4 2 8 2 2 (-2) (-4) ∧ ¬Wide 4 2 8 2 2 (-2) (-4) := by
  have h : EvenSum 2 8 2 2 := by unfold EvenSum; norm_num
  refine ⟨h, ⟨(6, 2), mem_gridSite.2 (by norm_num)⟩, by unfold natM natN; norm_num, (noChain_iff h).2 (Or.inl ?_),
    fun hw => ?_⟩
  · unfold natM natN; norm_num
  · have := ((wide_iff h).1 hw).2
    unfold natM natN at this
    omega

/-- **Lemma F.4 (routing).** Every tuple of the even-sum class has an ordered pairing in one of the cases NN, C1, C3. -/
theorem F4_routing (h : EvenSum a₂ a₃ a₄ a₅) : ∃ b₂ b₃ b₄ b₅ : ℕ, [b₂, b₃, b₄, b₅].Perm [a₂, a₃, a₄, a₅] ∧
    EvenSum b₂ b₃ b₄ b₅ ∧ (CaseNN b₂ b₃ b₄ b₅ ∨ CaseC1 b₂ b₃ b₄ b₅ ∨ CaseC3 b₂ b₃ b₄ b₅) :=
  routing_exists h

/-- **Lemma F.4, the last two sentences**, for every ordered pairing in case C1 or C3: `W₊` is wide or empty; and if
`2 j_max ≥ 39`, then `n₂ ≥ 22` in C1 and `min(n₁, n₂) ≥ 21` in C3. -/
theorem F4_sizes (h : EvenSum a₂ a₃ a₄ a₅) :
    (CaseC1 a₂ a₃ a₄ a₅ ∨ CaseC3 a₂ a₃ a₄ a₅ → Wide 4 a₂ a₃ a₄ a₅ 2 4 ∨ NoChain 4 a₂ a₃ a₄ a₅ 2 4) ∧
    (39 ≤ a₂ ∨ 39 ≤ a₃ ∨ 39 ≤ a₄ ∨ 39 ≤ a₅ → (CaseC1 a₂ a₃ a₄ a₅ → 22 ≤ natN a₄ a₅) ∧
      (CaseC3 a₂ a₃ a₄ a₅ → 21 ≤ natN a₂ a₃ ∧ 21 ≤ natN a₄ a₅)) :=
  routing_sizes h

/-- The constants of Lemma F.5: `S(m) = ∑_{i ≥ 1} 1 / (i (i + 2m))` converges, `S(0) = π²/6`,
`S(m) = H_{2m} / (2m)` for `m ≥ 1`; `Θ₀ = ∑_{k ≥ 1} φ(k) / (k + 1)²` converges and `Θ₀ ≤ 2.21190`. -/
theorem F5_constants :
    (∀ m : ℕ, Summable fun i : ℕ => 1 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + 2 * m))) ∧
    sumS 0 = Real.pi ^ 2 / 6 ∧ (∀ m : ℕ, 1 ≤ m → sumS m = (harmonic (2 * m) : ℝ) / (2 * m)) ∧
    (Summable fun i : ℕ => phiT ((i : ℝ) + 1) / ((i : ℝ) + 1 + 1) ^ 2) ∧ theta0 ≤ 2.21190 :=
  ⟨summable_sumS, sumS_zero, fun _ => sumS_pos, summable_theta, theta0_le⟩

/-- **Lemma F.5 (chain bounds)**, (i) to (iv), for the even-sum class. In (iv) the second term of the maximum is
present only when `n₂ ≥ n₁` (`midDen`). -/
theorem F5_chain_bounds (h : EvenSum a₂ a₃ a₄ a₅) :
    (TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4) → SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))
      (((natN a₂ a₃ : ℝ) + natM a₂ a₃ + 1) / (4 * sumS (natM a₂ a₃)))) ∧
    (TypeCR 4 a₂ a₃ a₄ a₅ (-2) (-4) → SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))
      ((natN a₄ a₅ : ℝ) / (4 * (Real.pi ^ 2 / 6)))) ∧
    (TypeRR 4 a₂ a₃ a₄ a₅ (-2) (-4) → SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))
      (1 / max (4 * sumS (natM a₂ a₃) / ((natN a₂ a₃ : ℝ) + natM a₂ a₃ + 1))
        (5 / 4 * (harmonic (natN a₄ a₅ - 3) : ℝ) / natN a₄ a₅))) ∧
    (1 ≤ natM a₄ a₅ → FarM (natM a₂ a₃) (natM a₄ a₅) → SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ 2 0)
      (1 / midDen (natN a₂ a₃) (natN a₄ a₅) (natM a₄ a₅))) :=
  ⟨bound_RC h, bound_CR h, bound_RR h, bound_mid h⟩

/-- A chain `W₋` that is not wide is injective (the remark after Lemma F.3), so it has a left inverse. -/
theorem wall_left_inverse (h : EvenSum a₂ a₃ a₄ a₅) (hw : ¬Wide 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    ∃ E : Matrix (gridDiag 4 a₂ a₃ a₄ a₅ (-2)) (gridDiag 4 a₂ a₃ a₄ a₅ (-4)) ℝ,
      E * zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) = 1 := by
  classical
  have inj : Function.Injective (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)).mulVec := by
    by_cases hne : NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4)
    · have : IsEmpty (gridDiag 4 a₂ a₃ a₄ a₅ (-2)) := by rw [hne.2]; infer_instance
      exact fun x y _ => funext fun p => this.elim p
    · obtain ⟨t1, t2, t3, t4, t5⟩ := wall_types h hne
      have hS := sumS_gt (natM a₂ a₃)
      by_cases c1 : natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅
      · by_cases c2 : natN a₄ a₅ ≤ natN a₂ a₃ + 1
        · exact (bound_RC h (t1.2 ⟨c1, c2⟩)).injective (by positivity)
        · exact (bound_RR h (t3.2 ⟨c1, by omega⟩)).injective (one_div_pos.2 (lt_max_of_lt_left (by positivity)))
      · by_cases c2 : natN a₄ a₅ ≤ natN a₂ a₃ + 1
        · exact absurd (t5.2 (t4.2 ⟨by omega, by omega, c2⟩)) hw
        · have hn : (0 : ℝ) < natN a₄ a₅ := by exact_mod_cast (show 0 < natN a₄ a₅ by omega)
          exact (bound_CR h (t2.2 ⟨by omega, by omega⟩)).injective (by positivity)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Matrix.toLin' (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))) (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this

/-- **Lemma F.6, the coupling constant** `𝖢 = sup ‖M₋ x‖² / ‖W₋ x‖²`.
* With a left inverse `E` of `W₋` (the inverse if `W₋` is square) and its row norms `R_c = ∑_k E_{ck}²`:
  `𝖢 ≤ 3/2 + ∑_c Λ⁺_c R_c`.
* In C1, `Λ_c ≤ 0` at every column and `𝖢 ≤ 3/2`.
* In C3, `W₋` is of type RC; its same-row ratios at the interior rows satisfy `q_t² ≤ ν_t (t / (t + 1)) p_t²`, where
  `ν_t = 𝒢(t + 1) / 𝒢(t)` telescopes; and `𝖢 ≤ 3/2 + 𝖶` with the explicit `𝖶 = bigW`. -/
theorem F6_coupling (h : EvenSum a₂ a₃ a₄ a₅) :
    (∀ E : Matrix (gridDiag 4 a₂ a₃ a₄ a₅ (-2)) (gridDiag 4 a₂ a₃ a₄ a₅ (-4)) ℝ,
      E * zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) = 1 →
      couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤
        3 / 2 + ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2),
          max (lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2)) 0 * ∑ k, E p k ^ 2) ∧
    (CaseC1 a₂ a₃ a₄ a₅ →
      (∀ p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2), lamAt a₂ a₃ a₄ a₅ ((p.1 : ℝ) / 2) ≤ 0) ∧
      couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤ 3 / 2) ∧
    (CaseC3 a₂ a₃ a₄ a₅ → TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4) ∧
      (∀ t : ℕ, natM a₂ a₃ + 1 ≤ t → t + 3 ≤ natN a₄ a₅ →
        wallQ (natN a₄ a₅) (natM a₄ a₅) t ≤
          nuT (natN a₂ a₃) (natN a₄ a₅) t * ((t : ℝ) / (t + 1)) * wallP (natN a₂ a₃) (natM a₂ a₃) t ∧
        nuT (natN a₂ a₃) (natN a₄ a₅) t =
          telG (natN a₂ a₃) (natN a₄ a₅) (t + 1) / telG (natN a₂ a₃) (natN a₄ a₅) t) ∧
      couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤
        3 / 2 + bigW (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅)) := by
  refine ⟨fun E hE => coupling_le E hE, coupling_C1 h, fun hc => ⟨C3_typeRC h hc, fun t h1 h2 => ?_, coupling_C3 h hc⟩⟩
  have g1 : ((natM a₂ a₃ : ℕ) : ℝ) + 1 ≤ t := by exact_mod_cast h1
  have g2 : (t : ℝ) + 3 ≤ natN a₄ a₅ := by exact_mod_cast h2
  exact ⟨ratio_C3 hc.2.1.2 hc.2.2 g1 g2, nuT_eq hc.2.1.1 hc.2.1.2 (Nat.cast_nonneg _) g2⟩

/-- **Lemma F.6, the two stages.** `B` is the block of `T` with the columns `d = ±1`. For every `λ₀ > 0` (the paper has
`λ₀ = (4.5579607 / 8)²`): if `σ_min(W₋)² ≥ λ_W > λ₀`, `σ_min(M₊)² ≥ λ_M`, `𝖢 ≤ 𝖢̄` and
`λ_M ≥ λ₀ (1 + 𝖢̄ λ_W / (λ_W - λ₀))`, then `σ_min(B)² ≥ λ₀`, and `B` is injective. No condition on the spins. -/
theorem F6_two_stages {lam₀ lamW lamM Cbar : ℝ} (h0 : 0 < lam₀) (hWl : lam₀ < lamW)
    (hW : SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) lamW) (hM : SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ 2 0) lamM)
    (hC : couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤ Cbar)
    (hL : lam₀ * (1 + Cbar * lamW / (lamW - lam₀)) ≤ lamM) :
    SminSqGe (bBlock 4 a₂ a₃ a₄ a₅ 1) lam₀ ∧ Function.Injective (bBlock 4 a₂ a₃ a₄ a₅ 1).mulVec :=
  have h := two_stage h0 hWl hW hM hC hL
  ⟨h, h.injective h0⟩

end VolumeGap
