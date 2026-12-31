/-
"The Sharp Five-Valent Gap at Common Spin One Half", Theorem 1.2 (the low spectrum at large spin) and
Proposition A.1 (the crossing at `M = 10844`).
-/
import SharpHalfGap.Sharp
import VolumeGap.LargestSpin
import SharpHalfGap.PhaseLevels
import SharpHalfGap.PhaseSecond
import SharpHalfGap.PhaseTail
import SharpHalfGap.PhaseGlue
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace SharpHalfGap

open Matrix Finset VolumeGap Filter Topology

/-! ### FROZEN definitions -/

/-- `8T` for the two families: `d = 1` is `(1/2; j - 1/2, j, j, j)`, `d = 2` is `(1; j, j, j, j)`, `M = 2j`. -/
noncomputable def phaseMatrix (d M : ℕ) :
    Matrix (gridSite d (M + d - 2) M M M) (gridSite d (M + d - 2) M M M) ℝ :=
  gridMatrix 2 2 d (M + d - 2) M M M

/-- `q` is the `k`-th positive eigenvalue (`k ≥ 1`) of a Hermitian matrix, counted with multiplicity. -/
def IsPosLevel {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ)
    (q : ℝ) : Prop :=
  (∃ i, hA.eigenvalues i = q) ∧ 0 < q ∧
    (univ.filter fun i => 0 < hA.eigenvalues i ∧ hA.eigenvalues i < q).card < k ∧
    k ≤ (univ.filter fun i => 0 < hA.eigenvalues i ∧ hA.eigenvalues i ≤ q).card

/-- `S(r) = ∑_{n ≥ 1} (arctan(r/n) - r/n)`. -/
noncomputable def phaseS (r : ℝ) : ℝ := ∑' n : ℕ, (Real.arctan (r / (n + 1)) - r / (n + 1))

/-- `Δ_d(r) = (4 + d) S(r) - 2 S(2r)`. -/
noncomputable def phaseDelta (d : ℕ) (r : ℝ) : ℝ := (4 + d) * phaseS r - 2 * phaseS (2 * r)

/-- `ℓ_d = log M + γ - (2 - d) log 2`. -/
noncomputable def phaseEll (d M : ℕ) : ℝ :=
  Real.log M + Real.eulerMascheroniConstant - (2 - d) * Real.log 2

/-- `α_k = (k - 1/2) π`. -/
noncomputable def phaseAlpha (k : ℕ) : ℝ := ((k : ℝ) - 1 / 2) * Real.pi

/-- **The finite calculation of Appendix A**, the levels `M < 50000`, as a proposition. The paper uses the
program `crossing.py`; `CrossingCheck.lean` proves it in the kernel, with another cover of the levels. -/
def CrossingCheck : Prop :=
  (∀ M : ℕ, 2 ≤ M → M ≤ 10843 → qmin (phaseMatrix 1 M) * Real.log M / M < Real.pi) ∧
    ∀ M : ℕ, 10844 ≤ M → M < 50000 → Real.pi < qmin (phaseMatrix 1 M) * Real.log M / M

/-! ### FROZEN statements -/

/-- Section 1.2: each family has `M` positive eigenvalues. -/
theorem phase_card {d M : ℕ} (hd : d = 1 ∨ d = 2) (hM : 2 ≤ M) :
    (univ.filter fun i => 0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i).card
      = M := by
  obtain ⟨E, h1, -, -, -, h5, -⟩ := exists_levels hd (by omega) (gridMatrix_isHermitian :
    (gridMatrix 2 2 d (M + d - 2) M M M).IsHermitian)
  have := h5 fun _ => True
  simp only [and_true, filter_true, h1] at this
  exact this

/-- **Theorem 1.2**, the quantisation condition (2), uniform for `ω ≤ W`. -/
theorem phase_quantisation {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 < W) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (k : ℕ) (q : ℝ), 1 ≤ k →
      IsPosLevel (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian) k q →
      q / (2 * d * (M + 1)) ≤ W →
      |q / (2 * d * (M + 1)) * phaseEll d M + phaseDelta d (q / (2 * d * (M + 1)) / d) - phaseAlpha k| ≤
        K * Real.log (M + 1) / √(M + 1) := by
  obtain ⟨K, -, M₀, h⟩ := grid_quantisation hW.le
  refine ⟨K, M₀, fun M hM k q _ hq hqW => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have := h d M hd hM gridMatrix_isHermitian k q h1 h2 h3 h4 hqW
  rw [mul_div_assoc]
  exact this

/-- **Theorem 1.2**, the count: `W ℓ_d/π + O_W(1)` positive eigenvalues have `ω ≤ W`. -/
theorem phase_count {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 < W) :
    ∃ K : ℝ, ∀ M : ℕ, 2 ≤ M →
      |((univ.filter fun i =>
          0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
            (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i /
              (2 * d * (M + 1)) ≤ W).card : ℝ) - W * phaseEll d M / Real.pi| ≤ K := by
  obtain ⟨K, M₀, h⟩ := grid_count hd hW.le
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ M, f M = |((univ.filter fun i =>
      0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
        (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i /
          (2 * d * (M + 1)) ≤ W).card : ℝ) - W * phaseEll d M / Real.pi| := ⟨_, fun _ => rfl⟩
  have hf0 : ∀ M, 0 ≤ f M := fun M => by rw [hf]; exact abs_nonneg _
  refine ⟨|K| + ∑ M ∈ range M₀, f M, fun M _ => ?_⟩
  rw [← hf]
  rcases lt_or_ge M M₀ with h1 | h1
  · have := single_le_sum (fun i _ => hf0 i) (mem_range.2 h1)
    linarith [abs_nonneg K]
  · have h2 : f M ≤ K := by rw [hf]; exact h M h1 gridMatrix_isHermitian
    have := sum_nonneg fun i (_ : i ∈ range M₀) => hf0 i
    linarith [le_abs_self K]

/-- `ℓ_d → ∞`. -/
lemma phaseEll_tendsto (d : ℕ) : Tendsto (phaseEll d) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop
    (Real.eulerMascheroniConstant - (2 - d) * Real.log 2)
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr fun M => ?_
  simp only [Function.comp]
  unfold phaseEll; ring

/-- The smallest positive eigenvalue is the first level. -/
lemma qmin_level {d M : ℕ} (hd : d = 1 ∨ d = 2) (hM : 2 ≤ M) :
    IsPosLevel (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian) 1 (qmin (phaseMatrix d M)) := by
  obtain ⟨E, -, h2, h3, h4, -, h6⟩ := exists_levels hd (by omega) (gridMatrix_isHermitian :
    (gridMatrix 2 2 d (M + d - 2) M M M).IsHermitian)
  have hs : (0 : ℝ) < 2 * d * (M + 1) := by rcases hd with rfl | rfl <;> positivity
  obtain ⟨i, hi⟩ := h4 _ h6.1
  rw [mul_div_cancel₀ _ hs.ne'] at hi
  have hpos : 0 < qmin (phaseMatrix d M) := by
    have := ((h2 _).1 h6.1).1
    exact (div_pos_iff_of_pos_right hs).1 this
  refine ⟨⟨i, hi⟩, hpos, ?_, ?_⟩
  · rw [Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
    rintro j - ⟨hj0, hj⟩
    have h7 := h6.2 (h3 j hj0)
    rw [div_le_div_iff_of_pos_right hs] at h7
    exact absurd hj (not_lt.2 h7)
  · refine card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩
    · exact hi.symm ▸ hpos
    · exact hi.le

/-- **Theorem 1.2**, the expansion (3) of each fixed level. -/
theorem phase_expansion {d : ℕ} (hd : d = 1 ∨ d = 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ q : ℝ,
      IsPosLevel (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian) k q →
      |2 * d * phaseAlpha k * (M + 1) / q - phaseEll d M -
        (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * phaseAlpha k ^ 2 /
          (3 * (d : ℝ) ^ 3 * phaseEll d M ^ 2)| ≤ K / phaseEll d M ^ 4 := by
  have hpi := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hα : 0 < phaseAlpha k := mul_pos (by linarith) hpi
  have hd1 : (1 : ℝ) ≤ d := by rcases hd with rfl | rfl <;> norm_num
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨K1, hK1, M₁, h1⟩ := grid_quantisation (W := 1) zero_le_one
  obtain ⟨Kc, hKc⟩ := phase_count hd one_pos
  obtain ⟨K2, hK2, h2⟩ := dltD_taylor hd
  obtain ⟨K, l₀, hl₀, h3⟩ := expand_root (B := (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (3 * (d : ℝ) ^ 3))
    (K3 := 2 ^ 5 * 12 ^ 6) hα hK1 hK2 (by positivity)
  obtain ⟨M₂, h4⟩ := eventually_atTop.1 ((phaseEll_tendsto d).eventually_ge_atTop
    (max l₀ ((k + Kc) * Real.pi)))
  refine ⟨K, max (max M₁ M₂) 4, fun M hM q hq => ?_⟩
  have hM4 : 4 ≤ M := (le_max_right _ _).trans hM
  have hM1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hl := h4 M (((le_max_right _ _).trans (le_max_left _ _)).trans hM)
  have hl1 : l₀ ≤ phaseEll d M := (le_max_left _ _).trans hl
  have hl2 : (k + Kc) * Real.pi ≤ phaseEll d M := (le_max_right _ _).trans hl
  have hl0 : 0 < phaseEll d M := by linarith
  obtain ⟨g1, g2, g3, g4⟩ := hq
  have hs : (0 : ℝ) < 2 * d * (M + 1) := by positivity
  have hx0 : 0 < q / (2 * d * (M + 1)) := by positivity
  have hx1 : q / (2 * d * (M + 1)) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [lt_div_iff₀ hs, one_mul] at hgt
    have c1 := (abs_le.1 (hKc M (by omega))).1
    have c2 : (k : ℝ) + Kc ≤ 1 * phaseEll d M / Real.pi := by
      rw [one_mul, le_div_iff₀ hpi]; exact hl2
    have c3 : (k : ℝ) ≤ (univ.filter fun i =>
        0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
          (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i /
            (2 * d * (M + 1)) ≤ 1).card := by linarith
    have c4 := card_le_card (monotone_filter_right univ (p := fun i =>
        0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
          (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i /
            (2 * d * (M + 1)) ≤ 1) (q := fun i =>
        0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
          (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i < q)
      fun i _ hi => ⟨hi.1, by
        have := hi.2
        rw [div_le_one hs] at this
        exact this.trans_lt hgt⟩)
    exact absurd ((Nat.cast_le.1 c3).trans c4) (not_le.2 g3)
  have h5 := h1 d M hd hM1 gridMatrix_isHermitian k q g1 g2 g3 g4 hx1
  have h6 := h3 (phaseEll d M) (q / (2 * d * (M + 1))) (epsM M) (dltD d (q / (2 * d * (M + 1)) / d)) hl1 hx0
    hx1 (sqrt_sizes hM4).2.2.1.le (eps_ell d M hd hM4 hl0) (by
      have h7 := h2 (q / (2 * d * (M + 1)) / d) (by positivity)
      have e : (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (3 * (d : ℝ) ^ 3) *
          (q / (2 * d * (M + 1))) ^ 3 = (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) *
            (q / (2 * d * (M + 1)) / d) ^ 3 / 3 := by
        rw [div_pow (q / (2 * d * (M + 1)))]; ring
      rw [e]
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ hK2)
      exact pow_le_pow_left₀ (by positivity) (div_le_self hx0.le hd1) 5) h5
  have e1 : 2 * d * phaseAlpha k * (M + 1) / q = phaseAlpha k / (q / (2 * d * (M + 1))) := by
    field_simp
  have e2 : (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * phaseAlpha k ^ 2 /
      (3 * (d : ℝ) ^ 3 * phaseEll d M ^ 2) =
      (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (3 * (d : ℝ) ^ 3) * phaseAlpha k ^ 2 /
        phaseEll d M ^ 2 := by
    rw [div_mul_eq_mul_div, div_div]
  rw [e1, e2]
  exact h6

/-- The two limits after Theorem 1.2: `q log M / M → π` and `2π`. -/
theorem phase_limit {d : ℕ} (hd : d = 1 ∨ d = 2) :
    Tendsto (fun M : ℕ => qmin (phaseMatrix d M) * Real.log M / M) atTop (𝓝 (d * Real.pi)) := by
  have hpi := Real.pi_pos
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  have hα : phaseAlpha 1 = Real.pi / 2 := by unfold phaseAlpha; push_cast; ring
  obtain ⟨K, M₀, h⟩ := phase_expansion hd (le_refl 1)
  have hell := phaseEll_tendsto d
  set c := (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * phaseAlpha 1 ^ 2 / (3 * (d : ℝ) ^ 3) with hc
  -- the reciprocal of the level over `ℓ` tends to one
  have hinv : Tendsto (fun M => (phaseEll d M)⁻¹) atTop (𝓝 0) := hell.inv_tendsto_atTop
  have hu : Tendsto (fun M : ℕ => 2 * d * phaseAlpha 1 * (M + 1) / qmin (phaseMatrix d M) / phaseEll d M)
      atTop (𝓝 1) := by
    have hb : Tendsto (fun M => |c| * (phaseEll d M)⁻¹ ^ 3 + K * (phaseEll d M)⁻¹ ^ 5) atTop (𝓝 0) := by
      have := ((hinv.pow 3).const_mul |c|).add ((hinv.pow 5).const_mul K)
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun M => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop (max M₀ 2), hell.eventually_gt_atTop 0] with M hM hl
    have h1 := h M ((le_max_left _ _).trans hM) _ (qmin_level hd ((le_max_right _ _).trans hM))
    set u := 2 * d * phaseAlpha 1 * (M + 1) / qmin (phaseMatrix d M)
    set l := phaseEll d M
    have e1 : (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * phaseAlpha 1 ^ 2 /
        (3 * (d : ℝ) ^ 3 * l ^ 2) = c / l ^ 2 := by rw [hc, div_div]
    rw [e1] at h1
    have e2 : u / l - 1 = (c / l ^ 2 + (u - l - c / l ^ 2)) / l := by field_simp; ring
    rw [e2, Real.norm_eq_abs, abs_div, abs_of_pos hl]
    have h2 := abs_add_le (c / l ^ 2) (u - l - c / l ^ 2)
    rw [abs_div c, abs_of_pos (by positivity : 0 < l ^ 2)] at h2
    calc _ ≤ (|c| / l ^ 2 + K / l ^ 4) / l := by gcongr; linarith
      _ = _ := by field_simp
  have hlog : Tendsto (fun M : ℕ => Real.log M / phaseEll d M) atTop (𝓝 1) := by
    have h1 := (hinv.const_mul (Real.eulerMascheroniConstant - (2 - d) * Real.log 2)).const_sub 1
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ((hell.eventually_gt_atTop 0).mono fun M hl => ?_)
    have e : Real.log M = phaseEll d M - (Real.eulerMascheroniConstant - (2 - d) * Real.log 2) := by
      unfold phaseEll; ring
    dsimp only; rw [e]; field_simp
  have hM1 : Tendsto (fun M : ℕ => 1 + 1 / (M : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hall := ((hM1.mul hlog).div hu one_ne_zero).const_mul (d * Real.pi)
  rw [one_mul, div_one, mul_one] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hell.eventually_gt_atTop 0] with M hM hl
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hq := (qmin_level hd hM).2.1
  rw [hα]
  simp only [Pi.div_apply]
  field_simp

/-- **Proposition A.1**, the second family: the ratio stays below `2π`. -/
theorem second_ratio_lt {M : ℕ} (hM : 2 ≤ M) :
    qmin (phaseMatrix 2 M) * Real.log M / M < 2 * Real.pi := by
  obtain ⟨E, -, h2, -, -, -, h6⟩ := exists_levels (d := 2) (M := M) (Or.inr rfl) (by omega)
    gridMatrix_isHermitian
  have hM' : (0 : ℝ) < M := by positivity
  have hpi := Real.pi_pos
  have hH := hn_pos (show 0 < M by omega)
  have hL : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have h := least_zero_le hM (ρ := phRho 2 M) (μ := phMu 2 M) (fun i hi => phRho_pos hi)
    (fun i hi => by
      have : (0 : ℝ) < M - i := sub_pos.2 (by exact_mod_cast hi)
      rw [phRho, ite_eq_right (by norm_num), one_div_div, div_le_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [i.cast_nonneg (α := ℝ)])
    (fun i hi => by rw [phMu, ite_eq_right (by norm_num)]; field_simp; ring)
    ((h2 _).1 h6.1).1.le fun w hw hz => h6.2 ((h2 w).2 ⟨hw, hz⟩)
  rw [div_le_iff₀ (by positivity)] at h
  change qmin (gridMatrix 2 2 2 (M + 2 - 2) M M M) * Real.log M / M < _
  rw [div_lt_iff₀ hM']
  refine (mul_le_mul_of_nonneg_right h hL.le).trans_lt ?_
  have h3 := log_lt_hn hM
  have e : Real.pi / (2 * hn M) * (2 * ((2 : ℕ) : ℝ) * (M + 1)) * Real.log M =
      2 * Real.pi / hn M * ((M + 1) * Real.log M) := by push_cast; field_simp
  rw [e]
  refine (mul_lt_mul_of_pos_left h3 (by positivity)).trans_eq ?_
  field_simp

/-- **Proposition A.1**, the first family for `M ≥ 50000`: the ratio is above `π`. -/
theorem first_ratio_gt {M : ℕ} (hM : 50000 ≤ M) :
    Real.pi < qmin (phaseMatrix 1 M) * Real.log M / M := by
  obtain ⟨E, -, h2, -, -, -, h6⟩ := exists_levels (d := 1) (M := M) (Or.inl rfl) (by omega)
    gridMatrix_isHermitian
  have hM' : (50000 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hL : 0 < Real.log M := Real.log_pos (by linarith)
  obtain ⟨h7, h8⟩ := (h2 _).1 h6.1
  have h := not_le.1 fun hle => (no_zero_tail hM h7 hle).ne' h8
  change _ < qmin (gridMatrix 2 2 1 (M + 1 - 2) M M M) * Real.log M / M
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  rw [lt_div_iff₀ hM0]
  push_cast at h
  have h9 : 0 < 2 * ((M : ℝ) + 1) := by positivity
  refine lt_of_mul_lt_mul_right ?_ h9.le
  linarith

/-- **Proposition A.1**, the crossing, with the finite calculation as a hypothesis. -/
theorem crossing (h : CrossingCheck) {M : ℕ} (hM : 2 ≤ M) :
    (M ≤ 10843 → qmin (phaseMatrix 1 M) * Real.log M / M < Real.pi) ∧
      (10844 ≤ M → Real.pi < qmin (phaseMatrix 1 M) * Real.log M / M) := by
  refine ⟨h.1 M hM, fun h1 => ?_⟩
  rcases Nat.lt_or_ge M 50000 with h2 | h2
  · exact h.2 M h1 h2
  · exact first_ratio_gt h2

end SharpHalfGap
