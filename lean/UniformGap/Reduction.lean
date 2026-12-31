/-
"A Uniform Volume Gap at Equal Weights", Section 3.2 (cases with a direct bound) and the reduction to the pairing (15).
-/
import UniformGap.Multiplier
import UniformGap.FreeRow
import UniformGap.Scales
import VolumeGap.OperatorGrid
import UniformGap.ReductionDirect
import UniformGap.ReductionSpread

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

/-- Integral `J` with two integral and two half-odd outer spins: `λ ≥ J`. -/
theorem direct_mixed (hS : 1 ≤ c.S) (hS2 : Even c.S) (h2 : Even (c.a₂ + c.a₃))
    (h4 : Even (c.a₄ + c.a₅)) (h24 : (c.a₂ + c.a₄) % 2 = 1) :
    GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) c.J := by
  have h := red_gap_of_src (c := c) hS zero_le_one fun f hf => by
    rw [one_pow, one_mul]; exact red_mixed hS2 h2 h4 h24 hf
  rwa [mul_one] at h

/-- Integral `J`, all outer spins in one residue class, and the first pair repeated. -/
theorem direct_repeated (hS : 1 ≤ c.S) (hS2 : Even c.S) (h23 : c.a₂ = c.a₃)
    (h24 : c.a₂ % 2 = c.a₄ % 2) (h45 : c.a₄ % 2 = c.a₅ % 2) :
    GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) (c.J * (2 / √5)) := by
  refine red_gap_of_src hS (by positivity) fun f hf => ?_
  · rw [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 / 5 = 4 / 5 by norm_num]
    exact red_repeated hS2 h23 h24 h45 hf

/-- Half-odd `J`: `x ≤ y ≤ z` in one residue class and `w` in the other. -/
theorem red_case_odd {g : ℝ} (hg : g ≤ 1 / 10 ^ 5)
    (hpair : ∀ c : Spins, c.Pairing → GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) g)
    {S x y z w : ℕ} {μ : ℝ} (hS : Odd S) (h : RedEig S μ x y z w) (h0 : μ ≠ 0) (hx : 1 ≤ x)
    (hw : 1 ≤ w) (hxy : x ≤ y) (hyz : y ≤ z) (p₁ : x % 2 = y % 2) (p₂ : y % 2 = z % 2)
    (p₃ : w % 2 ≠ x % 2) : g ≤ |μ| := by
  rcases le_or_gt (1 / 10 ^ 5) |μ| with hμ | hμ
  · exact hg.trans hμ
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact hg.trans (red_rep_odd (c := ⟨S, x, x, z, w⟩) h h0 hS rfl hx
      (red_half_le (show z ≠ w by omega)))
  rcases eq_or_lt_of_le hyz with rfl | hyz
  · exact hg.trans (red_rep_odd (c := ⟨S, y, y, x, w⟩) h.swap₁.swap₂ h0 hS rfl
      (show 1 ≤ y by omega) (red_half_le (show x ≠ w by omega)))
  have h1 := red_split_odd h h0 hμ hS (by omega) (by omega) (show z ≠ w by omega)
  have h2 := red_split_odd h.swap₂ h0 hμ hS (by omega) (by omega) (show y ≠ w by omega)
  have h3 := red_split_odd h.swap₁.swap₂ h0 hμ hS (by omega) (by omega) (show x ≠ w by omega)
  have hs := red_spread h1 (h2.trans_eq (by unfold redT; ring)) (by
    rw [← abs_neg]
    refine (lt_of_eq_of_lt (congrArg _ ?_) h3).trans_eq (by unfold redT; ring)
    ring)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine hpair ⟨S, y, z, x, w⟩ ⟨hS.pos, hx, hw, hxy, hyz, p₁, p₂, fun _ => ?_, fun h => ?_, ?_, ?_, ?_⟩
    μ h.swap₁.swap₂ h0
  · dsimp only; omega
  · exact absurd hS (Nat.not_odd_iff_even.2 h)
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- Integral `J`, sorted outer spins. -/
theorem red_case_even {g : ℝ} (hg : g ≤ 1 / 10 ^ 5)
    (hpair : ∀ c : Spins, c.Pairing → GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) g)
    {S x y z w : ℕ} {μ : ℝ} (hS1 : 1 ≤ S) (hS : Even S) (h : RedEig S μ x y z w) (h0 : μ ≠ 0)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) (hsum : (x + y + z + w) % 2 = 0) :
    g ≤ |μ| := by
  have hJ : (1 : ℝ) ≤ (S : ℝ) / 2 := by
    obtain ⟨r, hr⟩ := hS
    have : (2 : ℝ) ≤ S := by exact_mod_cast (show 2 ≤ S by omega)
    linarith
  have mixed : ∀ a b d e : ℕ, RedEig S μ a b d e → a % 2 = b % 2 → d % 2 = e % 2 →
      (a + d) % 2 = 1 → g ≤ |μ| := fun a b d e h h1 h2 h3 => by
    have := direct_mixed ⟨S, a, b, d, e⟩ hS1 hS (Nat.even_iff.2 (by dsimp only; omega))
      (Nat.even_iff.2 (by dsimp only; omega)) h3 μ h h0
    exact (hg.trans (by norm_num)).trans (hJ.trans this)
  have rep : ∀ a d e : ℕ, RedEig S μ a a d e → a % 2 = d % 2 → d % 2 = e % 2 →
      g ≤ |μ| := fun a d e h h1 h2 => by
    have := direct_repeated ⟨S, a, a, d, e⟩ hS1 hS rfl h1 h2 μ h h0
    have h5 : √5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h6 : 2 / 3 ≤ 2 / √5 := by gcongr
    have h7 : (1 : ℝ) * (2 / 3) ≤ (S : ℝ) / 2 * (2 / √5) := by gcongr
    exact (hg.trans (by norm_num)).trans (h7.trans this)
  by_cases p₁ : x % 2 = y % 2
  swap
  · by_cases p₂ : x % 2 = z % 2
    · exact mixed _ _ _ _ h.swap₂ p₂ (by omega) (by omega)
    · exact mixed _ _ _ _ h.swap₂.swap₃.swap₂.swap₃ (by omega) (by omega) (by omega)
  by_cases p₂ : y % 2 = z % 2
  swap
  · exact mixed _ _ _ _ h p₁ (by omega) (by omega)
  have p₃ : z % 2 = w % 2 := by omega
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact rep _ _ _ h p₂ p₃
  rcases eq_or_lt_of_le hyz with rfl | hyz
  · exact rep _ _ _ h.swap₁.swap₂ (by omega) (by omega)
  rcases eq_or_lt_of_le hzw with rfl | hzw
  · exact rep _ _ _ h.pairs (by omega) (by omega)
  rcases le_or_gt (1 / 10 ^ 5) |μ| with hμ | hμ
  · exact hg.trans hμ
  have h1 := red_split_even h h0 hμ hS1 (by omega) (by omega) (by omega) (by omega)
  have h2 := red_split_even h.swap₂ h0 hμ hS1 (by omega) (by omega) (by omega) (by omega)
  have h3 := red_split_even h.swap₁.swap₂ h0 hμ hS1 (by omega) (by omega) (by omega) (by omega)
  have hs := red_spread h1 (h2.trans_eq (by unfold redT; ring)) (by
    rw [← abs_neg]
    refine (lt_of_eq_of_lt (congrArg _ ?_) h3).trans_eq (by unfold redT; ring)
    ring)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  refine hpair ⟨S, y, z, x, w⟩ ⟨hS1, hx, ?_, hxy, hyz, p₁, p₂, fun h => ?_, fun _ => ⟨?_, hzw⟩,
    ?_, ?_, ?_⟩ μ h.swap₁.swap₂ h0
  · dsimp only; omega
  · exact absurd hS (Nat.not_even_iff_odd.2 h)
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- **Section 3.2 and the choice of pairs.** If the grid matrix of `4T` has the gap `g ≤ 10⁻⁵` for
every pairing (15), then it has this gap for all positive spins. -/
theorem reduction {g : ℝ} (hg : g ≤ 1 / 10 ^ 5)
    (hpair : ∀ c : Spins, c.Pairing → GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) g)
    {S a₂ a₃ a₄ a₅ : ℕ} (hS : 1 ≤ S) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
    GapAtLeast (gridMatrix 1 1 S a₂ a₃ a₄ a₅) g := by
  intro μ hμ h0
  -- the grid is empty if the sum of all spins is not integral
  have hsum : (S + (a₂ + a₃ + a₄ + a₅)) % 2 = 0 := by
    obtain ⟨w, hw0, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
    obtain ⟨p, -⟩ := Function.ne_iff.1 hw0
    have := mem_gridSite.1 p.2
    omega
  obtain ⟨x, y, z, w, hxy, hyz, hzw, h, hx, hp⟩ := red_sort
    (P := fun a b d e => RedEig S μ a b d e ∧ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ d ∧ 1 ≤ e) ∧
      (S + (a + b + d + e)) % 2 = 0)
    (fun a b d e h => ⟨h.1.swap₁, by omega, by omega⟩) (fun a b d e h => ⟨h.1.swap₂, by omega, by omega⟩)
    (fun a b d e h => ⟨h.1.swap₃, by omega, by omega⟩) ⟨hμ, ⟨h₂, h₃, h₄, h₅⟩, hsum⟩
  rcases Nat.even_or_odd S with hS2 | hS2
  · have := Nat.even_iff.1 hS2
    exact red_case_even hg hpair hS hS2 h h0 hx.1 hxy hyz hzw (by omega)
  have hS3 := Nat.odd_iff.1 hS2
  by_cases p₁ : x % 2 = y % 2
  · by_cases p₂ : y % 2 = z % 2
    · exact red_case_odd hg hpair hS2 h h0 hx.1 (by omega) hxy hyz p₁ p₂ (by omega)
    · exact red_case_odd hg hpair hS2 h.swap₃ h0 hx.1 (by omega) hxy (hyz.trans hzw) p₁ (by omega)
        (by omega)
  · by_cases p₂ : x % 2 = z % 2
    · exact red_case_odd hg hpair hS2 h.swap₂.swap₃ h0 hx.1 (by omega) (hxy.trans hyz) hzw p₂
        (by omega) (by omega)
    · exact red_case_odd hg hpair hS2 h.swap₁.swap₂.swap₃ h0 (by omega) (by omega) hyz hzw (by omega)
        (by omega) (by omega)

end UniformGap
