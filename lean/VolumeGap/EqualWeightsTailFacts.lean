/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the inequalities between the coefficients, collected.
-/
import VolumeGap.EqualWeightsTailTZ
import VolumeGap.EqualWeightsTailDZ
import VolumeGap.EqualWeightsTailTG0
import VolumeGap.EqualWeightsTailTG1
import VolumeGap.EqualWeightsTailTG2
import VolumeGap.EqualWeightsTailTG3
import VolumeGap.EqualWeightsTailTG4
import VolumeGap.EqualWeightsTailTG5
import VolumeGap.EqualWeightsTailTG6
import VolumeGap.EqualWeightsTailDG0
import VolumeGap.EqualWeightsTailDG1
import VolumeGap.EqualWeightsTailDG2
import VolumeGap.EqualWeightsTailDG3
import VolumeGap.EqualWeightsTailDG4
import VolumeGap.EqualWeightsTailDG5
import VolumeGap.EqualWeightsTailDG6

namespace VolumeGap

/-- The inequalities behind the weights, for columns from `l₀` in the first chain and from `l₁` in the second. -/
structure TailFacts (s m2 l₀ l₁ M2 : ℝ) : Prop where
  lamM : ∀ c n2 N2, l₀ ≤ c → (c + s) ^ 2 ≤ N2 → N2 ≤ n2 →
    tLam s n2 m2 N2 M2 c ≤ 4 * (n2 - N2) * c + 10 * c ^ 2 + 8 * n2 / c
  lamI : ∀ c n N2, l₀ ≤ c → c + 1 ≤ n → (n + s) ^ 2 ≤ N2 → tLam s (n ^ 2) m2 N2 M2 c ≤ 0
  vI0 : ∀ c n N2, l₀ ≤ c → c + 1 ≤ n → (n + s) ^ 2 ≤ N2 → (N2 - n ^ 2) / 2 ≤ tV0 s (n ^ 2) m2 N2 M2 c
  vI1 : ∀ c n N2, l₁ ≤ c → c + 1 ≤ n → (n + s) ^ 2 ≤ N2 → (N2 - n ^ 2) / 2 ≤ tV1 s (n ^ 2) m2 N2 M2 c
  hA0 : ∀ c, l₀ ≤ c → (c + 1) * tK0 s M2 c ≤ c * tPi0 s m2 c
  hB0 : ∀ c, l₀ ≤ c → tK0 s M2 c + c ≤ tPi0 s m2 c
  hC0 : ∀ c, l₀ ≤ c → tK0 s M2 c ≤ 5 / 4 * c ^ 2
  hA1 : ∀ c, l₁ ≤ c → (c + 1) * tK1 s M2 c ≤ c * tPi1 s m2 c
  hB1 : ∀ c, l₁ ≤ c → tK1 s M2 c + 2 / 3 * c ≤ tPi1 s m2 c
  hC1 : ∀ c, l₁ ≤ c → tK1 s M2 c ≤ c ^ 2
  hE1 : ∀ c, l₁ ≤ c → tK1 s M2 c + (c - 3) ≤ tPi1 s m2 c
  lamP : ∀ c n, (s = 2 → 1 ≤ M2) → l₀ ≤ c → c + 1 ≤ n → tLam s (n ^ 2) m2 ((n + s - 1) ^ 2) M2 c ≤ 6 * c ^ 2
  hD : ∀ c n, (s = 2 → 1 ≤ M2) → l₀ ≤ c → c + 1 ≤ n →
    (n + c + 2 * s - 2) * tK0 s M2 c + n / 4 ≤ (n + c) * tPi0 s m2 c
  vP : ∀ c n, (s = 2 → 1 ≤ M2) → l₁ ≤ c → c + 1 ≤ n →
    c * n / 2 + n ^ 2 / c / 4 ≤ tV1 s (n ^ 2) m2 ((n + s - 1) ^ 2) M2 c

theorem facts_TG {m M2 : ℝ} (hm : 1 / 2 ≤ m) (hM : (m + (3 / 2)) ^ 2 ≤ M2) : TailFacts (3 / 2) (m ^ 2) (m + 1) (m + 3) M2 where
  lamM c n2 N2 h h1 h2 := lamM_TG hm h h1 h2 hM
  lamI c n N2 h h1 h2 := lamI_TG hm h h1 h2 hM
  vI0 c n N2 h h1 h2 := vI0_TG hm h h1 h2 hM
  vI1 c n N2 h h1 h2 := vI1_TG hm h h1 h2 hM
  hA0 c h := by
    have := hA0_TG hm h hM
    have := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ c by linarith)
    linarith
  hB0 c h := hB0_TG hm h hM
  hC0 c h := hC0_TG hm h hM
  hA1 c h := by
    have := hA1_TG hm h hM
    have := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ c by linarith)
    linarith
  hB1 c h := hB1_TG hm h hM
  hC1 c h := hC1_TG hm h hM
  hE1 c h := hE1_TG hm h hM
  lamP c n _ h h1 := lamP_TG hm h h1 hM
  hD c n _ h h1 := hD_TG hm h h1 hM
  vP c n _ h h1 := vP_TG hm h h1 hM

theorem facts_TZ {M2 : ℝ} (hM : 1 / 4 ≤ M2) : TailFacts (3 / 2) 0 1 2 M2 where
  lamM c n2 N2 h h1 h2 := lamM_TZ h h1 h2 hM
  lamI c n N2 h h1 h2 := lamI_TZ h h1 h2 hM
  vI0 c n N2 h h1 h2 := vI0_TZ h h1 h2 hM
  vI1 c n N2 h h1 h2 := vI1_TZ h h1 h2 hM
  hA0 c h := by
    have := hA0_TZ h hM
    linarith
  hB0 c h := hB0_TZ h hM
  hC0 c h := hC0_TZ h hM
  hA1 c h := by
    have := hA1_TZ h hM
    linarith
  hB1 c h := hB1_TZ h hM
  hC1 c h := hC1_TZ h hM
  hE1 c h := hE1_TZ h hM
  lamP c n _ h h1 := lamP_TZ h h1 hM
  hD c n _ h h1 := hD_TZ h h1 hM
  vP c n _ h h1 := vP_TZ h h1 hM

theorem facts_DG {m M2 : ℝ} (hm : 1 / 2 ≤ m) (hM : (m + 2) ^ 2 ≤ M2) : TailFacts 2 (m ^ 2) (m + 1) (m + 3) M2 where
  lamM c n2 N2 h h1 h2 := lamM_DG hm h h1 h2 hM
  lamI c n N2 h h1 h2 := lamI_DG hm h h1 h2 hM
  vI0 c n N2 h h1 h2 := vI0_DG hm h h1 h2 hM
  vI1 c n N2 h h1 h2 := vI1_DG hm h h1 h2 hM
  hA0 c h := by
    have := hA0_DG hm h hM
    have := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ c by linarith)
    linarith
  hB0 c h := hB0_DG hm h hM
  hC0 c h := hC0_DG hm h hM
  hA1 c h := by
    have := hA1_DG hm h hM
    have := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ c by linarith)
    linarith
  hB1 c h := hB1_DG hm h hM
  hC1 c h := hC1_DG hm h hM
  hE1 c h := hE1_DG hm h hM
  lamP c n _ h h1 := lamP_DG hm h h1 hM
  hD c n _ h h1 := hD_DG hm h h1 hM
  vP c n _ h h1 := vP_DG hm h h1 hM

theorem facts_DZ {M2 : ℝ} (hM : 0 ≤ M2) : TailFacts 2 0 1 2 M2 where
  lamM c n2 N2 h h1 h2 := lamM_DZ h h1 h2 hM
  lamI c n N2 h h1 h2 := lamI_DZ h h1 h2 hM
  vI0 c n N2 h h1 h2 := vI0_DZ h h1 h2 hM
  vI1 c n N2 h h1 h2 := vI1_DZ h h1 h2 hM
  hA0 c h := by
    have := hA0_DZ h hM
    linarith
  hB0 c h := hB0_DZ h hM
  hC0 c h := hC0_DZ h hM
  hA1 c h := by
    have := hA1_DZ h hM
    linarith
  hB1 c h := hB1_DZ h hM
  hC1 c h := hC1_DZ h hM
  hE1 c h := hE1_DZ h hM
  lamP c n h2 h h1 := lamP_DZ h h1 (h2 rfl)
  hD c n h2 h h1 := hD_DZ h h1 (h2 rfl)
  vP c n h2 h h1 := vP_DZ h h1 (h2 rfl)

end VolumeGap
