/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.2: the test array and the lower bound of
(1.4), uniform in the number of layers; for one layer this is Corollary 3.3.
-/
import LowerDegrees.FirstOutside
import LowerDegrees.FirstLocal
import LowerDegrees.FirstIntegral

namespace LowerDegrees

open Finset ThreeSpin SharpSlope intervalIntegral

section
variable {μ b a r : ℕ}

/-- The test array. -/
noncomputable def fstT (μ b a r i l : ℕ) : ℝ :=
  (∫ s in (1 / 2 : ℝ)..(1 - firstDen b (μ + 1) a r / b), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l) /
    (fstJ μ 0 * fstκ (μ + 1))

theorem fstT_intble (hab : a + 2 ≤ b) (hr : r ≤ a) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (i l : ℕ) :
    IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l) MeasureTheory.volume (1 / 2) (1 - ρ) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith)]
  refine ContinuousOn.mul (by fun_prop) ((fstHl_cont (by omega) hab hr i l).mono fun s hs => ?_)
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem fstρ_pos (hab : a + 2 ≤ b) : 0 < firstDen b (μ + 1) a r / b :=
  div_pos (firstDen_pos hab r) (by exact_mod_cast (by omega : 0 < b))

theorem fstT_bounds (hab : a + 2 ≤ b) (hr : r ≤ a) (h1 : firstDen b (μ + 1) a r / b ≤ 1 / 2) {i l : ℕ}
    (hi : i + 2 * l ≤ r) : 0 ≤ fstT μ b a r i l ∧ fstT μ b a r i l ≤ fstT μ b a r i 0 := by
  have h0 := fstρ_pos (μ := μ) (r := r) hab
  have q0 : 0 < fstJ μ 0 * fstκ (μ + 1) := mul_pos (fstJ_pos μ) (fstκ_pos _)
  unfold fstT
  constructor
  · refine div_nonneg (integral_nonneg (by linarith) fun s hs => ?_) q0.le
    have s0 : 0 < s := by linarith [hs.1]
    have s1 : s ≤ 1 := by linarith [hs.2]
    exact mul_nonneg (pow_nonneg (by nlinarith) μ) (fstHl_bounds (by omega) hab hr s0 s1 hi).1
  · refine div_le_div_of_nonneg_right (integral_mono_on (by linarith) (fstT_intble hab hr h0 h1 _ _)
      (fstT_intble hab hr h0 h1 _ _) fun s hs => ?_) q0.le
    have s0 : 0 < s := by linarith [hs.1]
    have s1 : s ≤ 1 := by linarith [hs.2]
    have := (fstHl_bounds (m := μ + 1) (by omega) hab hr s0 s1 hi).2
    rw [← fstHl_zero (by omega) hab hr s0 s1 (by omega)] at this
    exact mul_le_mul_of_nonneg_left this (pow_nonneg (by nlinarith) μ)

/-- The pairing with a solution does not depend on the solution. -/
theorem fstT_pair (hab : a + 2 ≤ b) (hpar : a % 2 = b % 2) (hr : r ≤ a)
    (h1 : firstDen b (μ + 1) a r / b ≤ 1 / 2) {L : ℕ} (hL : 1 ≤ L) {x : ℕ → ℕ → ℝ}
    (hx : LayerFeasible b (μ + 1) a r L x) :
    ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), x i l * fstT μ b a r i l =
      ∑ i ∈ range (r + 1), transfer b (μ + 1) a r (μ + 1) i * fstT μ b a r i 0 := by
  have h0 := fstρ_pos (μ := μ) (r := r) hab
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = firstDen b (μ + 1) a r / b := ⟨_, rfl⟩
  unfold fstT
  rw [← hρ] at h0 h1 ⊢
  have I := fun i l => fstT_intble (μ := μ) hab hr h0 h1 i l
  have e : ∀ (c : ℝ) i l, c * ((∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l) /
      (fstJ μ 0 * fstκ (μ + 1))) = (∫ s in (1 / 2 : ℝ)..(1 - ρ), c * ((1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l)) /
      (fstJ μ 0 * fstκ (μ + 1)) := fun c i l => by rw [integral_const_mul]; ring
  simp only [e, ← sum_div]
  congr 1
  rw [← integral_finsetSum fun i _ => (I i 0).const_mul _]
  have e2 : ∀ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
      (∫ s in (1 / 2 : ℝ)..(1 - ρ), x i l * ((1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l)) =
      ∫ s in (1 / 2 : ℝ)..(1 - ρ), ∑ i ∈ range (r - 2 * l + 1), x i l * ((1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i l) :=
    fun l _ => (integral_finsetSum fun i _ => (I i l).const_mul _).symm
  rw [sum_congr rfl e2, ← integral_finsetSum]
  · congr 1
    funext s
    have k := congrArg (fun z => (1 - s ^ 2) ^ μ * z) (fst_identity hab hpar hr hL hx s)
    simp only [mul_sum] at k
    refine Eq.trans ?_ (k.trans ?_)
    · exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  · intro l _
    have := IntervalIntegrable.sum (range (r - 2 * l + 1)) (fun i _ => (I i l).const_mul (x i l))
    exact this.congr fun s _ => by simp

end

/-- **(3.8)**: the size of the test. -/
theorem fstT_size (μ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b a r i : ℕ, a + 2 ≤ b → r ≤ a →
    C * (firstDen b (μ + 1) a r / b) ≤ 1 → firstDen b (μ + 1) a r / b ≤ 1 / 2 → i ≤ r →
    (firstDen b (μ + 1) a r / b * (i + 1) ≤ 1 → |fstT μ b a r i 0 - √((i : ℝ) + 1)| ≤
      C * (1 + firstDen b (μ + 1) a r / b * (i + 1) * √((i : ℝ) + 1))) ∧
    fstT μ b a r i 0 ≤ C * √(1 / (firstDen b (μ + 1) a r / b)) := by
  have hm : 1 ≤ μ + 1 := by omega
  obtain ⟨C₁, hC₁, near⟩ := fstCut_near μ
  obtain ⟨C₂, hC₂, loc⟩ := fst_local hm
  have q0 : 0 < fstJ μ 0 * fstκ (μ + 1) := mul_pos (fstJ_pos μ) (fstκ_pos _)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) * (fstJ μ 0 * (μ + 1)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; have := fstJ_pos μ; positivity
  refine ⟨C₁ + C₂ * (1 + 2 * C₁) + C₂ + Real.exp 1 * (D * 8) / (fstJ μ 0 * fstκ (μ + 1)), by positivity,
    fun b a r i hab hr hC h1 hi => ?_⟩
  have h0 := fstρ_pos (μ := μ) (r := r) hab
  have x1 : 0 ≤ C₂ * (1 + 2 * C₁) := by positivity
  have x2 : 0 ≤ Real.exp 1 * (D * 8) / (fstJ μ 0 * fstκ (μ + 1)) := by positivity
  have I := fstT_intble (μ := μ) hab hr h0 h1 i 0
  unfold fstT
  have loc := fun s h0 h1 h2 h3 h4 => loc b a r i s hab hr h0 h1 h2 h3 hi h4
  have cmp := fun s h0 h1 h2 => fst_compare (m := μ + 1) hm hab hr (s := s) h0 h1 h2 hi
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = firstDen b (μ + 1) a r / b := ⟨_, rfl⟩
  rw [← hρ] at hC h1 h0 I ⊢
  simp only [← hρ] at loc cmp
  have g0c := fstg0_cont (μ + 1) i
  have J : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s) MeasureTheory.volume (1 / 2) (1 - ρ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have c0 := fstCut_nonneg μ i h0 h1
  have fact : ∀ s ∈ Set.Icc (1 / 2 : ℝ) (1 - ρ), 0 < s ∧ s < 1 ∧ ρ ≤ 1 - s ^ 2 ∧ 0 ≤ (1 - s ^ 2) ^ μ := fun s hs => by
    have a1 : ρ ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact ⟨by linarith [hs.1], by linarith [hs.2], a1, pow_nonneg (by linarith) μ⟩
  have n0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  constructor
  · intro hn
    have hiN : ρ * i ≤ 1 := by nlinarith
    have hC2 : C₂ * ρ ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ h0.le) hC
      linarith
    have up : ∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i 0 ≤ (1 + C₂ * (ρ * i)) * fstCut μ i ρ := by
      unfold fstCut
      rw [← integral_const_mul]
      refine integral_mono_on (by linarith) I (J.const_mul _) fun s hs => ?_
      obtain ⟨s0, s1, s2, s3⟩ := fact s hs
      have := (loc s s0 s1 hC2 s2 hiN).2
      rw [fstHo_eq hm s0 s1.le] at this
      rw [fstHl_zero hm hab hr s0 s1.le hi]
      refine (mul_le_mul_of_nonneg_left this s3).trans (le_of_eq ?_)
      unfold fstg0; ring
    have lo : (1 - C₂ * (ρ * i)) * fstCut μ i ρ ≤ ∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i 0 := by
      unfold fstCut
      rw [← integral_const_mul]
      refine integral_mono_on (by linarith) (J.const_mul _) I fun s hs => ?_
      obtain ⟨s0, s1, s2, s3⟩ := fact s hs
      have := (loc s s0 s1 hC2 s2 hiN).1
      rw [fstHo_eq hm s0 s1.le] at this
      rw [fstHl_zero hm hab hr s0 s1.le hi]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this s3)
      unfold fstg0; ring
    have nr := near i ρ h0 h1 (by linarith)
    obtain ⟨g, hg⟩ : ∃ g, g = fstCut μ i ρ / (fstJ μ 0 * fstκ (μ + 1)) := ⟨_, rfl⟩
    have g0 : 0 ≤ g := by rw [hg]; positivity
    rw [← hg] at nr
    obtain ⟨t, ht⟩ : ∃ t, t = (∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i 0) /
      (fstJ μ 0 * fstκ (μ + 1)) := ⟨_, rfl⟩
    have up' : t ≤ (1 + C₂ * (ρ * i)) * g := by
      rw [ht, hg, ← mul_div_assoc]; exact div_le_div_of_nonneg_right up q0.le
    have lo' : (1 - C₂ * (ρ * i)) * g ≤ t := by
      rw [ht, hg, ← mul_div_assoc]; exact div_le_div_of_nonneg_right lo q0.le
    rw [← ht]
    obtain ⟨q, hq⟩ : ∃ q, q = √((i : ℝ) + 1) := ⟨_, rfl⟩
    have q1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    rw [← hq] at nr ⊢
    obtain ⟨z, hz⟩ : ∃ z, z = ρ * ((i : ℝ) + 1) := ⟨_, rfl⟩
    have z0 : 0 < z := by rw [hz]; positivity
    rw [← hz] at hn nr ⊢
    have gq : g ≤ (1 + 2 * C₁) * q := by
      have := (abs_le.1 nr).2
      have e : C₁ * (1 + z * q) ≤ C₁ * (2 * q) := mul_le_mul_of_nonneg_left (by nlinarith) hC₁
      linarith
    have err : C₂ * (ρ * i) * g ≤ C₂ * (1 + 2 * C₁) * (z * q) := by
      have a1 : ρ * i ≤ z := by rw [hz]; nlinarith
      have a2 : (0 : ℝ) ≤ ρ * i := by positivity
      calc _ ≤ C₂ * z * ((1 + 2 * C₁) * q) := by gcongr
        _ = _ := by ring
    obtain ⟨n1, n2⟩ := abs_le.1 nr
    have zq : 0 ≤ z * q := by positivity
    have t1 := mul_nonneg x1 (by norm_num : (0 : ℝ) ≤ 1)
    have t2 := mul_nonneg hC₂ (by positivity : 0 ≤ 1 + z * q)
    have t3 := mul_nonneg x2 (by positivity : 0 ≤ 1 + z * q)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have up : ∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstHl b (μ + 1) a r s i 0 ≤ Real.exp 1 * fstCut μ i ρ := by
      unfold fstCut
      rw [← integral_const_mul]
      refine integral_mono_on (by linarith) I (J.const_mul _) fun s hs => ?_
      obtain ⟨s0, s1, s2, s3⟩ := fact s hs
      have := cmp s s0 s1 s2
      rw [fstHo_eq hm s0 s1.le] at this
      rw [fstHl_zero hm hab hr s0 s1.le hi]
      refine (mul_le_mul_of_nonneg_left this s3).trans (le_of_eq ?_)
      unfold fstg0; ring
    have far := fstCut_far μ i h0 h1
    rw [← hD] at far
    have sq0 := Real.sqrt_nonneg (1 / ρ)
    calc _ ≤ Real.exp 1 * (D * (8 * √(1 / ρ))) / (fstJ μ 0 * fstκ (μ + 1)) :=
          div_le_div_of_nonneg_right (up.trans (mul_le_mul_of_nonneg_left far (Real.exp_pos 1).le)) q0.le
      _ = Real.exp 1 * (D * 8) / (fstJ μ 0 * fstκ (μ + 1)) * √(1 / ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) sq0

end LowerDegrees
