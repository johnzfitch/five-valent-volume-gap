/-
Theorem 8.1, part 6: the first harmonic of the potential at `y = ∞`; the frequency `expo` is not free.
-/
import WaveTransform.RemainForm

namespace WaveTransform.RPot

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Ser ZeroWaves.Series PhaseRule.Connection

/-- The values of `expo` and `factor`. -/
structure Lead (E : End) (d : ℕ) (A : ℝ) : Prop where
  pos : 0 < d
  low : ∀ j < d, pr E j = 0
  at_d : -4 * pr E d = A
  ne : A ≠ 0
  freq : E.Freq (2 * d)
  closed : ¬E.Free (2 * d)

theorem lead_left {m dn : ℕ} (hE : (End.left m dn).Adm) (hI : (End.left m dn).Integral) :
    Lead (.left m dn) (if dn = 2 * m then 2 else 1) (if dn = 2 * m then 4 * (1 - 4 * (m : ℝ) ^ 2) else 4 * (((dn : ℝ) / 2) ^ 2 - (m : ℝ) ^ 2)) := by
  have hE' : 2 * m ≤ dn := hE hI
  have hI' : Even dn := hI
  split_ifs with h
  · subst h
    refine ⟨by norm_num, fun j hj => ?_, ?_, ?_, ⟨by norm_num, by simp [hI]; decide⟩, ?_⟩
    · interval_cases j
      · simp [pr]
      · simp only [pr]; push_cast; ring
    · simp only [pr]; push_cast; ring
    · intro h
      have h1 : 4 * (m : ℝ) ^ 2 = 1 := by linarith
      have h2 : 4 * m ^ 2 = 1 := by exact_mod_cast h1
      omega
    · rintro ⟨j, hj, h⟩
      have : (0 : ℤ) ≤ ((2 * m : ℕ) : ℤ) - 2 * m + 2 + 4 * j := by push_cast; omega
      rw [abs_of_nonneg this] at h; push_cast at h; omega
  · refine ⟨by norm_num, fun j hj => ?_, ?_, ?_, ⟨by norm_num, by simp [hI]⟩, ?_⟩
    · interval_cases j; simp [pr]
    · simp only [pr]; push_cast; ring
    · intro h1
      have h2 : ((dn : ℝ)) ^ 2 = (2 * m) ^ 2 := by linarith
      have h3 : dn ^ 2 = (2 * m) ^ 2 := by exact_mod_cast h2
      exact h (Nat.pow_left_injective two_ne_zero h3)
    · rintro ⟨j, hj, h'⟩
      have : (0 : ℤ) ≤ (dn : ℤ) - 2 * m + 2 + 4 * j := by omega
      rw [abs_of_nonneg this] at h'; push_cast at h'
      obtain ⟨k, hk⟩ := hI'
      omega

theorem lead_right {lam : ℤ} (hI : (End.right lam).Integral) : Lead (.right lam) (if lam = 0 then 2 else 1) (if lam = 0 then -1 / 16 else -(lam : ℝ) / 4) := by
  have hI' : Even lam := hI
  have hf : ∀ d : ℕ, d ≠ 0 → (2 * d : ℤ) < |lam| + 2 ∨ (lam = 0 ∧ d = 2) → ¬(End.right lam).Free (2 * d) := fun d hd h hF => by
    have h2 : ¬lam % 2 = 1 := by rw [Int.even_iff] at hI'; omega
    change FreeEnd.rightFree lam (2 * d) at hF
    rw [FreeEnd.rightFree, ite_eq_right h2] at hF
    obtain ⟨j, hj⟩ := hF
    push_cast at hj
    rcases h with h | ⟨h, h'⟩
    · omega
    · subst h h'; simp at hj; omega
  split_ifs with h
  · subst h
    refine ⟨by norm_num, fun j hj => ?_, ?_, by norm_num, ⟨by norm_num, by simp [hI]; decide⟩, hf 2 (by norm_num) (Or.inr ⟨rfl, rfl⟩)⟩
    · interval_cases j <;> simp [pr]
    · simp only [pr]; norm_num
  · refine ⟨by norm_num, fun j hj => ?_, ?_, ?_, ⟨by norm_num, by simp [hI]⟩, hf 1 (by norm_num) (Or.inl ?_)⟩
    · interval_cases j; simp [pr]
    · simp only [pr]; simp; ring
    · have : (lam : ℝ) ≠ 0 := by exact_mod_cast h
      intro h'; exact this (by linarith)
    · have := abs_pos.2 h; push_cast; omega

/-- `V = A e^{-dy} sin (dt) + O(e^{-(d+1)y})`. -/
theorem expand {E : End} {d : ℕ} {A : ℝ} (L : Lead E d A) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, 1 ≤ p.1 →
    |E.pot p - A * (Real.exp (-(d * p.1)) * Real.sin (d * p.2))| ≤ C * Real.exp (-((d + 1) * p.1)) := by
  set K := Real.exp (1 / 2) with hK
  have hK1 : 1 < K := by rw [hK]; exact Real.one_lt_exp_iff.2 (by norm_num)
  have hG : Gd E K := by cases E <;> simp only [Gd] <;> linarith
  obtain ⟨M, hM, hb⟩ := pa_bound hG
  set q := Real.exp (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hKq : K * Real.exp (-1) = q := by rw [hK, hq, ← Real.exp_add]; norm_num
  have hgeo : Summable fun i : ℕ => q ^ i := summable_geometric_of_lt_one hq0 hq1
  refine ⟨4 * (M * K ^ (d + 1) * ∑' i : ℕ, q ^ i), mul_nonneg (by norm_num) (mul_nonneg (by positivity) (tsum_nonneg fun i : ℕ => pow_nonneg hq0 i)), fun p hp => ?_⟩
  obtain ⟨y, t⟩ := p
  simp only at hp ⊢
  set ξ : ℂ := Complex.exp (-(y + t * Complex.I)) with hξ
  have hn : ‖ξ‖ = Real.exp (-y) := by rw [hξ, Complex.norm_exp]; simp
  have hn1 : ‖ξ‖ ≤ Real.exp (-1) := by rw [hn]; exact Real.exp_le_exp.2 (by linarith)
  have tail : ∀ i, ‖pa E (i + (d + 1)) * ξ ^ (i + (d + 1))‖ ≤ M * K ^ (d + 1) * ‖ξ‖ ^ (d + 1) * q ^ i := fun i => by
    rw [norm_mul, norm_pow]
    have h1 : (K * ‖ξ‖) ^ i ≤ q ^ i := pow_le_pow_left₀ (by positivity) (by rw [← hKq]; exact mul_le_mul_of_nonneg_left hn1 (by positivity)) i
    calc _ ≤ M * K ^ (i + (d + 1)) * ‖ξ‖ ^ (i + (d + 1)) := mul_le_mul_of_nonneg_right (hb _) (by positivity)
      _ = M * K ^ (d + 1) * ‖ξ‖ ^ (d + 1) * (K * ‖ξ‖) ^ i := by rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have ht : Summable fun i => pa E (i + (d + 1)) * ξ ^ (i + (d + 1)) := Summable.of_norm_bounded (hgeo.mul_left _) tail
  have hs : Summable fun i => pa E i * ξ ^ i := (summable_nat_add_iff (d + 1)).1 ht
  have hsum : psum (pa E) ξ = pa E d * ξ ^ d + ∑' i, pa E (i + (d + 1)) * ξ ^ (i + (d + 1)) := by
    rw [psum, ← hs.sum_add_tsum_nat_add (d + 1), Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro j hj
    rw [pa, L.low j (Finset.mem_range.1 hj)]; simp
  have hT : ‖∑' i, pa E (i + (d + 1)) * ξ ^ (i + (d + 1))‖ ≤ M * K ^ (d + 1) * ‖ξ‖ ^ (d + 1) * ∑' i : ℕ, q ^ i := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hgeo.mul_left _).hasSum tail
  have him : (pa E d * ξ ^ d).im = -(pr E d * (Real.exp (-(d * y)) * Real.sin (d * t))) := by
    have : ξ ^ d = Complex.exp (((-(d * y) : ℝ) : ℂ) + ((-(d * t) : ℝ) : ℂ) * Complex.I) := by
      rw [hξ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, pa, Complex.im_ofReal_mul, Complex.exp_im]
    simp
  rw [pot_eq E (Fun.rad_pos (by linarith)) t, hsum, Complex.add_im, him, ← L.at_d]
  rw [show 4 * (-(pr E d * (Real.exp (-(d * y)) * Real.sin (d * t))) + (∑' i, pa E (i + (d + 1)) * ξ ^ (i + (d + 1))).im) - -4 * pr E d * (Real.exp (-(d * y)) * Real.sin (d * t)) =
    4 * (∑' i, pa E (i + (d + 1)) * ξ ^ (i + (d + 1))).im by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h3 : ‖ξ‖ ^ (d + 1) = Real.exp (-((d + 1) * y)) := by rw [hn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3] at hT
  have := (Complex.abs_im_le_norm _).trans hT
  calc _ ≤ 4 * (M * K ^ (d + 1) * Real.exp (-((d + 1) * y)) * ∑' i : ℕ, q ^ i) := by linarith
    _ = _ := by ring

end WaveTransform.RPot
