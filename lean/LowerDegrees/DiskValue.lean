/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the upper bound (`diskMin_le_certUpper`) and
Proposition 8.1 from the two certificates (`disk_value'`).
-/
import LowerDegrees.DiskTail

namespace LowerDegrees

open Finset Filter Topology

namespace Disk

/-- Equations from partial sums, for an array of finite cost. -/
theorem feasible_of_tendsto (x : ℕ → ℕ → ℝ) (hx : Summable fun p : ℕ × ℕ => (x p.1 p.2 / rt p.1) ^ 2)
    (h : ∀ n, Tendsto (fun K : ℕ => ∑ i ∈ range K, conv x n i) atTop (𝓝 1)) :
    DiskFeasible 1 fun i l => x i l / rt i := by
  rw [feasible_one_iff]
  have hs : ∀ n, Summable (conv x n) := by
    intro n
    have h1 := (eqn_hasSum le_rfl (f := fun i l => x i l / rt i) hx n).summable
    simp only [theta_conv] at h1
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have h2 := (eqn_hasSum le_rfl (f := fun i l => x i l / rt i) hx n).summable
      simp only [theta_conv] at h2
      simpa using h1.add (ih h2)
  intro n
  have := (hs n).hasSum
  rwa [tendsto_nhds_unique this.tendsto_sum_nat (h n)] at this

theorem conv_cast (x : ℕ → ℕ → ℚ) (n i : ℕ) : conv (fun i l => (x i l : ℝ)) n i = ((cv (certB i) (x i) n : ℚ) : ℝ) := by
  unfold conv cv; push_cast; rfl

/-- The residual `e(z)`. -/
def res (H : ℕ) (t : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ l ∈ range (n + 1), ∑ i ∈ range (H - l + 1), (certX i l - certx t i l) * certB i (n - l)

/-- The array of Section 8: the trial entries and the correction up to `H`, the reference solution above. -/
def trial (H : ℕ) (t : ℕ → ℚ) (i l : ℕ) : ℚ :=
  if i + l ≤ H then certx t i l + (if i = 0 then 4 * res H t l else 0) else certX i l

theorem trial_eq (H : ℕ) (t : ℕ → ℚ) {n K : ℕ} (hK : H + 1 ≤ K) :
    ∑ i ∈ range K, cv (certB i) (trial H t i) n = ∑ i ∈ range K, cv (certB i) (certX i) n := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have e : ∀ i, cv (certB i) (trial H t i) n - cv (certB i) (certX i) n =
      (∑ l ∈ range (n + 1), if i + l ≤ H then -((certX i l - certx t i l) * certB i (n - l)) else 0) +
        if i = 0 then (if n ≤ H then res H t n else 0) else 0 := by
    intro i
    have e1 : cv (certB i) (trial H t i) n - cv (certB i) (certX i) n =
        ∑ l ∈ range (n + 1), certB i (n - l) * (trial H t i l - certX i l) := by
      unfold cv
      rw [← sum_sub_distrib, ← sum_range_reflect]
      refine sum_congr rfl fun l hl => ?_
      have : l ≤ n := by simpa [Nat.lt_succ_iff] using hl
      rw [Nat.add_sub_cancel, Nat.sub_sub_self this]; ring
    have e2 : (if i = 0 then (if n ≤ H then res H t n else 0) else 0) =
        ∑ l ∈ range (n + 1), if i + l ≤ H then certB i (n - l) * (if i = 0 then 4 * res H t l else 0) else 0 := by
      split_ifs with h0 h1
      · subst h0
        rw [sum_eq_single n]
        · simp [h1, certB, certD]; ring
        · intro l hl hne
          have : ¬ n - l ≤ 0 := by have := mem_range.1 hl; omega
          simp [certB, this]
        · simp
      · subst h0
        symm
        refine sum_eq_zero fun l hl => ?_
        split_ifs with h2
        · have : ¬ n - l ≤ 0 := by omega
          simp [certB, this]
        · rfl
      · simp
    rw [e1, e2, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold trial
    split_ifs <;> ring
  simp only [e]
  rw [sum_add_distrib, sum_ite_eq' (range K) 0, ite_eq_left (by simp; omega), sum_comm]
  have e3 : ∀ l ∈ range (n + 1), (∑ i ∈ range K,
      if i + l ≤ H then -((certX i l - certx t i l) * certB i (n - l)) else 0) =
      if n ≤ H then -∑ i ∈ range (H - l + 1), (certX i l - certx t i l) * certB i (n - l) else 0 := by
    intro l hl
    have hl' : l ≤ n := by simpa [Nat.lt_succ_iff] using hl
    split_ifs with h0
    · rw [← sum_neg_distrib, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp only [mem_filter, mem_range]; omega
    · refine sum_eq_zero fun i _ => ?_
      split_ifs with h1
      · have : ¬ n - l ≤ i := by omega
        simp [certB, this]
      · rfl
  rw [sum_congr rfl e3]
  split_ifs
  · rw [sum_neg_distrib]; unfold res; ring
  · simp

/-- Minkowski's inequality for finite sums. -/
theorem sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, (a i + b i) ^ 2 ≤ (√(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2)) ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s a b
  have h1 := Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (a i) : 0 ≤ ∑ i ∈ s, a i ^ 2)
  have h2 := Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (b i) : 0 ≤ ∑ i ∈ s, b i ^ 2)
  have e : ∑ i ∈ s, (a i + b i) ^ 2 = ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]; nlinarith

theorem sum_tri {M : Type*} [AddCommMonoid M] (H : ℕ) (F : ℕ → ℕ → M) :
    ∑ h ∈ range (H + 1), ∑ i ∈ range (h + 1), F i (h - i) =
      ∑ i ∈ range (H + 1), ∑ l ∈ range (H - i + 1), F i l := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · rintro ⟨k, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
  · rintro ⟨j, k⟩ hp; simp only [mem_sigma, mem_range] at hp
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨k, j⟩ hp; simp
  · rintro ⟨j, k⟩ hp; rfl

/-- The part of the cost up to `H`. -/
theorem trial_low (H : ℕ) (t : ℕ → ℚ) : ∑ i ∈ range (H + 1), ∑ l ∈ range (H - i + 1), ((trial H t i l : ℝ) / rt i) ^ 2 ≤
    (√(certV H t : ℝ) + 4 * √(certE H t : ℝ) / √3) ^ 2 := by
  rw [sum_sigma' (range (H + 1)) (fun i => range (H - i + 1)) (fun i l => ((trial H t i l : ℝ) / rt i) ^ 2)]
  set T := (range (H + 1)).sigma fun i => range (H - i + 1) with hT
  have e0 : ∑ p ∈ T, ((trial H t p.1 p.2 : ℝ) / rt p.1) ^ 2 = ∑ p ∈ T, ((certx t p.1 p.2 : ℝ) / rt p.1 +
      (if p.1 = 0 then 4 * (res H t p.2 : ℝ) else 0) / rt p.1) ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    simp only [hT, mem_sigma, mem_range] at hp
    rw [← add_div]; unfold trial; rw [ite_eq_left (by omega)]
    split_ifs <;> push_cast <;> rfl
  have e1 : ∑ p ∈ T, ((certx t p.1 p.2 : ℝ) / rt p.1) ^ 2 = certV H t := by
    rw [hT, sum_sigma]; unfold certV; push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [div_pow, rt_sq]
  have e2 : ∑ p ∈ T, ((if p.1 = 0 then 4 * (res H t p.2 : ℝ) else 0) / rt p.1) ^ 2 = 16 / 3 * certE H t := by
    rw [hT, sum_sigma, sum_eq_single 0]
    · have : certE H t = ∑ n ∈ range (H + 1), res H t n ^ 2 := rfl
      rw [this]; push_cast; rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      change (4 * (res H t l : ℝ) / rt 0) ^ 2 = _
      rw [div_pow, rt_sq]; push_cast; ring
    · intro i _ hi; exact sum_eq_zero fun l _ => by simp [hi]
    · simp
  rw [e0]
  refine (sum_add_sq_le _ _ _).trans (le_of_eq ?_)
  rw [e1, e2, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

/-- **The upper bound of Section 8**, for every trial vector. -/
theorem diskMin_le_certUpper {H : ℕ} (hH : 1024 ≤ H) (t : ℕ → ℚ) : diskMin 1 ≤ certUpper H t := by
  set F : ℕ × ℕ → ℝ := fun p => ((trial H t p.1 p.2 : ℝ) / rt p.1) ^ 2 with hF
  set low : ℝ := ∑ h ∈ range (H + 1), ∑ i ∈ range (h + 1), F (i, h - i) with hlow
  have h1 : HasSum (fun h => if h ≤ H then ∑ i ∈ range (h + 1), F (i, h - i) else 0) low := by
    have : HasSum (fun h => if h ≤ H then ∑ i ∈ range (h + 1), F (i, h - i) else 0)
        (∑ h ∈ range (H + 1), if h ≤ H then ∑ i ∈ range (h + 1), F (i, h - i) else 0) :=
      hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right (by simpa [Nat.lt_succ_iff] using hi)
    convert this using 1
    exact sum_congr rfl fun i hi => (ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)).symm
  have h2 := h1.add ((hasSum_tail (by omega : 1 ≤ H)).mul_left 5)
  obtain ⟨e, he, hle⟩ := pair_sum (F := F) (fun p => sq_nonneg _) h2 (by
    intro h
    split_ifs with g
    · simp
    · have g' : H < h := by omega
      have hh : (1024 : ℝ) < h := by exact_mod_cast (by omega : 1024 < h)
      have h3 := (Rat.cast_le (K := ℝ)).2 (certX_diag (by omega : 1024 < h))
      push_cast at h3
      have h4 : ∑ i ∈ range (h + 1), F (i, h - i) = ∑ i ∈ range (h + 1), (certX i (h - i) : ℝ) ^ 2 / (2 * i + 3) := by
        refine sum_congr rfl fun i hi => ?_
        have : i ≤ h := by simpa [Nat.lt_succ_iff] using hi
        simp only [hF, trial]
        rw [ite_eq_right (by omega), div_pow, rt_sq]
      rw [h4, zero_add]
      refine h3.trans ?_
      rw [div_sub_div _ _ (by linarith) (by linarith), mul_div_assoc', div_le_div_iff₀ (by positivity)
        (mul_pos (by linarith) (by linarith))]
      nlinarith)
  have hf : DiskFeasible 1 fun i l => (trial H t i l : ℝ) / rt i := by
    refine feasible_of_tendsto (fun i l => (trial H t i l : ℝ)) he.summable fun n => ?_
    refine (tendsto_certX n).congr' ?_
    filter_upwards [eventually_ge_atTop (H + 1)] with K hK
    rw [← trial_eq H t hK]; push_cast
    exact sum_congr rfl fun i _ => (conv_cast _ n i).symm
  refine (diskMin_le hf he).trans (hle.trans ?_)
  have h5 : low ≤ (√(certV H t : ℝ) + 4 * √(certE H t : ℝ) / √3) ^ 2 := by
    rw [hlow, sum_tri H fun i l => F (i, l)]; exact trial_low H t
  unfold certUpper
  have : 5 * (1 / (H : ℝ)) = 5 / H := by ring
  linarith

end Disk

/-- **Proposition 8.1** from the two certificates: `2.471 < ℰ_1 < 2.485`. -/
theorem disk_value' (h : DiskCertificates) :
    (2471 / 1000 : ℝ) < diskMin 1 ∧ diskMin 1 < 2485 / 1000 := by
  obtain ⟨⟨y, hy⟩, t, ht⟩ := h
  refine ⟨?_, (Disk.diskMin_le_certUpper (by norm_num) t).trans_lt ht⟩
  have h1 := (Rat.cast_lt (K := ℝ)).2 hy
  push_cast at h1
  exact h1.trans_le (Disk.certLower_le _ _ y)

end LowerDegrees
