/-
The lower bound of the sine sums, with explicit constants.
-/
import PairingMeasurements.FrameVar
import PairingMeasurements.FrameStep
import PairingMeasurements.FrameWeight

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

/-- The labels in the full blocks `r₁, …, r₂ - 1`. -/
noncomputable def lab (m : ℕ) (ζ : ℝ) (r₁ r₂ : ℕ) : Finset ℕ := (range m).filter fun i => r₁ ≤ blk ζ i ∧ blk ζ i < r₂

lemma div_iff {N r₁ r₂ b : ℕ} (hN : 0 < N) : (r₁ ≤ b / N ∧ b / N < r₂) ↔ (N * r₁ ≤ b ∧ b < N * r₂) := by
  rw [Nat.le_div_iff_mul_le hN, Nat.div_lt_iff_lt_mul hN, mul_comm r₁, mul_comm r₂]

lemma sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

set_option maxHeartbeats 800000 in
/-- **The sine sums from below.** -/
theorem core {D : Dat} {m k R S r₁ r₂ : ℕ} {η L θ c₁ C₁ K₁ Cw ε₁ Q : ℝ} (hη : 0 < η) (hL : L = η * R) (hS : 0 < S) (hSR : S ≤ R) (hθ : (S : ℝ) ≤ θ * R) (hθ2 : θ * R ≤ 2 * S) (hθ0 : 0 < θ)
    (hr₁ : 0 < r₁) (hR : 2 ^ k * r₂ ≤ R) (hc₁ : 0 < c₁) (hCw : 0 < Cw)
    (hW : ∀ r, 2 ^ k * r₁ ≤ r → r < 2 ^ k * r₂ → c₁ * η ≤ Wb D m η r ∧ Wb D m η r ≤ C₁ * η)
    (hd : ∀ r, 2 ^ k * r₁ ≤ r → r + 1 < 2 ^ k * r₂ → |Wb D m η (r + 1) - Wb D m η r| ≤ K₁ * η ^ 2)
    (hw : ∀ i < m, w0 D i ^ 2 ≤ Cw * (1 / (1 + (i : ℝ))))
    (hb : ∀ r, 2 ^ k * r₁ ≤ r → r < 2 ^ k * r₂ → ∑ i ∈ range m with blk η i = r, 1 / (1 + (i : ℝ)) ≤ 2 * η)
    (hb' : ∀ q, r₁ ≤ q → q < r₂ → ∑ i ∈ range m with blk (2 ^ k * η) i = q, 1 / (1 + (i : ℝ)) ≤ 2 * (2 ^ k * η))
    (hk : 4 * C₁ ^ 2 / 2 ^ k + K₁ ^ 2 * η ^ 2 ≤ c₁ ^ 2 / 4 * θ ^ 2) {v g : ℕ → ℂ} (hv : 3 / 4 * Q ≤ ∑ i ∈ lab m (2 ^ k * η) r₁ r₂, ‖v i‖ ^ 2) (hv' : ∑ i ∈ lab m (2 ^ k * η) r₁ r₂, ‖v i‖ ^ 2 ≤ Q)
    (hg : ∑ i ∈ lab m (2 ^ k * η) r₁ r₂, ‖v i - g (blk (2 ^ k * η) i) * ee i‖ ^ 2 ≤ ε₁ * Q) (hε : ε₁ ≤ 1 / 8) :
    c₁ ^ 2 / 32 * L * Q ≤ 3 * ∑ s ∈ range S, ‖∑ i ∈ lab m (2 ^ k * η) r₁ r₂, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i)‖ ^ 2 +
      3 * (4 * Cw * (Real.exp (Real.pi * θ) - 1) ^ 2 + Cw * ε₁) * L * Q := by
  set I := lab m (2 ^ k * η) r₁ r₂ with hI
  set N := 2 ^ k with hNd
  have hN : 0 < N := by positivity
  have hN1 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hNc : ((N : ℕ) : ℝ) = 2 ^ k := by rw [hNd]; push_cast; rfl
  have hR0 : 0 < R := by omega
  have hR1 : (0 : ℝ) < R := by exact_mod_cast hR0
  have hS1 : (0 : ℝ) < S := by exact_mod_cast hS
  have hQ : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hv'
  have hLp : 0 < L := by rw [hL]; positivity
  have hmem : ∀ i, i ∈ I ↔ i < m ∧ N * r₁ ≤ blk η i ∧ blk η i < N * r₂ := fun i => by
    rw [hI]; unfold lab; rw [mem_filter, mem_range, blk_div, div_iff hN]
  have hbR : ∀ i ∈ I, blk η i < R := fun i hi => ((hmem i).1 hi).2.2.trans_le hR
  let u : ℕ → ℂ := fun i => g (blk (2 ^ k * η) i) * ee i
  let x := ysum I η (fun i => (w0 D i : ℂ) * v i) 0
  let d := ysum I η (fun i => (w0 D i : ℂ) * (v i - u i)) 0
  let p := ysum I η (fun i => (w0 D i : ℂ) * u i) 0
  have hxdp : ∀ r, x r = p r + d r := fun r => by
    simp only [x, d, p, ysum]; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  -- the fibres
  have hfib : ∀ r, N * r₁ ≤ r → r < N * r₂ → I.filter (fun i => blk η i = r) = (range m).filter fun i => blk η i = r := fun r h1 h2 => by
    ext i; rw [mem_filter, mem_filter, hmem, mem_range]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
  have hemp : ∀ r, ¬(N * r₁ ≤ r ∧ r < N * r₂) → I.filter (fun i => blk η i = r) = ∅ := fun r h => by
    rw [filter_eq_empty_iff]; intro i hi hr
    exact h (by rw [← hr]; exact ((hmem i).1 hi).2)
  have hzero : ∀ (f : ℕ → ℂ) r, ¬(N * r₁ ≤ r ∧ r < N * r₂) → ysum I η f 0 r = 0 := fun f r h => by unfold ysum; rw [hemp r h, sum_empty]
  have hn0 : ¬(N * r₁ ≤ 0 ∧ 0 < N * r₂) := by rintro ⟨a, -⟩; have := Nat.mul_pos hN hr₁; omega
  have hnR : ¬(N * r₁ ≤ R ∧ R < N * r₂) := by omega
  have hp : ∀ r, p r = if N * r₁ ≤ r ∧ r < N * r₂ then g (r / N) * Wb D m η r else 0 := fun r => by
    by_cases h : N * r₁ ≤ r ∧ r < N * r₂
    · rw [ite_eq_left h]
      simp only [p, ysum, Wb]
      rw [hfib r h.1 h.2, Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hr := (mem_filter.1 hi).2
      simp only [u]; rw [blk_div, hr]; push_cast; ring
    · rw [ite_eq_right h]; exact hzero _ r h
  -- the mass
  let G := ∑ q ∈ Ico r₁ r₂, ‖g q‖ ^ 2
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have hF : ∑ i ∈ I, ‖u i‖ ^ 2 ≤ 2 * (2 ^ k * η) * G := by
    rw [← sum_fiberwise_of_maps_to (s := I) (t := Ico r₁ r₂) (g := blk (2 ^ k * η)) fun i hi => by have := (mem_filter.1 hi).2; exact mem_Ico.2 this]
    simp only [G]; rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨q1, q2⟩ := mem_Ico.1 hq
    calc _ = ‖g q‖ ^ 2 * ∑ i ∈ I with blk (2 ^ k * η) i = q, 1 / (1 + (i : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
          simp only [u]; rw [(mem_filter.1 hi).2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ee_sq]
      _ ≤ ‖g q‖ ^ 2 * ∑ i ∈ range m with blk (2 ^ k * η) i = q, 1 / (1 + (i : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (sq_nonneg _)
          exact filter_subset_filter _ (filter_subset _ _)
      _ ≤ ‖g q‖ ^ 2 * (2 * (2 ^ k * η)) := mul_le_mul_of_nonneg_left (hb' q q1 q2) (sq_nonneg _)
      _ = _ := by ring
  have hQF : Q / 8 ≤ 2 ^ k * η * G := by
    have a1 : ∑ i ∈ I, ‖v i‖ ^ 2 ≤ 2 * ∑ i ∈ I, ‖u i‖ ^ 2 + 2 * ∑ i ∈ I, ‖v i - u i‖ ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := norm_add_le (u i) (v i - u i)
      rw [add_sub_cancel] at this
      nlinarith [sq_nonneg (‖u i‖ - ‖v i - u i‖), norm_nonneg (v i), pow_le_pow_left₀ (norm_nonneg _) this 2]
    have a2 : ε₁ * Q ≤ 1 / 8 * Q := mul_le_mul_of_nonneg_right hε hQ
    linarith
  -- the low frequencies of the step function
  have low := step_low (g := g) (W := Wb D m η) (p := p) hS hSR hN hr₁ hR (by positivity : 0 ≤ c₁ * η) hW hd hp
  rw [hNc] at low
  have low' : c₁ ^ 2 / 4 * L * (2 ^ k * η * G) ≤ ∑ s ∈ range S, ‖Sn R p s‖ ^ 2 := by
    refine le_trans ?_ low
    have e1 : (R : ℝ) ^ 3 / (4 * S ^ 2) ≤ R / θ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) hθ2 2
      nlinarith [mul_le_mul_of_nonneg_left this hR1.le]
    have e2 : R / θ ^ 2 * (4 * (C₁ * η) ^ 2 + 2 ^ k * (K₁ * η ^ 2) ^ 2) ≤ R * (2 ^ k * η ^ 2 * (c₁ ^ 2 / 4)) := by
      have := mul_le_mul_of_nonneg_left hk (show 0 ≤ (R : ℝ) / θ ^ 2 * (2 ^ k * η ^ 2) by positivity)
      calc _ = (R : ℝ) / θ ^ 2 * (2 ^ k * η ^ 2) * (4 * C₁ ^ 2 / 2 ^ k + K₁ ^ 2 * η ^ 2) := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp
    have e3 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 4 * (C₁ * η) ^ 2 + 2 ^ k * (K₁ * η ^ 2) ^ 2 by positivity)
    have e4 := mul_le_mul_of_nonneg_right (e3.trans e2) hG0
    rw [sub_mul, hL]
    have e5 : (R : ℝ) / 2 * (2 ^ k * (c₁ * η) ^ 2) * G = c₁ ^ 2 / 2 * (η * R) * (2 ^ k * η * G) := by ring
    change _ ≤ (R : ℝ) / 2 * (2 ^ k * (c₁ * η) ^ 2) * G - R ^ 3 / (4 * S ^ 2) * (4 * (C₁ * η) ^ 2 + 2 ^ k * (K₁ * η ^ 2) ^ 2) * G
    rw [e5]; linarith
  -- the rest
  have hM : ∀ r, ∑ i ∈ I with blk η i = r, w0 D i ^ 2 ≤ Cw * (2 * η) := fun r => by
    by_cases h : N * r₁ ≤ r ∧ r < N * r₂
    · rw [hfib r h.1 h.2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb r h.1 h.2) hCw.le)
      rw [mul_sum]; exact sum_le_sum fun i hi => hw i (mem_range.1 (mem_filter.1 hi).1)
    · rw [hemp r h, sum_empty]; positivity
  have rest : ∑ s ∈ range S, ‖Sn R d s‖ ^ 2 ≤ Cw * ε₁ * L * Q := by
    have a1 := parseval_sin hR0 (x := d) (hzero _ 0 hn0) (hzero _ R hnR)
    have a2 := ysum_bound hη hbR hM (fun i => v i - u i) 0
    have a3 := a2.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hSR) fun _ _ _ => sq_nonneg _).trans ?_
    have a4 := mul_le_mul_of_nonneg_left a3 (show (0 : ℝ) ≤ R / 2 by positivity)
    calc _ = (R : ℝ) / 2 * ∑ r ∈ range R, ‖d r‖ ^ 2 := by linarith
      _ ≤ _ := a4
      _ = _ := by rw [hL]; ring
  have cmp := compare hR0 hη hL hSR hθ hθ0.le (by positivity : 0 ≤ Cw * (2 * η)) hbR hM v
  have cmp' : ∑ s ∈ range S, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i) - Sn R x s‖ ^ 2 ≤ 4 * Cw * (Real.exp (Real.pi * θ) - 1) ^ 2 * L * Q := by
    refine cmp.trans ?_
    calc _ ≤ (Real.exp (Real.pi * θ) - 1) ^ 2 * (2 * R * (Cw * (2 * η)) * Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' (by positivity)) (sq_nonneg _)
      _ = _ := by rw [hL]; ring
  have tri : ∑ s ∈ range S, ‖Sn R p s‖ ^ 2 ≤ 3 * ∑ s ∈ range S, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i)‖ ^ 2 +
      3 * ∑ s ∈ range S, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i) - Sn R x s‖ ^ 2 + 3 * ∑ s ∈ range S, ‖Sn R d s‖ ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have e : Sn R x s = Sn R p s + Sn R d s := by unfold Sn; rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by rw [hxdp]; ring
    generalize ∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i) = z
    have e2 : Sn R p s = z - (z - Sn R x s) - Sn R d s := by rw [e]; ring
    have a1 : ‖Sn R p s‖ ≤ ‖z‖ + ‖z - Sn R x s‖ + ‖Sn R d s‖ := by
      nth_rewrite 1 [e2]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    exact (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans (sq3 _ _ _)
  have fin := mul_le_mul_of_nonneg_left hQF (show 0 ≤ c₁ ^ 2 / 4 * L by positivity)
  linarith

end PairingMeasurements.Frame
