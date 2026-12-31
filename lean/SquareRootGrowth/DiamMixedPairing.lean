/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the pairing of a source array with a
test function, for integral `J` and two residues.
-/
import SquareRootGrowth.DiamMixedCore

namespace SquareRootGrowth.Diam

open Finset VolumeGap UniformGap UniformGap.FreeRowAux

lemma frac_le {Z ε : ℝ} (hε : 0 < ε) (hZ : 0 ≤ Z) : Z / (1 + Z / ε ^ 2) ≤ ε ^ 2 := by
  have h : 0 < 1 + Z / ε ^ 2 := by positivity
  rw [div_le_iff₀ h, show ε ^ 2 * (1 + Z / ε ^ 2) = ε ^ 2 + Z by field_simp]
  linarith [sq_nonneg ε]

/-- **The pairing with a test function.** -/
theorem mixed_pairing (D : ℕ) {G L α β ε : ℝ} (hG : 1 ≤ G) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (c : Spins) (J q N p N' : ℕ) (κ : ℝ) (w g : ℕ → ℕ → ℝ), Fit c → Par c J q N p N' → (N + N') % 2 = 1 →
      κ = (J : ℝ) + 1 / 2 → 8 * G ≤ κ → 1 ≤ α * κ → Size D G κ N q → Size D G κ N' p → OnNds c w → Test L α β κ g →
      |∑ s ∈ nds c, w s.1 s.2 * g (s.1 + s.2 - 1) (J + s.1 - s.2)| ≤ κ ^ 2 * (ε * √(massD c w) + C * et c w) := by
  obtain ⟨A₁, hA1⟩ : ∃ x : ℝ, x = 2 * ((β + 1) * e1c D G L α β) := ⟨_, rfl⟩
  have hA10 : 0 ≤ A₁ := by have := e1c_nonneg (D := D) (L := L) (α := α) hG hβ; rw [hA1]; positivity
  obtain ⟨A₂, hA2⟩ : ∃ x : ℝ, x = (β + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ x : ℝ, x = G * (A₁ + (1 + D) * A₂) := ⟨_, rfl⟩
  have hA20 : 0 ≤ A₂ := by rw [hA2]; positivity
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 1 + 16 * X / ε ^ 2 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by have : 0 ≤ 16 * X / ε ^ 2 := by positivity
                         linarith
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = 1 + 4 * (1 + 2 * Y) * A₁ / ε ^ 2 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by have : 0 ≤ 4 * (1 + 2 * Y) * A₁ / ε ^ 2 := by positivity
                         linarith
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = 36 * ((2 + 16 * G * (D + 1) * (R + 1 + D)) ^ 2 * A₂) := ⟨_, rfl⟩
  refine ⟨G * √B, fun c J q N p N' κ w g hc hP hpar hκd hκ hακ hS hS' hw hg => ?_⟩
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨s1, s2, s3⟩ := test_sums hG hβ hκ1 hα hακ hS hS' hg
  obtain ⟨φ, f, a0, a1, a2, a3, a4, a5, a6, a7⟩ :=
    approx_solve (m := q) (m' := p) hpar (fun j i => g (q + j) (p + i)) R
  have hbr : (0 : ℝ) < (q : ℝ) + N := by have := hS.lo; by_contra hc; nlinarith
  have hbeq := hP.b
  have rect : ∀ s ∈ nds c, q ≤ s.1 + s.2 - 1 ∧ p ≤ J + s.1 - s.2 ∧ s.1 + s.2 - 1 - q < N ∧ J + s.1 - s.2 - p < N' :=
    fun s hs => by
      obtain ⟨i, l⟩ := s
      have h1 := (mem_nds hc).1 hs
      obtain ⟨g0, g1, g2, g3, g4⟩ := hP
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  -- the decomposition
  have dec : ∑ s ∈ nds c, w s.1 s.2 * g (s.1 + s.2 - 1) (J + s.1 - s.2) =
      ∑ s ∈ nds c, w s.1 s.2 * lab q p f (s.1 + s.2 - 1) (J + s.1 - s.2) +
        ∑ s ∈ cls c, lab q p φ (s.1 + s.2) (J + s.1 - s.2) * czZ c w s.1 s.2 := by
    have := mixed_parts hc hP hw (Φ := lab q p φ) fun k ℓ hn => by
      unfold lab
      split_ifs with h
      · exact a0 _ _ (by omega)
      · rfl
    rw [sum_congr rfl fun s (_ : s ∈ cls c) => mul_comm (lab q p φ (s.1 + s.2) (J + s.1 - s.2)) (czZ c w s.1 s.2),
      ← this, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨u1, u2, u3, u4⟩ := rect s hs
    rw [zT_lab hP φ u1 u2, ← mul_add]
    congr 1
    have := a1 _ u3 _ u4
    rw [Nat.add_sub_cancel' u1, Nat.add_sub_cancel' u2] at this
    rw [this]; unfold lab; rw [ite_eq_left ⟨u1, u2⟩]
  -- the error
  have E1 : ∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2 ≤ A₁ * κ ^ 2 / R := by
    rw [le_div_iff₀ (by linarith), mul_comm]
    refine a6.trans ((add_le_add s1 s2).trans (le_of_eq ?_)); rw [hA1]; ring
  have E2 : ∑ i ∈ range N', ∑ j ∈ range N, ((q + j : ℕ) : ℝ) ^ 2 * f j i ^ 2 ≤ 2 * X * κ ^ 4 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    calc _ ≤ ∑ i ∈ range N', 2 * ((q : ℝ) + N) * (enX N q (fun j => f j i) + (1 + q) * ∑ j ∈ range N, f j i ^ 2) :=
          sum_le_sum fun i _ => label_moment hN fun j => f j i
      _ = 2 * ((q : ℝ) + N) * (∑ i ∈ range N', enX N q (fun j => f j i) +
            (1 + q) * ∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm (s := range N') (t := range N)]
      _ ≤ 2 * (G * κ ^ 2) * (A₁ * κ ^ 2 + (1 + D) * (A₂ * κ ^ 2)) := by
          have hq : (q : ℝ) ≤ D := by exact_mod_cast hS.lab
          have t1 : ∑ i ∈ range N', enX N q (fun j => f j i) ≤ A₁ * κ ^ 2 := by
            refine a7.trans (s1.trans ?_)
            have := e1c_nonneg (D := D) (L := L) (α := α) hG hβ
            have : 0 ≤ (β + 1) * e1c D G L α β * κ ^ 2 := by positivity
            rw [hA1]; linarith
          have t2 := a5.trans s3; rw [← hA2] at t2
          have t3 : (1 + (q : ℝ)) * ∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2 ≤ (1 + D) * (A₂ * κ ^ 2) :=
            mul_le_mul (by linarith) t2 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          have t4 := hS.up
          calc _ ≤ 2 * ((q : ℝ) + N) * (A₁ * κ ^ 2 + (1 + D) * (A₂ * κ ^ 2)) := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by rw [hX]; ring
  have E3 : ∑ s ∈ nds c, Ds c.S s.1 s.2 * lab q p f (s.1 + s.2 - 1) (J + s.1 - s.2) ^ 2 ≤ (ε * κ ^ 2) ^ 2 := by
    refine (err_weight hc hP f hY1).trans ?_
    rw [← hκd]
    have t1 : 4 * (1 + 2 * Y) * A₁ / R ≤ ε ^ 2 := by rw [hR]; exact frac_le hε (by positivity)
    have t2 : 16 * X / Y ≤ ε ^ 2 := by rw [hY]; exact frac_le hε (by positivity)
    calc _ ≤ 2 * (1 + 2 * Y) * κ ^ 2 * (A₁ * κ ^ 2 / R) + 4 / Y * (2 * X * κ ^ 4) := by gcongr
      _ = (4 * (1 + 2 * Y) * A₁ / R + 16 * X / Y) / 2 * κ ^ 4 := by ring
      _ ≤ (ε ^ 2 + ε ^ 2) / 2 * κ ^ 4 := by gcongr
      _ = _ := by ring
  have T1 : |∑ s ∈ nds c, w s.1 s.2 * lab q p f (s.1 + s.2 - 1) (J + s.1 - s.2)| ≤ √(massD c w) * (ε * κ ^ 2) := by
    refine (cs_weight (nds c) (fun s => w s.1 s.2) (fun s => lab q p f (s.1 + s.2 - 1) (J + s.1 - s.2))
      (fun s => Ds c.S s.1 s.2) fun s => Ds_pos _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_sqrt E3).trans (Real.sqrt_sq (by positivity)).le
  -- the force
  have T2 : |∑ s ∈ cls c, lab q p φ (s.1 + s.2) (J + s.1 - s.2) * czZ c w s.1 s.2| ≤ √B * √(forceD c w) := by
    refine (cs_weight (cls c) (fun s => lab q p φ (s.1 + s.2) (J + s.1 - s.2)) (fun s => czZ c w s.1 s.2)
      (fun s => Do c.S s.1 s.2) fun s => Do_pos _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [hB]; exact phi_weight hc hP hG hκd hκ hS hS' (by linarith) hA20 a0 (by rw [hA2]; exact a2.trans s3) a3 a4
  have T3 : √(forceD c w) ≤ G * κ ^ 2 * et c w := by
    have e : √(forceD c w) = c.b * et c w := by
      unfold et; rw [mul_div_cancel₀]; rw [hbeq]; exact hbr.ne'
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.sqrt_nonneg _) (by rw [hbeq]; exact hbr.le))
    rw [hbeq]; exact hS.up
  rw [dec]
  refine (abs_add_le _ _).trans ((add_le_add T1 (T2.trans (mul_le_mul_of_nonneg_left T3 (Real.sqrt_nonneg _)))).trans ?_)
  exact le_of_eq (by ring)

end SquareRootGrowth.Diam
