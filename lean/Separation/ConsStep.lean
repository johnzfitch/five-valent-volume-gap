/-
The forward half of "Completeness of Separation": step functions with the values `(2 / K) g_k(X_p, Y_p)` converge in `L²` to `√(sinh s sin t) g(cosh s, cos t)`.
-/
import Separation.ConsGrid
import HalfStrip.OperatorCells
import HalfStrip.Sampling

namespace Separation.Cons

open Finset VolumeGap HalfStrip HalfStrip.Sampling HalfStrip.Op UniformGap Filter Topology MeasureTheory
open SquareRootGrowth.Trial (iy iy_lt)

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- The sites. -/
abbrev gr (S : ℕ) (o : Fin 4 → ℕ) : Finset (ℤ × ℤ) := gridSite S (o 0) (o 1) (o 2) (o 3)

lemma cX_sit (S : ℕ) (ε i l : ℕ) : cX S (sit S ε i l) = 1 + (2 * i + ε + 1 / 2) / kk S := by
  have hK := kk_pos S
  unfold cX sit; push_cast; rw [kk_two S]; field_simp; ring

lemma cY_sit (S : ℕ) (ε i l : ℕ) : cY S (sit S ε i l) = 1 - (2 * l + ε + 1 / 2) / kk S := by
  have hK := kk_pos S
  unfold cY sit; push_cast; rw [kk_two S]; field_simp; ring

/-- The area of a cell from below, far from the ends. -/
lemma area_bd {S i l : ℕ} (hl : l < mm S) (hK : 1 ≤ kk S) {X : ℝ} (hX : 1 + (2 * i : ℝ) / kk S ≤ X) : (2 / kk S / √(ar S i l)) ^ 2 ≤ 8 * (X + 2) := by
  have hK0 := kk_pos S
  have hA := ar_pos i hl
  have h1 := ar_ge (i := i) hl
  obtain ⟨m1, m2⟩ := kk_le S
  have h2 : (2 * i : ℝ) / kk S ≤ X - 1 := by linarith
  rw [div_le_iff₀ hK0] at h2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl' : (l : ℝ) + 1 ≤ mm S := by exact_mod_cast hl
  have hX1 : 1 ≤ X := by
    have : 0 ≤ (2 * i : ℝ) / kk S := by positivity
    linarith
  have h3 : ((i : ℝ) + 1) * (kk S + i + 1) * ((l + 1) * (mm S - l)) ≤ (2 * (X + 2) * kk S ^ 2) ^ 2 := by
    calc _ ≤ ((X + 2) * kk S) * ((X + 2) * kk S) * ((2 * kk S) * (2 * kk S)) := by
          have e1 : (i : ℝ) + 1 ≤ (X + 2) * kk S := by nlinarith
          have e2 : kk S + i + 1 ≤ (X + 2) * kk S := by nlinarith
          have e3 : (l : ℝ) + 1 ≤ 2 * kk S := by linarith
          have e4 : (mm S : ℝ) - l ≤ 2 * kk S := by linarith
          have e5 : 0 ≤ (mm S : ℝ) - l := by linarith
          gcongr
      _ = _ := by ring
  have h4 : 1 ≤ ar S i l * (2 * (X + 2) * kk S ^ 2) := by
    by_contra hlt
    push Not at hlt
    have h5 : 0 ≤ ar S i l * (2 * (X + 2) * kk S ^ 2) := by positivity
    have h6 : (ar S i l * (2 * (X + 2) * kk S ^ 2)) ^ 2 < 1 := by nlinarith
    have h7 := h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg (ar S i l)))
    rw [← mul_pow] at h7
    linarith
  rw [div_pow, div_pow, Real.sq_sqrt hA.le, div_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Convergence of step functions.** -/
theorem step_lim (hc : 0 < c) (h : Grids m dn lam c S o) {ε : ℕ} (hε : ε ≤ 1) {η : ℕ → ℤ × ℤ → ℝ} {g : ℕ → ℝ × ℝ → ℝ} {g₀ : ℝ × ℝ → ℝ} {B X : ℝ}
    (hη : ∀ᶠ k in atTop, ∀ p ∈ gr (S k) (o k), isSource (S k) p = decide (ε = 1) → η k p = 2 / kk (S k) * g k (cX (S k) p, cY (S k) p))
    (hA : ∀ (x y : ℕ → ℝ) (x₀ y₀ : ℝ), 1 < x₀ → |y₀| < 1 → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → Tendsto (fun k => g k (x k, y k)) atTop (𝓝 (g₀ (x₀, y₀))))
    (hB : ∀ᶠ k in atTop, ∀ z, |g k z| ≤ B ∧ (g k z ≠ 0 → z.1 ≤ X))
    {q : H} (hq : q =ᵐ[volume.restrict strip] fun x => √(Real.sinh x.1 * Real.sin x.2) * g₀ (Real.cosh x.1, Real.cos x.2)) :
    Tendsto (fun k => stepCls (S k) (gr (S k) (o k)) (decide (ε = 1)) (η k)) atTop (𝓝 q) := by
  have hs := sq_of_grids hc h
  have hS : Tendsto S atTop atTop := hs.hS
  have h23 : ∀ k, (o k 0 + o k 1) % 2 = 0 := hs.par23
  have hK := kk_tendsto hS
  refine tendsto_L2 (fun k => stepFun_memLp _ _ _) q (X := X + 2) (B := √(8 * (X + 2)) * B) ?_ ?_
  · filter_upwards [hη, hB, hK.eventually_ge_atTop 1] with k h1 h2 h3
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (h2 (0, 0)).1
    filter_upwards [offMesh_ae, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with x hx hxs
    have hr0 : (0 : ℝ) ≤ if x.1 ≤ X + 2 then √(8 * (X + 2)) * B else 0 := by split_ifs <;> positivity
    rw [stepFun_eq (h23 k) hε _ hxs (hx _)]
    split_ifs with h4 h5
    · have h5' := h5
      rw [h1 _ h4 (sit_index hε).2.2, cX_sit, cY_sit]
      by_cases h6 : g k (1 + (2 * (jx (kk (S k)) x.1) + ε + 1 / 2) / kk (S k), 1 - (2 * (iy (mm (S k)) x.2) + ε + 1 / 2) / kk (S k)) = 0
      · rw [h6]; simp; positivity
      have h7 := (h2 _).2 h6
      have hK0 := kk_pos (S k)
      dsimp only at h7
      rw [mul_div_right_comm, abs_mul]
      refine mul_le_mul (Real.abs_le_sqrt (area_bd (iy_lt (mm_pos _) hxs.2.1 hxs.2.2) h3 (le_trans ?_ h7))) (h2 _).1 (abs_nonneg _) (Real.sqrt_nonneg _)
      gcongr
      have : (0 : ℝ) ≤ ε := Nat.cast_nonneg ε
      linarith
    · rw [h1 _ h4 (sit_index hε).2.2, cX_sit, cY_sit]
      by_contra hne
      have h6 : g k (1 + (2 * (jx (kk (S k)) x.1) + ε + 1 / 2) / kk (S k), 1 - (2 * (iy (mm (S k)) x.2) + ε + 1 / 2) / kk (S k)) ≠ 0 := fun h0 => hne (by rw [h0]; simp)
      have h7 := (h2 _).2 h6
      have hK0 := kk_pos (S k)
      dsimp only at h7
      have h8 := (jx_mem hK0 (Set.mem_Ioi.1 hxs.1)).2
      have h9 : Real.cosh x.1 < 1 + 2 * ((jx (kk (S k)) x.1 + 1 : ℕ) : ℝ) / kk (S k) := by
        rw [← cosh_rs hK0, Real.cosh_lt_cosh, abs_of_pos hxs.1, abs_of_nonneg (rs_nonneg hK0 _)]; exact h8
      have h10 : x.1 < Real.cosh x.1 := (Real.self_le_sinh_iff.2 (le_of_lt hxs.1)).trans_lt (Real.sinh_lt_cosh _)
      have h11 : 1 + 2 * ((jx (kk (S k)) x.1 + 1 : ℕ) : ℝ) / kk (S k) ≤ 1 + (2 * (jx (kk (S k)) x.1) + ε + 1 / 2) / kk (S k) + 2 := by
        have h12 : 2 * ((jx (kk (S k)) x.1 + 1 : ℕ) : ℝ) / kk (S k) = (2 * (jx (kk (S k)) x.1)) / kk (S k) + 2 / kk (S k) := by push_cast; ring
        have h13 : 2 / kk (S k) ≤ 2 := div_le_self (by norm_num) h3
        have h14 : (2 * (jx (kk (S k)) x.1 : ℝ)) / kk (S k) ≤ (2 * (jx (kk (S k)) x.1) + ε + 1 / 2) / kk (S k) := by
          gcongr
          have : (0 : ℝ) ≤ ε := Nat.cast_nonneg ε
          linarith
        rw [h12]; linarith
      linarith [not_le.1 h5]
    · rw [abs_zero]; positivity
    · rw [abs_zero]
  · filter_upwards [offMesh_ae, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo), hq] with x hx hxs hqx
    have h0 : 0 < x.1 := hxs.1
    have h1 : 0 < x.2 := hxs.2.1
    have h2 : x.2 < Real.pi := hxs.2.2
    have hsh := Real.sinh_pos_iff.2 h0
    have hsn := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [hqx]
    have l1 : Tendsto (fun k => 1 + (2 * (jx (kk (S k)) x.1 : ℝ) + ε + 1 / 2) / kk (S k)) atTop (𝓝 (Real.cosh x.1)) := by
      refine ((((jx_ratio hK h0).const_mul 2).add (rinv_zero hK (ε + 1 / 2))).const_add 1 |>.congr fun k => ?_).trans (le_of_eq (by ring_nf))
      ring
    have l2 : Tendsto (fun k => 1 - (2 * (iy (mm (S k)) x.2 : ℝ) + ε + 1 / 2) / kk (S k)) atTop (𝓝 (Real.cos x.2)) := by
      refine ((((iy_kk hS h1 h2).const_mul 2).add (rinv_zero hK (ε + 1 / 2))).const_sub 1 |>.congr fun k => ?_).trans (le_of_eq (by ring_nf))
      ring
    have hct : |Real.cos x.2| < 1 := by
      rw [abs_lt]
      constructor
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi h1.le le_rfl h2; rwa [Real.cos_pi] at this
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2.le h1; rwa [Real.cos_zero] at this
    have l3 := hA _ _ _ _ (Real.one_lt_cosh.2 h0.ne') hct l1 l2
    have l4 := (((ar_limit hS h0 h1 h2).sqrt).inv₀ (by positivity)).const_mul 2 |>.mul l3
    refine (l4.congr' ?_).trans (le_of_eq ?_)
    · filter_upwards [hη, sit_ev hs h0 h1 h2 hε] with k h3 h4
      have h5 : sit (S k) ε (jx (kk (S k)) x.1) (iy (mm (S k)) x.2) ∈ gridSite (S k) (o k 0) (o k 1) (o k 2) (o k 3) := h4
      have hK0 := kk_pos (S k)
      rw [stepFun_eq (h23 k) hε _ hxs (hx _), ite_eq_left h5, h3 _ h5 (sit_index hε).2.2, cX_sit, cY_sit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0.le, mul_inv]
      ring
    · congr 2
      rw [show (4 : ℝ) / (Real.sinh x.1 * Real.sin x.2) = 2 ^ 2 / (Real.sinh x.1 * Real.sin x.2) by norm_num, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), inv_div]
      ring

end Separation.Cons
