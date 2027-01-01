/-
The transform, part 2: vectors with a two-sided chain `A (u j + u (j + 1)) = u j` (for `A = (1 + Ω²)⁻¹` this says `u (j + 1) = Ω² u j`) and with geometric bounds are dense in a closed
invariant subspace on which `A` and `1 - A` are injective.
-/
import WaveTransform.TransformCalc

namespace WaveTransform.Calc

open Polynomial Filter Topology Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} {N : Submodule ℝ H}

theorem dense_range (hA : Unit01 A) (hN : IsClosed (N : Set H)) (hi : ∀ x ∈ N, A x ∈ N) (h0 : ∀ x ∈ N, A x = 0 → x = 0) (h1 : ∀ x ∈ N, A x = x → x = 0)
    {h : H} (hh : h ∈ N) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ N, ‖h - (A x - A (A x))‖ < ε := by
  let C : H →ₗ[ℝ] H := (A - A * A : H →L[ℝ] H).toLinearMap
  have hC : ∀ x, C x = A x - A (A x) := fun x => rfl
  set K := (N.map C).topologicalClosure with hK
  have hKN : K ≤ N := by
    refine Submodule.topologicalClosure_minimal _ ?_ hN
    rintro _ ⟨x, hx, rfl⟩
    rw [hC]
    exact N.sub_mem (hi _ hx) (hi _ (hi _ hx))
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set w := h - K.starProjection h with hw
  have hwN : w ∈ N := N.sub_mem hh (hKN (K.starProjection_apply_mem h))
  have hwK : ∀ y ∈ K, inner ℝ y w = 0 := fun y hy => (K.sub_starProjection_mem_orthogonal h) y hy
  have e : C w = 0 := by
    refine ext_inner_left ℝ fun y => ?_
    have hs : ∀ x y, inner ℝ (C x) y = inner ℝ x (C y) := fun x y => by
      rw [hC, hC, inner_sub_left, inner_sub_right, hA.symm, hA.symm, hA.symm]
    rw [inner_zero_right, ← hs]
    have a : inner ℝ (C w) (C w) = 0 := by
      have b : C w ∈ N := by rw [hC]; exact N.sub_mem (hi _ hwN) (hi _ (hi _ hwN))
      rw [← hs]
      exact hwK _ (Submodule.le_topologicalClosure _ ⟨_, b, rfl⟩)
    rw [inner_self_eq_zero] at a
    rw [hs, a, inner_zero_right]
  have e1 : A w = 0 := h1 _ (hi _ hwN) (by rw [hC] at e; exact (sub_eq_zero.1 e).symm)
  have e2 : h = K.starProjection h := sub_eq_zero.1 (h0 _ hwN e1)
  have hm : h ∈ K := e2 ▸ K.starProjection_apply_mem h
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (show h ∈ closure ((N.map C : Submodule ℝ H) : Set H) from hm) ε hε
  exact ⟨x, hx, by rwa [dist_eq_norm, hC] at hy⟩

/-- The cutoff `ψ = max (x (1 - x) - c) 0` times `((1 - x) / x) ^ j`. -/
noncomputable def cut (c : ℝ) (j : ℤ) (x : ℝ) : ℝ := (max (1 - x) c / max x c) ^ j * max (x * (1 - x) - c) 0

theorem cut_cont {c : ℝ} (hc : 0 < c) (j : ℤ) : Continuous (cut c j) := by
  have p : ∀ x, 0 < max x c := fun x => hc.trans_le (le_max_right _ _)
  unfold cut
  refine Continuous.mul (Continuous.zpow₀ ?_ j fun x => .inl (div_pos (p _) (p _)).ne') (by fun_prop)
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (p x).ne'

theorem cut_eq {c : ℝ} (hc : 0 < c) (j : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x * (cut c j x + cut c (j + 1) x) = cut c j x := by
  unfold cut
  rcases le_or_gt (x * (1 - x) - c) 0 with h | h
  · rw [max_eq_right h]; ring
  · have h1 : c < x := by nlinarith [hx.1, hx.2]
    have h2 : c < 1 - x := by nlinarith [hx.1, hx.2]
    have h3 : 0 < x := hc.trans h1
    have h4 : 0 < 1 - x := hc.trans h2
    rw [max_eq_left h1.le, max_eq_left h2.le, zpow_add_one₀ (div_pos h4 h3).ne']
    field_simp
    ring

theorem cut_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (j : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |cut c j x| ≤ (1 / c) ^ j.natAbs := by
  unfold cut
  have p : ∀ x, 0 < max x c := fun x => hc.trans_le (le_max_right _ _)
  have q : ∀ x ≤ (1 : ℝ), max x c ≤ 1 := fun x hx => max_le hx hc1
  have h1 : |max (x * (1 - x) - c) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [hx.1, hx.2]) zero_le_one
  have r : ∀ x y : ℝ, x ≤ 1 → max x c / max y c ≤ 1 / c := fun x y hx => div_le_div₀ zero_le_one (q x hx) hc (le_max_right _ _)
  have h2 : |(max (1 - x) c / max x c) ^ j| ≤ (1 / c) ^ j.natAbs := by
    rw [abs_of_pos (zpow_pos (div_pos (p _) (p _)) _)]
    rcases Int.natAbs_eq j with h | h
    · rw [h, zpow_natCast, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (div_pos (p _) (p _)).le (r _ _ (by linarith [hx.1])) _
    · rw [h, zpow_neg, ← inv_zpow, inv_div, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (div_pos (p _) (p _)).le (r _ _ hx.2) _
  rw [abs_mul]
  calc _ ≤ (1 / c) ^ j.natAbs * 1 := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem exists_chain (hA : Unit01 A) (hN : IsClosed (N : Set H)) (hi : ∀ x ∈ N, A x ∈ N) (h0 : ∀ x ∈ N, A x = 0 → x = 0) (h1 : ∀ x ∈ N, A x = x → x = 0)
    {h : H} (hh : h ∈ N) {ε : ℝ} (hε : 0 < ε) : ∃ u : ℤ → H, (∀ j, u j ∈ N) ∧ (∀ j, A (u j + u (j + 1)) = u j) ∧
      (∃ D b : ℝ, 0 ≤ D ∧ 1 ≤ b ∧ ∀ j, ‖u j‖ ≤ D * b ^ j.natAbs) ∧ ‖h - u 0‖ < ε := by
  obtain ⟨x, hx, hd⟩ := dense_range hA hN hi h0 h1 hh (half_pos hε)
  obtain ⟨c, hc, hc1, hcx⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * ‖x‖ < ε / 2 := by
    refine ⟨min 1 (ε / (4 * (‖x‖ + 1))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε / (4 * (‖x‖ + 1)) * ‖x‖ := by gcongr; exact min_le_right _ _
      _ = ε / 4 * (‖x‖ / (‖x‖ + 1)) := by field_simp
      _ ≤ ε / 4 * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ < ε / 2 := by linarith
  choose u hu using fun j => Rel.exists hA x (cut_cont hc j).continuousOn
  refine ⟨u, fun j => (hu j).mem hN hi hx, fun j => ?_, ⟨‖x‖, 1 / c, norm_nonneg _, (one_le_div hc).2 hc1, fun j => ?_⟩, ?_⟩
  · exact ((hu j).add (hu (j + 1))).mulX.unique hA (hu j) fun y hy => cut_eq hc j hy
  · have z : Rel A x (fun _ => 0) 0 := by simpa using Rel.poly (A := A) (h := x) (0 : ℝ[X])
    have := (hu j).dist hA z (M := (1 / c) ^ j.natAbs) fun y hy => by simpa using cut_le hc hc1 j hy
    rw [sub_zero] at this
    linarith
  · have z : Rel A x (fun y => (X - X * X : ℝ[X]).eval y) (A x - A (A x)) := by
      have := Rel.poly (A := A) (h := x) (X - X * X)
      simpa using this
    have := z.dist hA (hu 0) (M := c) fun y hy => by
      simp only [eval_sub, eval_mul, eval_X, cut, zpow_zero, one_mul]
      rcases le_or_gt (y * (1 - y) - c) 0 with h | h
      · rw [max_eq_right h, sub_zero, abs_le]
        constructor <;> nlinarith [hy.1, hy.2]
      · rw [max_eq_left h.le, abs_le]
        constructor <;> nlinarith [hy.1, hy.2]
    calc _ = ‖(h - (A x - A (A x))) + ((A x - A (A x)) - u 0)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

end WaveTransform.Calc
