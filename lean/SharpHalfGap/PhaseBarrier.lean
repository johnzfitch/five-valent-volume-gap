/-
"The Sharp Five-Valent Gap at Common Spin One Half", Sections A.2 and A.3: a sign test for the shooting
recurrence and the barrier for the angle inside one cell.

The angle `θ` of the paper is replaced by a barrier: `Y_i / Z_{i+1} ≤ tan b_i + ω D_i`, where `b` is an
explicit function that satisfies the differential inequality of `θ`. This is the same estimate, without
the first exit time and with only rational operations on `Y`, `Z`.
-/
import SharpHalfGap.PhaseShoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace SharpHalfGap

open Finset

/-- **The sign test in the form of a barrier.** If `T` satisfies the Riccati inequality at the
frequency `w`, then `Z_M` has no zero in `(0, w]`. -/
lemma pos_of_barrier {ρ μ T : ℕ → ℝ} {M : ℕ} {w : ℝ} (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i)
    (h0 : 0 ≤ T 0) (h : ∀ i < M, 0 < T (i + 1) ∧
      T i + w * ρ i ≤ T (i + 1) * (1 - w * μ i * (T i + w * ρ i)))
    {v : ℝ} (hv : 0 < v) (hvw : v ≤ w) : 0 < sZ ρ μ v M := by
  have key : ∀ i ≤ M, 0 < sZ ρ μ v i ∧ 0 ≤ sY ρ μ v i ∧ sY ρ μ v i ≤ T i * sZ ρ μ v i := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t1, t2⟩ := h i (by omega)
      have r := hρ i (by omega)
      have m := hμ i (by omega)
      have hw : 0 < w := hv.trans_le hvw
      have hT : 0 ≤ T i := nonneg_of_mul_nonneg_left (h2.trans h3) h1
      have hS : 0 < T i + w * ρ i := by positivity
      have hY : sY ρ μ v (i + 1) ≤ (T i + w * ρ i) * sZ ρ μ v i := by
        rw [sY_succ]
        have : v * ρ i * sZ ρ μ v i ≤ w * ρ i * sZ ρ μ v i := by gcongr
        linarith
      have hY0 : 0 < sY ρ μ v (i + 1) := by rw [sY_succ]; positivity
      have hpos : 0 < 1 - w * μ i * (T i + w * ρ i) := (mul_pos_iff_of_pos_left t1).1 (hS.trans_le t2)
      have hZ : (1 - w * μ i * (T i + w * ρ i)) * sZ ρ μ v i ≤ sZ ρ μ v (i + 1) := by
        rw [sZ_succ]
        have : v * μ i * sY ρ μ v (i + 1) ≤ w * μ i * ((T i + w * ρ i) * sZ ρ μ v i) := by gcongr
        linarith
      refine ⟨(mul_pos hpos h1).trans_le hZ, hY0.le, hY.trans ?_⟩
      calc (T i + w * ρ i) * sZ ρ μ v i
          ≤ T (i + 1) * (1 - w * μ i * (T i + w * ρ i)) * sZ ρ μ v i := by gcongr
        _ = T (i + 1) * ((1 - w * μ i * (T i + w * ρ i)) * sZ ρ μ v i) := by ring
        _ ≤ _ := by gcongr
  exact (key M le_rfl).1

/-- The increment `∫ [2xA + A² + 2AB + 2EA + c B (y + E)]` over one cell of length `m` that ends at `v`,
with the distance `y` from its end to the right end. -/
noncomputable def cellInc (E c v m B y : ℝ) : ℝ :=
  (v + E) * m ^ 2 - m ^ 3 / 3 + B * m ^ 2 + c * B * ((y + E) * m + m ^ 2 / 2)

/-- The inequality `θ' ≤ b'` at one point, with `S = sin θ`, `C = cos θ`, `a = A`. -/
lemma cell_pointwise {w a B p q K S C : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hK0 : 0 ≤ K) (hK : B * q ≤ K) (hsc : S ^ 2 + C ^ 2 = 1) (hS0 : 0 ≤ S) (hS1 : S ≤ w * p)
    (hC : 0 < C) (hC1 : C ≤ w * q) :
    w * ((S + w * (B + a) * C) / C) ^ 2 ≤ 1 / C ^ 2 *
      (w + w ^ 3 * (2 * a * p + a ^ 2 + 2 * a * B + (2 + w ^ 2 * K) * B * q)) - w := by
  have hSle : S ≤ 1 := by nlinarith
  have hCle : C ≤ 1 := by nlinarith
  have g1 : S * C ≤ w * p := (mul_le_of_le_one_right hS0 hCle).trans hS1
  have g2 : S * C ≤ w * q := (mul_le_of_le_one_left hC.le hSle).trans hC1
  have g3 : C ^ 2 ≤ 1 := by nlinarith
  have g4 : B ^ 2 * C ^ 2 ≤ w ^ 2 * K * (B * q) := by
    have h1 : B * C ≤ w * (B * q) := by
      calc B * C ≤ B * (w * q) := mul_le_mul_of_nonneg_left hC1 hB
        _ = _ := by ring
    calc B ^ 2 * C ^ 2 = (B * C) ^ 2 := by ring
      _ ≤ (w * (B * q)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = w ^ 2 * (B * q) * (B * q) := by ring
      _ ≤ w ^ 2 * K * (B * q) := by gcongr
  have e1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2 * a * w ^ 2 by positivity)
  have e2 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 2 * B * w ^ 2 by positivity)
  have e3 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ w ^ 3 * (a ^ 2 + 2 * a * B) by positivity)
  have e4 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ w ^ 3 by positivity)
  have hC2 : 0 < C ^ 2 := by positivity
  have e5 : w * ((S + w * (B + a) * C) / C) ^ 2 + w =
      (w * (S + w * (B + a) * C) ^ 2 + w * C ^ 2) / C ^ 2 := by field_simp
  rw [le_sub_iff_add_le, e5, one_div_mul_eq_div, div_le_div_iff_of_pos_right hC2]
  have e6 : w * (S + w * (B + a) * C) ^ 2 + w * C ^ 2 = w * (S ^ 2 + C ^ 2) +
      2 * a * w ^ 2 * (S * C) + 2 * B * w ^ 2 * (S * C) + w ^ 3 * (a ^ 2 + 2 * a * B) * C ^ 2 +
        w ^ 3 * (B ^ 2 * C ^ 2) := by ring
  rw [e6, hsc]
  linarith

/-- **The differential inequality on one cell.** -/
lemma cell_barrier {w m B E x y K b : ℝ} (hw : 0 < w) (hm : 0 ≤ m) (hB : 0 < B) (hE : 0 ≤ E)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : B * (y + m + E) ≤ K)
    (hL : w * (x + m + y + E) = Real.pi / 2) (hb : w * x ≤ b)
    (hb1 : b + w * m + w ^ 3 * cellInc E (2 + w ^ 2 * K) (x + m) m B y ≤ w * (x + m + E))
    (hb2 : b + w * m + w ^ 3 * cellInc E (2 + w ^ 2 * K) (x + m) m B y < Real.pi / 2) :
    0 < Real.tan (b + w * m + w ^ 3 * cellInc E (2 + w ^ 2 * K) (x + m) m B y) + w * B ∧
    Real.tan b + w * (B + m) ≤
      (Real.tan (b + w * m + w ^ 3 * cellInc E (2 + w ^ 2 * K) (x + m) m B y) + w * B) *
        (1 - w * m * (Real.tan b + w * (B + m))) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set c := 2 + w ^ 2 * K with hc
  have hc0 : 0 < c := by positivity
  -- the barrier inside the cell and its derivative
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s => 2 * (m - s) * (x + s + E) + (m - s) ^ 2 +
    2 * (m - s) * B + c * B * (y + m - s + E) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => b + w * s + w ^ 3 * ((x + m + E) * (m ^ 2 - (m - s) ^ 2) -
    (m ^ 3 - (m - s) ^ 3) / 3 + B * (m ^ 2 - (m - s) ^ 2) +
      c * B * ((y + E) * s + (m ^ 2 - (m - s) ^ 2) / 2)) := ⟨_, rfl⟩
  have hf0 : f 0 = b := by rw [hf]; ring
  have hfm : f m = b + w * m + w ^ 3 * cellInc E c (x + m) m B y := by
    rw [hf]; unfold cellInc; ring
  have hfd : ∀ s, HasDerivAt f (w + w ^ 3 * G s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => m - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub m
    have h2 := (h1.pow 2).const_sub (m ^ 2)
    have h3 := (h1.pow 3).const_sub (m ^ 3)
    have h4 := (hasDerivAt_id s).const_mul (y + E)
    have h5 := (((h2.const_mul (x + m + E)).sub (h3.div_const 3)).add (h2.const_mul B)).add
      ((h4.add (h2.div_const 2)).const_mul (c * B))
    have h6 := (((hasDerivAt_id s).const_mul w).const_add b).add (h5.const_mul (w ^ 3))
    rw [hf, hG]
    refine h6.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hGpos : ∀ s ∈ Set.Icc 0 m, 0 ≤ G s := fun s hs => by
    have h1 := hs.1
    have h2 : 0 ≤ m - s := sub_nonneg.2 hs.2
    have h3 : 0 ≤ y + m - s + E := by linarith
    rw [hG]; positivity
  -- `f - w s` increases, so `w (x + s) ≤ f s ≤ w (x + s + E)`
  have hmono : MonotoneOn (fun s => f s - w * s) (Set.Icc 0 m) := by
    have hd : ∀ s, HasDerivAt (fun s => f s - w * s) (w ^ 3 * G s) s := fun s =>
      ((hfd s).sub ((hasDerivAt_id s).const_mul w)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]
    exact mul_nonneg (by positivity) (hGpos s (interior_subset hs))
  have hlo : ∀ s ∈ Set.Icc 0 m, w * (x + s) ≤ f s := fun s hs => by
    have := hmono (Set.left_mem_Icc.2 hm) hs hs.1
    dsimp only at this; rw [hf0] at this; linarith
  have hup : ∀ s ∈ Set.Icc 0 m, f s ≤ w * (x + s + E) := fun s hs => by
    have := hmono hs (Set.right_mem_Icc.2 hm) hs.2
    dsimp only at this; rw [hfm] at this; linarith
  have hlt : ∀ s ∈ Set.Icc 0 m, f s < Real.pi / 2 := fun s hs => by
    have := hmono hs (Set.right_mem_Icc.2 hm) hs.2
    dsimp only at this; rw [hfm] at this
    have : w * s ≤ w * m := mul_le_mul_of_nonneg_left hs.2 hw.le
    linarith
  have h0le : ∀ s ∈ Set.Icc 0 m, 0 ≤ f s := fun s hs =>
    le_trans (by have := hs.1; positivity) (hlo s hs)
  have hpi := Real.pi_pos
  have hcos : ∀ s ∈ Set.Icc 0 m, 0 < Real.cos (f s) := fun s hs =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h0le s hs], hlt s hs⟩
  -- the reciprocal
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, β = fun s => Real.tan (f s) + w * (B + m - s) := ⟨_, rfl⟩
  have hβpos : ∀ s ∈ Set.Icc 0 m, 0 < β s := fun s hs => by
    have h1 := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (h0le s hs) (hlt s hs).le
    have h2 : 0 < w * (B + m - s) := mul_pos hw (by linarith [hs.2])
    rw [hβ]; dsimp only; linarith
  have hβd : ∀ s ∈ Set.Icc 0 m, HasDerivAt β (1 / Real.cos (f s) ^ 2 * (w + w ^ 3 * G s) - w) s :=
    fun s hs => by
      have h1 := (Real.hasDerivAt_tan (hcos s hs).ne').comp s (hfd s)
      have h2 := ((hasDerivAt_id s).const_sub (B + m)).const_mul w
      rw [hβ]
      exact (h1.add h2).congr_deriv (by ring)
  have hineq : ∀ s ∈ Set.Icc 0 m, w * β s ^ 2 ≤ 1 / Real.cos (f s) ^ 2 * (w + w ^ 3 * G s) - w := by
    intro s hs
    have hC := hcos s hs
    have hA : 0 ≤ m - s := sub_nonneg.2 hs.2
    obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (f s) := ⟨_, rfl⟩
    obtain ⟨C, hCd⟩ : ∃ C, C = Real.cos (f s) := ⟨_, rfl⟩
    have hsc : S ^ 2 + C ^ 2 = 1 := by rw [hS, hCd]; exact Real.sin_sq_add_cos_sq _
    have hS0 : 0 ≤ S := by
      rw [hS]; exact Real.sin_nonneg_of_nonneg_of_le_pi (h0le s hs) (by linarith [hlt s hs])
    have hS1 : S ≤ w * (x + s + E) := by
      rw [hS]; exact (Real.sin_le (h0le s hs)).trans (hup s hs)
    have hC1 : C ≤ w * (y + m - s + E) := by
      rw [hCd, ← Real.sin_pi_div_two_sub]
      refine (Real.sin_le (by linarith [hlt s hs])).trans ?_
      have := hlo s hs
      rw [← hL]; linarith
    have htan : β s = (S + w * (B + (m - s)) * C) / C := by
      have : C ≠ 0 := by rw [hCd]; exact hC.ne'
      rw [hβ]; dsimp only; rw [Real.tan_eq_sin_div_cos, ← hS, ← hCd]; field_simp; ring
    have hq : 0 ≤ y + m - s + E := by linarith
    have hKs : B * (y + m - s + E) ≤ K := by
      refine le_trans ?_ hK
      exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hB.le
    rw [← hCd] at hC ⊢
    rw [htan, hG]
    exact cell_pointwise hw hA hB.le hq hK0 hKs hsc hS0 hS1 hC hC1
  have hanti : AntitoneOn (fun s => (β s)⁻¹ + w * s) (Set.Icc 0 m) := by
    have hd : ∀ s ∈ Set.Icc 0 m, HasDerivAt (fun s => (β s)⁻¹ + w * s)
        (-(1 / Real.cos (f s) ^ 2 * (w + w ^ 3 * G s) - w) / β s ^ 2 + w) s := fun s hs =>
      (((hβd s hs).inv (hβpos s hs).ne').add ((hasDerivAt_id s).const_mul w)).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    have h1 := hineq s hs'
    have h2 := pow_pos (hβpos s hs') 2
    rw [neg_div, neg_add_nonpos_iff, le_div_iff₀ h2]
    exact h1
  have h1 := hanti (Set.left_mem_Icc.2 hm) (Set.right_mem_Icc.2 hm) hm
  have p0 := hβpos 0 (Set.left_mem_Icc.2 hm)
  have p1 := hβpos m (Set.right_mem_Icc.2 hm)
  have e0 : β 0 = Real.tan b + w * (B + m) := by rw [hβ]; dsimp only; rw [hf0, sub_zero]
  have e1 : β m = Real.tan (b + w * m + w ^ 3 * cellInc E c (x + m) m B y) + w * B := by
    rw [hβ]; dsimp only; rw [hfm]; ring
  rw [← e0, ← e1]
  refine ⟨p1, ?_⟩
  dsimp only at h1
  rw [mul_zero, add_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos p0 p1).le
  have e2 : β 0 * β m * ((β m)⁻¹ + w * m) = β 0 + β 0 * β m * (w * m) := by field_simp
  have e3 : β 0 * β m * (β 0)⁻¹ = β m := by field_simp
  rw [e2, e3] at h2
  linarith

end SharpHalfGap
