/-
Half of the potential of the half-step family minus its model `W₀ = s t / (s² + t²)²` is bounded on bounded strips.
-/
import HalfStrip.LocalUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace HalfStrip.Corner

open MeasureTheory Set

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := fun y => by
    have := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    exact this.congr_deriv (by simp only [id]; ring)
  have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    have hy : 0 < y := by simpa using hy
    exact mul_nonneg hy.le (Real.sinh_nonneg_iff.2 hy.le)
  have := hm self_mem_Ici hx hx
  simp at this
  linarith

theorem cosh_sub_one (x : ℝ) : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h
  linarith

/-- Bounds of the hyperbolic functions on `[0, S]` with `L = cosh S`. -/
theorem sinh_bounds {S x : ℝ} (h0 : 0 ≤ x) (hS : x ≤ S) :
    x ≤ Real.sinh x ∧ Real.sinh x ≤ Real.cosh S * x ∧ Real.sinh x - x ≤ Real.cosh S ^ 2 * x ^ 3 ∧
      x ^ 2 ≤ 2 * (Real.cosh x - 1) ∧ 2 * (Real.cosh x - 1) - x ^ 2 ≤ Real.cosh S ^ 3 * x ^ 4 := by
  have hS0 : 0 ≤ S := h0.trans hS
  have hc : ∀ y, 0 ≤ y → y ≤ S → Real.cosh y ≤ Real.cosh S := fun y h1 h2 => by
    rw [Real.cosh_le_cosh, abs_of_nonneg h1, abs_of_nonneg hS0]; exact h2
  have hL : 1 ≤ Real.cosh S := Real.one_le_cosh S
  have a1 : ∀ y, 0 ≤ y → y ≤ S → y ≤ Real.sinh y ∧ Real.sinh y ≤ Real.cosh S * y := fun y h1 h2 =>
    ⟨Real.self_le_sinh_iff.2 h1, (sinh_le_mul_cosh h1).trans (by nlinarith [hc y h1 h2])⟩
  have a2 : ∀ y, 0 ≤ y → y ≤ S → Real.sinh y - y ≤ Real.cosh S ^ 2 * y ^ 3 := fun y h1 h2 => by
    have b1 := a1 (y / 2) (by linarith) (by linarith)
    have b2 := cosh_sub_one y
    have b3 : Real.sinh (y / 2) ^ 2 ≤ (Real.cosh S * (y / 2)) ^ 2 := by
      have : 0 ≤ y / 2 := by linarith
      exact pow_le_pow_left₀ (this.trans b1.1) b1.2 2
    calc Real.sinh y - y ≤ y * (2 * Real.sinh (y / 2) ^ 2) := by rw [← b2]; linarith [sinh_le_mul_cosh h1]
      _ ≤ y * (2 * (Real.cosh S * (y / 2)) ^ 2) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ Real.cosh S ^ 2 * y ^ 3 := by positivity
        nlinarith
  have b1 := a1 (x / 2) (by linarith) (by linarith)
  have b2 := a2 (x / 2) (by linarith) (by linarith)
  have hx2 : 0 ≤ x / 2 := by linarith
  refine ⟨(a1 x h0 hS).1, (a1 x h0 hS).2, a2 x h0 hS, ?_, ?_⟩
  · rw [cosh_sub_one]; nlinarith
  · rw [cosh_sub_one]
    calc 2 * (2 * Real.sinh (x / 2) ^ 2) - x ^ 2 = 4 * ((Real.sinh (x / 2) - x / 2) * (Real.sinh (x / 2) + x / 2)) := by ring
      _ ≤ 4 * ((Real.cosh S ^ 2 * (x / 2) ^ 3) * (Real.cosh S * (x / 2) + Real.cosh S * (x / 2))) := by
        have : x / 2 ≤ Real.cosh S * (x / 2) := b1.1.trans b1.2
        gcongr
        exact b1.2
      _ ≤ _ := by
        have : 0 ≤ Real.cosh S ^ 3 * x ^ 4 := by positivity
        nlinarith

theorem sin_bounds {t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ Real.pi) :
    0 ≤ Real.sin t ∧ Real.sin t ≤ t ∧ t - Real.sin t ≤ t ^ 3 ∧ 4 / Real.pi ^ 2 * t ^ 2 ≤ 2 * (1 - Real.cos t) ∧
      2 * (1 - Real.cos t) ≤ t ^ 2 ∧ t ^ 2 - 2 * (1 - Real.cos t) ≤ t ^ 4 := by
  have hpi := Real.pi_pos
  have h2 : 0 ≤ t / 2 := by linarith
  have e : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2); have := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith
  have a1 := Real.sin_le h2
  have a2 := Real.sin_ge_sub_cube h2
  have a3 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith)
  have a4 : 2 / Real.pi * (t / 2) ≤ Real.sin (t / 2) := Real.mul_le_sin h2 (by linarith)
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 hT, Real.sin_le h0, ?_, ?_, ?_, ?_⟩
  · have := Real.sin_ge_sub_cube h0; have : 0 ≤ t ^ 3 := by positivity
    linarith
  · rw [e]
    have : (2 / Real.pi * (t / 2)) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by gcongr
    have e2 : (2 / Real.pi * (t / 2)) ^ 2 = 4 / Real.pi ^ 2 * t ^ 2 / 4 := by ring
    linarith
  · rw [e]; nlinarith
  · rw [e]
    calc t ^ 2 - 2 * (2 * Real.sin (t / 2) ^ 2) = 4 * ((t / 2 - Real.sin (t / 2)) * (t / 2 + Real.sin (t / 2))) := by ring
      _ ≤ 4 * (((t / 2) ^ 3 / 6) * (t / 2 + t / 2)) := by gcongr; linarith
      _ ≤ _ := by
        have : 0 ≤ t ^ 4 := by positivity
        nlinarith

/-- The algebra of the comparison. -/
theorem singular_bound {s t A B Q a b k P : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k)
    (hP : s ^ 2 + t ^ 2 ≤ P) (hA : s ≤ A) (hA' : A - s ≤ a * s ^ 3) (hB : 0 ≤ B) (hB' : B ≤ t) (hB2 : t - B ≤ t ^ 3)
    (hQ : k * (s ^ 2 + t ^ 2) ≤ Q) (hQ' : |Q - (s ^ 2 + t ^ 2)| ≤ b * (s ^ 2 + t ^ 2) ^ 2) :
    |A * B / Q ^ 2 - s * t / (s ^ 2 + t ^ 2) ^ 2| ≤ ((a + 1) + b * (2 + b * P)) / k ^ 2 := by
  set R := s ^ 2 + t ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hst : s * t ≤ R := by nlinarith [sq_nonneg (s - t)]
  have hst0 : 0 < s * t := mul_pos hs ht
  have h1 : |A * B - s * t| ≤ (a + 1) * (s * t) * R := by
    have e : A * B - s * t = (A - s) * B - s * (t - B) := by ring
    have c1 : 0 ≤ (A - s) * B := mul_nonneg (by linarith) hB
    have c2 : 0 ≤ s * (t - B) := mul_nonneg hs.le (by linarith)
    have c3 : (A - s) * B ≤ a * s ^ 3 * t := mul_le_mul hA' hB' hB (by positivity)
    have c4 : s * (t - B) ≤ s * t ^ 3 := by gcongr
    have c5 : (a + 1) * (s * t) * R = a * s ^ 3 * t + s * t ^ 3 + (a * (s * t) * t ^ 2 + (s * t) * s ^ 2) := by rw [hR]; ring
    have c6 : 0 ≤ a * (s * t) * t ^ 2 + (s * t) * s ^ 2 := by positivity
    have c7 : 0 ≤ a * s ^ 3 * t := by positivity
    have c8 : 0 ≤ s * t ^ 3 := by positivity
    rw [e, abs_le]; constructor <;> linarith
  have h2 : |R ^ 2 - Q ^ 2| ≤ b * (2 + b * P) * R ^ 3 := by
    have c1 : Q ≤ R + b * R ^ 2 := by linarith [(abs_le.1 hQ').2]
    have c2 : b * R ^ 2 ≤ b * P * R := by nlinarith [mul_nonneg hb hR0.le]
    rw [show R ^ 2 - Q ^ 2 = -((Q - R) * (Q + R)) by ring, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < Q + R)]
    calc |Q - R| * (Q + R) ≤ (b * R ^ 2) * ((2 + b * P) * R) := by gcongr; linarith
      _ = _ := by ring
  rw [show A * B / Q ^ 2 - s * t / R ^ 2 = ((A * B - s * t) * R ^ 2 + s * t * (R ^ 2 - Q ^ 2)) / (Q ^ 2 * R ^ 2) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < Q ^ 2 * R ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
  have hP0 : 0 ≤ P := hR0.le.trans hP
  have h3 : |(A * B - s * t) * R ^ 2 + s * t * (R ^ 2 - Q ^ 2)| ≤ ((a + 1) + b * (2 + b * P)) * R ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hst0, abs_of_pos (by positivity : 0 < R ^ 2)]
    calc _ ≤ (a + 1) * (s * t) * R * R ^ 2 + s * t * (b * (2 + b * P) * R ^ 3) := by gcongr
      _ = ((a + 1) + b * (2 + b * P)) * R ^ 3 * (s * t) := by ring
      _ ≤ ((a + 1) + b * (2 + b * P)) * R ^ 3 * R := by gcongr
      _ = _ := by ring
  have h4 : (k * R) ^ 2 ≤ Q ^ 2 := by gcongr
  calc _ ≤ ((a + 1) + b * (2 + b * P)) * R ^ 4 * k ^ 2 := by gcongr
    _ = ((a + 1) + b * (2 + b * P)) * ((k * R) ^ 2 * R ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- On a bounded strip half of the potential differs from its model at the corner by a bounded function. -/
theorem potential_half_bound (lam c S : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ box S Real.pi, |potential 0 (1 / 2) lam c p / 2 - cw p| ≤ C := by
  set L := Real.cosh S
  have hL : 1 ≤ L := Real.one_le_cosh S
  have hpi := Real.pi_pos
  refine ⟨L * |S| * (|lam| * c ^ 2 + c ^ 4 * L) + ((L ^ 2 + 1) + (L ^ 3 + 1) * (2 + (L ^ 3 + 1) * (S ^ 2 + Real.pi ^ 2))) / (4 / Real.pi ^ 2 ⊓ 1) ^ 2,
    by positivity, fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  obtain ⟨a1, a2, a3, a4, a5⟩ := sinh_bounds h1.le h2
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sin_bounds h3.le h4
  set s := p.1 with hs'
  set t := p.2 with ht'
  have hk : 0 < 4 / Real.pi ^ 2 ⊓ 1 := lt_min (by positivity) one_pos
  have hb := singular_bound (A := Real.sinh s) (B := Real.sin t) (Q := 2 * (Real.cosh s - Real.cos t)) (a := L ^ 2) (b := L ^ 3 + 1)
    (P := S ^ 2 + Real.pi ^ 2) h1 h3 (by positivity) (by positivity) hk (by gcongr) a1 a3 b1 b2 b3 ?_ ?_
  · have hS0 : 0 < S := h1.trans_le h2
    have e : potential 0 (1 / 2) lam c p / 2 - cw p = Real.sinh s * Real.sin t / 4 * (lam * c ^ 2 + c ^ 4 * (Real.cosh s * Real.cos t)) +
        (Real.sinh s * Real.sin t / (2 * (Real.cosh s - Real.cos t)) ^ 2 - s * t / (s ^ 2 + t ^ 2) ^ 2) := by
      simp only [potential, cw, ← hs', ← ht']
      generalize Real.cosh s - Real.cos t = d
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ hb)
    have c1 : Real.cosh s ≤ L := by rw [Real.cosh_le_cosh, abs_of_pos h1, abs_of_pos hS0]; exact h2
    have c2 : |Real.sinh s * Real.sin t / 4| ≤ L * |S| := by
      have d1 : Real.sinh s * Real.sin t ≤ L * S * 1 :=
        mul_le_mul (a2.trans (by gcongr)) (Real.sin_le_one t) b1 (by positivity)
      have d2 : 0 ≤ Real.sinh s * Real.sin t := mul_nonneg (h1.le.trans a1) b1
      rw [abs_of_nonneg (by positivity), abs_of_pos hS0]; linarith
    have c3 : |lam * c ^ 2 + c ^ 4 * (Real.cosh s * Real.cos t)| ≤ |lam| * c ^ 2 + c ^ 4 * L := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (by positivity : 0 ≤ c ^ 4), abs_of_pos (Real.cosh_pos s)]
      have := Real.abs_cos_le_one t
      have := Real.cosh_pos s
      gcongr
      nlinarith
    rw [abs_mul]; gcongr
  · have d1 := mul_le_mul_of_nonneg_right (min_le_left (4 / Real.pi ^ 2) 1) (sq_nonneg t)
    have d2 := mul_le_mul_of_nonneg_right (min_le_right (4 / Real.pi ^ 2) 1) (sq_nonneg s)
    linarith
  · have d1 : 0 ≤ L ^ 3 * s ^ 4 := by positivity
    have d2 : (L ^ 3 + 1) * (s ^ 2 + t ^ 2) ^ 2 = L ^ 3 * s ^ 4 + t ^ 4 + (s ^ 4 + L ^ 3 * t ^ 4 + 2 * (L ^ 3 + 1) * s ^ 2 * t ^ 2) := by ring
    have d3 : 0 ≤ s ^ 4 + L ^ 3 * t ^ 4 + 2 * (L ^ 3 + 1) * s ^ 2 * t ^ 2 := by positivity
    have d4 : 0 ≤ t ^ 4 := by positivity
    rw [d2, abs_le]; constructor <;> linarith

end HalfStrip.Corner
