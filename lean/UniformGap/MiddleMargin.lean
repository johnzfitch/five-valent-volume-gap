/-
"A Uniform Volume Gap at Equal Weights", Section 7.2: the function `F` of Lemma 7.3 (the quadratic, with an addition that restores
the margin near the endpoint) and the estimate (36) for its weight.
-/
import UniformGap.MiddleQuad
import UniformGap.MiddleTrans

namespace UniformGap

/-- `y` clamped to `[0, 1]`. -/
noncomputable def clamp (y : ℝ) : ℝ := max 0 (min 1 y)

lemma clamp_nonneg (y : ℝ) : 0 ≤ clamp y := le_max_left _ _
lemma clamp_le_one (y : ℝ) : clamp y ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma clamp_of_le {y : ℝ} (h : y ≤ 0) : clamp y = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma clamp_of_ge {y : ℝ} (h : 1 ≤ y) : clamp y = 1 := by
  unfold clamp; rw [min_eq_left h]; exact max_eq_right zero_le_one
lemma clamp_mono {y y' : ℝ} (h : y ≤ y') : clamp y ≤ clamp y' :=
  max_le_max le_rfl (min_le_min le_rfl h)
lemma clamp_diff {y y' : ℝ} (h : y ≤ y') : clamp y' - clamp y ≤ y' - y := by
  unfold clamp
  rcases max_cases 0 (min 1 y') with h1 | h1 <;> rcases max_cases 0 (min 1 y) with h2 | h2 <;>
    rcases min_cases 1 y' with h3 | h3 <;> rcases min_cases 1 y with h4 | h4 <;> linarith

/-- The addition of Lemma 7.3, before its factor `10⁻⁶`: `φ(t/A) (t - R)`. -/
noncomputable def midPhi (A R t : ℝ) : ℝ := clamp ((t / A - 151 / 100) / (28 / 100)) * (t - R)

/-- The function `F` of Lemma 7.3, extended by zero outside `[0, 2A]`. -/
noncomputable def midF (A c t : ℝ) : ℝ :=
  open Classical in
  if 0 ≤ t ∧ t ≤ 2 * A then
    t - 2 * c / (A + c) ^ 2 * t ^ 2 + (if 100 ≤ A ∧ A - c ≤ A / 20 then 1 / 10 ^ 6 * midPhi A (A + c) t else 0)
  else 0

namespace MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma a_eq : a = 2 * c / (A + c) ^ 2 := by
  have h1 := H.ha; rw [H.hR] at h1
  have : 0 < A + c := by linarith [H.A2, H.c0]
  rw [eq_div_iff (by positivity)]; exact h1

/-- The value of `F` at `t ∈ [0, 2A]`, in the variables of the site. -/
lemma midF_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * A) (add : 100 ≤ A ∧ e ≤ A / 20) :
    midF A c t = t - a * t ^ 2 + 1 / 10 ^ 6 * midPhi A R t := by
  have h2 := H.he
  unfold midF
  rw [ite_eq_left ⟨h0, h1⟩, ite_eq_left (by rw [← h2]; exact add), ← H.a_eq, H.hR]
lemma midF_eq' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * A) (add : ¬(100 ≤ A ∧ e ≤ A / 20)) :
    midF A c t = t - a * t ^ 2 := by
  have h2 := H.he
  unfold midF
  rw [ite_eq_left ⟨h0, h1⟩, ite_eq_right (by rw [← h2]; exact add), ← H.a_eq, add_zero]

/-- The change of `2W` by the addition of Lemma 7.3, divided by `10⁻⁶`. -/
lemma margin_change (hA : 100 ≤ A) (he : e ≤ A / 20) :
    (1 / 100 ≤ ds ∧ (midPhi A R (r + 1) - midPhi A R (r - 1)) / 2 * D +
      (midPhi A R (r + 1) + midPhi A R (r - 1)) / 2 * (X - σ * Y) = 0) ∨
    4 / 5 * M - 10 ^ 5 * E ≤ (midPhi A R (r + 1) - midPhi A R (r - 1)) / 2 * D +
      (midPhi A R (r + 1) + midPhi A R (r - 1)) / 2 * (X - σ * Y) ∨
    (M / 5 ≤ E ∧ -(10 ^ 5 * E) ≤ (midPhi A R (r + 1) - midPhi A R (r - 1)) / 2 * D +
      (midPhi A R (r + 1) + midPhi A R (r - 1)) / 2 * (X - σ * Y)) := by
  have hA0 : 0 < A := by linarith
  have hE0 : 0 ≤ E := by obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts; linarith
  have hRr := H.Rr
  rcases le_total r (3 / 2 * A) with h1 | h1
  · left
    have hz : ∀ t, t ≤ r + 1 → midPhi A R t = 0 := by
      intro t ht
      unfold midPhi; rw [clamp_of_le, zero_mul]
      have : t / A ≤ 151 / 100 := by rw [div_le_iff₀ hA0]; linarith
      linarith
    rw [hz _ le_rfl, hz _ (by linarith)]
    refine ⟨?_, by ring⟩
    have := H.ds_ge; have := H.Ar
    by_contra h5; push Not at h5
    linarith [mul_lt_mul_of_pos_right h5 hA0]
  right
  rcases le_total r (9 / 5 * A) with h2 | h2
  · right
    have h3 := H.transition hA he h1 h2
    refine ⟨h3.2, ?_⟩
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := H.tail hA he h1
    obtain ⟨u1, -⟩ := H.trans_facts hA he h1 h2
    have hd := H.del0
    unfold midPhi
    set y := ((r - 1) / A - 151 / 100) / (28 / 100) with hy
    have hy' : ((r + 1) / A - 151 / 100) / (28 / 100) = y + 50 / 7 / A := by rw [hy]; field_simp; ring
    rw [hy']
    have h4 := clamp_nonneg y; have h5 := clamp_le_one y
    have h6 := clamp_nonneg (y + 50 / 7 / A); have h7 := clamp_le_one (y + 50 / 7 / A)
    have hA7 : 0 < 50 / 7 / A := by positivity
    have h8 := clamp_mono (by linarith : y ≤ y + 50 / 7 / A)
    have h9 := clamp_diff (by linarith : y ≤ y + 50 / 7 / A)
    set k := clamp y
    set k' := clamp (y + 50 / 7 / A)
    have hr1 : r + 1 - R = -(del + et - 1) := by linarith
    have hr2 : r - 1 - R = -(del + et + 1) := by linarith
    rw [hr1, hr2]
    have hDr : del + et ≤ A / 2 := by linarith [H.R2A]
    have hg : (k' - k) * (del + et) ≤ 25 / 7 := by
      have : (k' - k) * (del + et) ≤ (50 / 7 / A) * (A / 2) := by
        apply mul_le_mul <;> linarith
      have h10 : 50 / 7 / A * (A / 2) = 25 / 7 := by field_simp; norm_num
      linarith
    have hg0 : 0 ≤ (k' - k) * (del + et) := mul_nonneg (by linarith) (by linarith)
    have hf1 : |(k' * -(del + et - 1) - k * -(del + et + 1)) / 2| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hf2 : |(k' * -(del + et - 1) + k * -(del + et + 1)) / 2| ≤ del + et := by
      have h10 : k' * (del + et - 1) ≤ 1 * (del + et - 1) := by gcongr; linarith
      have h11 : k * (del + et + 1) ≤ 1 * (del + et + 1) := by gcongr; linarith
      have h12 : 0 ≤ k' * (del + et - 1) := mul_nonneg h6 (by linarith)
      have h13 : 0 ≤ k * (del + et + 1) := mul_nonneg h4 (by linarith)
      rw [abs_le]; constructor <;> linarith
    set u := (k' * -(del + et - 1) - k * -(del + et + 1)) / 2
    set v := (k' * -(del + et - 1) + k * -(del + et + 1)) / 2
    have h10 : |u * D| ≤ 3 * |D| := by rw [abs_mul]; gcongr
    have h11 : |v * (X - σ * Y)| ≤ (del + et) * |X - σ * Y| := by rw [abs_mul]; gcongr
    have h10 := (abs_le.1 h10).1; have h11 := (abs_le.1 h11).1
    linarith [h3.1]
  · left
    have h3 := H.endpoint hA he h2
    have ho : ∀ t, r - 1 ≤ t → midPhi A R t = t - R := by
      intro t ht
      unfold midPhi; rw [clamp_of_ge, one_mul]
      have : 179 / 100 ≤ t / A := by rw [le_div_iff₀ hA0]; linarith
      linarith
    rw [ho _ le_rfl, ho _ (by linarith)]
    have h4 : (r + 1 - R - (r - 1 - R)) / 2 * D + (r + 1 - R + (r - 1 - R)) / 2 * (X - σ * Y) =
        D - (del + et) * (X - σ * Y) := by rw [← hRr]; ring
    rw [h4]; linarith

/-- **Lemma 7.3**, equation (36). -/
theorem margin :
    14 / 100 * E + 8 / 10 ^ 7 * M ≤ (1 + (midF A c (r + 1) - midF A c (r - 1)) / 2) * D +
      ((midF A c (r + 1) + midF A c (r - 1)) / 2 + s) * X +
        σ * (s - (midF A c (r + 1) + midF A c (r - 1)) / 2) * Y := by
  have h1 := H.r1; have h2 := H.Ar; have h3 := H.s1; have h4 := H.del0; have hA := H.A2
  have hq := H.quadratic
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  have hM := H.M8
  by_cases add : 100 ≤ A ∧ e ≤ A / 20
  · rw [H.midF_eq (by linarith) (by linarith) add, H.midF_eq (by linarith) (by linarith) add]
    have h5 := H.margin_change add.1 add.2
    set u := midPhi A R (r + 1)
    set v := midPhi A R (r - 1)
    have h6 : (1 + (r + 1 - a * (r + 1) ^ 2 + 1 / 10 ^ 6 * u - (r - 1 - a * (r - 1) ^ 2 + 1 / 10 ^ 6 * v)) / 2) * D +
        ((r + 1 - a * (r + 1) ^ 2 + 1 / 10 ^ 6 * u + (r - 1 - a * (r - 1) ^ 2 + 1 / 10 ^ 6 * v)) / 2 + s) * X +
        σ * (s - (r + 1 - a * (r + 1) ^ 2 + 1 / 10 ^ 6 * u + (r - 1 - a * (r - 1) ^ 2 + 1 / 10 ^ 6 * v)) / 2) * Y =
        ((1 + (1 - 2 * a * r)) * D + (r - a * (r ^ 2 + 1) + s) * X + σ * (s - (r - a * (r ^ 2 + 1))) * Y) +
        1 / 10 ^ 6 * ((u - v) / 2 * D + (u + v) / 2 * (X - σ * Y)) := by ring
    rw [h6]
    rcases h5 with ⟨h5, h7⟩ | h5 | ⟨h5, h7⟩
    · have : 1 / 100 * M ≤ ds * M := by gcongr
      rw [h7]; linarith
    · linarith
    · linarith
  · rw [H.midF_eq' (by linarith) (by linarith) add, H.midF_eq' (by linarith) (by linarith) add]
    have h6 : (1 + (r + 1 - a * (r + 1) ^ 2 - (r - 1 - a * (r - 1) ^ 2)) / 2) * D +
        ((r + 1 - a * (r + 1) ^ 2 + (r - 1 - a * (r - 1) ^ 2)) / 2 + s) * X +
        σ * (s - (r + 1 - a * (r + 1) ^ 2 + (r - 1 - a * (r - 1) ^ 2)) / 2) * Y =
        ((1 + (1 - 2 * a * r)) * D + (r - a * (r ^ 2 + 1) + s) * X + σ * (s - (r - a * (r ^ 2 + 1))) * Y) := by ring
    rw [h6]
    have h7 : 1 / 1000 ≤ ds := by
      have h8 := H.ds_ge; have h9 := H.g_ge; have h10 := H.ds_eq; have h11 := H.a0
      by_contra h12; push Not at h12
      have h13 := mul_lt_mul_of_pos_right h12 (by linarith : 0 < A)
      have h14 : 100 ≤ A := by linarith
      have h15 : A / 20 < e := by by_contra h16; exact add ⟨h14, not_lt.1 h16⟩
      have h16 : (A / 20) ^ 2 ≤ e ^ 2 := by gcongr
      have h17 : 1 / 1600 * A ^ 2 ≤ (1 - 2 * A * a) * A ^ 2 := by linarith
      have h18 := le_of_mul_le_mul_right h17 (by positivity)
      have : 0 ≤ a * (2 * del + s) := by positivity
      linarith
    have : 1 / 1000 * M ≤ ds * M := by gcongr
    linarith

end MidSite

end UniformGap
