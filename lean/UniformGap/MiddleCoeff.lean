/-
"A Uniform Volume Gap at Equal Weights", Section 7.3: the additional multiplier of Lemma 7.4 and the coefficient bound
`b_i ≤ 5 min(x, T_i)`.
-/
import UniformGap.MiddleMargin

namespace UniformGap

/-- The addition `10⁻⁶ f(t)`, `f(t) = (t/h) φ₁(t/A)`, of Lemma 7.4; it is absent for `h > A/100`. -/
noncomputable def midAdd (A h t : ℝ) : ℝ :=
  open Classical in if h ≤ A / 100 then 1 / 10 ^ 6 * (t / h * clamp (2 - 2 * (t / A))) else 0

/-- `F ≥ 0` on `[0, ∞)`. -/
lemma midF_nonneg {A c t : ℝ} (hA : 0 < A) (hc : 0 ≤ c) (hcA : c ≤ A) (h0 : 0 ≤ t) : 0 ≤ midF A c t := by
  unfold midF
  split_ifs with h1 h2
  · obtain ⟨-, h1⟩ := h1
    obtain ⟨hA1, he⟩ := h2
    set a := 2 * c / (A + c) ^ 2 with ha
    have hR : 0 < A + c := by linarith
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a * (A + c) ^ 2 = 2 * c := by rw [ha]; field_simp
    have ha2 : a * (2 * A) ≤ 1 := by
      rw [ha, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [sq_nonneg (A - c)]
    have hF : (1 - a * (2 * A)) * t + a * t * (2 * A - t) = t - a * t ^ 2 := by ring
    have hF0 : 0 ≤ (1 - a * (2 * A)) * t := mul_nonneg (by linarith) h0
    have hF1 : 0 ≤ a * t * (2 * A - t) := mul_nonneg (by positivity) (by linarith)
    unfold midPhi
    rcases le_total (t / A) (151 / 100) with h3 | h3
    · rw [clamp_of_le (by linarith)]; linarith
    · rw [le_div_iff₀ hA] at h3
      set k := clamp ((t / A - 151 / 100) / (28 / 100))
      have hk0 : 0 ≤ k := clamp_nonneg _
      have hk1 : k ≤ 1 := clamp_le_one _
      have h4 : -(k * (t - (A + c))) ≤ 2 * A - t := by
        have h5 : k * ((A + c) - t) ≤ k * (2 * A - t) := by gcongr; linarith
        have h6 : k * (2 * A - t) ≤ 1 * (2 * A - t) := mul_le_mul_of_nonneg_right hk1 (by linarith)
        linarith
      have h7 : 47 / 100 ≤ a * A := by
        have h8 : a * (A + c) ^ 2 ≤ a * (2 * A) ^ 2 := by gcongr; linarith
        have h9 : 47 / 100 * A ≤ a * A * A := by linarith
        exact le_of_mul_le_mul_right h9 hA
      have h8 : 1 / 2 ≤ a * t := by
        have : a * (151 / 100 * A) ≤ a * t := by gcongr
        linarith
      have h9 : 1 / 2 * (2 * A - t) ≤ a * t * (2 * A - t) := mul_le_mul_of_nonneg_right h8 (by linarith)
      linarith
  · obtain ⟨-, h1⟩ := h1
    have hR : 0 < A + c := by linarith
    set a := 2 * c / (A + c) ^ 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have ha2 : a * (2 * A) ≤ 1 := by
      rw [ha, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [sq_nonneg (A - c)]
    have hF : (1 - a * (2 * A)) * t + a * t * (2 * A - t) = t - a * t ^ 2 := by ring
    have hF0 : 0 ≤ (1 - a * (2 * A)) * t := mul_nonneg (by linarith) h0
    have hF1 : 0 ≤ a * t * (2 * A - t) := mul_nonneg (by positivity) (by linarith)
    linarith
  · exact le_rfl

lemma midF_zero (A c : ℝ) : midF A c 0 = 0 := by
  unfold midF
  split_ifs with h1 h2
  · unfold midPhi; rw [clamp_of_le (by norm_num)]; norm_num
  · norm_num
  · rfl

lemma midAdd_nonneg {A h t : ℝ} (hh : 0 < h) (h0 : 0 ≤ t) : 0 ≤ midAdd A h t := by
  unfold midAdd; have := clamp_nonneg (2 - 2 * (t / A)); split_ifs <;> positivity

lemma midAdd_zero (A h : ℝ) : midAdd A h 0 = 0 := by unfold midAdd; norm_num

namespace MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma T1 : 1 ≤ T := by linarith [H.hT, H.e0, H.s1, H.del0]

/-- The size of `F` next to `r`. -/
lemma midF_le {t : ℝ} (h0 : 0 ≤ t) (h1 : r - 1 ≤ t) (h2 : t ≤ r + 1) :
    midF A c t ≤ (1 + 1 / 10 ^ 6) * t ∧ midF A c t ≤ 2 * e + 2 * del + s + 1 + 1 / 10 ^ 6 * e := by
  have hA0 : 0 < A := by linarith [H.A2]
  have hAr := H.Ar; have hs := H.s1; have hd := H.del0; have he := H.e0; have ha := H.a0
  have h3 : t ≤ 2 * A := by linarith
  have h4 : t - a * t ^ 2 ≤ t := by have : 0 ≤ a * t ^ 2 := by positivity
                                    linarith
  have h5 : t - a * t ^ 2 ≤ 2 * e + 2 * del + s + 1 := by
    have h6 : (1 - 2 * A * a) * t + a * t * (2 * A - t) = t - a * t ^ 2 := by ring
    have h7 : (1 - 2 * A * a) * t ≤ 2 * e := by
      have h8 : (1 - 2 * A * a) * (2 * A) ≤ 2 * e := by
        have h9 := H.g_eq; have h10 : A ^ 2 ≤ R ^ 2 := by have := H.RA; gcongr
        have h11 := mul_le_mul_of_nonneg_left h10 H.g0
        have h12 : e ^ 2 ≤ e * A := by have := mul_le_mul_of_nonneg_left H.eA he; linarith
        have h13 : (1 - 2 * A * a) * (2 * A) * A ≤ 2 * e * A := by linarith
        exact le_of_mul_le_mul_right h13 hA0
      have := mul_le_mul_of_nonneg_left h3 H.g0; linarith
    have h8 : a * t * (2 * A - t) ≤ 1 * (2 * A - t) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : a * t ≤ a * (2 * A) := by gcongr
      linarith [H.aA]
    linarith
  by_cases add : 100 ≤ A ∧ e ≤ A / 20
  · rw [H.midF_eq h0 h3 add]
    have h6 : midPhi A R t ≤ max 0 (t - R) := by
      unfold midPhi
      set k := clamp ((t / A - 151 / 100) / (28 / 100))
      have hk0 : 0 ≤ k := clamp_nonneg _
      have hk1 : k ≤ 1 := clamp_le_one _
      rcases le_total 0 (t - R) with h7 | h7
      · exact le_max_of_le_right (by have := mul_le_mul_of_nonneg_right hk1 h7; linarith)
      · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hk0 h7)
    have h7 : max 0 (t - R) ≤ t := max_le h0 (by linarith [H.RA])
    have h8 : max 0 (t - R) ≤ e := max_le he (by linarith [H.hR, H.he])
    constructor <;> linarith
  · rw [H.midF_eq' h0 h3 add]
    have : 0 ≤ 1 / 10 ^ 6 * e := by positivity
    constructor <;> linarith

/-- The size of the addition of Lemma 7.4 next to `x + w - h`. -/
lemma midAdd_le {t : ℝ} (h0 : 0 ≤ t) (h1 : x + w - h - 1 ≤ t) (h2 : t ≤ x + w - h + 1) :
    midAdd A h t ≤ 1 / 10 ^ 6 * (x + w - h + 1) ∧ midAdd A h t ≤ 1 / 10 ^ 6 * (3 * T) := by
  have hA0 : 0 < A := by linarith [H.A2]
  have hh := H.h1; have hT := H.T1
  have hxw := H.hxw
  unfold midAdd
  split_ifs with h3
  swap
  · constructor
    · have : 0 ≤ x + w - h + 1 := by linarith
      positivity
    · positivity
  have hk0 := clamp_nonneg (2 - 2 * (t / A))
  have hk1 := clamp_le_one (2 - 2 * (t / A))
  have h4 : t / h ≤ t := div_le_self h0 hh
  have h5 : t / h * clamp (2 - 2 * (t / A)) ≤ t * 1 := by gcongr
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  · linarith
  · rcases le_total t A with h6 | h6
    · have h7 : 49 / 100 * A ≤ del := by linarith [H.hdel]
      linarith [H.hT, H.e0, H.s1]
    · have : clamp (2 - 2 * (t / A)) = 0 := by
        apply clamp_of_le
        have : 1 ≤ t / A := by rw [le_div_iff₀ hA0]; linarith
        linarith
      rw [this]; linarith

/-- **The coefficient bound** of Lemma 7.4, for one of the four outputs. -/
theorem coeff {v t s' : ℝ} (hv0 : 0 ≤ v) (hv : r - 1 ≤ v) (hv' : v ≤ r + 1) (ht0 : 0 ≤ t) (ht : x + w - h - 1 ≤ t)
    (ht' : t ≤ x + w - h + 1) (hs' : s' ≤ s + 1) :
    midF A c v + s' + midAdd A h t ≤ 5 * min x T := by
  obtain ⟨f1, f2⟩ := H.midF_le hv0 hv hv'
  obtain ⟨g1, g2⟩ := H.midAdd_le ht0 ht ht'
  have hT := H.T1; have h1 := H.hT; have h2 := H.rs; have hx := H.x2; have h3 := H.s1; have h4 := H.r1; have h5 := H.del0
  have h6 : x + w - h ≤ 2 * x := by
    rcases H.hσ with h' | h'
    · have := H.hr; rw [h'] at this; linarith
    · have := H.hs; rw [h'] at this; linarith
  have he := H.e0
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5)]
  refine le_min ?_ ?_ <;> linarith

end MidSite

end UniformGap
