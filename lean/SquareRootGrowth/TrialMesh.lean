/-
"Square-root growth on the half-step family", Section 3: the mesh `cosh s_i = 1 + 2 i / K`, `cos t_l = 1 - 2 l / K`
(the indices of the paper moved by one), its widths, and sums over its cells as integrals.
-/
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace SquareRootGrowth.Trial

open MeasureTheory Set Filter Topology

/-- The radial mesh. -/
noncomputable def ms (K i : ℕ) : ℝ := Real.arcosh (1 + 2 * i / K)
/-- The angular mesh. -/
noncomputable def mt (K l : ℕ) : ℝ := Real.arccos (1 - 2 * l / K)
/-- The radial index of a point. -/
noncomputable def ix (K : ℕ) (s : ℝ) : ℕ := ⌊(K : ℝ) * (Real.cosh s - 1) / 2⌋₊
/-- The angular index of a point. -/
noncomputable def iy (K : ℕ) (t : ℝ) : ℕ := ⌊(K : ℝ) * (1 - Real.cos t) / 2⌋₊

lemma ms_zero (K : ℕ) : ms K 0 = 0 := by simp [ms]
lemma mt_zero (K : ℕ) : mt K 0 = 0 := by simp [mt]

lemma ms_arg (K i : ℕ) : (1 : ℝ) ≤ 1 + 2 * i / K := by
  have : (0 : ℝ) ≤ 2 * i / K := by positivity
  linarith

lemma cosh_ms (K i : ℕ) : Real.cosh (ms K i) = 1 + 2 * i / K := Real.cosh_arcosh (ms_arg K i)
lemma ms_nonneg (K i : ℕ) : 0 ≤ ms K i := Real.arcosh_nonneg (ms_arg K i)

section
variable {K : ℕ} (hK : 1 ≤ K)
include hK

lemma cos_mt {l : ℕ} (hl : l ≤ K) : Real.cos (mt K l) = 1 - 2 * l / K := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (l : ℝ) ≤ K := by exact_mod_cast hl
  have h3 : (l : ℝ) / K ≤ 1 := (div_le_one h1).2 h2
  have h4 : (0 : ℝ) ≤ l / K := by positivity
  refine Real.cos_arccos ?_ ?_ <;> rw [mul_div_assoc] <;> linarith

omit hK in
lemma cosh_step (K i : ℕ) : Real.cosh (ms K (i + 1)) - Real.cosh (ms K i) = 2 / K := by
  rw [cosh_ms, cosh_ms]; push_cast; ring

lemma cos_step {l : ℕ} (hl : l < K) : Real.cos (mt K l) - Real.cos (mt K (l + 1)) = 2 / K := by
  rw [cos_mt hK hl.le, cos_mt hK hl]; push_cast; ring

lemma ms_lt (i : ℕ) : ms K i < ms K (i + 1) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := cosh_step K i
  have : 0 < 2 / (K : ℝ) := by positivity
  rw [← abs_of_nonneg (ms_nonneg K i), ← abs_of_nonneg (ms_nonneg K (i + 1)), ← Real.cosh_lt_cosh]
  linarith

omit hK in
lemma mt_mem (K l : ℕ) : 0 ≤ mt K l ∧ mt K l ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma mt_lt {l : ℕ} (hl : l < K) : mt K l < mt K (l + 1) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := cos_step hK hl
  have : 0 < 2 / (K : ℝ) := by positivity
  by_contra hc
  push Not at hc
  have := Real.cos_le_cos_of_nonneg_of_le_pi (mt_mem K (l + 1)).1 (mt_mem K l).2 hc
  linarith

lemma ix_iff {s : ℝ} (hs : 0 < s) (i : ℕ) : ix K s = i ↔ s ∈ Ico (ms K i) (ms K (i + 1)) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : 0 ≤ (K : ℝ) * (Real.cosh s - 1) / 2 := by
    have := Real.one_le_cosh s
    have : 0 ≤ Real.cosh s - 1 := by linarith
    positivity
  unfold ix
  rw [Nat.floor_eq_iff h2, mem_Ico]
  have e1 : ms K i ≤ s ↔ (i : ℝ) ≤ K * (Real.cosh s - 1) / 2 := by
    rw [← abs_of_nonneg (ms_nonneg K i), ← abs_of_pos hs, ← Real.cosh_le_cosh, abs_of_pos hs, cosh_ms]
    constructor <;> intro h
    · have : 2 * (i : ℝ) / K ≤ Real.cosh s - 1 := by linarith
      rw [div_le_iff₀ h1] at this; linarith
    · have : 2 * (i : ℝ) / K ≤ Real.cosh s - 1 := by rw [div_le_iff₀ h1]; linarith
      linarith
  have e2 : s < ms K (i + 1) ↔ K * (Real.cosh s - 1) / 2 < (i : ℝ) + 1 := by
    rw [← abs_of_nonneg (ms_nonneg K (i + 1)), ← abs_of_pos hs, ← Real.cosh_lt_cosh, abs_of_pos hs, cosh_ms]
    push_cast
    constructor <;> intro h
    · have : Real.cosh s - 1 < 2 * ((i : ℝ) + 1) / K := by linarith
      rw [lt_div_iff₀ h1] at this; linarith
    · have : Real.cosh s - 1 < 2 * ((i : ℝ) + 1) / K := by rw [lt_div_iff₀ h1]; linarith
      linarith
  rw [e1, e2]

lemma ix_mem {s : ℝ} (hs : 0 < s) : ms K (ix K s) ≤ s ∧ s < ms K (ix K s + 1) := (ix_iff hK hs _).1 rfl

lemma iy_lt {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : iy K t < K := by
  have hK1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : -1 < Real.cos t := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
  have h3 := Real.cos_le_one t
  unfold iy
  rw [Nat.floor_lt (by have : 0 ≤ 1 - Real.cos t := by linarith
                       positivity)]
  nlinarith

lemma iy_iff {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) {l : ℕ} (hl : l < K) :
    iy K t = l ↔ t ∈ Ico (mt K l) (mt K (l + 1)) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : 0 ≤ (K : ℝ) * (1 - Real.cos t) / 2 := by
    have := Real.cos_le_one t
    have : 0 ≤ 1 - Real.cos t := by linarith
    positivity
  unfold iy
  rw [Nat.floor_eq_iff h2, mem_Ico]
  have ht : t ∈ Icc 0 Real.pi := ⟨h0.le, hpi.le⟩
  have e1 : mt K l ≤ t ↔ (l : ℝ) ≤ K * (1 - Real.cos t) / 2 := by
    rw [← Real.strictAntiOn_cos.le_iff_ge ht (mt_mem K l), cos_mt hK hl.le]
    constructor <;> intro h
    · have : 2 * (l : ℝ) / K ≤ 1 - Real.cos t := by linarith
      rw [div_le_iff₀ h1] at this; linarith
    · have : 2 * (l : ℝ) / K ≤ 1 - Real.cos t := by rw [div_le_iff₀ h1]; linarith
      linarith
  have e2 : t < mt K (l + 1) ↔ K * (1 - Real.cos t) / 2 < (l : ℝ) + 1 := by
    rw [← Real.strictAntiOn_cos.lt_iff_gt (mt_mem K (l + 1)) ht, cos_mt hK hl]
    push_cast
    constructor <;> intro h
    · have : 1 - Real.cos t < 2 * ((l : ℝ) + 1) / K := by linarith
      rw [lt_div_iff₀ h1] at this; linarith
    · have : 1 - Real.cos t < 2 * ((l : ℝ) + 1) / K := by rw [lt_div_iff₀ h1]; linarith
      linarith
  rw [e1, e2]

lemma iy_mem {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : mt K (iy K t) ≤ t ∧ t < mt K (iy K t + 1) :=
  (iy_iff hK h0 h1 (iy_lt hK h0 h1)).1 rfl

/-! ### The widths -/

/-- The radial width. -/
lemma ms_step (i : ℕ) : (K : ℝ) * (ms K (i + 1) - ms K i) * ms K (i + 1) ≤ 4 := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := cosh_step K i
  have ha := ms_nonneg K i
  have hab := ms_lt hK i
  set a := ms K i
  set b := ms K (i + 1)
  have e : Real.cosh b - Real.cosh a = 2 * Real.sinh ((b + a) / 2) * Real.sinh ((b - a) / 2) := by
    have h3 := Real.cosh_add ((b + a) / 2) ((b - a) / 2)
    have h4 := Real.cosh_sub ((b + a) / 2) ((b - a) / 2)
    rw [show (b + a) / 2 + (b - a) / 2 = b by ring] at h3
    rw [show (b + a) / 2 - (b - a) / 2 = a by ring] at h4
    linarith
  have h3 : (b + a) / 2 ≤ Real.sinh ((b + a) / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h4 : (b - a) / 2 ≤ Real.sinh ((b - a) / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h5 : (b + a) / 2 * ((b - a) / 2) ≤ 1 / K := by
    have := mul_le_mul h3 h4 (by linarith) (le_trans (by linarith) h3)
    have e2 : (2 : ℝ) / K = 2 * (1 / K) := by ring
    linarith
  rw [le_div_iff₀ h1] at h5
  have h6 : 0 ≤ K * (b - a) * a := by
    have : 0 ≤ b - a := by linarith
    positivity
  nlinarith

/-- The angular width. -/
lemma mt_step {l : ℕ} (hl : l < K) :
    (K : ℝ) * (mt K (l + 1) - mt K l) * min (mt K (l + 1)) (Real.pi - mt K l) ≤ Real.pi ^ 2 := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h := cos_step hK hl
  have ha := (mt_mem K l).1
  have hb := (mt_mem K (l + 1)).2
  have hab := mt_lt hK hl
  have hp := Real.pi_pos
  set a := mt K l
  set b := mt K (l + 1)
  have e : Real.cos a - Real.cos b = 2 * Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    have h3 := Real.cos_add ((b + a) / 2) ((b - a) / 2)
    have h4 := Real.cos_sub ((b + a) / 2) ((b - a) / 2)
    rw [show (b + a) / 2 + (b - a) / 2 = b by ring] at h3
    rw [show (b + a) / 2 - (b - a) / 2 = a by ring] at h4
    linarith
  have h4 : 2 / Real.pi * ((b - a) / 2) ≤ Real.sin ((b - a) / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h3 : min b (Real.pi - a) / Real.pi ≤ Real.sin ((b + a) / 2) := by
    rcases le_total ((b + a) / 2) (Real.pi / 2) with hm | hm
    · refine le_trans ?_ (Real.mul_le_sin (by linarith) hm)
      rw [div_mul_eq_mul_div]
      gcongr
      linarith [min_le_left b (Real.pi - a)]
    · rw [← Real.sin_pi_sub]
      refine le_trans ?_ (Real.mul_le_sin (by linarith) (by linarith))
      rw [div_mul_eq_mul_div]
      gcongr
      linarith [min_le_right b (Real.pi - a)]
  have h0 : 0 ≤ min b (Real.pi - a) := le_min (by linarith) (by linarith)
  have h5 : min b (Real.pi - a) / Real.pi * (2 / Real.pi * ((b - a) / 2)) ≤ 1 / K := by
    have h6 : 0 ≤ 2 / Real.pi * ((b - a) / 2) := mul_nonneg (by positivity) (by linarith)
    have := mul_le_mul h3 h4 h6 (le_trans (by positivity) h3)
    have e2 : (2 : ℝ) / K = 2 * (1 / K) := by ring
    linarith
  rw [le_div_iff₀ h1] at h5
  have e3 : min b (Real.pi - a) / Real.pi * (2 / Real.pi * ((b - a) / 2)) * K =
      K * (b - a) * min b (Real.pi - a) / Real.pi ^ 2 := by field_simp
  rw [e3, div_le_iff₀ (by positivity)] at h5
  linarith

end

/-! ### The limits -/

section Limits

variable {β : Type*} {L : Filter β} {k : β → ℕ} (hk : Tendsto k L atTop)
include hk

lemma ev_one : ∀ᶠ p in L, 1 ≤ k p := hk.eventually_ge_atTop 1

lemma inv_zero (C : ℝ) : Tendsto (fun p => C / (k p : ℝ)) L (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat C).comp hk

lemma ms_width {s : ℝ} (hs : 0 < s) :
    Tendsto (fun p => ms (k p) (ix (k p) s + 1) - ms (k p) (ix (k p) s)) L (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (inv_zero hk (4 / s)) ?_ ?_
  · filter_upwards [ev_one hk] with p hp
    exact (sub_pos.2 (ms_lt hp _)).le
  · filter_upwards [ev_one hk] with p hp
    have h1 : (0 : ℝ) < k p := by exact_mod_cast hp
    rw [div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (ms_step hp (ix (k p) s))
    have h2 := (ix_mem hp hs).2
    have h3 := sub_pos.2 (ms_lt hp (ix (k p) s))
    calc _ = (k p : ℝ) * (ms (k p) (ix (k p) s + 1) - ms (k p) (ix (k p) s)) * s := by ring
      _ ≤ _ := by gcongr

lemma ms_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (fun p => ms (k p) (ix (k p) s)) L (𝓝 s) ∧
    Tendsto (fun p => ms (k p) (ix (k p) s + 1)) L (𝓝 s) := by
  have h := ms_width hk hs
  have h1 := (tendsto_const_nhds (x := s)).sub h
  have h2 := (tendsto_const_nhds (x := s)).add h
  rw [sub_zero] at h1
  rw [add_zero] at h2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp <;> linarith [ix_mem hp hs]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp <;> linarith [ix_mem hp hs]

lemma mt_width {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) :
    Tendsto (fun p => mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t)) L (𝓝 0) := by
  have hm : 0 < min t (Real.pi - t) := lt_min h0 (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (inv_zero hk (Real.pi ^ 2 / min t (Real.pi - t))) ?_ ?_
  · filter_upwards [ev_one hk] with p hp
    exact (sub_pos.2 (mt_lt hp (iy_lt hp h0 hpi))).le
  · filter_upwards [ev_one hk] with p hp
    have h1 : (0 : ℝ) < k p := by exact_mod_cast hp
    rw [div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mt_step hp (iy_lt hp h0 hpi))
    have h2 := iy_mem hp h0 hpi
    have h3 := sub_pos.2 (mt_lt hp (iy_lt hp h0 hpi))
    calc _ = (k p : ℝ) * (mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t)) * min t (Real.pi - t) := by ring
      _ ≤ _ := by
        have : min t (Real.pi - t) ≤ min (mt (k p) (iy (k p) t + 1)) (Real.pi - mt (k p) (iy (k p) t)) :=
          min_le_min h2.2.le (by linarith [h2.1])
        gcongr

lemma mt_tendsto {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) : Tendsto (fun p => mt (k p) (iy (k p) t)) L (𝓝 t) ∧
    Tendsto (fun p => mt (k p) (iy (k p) t + 1)) L (𝓝 t) := by
  have h := mt_width hk h0 hpi
  have h1 := (tendsto_const_nhds (x := t)).sub h
  have h2 := (tendsto_const_nhds (x := t)).add h
  rw [sub_zero] at h1
  rw [add_zero] at h2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp <;> linarith [iy_mem hp h0 hpi]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp <;> linarith [iy_mem hp h0 hpi]

lemma ix_ratio {s : ℝ} (hs : 0 < s) :
    Tendsto (fun p => (ix (k p) s : ℝ) / k p) L (𝓝 ((Real.cosh s - 1) / 2)) := by
  have h := ((Real.continuous_cosh.tendsto s).comp (ms_tendsto hk hs).1).sub_const 1 |>.div_const 2
  refine h.congr fun p => ?_
  simp only [Function.comp, cosh_ms]; ring

lemma iy_ratio {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) :
    Tendsto (fun p => (iy (k p) t : ℝ) / k p) L (𝓝 ((1 - Real.cos t) / 2)) := by
  have h := ((Real.continuous_cos.tendsto t).comp (mt_tendsto hk h0 hpi).1).const_sub 1 |>.div_const 2
  refine h.congr' ?_
  filter_upwards [ev_one hk] with p hp
  simp only [Function.comp, cos_mt hp (iy_lt hp h0 hpi).le]; ring

/-- `K Δs → 2 / sinh s`. -/
lemma ms_slope {s : ℝ} (hs : 0 < s) :
    Tendsto (fun p => (k p : ℝ) * (ms (k p) (ix (k p) s + 1) - ms (k p) (ix (k p) s))) L (𝓝 (2 / Real.sinh s)) := by
  obtain ⟨h1, h2⟩ := ms_tendsto hk hs
  have hsh := Real.sinh_pos_iff.2 hs
  have hmv : ∀ p, 1 ≤ k p → ∃ ξ ∈ Ioo (ms (k p) (ix (k p) s)) (ms (k p) (ix (k p) s + 1)),
      Real.sinh ξ = (2 / k p) / (ms (k p) (ix (k p) s + 1) - ms (k p) (ix (k p) s)) := fun p hp => by
    rw [← cosh_step (k p) (ix (k p) s)]
    exact exists_hasDerivAt_eq_slope Real.cosh Real.sinh (ms_lt hp _) Real.continuous_cosh.continuousOn
      fun x _ => Real.hasDerivAt_cosh x
  choose! ξ hξ hξ' using hmv
  have h3 : Tendsto ξ L (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp
    · exact (hξ p hp).1.le
    · exact (hξ p hp).2.le
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div ((Real.continuous_sinh.tendsto s).comp h3) hsh.ne'
  refine h4.congr' ?_
  filter_upwards [ev_one hk] with p hp
  have h5 : (0 : ℝ) < k p := by exact_mod_cast hp
  have h6 := sub_pos.2 (ms_lt hp (ix (k p) s))
  simp only [Function.comp, hξ' p hp, Pi.div_apply]
  field_simp

/-- `K Δt → 2 / sin t`. -/
lemma mt_slope {t : ℝ} (h0 : 0 < t) (hpi : t < Real.pi) :
    Tendsto (fun p => (k p : ℝ) * (mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t))) L (𝓝 (2 / Real.sin t)) := by
  obtain ⟨h1, h2⟩ := mt_tendsto hk h0 hpi
  have hsh := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hmv : ∀ p, 1 ≤ k p → ∃ ξ ∈ Ioo (mt (k p) (iy (k p) t)) (mt (k p) (iy (k p) t + 1)),
      -Real.sin ξ = (-(2 / k p)) / (mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t)) := fun p hp => by
    rw [← cos_step hp (iy_lt hp h0 hpi), neg_sub]
    exact exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) (mt_lt hp (iy_lt hp h0 hpi))
      Real.continuous_cos.continuousOn fun x _ => Real.hasDerivAt_cos x
  choose! ξ hξ hξ' using hmv
  have h3 : Tendsto ξ L (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
      filter_upwards [ev_one hk] with p hp
    · exact (hξ p hp).1.le
    · exact (hξ p hp).2.le
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div ((Real.continuous_sin.tendsto t).comp h3) hsh.ne'
  refine h4.congr' ?_
  filter_upwards [ev_one hk] with p hp
  have h5 : (0 : ℝ) < k p := by exact_mod_cast hp
  have h6 := sub_pos.2 (mt_lt hp (iy_lt hp h0 hpi))
  have h7 : Real.sin (ξ p) = (2 / k p) / (mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t)) := by
    rw [← neg_neg (Real.sin _), hξ' p hp]; ring
  simp only [Function.comp, h7, Pi.div_apply]
  field_simp

end Limits

/-! ### Sums over the cells as integrals -/

/-- The half-strip. -/
def strip : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) Real.pi

lemma measurableSet_strip : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo

section Sums
variable {K : ℕ} (hK : 1 ≤ K)
include hK

/-- The density of one radial cell. -/
lemma cell_s (i : ℕ) : IntegrableOn (fun s => if ix K s = i then Real.sinh s / 2 else 0) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (if ix K s = i then Real.sinh s / 2 else 0) = 1 / K := by
  have h1 : ∀ s ∈ Ioi (0 : ℝ), (if ix K s = i then Real.sinh s / 2 else 0) =
      (Ico (ms K i) (ms K (i + 1))).indicator (fun s => Real.sinh s / 2) s := by
    intro s hs
    simp only [indicator, ix_iff hK hs]
  have hI : IntegrableOn (fun s => Real.sinh s / 2) (Ico (ms K i) (ms K (i + 1))) :=
    ((Real.continuous_sinh.div_const 2).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun s hs => (h1 s hs).symm) measurableSet_Ioi
    exact ((integrable_indicator_iff measurableSet_Ico).2 hI).integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioi h1, ← integral_Ici_eq_integral_Ioi,
    setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 (show Ico (ms K i) (ms K (i + 1)) ⊆ Ici 0 from fun s hs => (ms_nonneg K i).trans hs.1), integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ms_lt hK i).le,
    intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_cosh x) (Real.continuous_sinh.intervalIntegrable _ _), cosh_step K]
  ring

/-- The density of one angular cell. -/
lemma cell_t {l : ℕ} (hl : l < K) :
    IntegrableOn (fun t => if iy K t = l then Real.sin t / 2 else 0) (Ioo 0 Real.pi) ∧
    ∫ t in Ioo (0 : ℝ) Real.pi, (if iy K t = l then Real.sin t / 2 else 0) = 1 / K := by
  have h1 : ∀ t ∈ Ioo (0 : ℝ) Real.pi, (if iy K t = l then Real.sin t / 2 else 0) =
      (Ico (mt K l) (mt K (l + 1))).indicator (fun t => Real.sin t / 2) t := by
    intro s hs
    simp only [indicator, iy_iff hK hs.1 hs.2 hl]
  have hI : IntegrableOn (fun t => Real.sin t / 2) (Ico (mt K l) (mt K (l + 1))) :=
    ((Real.continuous_sin.div_const 2).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun s hs => (h1 s hs).symm) measurableSet_Ioo
    exact ((integrable_indicator_iff measurableSet_Ico).2 hI).integrableOn
  rw [setIntegral_congr_fun measurableSet_Ioo h1, ← integral_Icc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 (show Ico (mt K l) (mt K (l + 1)) ⊆ Icc 0 Real.pi from
      fun s hs => ⟨(mt_mem K l).1.trans hs.1, hs.2.le.trans (mt_mem K (l + 1)).2⟩),
    integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mt_lt hK hl).le,
    intervalIntegral.integral_div, integral_sin, cos_step hK hl]
  ring

/-- A sum over the cells is an integral over the half-strip. -/
lemma sum_eq_integral (g : ℕ → ℕ → ℝ) (I : ℕ) (hg : ∀ i l, I ≤ i → l < K → g i l = 0) :
    ∑ i ∈ Finset.range I, ∑ l ∈ Finset.range K, g i l =
      ∫ p in strip, (K : ℝ) ^ 2 * g (ix K p.1) (iy K p.2) * (Real.sinh p.1 * Real.sin p.2 / 4) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have e : ∀ p ∈ strip, (K : ℝ) ^ 2 * g (ix K p.1) (iy K p.2) * (Real.sinh p.1 * Real.sin p.2 / 4) =
      ∑ i ∈ Finset.range I, ∑ l ∈ Finset.range K, (K : ℝ) ^ 2 * g i l *
        ((if ix K p.1 = i then Real.sinh p.1 / 2 else 0) * (if iy K p.2 = l then Real.sin p.2 / 2 else 0)) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hl := iy_lt hK ht.1 ht.2
    dsimp only at hl ⊢
    by_cases hi : ix K s < I
    · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hi) fun i _ hne =>
          Finset.sum_eq_zero fun l _ => by simp [hne.symm],
        Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hl) fun l _ hne => by simp [hne.symm]]
      simp only [ite_true]; ring
    · rw [hg _ _ (not_lt.1 hi) hl, Finset.sum_eq_zero fun i hi' => Finset.sum_eq_zero fun l _ => ?_]
      · ring
      · have : ix K s ≠ i := fun h => hi (h ▸ Finset.mem_range.1 hi')
        simp [this]
  rw [setIntegral_congr_fun measurableSet_strip e]
  have hint : ∀ i, ∀ l < K, IntegrableOn (fun p : ℝ × ℝ => (K : ℝ) ^ 2 * g i l *
      ((if ix K p.1 = i then Real.sinh p.1 / 2 else 0) * (if iy K p.2 = l then Real.sin p.2 / 2 else 0))) strip := by
    intro i l hl
    refine Integrable.const_mul ?_ _
    unfold strip
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (cell_s hK i).1.mul_prod (cell_t hK hl).1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l hl => hint i l (Finset.mem_range.1 hl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l hl => hint i l (Finset.mem_range.1 hl)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_const_mul]
  unfold strip
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun s => if ix K s = i then Real.sinh s / 2 else 0) (fun t => if iy K t = l then Real.sin t / 2 else 0),
    (cell_s hK i).2, (cell_t hK (Finset.mem_range.1 hl)).2]
  field_simp

end Sums

end SquareRootGrowth.Trial
