/-
"Four Outer Spins at Fixed Differences", Section 2: the mesh `cosh s_i = 1 + 2 i / K` for a real `K > 0`, the widths of the two meshes
from below and from above, and the limits at an interior point. The mesh in `t` is the one of `SquareRootGrowth/TrialMesh.lean`.
-/
import SquareRootGrowth.TrialMesh
import HalfStrip.Cells

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth.Trial

/-- The mesh in `s`. -/
noncomputable def rs (K : ℝ) (i : ℕ) : ℝ := Real.arcosh (1 + 2 * i / K)
/-- The index of a point. -/
noncomputable def jx (K : ℝ) (s : ℝ) : ℕ := ⌊K * (Real.cosh s - 1) / 2⌋₊

lemma meshS_eq (S i : ℕ) : meshS S i = rs (((S : ℝ) + 1) / 2) i := rfl
lemma meshT_eq (S l : ℕ) : meshT S l = mt (S / 2 + 1) l := rfl

lemma rs_zero (K : ℝ) : rs K 0 = 0 := by simp [rs]

section
variable {K : ℝ} (hK : 0 < K)
include hK

lemma rs_arg (i : ℕ) : (1 : ℝ) ≤ 1 + 2 * i / K := by
  have : (0 : ℝ) ≤ 2 * i / K := by positivity
  linarith

lemma cosh_rs (i : ℕ) : Real.cosh (rs K i) = 1 + 2 * i / K := Real.cosh_arcosh (rs_arg hK i)
lemma rs_nonneg (i : ℕ) : 0 ≤ rs K i := Real.arcosh_nonneg (rs_arg hK i)

lemma cosh_rs_step (i : ℕ) : Real.cosh (rs K (i + 1)) - Real.cosh (rs K i) = 2 / K := by
  rw [cosh_rs hK, cosh_rs hK]; push_cast; ring

lemma rs_lt (i : ℕ) : rs K i < rs K (i + 1) := by
  have h := cosh_rs_step hK i
  have : 0 < 2 / K := by positivity
  rw [← abs_of_nonneg (rs_nonneg hK i), ← abs_of_nonneg (rs_nonneg hK (i + 1)), ← Real.cosh_lt_cosh]
  linarith

lemma jx_iff {s : ℝ} (hs : 0 < s) (i : ℕ) : jx K s = i ↔ s ∈ Ico (rs K i) (rs K (i + 1)) := by
  have h2 : 0 ≤ K * (Real.cosh s - 1) / 2 := by
    have := Real.one_le_cosh s
    have : 0 ≤ Real.cosh s - 1 := by linarith
    positivity
  unfold jx
  rw [Nat.floor_eq_iff h2, mem_Ico]
  have e1 : rs K i ≤ s ↔ (i : ℝ) ≤ K * (Real.cosh s - 1) / 2 := by
    rw [← abs_of_nonneg (rs_nonneg hK i), ← abs_of_pos hs, ← Real.cosh_le_cosh, abs_of_pos hs, cosh_rs hK]
    constructor <;> intro h
    · have : 2 * (i : ℝ) / K ≤ Real.cosh s - 1 := by linarith
      rw [div_le_iff₀ hK] at this; linarith
    · have : 2 * (i : ℝ) / K ≤ Real.cosh s - 1 := by rw [div_le_iff₀ hK]; linarith
      linarith
  have e2 : s < rs K (i + 1) ↔ K * (Real.cosh s - 1) / 2 < (i : ℝ) + 1 := by
    rw [← abs_of_nonneg (rs_nonneg hK (i + 1)), ← abs_of_pos hs, ← Real.cosh_lt_cosh, abs_of_pos hs, cosh_rs hK]
    push_cast
    constructor <;> intro h
    · have : Real.cosh s - 1 < 2 * ((i : ℝ) + 1) / K := by linarith
      rw [lt_div_iff₀ hK] at this; linarith
    · have : Real.cosh s - 1 < 2 * ((i : ℝ) + 1) / K := by rw [lt_div_iff₀ hK]; linarith
      linarith
  rw [e1, e2]

lemma jx_mem {s : ℝ} (hs : 0 < s) : rs K (jx K s) ≤ s ∧ s < rs K (jx K s + 1) := (jx_iff hK hs _).1 rfl

/-! ### The widths -/

/-- The width in `s` from below. -/
lemma rs_step_ge (i : ℕ) : 1 ≤ (rs K (i + 1) - rs K i) ^ 2 * ((i + 1) * (K + i + 1)) := by
  have hlt := rs_lt hK i
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hlt Real.continuous_cosh.continuousOn
    fun x _ => Real.hasDerivAt_cosh x
  have hd : 0 < rs K (i + 1) - rs K i := sub_pos.2 hlt
  rw [cosh_rs_step hK, eq_div_iff hd.ne'] at e
  have h1 : Real.sinh ξ ≤ Real.sinh (rs K (i + 1)) := Real.sinh_le_sinh.2 hξ.2.le
  have h0 : 0 ≤ Real.sinh ξ := Real.sinh_nonneg_iff.2 ((rs_nonneg hK i).trans hξ.1.le)
  have h2 : Real.sinh (rs K (i + 1)) ^ 2 = 4 * ((i + 1) * (K + i + 1)) / K ^ 2 := by
    rw [Real.sinh_sq, cosh_rs hK]; push_cast; field_simp; ring
  have h3 : Real.sinh ξ ^ 2 ≤ 4 * ((i + 1) * (K + i + 1)) / K ^ 2 := h2 ▸ pow_le_pow_left₀ h0 h1 2
  have h4 : 4 / K ^ 2 = Real.sinh ξ ^ 2 * (rs K (i + 1) - rs K i) ^ 2 := by rw [← mul_pow, e]; ring
  have h5 : 4 / K ^ 2 ≤ 4 * ((i + 1) * (K + i + 1)) / K ^ 2 * (rs K (i + 1) - rs K i) ^ 2 := by
    rw [h4]; gcongr
  rw [show 4 * (((i : ℝ) + 1) * (K + i + 1)) / K ^ 2 * (rs K (i + 1) - rs K i) ^ 2 =
    4 * ((i + 1) * (K + i + 1)) * (rs K (i + 1) - rs K i) ^ 2 / K ^ 2 by ring, div_le_div_iff_of_pos_right (by positivity)] at h5
  linarith

/-- The width in `s` from above. -/
lemma rs_step_le (i : ℕ) : (rs K (i + 1) - rs K i) ^ 2 * (K * (i + 1)) ≤ 4 := by
  have hlt := rs_lt hK i
  have h0 := rs_nonneg hK i
  have key : ∀ j, Real.sinh (rs K j / 2) ^ 2 = j / K := fun j => by
    have h1 := Real.cosh_two_mul (rs K j / 2)
    have h2 := Real.cosh_sq (rs K j / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, cosh_rs hK] at h1
    have : 2 * (j : ℝ) / K = 2 * (j / K) := by ring
    linarith
  have hu := key i
  have hv := key (i + 1)
  have hu0 : 0 ≤ Real.sinh (rs K i / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have hv0 : 0 ≤ Real.sinh (rs K (i + 1) / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have hs := Real.sinh_sub_id_strictMono.monotone (show rs K i / 2 ≤ rs K (i + 1) / 2 by linarith)
  push_cast at hv
  generalize Real.sinh (rs K i / 2) = u at *
  generalize Real.sinh (rs K (i + 1) / 2) = v at *
  set d := rs K (i + 1) - rs K i with hd
  have hd0 : 0 < d := sub_pos.2 hlt
  have hs' : d ≤ 2 * (v - u) := by linarith
  have h1 : (v - u) * v ≤ 1 / K := by
    have : v ^ 2 - u ^ 2 = 1 / K := by rw [hu, hv]; ring
    nlinarith [mul_nonneg (show 0 ≤ v - u by linarith) hu0]
  have h2 : d * v ≤ 2 / K := by
    calc d * v ≤ 2 * (v - u) * v := by gcongr
      _ ≤ 2 / K := by rw [show 2 / K = 2 * (1 / K) by ring]; linarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, hv, div_pow] at h3
  have h4 : d ^ 2 * (K * (i + 1)) = d ^ 2 * ((i + 1) / K) * K ^ 2 := by field_simp
  rw [h4]
  calc _ ≤ 2 ^ 2 / K ^ 2 * K ^ 2 := by gcongr
    _ = 4 := by field_simp; norm_num

/-- The upper bound for the width, in the form used for the limits. -/
lemma rs_step (i : ℕ) : K * (rs K (i + 1) - rs K i) * rs K (i + 1) ≤ 4 := by
  have h := cosh_rs_step hK i
  have ha := rs_nonneg hK i
  have hab := rs_lt hK i
  set a := rs K i
  set b := rs K (i + 1)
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
  rw [le_div_iff₀ hK] at h5
  have h6 : 0 ≤ K * (b - a) * a := by
    have : 0 ≤ b - a := by linarith
    positivity
  nlinarith

end

section
variable {M l : ℕ} (hM : 1 ≤ M) (hl : l < M)
include hM hl

/-- The width in `t` from below. -/
lemma mt_step_ge : 1 ≤ (mt M (l + 1) - mt M l) ^ 2 * (((l : ℝ) + 1) * (M - l)) := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl' : (l : ℝ) + 1 ≤ M := by exact_mod_cast hl
  have hlt := mt_lt hM hl
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt Real.continuous_cos.continuousOn
    fun x _ => Real.hasDerivAt_cos x
  have hd : 0 < mt M (l + 1) - mt M l := sub_pos.2 hlt
  have hs := cos_step hM hl
  rw [eq_div_iff hd.ne'] at e
  have a0 : 0 ≤ ξ := (mt_mem M l).1.trans hξ.1.le
  have a1 : ξ ≤ Real.pi := hξ.2.le.trans (mt_mem M (l + 1)).2
  have c1 : Real.cos ξ ≤ 1 - 2 * l / M := cos_mt hM hl.le ▸ Real.cos_le_cos_of_nonneg_of_le_pi (mt_mem M l).1 a1 hξ.1.le
  have c2 : 1 - 2 * ((l + 1 : ℕ) : ℝ) / M ≤ Real.cos ξ :=
    cos_mt hM hl ▸ Real.cos_le_cos_of_nonneg_of_le_pi a0 (mt_mem M (l + 1)).2 hξ.2.le
  have h3 : Real.sin ξ ^ 2 ≤ 4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2 := by
    rw [Real.sin_sq, show 1 - Real.cos ξ ^ 2 = (1 - Real.cos ξ) * (1 + Real.cos ξ) by ring]
    calc _ ≤ (2 * ((l + 1 : ℕ) : ℝ) / M) * (2 - 2 * l / M) :=
          mul_le_mul (by linarith) (by linarith) (by linarith [Real.neg_one_le_cos ξ]) (by positivity)
      _ = _ := by push_cast; field_simp; ring
  have h4 : 4 / (M : ℝ) ^ 2 = Real.sin ξ ^ 2 * (mt M (l + 1) - mt M l) ^ 2 := by
    rw [← mul_pow, show Real.sin ξ * (mt M (l + 1) - mt M l) = 2 / M by linarith]; ring
  have h5 : 4 / (M : ℝ) ^ 2 ≤ 4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2 * (mt M (l + 1) - mt M l) ^ 2 := by
    rw [h4]; gcongr
  rw [show 4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2 * (mt M (l + 1) - mt M l) ^ 2 =
    4 * ((l + 1) * (M - l)) * (mt M (l + 1) - mt M l) ^ 2 / M ^ 2 by ring, div_le_div_iff_of_pos_right (by positivity)] at h5
  linarith

/-- The width in `t` from above. -/
lemma mt_step_le : (mt M (l + 1) - mt M l) ^ 2 * (((l : ℝ) + 1) * (M - l)) ≤ Real.pi ^ 4 / 4 := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl' : (l : ℝ) + 1 ≤ M := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : 0 < mt M (l + 1) - mt M l := sub_pos.2 (mt_lt hM hl)
  have h := mt_step hM hl
  obtain ⟨a1, a2⟩ := mt_mem M l
  obtain ⟨b1, b2⟩ := mt_mem M (l + 1)
  have hm0 : 0 ≤ min (mt M (l + 1)) (Real.pi - mt M l) := le_min b1 (by linarith)
  -- the square of the distance to the walls
  have q1 : 4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2 ≤ min (mt M (l + 1)) (Real.pi - mt M l) ^ 2 := by
    have p1 := Real.one_sub_sq_div_two_le_cos (x := mt M (l + 1))
    have p2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi - mt M l)
    rw [cos_mt hM hl] at p1
    rw [Real.cos_pi_sub, cos_mt hM hl.le] at p2
    push_cast at p1
    have r1 : ((l : ℝ) + 1) / M ≤ 1 := (div_le_one h1).2 hl'
    have r2 : ((M : ℝ) - l) / M ≤ 1 := (div_le_one h1).2 (by linarith)
    have r3 : 0 ≤ ((l : ℝ) + 1) / M := by positivity
    have r4 : 0 ≤ ((M : ℝ) - l) / M := div_nonneg (by linarith) h1.le
    have e : 4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2 = 4 * (((l : ℝ) + 1) / M * ((M - l) / M)) := by field_simp
    have e1 : 2 * ((l : ℝ) + 1) / M = 2 * (((l : ℝ) + 1) / M) := by ring
    have e2 : 2 * (l : ℝ) / M = 2 - 2 * ((M - l) / M) := by field_simp; ring
    rw [e]
    rw [e1] at p1
    rw [e2] at p2
    rcases min_cases (mt M (l + 1)) (Real.pi - mt M l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hm0) h 2
  have h3 : ((M : ℝ) * (mt M (l + 1) - mt M l)) ^ 2 * (4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2) ≤ (Real.pi ^ 2) ^ 2 := by
    refine le_trans ?_ h2
    rw [mul_pow _ (min _ _)]; gcongr
  have e : ((M : ℝ) * (mt M (l + 1) - mt M l)) ^ 2 * (4 * (((l : ℝ) + 1) * (M - l)) / M ^ 2) =
      4 * ((mt M (l + 1) - mt M l) ^ 2 * (((l : ℝ) + 1) * (M - l))) := by field_simp
  rw [e] at h3
  linarith

end

/-! ### The limits -/

section Limits

variable {β : Type*} {L : Filter β} {κ : β → ℝ} (hk : Tendsto κ L atTop)
include hk

lemma rinv_zero (C : ℝ) : Tendsto (fun p => C / κ p) L (𝓝 0) := tendsto_const_nhds.div_atTop hk

variable {s : ℝ} (hs : 0 < s)
include hs

lemma rs_width : Tendsto (fun p => rs (κ p) (jx (κ p) s + 1) - rs (κ p) (jx (κ p) s)) L (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rinv_zero hk (4 / s)) ?_ ?_
  · filter_upwards [hk.eventually_gt_atTop 0] with p hp
    exact (sub_pos.2 (rs_lt hp _)).le
  · filter_upwards [hk.eventually_gt_atTop 0] with p hp
    rw [div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (rs_step hp (jx (κ p) s))
    have h2 := (jx_mem hp hs).2
    have h3 := sub_pos.2 (rs_lt hp (jx (κ p) s))
    calc _ = κ p * (rs (κ p) (jx (κ p) s + 1) - rs (κ p) (jx (κ p) s)) * s := by ring
      _ ≤ _ := by gcongr

lemma rs_tendsto : Tendsto (fun p => rs (κ p) (jx (κ p) s)) L (𝓝 s) ∧
    Tendsto (fun p => rs (κ p) (jx (κ p) s + 1)) L (𝓝 s) := by
  have h := rs_width hk hs
  have h1 := (tendsto_const_nhds (x := s)).sub h
  have h2 := (tendsto_const_nhds (x := s)).add h
  rw [sub_zero] at h1
  rw [add_zero] at h2
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [hk.eventually_gt_atTop 0] with p hp <;> linarith [jx_mem hp hs]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
      filter_upwards [hk.eventually_gt_atTop 0] with p hp <;> linarith [jx_mem hp hs]

lemma jx_ratio : Tendsto (fun p => (jx (κ p) s : ℝ) / κ p) L (𝓝 ((Real.cosh s - 1) / 2)) := by
  have h := ((Real.continuous_cosh.tendsto s).comp (rs_tendsto hk hs).1).sub_const 1 |>.div_const 2
  refine h.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with p hp
  simp only [Function.comp, cosh_rs hp]; ring

/-- `K Δs → 2 / sinh s`. -/
lemma rs_slope : Tendsto (fun p => κ p * (rs (κ p) (jx (κ p) s + 1) - rs (κ p) (jx (κ p) s))) L (𝓝 (2 / Real.sinh s)) := by
  obtain ⟨h1, h2⟩ := rs_tendsto hk hs
  have hsh := Real.sinh_pos_iff.2 hs
  have hmv : ∀ p, 0 < κ p → ∃ ξ ∈ Ioo (rs (κ p) (jx (κ p) s)) (rs (κ p) (jx (κ p) s + 1)),
      Real.sinh ξ = (2 / κ p) / (rs (κ p) (jx (κ p) s + 1) - rs (κ p) (jx (κ p) s)) := fun p hp => by
    rw [← cosh_rs_step hp (jx (κ p) s)]
    exact exists_hasDerivAt_eq_slope Real.cosh Real.sinh (rs_lt hp _) Real.continuous_cosh.continuousOn
      fun x _ => Real.hasDerivAt_cosh x
  choose! ξ hξ hξ' using hmv
  have h3 : Tendsto ξ L (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_ <;>
      filter_upwards [hk.eventually_gt_atTop 0] with p hp
    · exact (hξ p hp).1.le
    · exact (hξ p hp).2.le
  have h4 := (tendsto_const_nhds (x := (2 : ℝ))).div ((Real.continuous_sinh.tendsto s).comp h3) hsh.ne'
  refine h4.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with p hp
  have h6 := sub_pos.2 (rs_lt hp (jx (κ p) s))
  simp only [Function.comp, hξ' p hp, Pi.div_apply]
  field_simp

end Limits

end HalfStrip.Sampling
