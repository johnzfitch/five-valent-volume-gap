/-
"Square-root growth on the half-step family", Section 5: a discrete Hardy inequality, and the Cauchy-Schwarz bounds
(25) which compare the pairing with the squares of the identity.
-/
import SquareRootGrowth.GrowthDiag

namespace SquareRootGrowth

open Finset UniformGap

lemma two_sqrt (x : ℝ) : 2 * √x = √(2 ^ 2 * x) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]

lemma hardy_term {n : ℝ} (hn : 1 ≤ n) : 1 / (4 * (n * √n)) ≤ 1 / √n - 1 / √(n + 1) := by
  have h1 : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(n + 1) := Real.sqrt_pos.2 (by linarith)
  have e1 := Real.sq_sqrt (show 0 ≤ n by linarith)
  have e2 := Real.sq_sqrt (show 0 ≤ n + 1 by linarith)
  have h3 : √(n + 1) ≤ 3 / 2 * √n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩; rw [mul_pow, e1]; nlinarith
  have h4 : √n ≤ √(n + 1) := Real.sqrt_le_sqrt (by linarith)
  have h5 : 1 / √n - 1 / √(n + 1) = 1 / (√n * √(n + 1) * (√n + √(n + 1))) := by
    field_simp; nlinarith
  rw [h5]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc √n * √(n + 1) * (√n + √(n + 1)) ≤ √n * (3 / 2 * √n) * (√n + 3 / 2 * √n) := by gcongr
    _ = 15 / 4 * (√n ^ 2 * √n) := by ring
    _ ≤ 4 * (n * √n) := by rw [e1]; nlinarith [mul_nonneg (by linarith : 0 ≤ n) h1.le]

/-- **Hardy's inequality** with the weight `√h`, from the zero side. -/
lemma hardy (v : ℕ → ℝ) (h0 : v 0 = 0) (N : ℕ) :
    ∑ l ∈ range N, v (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) ≤
      64 * ∑ l ∈ range N, √((l : ℝ) + 1) * (v (l + 1) - v l) ^ 2 := by
  have key : ∀ N : ℕ, ∑ l ∈ range N, v (l + 1) ^ 2 * (1 / √((l : ℝ) + 1) - 1 / √((l : ℝ) + 1 + 1)) +
      v N ^ 2 * (1 / √((N : ℝ) + 1)) = ∑ l ∈ range N, (v (l + 1) ^ 2 - v l ^ 2) * (1 / √((l : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih => rw [sum_range_succ, sum_range_succ, ← ih]; push_cast; ring
  have h1 : ∑ l ∈ range N, v (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) * (1 / 4) ≤
      ∑ l ∈ range N, (8 * (√((l : ℝ) + 1) * (v (l + 1) - v l) ^ 2) +
        1 / 8 * (v (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)))) := by
    have h2 : ∑ l ∈ range N, v (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) * (1 / 4) ≤
        ∑ l ∈ range N, v (l + 1) ^ 2 * (1 / √((l : ℝ) + 1) - 1 / √((l : ℝ) + 1 + 1)) := by
      refine sum_le_sum fun l _ => ?_
      have := mul_le_mul_of_nonneg_left (hardy_term (n := (l : ℝ) + 1) (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]))
        (sq_nonneg (v (l + 1)))
      refine le_trans (le_of_eq ?_) this
      field_simp
    refine h2.trans ?_
    have h3 : 0 ≤ v N ^ 2 * (1 / √((N : ℝ) + 1)) := by positivity
    have h4 := key N
    refine (show _ ≤ ∑ l ∈ range N, (v (l + 1) ^ 2 - v l ^ 2) * (1 / √((l : ℝ) + 1)) by linarith).trans ?_
    refine sum_le_sum fun l _ => ?_
    have hs : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have e : ((l : ℝ) + 1) = √((l : ℝ) + 1) * √((l : ℝ) + 1) := (Real.mul_self_sqrt (by positivity)).symm
    generalize √((l : ℝ) + 1) = s at hs e
    rw [e]
    set d := v (l + 1) - v l
    have : v l = v (l + 1) - d := by simp [d]
    rw [this, mul_one_div, div_le_iff₀ hs]
    have e2 : (8 * (s * d ^ 2) + 1 / 8 * (v (l + 1) ^ 2 / (s * s * s))) * s =
        8 * (s * d) ^ 2 + 1 / 8 * (v (l + 1) / s) ^ 2 := by field_simp
    rw [e2]
    have e3 : v (l + 1) ^ 2 - (v (l + 1) - d) ^ 2 = 2 * (s * d) * (v (l + 1) / s) - d ^ 2 := by field_simp; ring
    rw [e3]
    nlinarith [sq_nonneg (8 * (s * d) - v (l + 1) / s), sq_nonneg d]
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  linarith

section
variable {ε c : ℝ} {K i l : ℕ}

lemma young {A Z P e D κ : ℝ} (he : 0 < e) (h : A ^ 2 ≤ 2 * e * (κ * D)) : A * Z * P ≤ 1 / 2 * e * P ^ 2 + κ * (D * Z ^ 2) := by
  have h1 : 0 ≤ (e * P - A * Z) ^ 2 := sq_nonneg _
  have h2 : A ^ 2 * Z ^ 2 ≤ 2 * e * (κ * D) * Z ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h3 : e * (A * Z * P) ≤ e * (1 / 2 * e * P ^ 2 + κ * (D * Z ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left h3 he

/-- The size of `D²` at an output above the row `K`. -/
lemma Dc_low (hK : 2 ≤ K) (hi : K ≤ i) (hl : l < K) : VV K (i + 1) * qq K l ≤ 4 * Dc K i l := by
  have h1 := (Dc_bounds (i := i) hl).1
  have hq := qq_nonneg K l
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hi
  have hlK : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hV := VV_pos K (i + 1)
  have h2 : VV K (i + 1) * qq K l ≤ 2 * rc K i l := by
    unfold rc
    rw [two_sqrt]
    refine Real.le_sqrt_of_sq_le ?_
    have hz : (0 : ℝ) ≤ (2 * l + 1) * (2 * K - 2 * l) := mul_nonneg (by positivity) (by linarith)
    unfold qq
    rw [mul_pow, Real.sq_sqrt hz]
    have : VV K (i + 1) ^ 2 ≤ 4 * ((2 * i + 1) * (2 * i + 2 * K + 1)) := by
      unfold VV; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hz]
  linarith

/-- The half-difference of `α`. -/
noncomputable def eA (ε : ℝ) (K i l : ℕ) : ℝ := ph ε K i * (K / 64 / qq K l)
/-- The half-difference of `β`. -/
noncomputable def fB (ε c : ℝ) (K i l : ℕ) : ℝ := (wβ ε c K i l - wβ ε c K (i + 1) l) / 2

lemma wα_diff (hl : l < K) {n : ℕ} (hn : n ≤ i) : (wα ε n K i l - wα ε n K i (l + 1)) / 2 = eA ε K i l := by
  unfold wα eA; rw [ite_eq_right (by omega), ite_eq_right (by omega), ← mul_sub, AA_step hl]; ring

lemma eA_pos (hK : 1 ≤ K) (hl : l < K) : 0 < eA ε K i l := by
  have := ph_pos (ε := ε) hK i
  have := qq_pos hl
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold eA; positivity

lemma qq_shift (hl : l + 1 < K) : qq K l ≤ 2 * qq K (l + 1) := by
  have h : (l : ℝ) + 1 + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  unfold qq
  rw [two_sqrt]
  refine Real.sqrt_le_sqrt ?_
  push_cast; nlinarith

/-- **Equation (25)** for `α`. -/
lemma cs_α (h0 : 0 ≤ ε) (hK : 2 ≤ K) (hi : K ≤ i) (hl : l < K) :
    (ph ε K i * AA K l) ^ 2 ≤ 2 * eA ε K i l * (600 * Dc K i l) := by
  have hq := qq_pos hl
  have hA := AA_bounds (K := K) (by omega) l
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hp1 := ph_le_one h0 K i
  have hD := Dc_low hK hi hl
  have hV : 3 * (K : ℝ) ≤ VV K (i + 1) := by
    unfold VV; push_cast; linarith [(by exact_mod_cast hi : (K : ℝ) ≤ i)]
  have hD' : 3 * K * qq K l ≤ 4 * Dc K i l := (mul_le_mul_of_nonneg_right hV hq.le).trans hD
  have h1 : (ph ε K i * AA K l) ^ 2 ≤ ph ε K i * (5 * K ^ 2) := by
    have h2 : AA K l ^ 2 ≤ (17 / 8 * K) ^ 2 := pow_le_pow_left₀ (by linarith [hA.1]) (by linarith [hA.2]) 2
    calc _ = ph ε K i * ph ε K i * AA K l ^ 2 := by ring
      _ ≤ ph ε K i * 1 * (17 / 8 * K) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hp.le (sq_nonneg (K : ℝ))]
  refine h1.trans ?_
  have h3 : 2 * eA ε K i l * (600 * Dc K i l) = ph ε K i * (75 / 4 * K * (Dc K i l / qq K l)) := by unfold eA; ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  have h4 : 3 / 4 * (K : ℝ) ≤ Dc K i l / qq K l := by rw [le_div_iff₀ hq]; linarith
  nlinarith

lemma cs_α' (h0 : 0 ≤ ε) (hK : 2 ≤ K) (hi : K ≤ i) (hl : l + 1 < K) :
    (ph ε K i * AA K (l + 1)) ^ 2 ≤ 2 * eA ε K i l * (1200 * Dc K i (l + 1)) := by
  refine (cs_α h0 hK hi hl).trans ?_
  have h1 : eA ε K i (l + 1) ≤ 2 * eA ε K i l := by
    have hq := qq_pos hl
    have hq' := qq_pos (show l < K by omega)
    have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
    unfold eA
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    rw [← mul_div_assoc, div_le_div_iff₀ hq hq']
    have := mul_le_mul_of_nonneg_left (qq_shift hl) (show (0 : ℝ) ≤ K / 64 by positivity)
    linarith
  have := Dc_pos K i (l + 1)
  nlinarith

lemma fB_low (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hc : 0 ≤ c) (hK : 1 ≤ K) (hl : l ≤ K) :
    2 * ε * ph ε K i * (K * (K - l)) * gb c K i l / VV K (i + 1) ≤ fB ε c K i l := by
  have hlr : (l : ℝ) ≤ K := by exact_mod_cast hl
  have h2 := (ph_step h0 h1 hK i).2
  have hV := VV_pos K (i + 1)
  have hg := gb_nonneg hc K i l
  have hp := ph_pos (ε := ε) hK (i + 1)
  have hk : (0 : ℝ) ≤ K * (K - l) := mul_nonneg (Nat.cast_nonneg K) (by linarith)
  have h3 : (ph ε K i - ph ε K (i + 1)) * gb c K i l ≤ ph ε K i * gb c K i l - ph ε K (i + 1) * gb c K (i + 1) l := by
    have := mul_le_mul_of_nonneg_left (gb_anti c K i l) hp.le
    linarith
  have h4 : fB ε c K i l = K * (K - l) * (ph ε K i * gb c K i l - ph ε K (i + 1) * gb c K (i + 1) l) := by
    unfold fB wβ; ring
  rw [h4, div_le_iff₀ hV]
  calc _ = K * (K - l) * gb c K i l * (2 * ε * ph ε K i) := by ring
    _ ≤ K * (K - l) * gb c K i l * ((ph ε K i - ph ε K (i + 1)) * VV K (i + 1)) := by gcongr
    _ = K * (K - l) * ((ph ε K i - ph ε K (i + 1)) * gb c K i l) * VV K (i + 1) := by ring
    _ ≤ _ := by gcongr

lemma gb_pos (hc : 0 < c) (hK : 1 ≤ K) : 0 < gb c K i l := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  exact lt_min (one_div_pos.2 (VV_pos K i)) (by positivity)

lemma fB_pos (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 1 ≤ K) (hl : l < K) : 0 < fB ε c K i l := by
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have := VV_pos K (i + 1)
  have := ph_pos (ε := ε) hK i
  have := gb_pos (i := i) (l := l) hc hK
  have h3 : (0 : ℝ) < K - l := by linarith
  exact lt_of_lt_of_le (by positivity) (fB_low h0.le h1 hc.le hK hl.le)

lemma qq_gb (hc : 0 ≤ c) (hK : 1 ≤ K) (hl : l < K) : (K : ℝ) * (K - l) * gb c K i l ≤ c * qq K l := by
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  have h3 : (0 : ℝ) < K - l := by linarith
  have h4 : ((K : ℝ) - l) * √(2 * l + 1 : ℝ) ≤ √K * qq K l := by
    unfold qq
    rw [← Real.sqrt_mul hKr.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have : ((K : ℝ) - l) ^ 2 ≤ K * (2 * K - 2 * l) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 2 * l + 1 by linarith)]
  calc _ ≤ (K : ℝ) * (K - l) * (c * √(2 * l + 1 : ℝ) / (K * √K)) := by gcongr; exact min_le_right _ _
    _ = c / √K * ((K - l) * √(2 * l + 1 : ℝ)) := by field_simp
    _ ≤ c / √K * (√K * qq K l) := by gcongr
    _ = _ := by field_simp

/-- **Equation (25)** for `β`. -/
lemma cs_β (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 2 ≤ K) (hi : K ≤ i) (hl : l < K) {f : ℝ}
    (hf : 2 * ε * ph ε K i * (K * (K - l)) * gb c K i l / VV K (i + 1) ≤ f) :
    wβ ε c K i l ^ 2 ≤ 2 * f * (4 * c / ε * Dc K i l) := by
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hV := VV_pos K (i + 1)
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hp1 := ph_le_one h0.le K i
  have hg := gb_pos (i := i) (l := l) hc (show 1 ≤ K by omega)
  have h3 : (0 : ℝ) < K - l := by linarith
  have hD := Dc_low hK hi hl
  have hDp := Dc_pos K i l
  have hq := qq_gb (i := i) hc.le (show 1 ≤ K by omega) hl
  set B : ℝ := K * (K - l) * gb c K i l with hB
  have hB0 : 0 < B := by positivity
  have e1 : wβ ε c K i l = 2 * ph ε K i * B := by unfold wβ; rw [hB]; ring
  have e2 : 2 * ε * ph ε K i * (K * (K - l)) * gb c K i l / VV K (i + 1) = 2 * ε * ph ε K i * B / VV K (i + 1) := by
    rw [hB]; ring
  rw [e2] at hf
  rw [e1]
  have h5 : B * VV K (i + 1) ≤ c * (4 * Dc K i l) := by
    calc _ ≤ c * qq K l * VV K (i + 1) := by gcongr
      _ = c * (VV K (i + 1) * qq K l) := by ring
      _ ≤ _ := by gcongr
  have h6 : B ≤ 4 * c * Dc K i l / VV K (i + 1) := by rw [le_div_iff₀ hV]; linarith
  calc (2 * ph ε K i * B) ^ 2 = 4 * ph ε K i * B * (ph ε K i * B) := by ring
    _ ≤ 4 * ph ε K i * B * (1 * (4 * c * Dc K i l / VV K (i + 1))) := by gcongr
    _ = 2 * (2 * ε * ph ε K i * B / VV K (i + 1)) * (4 * c / ε * Dc K i l) := by field_simp; norm_num
    _ ≤ _ := by gcongr

end

end SquareRootGrowth
