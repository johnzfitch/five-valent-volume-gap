/-
"Square-root growth on the half-step family", Section 5: the two decreasing weights (23) and the diagonal in the bulk
and in the incoming strip. The common factor is a small power of `K/U`, in place of the paper's `log⁻⁴`.
-/
import SquareRootGrowth.GrowthRow
import SquareRootGrowth.GrowthEnergy

namespace SquareRootGrowth

open Finset UniformGap

/-- The coordinate `U` of an output. -/
noncomputable def VV (K i : ℕ) : ℝ := K + 2 * i + 1 / 2

lemma VV_pos (K i : ℕ) : 0 < VV K i := by unfold VV; positivity
lemma VV_succ (K i : ℕ) : VV K (i + 1) = VV K i + 2 := by unfold VV; push_cast; ring

/-- The common factor. -/
noncomputable def ph (ε : ℝ) (K i : ℕ) : ℝ := ((K : ℝ) / VV K i) ^ ε

lemma ph_pos {ε : ℝ} {K : ℕ} (hK : 1 ≤ K) (i : ℕ) : 0 < ph ε K i :=
  Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hK) (VV_pos K i)) _

lemma ph_le_one {ε : ℝ} (hε : 0 ≤ ε) (K i : ℕ) : ph ε K i ≤ 1 := by
  refine Real.rpow_le_one (div_nonneg (Nat.cast_nonneg K) (VV_pos K i).le) ?_ hε
  rw [div_le_one (VV_pos K i)]; unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

lemma ph_step {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {K : ℕ} (hK : 1 ≤ K) (i : ℕ) :
    (ph ε K i - ph ε K (i + 1)) * VV K i ≤ 2 * ε * ph ε K (i + 1) ∧
      2 * ε * ph ε K i ≤ (ph ε K i - ph ε K (i + 1)) * VV K (i + 1) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hV := VV_pos K i
  have hV' := VV_pos K (i + 1)
  have hs := VV_succ K i
  have p0 := ph_pos (ε := ε) hK i
  have p1 := ph_pos (ε := ε) hK (i + 1)
  constructor
  · have h2 : ph ε K i = ph ε K (i + 1) * (1 + 2 / VV K i) ^ ε := by
      unfold ph
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; rw [hs] at hV' ⊢; field_simp
    have h3 := rpow_one_add_le_one_add_mul_self (s := 2 / VV K i) (by have : 0 < 2 / VV K i := by positivity
                                                                      linarith) h0 h1
    have h4 : ph ε K i ≤ ph ε K (i + 1) * (1 + ε * (2 / VV K i)) := by
      conv_lhs => rw [h2]
      exact mul_le_mul_of_nonneg_left h3 p1.le
    calc _ ≤ (ph ε K (i + 1) * (1 + ε * (2 / VV K i)) - ph ε K (i + 1)) * VV K i := by gcongr
      _ = _ := by field_simp; ring
  · have h2 : ph ε K (i + 1) = ph ε K i * (1 + -(2 / VV K (i + 1))) ^ ε := by
      unfold ph
      have : 1 + -(2 / VV K (i + 1)) = VV K i / VV K (i + 1) := by rw [hs] at hV' ⊢; field_simp; ring
      rw [this, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have h5 : 2 / VV K (i + 1) ≤ 1 := by rw [div_le_one hV', hs]; linarith
    have h3 := rpow_one_add_le_one_add_mul_self (s := -(2 / VV K (i + 1))) (by linarith) h0 h1
    have h4 : ph ε K (i + 1) ≤ ph ε K i * (1 + ε * -(2 / VV K (i + 1))) := by
      conv_lhs => rw [h2]
      exact mul_le_mul_of_nonneg_left h3 p0.le
    calc _ = (ph ε K i - ph ε K i * (1 + ε * -(2 / VV K (i + 1)))) * VV K (i + 1) := by field_simp; ring
      _ ≤ _ := by gcongr

lemma ph_anti {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {K : ℕ} (hK : 1 ≤ K) (i : ℕ) : ph ε K (i + 1) ≤ ph ε K i := by
  have h := (ph_step h0 h1 hK i).2
  have := ph_pos (ε := ε) hK i
  have h2 : 0 ≤ (ph ε K i - ph ε K (i + 1)) * VV K (i + 1) := le_trans (by positivity) h
  nlinarith [VV_pos K (i + 1)]

/-- The weight `A(h)`. -/
noncomputable def AA (K l : ℕ) : ℝ := 2 * K + K / 32 * ∑ m ∈ Ico l K, 1 / qq K m

lemma AA_bounds {K : ℕ} (hK : 1 ≤ K) (l : ℕ) : 2 * (K : ℝ) ≤ AA K l ∧ AA K l ≤ 2 * K + K / 8 := by
  have h0 : 0 ≤ ∑ m ∈ Ico l K, 1 / qq K m := sum_nonneg fun m _ => one_div_nonneg.2 (qq_nonneg K m)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold AA
  refine ⟨by have : 0 ≤ (K : ℝ) / 32 * ∑ m ∈ Ico l K, 1 / qq K m := by positivity
             linarith, ?_⟩
  have h1 : ∑ m ∈ Ico l K, 1 / qq K m ≤ 4 := by
    rcases le_total l K with h | h
    · refine (sum_ang hK h le_rfl).trans ?_
      rw [div_le_iff₀ (Real.sqrt_pos.2 hKr)]
      gcongr; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · rw [Ico_eq_empty (by omega)]; simp
  nlinarith

lemma AA_step {K l : ℕ} (h : l < K) : AA K l - AA K (l + 1) = K / 32 / qq K l := by
  unfold AA; rw [sum_eq_sum_Ico_succ_bot h]; ring

/-- The bulk value `1/U` capped at the incoming side. -/
noncomputable def gb (c : ℝ) (K i l : ℕ) : ℝ := min (1 / VV K i) (c * √(2 * l + 1 : ℝ) / (K * √K))

lemma gb_nonneg {c : ℝ} (hc : 0 ≤ c) (K i l : ℕ) : 0 ≤ gb c K i l :=
  le_min (one_div_nonneg.2 (VV_pos K i).le) (by positivity)

lemma gb_anti (c : ℝ) (K i l : ℕ) : gb c K (i + 1) l ≤ gb c K i l :=
  min_le_min (one_div_le_one_div_of_le (VV_pos K i) (by rw [VV_succ]; linarith)) le_rfl

lemma gb_mono {c : ℝ} (hc : 0 ≤ c) (K i l : ℕ) : gb c K i l ≤ gb c K i (l + 1) := by
  refine min_le_min le_rfl ?_
  gcongr; push_cast; linarith

lemma gb_diff {c : ℝ} (hc : 0 ≤ c) (K i l : ℕ) :
    gb c K i (l + 1) - gb c K i l ≤ c / (√((l : ℝ) + 1) * (K * √K)) := by
  have h1 : gb c K i (l + 1) - gb c K i l ≤
      c * √(2 * (l + 1 : ℕ) + 1 : ℝ) / (K * √K) - c * √(2 * l + 1 : ℝ) / (K * √K) := by
    unfold gb
    have h0 : c * √(2 * l + 1 : ℝ) / (K * √K) ≤ c * √(2 * (l + 1 : ℕ) + 1 : ℝ) / (K * √K) := by
      gcongr; push_cast; linarith
    rcases le_total (1 / VV K i) (c * √(2 * l + 1 : ℝ) / (K * √K)) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans h0)]; linarith
    · rw [min_eq_right h]; linarith [min_le_right (1 / VV K i) (c * √(2 * (l + 1 : ℕ) + 1 : ℝ) / (K * √K))]
  refine h1.trans ?_
  have h2 : √(2 * (l + 1 : ℕ) + 1 : ℝ) - √(2 * l + 1 : ℝ) ≤ 1 / √((l : ℝ) + 1) := by
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have a1 : √((l : ℝ) + 1) ≤ √(2 * l + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have a2 : √((l : ℝ) + 1) ≤ √(2 * (l + 1 : ℕ) + 1 : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have a3 : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have b1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * l + 1 by linarith)
    have b2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (l + 1 : ℕ) + 1 by push_cast; linarith)
    push_cast at b2 a2 ⊢
    rw [le_div_iff₀ a3]
    have a4 : √(2 * l + 1 : ℝ) ≤ √(2 * (l + 1) + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  calc _ = c / (K * √K) * (√(2 * (l + 1 : ℕ) + 1 : ℝ) - √(2 * l + 1 : ℝ)) := by ring
    _ ≤ c / (K * √K) * (1 / √((l : ℝ) + 1)) := by gcongr
    _ = _ := by rw [div_mul_div_comm, mul_one, mul_comm (K * √K : ℝ)]

/-- The weight `α`, zero below the row `n`. -/
noncomputable def wα (ε : ℝ) (n K i l : ℕ) : ℝ := if i < n then 0 else ph ε K i * AA K l
/-- The weight `β`. -/
noncomputable def wβ (ε c : ℝ) (K i l : ℕ) : ℝ := ph ε K i * (K * (2 * K - 2 * l)) * gb c K i l

/-! ### The diagonal in real variables -/

lemma bulk_real {K L U φm φp m a' c0 c1 G : ℝ} (hK : 1 ≤ K) (h1 : 1 ≤ L) (h2 : L ≤ K) (hU : 40 ≤ U) (hp : 0 ≤ φp)
    (hmp : φp ≤ φm) (he : (φm - φp) * (U - 1) ≤ 1 / 20 * φp) (hm : 2 * K ≤ m) (hm' : m ≤ 2 * K + K / 8)
    (ha : 0 ≤ a') (hc1 : 0 ≤ c1) (hc : c1 ≤ c0) (hG : G = (φm / (U - 1) + φp / (U + 1)) / 2) :
    φp * K ^ 2 ≤ m * (φm * (a' + (K + 1 / 2 - 2 * L) * (U - 1) + c0) - φp * (a' + (K + 1 / 2 - 2 * L) * (U + 1) + c1))
      + 2 * K * (K - L + 1) * G * (a' + (K + 1 / 2 - 2 * L + 1) * U + c0)
      - 2 * K * (K - L) * G * (a' + (K + 1 / 2 - 2 * L - 1) * U + c1) := by
  set s := K + 1 / 2 - 2 * L with hs
  set e := (φm - φp) * (U - 1) with hed
  have he0 : 0 ≤ e := mul_nonneg (by linarith) (by linarith)
  have hs1 : |s| ≤ K := by rw [abs_le]; constructor <;> linarith
  have hK0 : 0 ≤ K := by linarith
  -- `G U` is close to `φp`
  have hGU : G * U = (φm + φm / (U - 1) + φp * (U / (U + 1))) / 2 := by
    rw [hG]; have : U - 1 ≠ 0 := by linarith
    have : U + 1 ≠ 0 := by linarith
    field_simp; ring
  have hU1 : (0 : ℝ) < U - 1 := by linarith
  have hφ : φm ≤ φp + φp / 20 / (U - 1) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hU1]; linarith
  have hφ' : φp / 20 / (U - 1) ≤ φp / 200 := by
    rw [div_le_iff₀ hU1]; nlinarith
  have hd1 : φm / (U - 1) ≤ φp / 20 := by rw [div_le_iff₀ hU1]; nlinarith
  have hGl : φp ≤ G * U := by
    rw [hGU]
    have h3 : φp / (U - 1) ≤ φm / (U - 1) := div_le_div_of_nonneg_right hmp hU1.le
    have h4 : φp * (U / (U + 1)) = φp - φp / (U + 1) := by field_simp; ring
    have h5 : φp / (U + 1) ≤ φp / (U - 1) := div_le_div_of_nonneg_left hp hU1 (by linarith)
    linarith
  have hGu : G * U ≤ φp * (1 + 1 / 20) := by
    rw [hGU]
    have h4 : φp * (U / (U + 1)) ≤ φp * 1 := by
      gcongr; rw [div_le_one (by linarith)]; linarith
    linarith
  have hG0 : 0 ≤ G := by
    have : 0 ≤ G * U := hp.trans hGl
    nlinarith
  -- the first part
  have t1 : -(4 * K * s * φp) - (2 / 5) * K ^ 2 * φp ≤ m * (φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1)) := by
    have h3 : s * (e - 2 * φp) ≤ φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1) := by
      have : φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1) =
        s * (e - 2 * φp) + (φm - φp) * a' + (φm * c0 - φp * c1) := by rw [hed]; ring
      rw [this]
      have : 0 ≤ (φm - φp) * a' := mul_nonneg (by linarith) ha
      have : φp * c1 ≤ φm * c0 := mul_le_mul hmp hc hc1 (by linarith)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith))
    have h4 : -(K * (K / 8 * (2 * φp))) ≤ s * ((m - 2 * K) * -(2 * φp)) := by
      have : |s * ((m - 2 * K) * -(2 * φp))| ≤ K * (K / 8 * (2 * φp)) := by
        rw [abs_mul]
        refine mul_le_mul hs1 ?_ (abs_nonneg _) hK0
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ m - 2 * K), abs_of_nonneg (by linarith : 0 ≤ 2 * φp)]
        gcongr; linarith
      exact (abs_le.1 this).1
    have h5 : -(K * (17 / 8 * K * (1 / 20 * φp))) ≤ s * (m * e) := by
      have : |s * (m * e)| ≤ K * (17 / 8 * K * (1 / 20 * φp)) := by
        rw [abs_mul]
        refine mul_le_mul hs1 ?_ (abs_nonneg _) hK0
        rw [abs_of_nonneg (mul_nonneg (by linarith) he0)]
        exact mul_le_mul (by linarith) he he0 (by positivity)
      exact (abs_le.1 this).1
    have h6 : 0 ≤ K ^ 2 * φp := by positivity
    nlinarith
  -- the second part
  have t2 : 2 * K * (3 * K + 3 / 2 - 4 * L) * φp - (1 / 10) * K ^ 2 * φp ≤
      2 * K * (K - L + 1) * G * (a' + (s + 1) * U + c0) - 2 * K * (K - L) * G * (a' + (s - 1) * U + c1) := by
    have h3 : 2 * K * (K - L + 1) * G * (a' + (s + 1) * U + c0) - 2 * K * (K - L) * G * (a' + (s - 1) * U + c1) =
        2 * K * (3 * K + 3 / 2 - 4 * L) * (G * U) + 2 * K * G * (a' + c0 + (K - L) * (c0 - c1)) := by rw [hs]; ring
    rw [h3]
    have h4 : 0 ≤ 2 * K * G * (a' + c0 + (K - L) * (c0 - c1)) :=
      mul_nonneg (by positivity) (by have := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hc); linarith)
    have h5 : -(K * (φp / 20)) ≤ (3 * K + 3 / 2 - 4 * L) * (G * U - φp) := by
      have h6 : 0 ≤ G * U - φp := by linarith
      have h7 : -K * (G * U - φp) ≤ (3 * K + 3 / 2 - 4 * L) * (G * U - φp) :=
        mul_le_mul_of_nonneg_right (by linarith) h6
      have h8 : K * (G * U - φp) ≤ K * (φp / 20) := by gcongr; linarith
      linarith
    nlinarith
  have h6 : 0 ≤ K ^ 2 * φp := by positivity
  have h7 : 0 ≤ K * φp := by positivity
  have e1 : -(4 * K * s * φp) + 2 * K * (3 * K + 3 / 2 - 4 * L) * φp = 2 * K ^ 2 * φp + K * φp := by rw [hs]; ring
  linarith

/-- The same diagonal, without cancellation. -/
lemma strip_real {K L U φm φp m a' c0 c1 G0 G1 P D : ℝ} (hK : 1 ≤ K) (h1 : 1 ≤ L) (h2 : L ≤ K) (hU : 40 ≤ U)
    (hp : 0 ≤ φp) (hmp : φp ≤ φm) (he : (φm - φp) * (U - 1) ≤ 1 / 20 * φp) (hm : 2 * K ≤ m) (hm' : m ≤ 2 * K + K / 8)
    (ha : 0 ≤ a') (hc1 : 0 ≤ c1) (hc : c1 ≤ c0) (hG0 : 0 ≤ G0) (hG : G0 ≤ G1) (hD : G1 - G0 ≤ D) (hL : 4 * L ≤ 3 * K)
    (hP0 : 0 ≤ P) (hP : a' + (K + 1 / 2 - 2 * L - 1) * U + c1 ≤ P) :
    -(5 * K ^ 2 * φp + 2 * K ^ 2 * D * P) ≤
      m * (φm * (a' + (K + 1 / 2 - 2 * L) * (U - 1) + c0) - φp * (a' + (K + 1 / 2 - 2 * L) * (U + 1) + c1))
      + 2 * K * (K - L + 1) * G0 * (a' + (K + 1 / 2 - 2 * L + 1) * U + c0)
      - 2 * K * (K - L) * G1 * (a' + (K + 1 / 2 - 2 * L - 1) * U + c1) := by
  set s := K + 1 / 2 - 2 * L with hs
  set e := (φm - φp) * (U - 1) with hed
  have he0 : 0 ≤ e := mul_nonneg (by linarith) (by linarith)
  have hs1 : s ≤ K := by linarith
  have hs2 : -K ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have t1 : -(5 * K ^ 2 * φp) ≤ m * (φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1)) := by
    have h3 : s * (e - 2 * φp) ≤ φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1) := by
      have : φm * (a' + s * (U - 1) + c0) - φp * (a' + s * (U + 1) + c1) =
        s * (e - 2 * φp) + (φm - φp) * a' + (φm * c0 - φp * c1) := by rw [hed]; ring
      rw [this]
      have : 0 ≤ (φm - φp) * a' := mul_nonneg (by linarith) ha
      have : φp * c1 ≤ φm * c0 := mul_le_mul hmp hc hc1 (by linarith)
      linarith
    have h4 : -(K * (2 * φp)) ≤ s * (e - 2 * φp) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) (by linarith : 0 ≤ m)
    have h6 : m * (K * (2 * φp)) ≤ (2 * K + K / 8) * (K * (2 * φp)) := by gcongr
    nlinarith [mul_nonneg (sq_nonneg K) hp]
  have t2 : -(2 * K ^ 2 * D * P) ≤
      2 * K * (K - L + 1) * G0 * (a' + (s + 1) * U + c0) - 2 * K * (K - L) * G1 * (a' + (s - 1) * U + c1) := by
    have h3 : 2 * K * (K - L + 1) * G0 * (a' + (s + 1) * U + c0) - 2 * K * (K - L) * G1 * (a' + (s - 1) * U + c1) =
        2 * K * G0 * (U * (3 * K + 3 / 2 - 4 * L) + a' + c0 + (K - L) * (c0 - c1))
          - 2 * K * (K - L) * (G1 - G0) * (a' + (s - 1) * U + c1) := by rw [hs]; ring
    rw [h3]
    have h4 : 0 ≤ 2 * K * G0 * (U * (3 * K + 3 / 2 - 4 * L) + a' + c0 + (K - L) * (c0 - c1)) := by
      refine mul_nonneg (by positivity) ?_
      have := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hc)
      have := mul_nonneg (by linarith : 0 ≤ U) (by linarith : 0 ≤ 3 * K + 3 / 2 - 4 * L)
      linarith
    have h5 : 2 * K * (K - L) * (G1 - G0) * (a' + (s - 1) * U + c1) ≤ 2 * K * K * D * P := by
      have q0 : 0 ≤ G1 - G0 := sub_nonneg.2 hG
      calc _ ≤ 2 * K * (K - L) * (G1 - G0) * P :=
            mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg (by linarith) (by linarith)) q0)
        _ ≤ _ := by gcongr; linarith
    nlinarith
  linarith

end SquareRootGrowth
