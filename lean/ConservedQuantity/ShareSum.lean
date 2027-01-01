/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 6: the limits of the shares, the uniform bound for the tails, and the summability.
-/
import ConservedQuantity.ShareCol
import ThreePairings.WordScale
import TwoReflections.CountCluster

namespace ConservedQuantity.Share

open VolumeGap HalfStrip PairingMeasurements ThreePairings TwoReflections TwoReflections.Left TwoReflections.Count Filter Topology Finset

variable {S R : ℕ}

/-- `2 log M` times the mass of the column `l`. -/
noncomputable def colShare (S b l : ℕ) (u : gridSite S b b b b → ℂ) : ℝ := 2 * Real.log (b + 1) * ∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖u s‖ ^ 2 else 0

theorem col_limit (hS2 : Even S) {i : ℕ} {C : ℝ} {t : Fun} (ht : IsLim S R t)
    {p : ℕ → ℝ} {g : ℕ → Fun} {W : ℕ → ℤ × ℤ → ℂ} (h : ∀ᶠ b in atTop, WaveAt S R b i C (p b) (g b) (W b)) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ u, IsVec S b i u → |colShare S b l u - shareLim S R t l| < ε := by
  classical
  set δ : ℝ := ε / ((cl S l).card + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ k ∈ cl S l, ∀ᶠ b in atTop, ∀ u, IsVec S b i u → |(if hm : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b then 2 * Real.log ((b : ℝ) + 1) * ‖u ⟨_, hm⟩‖ ^ 2 else 0) -
      if OnGrid S (-(0 : ℕ)) (0 : ℕ) l k then lim S R t l k ^ 2 else 0| ≤ δ := fun k _ => by
    by_cases hon : OnGrid S (-(0 : ℕ)) (0 : ℕ) l k
    · obtain ⟨η, hη, h1⟩ := Metric.continuousAt_iff.1 ((continuous_pow 2).continuousAt (x := lim S R t l k)) δ hδ0
      filter_upwards [coord_limit hS2 ht h hon hη, eventually_ge_atTop (l + S)] with b h2 h3 u hu
      have hm := onGrid_mem hS2 h3 hon
      rw [dite_eq_left hm, ite_eq_left hon]
      have h4 := h1 (x := √(2 * Real.log ((b : ℝ) + 1)) * ‖u ⟨_, hm⟩‖) (by rw [Real.dist_eq]; exact h2 u hu hm)
      have hL : 0 ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])
      rw [Real.dist_eq, mul_pow, Real.sq_sqrt (by positivity)] at h4
      exact h4.le
    · refine Eventually.of_forall fun b u _ => ?_
      rw [dite_eq_right (fun hm => hon (mem_onGrid hS2 hm)), ite_eq_right hon, sub_zero, abs_zero]
      exact hδ0.le
  filter_upwards [(Finset.eventually_all (cl S l)).2 key] with b hb u hu
  have e : colShare S b l u = ∑ k ∈ cl S l, if hm : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b then 2 * Real.log ((b : ℝ) + 1) * ‖u ⟨_, hm⟩‖ ^ 2 else 0 := by
    have h1 := column hS2 b l fun s => if hm : s ∈ gridSite S b b b b then 2 * Real.log ((b : ℝ) + 1) * ‖u ⟨s, hm⟩‖ ^ 2 else 0
    unfold colShare
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (h1.trans (sum_congr rfl fun k _ => ?_))
    · rw [dite_eq_left s.2, mul_ite, mul_zero]
    · split_ifs <;> rfl
  rw [e, shareLim, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum fun k hk => hb k hk u hu).trans_lt ?_)
  rw [sum_const, nsmul_eq_mul, hδ, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- The tail of `1 / (1 + l)²`. -/
lemma tail_sq (n l₀ : ℕ) : ∑ l ∈ range n with l₀ ≤ l, 1 / (1 + (l : ℝ)) ^ 2 ≤ 2 / (1 + (l₀ : ℝ)) := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) l₀ (n + 1)
  rw [add_comm (l₀ : ℝ) 1] at h
  refine le_of_eq_of_le (sum_bij (fun l _ => l + 1) (fun l hl => ?_) (fun _ _ _ _ h => by omega) (fun m hm => ?_) fun l _ => ?_) h
  · rw [mem_filter, mem_range] at hl; rw [mem_Ioo]; omega
  · rw [mem_Ioo] at hm
    exact ⟨m - 1, by rw [mem_filter, mem_range]; omega, by omega⟩
  · push_cast; rw [one_div, add_comm]

/-- Each site is in at most one column. -/
lemma cols_le {b : ℕ} (A : Finset ℕ) (f : gridSite S b b b b → ℝ) (hf : ∀ s, 0 ≤ f s) : ∑ l ∈ A, ∑ s : gridSite S b b b b, (if s.1.1 = 2 * l then f s else 0) ≤ ∑ s, f s := by
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  by_cases h : ∃ l ∈ A, s.1.1 = 2 * (l : ℤ)
  · obtain ⟨l, h1, h2⟩ := h
    rw [sum_eq_single_of_mem l h1 fun l' _ hne => ite_eq_right (by omega), ite_eq_left h2]
  · rw [sum_eq_zero fun l hl => ite_eq_right fun h' => h ⟨l, hl, h'⟩]
    exact hf s

/-- The bound for one column. -/
lemma col_bound (hS : 0 < S) (hS2 : Even S) {b i : ℕ} {C p : ℝ} {g : Fun} {W : ℤ × ℤ → ℂ} (hC : 0 ≤ C) (h : WaveAt S R b i C p g W) (hL : C ≤ Real.log (b + 1))
    {u : gridSite S b b b b → ℂ} (D : gridSite S b b b b → ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hD : ∀ s, u s = D s + ζ * (((√(∑ s : gridSite S b b b b, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)) (l : ℕ) :
    colShare S b l u ≤ 4 * Real.log (b + 1) * (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖D s‖ ^ 2 else 0) + 8 * C * (2 * S + 1) / (1 + l) := by
  have hL0 : 0 < Real.log ((b : ℝ) + 1) := by linarith [h.one]
  have hκ := Mode.kappa_pos S R
  set q := ∑ s : gridSite S b b b b, ‖W s‖ ^ 2 with hq
  have hq1 : Real.log ((b : ℝ) + 1) ≤ q := by nlinarith [(abs_le.1 h.norm).1]
  have hq0 : 0 < q := by linarith
  have h1 : ∀ s, ‖u s‖ ^ 2 ≤ 2 * ‖D s‖ ^ 2 + 2 * (‖W s‖ ^ 2 / q) := fun s => by
    have h2 := norm_add_le (D s) (ζ * (((√q)⁻¹ : ℝ) * W s))
    rw [← hD, norm_mul, hζ, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))] at h2
    have h3 : ((√q)⁻¹ * ‖W s‖) ^ 2 = ‖W s‖ ^ 2 / q := by rw [mul_pow, inv_pow, Real.sq_sqrt hq0.le]; ring
    rw [← h3]
    nlinarith [sq_nonneg (‖D s‖ - (√q)⁻¹ * ‖W s‖), norm_nonneg (u s)]
  have h4 : (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖W s‖ ^ 2 else 0) ≤ (2 * S + 1) * (2 * C / (1 + l)) := by
    rw [column hS2 b l fun s => ‖W s‖ ^ 2]
    have hc : ((cl S l).card : ℝ) = 2 * S + 1 := by
      have : (cl S l).card = 2 * S + 1 := by unfold cl; rw [Int.card_Icc]; omega
      rw [this]; push_cast; ring
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => ?_
    split_ifs with hm
    · have hr := row_ge hS hm
      have hl : (0 : ℝ) < 1 + l := by positivity
      refine (h.bound _ hm).trans ?_
      rw [div_le_div_iff₀ (by linarith) hl]
      nlinarith
    · positivity
  have h5 : (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖u s‖ ^ 2 else 0) ≤ 2 * (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖D s‖ ^ 2 else 0) +
      2 / q * ∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖W s‖ ^ 2 else 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact (h1 s).trans (le_of_eq (by ring))
    · simp
  have h6 : 2 * Real.log ((b : ℝ) + 1) * (2 / q * ((2 * S + 1) * (2 * C / (1 + l)))) ≤ 8 * C * (2 * S + 1) / (1 + l) := by
    have : Real.log ((b : ℝ) + 1) / q ≤ 1 := (div_le_one hq0).2 hq1
    calc _ = Real.log ((b : ℝ) + 1) / q * (8 * C * (2 * S + 1) / (1 + l)) := by ring
      _ ≤ 1 * (8 * C * (2 * S + 1) / (1 + l)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  have h7 : 2 / q * (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖W s‖ ^ 2 else 0) ≤ 2 / q * ((2 * S + 1) * (2 * C / (1 + l))) := mul_le_mul_of_nonneg_left h4 (by positivity)
  unfold colShare
  have h8 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h7 _)) (show 0 ≤ 2 * Real.log ((b : ℝ) + 1) by positivity)
  linarith

/-- **The uniform bound for the tail.** -/
theorem tail_bound (hS : 0 < S) (hS2 : Even S) {b i : ℕ} {C p : ℝ} {g : Fun} {W : ℤ × ℤ → ℂ} (hC : 0 ≤ C) (h : WaveAt S R b i C p g W) (hL : C ≤ Real.log (b + 1))
    {u : gridSite S b b b b → ℂ} (hu : IsVec S b i u) (n l₀ : ℕ) :
    ∑ l ∈ range n with l₀ ≤ l, colShare S b l u / (1 + l) ≤ 4 * C * (Real.log ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 16 * C * (2 * S + 1) / (1 + l₀) := by
  obtain ⟨ζ, z1, z2⟩ := h.close u hu.1 hu.2
  have hL0 : 0 < Real.log ((b : ℝ) + 1) := by linarith [h.one]
  set D : gridSite S b b b b → ℂ := fun s => u s - ζ * (((√(∑ s : gridSite S b b b b, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s) with hD
  have h1 : ∀ l : ℕ, colShare S b l u / (1 + l) ≤ 4 * Real.log (b + 1) * (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖D s‖ ^ 2 else 0) +
      8 * C * (2 * S + 1) * (1 / (1 + (l : ℝ)) ^ 2) := fun l => by
    have h2 := col_bound hS hS2 hC h hL D z1 (fun s => (sub_add_cancel _ _).symm) l
    have h3 : 0 ≤ 4 * Real.log (b + 1) * (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖D s‖ ^ 2 else 0) :=
      mul_nonneg (by positivity) (sum_nonneg fun s _ => by split_ifs <;> positivity)
    have hl : (1 : ℝ) ≤ 1 + l := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    refine (div_le_div_of_nonneg_right h2 (by linarith)).trans ?_
    rw [add_div]
    refine add_le_add (div_le_self h3 hl) (le_of_eq ?_)
    rw [div_div]; ring
  refine (sum_le_sum fun l _ => h1 l).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h4 := mul_le_mul_of_nonneg_left ((cols_le ((range n).filter fun l => l₀ ≤ l) (fun s => ‖D s‖ ^ 2) fun _ => sq_nonneg _).trans z2) (show 0 ≤ 4 * Real.log ((b : ℝ) + 1) by positivity)
  have h5 := mul_le_mul_of_nonneg_left (tail_sq n l₀) (show 0 ≤ 8 * C * (2 * S + 1) by positivity)
  have e : 8 * C * (2 * S + 1) * (2 / (1 + (l₀ : ℝ))) = 16 * C * (2 * S + 1) / (1 + l₀) := by ring
  linarith

/-- The limits decay as `1 / (1 + l)`. -/
theorem shareLim_bound (hS : 0 < S) (hS2 : Even S) {t : Fun} (ht : IsLim S R t) : ∃ A : ℝ, 0 ≤ A ∧ ∀ l, shareLim S R t l ≤ A / (1 + l) := by
  classical
  obtain ⟨-, F, hF, -, h⟩ := ht
  obtain ⟨B, hB⟩ := Count.profile_bound S R
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hκ := Mode.kappa_pos S R
  refine ⟨(2 * S + 1) * (2 * (2 * B + 2 * F) ^ 2), by positivity, fun l => ?_⟩
  have hl : (0 : ℝ) < 1 + l := by positivity
  have hc : ((cl S l).card : ℝ) = 2 * S + 1 := by
    have : (cl S l).card = 2 * S + 1 := by unfold cl; rw [Int.card_Icc]; omega
    rw [this]; push_cast; ring
  unfold shareLim
  rw [mul_div_assoc, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hon
  · have hm := onGrid_mem hS2 (le_refl (l + S)) hon
    have hr := row_ge hS hm
    obtain ⟨-, hdS, -⟩ := Mode.site_facts hS hm
    have hN : 1 / 2 ≤ rowN S l k := by
      have e := (Mode.coord_left (S := S) (i := l) (k := k)).2.1
      rw [show (S : ℤ) % 2 = 0 by have := Nat.even_iff.1 hS2; omega, add_zero] at e
      rw [← e]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    have h1 : rowN S l k ^ (-(3 / 4) : ℝ) ≤ 2 := by
      calc _ ≤ (1 / 2 : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    have h2 : ‖w0 S R (diag S l k)‖ ≤ 2 * B := by
      unfold w0
      rw [norm_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul (hB _) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hB0
      simp; norm_num
    have h3 : ‖Mode.lat S 0 0 t l k‖ ≤ 2 * B + 2 * F := by
      have h4 := norm_le_norm_sub_add (Mode.lat S 0 0 t l k) (w0 S R (diag S l k))
      have h5 := h l k hon
      have h6 := mul_le_mul_of_nonneg_left h1 hF
      linarith
    have h7 := Mode.wt_sq_le hdS (show 0 < Mode.row (2 * (l : ℤ), 2 * k) by linarith)
    have h8 : 1 / Mode.row (2 * (l : ℤ), 2 * k) ≤ 2 / (1 + l) := by rw [div_le_div_iff₀ (by linarith) hl]; linarith
    unfold lim
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ 1 * (2 / (1 + (l : ℝ)) * (2 * B + 2 * F) ^ 2) :=
          mul_le_mul ((div_le_one (by linarith)).2 hκ) (mul_le_mul (h7.trans h8) (pow_le_pow_left₀ (norm_nonneg _) h3 2) (sq_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = _ := by ring
  · positivity

lemma shareLim_nonneg (t : Fun) (l : ℕ) : 0 ≤ shareLim S R t l := by
  classical
  unfold shareLim
  exact sum_nonneg fun k _ => by split_ifs <;> positivity

/-- **The limits of the shares** exist and depend on the frequency `R` alone; the tails are uniformly small, and the limits are summable against `1 / (1 + l)`. -/
theorem shares (hS : 0 < S) (hS2 : Even S) {t : Fun} (ht : IsLim S R t) {i j : ℕ} (hr : IsRecordOf S 0 0 0 0 i (R, j)) :
    (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - shareLim S R t l| < ε) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ l₀ : ℕ, ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → ∑ l ∈ range (b + 1) with l₀ ≤ l, pairShare S b l ψ / (1 + l) ≤ C / (1 + l₀) := by
  have hS0 : S % 2 = 0 := Nat.even_iff.1 hS2
  obtain ⟨e, H⟩ := exists_gap (S := S) (m := 0) (dn := 0) (lam := 0) hS (by omega) (by simp) (by simp)
  have he : (R, j) = (e i).1 := by
    refine H.record i _ hr.1 (Tendsto.frequently (f := fun b : ℕ => bigM 0 b) (l₁ := atTop) ?_ hr.2.frequently)
    exact Word.bigM_tendsto 0
  obtain ⟨C, hC, B₀, hW⟩ := exists_wave hS hS2 H i
  rw [← he] at hW
  have hW' : ∀ b, ∃ p g W, B₀ ≤ b → WaveAt S R b i C p g W := fun b => by
    by_cases hb : B₀ ≤ b
    · obtain ⟨p, g, W, h⟩ := hW b hb; exact ⟨p, g, W, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hb⟩
  choose p g W hpg using hW'
  have hev : ∀ᶠ b in atTop, WaveAt S R b i C (p b) (g b) (W b) := (eventually_ge_atTop B₀).mono hpg
  refine ⟨fun l ε hε => ?_, 16 * C * (2 * S + 1) + 1, by positivity, fun l₀ => ?_⟩
  · filter_upwards [col_limit hS2 ht hev l hε] with b hb ψ hψ
    obtain ⟨u, h1, h2, h3⟩ := state_grid hS hψ
    rw [h3 l]
    exact hb u ⟨h1, h2⟩
  · filter_upwards [hev, log_tendsto.eventually_ge_atTop C, (error_tendsto (4 * C)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (1 + l₀) by positivity))] with b h1 h2 h3 ψ hψ
    obtain ⟨u, k1, k2, k3⟩ := state_grid hS hψ
    have h4 := tail_bound hS hS2 hC h1 h2 ⟨k1, k2⟩ (b + 1) l₀
    simp_rw [k3]
    refine h4.trans ?_
    rw [add_div]
    linarith

end ConservedQuantity.Share
