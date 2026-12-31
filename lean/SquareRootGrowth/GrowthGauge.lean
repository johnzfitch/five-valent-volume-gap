/-
"Square-root growth on the half-step family", Section 4: the recurrence for the incoming values. The factor
`1/√(1 - 1/(4ℓ²))` of the link `x` is removed by a gauge, a function of `i + l` between `1/2` and `1`; what remains is
the coefficient `1/(4p² - 1)` of one corner. This replaces equation (20) and the count of its constants.
-/
import SquareRootGrowth.GrowthSums

namespace SquareRootGrowth

open Finset UniformGap

/-- The gauge. -/
noncomputable def gg : ℕ → ℝ
  | 0 => 1
  | n + 1 => gg n * √(1 - 1 / (4 * (n : ℝ) ^ 2))

lemma gg_nonneg (n : ℕ) : 0 ≤ gg n := by
  induction n with
  | zero => simp [gg]
  | succ n ih => exact mul_nonneg ih (Real.sqrt_nonneg _)

lemma gg_one : gg 1 = 1 := by simp [gg]

lemma gg_arg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ 1 - 1 / (4 * (n : ℝ) ^ 2) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_nonneg, div_le_one (by positivity)]; nlinarith

lemma gg_sq_succ {n : ℕ} (hn : 1 ≤ n) : gg (n + 1) ^ 2 = gg n ^ 2 * (1 - 1 / (4 * (n : ℝ) ^ 2)) := by
  change (gg n * √(1 - 1 / (4 * (n : ℝ) ^ 2))) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (gg_arg hn)]

lemma gg_le_one (n : ℕ) : gg n ≤ 1 := by
  induction n with
  | zero => simp [gg]
  | succ n ih =>
    change gg n * √(1 - 1 / (4 * (n : ℝ) ^ 2)) ≤ 1
    refine (mul_le_of_le_one_right (gg_nonneg n) (Real.sqrt_le_one.2 ?_)).trans ih
    have : (0 : ℝ) ≤ 1 / (4 * (n : ℝ) ^ 2) := by positivity
    linarith

lemma gg_sq_low {n : ℕ} (hn : 2 ≤ n) : 1 / 2 + 1 / (4 * (n : ℝ)) ≤ gg n ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [gg_sq_succ le_rfl, gg_one]; norm_num
  | succ n hn ih =>
    rw [gg_sq_succ (by omega)]
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (gg_arg (by omega)))
    have e : (1 / 2 + 1 / (4 * (n : ℝ))) * (1 - 1 / (4 * (n : ℝ) ^ 2)) - (1 / 2 + 1 / (4 * ((n + 1 : ℕ) : ℝ))) =
        (2 * (n : ℝ) ^ 2 - 3 * n - 1) / (16 * n ^ 3 * (n + 1)) := by
      push_cast; field_simp; ring
    have : 0 ≤ (2 * (n : ℝ) ^ 2 - 3 * n - 1) / (16 * n ^ 3 * (n + 1)) := div_nonneg (by nlinarith) (by positivity)
    linarith

lemma gg_half (n : ℕ) : 1 / 2 ≤ gg n := by
  rcases n with _ | _ | n
  · simp [gg]; norm_num
  · rw [gg_one]; norm_num
  · have h := gg_sq_low (n := n + 1 + 1) (by omega)
    have : (0 : ℝ) ≤ 1 / (4 * ((n + 1 + 1 : ℕ) : ℝ)) := by positivity
    nlinarith [gg_nonneg (n + 1 + 1)]

lemma gg_pos (n : ℕ) : 0 < gg n := lt_of_lt_of_le (by norm_num) (gg_half n)

/-- The link without the singular factor. -/
noncomputable def rx (a n : ℕ) : ℝ := √((a : ℝ) ^ 2 - n ^ 2) / 2

lemma rx_nonneg (a n : ℕ) : 0 ≤ rx a n := by unfold rx; positivity

lemma rx_sq {a n : ℕ} (h : n ≤ a) : rx a n ^ 2 = ((a : ℝ) ^ 2 - n ^ 2) / 4 := by
  have : (n : ℝ) ≤ a := by exact_mod_cast h
  unfold rx; rw [div_pow, Real.sq_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]; norm_num

lemma rx_le (a n : ℕ) : rx a n ≤ a / 2 := by
  unfold rx
  have : √((a : ℝ) ^ 2 - n ^ 2) ≤ a :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg a, by nlinarith [sq_nonneg (n : ℝ)]⟩
  linarith

/-- `x_n √(1 - 1/(4n²))` is the regular link. -/
lemma lx_gauge {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) : lx a n * √(1 - 1 / (4 * (n : ℝ) ^ 2)) = rx a n := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ a := by exact_mod_cast h2
  refine (sq_eq_sq₀ (mul_nonneg (lx_nonneg _ _) (Real.sqrt_nonneg _)) (rx_nonneg _ _)).1 ?_
  rw [mul_pow, Real.sq_sqrt (gg_arg h1), rx_sq h2, lx_sq h1 h2]
  have h3 : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
  have h5 : (4 * (n : ℝ) ^ 2 - 1) + 1 ≠ 0 := by nlinarith
  generalize hs : 4 * (n : ℝ) ^ 2 - 1 = s at h3 h5 ⊢
  rw [show (n : ℝ) ^ 2 = (s + 1) / 4 by linarith]
  field_simp; ring

lemma lx_gauge_up {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) : lx a n * gg (n + 1) = rx a n * gg n := by
  change lx a n * (gg n * _) = _
  rw [← lx_gauge h1 h2]; ring

lemma lx_gauge_down {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) :
    lx a n * gg n = rx a n * (1 + 1 / (4 * (n : ℝ) ^ 2 - 1)) * gg (n + 1) := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h3 : (4 * (n : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
  have h4 : 0 < 1 - 1 / (4 * (n : ℝ) ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  change _ = _ * (gg n * √(1 - 1 / (4 * (n : ℝ) ^ 2)))
  rw [← lx_gauge h1 h2]
  have e := Real.mul_self_sqrt h4.le
  have e2 : (1 - 1 / (4 * (n : ℝ) ^ 2)) * (1 + 1 / (4 * (n : ℝ) ^ 2 - 1)) = 1 := by field_simp; ring
  linear_combination (-(lx a n * gg n * (1 + 1 / (4 * (n : ℝ) ^ 2 - 1)))) * e - lx a n * gg n * e2

/-- The array in the gauge. -/
noncomputable def tw (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ := w i l / gg (i + l)

lemma tw_mul (w : ℕ → ℕ → ℝ) (i l : ℕ) : tw w i l * gg (i + l) = w i l := div_mul_cancel₀ _ (gg_pos _).ne'

lemma abs_w_le (w : ℕ → ℕ → ℝ) (i l : ℕ) : |w i l| ≤ |tw w i l| := by
  rw [← tw_mul w i l, abs_mul, abs_of_pos (gg_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (gg_le_one _)

lemma cellZ_gauge {K a : ℕ} {w : ℕ → ℕ → ℝ} (h00 : w 0 0 = 0) {i l : ℕ} (h : i + l + 1 ≤ a) :
    cellZ K a w i l = gg (i + l + 1) * (rx a (i + l + 1) * tw w (i + 1) (l + 1)
      + rx a (i + l) * (1 + 1 / (4 * ((i : ℝ) + l) ^ 2 - 1)) * tw w i l
      - ly a (kk K i l) * tw w i (l + 1) - ly a (kk K i l + 1) * tw w (i + 1) l) := by
  have e1 : lx a (i + l + 1) * w (i + 1) (l + 1) = gg (i + l + 1) * (rx a (i + l + 1) * tw w (i + 1) (l + 1)) := by
    rw [← tw_mul w (i + 1) (l + 1), show i + 1 + (l + 1) = i + l + 1 + 1 by ring]
    linear_combination tw w (i + 1) (l + 1) * lx_gauge_up (a := a) (show 1 ≤ i + l + 1 by omega) h
  have e2 : lx a (i + l) * w i l =
      gg (i + l + 1) * (rx a (i + l) * (1 + 1 / (4 * ((i : ℝ) + l) ^ 2 - 1)) * tw w i l) := by
    rcases Nat.eq_zero_or_pos (i + l) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
      simp [tw, h00]
    · have := lx_gauge_down (a := a) h0 (by omega)
      push_cast at this
      rw [← tw_mul w i l]
      linear_combination tw w i l * this
  have e3 : w i (l + 1) = gg (i + l + 1) * tw w i (l + 1) := by
    rw [← tw_mul w i (l + 1), show i + (l + 1) = i + l + 1 by ring, mul_comm]
  have e4 : w (i + 1) l = gg (i + l + 1) * tw w (i + 1) l := by
    rw [← tw_mul w (i + 1) l, show i + 1 + l = i + l + 1 by ring, mul_comm]
  unfold cellZ
  rw [e1, e2, e3, e4]; ring

/-- The mixed difference. -/
noncomputable def mix (t : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ := t (i + 1) (l + 1) - t i (l + 1) - t (i + 1) l + t i l

/-- **Equations (19), (20)** in the gauge. -/
lemma mix_le {K a : ℕ} {w : ℕ → ℕ → ℝ} (h00 : w 0 0 = 0) {i l : ℕ} (h : i + l + 1 ≤ a) {δ : ℝ}
    (d1 : |rx a (i + l + 1) - a / 2| ≤ δ) (d2 : |rx a (i + l) - a / 2| ≤ δ)
    (d3 : |ly a (kk K i l) - a / 2| ≤ δ) (d4 : |ly a (kk K i l + 1) - a / 2| ≤ δ) :
    |mix (tw w) i l| ≤ 4 / a * |cellZ K a w i l| + |tw w i l| / |4 * ((i : ℝ) + l) ^ 2 - 1| +
      2 * δ / a * (|tw w (i + 1) (l + 1)| + |tw w i l| + |tw w i (l + 1)| + |tw w (i + 1) l|) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hF := cellZ_gauge (K := K) h00 h
  set g := gg (i + l + 1)
  have hg : 1 / 2 ≤ g := gg_half _
  set t11 := tw w (i + 1) (l + 1)
  set t00 := tw w i l
  set t01 := tw w i (l + 1)
  set t10 := tw w (i + 1) l
  set s := 4 * ((i : ℝ) + l) ^ 2 - 1
  have key : mix (tw w) i l = 2 / a * (cellZ K a w i l / g) - 2 / a * rx a (i + l) * (t00 * (1 / s))
      - 2 / a * ((rx a (i + l + 1) - a / 2) * t11 + (rx a (i + l) - a / 2) * t00
        - (ly a (kk K i l) - a / 2) * t01 - (ly a (kk K i l + 1) - a / 2) * t10) := by
    rw [hF, mul_div_cancel_left₀ _ (by positivity)]
    change t11 - t01 - t10 + t00 = _
    field_simp; ring
  rw [key]
  have b1 : |2 / a * (cellZ K a w i l / g)| ≤ 4 / a * |cellZ K a w i l| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / a), abs_div, abs_of_pos (by positivity : 0 < g)]
    have : |cellZ K a w i l| / g ≤ |cellZ K a w i l| * 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg (cellZ K a w i l)]
    calc _ ≤ 2 / (a : ℝ) * (|cellZ K a w i l| * 2) := by gcongr
      _ = _ := by ring
  have b2 : |2 / a * rx a (i + l) * (t00 * (1 / s))| ≤ |t00| / |s| := by
    rw [abs_mul, abs_mul t00, abs_div, abs_one, abs_of_nonneg (mul_nonneg (by positivity) (rx_nonneg _ _)), mul_one_div]
    refine mul_le_of_le_one_left (by positivity) ?_
    calc 2 / (a : ℝ) * rx a (i + l) ≤ 2 / a * (a / 2) := by gcongr; exact rx_le _ _
      _ = 1 := by field_simp
  have b3 : |2 / a * ((rx a (i + l + 1) - a / 2) * t11 + (rx a (i + l) - a / 2) * t00
        - (ly a (kk K i l) - a / 2) * t01 - (ly a (kk K i l + 1) - a / 2) * t10)| ≤
      2 * δ / a * (|t11| + |t00| + |t01| + |t10|) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / a), mul_div_right_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have q : ∀ {u v : ℝ}, |u| ≤ δ → |u * v| ≤ δ * |v| := fun h => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    have q1 := abs_le.1 (q (v := t11) d1)
    have q2 := abs_le.1 (q (v := t00) d2)
    have q3 := abs_le.1 (q (v := t01) d3)
    have q4 := abs_le.1 (q (v := t10) d4)
    rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2]
  have := abs_le.1 b1; have := abs_le.1 b2; have := abs_le.1 b3
  rw [abs_le]; constructor <;> linarith [(abs_le.1 b1).1, (abs_le.1 b2).1, (abs_le.1 b3).1, (abs_le.1 b1).2, (abs_le.1 b2).2, (abs_le.1 b3).2]

/-- The four deviations on a band `i ≤ C₀ K`. -/
lemma band_dev {Γ : ℝ} {K a C₀ : ℕ} (hw : Win Γ K a) {i l : ℕ} (hi : i + 1 ≤ C₀ * K) (h : (i, l) ∈ cells K a) :
    |rx a (i + l + 1) - a / 2| ≤ (C₀ + 2) ^ 2 * Γ ∧ |rx a (i + l) - a / 2| ≤ (C₀ + 2) ^ 2 * Γ ∧
      |ly a (kk K i l) - a / 2| ≤ (C₀ + 2) ^ 2 * Γ ∧ |ly a (kk K i l + 1) - a / 2| ≤ (C₀ + 2) ^ 2 * Γ := by
  rw [mem_cells] at h
  have ha1 : 1 ≤ a := by omega
  have ha : (0 : ℝ) < a := by exact_mod_cast ha1
  have hir : (i : ℝ) + 1 ≤ C₀ * K := by exact_mod_cast hi
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast h.1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  have hΓ := hw.one
  have hq : ∀ t : ℝ, 0 ≤ t → t ≤ (C₀ + 2) * K → t ^ 2 / a ≤ (C₀ + 2) ^ 2 * Γ := by
    intro t h0 ht
    rw [div_le_iff₀ ha]
    calc t ^ 2 ≤ ((C₀ + 2) * K) ^ 2 := pow_le_pow_left₀ h0 ht 2
      _ = (C₀ + 2 : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
      _ ≤ (C₀ + 2 : ℝ) ^ 2 * (Γ * a) := by gcongr; exact hw.low
      _ = _ := by ring
  have h4 : (4 : ℝ) ≤ (C₀ + 2) ^ 2 * Γ := by nlinarith
  have hx : ∀ n : ℕ, n ≤ i + l + 1 → |rx a n - a / 2| ≤ (C₀ + 2) ^ 2 * Γ := by
    intro n hn
    have hnr : (n : ℝ) ≤ i + l + 1 := by exact_mod_cast hn
    refine dev_of_sq (rx_nonneg _ _) ha ?_
    rw [rx_sq (by omega)]
    have h1 := hq n (Nat.cast_nonneg n) (by nlinarith)
    rw [div_le_iff₀ ha] at h1
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (n : ℝ)]
  have hk0 : 0 ≤ kk K i l := by unfold kk; linarith
  have hy : ∀ t : ℝ, kk K i l ≤ t → t ≤ kk K i l + 1 → |ly a t - a / 2| ≤ (C₀ + 2) ^ 2 * Γ := by
    intro t h1 h2
    have hcap : (K : ℝ) + i + 1 ≤ a + l := by exact_mod_cast h.2.2
    unfold kk at h1 h2 hk0
    refine (ly_dev ha1 (pow_le_pow_left₀ (by linarith) (by linarith) 2)).trans ?_
    have h3 := hq t (by linarith) (by nlinarith)
    have e : t ^ 2 / (2 * a) = t ^ 2 / a / 2 := by field_simp
    rw [e]; linarith
  exact ⟨hx _ le_rfl, hx _ (by omega), hy _ le_rfl (by linarith), hy _ (by linarith) le_rfl⟩

end SquareRootGrowth
