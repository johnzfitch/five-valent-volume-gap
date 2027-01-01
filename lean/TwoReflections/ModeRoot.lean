/-
"Two Reflections at Fixed Common Spin", the quasi-mode: the root of the phase rule for a long grid, and the two blocks of rows for the lower bound.
-/
import TwoReflections.Defs
import TwoReflections.Prediction
import PhaseRule.RuleSep

namespace TwoReflections.Mode

open Filter Topology Set Real PhaseRule PhaseRule.Rule

/-- The root of the phase rule for a record. -/
lemma root_data (S m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in atTop, ∃ p ∈ Ioo (0 : ℝ) 1,
    p * L - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) (q.1 / 2) p = target m dn lam q ∧ |p * L - target m dn lam q| ≤ C * p := by
  obtain ⟨h0, hc, K, hK0, hK⟩ := Rule.phase_facts (triple m dn lam) (q.1 / 2)
  obtain ⟨h0', hc', K', hK0', hK'⟩ := Prediction.primitive_facts (Prediction.continuous_rate (J := S / 2) (by positivity))
  let ψ : ℝ → ℝ := fun p => phase (triple m dn lam) (q.1 / 2) p - 2 * gammaPhase (S / 2) p
  have f0 : ψ 0 = 0 := by simp only [ψ]; unfold gammaPhase; rw [h0, h0']; ring
  have f1 : Continuous ψ := hc.sub (hc'.const_mul 2)
  have f2 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |ψ p' - ψ p| ≤ (K + 2 * K') * |p' - p| := fun p hp p' hp' => by
    have h1 := abs_le.1 (hK p hp p' hp')
    have h2 := abs_le.1 (hK' p hp p' hp')
    simp only [ψ]; unfold gammaPhase
    exact abs_le.2 ⟨by nlinarith [h1.1, h2.2], by nlinarith [h1.2, h2.1]⟩
  refine ⟨K + 2 * K', by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (K + 2 * K' + target m dn lam q)] with L hL
  obtain ⟨p, hp, h1⟩ := root_exists f1 f0 f2 (target_pos q) hL
  exact ⟨p, hp, by simp only [ψ] at h1; linarith, root_bound f0 f2 hp h1⟩

lemma tendsto_rpow_nat {α : ℝ} (hα : 0 < α) : Tendsto (fun M : ℕ => (M : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop

/-- A block of rows of size `M^α`. -/
lemma block_facts {α : ℝ} (h1 : 1 / 2 < α) (h2 : α < 1) (c : ℕ) (D K : ℝ) : ∀ᶠ M : ℕ in atTop, c ≤ ⌈(M : ℝ) ^ α⌉₊ ∧ 2 * √(M : ℝ) ≤ ⌈(M : ℝ) ^ α⌉₊ ∧
    3 * (⌈(M : ℝ) ^ α⌉₊ : ℝ) + 3 * D ≤ M ∧ K * √(3 * ⌈(M : ℝ) ^ α⌉₊ / M) ≤ 1 / 10 ∧ (⌈(M : ℝ) ^ α⌉₊ : ℝ) ≤ 2 * (M : ℝ) ^ α := by
  have t1 := tendsto_rpow_nat (α := α) (by linarith)
  have t2 := tendsto_rpow_nat (α := α - 1 / 2) (by linarith)
  have t3 := tendsto_rpow_nat (α := 1 - α) (by linarith)
  filter_upwards [t1.eventually_ge_atTop (c : ℝ), t1.eventually_ge_atTop 1, t2.eventually_ge_atTop 2, t3.eventually_ge_atTop 12, t3.eventually_ge_atTop (600 * K ^ 2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6 * D), eventually_gt_atTop 0] with M e1 e2 e3 e4 e5 e6 e7
  have hM : (0 : ℝ) < M := by exact_mod_cast e7
  have g1 := Nat.le_ceil ((M : ℝ) ^ α)
  have g2 := (Nat.ceil_lt_add_one (show 0 ≤ (M : ℝ) ^ α by positivity)).le
  have k1 : (M : ℝ) ^ (α - 1 / 2) * √M = (M : ℝ) ^ α := by rw [sqrt_eq_rpow, ← rpow_add hM]; congr 1; ring
  have k2 : (M : ℝ) ^ (1 - α) * (M : ℝ) ^ α = M := by rw [← rpow_add hM, sub_add_cancel, rpow_one]
  have hs : 0 < √(M : ℝ) := sqrt_pos.2 hM
  have g3 : (⌈(M : ℝ) ^ α⌉₊ : ℝ) ≤ 2 * (M : ℝ) ^ α := by linarith
  have hp : 0 < (M : ℝ) ^ α := by positivity
  refine ⟨by exact_mod_cast e1.trans g1, by nlinarith, by nlinarith, ?_, g3⟩
  have g4 : 3 * (⌈(M : ℝ) ^ α⌉₊ : ℝ) / M ≤ 6 / (M : ℝ) ^ (1 - α) := by
    rw [div_le_div_iff₀ hM (by linarith)]
    calc _ ≤ 3 * (2 * (M : ℝ) ^ α) * (M : ℝ) ^ (1 - α) := by gcongr
      _ = 6 * ((M : ℝ) ^ (1 - α) * (M : ℝ) ^ α) := by ring
      _ = _ := by rw [k2]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, sq_sqrt (by positivity)]
  calc _ ≤ K ^ 2 * (6 / (M : ℝ) ^ (1 - α)) := by gcongr
    _ ≤ (1 / 10) ^ 2 := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; linarith

/-- The angle between two blocks of rows. -/
lemma angle {κ C p L T Y : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 4) (hC : 0 < C) (hp : 0 < p) (hT : 0 < T) (t1 : π / 8 ≤ κ * T) (t2 : κ * T ≤ π / 4)
    (h2 : 2 * C ≤ L) (h3 : 2 * T * (2 + C) * 20 ≤ L) (h : |p * L - T| ≤ C * p) (y1 : κ * L - 2 ≤ Y) (y2 : Y ≤ κ * L + 2) : π / 10 ≤ p * Y ∧ p * Y ≤ π / 2 := by
  obtain ⟨e3, e4⟩ := abs_le.1 h
  have hpL : p * L ≤ 2 * T := by linarith [mul_le_mul_of_nonneg_left h2 hp.le]
  have hps : p * (2 + C) ≤ 1 / 20 := by
    have : p * (2 * T * (2 + C) * 20) ≤ 2 * T := (mul_le_mul_of_nonneg_left h3 hp.le).trans hpL
    have h7 : 2 * T * (p * (2 + C) * 20) ≤ 2 * T * 1 := by linarith
    have := le_of_mul_le_mul_left h7 (by positivity)
    linarith
  have hCp : 0 ≤ C * p := by positivity
  have q1 := mul_le_mul_of_nonneg_left y1 hp.le
  have q2 := mul_le_mul_of_nonneg_left y2 hp.le
  have q3 := mul_le_mul_of_nonneg_left e3 hκ0.le
  have q4 := mul_le_mul_of_nonneg_left e4 hκ0.le
  have q5 := mul_le_mul_of_nonneg_right hκ1 hCp
  have hπ3 := Real.pi_gt_three
  constructor <;> linarith

/-- **The root and the two blocks**: all the conditions of `mode_lower` hold for large `M`. -/
theorem blocks (S m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) (c : ℕ) (D K : ℝ) : ∀ᶠ M : ℕ in atTop, ∃ p ∈ Ioo (0 : ℝ) 1,
    p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) (q.1 / 2) p = π * (q.2 + 1 - delta m dn lam q.1 / 2) ∧ ∃ A₁ A₂ : ℕ, c ≤ A₁ ∧ c ≤ A₂ ∧
      2 * √(M : ℝ) ≤ A₁ ∧ 2 * √(M : ℝ) ≤ A₂ ∧ 3 * (A₁ : ℝ) + 3 * D ≤ M ∧ 3 * (A₂ : ℝ) + 3 * D ≤ M ∧ K * √(3 * A₁ / M) ≤ 1 / 10 ∧ K * √(3 * A₂ / M) ≤ 1 / 10 ∧
      ∀ N₁ N₂ : ℝ, A₁ ≤ N₁ → N₁ ≤ 3 * A₁ → A₂ ≤ N₂ → N₂ ≤ 3 * A₂ → π / 10 ≤ p * Real.log (N₂ / N₁) ∧ p * Real.log (N₂ / N₁) ≤ π / 2 := by
  obtain ⟨C, hC, hroot⟩ := root_data S m dn lam q
  have hL : Tendsto (fun M : ℕ => Real.log M) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hj : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  have hδ := delta_le_one (m := m) (dn := dn) (lam := lam) q.1
  have hδ0 : (0 : ℝ) ≤ delta m dn lam q.1 := Nat.cast_nonneg _
  set T := target m dn lam q with hTd
  set κ : ℝ := 1 / (4 * (q.2 + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hπ := Real.pi_pos
  have hκT : π / 8 ≤ κ * T ∧ κ * T ≤ π / 4 := by
    rw [hκ, hTd, target, one_div_mul_eq_div]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [hL.eventually hroot, hL.eventually_ge_atTop (2 * C), hL.eventually_ge_atTop (2 * T * (2 + C) * 20), block_facts (α := 5 / 8) (by norm_num) (by norm_num) c D K,
    block_facts (α := 5 / 8 + κ) (by linarith) (by linarith) c D K, eventually_gt_atTop 0] with M h1 h2 h3 h4 h5 h6
  obtain ⟨p, hp, e1, e2⟩ := h1
  have hM : (0 : ℝ) < M := by exact_mod_cast h6
  refine ⟨p, hp, by rw [e1, hTd, target], _, _, h4.1, h5.1, h4.2.1, h5.2.1, h4.2.2.1, h5.2.2.1, h4.2.2.2.1, h5.2.2.2.1, fun N₁ N₂ a1 a2 a3 a4 => ?_⟩
  have p1 := Nat.le_ceil ((M : ℝ) ^ (5 / 8 : ℝ))
  have p2 := Nat.le_ceil ((M : ℝ) ^ (5 / 8 + κ))
  have p3 := h4.2.2.2.2
  have p4 := h5.2.2.2.2
  have hx : 0 < (M : ℝ) ^ (5 / 8 : ℝ) := by positivity
  have hx' : 0 < (M : ℝ) ^ (5 / 8 + κ) := by positivity
  have n1 : 0 < N₁ := by linarith
  have n2 : 0 < N₂ := by linarith
  have l6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (6 : ℝ) ≤ 2.7 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have l1 : 5 / 8 * Real.log M ≤ Real.log N₁ := by rw [← Real.log_rpow hM]; exact Real.log_le_log hx (by linarith)
  have l2 : (5 / 8 + κ) * Real.log M ≤ Real.log N₂ := by rw [← Real.log_rpow hM]; exact Real.log_le_log hx' (by linarith)
  have l3 : Real.log N₁ ≤ Real.log 6 + 5 / 8 * Real.log M := by
    rw [← Real.log_rpow hM, ← Real.log_mul (by norm_num) hx.ne']; exact Real.log_le_log n1 (by linarith)
  have l4 : Real.log N₂ ≤ Real.log 6 + (5 / 8 + κ) * Real.log M := by
    rw [← Real.log_rpow hM, ← Real.log_mul (by norm_num) hx'.ne']; exact Real.log_le_log n2 (by linarith)
  rw [Real.log_div n2.ne' n1.ne']
  set L := Real.log M
  set Y := Real.log N₂ - Real.log N₁ with hY
  have y1 : κ * L - 2 ≤ Y := by linarith
  have y2 : Y ≤ κ * L + 2 := by linarith
  exact angle hκ0 hκ1 hC hp.1 hT hκT.1 hκT.2 h2 h3 e2 y1 y2

end TwoReflections.Mode
