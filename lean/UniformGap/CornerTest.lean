/-
"A Uniform Volume Gap at Equal Weights", Section 6.2: the hypotheses (30) for the corrected multiplier, and the
last step of the proof of Lemma 6.2 ("Combining the infima").
-/
import UniformGap.CornerFc

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- The number `1 + χ + D₀'/B` with `D₀' = min(A, Q)`. -/
noncomputable def cE (c : Spins) : ℝ := 1 + c.chi + min c.A c.Q / c.B

lemma cE_ge (hc : c.Pairing) : 1 + c.chi ≤ cE c ∧ 2 ≤ cE c := by
  have h1 := one_le_chi hc
  have h2 := (scale_facts hc).1
  have h3 := one_le_Q hc
  have h4 := (pairing_basic hc).1
  have : 0 ≤ min c.A c.Q / c.B := div_nonneg (le_min (by linarith) (by linarith)) (by linarith)
  unfold cE
  constructor <;> linarith

lemma CoeffBound.nonneg {α β : ℝ → ℝ} {i : ℤ × ℤ} {b : ℝ} (h : CoeffBound α β i b) : 0 ≤ b :=
  le_trans (by positivity) h.1

/-- The test (20) from a lower bound `G B K` of `ρ W₋` with `G B₊ ≥ 5 · 10⁻¹³ (1 + χ + D₀'/B) B K`. -/
lemma lowerTest_of (hc : c.Pairing) {α β : ℝ → ℝ} {b : ℤ × ℤ → ℝ} {G : ℝ} (hs : c.TgtSigns α β)
    (hG : 1 / 10 ^ 12 ≤ G) (hGB : 5 / 10 ^ 13 * cE c * (c.B * c.K) ≤ G * c.BP)
    (h : ∀ i ∈ c.low, CoeffBound α β i (b i) ∧ 6 / 10 ^ 7 * c.B ≤ c.W α β i ∧ b i ≤ 6 * ex i ∧
      b i ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤ 25 * 10 ^ 9 * cE c ∧
      G * (c.B * c.K) ≤ c.rho i * c.W α β i) : c.LowerTest (5 * 10 ^ 22) := by
  have hB := (pairing_basic hc).1
  obtain ⟨hA, -, -, -, hK, hK0, -⟩ := scale_facts hc
  have hh := one_le_h hc
  have hQ := one_le_Q hc
  have hB0 : 0 < c.B := by linarith
  have hBK : 0 < c.B * c.K := mul_pos hB0 hK0
  have hG0 : 0 < G := lt_of_lt_of_le (by norm_num) hG
  refine ⟨α, β, b, G * (c.B * c.K), hs, by positivity, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i hi
  have hW : 0 < c.W α β i := lt_of_lt_of_le (by positivity) h2
  obtain ⟨-, hxA, -, -, hxm, -, hw1, -⟩ := low_facts hc hi
  have hm := (pairing_basic hc).2.1
  have hx0 : 0 < ex i := by linarith
  have hρ := low_rho_ge hc hi (t := 1) (by linarith) hw1 hh
  rw [Real.sqrt_one] at hρ
  have hρ' : ex i / 2 ≤ c.rho i := by linarith
  have hρ0 : 0 < c.rho i := by linarith
  have hb0 := h1.nonneg
  refine ⟨h1, hW, h5, ?_, ?_⟩
  · rw [div_le_iff₀ hρ0]
    have e1 : b i ^ 2 ≤ (6 * ex i) ^ 2 := pow_le_pow_left₀ hb0 h3 2
    have e2 : ex i * (ex i / 2) ≤ c.K * c.rho i := mul_le_mul (by linarith) hρ' (by linarith) hK0.le
    have e3 : 1 / 10 ^ 12 * (6 / 10 ^ 7 * c.B) ≤ G * c.W α β i :=
      mul_le_mul hG h2 (by positivity) hG0.le
    have e4 : 1 / 10 ^ 12 * (6 / 10 ^ 7 * c.B) * (ex i * (ex i / 2)) ≤
        G * c.W α β i * (c.K * c.rho i) := mul_le_mul e3 e2 (by positivity) (by positivity)
    calc c.B ^ 2 * b i ^ 2 ≤ c.B ^ 2 * (6 * ex i) ^ 2 := by gcongr
      _ ≤ 5 * 10 ^ 22 * c.B * (1 / 10 ^ 12 * (6 / 10 ^ 7 * c.B) * (ex i * (ex i / 2))) := by
          have : 0 ≤ c.B ^ 2 * ex i ^ 2 := by positivity
          linarith
      _ ≤ 5 * 10 ^ 22 * c.B * (G * c.W α β i * (c.K * c.rho i)) := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity)] at h4
    calc c.B ^ 2 * b i ^ 2 * c.N i = c.B ^ 2 * (b i ^ 2 * c.N i) := by ring
      _ ≤ c.B ^ 2 * (25 * 10 ^ 9 * cE c * (c.K ^ 2 * c.W α β i)) := by gcongr
      _ = 5 * 10 ^ 22 * (c.B * c.K) * c.W α β i * (5 / 10 ^ 13 * cE c * (c.B * c.K)) := by ring
      _ ≤ 5 * 10 ^ 22 * (c.B * c.K) * c.W α β i * (G * c.BP) := by gcongr
      _ = _ := by ring

/-- A lower bound for `B₊`. -/
lemma BP_ge (hc : c.Pairing) {t : ℝ} (h1 : t ≤ c.A) (h2 : t ≤ c.h)
    (h3 : t ≤ max 1 (max (c.n + 1 / 2) (c.A - c.h))) : c.B * c.K / 192 * √t ≤ c.BP := by
  have hB := (pairing_basic hc).1
  have hK0 := (scale_facts hc).2.2.2.2.2.1
  have hBK : 0 < c.B * c.K := mul_pos (by linarith) hK0
  unfold Spins.BP
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_min h1 (le_min h2 h3))) (by positivity)

/-! ### The corrected multiplier -/

/-- The addition does not occur when `h ≥ A - R₀/4`. -/
lemma not_shift (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) : ¬ c.ShiftCond := by
  rintro ⟨-, h1, h2⟩
  obtain ⟨hB, h4, h27, h5, h6⟩ := hq.facts hc
  obtain ⟨hA, hBA, -, -, -, -, hP⟩ := scale_facts hc
  have hH : 0 < c.H := by
    have := one_le_h hc
    have e1 : c.h = c.J + 1 / 2 := rfl
    have e2 : c.H = c.J + 1 := rfl
    linarith
  have h7 : c.A / 2 * (c.A / 2) ≤ c.h * c.Q :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- The signs at the exterior for the corrected multiplier. -/
lemma cut_signs (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {α β : ℝ → ℝ} (h : c.TgtSigns α β) :
    c.TgtSigns α (fun d => β d - cutF q (c.J - d)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨-, h5, h27, h6, -⟩ := hq.facts hc
  have hhJ : c.h = c.J + 1 / 2 := rfl
  refine ⟨h1, ?_, h3, fun d hd1 hd2 => ?_⟩
  · simp only
    rw [h2, cutF_eq_zero (by linarith), sub_zero]
  · have := cutF_nonneg (by linarith [hq.two_lt] : 0 ≤ q) (c.J - d)
    linarith [h4 d hd1 hd2]

/-- The coefficient bound for the corrected multiplier. -/
lemma cut_coeff {q : ℝ} (hq : 0 ≤ q) {α β : ℝ → ℝ} {i : ℤ × ℤ} {b : ℝ} (h : CoeffBound α β i b) :
    CoeffBound α (fun d => β d - cutF q (c.J - d)) i (b + cutF q (c.J - ed i - 1)) := by
  have key : ∀ d, ed i - 1 ≤ d → d ≤ ed i + 1 →
      |β d - cutF q (c.J - d)| ≤ |β d| + cutF q (c.J - ed i - 1) := by
    intro d h1 h2
    have h3 := cutF_nonneg hq (c.J - d)
    have h4 := cutF_anti hq (by linarith : c.J - ed i - 1 ≤ c.J - d)
    calc _ ≤ |β d| + |cutF q (c.J - d)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg h3]; linarith
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 := key (ed i + 1) (by linarith) le_rfl
  have k2 := key (ed i - 1) le_rfl (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

/-- `ρ W₋ ≥ 2 · 10⁻¹⁰ (1 + χ) B K` everywhere after the correction. -/
lemma cut_gain (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h)) {q : ℝ}
    (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low) {α β : ℝ → ℝ}
    (hW1 : 6 / 10 ^ 7 * c.B ≤ c.W α β i) (hW2 : ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ c.W α β i)
    (hW3 : ex i ≤ c.A / 8 → c.A ^ 4 / (512 * ex i ^ 3) ≤ c.W α β i) :
    2 / 10 ^ 10 * (1 + c.chi) * (c.B * c.K) ≤
      c.rho i * c.W α (fun d => β d - cutF q (c.J - d)) i := by
  have hWW := W_le_cut hc hq hi α β
  obtain ⟨-, -, -, -, hxm, -, hw1, htri, hd, hdx, -⟩ := low_facts hc hi
  have hhJ : c.h = c.J + 1 / 2 := rfl
  obtain ⟨hB, h4, h27, h5, h6⟩ := hq.facts hc
  obtain ⟨hA, -, -, -, -, hK0, -⟩ := scale_facts hc
  have hq0 : 0 < q := by linarith [hq.two_lt]
  have he : c.J - ed i ≤ 2 * ew i - 1 := by linarith
  rcases le_or_gt (q ^ 2 / 4) (ew i) with hw | hw
  · exact gain_chi hc hh hQ hi (hW1.trans hWW) (fun h => (hW2 h).trans hWW)
      (fun h => (hW3 h).trans hWW) (by rw [show √c.B / 128 = q ^ 2 / 4 by rw [hq.sq]; ring]; exact hw)
  · have hact : c.J - ed i < q ^ 2 + 1 := by linarith
    obtain ⟨-, -, h3⟩ := active_facts hc hq hi hact
    have hg := gain_active hc hq hi hact α β
    have hs := cutF_slope (q := q) (b := c.J - ed i) hq0 (by linarith) he hw.le
    have hρ := low_rho_ge hc hi (t := ew i) (by linarith) le_rfl (by linarith)
    have hK := (K_le hc hh hQ).1
    have hB0 : 0 < c.B := by linarith [(pairing_basic hc).1]
    have hV : 0 ≤ Vst c i := sq_nonneg _
    have hf := cutF_anti hq0.le (by linarith : c.J - ed i - 1 ≤ c.J - ed i + 1)
    have hf' : 0 ≤ (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 := by linarith
    generalize (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 = f' at *
    have g1 : f' * c.B / 4 ≤ c.W α (fun d => β d - cutF q (c.J - d)) i := by
      have := mul_nonneg hf' hV
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 10 ^ 7) hB0.le]
    have g2 : c.K / 52 * √(ew i) ≤ c.rho i := le_trans (by gcongr; linarith) hρ
    have g3 : c.K / 52 * √(ew i) * (f' * c.B / 4) ≤
        c.rho i * c.W α (fun d => β d - cutF q (c.J - d)) i :=
      mul_le_mul g2 g1 (by positivity) (le_trans (by positivity) g2)
    refine le_trans ?_ g3
    obtain ⟨t, ht, ht4, ht2, ht'⟩ := exists_fourth hc
    have hχ := (chi_bounds_aux hc).2
    rw [ht'] at hχ
    have htq : t ≤ 6 * q := by
      refine le_of_sq_le_sq ?_ (by linarith)
      have := hq.sq
      rw [ht2] at this
      nlinarith
    have hBK : 0 < c.B * c.K := mul_pos hB0 hK0
    calc 2 / 10 ^ 10 * (1 + c.chi) * (c.B * c.K) ≤ q / 624 * (c.B * c.K) :=
          mul_le_mul_of_nonneg_right (by linarith) hBK.le
      _ = q / 3 * (c.B * c.K / 208) := by ring
      _ ≤ f' * √(ew i) * (c.B * c.K / 208) := by gcongr
      _ = _ := by ring

/-- The third hypothesis of (30) after the correction, with `2.5 · 10¹⁰`. -/
lemma cut_ratio (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    {α β : ℝ → ℝ} {b : ℝ} (hW1 : 6 / 10 ^ 7 * c.B ≤ c.W α β i)
    (hr : b ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤ 10 ^ 10 * cE c) :
    (b + cutF q (c.J - ed i - 1)) ^ 2 * c.N i /
      (c.K ^ 2 * c.W α (fun d => β d - cutF q (c.J - d)) i) ≤ 25 * 10 ^ 9 * cE c := by
  have hWW := W_le_cut hc hq hi α β
  have hB := (pairing_basic hc).1
  obtain ⟨hA, hBA, -, -, hK, hK0, -⟩ := scale_facts hc
  have hh := one_le_h hc
  have hQ := one_le_Q hc
  have hE := (cE_ge hc).2
  have hW : 0 < c.W α β i := lt_of_lt_of_le (by linarith) hW1
  have hW' := hW.trans_le hWW
  rw [div_le_iff₀ (by positivity)] at hr ⊢
  rcases lt_or_ge (c.J - ed i) (q ^ 2 + 1) with hact | hact
  · have hN := N₀_active hc hq hi hact
    rw [← N_eq_N₀ (not_shift hc hq)] at hN
    have hN0 : 0 ≤ c.N i := nbrCost_nonneg _ _
    have hg := gain_active hc hq hi hact α β
    obtain ⟨hB', h4, -⟩ := hq.facts hc
    have hq0 : 0 < q := by linarith [hq.two_lt]
    obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := low_facts hc hi
    have h5 := cutF_avg (q := q) (b := c.J - ed i) (by linarith [hq.two_lt]) (by linarith)
    have h6 := cutF_nonneg hq0.le (c.J - ed i - 1)
    have h7 := cutF_nonneg hq0.le (c.J - ed i + 1)
    have h8 := cutF_anti hq0.le (by linarith : c.J - ed i - 1 ≤ c.J - ed i + 1)
    have h9 := cutF_le hq0.le (c.J - ed i - 1)
    have hf' : 0 ≤ (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 := by linarith
    have h10 : cutF q (c.J - ed i - 1) ≤
        4 * q ^ 2 * ((cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2) := by linarith
    generalize (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 = f' at *
    generalize cutF q (c.J - ed i - 1) = g at *
    generalize c.W α (fun d => β d - cutF q (c.J - d)) i = W' at *
    generalize c.W α β i = W at *
    have e1 : g ^ 2 ≤ c.B / 256 * f' := by
      calc g ^ 2 = g * g := by ring
        _ ≤ q ^ 2 * (4 * q ^ 2 * f') := mul_le_mul h9 h10 h6 (by positivity)
        _ = _ := by rw [hB']; ring
    have e2 : g ^ 2 * c.N i ≤ c.B / 256 * f' * (5 * 10 ^ 4 * (c.B + Vst c i)) :=
      mul_le_mul e1 hN hN0 (by positivity)
    have e3 : c.B / 256 * f' * (5 * 10 ^ 4 * (c.B + Vst c i)) ≤ 1000 * (c.B * W') := by
      have := mul_le_mul_of_nonneg_left (by linarith : f' * (c.B + Vst c i) / 4 ≤ W')
        (by linarith : 0 ≤ c.B)
      nlinarith [mul_pos (by linarith : 0 < c.B) hW']
    have e4 : c.B ≤ 2 * c.K ^ 2 := by nlinarith
    have e5 : c.B * W' ≤ cE c * (c.K ^ 2 * W') := by
      have : 0 ≤ c.K ^ 2 * W' := by positivity
      nlinarith
    have e6 : (b + g) ^ 2 * c.N i ≤ (2 * b ^ 2 + 2 * g ^ 2) * c.N i :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (b - g)]) hN0
    have e7 : cE c * (c.K ^ 2 * W) ≤ cE c * (c.K ^ 2 * W') := by gcongr
    have e8 : 0 ≤ cE c * (c.K ^ 2 * W') := by positivity
    linarith
  · have h0 : cutF q (c.J - ed i - 1) = 0 := cutF_eq_zero (by linarith)
    rw [W_inactive hact, h0, add_zero]
    have : 0 ≤ cE c * (c.K ^ 2 * c.W α β i) := by positivity
    linarith

end UniformGap
