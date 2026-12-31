/-
"Square-root growth on the half-step family", Section 7: the parameters of the transport, the mesh and its cut-off.
All parameters are powers of one number `q`: the wave number is damped by `ε = q⁻¹²`, the cut-off has the length
`X = q⁶⁰` in `T = (U / K R)²`, and the rows go up to `4 S` with `S ≈ K R q³⁰`.
-/
import SquareRootGrowth.GrowthCols

namespace SquareRootGrowth

open Finset UniformGap

/-- The regime where the two walls are far enough from each other for the transport. -/
structure Reg (Γ : ℝ) (K a R : ℕ) (q : ℝ) : Prop where
  Γ1 : 1 ≤ Γ
  win : Win Γ K a
  big : 1000 * Γ ^ 4 ≤ q
  qR : q ^ 120 ≤ R
  RK : (R : ℝ) ^ 2 ≤ K * q ^ 8

noncomputable def Sz (K R : ℕ) (q : ℝ) : ℕ := ⌈(K : ℝ) * R * q ^ 30⌉₊

/-- The mesh. -/
noncomputable def et (K R s : ℕ) : ℝ := 4 * VV K (K * R + s) / (K * R : ℝ) ^ 2
noncomputable def ta (K R s : ℕ) : ℝ := ∑ j ∈ range s, et K R j

section
variable {Γ q : ℝ} {K a R : ℕ}

namespace Reg
variable (h : Reg Γ K a R q)
include h

lemma q1000 : 1000 ≤ q := by
  have := one_le_pow₀ (n := 4) h.Γ1; linarith [h.big]
lemma q1 : 1 ≤ q := by linarith [h.q1000]
lemma q0 : 0 < q := by linarith [h.q1000]
lemma K0 : (1 : ℝ) ≤ K := by exact_mod_cast h.win.K1
lemma pw {m n : ℕ} (hmn : m ≤ n) : q ^ m ≤ q ^ n := pow_le_pow_right₀ h.q1 hmn
lemma qRn {n : ℕ} (hn : n ≤ 120) : q ^ n ≤ R := (h.pw hn).trans h.qR
lemma R1 : (1 : ℝ) ≤ R := by have := h.qRn (n := 0) (by omega); simpa using this
lemma R1' : 1 ≤ R := by exact_mod_cast h.R1
lemma J1 : (1 : ℝ) ≤ K * R := one_le_mul_of_one_le_of_one_le h.K0 h.R1

omit h in
lemma S_low : (K : ℝ) * R * q ^ 30 ≤ Sz K R q := Nat.le_ceil _
lemma S_up : (Sz K R q : ℝ) ≤ 2 * (K * R * q ^ 30) := by
  have h1 : (1 : ℝ) ≤ K * R * q ^ 30 := one_le_mul_of_one_le_of_one_le h.J1 (one_le_pow₀ h.q1)
  have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ K * R * q ^ 30)).le
  unfold Sz; linarith
lemma S1 : 1 ≤ Sz K R q := by
  have h1 : (1 : ℝ) ≤ K * R * q ^ 30 := one_le_mul_of_one_le_of_one_le h.J1 (one_le_pow₀ h.q1)
  exact_mod_cast h1.trans S_low

lemma V_up {s : ℕ} (hs : s ≤ 4 * Sz K R q) : VV K (K * R + s) ≤ 20 * (K * R * q ^ 30) := by
  have h1 : (1 : ℝ) ≤ q ^ 30 := one_le_pow₀ h.q1
  have h2 : (K : ℝ) ≤ K * R := le_mul_of_one_le_right (by linarith [h.K0]) h.R1
  have h3 : (K : ℝ) * R ≤ K * R * q ^ 30 := le_mul_of_one_le_right (by linarith [h.J1]) h1
  have h4 : (s : ℝ) ≤ 4 * Sz K R q := by exact_mod_cast hs
  have := h.S_up; have := h.J1
  unfold VV; push_cast; linarith

/-- `K ≥ R² q⁻⁸`, and `R` beats the constants. -/
lemma JqK {n : ℕ} (hn : n ≤ 110) {c : ℝ} (hc : c ≤ q) : c * (R * q ^ n) ≤ K := by
  have hR := h.R1
  have hq8 : 0 < q ^ 8 := pow_pos h.q0 8
  refine le_of_mul_le_mul_right ?_ hq8
  calc c * (R * q ^ n) * q ^ 8 ≤ q * (R * q ^ n) * q ^ 8 := by have := h.q0; gcongr
    _ = R * q ^ (n + 9) := by ring
    _ ≤ R * R := mul_le_mul_of_nonneg_left (h.qRn (by omega)) (by linarith)
    _ = (R : ℝ) ^ 2 := by ring
    _ ≤ _ := h.RK

lemma cΓ {c : ℝ} (hc : c ≤ 1000) {n : ℕ} (hn : n ≤ 4) : c * Γ ^ n ≤ q := by
  refine le_trans ?_ h.big
  have : Γ ^ n ≤ Γ ^ 4 := pow_le_pow_right₀ h.Γ1 hn
  have h0 : 0 ≤ Γ ^ n := pow_nonneg (by linarith [h.Γ1]) n
  exact mul_le_mul hc this h0 (by norm_num)

lemma V_a {s : ℕ} (hs : s ≤ 4 * Sz K R q) : 2 * VV K (K * R + s) ≤ a := by
  have h1 := h.V_up hs
  have h2 := h.JqK (n := 30) (c := 40 * Γ ^ 1) (by omega) (h.cΓ (by norm_num) (by norm_num))
  have h3 := h.win.low
  have hΓ : 0 < Γ := by linarith [h.Γ1]
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith [h.K0] : (0 : ℝ) ≤ K)
  refine le_of_mul_le_mul_left (le_trans ?_ h3) hΓ
  calc Γ * (2 * VV K (K * R + s)) ≤ Γ * (2 * (20 * (K * R * q ^ 30))) := by gcongr
    _ = K * (40 * Γ ^ 1 * (R * q ^ 30)) := by ring
    _ ≤ _ := h4.trans (le_of_eq (by ring))

omit h in
lemma _root_.SquareRootGrowth.et_pos (h : Reg Γ K a R q) (s : ℕ) : 0 < et K R s := by
  have := h.J1; have := VV_pos K (K * R + s)
  unfold et; positivity

lemma V_low (s : ℕ) : 2 * ((K : ℝ) * R) + 1 ≤ VV K (K * R + s) := by
  have := h.K0; unfold VV; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

lemma et_inv (s : ℕ) : 1 / et K R s ≤ K * R / 8 := by
  have hJ := h.J1; have hV := h.V_low s
  unfold et
  rw [one_div_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

lemma et_low (s : ℕ) : 8 / (K * R : ℝ) ≤ et K R s := by
  have hJ := h.J1; have hV := h.V_low s
  unfold et
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma et_up {s : ℕ} (hs : s ≤ 4 * Sz K R q) : et K R s ≤ 80 * q ^ 30 / (K * R) := by
  have hJ := h.J1
  unfold et
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  calc _ ≤ 4 * (20 * (K * R * q ^ 30)) * (K * R) := by have := h.V_up hs; gcongr
    _ = _ := by ring

lemma ta_eq (s : ℕ) : ta K R s = 4 * s * (s + (K + 2 * (K * R) - 1 / 2)) / (K * R : ℝ) ^ 2 := by
  induction s with
  | zero => simp [ta]
  | succ s ih =>
    have hJ : ((K : ℝ) * R) ^ 2 ≠ 0 := by have := h.J1; positivity
    unfold ta at *
    rw [sum_range_succ, ih]; unfold et VV; push_cast
    rw [← add_div]; congr 1; ring

omit h in
lemma _root_.SquareRootGrowth.ta_succ (s : ℕ) : ta K R (s + 1) = ta K R s + et K R s := sum_range_succ _ _

lemma ta_mono {s t : ℕ} (hst : s ≤ t) : ta K R s ≤ ta K R t :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hst) fun j _ _ => (et_pos h j).le

lemma ta_nonneg (s : ℕ) : 0 ≤ ta K R s := sum_nonneg fun j _ => (et_pos h j).le

lemma ta_far {s : ℕ} (hs : Sz K R q ≤ s) : 2 * q ^ 60 ≤ ta K R s := by
  have hJ := h.J1; have hK := h.K0
  have h1 : (K : ℝ) * R * q ^ 30 ≤ s := S_low.trans (by exact_mod_cast hs)
  have h0 : 0 ≤ (K : ℝ) * R * q ^ 30 := by have := h.q0; positivity
  rw [h.ta_eq, le_div_iff₀ (by positivity)]
  have h2 : ((K : ℝ) * R * q ^ 30) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 0 ≤ (s : ℝ) * (K + 2 * (K * R) - 1 / 2) := mul_nonneg (Nat.cast_nonneg s) (by linarith)
  nlinarith

lemma ta_gap {m : ℕ} (hm : 2 * Sz K R q ≤ m) : 4 * q ^ 60 ≤ ∑ i ∈ Ico (Sz K R q) m, et K R i := by
  have hJ := h.J1; have hK := h.K0
  have h1 : (K : ℝ) * R * q ^ 30 ≤ Sz K R q := S_low
  have h0 : 0 ≤ (K : ℝ) * R * q ^ 30 := by have := h.q0; positivity
  rw [sum_Ico_eq_sub _ (by omega)]
  change _ ≤ ta K R m - ta K R (Sz K R q)
  refine le_trans ?_ (sub_le_sub_right (h.ta_mono hm) _)
  rw [h.ta_eq, h.ta_eq, ← sub_div, le_div_iff₀ (by positivity)]
  push_cast
  set S : ℝ := (Sz K R q : ℝ)
  have h2 : ((K : ℝ) * R * q ^ 30) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 0 ≤ S * (K + 2 * (K * R) - 1 / 2) := mul_nonneg (h0.trans h1) (by linarith)
  nlinarith

lemma ta_near {s : ℕ} (hs : s ≤ K * R) : ta K R s ≤ 16 := by
  have hJ := h.J1; have hK := h.K0
  have h1 : (s : ℝ) ≤ K * R := by exact_mod_cast hs
  have h2 : (K : ℝ) ≤ K * R := le_mul_of_one_le_right (by linarith) h.R1
  rw [h.ta_eq, div_le_iff₀ (by positivity)]
  have h3 : (s : ℝ) * (s + (K + 2 * (K * R) - 1 / 2)) ≤ (K * R) * (4 * (K * R)) :=
    mul_le_mul h1 (by linarith) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]) (by linarith)
  nlinarith

end Reg

/-- The cut-off. -/
noncomputable def ze (K R : ℕ) (q : ℝ) (s : ℕ) : ℝ := max 0 (min 1 (2 - ta K R s / q ^ 60))

lemma ze_cut (h : Reg Γ K a R q) {m : ℕ} (hm : Sz K R q ≤ m) : Cut m (Sz K R q) (et K R) (ze K R q) (q ^ 60) := by
  have hX : 0 < q ^ 60 := pow_pos h.q0 60
  have hs : ∀ s, ta K R (s + 1) / q ^ 60 = ta K R s / q ^ 60 + et K R s / q ^ 60 := fun s => by
    rw [ta_succ, add_div]
  have he : ∀ s, 0 < et K R s / q ^ 60 := fun s => div_pos (et_pos h s) hX
  refine ⟨hm, fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold ze; rw [hs]
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith [he i]))
  · unfold ze; rw [hs]
    have := he i
    rcases max_cases 0 (min 1 (2 - ta K R i / q ^ 60)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases 0 (min 1 (2 - (ta K R i / q ^ 60 + et K R i / q ^ 60))) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases 1 (2 - ta K R i / q ^ 60) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases min_cases 1 (2 - (ta K R i / q ^ 60 + et K R i / q ^ 60)) with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> linarith
  · unfold ze
    have h1 : 2 ≤ ta K R i / q ^ 60 := by rw [le_div_iff₀ hX]; exact h.ta_far hi
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma ze_one (h : Reg Γ K a R q) {s : ℕ} (hs : s ≤ K * R) : ze K R q s = 1 := by
  have hX : 16 ≤ q ^ 60 := by
    have := h.pw (m := 1) (n := 60) (by omega); rw [pow_one] at this; linarith [h.q1000]
  have h1 : ta K R s / q ^ 60 ≤ 1 := by
    rw [div_le_one (by linarith)]; exact (h.ta_near hs).trans hX
  unfold ze; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one

/-- The weight for the low frequencies. -/
noncomputable def om (K R : ℕ) (q : ℝ) (s : ℕ) : ℝ := 1 / √(1 + 1 / q ^ 12 * ta K R s)

lemma om_facts (h : Reg Γ K a R q) :
    (∀ s, 0 ≤ om K R q s) ∧ (∀ s, 1 / q ^ 12 * et K R s ≤ 1 → om K R q s * (1 - 1 / q ^ 12 * et K R s / 2) ≤ om K R q (s + 1)) ∧
    (∀ s, om K R q s * et K R s ≤ 32 * q ^ 6 / (K * R)) ∧ (∀ s ≤ K * R, 1 / 4 ≤ om K R q s) := by
  have hq := h.q0
  have hJ := h.J1
  have hq12 : 0 < q ^ 12 := pow_pos hq 12
  have hx : ∀ s, 1 ≤ 1 + 1 / q ^ 12 * ta K R s := fun s => by
    have := h.ta_nonneg s; have : 0 ≤ 1 / q ^ 12 * ta K R s := by positivity
    linarith
  refine ⟨fun s => by unfold om; positivity, fun s hε => ?_, fun s => ?_, fun s hs => ?_⟩
  · unfold om
    have he : 0 < 1 / q ^ 12 * et K R s := mul_pos (by positivity) (et_pos h s)
    have he1 := hε
    have hxs := hx s
    rw [ta_succ, mul_add, ← add_assoc]
    set x := 1 + 1 / q ^ 12 * ta K R s
    set e := 1 / q ^ 12 * et K R s
    rw [one_div_mul_eq_div, div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)), one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : 0 ≤ e * (x - 1) * (1 - e / 4) := by
      have : 0 ≤ 1 - e / 4 := by linarith
      have : 0 ≤ x - 1 := by linarith
      positivity
    have h2 : 0 ≤ e ^ 2 * (3 - e) := by
      have : 0 ≤ 3 - e := by linarith
      positivity
    nlinarith
  · unfold om
    have hxs := hx s
    have hsx : 0 < √(1 + 1 / q ^ 12 * ta K R s) := Real.sqrt_pos.2 (by linarith)
    rw [one_div_mul_eq_div, div_le_div_iff₀ hsx (by linarith)]
    unfold et
    have hU : (VV K (K * R + s) - 1) ^ 2 = (K * R : ℝ) ^ 2 * ta K R s + (K + 2 * (K * R) - 1 / 2) ^ 2 := by
      rw [h.ta_eq, mul_div_cancel₀ _ (by positivity)]; unfold VV; push_cast; ring
    have h2 : (K : ℝ) ≤ K * R := le_mul_of_one_le_right (by linarith [h.K0]) h.R1
    have h3 : VV K (K * R + s) - 1 ≤ 4 * (K * R) * q ^ 6 * √(1 + 1 / q ^ 12 * ta K R s) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [hU, mul_pow (4 * (K * R : ℝ) * q ^ 6), Real.sq_sqrt (by linarith)]
      have h4 : (K + 2 * (K * R) - 1 / 2 : ℝ) ^ 2 ≤ (4 * (K * R)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [h.K0]) (by linarith) 2
      have h5 : (1 : ℝ) ≤ q ^ 12 := one_le_pow₀ h.q1
      have e : (4 * (K * R : ℝ) * q ^ 6) ^ 2 * (1 + 1 / q ^ 12 * ta K R s) =
          16 * (K * R) ^ 2 * q ^ 12 + 16 * (K * R) ^ 2 * ta K R s := by field_simp; ring
      rw [e]
      have h6 : 16 * (K * R : ℝ) ^ 2 * 1 ≤ 16 * (K * R) ^ 2 * q ^ 12 := by gcongr
      have h7 : 0 ≤ (K * R : ℝ) ^ 2 * ta K R s := mul_nonneg (by positivity) (h.ta_nonneg s)
      linarith
    have h4 : VV K (K * R + s) ≤ 2 * (VV K (K * R + s) - 1) := by linarith [h.V_low s]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 4 * VV K (K * R + s) * (K * R) ≤ 4 * (2 * (4 * (K * R) * q ^ 6 * √(1 + 1 / q ^ 12 * ta K R s))) * (K * R) := by
          gcongr; linarith
      _ = _ := by ring
  · unfold om
    have h1 : (1 + 1 / q ^ 12 * ta K R s) ≤ 16 := by
      have h2 := h.ta_near hs
      have h3 : 1000 ≤ q ^ 12 := by
        have := h.pw (m := 1) (n := 12) (by omega); rw [pow_one] at this; linarith [h.q1000]
      have h4 : 1 / q ^ 12 * ta K R s ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hq12]; linarith
      linarith
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith [hx s])) ?_
    calc √(1 + 1 / q ^ 12 * ta K R s) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 4 := Real.sqrt_sq (by norm_num)

end

end SquareRootGrowth
