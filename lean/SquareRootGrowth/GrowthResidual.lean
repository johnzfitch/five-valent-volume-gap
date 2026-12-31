/-
"Square-root growth on the half-step family", Section 7: the residual of the transport equation.
-/
import SquareRootGrowth.GrowthMesh

namespace SquareRootGrowth

open Finset UniformGap

/-- The rate of the transport from column to column. -/
noncomputable def muu (K a R : ℕ) : ℝ := (K : ℝ) ^ 3 * R ^ 2 / (8 * a ^ 2)

/-- The residual. -/
noncomputable def rh (K a R : ℕ) (w : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ :=
  ((fc K (K * R) w n (s + 1) - fc K (K * R) w n s) - (fc K (K * R) w (n + 1) (s + 1) - fc K (K * R) w (n + 1) s)) /
    et K R s - muu K a R * (Me (fc K (K * R) w n) s + Me (fc K (K * R) w (n + 1)) s)

/-- The range of columns `n₁, …, n₁ + N`. -/
structure Rng (K R : ℕ) (q : ℝ) (n₁ N : ℕ) : Prop where
  N1 : 1 ≤ N
  long : (K : ℝ) * q ^ 36 ≤ N * R ^ 2
  short : ((n₁ : ℝ) + N + 1) * R ^ 2 ≤ 8 * K * q ^ 36
  half : 2 * (n₁ + N + 1) ≤ K
  harm : ∑ j ∈ range N, 1 / ((n₁ : ℝ) + j + 1) ≤ q ^ 43

section
variable {Γ q C F : ℝ} {K a R n₁ N : ℕ} {w : ℕ → ℕ → ℝ}

namespace Reg
variable (h : Reg Γ K a R q)
include h

lemma a_low : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
  calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
    _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) h.win.low 2
    _ = _ := by ring

lemma a0 : (0 : ℝ) < a := by
  have := h.V_a (s := 0) (by omega); have := VV_pos K (K * R + 0); linarith

lemma d1_le {s : ℕ} (hs : s ≤ 4 * Sz K R q) : d1 Γ K a (K * R + s) ≤ q ^ 61 * R ^ 2 / K ^ 2 := by
  have hK := h.K0; have hq := h.q0; have ha := h.a0; have hR := h.R1
  have hΓ := h.Γ1
  have hV := h.V_up hs
  unfold d1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : VV K (K * R + s) ^ 2 ≤ 400 * (K ^ 2 * R ^ 2 * q ^ 60) := by
    calc _ ≤ (20 * (K * R * q ^ 30)) ^ 2 := pow_le_pow_left₀ (VV_pos _ _).le hV 2
      _ = _ := by ring
  have h2 : 2 * Γ * a ≤ 2 * Γ ^ 2 * (K ^ 2 * R ^ 2 * q ^ 60) := by
    calc 2 * Γ * a ≤ 2 * Γ * (Γ * K ^ 2) := by gcongr; exact h.win.up
      _ = 2 * Γ ^ 2 * (K ^ 2 * 1 * 1) := by ring
      _ ≤ _ := by gcongr <;> [exact one_le_pow₀ hR; exact one_le_pow₀ h.q1]
  have h3 : 400 * Γ ^ 2 + 2 * Γ ^ 4 ≤ q := by
    have : Γ ^ 2 ≤ Γ ^ 4 := pow_le_pow_right₀ hΓ (by norm_num)
    have : 0 ≤ Γ ^ 4 := by positivity
    linarith [h.big]
  have h4 := h.a_low
  calc _ ≤ (400 * (K ^ 2 * R ^ 2 * q ^ 60) + 2 * Γ ^ 2 * (K ^ 2 * R ^ 2 * q ^ 60)) * K ^ 2 := by gcongr
    _ = (400 + 2 * Γ ^ 2) * (R ^ 2 * q ^ 60) * K ^ 4 := by ring
    _ ≤ (400 + 2 * Γ ^ 2) * (R ^ 2 * q ^ 60) * (Γ ^ 2 * a ^ 2) := by gcongr
    _ = (400 * Γ ^ 2 + 2 * Γ ^ 4) * (R ^ 2 * q ^ 60 * a ^ 2) := by ring
    _ ≤ q * (R ^ 2 * q ^ 60 * a ^ 2) := by gcongr
    _ = _ := by ring

lemma d1_half {s : ℕ} (hs : s ≤ 4 * Sz K R q) : VV K (K * R + s) ^ 2 + 2 * Γ * a ≤ a ^ 2 / 2 := by
  have hK := h.K0; have ha := h.a0
  have h1 := h.d1_le hs
  have h2 : q ^ 61 * R ^ 2 / K ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h3 := h.JqK (n := 61) (c := 2) (by omega) (by linarith [h.q1000])
    have h4 : (1 : ℝ) ≤ q ^ 61 := one_le_pow₀ h.q1
    have hR := h.R1
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    have h6 : q ^ 61 * (R : ℝ) ^ 2 ≤ q ^ 61 * R ^ 2 * q ^ 61 := le_mul_of_one_le_right (by positivity) h4
    nlinarith
  have h3 := h1.trans h2
  unfold d1 at h3
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

lemma d2_le {s n : ℕ} (hs : s ≤ 4 * Sz K R q) (hn : ((n : ℝ) + 1) * R ^ 2 ≤ 8 * K * q ^ 36) :
    d2 Γ K a (K * R + s) n ≤ q ^ 2 / K ^ 2 := by
  have hK := h.K0; have hq := h.q0; have ha := h.a0; have hR := h.R1
  have hΓ := h.Γ1
  have hV := h.V_up hs
  have hVp := VV_pos K (K * R + s)
  have hd := h.d1_le hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t1 : (2 * (n : ℝ) + 4) * VV K (K * R + s) ≤ K ^ 2 := by
    have h1 : (2 * (n : ℝ) + 4) * VV K (K * R + s) * R ≤ K ^ 2 * R := by
      calc _ ≤ (4 * ((n : ℝ) + 1)) * (20 * (K * R * q ^ 30)) * R := by gcongr; linarith
        _ = 80 * K * q ^ 30 * (((n : ℝ) + 1) * R ^ 2) := by ring
        _ ≤ 80 * K * q ^ 30 * (8 * K * q ^ 36) := by gcongr
        _ = 640 * (K ^ 2 * q ^ 66) := by ring
        _ ≤ q * (K ^ 2 * q ^ 66) := by gcongr; linarith [h.q1000]
        _ = K ^ 2 * q ^ 67 := by ring
        _ ≤ _ := by gcongr; exact h.qRn (by omega)
    exact le_of_mul_le_mul_right h1 (by linarith)
  have t2 : 3 * Γ * a ≤ 3 * Γ ^ 2 * K ^ 2 := by
    calc _ ≤ 3 * Γ * (Γ * K ^ 2) := by gcongr; exact h.win.up
      _ = _ := by ring
  have t3 : K * VV K (K * R + s) * d1 Γ K a (K * R + s) ≤ K ^ 2 := by
    have h1 : K * VV K (K * R + s) * d1 Γ K a (K * R + s) ≤ 20 * (R ^ 3 * q ^ 91) := by
      calc _ ≤ K * (20 * (K * R * q ^ 30)) * (q ^ 61 * R ^ 2 / K ^ 2) := by
            have : 0 ≤ d1 Γ K a (K * R + s) := by unfold d1; positivity
            gcongr
        _ = _ := by field_simp
    have h2 := h.JqK (n := 100) (c := 20) (by omega) (by linarith [h.q1000])
    refine h1.trans ?_
    have h3 : (R : ℝ) ^ 2 * (20 * (R * q ^ 100)) ≤ K * q ^ 8 * K := mul_le_mul h.RK h2 (by positivity) (by positivity)
    have h4 : 20 * ((R : ℝ) ^ 3 * q ^ 91) * q ^ 8 ≤ K ^ 2 * q ^ 8 := by
      calc _ = 20 * R ^ 3 * q ^ 99 := by ring
        _ ≤ 20 * R ^ 3 * q ^ 100 := by gcongr <;> [exact h.q1; norm_num]
        _ = (R : ℝ) ^ 2 * (20 * (R * q ^ 100)) := by ring
        _ ≤ _ := h3.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right h4 (by positivity)
  unfold d2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 2 * Γ ^ 2 + 3 * Γ ^ 4 ≤ q ^ 2 := by
    have : Γ ^ 2 ≤ Γ ^ 4 := pow_le_pow_right₀ hΓ (by norm_num)
    have : 0 ≤ Γ ^ 4 := by positivity
    have : q ≤ q ^ 2 := by nlinarith [h.q1]
    linarith [h.big]
  calc _ ≤ (K ^ 2 + 3 * Γ ^ 2 * K ^ 2 + K ^ 2) * K ^ 2 := by gcongr
    _ = (2 + 3 * Γ ^ 2) * K ^ 4 := by ring
    _ ≤ (2 + 3 * Γ ^ 2) * (Γ ^ 2 * a ^ 2) := by gcongr; exact h.a_low
    _ = (2 * Γ ^ 2 + 3 * Γ ^ 4) * a ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The residual of one cell. -/
lemma rh_sq (w : ℕ → ℕ → ℝ) {s n : ℕ} (hs : s ≤ 4 * Sz K R q) (hn : ((n : ℝ) + 1) * R ^ 2 ≤ 8 * K * q ^ 36)
    (hnK : n + 1 ≤ K) : et K R s * rh K a R w n s ^ 2 ≤ K * R * (
      3 / a ^ 2 * cellZ K a w (K * R + s) (K - 1 - n) ^ 2 + q ^ 122 * R ^ 4 / K ^ 4 *
        ((fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2 +
          (fc K (K * R) w (n + 1) (s + 1) - fc K (K * R) w (n + 1) s) ^ 2) +
      q ^ 4 / K ^ 4 * (Me (fc K (K * R) w n) s ^ 2 + Me (fc K (K * R) w (n + 1)) s ^ 2)) := by
  have hK := h.K0; have hq := h.q0; have ha := h.a0; have hJ := h.J1
  have he := et_pos h s
  have h1 := cell_rel h.Γ1 h.win w (i := K * R + s) (l := K - 1 - n) (n := n)
    (by have := Nat.le_mul_of_pos_right K h.R1'; omega) (by omega) (h.V_a hs) (h.d1_half hs)
  have hd1 : d1 Γ K a (K * R + s) ^ 2 ≤ q ^ 122 * R ^ 4 / K ^ 4 := by
    have h0 : 0 ≤ d1 Γ K a (K * R + s) := by unfold d1; have := h.Γ1; positivity
    calc _ ≤ (q ^ 61 * R ^ 2 / K ^ 2) ^ 2 := pow_le_pow_left₀ h0 (h.d1_le hs) 2
      _ = _ := by rw [div_pow]; ring
  have hd2 : d2 Γ K a (K * R + s) n ^ 2 ≤ q ^ 4 / K ^ 4 := by
    have h0 : 0 ≤ d2 Γ K a (K * R + s) n := by
      unfold d2 d1; have := h.Γ1; have := VV_pos K (K * R + s); positivity
    calc _ ≤ (q ^ 2 / K ^ 2) ^ 2 := pow_le_pow_left₀ h0 (h.d2_le hs hn) 2
      _ = _ := by rw [div_pow]; ring
  have e0 : et K R s * rh K a R w n s ^ 2 = 1 / et K R s * (et K R s * rh K a R w n s) ^ 2 := by field_simp
  have e1 : et K R s * rh K a R w n s = (w (K * R + s + 1) (K - 1 - n + 1) - w (K * R + s) (K - 1 - n + 1)) -
      (w (K * R + s + 1) (K - 1 - n) - w (K * R + s) (K - 1 - n)) - K * VV K (K * R + s) / (2 * a ^ 2) *
      ((w (K * R + s) (K - 1 - n + 1) + w (K * R + s + 1) (K - 1 - n + 1)) / 2 +
        (w (K * R + s) (K - 1 - n) + w (K * R + s + 1) (K - 1 - n)) / 2) := by
    have e2 : et K R s * muu K a R = K * VV K (K * R + s) / (2 * a ^ 2) := by
      have : (R : ℝ) ≠ 0 := by have := h.R1; positivity
      unfold et muu; field_simp; ring
    rw [← e2]; unfold rh Me fc
    rw [show K - 1 - n + 1 = K - n by omega, show K - (n + 1) = K - 1 - n by omega,
      show K * R + (s + 1) = K * R + s + 1 by ring]
    field_simp
  rw [e0, e1]
  unfold Me fc
  rw [show K - (n + 1) = K - 1 - n by omega, show K * R + (s + 1) = K * R + s + 1 by ring]
  rw [show K - 1 - n + 1 = K - n by omega] at h1 ⊢
  set Z := cellZ K a w (K * R + s) (K - 1 - n) ^ 2
  set A := (w (K * R + s + 1) (K - n) - w (K * R + s) (K - n)) ^ 2 +
    (w (K * R + s + 1) (K - 1 - n) - w (K * R + s) (K - 1 - n)) ^ 2 with hA
  set B := ((w (K * R + s) (K - n) + w (K * R + s + 1) (K - n)) / 2) ^ 2 +
    ((w (K * R + s) (K - 1 - n) + w (K * R + s + 1) (K - 1 - n)) / 2) ^ 2 with hB
  have hZ : 0 ≤ Z := sq_nonneg _
  have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB0 : 0 ≤ B := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have g1 := mul_le_mul_of_nonneg_right hd1 hA0
  have g2 := mul_le_mul_of_nonneg_right hd2 hB0
  have g3 : 0 ≤ 4 / (a : ℝ) ^ 2 * Z := by positivity
  have g4 : 0 ≤ q ^ 122 * R ^ 4 / K ^ 4 * A := by positivity
  have g5 : 0 ≤ q ^ 4 / (K : ℝ) ^ 4 * B := by positivity
  have e3 : 3 / (a : ℝ) ^ 2 * Z = 3 / 4 * (4 / a ^ 2 * Z) := by ring
  rw [e3]
  refine (mul_le_mul (h.et_inv s) h1 (sq_nonneg _) (by positivity)).trans ?_
  have : 5 * (4 / (a : ℝ) ^ 2 * Z + d1 Γ K a (K * R + s) ^ 2 * A + d2 Γ K a (K * R + s) n ^ 2 * B) ≤
      8 * (3 / 4 * (4 / a ^ 2 * Z) + q ^ 122 * R ^ 4 / K ^ 4 * A + q ^ 4 / K ^ 4 * B) := by linarith
  calc _ ≤ (K * R : ℝ) / 8 * (8 * (3 / 4 * (4 / a ^ 2 * Z) + q ^ 122 * R ^ 4 / K ^ 4 * A + q ^ 4 / K ^ 4 * B)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end Reg

lemma sum_sqrt_le {N : ℕ} (g c : ℕ → ℝ) (hg : ∀ j, 0 < g j) (hc : ∀ j, 0 ≤ c j) :
    (∑ j ∈ range N, √(c j)) ^ 2 ≤ (∑ j ∈ range N, 1 / g j) * ∑ j ∈ range N, g j * c j :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (one_div_pos.2 (hg j)).le)
    (fun j _ => mul_nonneg (hg j).le (hc j)) fun j _ => le_of_eq (by
      rw [Real.sq_sqrt (hc j)]; have := (hg j).ne'; field_simp)

lemma sqrt_add_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : √(a + b + c) ≤ √a + √b + √c := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c), mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

lemma Me_sum (f : ℕ → ℝ) {m p : ℕ} (hm : m + 1 ≤ p) : ∑ s ∈ range m, Me f s ^ 2 ≤ ∑ s ∈ range p, f s ^ 2 := by
  have h1 : ∀ s, Me f s ^ 2 ≤ f s ^ 2 / 2 + f (s + 1) ^ 2 / 2 := fun s => by
    unfold Me; nlinarith [sq_nonneg (f s - f (s + 1))]
  have h2 : ∑ s ∈ range m, f s ^ 2 ≤ ∑ s ∈ range p, f s ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => sq_nonneg _
  have h3 : ∑ s ∈ range m, f (s + 1) ^ 2 ≤ ∑ s ∈ range p, f s ^ 2 := by
    have h4 : ∑ s ∈ range (m + 1), f s ^ 2 ≤ ∑ s ∈ range p, f s ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hm) fun _ _ _ => sq_nonneg _
    rw [sum_range_succ'] at h4; linarith [sq_nonneg (f 0)]
  refine (sum_le_sum fun s _ => h1 s).trans ?_
  rw [sum_add_distrib, ← sum_div, ← sum_div]; linarith

end

end SquareRootGrowth
