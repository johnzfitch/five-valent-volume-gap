/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the transport off the wall, on the grid
of the spins, for general links.
-/
import SquareRootGrowth.DiamTailOmega

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {Γ q C F : ℝ} {K a R n₁ N : ℕ} {w : ℕ → ℕ → ℝ}
variable {J : ℕ} {nd : Finset (ℕ × ℕ)} {x : ℕ → ℝ} {y : ℤ → ℝ}

/-- The mass of the columns, weighted by the mesh. -/
lemma mesh_mass (h : Reg Γ K a R q) (hJR : J ≤ K * R) (hr : Rng K R q n₁ N) (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {m : ℕ}
    (hm3 : m < 3 * Sz K R q) :
    ∑ j ∈ range (N + 1), ∑ i ∈ range m, SquareRootGrowth.et K R i * Me (fc K (K * R) w (n₁ + j)) i ^ 2 ≤
      80 * q ^ 30 / (K * R) * (C * q ^ 2 * K ^ 2 * F) := by
  have hJ := h.J1; have hq := h.q0
  have hI : J ≤ K * R := hJR
  have h1 : ∀ n, ∑ i ∈ range m, SquareRootGrowth.et K R i * Me (fc K (K * R) w n) i ^ 2 ≤
      80 * q ^ 30 / (K * R) * ∑ s ∈ range (m + 1), fc K (K * R) w n s ^ 2 := by
    intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Me_sum _ le_rfl) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h.et_up (by rw [mem_range] at hi; omega)) (sq_nonneg _)
  refine (sum_le_sum fun j _ => h1 (n₁ + j)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (shift_le (g := fun n => ∑ s ∈ range (m + 1), fc K (K * R) w n s ^ 2)
    (fun n => sum_nonneg fun _ _ => sq_nonneg _) (le_refl (n₁ + (N + 1)))).trans ?_
  exact col_mass hs (by have := hr.half; omega) hI (by omega)

/-- **One column in the shell.** -/
theorem column_shell (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hr : Rng K R q n₁ N) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F)
    (hF : forceG x y K a J w ≤ a ^ 2 * F) (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {m : ℕ}
    (hm : 2 * Sz K R q ≤ m) (hm3 : m < 3 * Sz K R q)
    (he : ∑ n ∈ range (n₁ + N), ((n : ℝ) + 1) * (fc K (K * R) w n m - fc K (K * R) w (n + 1) m) ^ 2 ≤
        400 * C * R * q ^ 32 * F) :
    ∑ s ∈ range (K * R), Me (fc K (K * R) w n₁) s ^ 2 ≤
      250 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4) +
        1024 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), fc K (K * R) w n₁ s ^ 2 := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1; have hJ := h.J1; have ha := h.a0
  have hΓ := h.Γ1
  have hη : ∀ i, 0 < SquareRootGrowth.et K R i := et_pos h
  have hε : 0 < 1 / q ^ 12 := by positivity
  have hε1 : 1 / q ^ 12 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ h.q1
  have hεη : ∀ i < m, 1 / q ^ 12 * SquareRootGrowth.et K R i ≤ 1 := fun i hi =>
    (mul_le_mul hε1 (eps_et h (by omega)) (hη i).le zero_le_one).trans (le_of_eq (one_mul 1))
  have hμ : 0 ≤ muu K a R := by unfold muu; positivity
  have hSJ : K * R ≤ Sz K R q := by
    have h1 : (K : ℝ) * R * 1 ≤ K * R * q ^ 30 := mul_le_mul_of_nonneg_left (one_le_pow₀ h.q1) (by linarith)
    have h2 : ((K * R : ℕ) : ℝ) ≤ Sz K R q := by push_cast; linarith [(Reg.S_low : (K : ℝ) * R * q ^ 30 ≤ Sz K R q)]
    exact_mod_cast h2
  have hcut := ze_cut h (m := m) (by omega)
  have hG := mesh_mass h hJR hr hs hm3
  have hΩ := omega_le h hk hJR hr hC hCq hF0 hF hs hm hm3 he
  set f := fc K (K * R) w
  have hT := transport (f := f) (ρ := rh K a R w) hη hε hεη hμ (pow_pos hq 60) hcut hr.N1 (fun n _ _ i _ => by
    have h1 := (hη i).ne'
    change _ = _ + SquareRootGrowth.et K R i * ((f n (i + 1) - f n i - (f (n + 1) (i + 1) - f (n + 1) i)) / SquareRootGrowth.et K R i -
      muu K a R * (Me (f n) i + Me (f (n + 1)) i))
    field_simp; ring) hG hΩ
  obtain ⟨w0, w1, w2, w3⟩ := om_facts h
  have hL := low_part (f := f) (m := m) (m₀ := K * R) hη hε hεη w0 (fun i hi => w1 i (hεη i hi)) w2 (by omega) w3 n₁
  -- the numbers
  set Q := R * F / q ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast hr.N1
  have n1 : 8 / N * (80 * q ^ 30 / (K * R) * (C * q ^ 2 * K ^ 2 * F)) ≤ 640 * C * Γ ^ 2 * Q := by
    have h1 : 1 / (N : ℝ) ≤ R ^ 2 / (K * q ^ 36) := by
      rw [div_le_div_iff₀ hN (by positivity), one_mul, mul_comm (_ ^ 2)]; exact hr.long
    calc _ = 1 / (N : ℝ) * (640 * C * q ^ 32 * K * F / R) := by field_simp; ring
      _ ≤ R ^ 2 / (K * q ^ 36) * (640 * C * q ^ 32 * K * F / R) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 640 * C * 1 * Q := by rw [hQ]; field_simp
      _ ≤ _ := by gcongr; exact one_le_pow₀ hΓ
  have n2 : 16 * muu K a R / (q ^ 60 * (1 / q ^ 12) ^ 2) * (80 * q ^ 30 / (K * R) * (C * q ^ 2 * K ^ 2 * F)) ≤
      160 * C * Γ ^ 2 * Q := by
    have h1 : muu K a R ≤ Γ ^ 2 * R ^ 2 / (8 * K) := by
      unfold muu
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (K : ℝ) ^ 3 * R ^ 2 * (8 * K) = 8 * R ^ 2 * K ^ 4 := by ring
        _ ≤ 8 * R ^ 2 * (Γ ^ 2 * a ^ 2) := by gcongr; exact h.a_low
        _ = _ := by ring
    calc _ = muu K a R * (1280 * C * K * F / (R * q ^ 4)) := by field_simp; ring
      _ ≤ Γ ^ 2 * R ^ 2 / (8 * K) * (1280 * C * K * F / (R * q ^ 4)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by rw [hQ]; field_simp; ring
  have n3 : 2 * (3 * √Q) ^ 2 ≤ 18 * C * Γ ^ 2 * Q := by
    rw [mul_pow, Real.sq_sqrt hQ0]
    have : 1 ≤ C * Γ ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hΓ)
    nlinarith
  have hTT : ∑ i ∈ range m, ze K R q i * (SquareRootGrowth.et K R i * hf m (SquareRootGrowth.et K R) (1 / q ^ 12) f n₁ i ^ 2) ≤ 818 * C * Γ ^ 2 * Q := by
    linarith
  have hT1 : ∑ i ∈ range (K * R), SquareRootGrowth.et K R i * hf m (SquareRootGrowth.et K R) (1 / q ^ 12) f n₁ i ^ 2 ≤ 818 * C * Γ ^ 2 * Q := by
    refine le_trans ?_ hTT
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (show K * R ≤ m by omega)) fun i _ _ =>
        mul_nonneg (hcut.nonneg i) (mul_nonneg (hη i).le (sq_nonneg _)))
    rw [mem_range] at hi
    rw [ze_one h hi.le, one_mul]
  have hLL : (1 / q ^ 12) ^ 2 * ∑ i ∈ range (K * R), SquareRootGrowth.et K R i * Me (bk m (SquareRootGrowth.et K R) (1 / q ^ 12) (Me (f n₁))) i ^ 2 ≤
      4096 / q ^ 6 / (K * R) * ∑ s ∈ range (4 * Sz K R q), f n₁ s ^ 2 := by
    refine hL.trans ?_
    have h1 : ∑ i ∈ range (K * R), SquareRootGrowth.et K R i ≤ 16 := h.ta_near le_rfl
    have h2 := Me_sum (f n₁) (m := m) (p := 4 * Sz K R q) (by omega)
    calc _ ≤ 8 * (1 / q ^ 12) * (32 * q ^ 6 / (K * R)) * 16 * ∑ s ∈ range (4 * Sz K R q), f n₁ s ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)
      _ = _ := by field_simp; ring
  have hpt : ∀ i, Me (f n₁) i ^ 2 ≤ K * R / 4 * (SquareRootGrowth.et K R i * hf m (SquareRootGrowth.et K R) (1 / q ^ 12) f n₁ i ^ 2 +
      (1 / q ^ 12) ^ 2 * (SquareRootGrowth.et K R i * Me (bk m (SquareRootGrowth.et K R) (1 / q ^ 12) (Me (f n₁))) i ^ 2)) := by
    intro i
    have h1 := h.et_low i
    rw [div_le_iff₀ (by linarith)] at h1
    have e : hf m (SquareRootGrowth.et K R) (1 / q ^ 12) f n₁ i = Me (f n₁) i + 1 / q ^ 12 * Me (bk m (SquareRootGrowth.et K R) (1 / q ^ 12) (Me (f n₁))) i := rfl
    rw [e]
    set A := Me (f n₁) i
    set B := 1 / q ^ 12 * Me (bk m (SquareRootGrowth.et K R) (1 / q ^ 12) (Me (f n₁))) i
    have h2 : A ^ 2 ≤ 2 * ((A + B) ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A + 2 * B)]
    calc A ^ 2 ≤ 2 * ((A + B) ^ 2 + B ^ 2) := h2
      _ ≤ (SquareRootGrowth.et K R i * (K * R)) / 4 * ((A + B) ^ 2 + B ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by simp only [B]; ring
  refine (sum_le_sum fun i _ => hpt i).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add hT1 hLL) (by positivity)).trans ?_
  have e : (K : ℝ) * R / 4 * (818 * C * Γ ^ 2 * Q + 4096 / q ^ 6 / (K * R) * ∑ s ∈ range (4 * Sz K R q), f n₁ s ^ 2) =
      204.5 * (C * Γ ^ 2 * (K * R) * Q) + 1024 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), f n₁ s ^ 2 := by
    field_simp; ring
  rw [e]
  have : 0 ≤ C * Γ ^ 2 * (K * R) * Q := by positivity
  linarith


end

end SquareRootGrowth.Diam
