/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the columns near the free wall, for
general links.
-/
import SquareRootGrowth.DiamTailShift

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {Γ q C F : ℝ} {K a R : ℕ} {w : ℕ → ℕ → ℝ}
variable {J : ℕ} {nd : Finset (ℕ × ℕ)} {x : ℕ → ℝ} {y : ℤ → ℝ}

/-- **A column at distance at least `K R⁻² q⁻⁶` from the wall.** -/
lemma col_good (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F)
    (hF : forceG x y K a J w ≤ a ^ 2 * F) (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {n : ℕ}
    (h1 : (K : ℝ) ≤ (n + 1) * (R ^ 2 * q ^ 6)) (h2 : (n : ℝ) * R ^ 2 ≤ 2 * K * q ^ 6) :
    Pc K R w n ≤ 500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4) +
      2048 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), fc K (K * R) w n s ^ 2 +
      ∑ s ∈ range (K * R), (fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2 := by
  obtain ⟨N, hr⟩ := rng_of h h1 h2
  obtain ⟨m, m1, m2, he⟩ := end_row h hk hJR hC hs (L := n + N) le_rfl (by have := hr.half; omega)
  have h3 := column_shell h hk hJR hr hC hCq hF0 hF hs m1 m2 he
  have h4 : Pc K R w n ≤ 2 * ∑ s ∈ range (K * R), Me (fc K (K * R) w n) s ^ 2 +
      ∑ s ∈ range (K * R), (fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2 := by
    unfold Pc
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    unfold Me
    nlinarith [sq_nonneg (fc K (K * R) w n (s + 1)), sq_nonneg (fc K (K * R) w n s - fc K (K * R) w n (s + 1)),
      sq_nonneg (3 * fc K (K * R) w n (s + 1) - fc K (K * R) w n s), sq_nonneg (fc K (K * R) w n (s + 1) + fc K (K * R) w n s)]
  refine h4.trans ?_
  have e : 2048 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), fc K (K * R) w n s ^ 2 =
    2 * (1024 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), fc K (K * R) w n s ^ 2) := by ring
  rw [e]; linarith

/-- The columns `z ≤ n < M`, with a weight `ω`. -/
lemma good_sum (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F)
    (hF : forceG x y K a J w ≤ a ^ 2 * F) (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {z M : ℕ}
    (h1 : (K : ℝ) ≤ (z + 1) * (R ^ 2 * q ^ 6)) (h2 : (M : ℝ) * R ^ 2 ≤ 2 * K * q ^ 6) (hMK : M ≤ K)
    {ω : ℕ → ℝ} (hω : ∀ n, 0 ≤ ω n) {b : ℝ} (hb : ∀ n, z ≤ n → ω n ≤ b) (hb0 : 0 ≤ b) :
    ∑ n ∈ Ico z M, ω n * Pc K R w n ≤ (∑ n ∈ Ico z M, ω n) * (500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4)) +
      b * (2049 * C * K ^ 2 * F / q ^ 4) := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1
  have hI : J ≤ K * R := hJR
  have hS := h.S1
  set A := 500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4)
  set G : ℕ → ℝ := fun n => 2048 / q ^ 6 * ∑ s ∈ range (4 * Sz K R q), fc K (K * R) w n s ^ 2 +
    ∑ s ∈ range (K * R), (fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2 with hG
  have hG0 : ∀ n, 0 ≤ G n := fun n => add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hSJ : K * R ≤ Sz K R q := by
    have h1 : (K : ℝ) * R * 1 ≤ K * R * q ^ 30 := mul_le_mul_of_nonneg_left (one_le_pow₀ h.q1) (by linarith [h.J1])
    have h2 : ((K * R : ℕ) : ℝ) ≤ Sz K R q := by push_cast; linarith [(Reg.S_low : (K : ℝ) * R * q ^ 30 ≤ Sz K R q)]
    exact_mod_cast h2
  have sG : ∑ n ∈ range M, G n ≤ 2049 * C * K ^ 2 * F / q ^ 4 := by
    simp only [hG]
    rw [sum_add_distrib, ← mul_sum]
    have t1 := col_mass hs hMK hI (p := 4 * Sz K R q) le_rfl
    have t2 := col_incr hs hMK hI (p := K * R) (by omega)
    have t3 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 2048 / q ^ 6)
    have t4 : C * q ^ 2 * F ≤ C * K ^ 2 * F / q ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h5 := h.JqK (n := 6) (c := 1) (by omega) h.q1
      have h6 : q ^ 6 ≤ (K : ℝ) := by
        refine le_trans ?_ h5; rw [one_mul]; exact le_mul_of_one_le_left (by positivity) hR
      calc C * q ^ 2 * F * q ^ 4 = C * F * q ^ 6 := by ring
        _ ≤ C * F * (K * K) := by
            refine mul_le_mul_of_nonneg_left (h6.trans (le_mul_of_one_le_left (by linarith) hK)) (by positivity)
        _ = _ := by ring
    have e : 2048 / q ^ 6 * (C * q ^ 2 * K ^ 2 * F) = 2048 * (C * K ^ 2 * F / q ^ 4) := by field_simp
    rw [e] at t3
    have e2 : 2049 * C * K ^ 2 * F / q ^ 4 = 2049 * (C * K ^ 2 * F / q ^ 4) := by ring
    rw [e2]; linarith
  have hpt : ∀ n ∈ Ico z M, ω n * Pc K R w n ≤ ω n * A + b * G n := by
    intro n hn
    rw [mem_Ico] at hn
    have hz : (z : ℝ) ≤ n := by exact_mod_cast hn.1
    have hM : (n : ℝ) ≤ M := by exact_mod_cast hn.2.le
    have h3 := col_good h hk hJR hC hCq hF0 hF hs (n := n)
      (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      ((mul_le_mul_of_nonneg_right hM (by positivity)).trans h2)
    have h4 := mul_le_mul_of_nonneg_left h3 (hω n)
    have h5 := mul_le_mul_of_nonneg_right (hb n hn.1) (hG0 n)
    simp only [hG] at h5 ⊢
    linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ sG) hb0)
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => by rw [mem_Ico] at hn; rw [mem_range]; omega) fun n _ _ => hG0 n

/-- **The free wall**: the columns below `z` against those in `[z, 2 z)`. -/
lemma wall_sum (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hC : 1 ≤ C)
    (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {z : ℕ} (hz : 1 ≤ z) (hzK : 4 * z ≤ K) :
    ∑ n ∈ range z, 1 / √(2 * n + 1 : ℝ) * Pc K R w n ≤ 4 / √z * ∑ m ∈ Ico z (2 * z), Pc K R w m +
      432 * √z * (C * q ^ 2 * K * R ^ 2 * F) := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1
  have hI : J ≤ K * R := hJR
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hsz : 0 < √(z : ℝ) := Real.sqrt_pos.2 hzr
  have hzz := Real.mul_self_sqrt hzr.le
  set f := fc K (K * R) w
  set E : ℝ := ∑ j ∈ range (2 * z), ∑ s ∈ range (K * R), ((j : ℝ) + 1) * (f j s - f (j + 1) s) ^ 2 with hE
  have hE0 : 0 ≤ E := sum_nonneg fun j _ => sum_nonneg fun s _ => by positivity
  have hEle : E ≤ 36 * (C * q ^ 2 * K * R ^ 2 * F) := by
    have h1 := col_edge hs h.win.K1 hk.KJ (L := 2 * z) (by omega) hI (p := K * R)
      (by
        have h1 : (K : ℝ) * R * 1 ≤ K * R * q ^ 30 := mul_le_mul_of_nonneg_left (one_le_pow₀ h.q1) (by linarith [h.J1])
        have h2 : ((K * R : ℕ) : ℝ) ≤ Sz K R q := by push_cast; linarith [(Reg.S_low : (K : ℝ) * R * q ^ 30 ≤ Sz K R q)]
        have h3 : K * R ≤ Sz K R q := by exact_mod_cast h2
        omega) (v := 6 * (K * R)) fun s hs' => (VV_shell h.win.K1 h.R1' (by omega) (by omega)).2
    exact h1.trans (le_of_eq (by field_simp; ring))
  set Λ : ℕ → ℝ := fun n => ∑ j ∈ Ico n (2 * z), 1 / ((j : ℝ) + 1)
  have hΛ : ∀ n, 0 ≤ Λ n := fun n => sum_nonneg fun j _ => by positivity
  set P := Pc K R w
  -- two columns
  have h1 : ∀ n < z, ∀ m ∈ Ico z (2 * z), P n ≤ 2 * P m + 2 * (Λ n * E) := by
    intro n hn m hm
    rw [mem_Ico] at hm
    have h2 : ∀ s, f n s ^ 2 ≤ 2 * f m s ^ 2 + 2 * (Λ n * ∑ j ∈ range (2 * z), ((j : ℝ) + 1) * (f j s - f (j + 1) s) ^ 2) := by
      intro s
      have e : f n s - f m s = ∑ j ∈ Ico n m, (f j s - f (j + 1) s) := by
        have := sum_Ico_sub (fun j => f j s) (show n ≤ m by omega)
        have e2 : ∑ j ∈ Ico n m, (f j s - f (j + 1) s) = -∑ j ∈ Ico n m, (f (j + 1) s - f j s) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
        rw [e2, this]; ring
      have h3 : (f n s - f m s) ^ 2 ≤ Λ n * ∑ j ∈ range (2 * z), ((j : ℝ) + 1) * (f j s - f (j + 1) s) ^ 2 := by
        rw [e]
        refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico n m) (f := fun j : ℕ => 1 / ((j : ℝ) + 1))
          (g := fun j : ℕ => ((j : ℝ) + 1) * (f j s - f (j + 1) s) ^ 2) (fun j _ => by positivity) (fun j _ => by positivity)
          fun j _ => le_of_eq (by field_simp)).trans ?_
        refine mul_le_mul ?_ ?_ (sum_nonneg fun j _ => by positivity) (hΛ n)
        · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hm.2.le) fun j _ _ => by positivity
        · exact sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [mem_Ico] at hj; rw [mem_range]; omega)
            fun j _ _ => by positivity
      nlinarith [sq_nonneg (f n s - 2 * f m s)]
    refine (sum_le_sum fun s _ => h2 s).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hE, sum_comm]; rfl
  -- the mean over `m`
  have h2 : ∀ n < z, P n ≤ 2 / z * ∑ m ∈ Ico z (2 * z), P m + 2 * (Λ n * E) := by
    intro n hn
    have h3 := sum_le_sum (h1 n hn)
    rw [sum_const, Nat.card_Ico, show 2 * z - z = z by omega, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const,
      Nat.card_Ico, show 2 * z - z = z by omega, nsmul_eq_mul] at h3
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hzr
    field_simp
  set ω : ℕ → ℝ := fun n => 1 / √(2 * n + 1 : ℝ)
  have hω : ∀ n, 0 ≤ ω n := fun n => by positivity
  have sω : ∀ n, ∑ j ∈ range n, ω j ≤ 2 * √(n : ℝ) := fun n => by
    have := sum_inv_sqrt (Nat.zero_le n); rw [← range_eq_Ico] at this; simpa [ω] using this
  have sΛ : ∑ n ∈ range z, ω n * Λ n ≤ 6 * √(z : ℝ) := by
    calc _ ≤ ∑ n ∈ range (2 * z), ω n * Λ n := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun n _ _ => mul_nonneg (hω n) (hΛ n)
      _ = ∑ n ∈ Ico 0 (2 * z), ∑ j ∈ Ico n (2 * z), ω n * (1 / ((j : ℝ) + 1)) := by
          rw [range_eq_Ico]; exact sum_congr rfl fun n _ => mul_sum _ _ _
      _ = ∑ j ∈ Ico 0 (2 * z), ∑ n ∈ Ico 0 (j + 1), ω n * (1 / ((j : ℝ) + 1)) := sum_Ico_Ico_comm 0 (2 * z) _
      _ ≤ ∑ j ∈ range (2 * z), 2 * (1 / √((j : ℝ) + 1)) := by
          rw [← range_eq_Ico]
          refine sum_le_sum fun j _ => ?_
          rw [← sum_mul, ← range_eq_Ico]
          have h4 := sω (j + 1); push_cast at h4
          have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hsj : 0 < √((j : ℝ) + 1) := Real.sqrt_pos.2 hj
          calc _ ≤ 2 * √((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = _ := by
              have := Real.mul_self_sqrt hj.le
              field_simp; nlinarith
      _ ≤ 2 * (2 * √((2 * z : ℕ) : ℝ)) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_one _) two_pos.le
      _ ≤ _ := by
          have : √((2 * z : ℕ) : ℝ) ≤ 3 / 2 * √(z : ℝ) := by
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            rw [mul_pow, Real.sq_sqrt hzr.le]; push_cast; linarith
          linarith
  set Q := ∑ m ∈ Ico z (2 * z), P m
  have hQ : 0 ≤ Q := sum_nonneg fun m _ => Pc_nonneg m
  calc _ ≤ ∑ n ∈ range z, (ω n * (2 / z * Q) + 2 * E * (ω n * Λ n)) := by
        refine sum_le_sum fun n hn => ?_
        have := mul_le_mul_of_nonneg_left (h2 n (mem_range.1 hn)) (hω n)
        refine this.trans (le_of_eq (by ring))
    _ = (∑ n ∈ range z, ω n) * (2 / z * Q) + 2 * E * ∑ n ∈ range z, ω n * Λ n := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    _ ≤ 2 * √(z : ℝ) * (2 / z * Q) + 2 * E * (6 * √(z : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right (sω z) (by positivity)) (mul_le_mul_of_nonneg_left sΛ (by positivity))
    _ ≤ 2 * √(z : ℝ) * (2 / z * Q) + 2 * (36 * (C * q ^ 2 * K * R ^ 2 * F)) * (6 * √(z : ℝ)) := by gcongr
    _ = _ := by
        have : 2 * √(z : ℝ) * (2 / z * Q) = 4 / √(z : ℝ) * Q := by
          field_simp; nlinarith
        rw [this]; ring


end

end SquareRootGrowth.Diam
