/-
Theorem 8.1, right end, part 8: normalized sources far away, and the zero modes of a difference of two sources with the same coefficient of the profile: they are small for `s ≤ s₂`.
-/
import WaveTransform.RemainDiff

namespace WaveTransform.RComp

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow REvo RLow
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

theorem exists_norm (hσ : |σ| = 1) (k : ℕ) {s₁ S : ℝ} (hS : s₁ ≤ S) : ∃ Jm gm, Norm σ k s₁ S 4 Jm (S + 1) gm := by
  have hu := continuous_uu
  set c₀ : ℝ := if k = 0 then 1 / 4 else -(σ * k / 2) with hc₀
  have q : ∀ s, qc σ k s = c₀ * uu s ^ dd k := fun s => by
    simp only [qc, dd, hc₀]; split_ifs <;> ring
  have hc : 1 / 4 ≤ |c₀| := by
    simp only [hc₀]; split_ifs with h
    · norm_num
    · rw [abs_neg, abs_div, abs_mul, hσ, one_mul, abs_two, abs_of_nonneg (Nat.cast_nonneg k)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith
  have hc0 : c₀ ≠ 0 := fun h => by rw [h, abs_zero] at hc; norm_num at hc
  let ψ : ℝ → ℝ := fun s => max 0 ((s - S) * (S + 1 - s))
  have cψ : Continuous ψ := by fun_prop
  have pψ : ∀ s, 0 ≤ ψ s := fun s => le_max_left _ _
  have z1 : ∀ s ≤ S, ψ s = 0 := fun s hs => max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have z2 : ∀ s, S + 1 ≤ s → ψ s = 0 := fun s hs => max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  set N := ∫ s in S..(S + 1), uu s ^ dd k * ψ s with hN
  have hN0 : 0 < N := intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous fun s => uu s ^ dd k * ψ s).intervalIntegrable _ _)
    (fun s hs => mul_pos (pow_pos (uu_pos s) _) (lt_max_of_lt_right (mul_pos (by linarith [hs.1]) (by linarith [hs.2])))) (by linarith)
  have cJ : Continuous fun s => (c₀ * N)⁻¹ * ψ s := by fun_prop
  obtain ⟨g, hg⟩ := exists_S hσ k cJ (S := S + 1) fun s hs => by rw [z2 s hs, mul_zero]
  have low : ∀ (f : ℝ → ℝ), Continuous f → (∀ s ≤ S, f s = 0) → ∀ s ≤ S, ∫ r in s..(S + 1), f r = ∫ r in S..(S + 1), f r := fun f hf h0 s hs => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable s S) (hf.intervalIntegrable _ _), intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => h0 y (by rw [uIcc_of_le hs] at hy; exact hy.2)),
      intervalIntegral.integral_zero, zero_add]
  refine ⟨_, g, hg, by linarith, fun s hs => by rw [z1 s hs, mul_zero], fun s hs => ?_, ?_⟩
  · have cq := qc_cont σ k
    rw [Lam, low _ (by fun_prop) (fun s hs => by rw [z1 s hs]; ring) s hs]
    have : ∀ s, qc σ k s * ((c₀ * N)⁻¹ * ψ s) = N⁻¹ * (uu s ^ dd k * ψ s) := fun s => by rw [q]; field_simp
    simp only [this]
    rw [intervalIntegral.integral_const_mul, ← hN, inv_mul_cancel₀ hN0.ne']
  · rw [low _ (by fun_prop) (fun s hs => by rw [z1 s hs]; simp) s₁ hS]
    have : ∀ s, uu s ^ dd k * |(c₀ * N)⁻¹ * ψ s| = |c₀|⁻¹ * N⁻¹ * (uu s ^ dd k * ψ s) := fun s => by
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos hN0, abs_of_nonneg (pψ s), mul_inv]; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, ← hN, mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem Norm.mono {s₁ S S' W Sm : ℝ} {Jm gm : ℝ → ℝ} (h : Norm σ k s₁ S W Jm Sm gm) (hS : S' ≤ S) : Norm σ k s₁ S' W Jm Sm gm :=
  ⟨h.src, hS.trans h.le, fun s hs => h.zero s (hs.trans hS), fun s hs => h.one s (hs.trans hS), h.bd⟩

/-- An integral over any interval is bounded by the integral over the support. -/
theorem supp_int {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, 0 ≤ f s) {b S : ℝ} (hb : ∀ s ≤ b, f s = 0) (hS : ∀ s, S ≤ s → f s = 0) (hbS : b ≤ S) (a c : ℝ) : ∫ s in a..c, f s ≤ ∫ s in b..S, f s := by
  have i := fun p q : ℝ => hf.intervalIntegrable (μ := volume) p q
  have z1 : ∀ p ≤ b, ∫ s in p..b, f s = 0 := fun p hp => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => hb y (by rw [uIcc_of_le hp] at hy; exact hy.2)), intervalIntegral.integral_zero]
  have z2 : ∀ p, S ≤ p → ∫ s in S..p, f s = 0 := fun p hp => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => hS y (by rw [uIcc_of_le hp] at hy; exact hy.1)), intervalIntegral.integral_zero]
  have n := fun p q (h : p ≤ q) => intervalIntegral.integral_nonneg (μ := volume) (f := f) h fun y _ => h0 y
  have e1 := intervalIntegral.integral_add_adjacent_intervals (i (min a b) b) (i b S)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (i (min a b) S) (i S (max c S))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (i (min a b) a) (i a c)
  have e4 := intervalIntegral.integral_add_adjacent_intervals (i (min a b) c) (i c (max c S))
  have := z1 _ (min_le_right a b); have := z2 _ (le_max_right c S)
  have := n _ _ (min_le_left a b); have := n _ _ (le_max_left c S)
  linarith

theorem P_lin (σ : ℝ) (l : ℕ) {g g' : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (a u x v : ℝ) : P σ l (fun y => g y - a * g' y) u x v = P σ l g u x v - a * P σ l g' u x v := by
  have : ∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * (g y - a * g' y) = (∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * g y) - a * ∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * g' y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii hg _ _ _ _ _ _) ((ii hg' _ _ _ _ _ _).const_mul _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [P, P, P, this]; ring

/-- The crude estimate for all `s ≥ a`. -/
theorem crude' (k n : ℕ) (s₁ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (σ : ℝ) {J g : ℝ → ℝ} {S a R : ℝ}, |σ| = 1 → Src σ k J S g → s₁ ≤ a → a ≤ S → ∫ r in a..S, uu r ^ dd k * |J r| ≤ R →
    ∀ s ≥ a, ∀ v ∈ Icc (-1 : ℝ) 1, |P σ (k + n) g (uu s) (xx s) v| ≤ |bb σ n s| * |J s| + C * R := by
  have hu := continuous_uu
  obtain ⟨C, hC, hc⟩ := crude k n s₁
  refine ⟨C, hC, fun σ J g S a R hσ h h1 haS hR s hs v hv => ?_⟩
  have hR0 : 0 ≤ R := le_trans (intervalIntegral.integral_nonneg haS fun r _ => by have := uu_pos r; positivity) hR
  by_cases hsS : s ≤ S
  · have := (hc σ hσ h h1 haS hR s ⟨hs, hsS⟩ v hv).1
    have h2 := abs_sub_abs_le_abs_sub (P σ (k + n) g (uu s) (xx s) v) (bb σ n s * J s)
    rw [abs_mul] at h2; linarith
  · rw [P_far h.zero _ (not_le.1 hsS).le, abs_zero]; positivity

set_option maxHeartbeats 1000000 in
/-- The zero modes of a difference. -/
theorem small (hσ : |σ| = 1) (k : ℕ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ C, 0 ≤ C ∧ (∀ {g : ℝ → ℝ} {c : ℝ}, Continuous g → 0 < c → (∀ y ≤ c, g y = 0) →
      Continuous (cutS k χ g) ∧ MemLp (ZZ σ k (cutS k χ g) 0) 2 μc ∧ (∀ p : ℝ × ℝ, s₂ ≤ p.1 → ZZ σ k (cutS k χ g) 0 p = ZZ σ k g 0 p)) ∧
    ∀ {J g : ℝ → ℝ} {S b : ℝ} {Jm gm : ℝ → ℝ} {Sm : ℝ}, Src σ k J S g → Norm σ k s₁ S 4 Jm Sm gm → s₂ ≤ b → b ≤ S → (∀ s ≤ b, J s = 0) → ∀ p : ℝ × ℝ, p.1 ≤ s₂ →
      |ZZ σ k (cutS k χ fun y => g y - Lam σ k J S b * gm y) 0 p| ≤ C * (uu b * ∫ r in b..S, uu r ^ dd k * |J r|) * (xx p.1)⁻¹ := by
  have hu := continuous_uu
  obtain ⟨χ, hχ, C, hC, hlow⟩ := low hσ k hs
  set B := uu s₁
  have hB : 0 ≤ B := (uu_pos s₁).le
  set M := MM k with hM
  choose Cd hCd hd using fun n => diff k n s₁ 4
  choose Cc hCc hc using fun n => crude' k n s₁
  set C₁ := ∑ n ∈ Finset.range (2 * M + 1), (Cd n + Cc n * (1 + (k + 1) * 4))
  have h0n : ∀ n, 0 ≤ Cd n + Cc n * (1 + (k + 1) * 4) := fun n => by have := hCd n; have := hCc n; positivity
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun n _ => h0n n
  set K := (1 + B) ^ (2 * M)
  have hK : 0 ≤ K := by positivity
  set C₂ := C₁ * (1 + (uu s₂)⁻¹) + C₁ * ((B + 1) * B) + K * (1 + B) ^ 2 * (1 + (k + 1) * 4)
  have hC₂ : 0 ≤ C₂ := by have := uu_pos s₂; positivity
  refine ⟨χ, hχ, C * C₂, by positivity, fun {g c} hg hc' h0 => by obtain ⟨a1, a2, a3, -⟩ := hlow hg hc' h0; exact ⟨a1, a2, a3⟩, fun {J g S b Jm gm Sm} h hm hb hbS hJb p hp => ?_⟩
  have hJ := h.Jc
  have hJm := hm.src.Jc
  set ρ := ∫ r in b..S, uu r ^ dd k * |J r| with hρ
  have hρ0 : 0 ≤ ρ := intervalIntegral.integral_nonneg hbS fun r _ => by have := uu_pos r; positivity
  set lam := Lam σ k J S b with hlam
  have hlam1 : |lam| ≤ (k + 1) * ρ := by
    have cq := qc_cont σ k
    refine (bd_int (F := fun r => (k + 1) * (uu r ^ dd k * |J r|)) (by fun_prop) (by fun_prop) hbS fun r _ => ?_).trans (by rw [intervalIntegral.integral_const_mul])
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (qc_le hσ k r) (abs_nonneg _)
  have hub := uu_pos b
  have hg0 : ∀ y ≤ xx Sm, g y - lam * gm y = 0 := fun y hy => by rw [h.zero y (hy.trans (xx_anti hm.le)), hm.src.zero y hy]; ring
  have hgc : Continuous fun y => g y - lam * gm y := h.cont.sub (hm.src.cont.const_mul _)
  obtain ⟨-, -, -, H⟩ := hlow hgc (xx_pos Sm) hg0
  let N : ℝ → ℝ := fun s => C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) + K * uu s ^ 2 * (|J s| + (k + 1) * ρ * |Jm s|)
  have hui : Continuous fun s => (uu s)⁻¹ := hu.inv₀ fun s => (uu_pos s).ne'
  have cN : Continuous N := by fun_prop
  have b1s : ∀ s, s₁ ≤ s → uu s ≤ B := fun s hs' => uanti hs'
  -- the bound of all functions of the tower
  have h1 : ∀ s ≥ s₁, ∀ i, M ≤ i → i ≤ 2 * M → ∀ w, |w| ≤ 1 → |P σ i (fun y => g y - lam * gm y) (uu s) (xx s) w| ≤ N s := fun s hs1 i hi hi' w hw => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by rw [hM, MM] at hi; omega)
    have hn2 : 2 ≤ n := by rw [hM, MM] at hi; omega
    have hw' := abs_le.1 hw
    have hus := uu_pos s
    have hsum : Cd n + Cc n * (1 + (k + 1) * 4) ≤ C₁ := Finset.single_le_sum (f := fun n => Cd n + Cc n * (1 + (k + 1) * 4)) (fun n _ => h0n n) (Finset.mem_range.2 (by omega))
    have hd0 := hCd n
    have hc0 := hCc n
    rw [P_lin σ _ h.cont hm.src.cont]
    rcases le_total s b with hsb | hsb
    · have e1 : ∀ f : ℝ → ℝ, Continuous f → (∀ r ≤ b, f r = 0) → ∫ r in s..S, f r = ∫ r in b..S, f r := fun f hf hf0 => by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable s b) (hf.intervalIntegrable b S), intervalIntegral.integral_congr (g := fun _ => 0) (fun y hy => hf0 y (by rw [uIcc_of_le hsb] at hy; exact hy.2)),
          intervalIntegral.integral_zero, zero_add]
      have cq := qc_cont σ k
      have e2 : Lam σ k J S s = lam := e1 _ (by fun_prop) fun r hr => by rw [hJb r hr, mul_zero]
      have h2 := hd n σ hσ h hm hs1 (hsb.trans hbS) w hw'
      rw [e2, hJb s hsb, mul_zero, sub_zero, e1 _ (by fun_prop) fun r hr => by rw [hJb r hr, abs_zero, mul_zero]] at h2
      have h3 : ∫ r in b..S, uu r ^ (dd k + 1) * |J r| ≤ uu b * ρ := by
        rw [hρ, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hbS ((by fun_prop : Continuous fun r => uu r ^ (dd k + 1) * |J r|).intervalIntegrable _ _) ((by fun_prop : Continuous fun r => uu b * (uu r ^ dd k * |J r|)).intervalIntegrable _ _) fun r hr => ?_
        have := uu_pos r
        calc _ ≤ uu r ^ dd k * uu b * |J r| := by rw [pow_succ]; gcongr; exact uanti hr.1
          _ = _ := by ring
      have h9 : 0 ≤ ∫ r in b..S, uu r ^ (dd k + 1) * |J r| := intervalIntegral.integral_nonneg hbS fun r _ => by have := uu_pos r; positivity
      refine h2.trans ?_
      have h4 : Cd n ≤ C₁ := le_trans (by have : 0 ≤ Cc n * (1 + (k + 1) * 4) := by positivity
                                          linarith) hsum
      calc _ ≤ C₁ * (uu b * ρ) := by gcongr
        _ ≤ C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) := by rw [mul_comm (uu b)]; exact le_mul_of_one_le_right (by positivity) (by have := inv_pos.2 hus; linarith)
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h2 := hc n σ hσ h (hs.le.trans hb) hbS le_rfl s hsb w hw'
      have h3 := hc n σ hσ hm.src le_rfl ((hs.le.trans (hb.trans hbS)).trans hm.le) hm.bd s hs1 w hw'
      have h4 : |bb σ n s| ≤ K * uu s ^ 2 := by
        have h5 : |-σ * uu s / 2| ≤ uu s := by rw [abs_div, abs_mul, abs_neg, hσ, one_mul, abs_two, abs_of_pos hus]; linarith
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn2
        rw [bb, abs_pow, pow_add, mul_comm]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) h5 2) (by positivity) hK
        exact (pow_le_pow_left₀ (abs_nonneg _) (h5.trans ((b1s s hs1).trans (by linarith : B ≤ 1 + B))) j).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have h6 : 1 ≤ uu b * (uu s)⁻¹ := by rw [← div_eq_mul_inv, one_le_div hus]; exact uanti hsb
      have h7 : Cc n * (1 + (k + 1) * 4) ≤ C₁ := le_trans (by linarith) hsum
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      calc _ ≤ (|bb σ n s| * |J s| + Cc n * ρ) + (k + 1) * ρ * (|bb σ n s| * |Jm s| + Cc n * 4) := by gcongr
        _ = Cc n * (1 + (k + 1) * 4) * ρ + |bb σ n s| * (|J s| + (k + 1) * ρ * |Jm s|) := by ring
        _ ≤ C₁ * ρ * (uu b * (uu s)⁻¹) + K * uu s ^ 2 * (|J s| + (k + 1) * ρ * |Jm s|) := by
            refine add_le_add ((mul_le_mul_of_nonneg_right h7 hρ0).trans (le_mul_of_one_le_right (by positivity) h6)) (by gcongr)
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            have : 0 ≤ C₁ * (ρ * uu b) := by positivity
            nlinarith
  have hpow : ∀ s, b ≤ s → uu s ^ 4 ≤ uu b * (1 + B) ^ 2 * uu s ^ dd k := fun s hsb => by
    have hus := uu_pos s
    have h2 := b1s s (hs.le.trans (hb.trans hsb))
    have h3 : uu s ^ (3 - dd k) ≤ (1 + B) ^ 2 := (pow_le_pow_left₀ hus.le (h2.trans (by linarith : B ≤ 1 + B)) _).trans (pow_le_pow_right₀ (by linarith) (by rw [dd]; split_ifs <;> omega))
    have h4 : uu s ^ 4 = uu s * uu s ^ (3 - dd k) * uu s ^ dd k := by rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; have := dd_le k; omega
    rw [h4]; gcongr; exact uanti hsb
  have h2 : ∀ s ∈ Icc s₁ s₂, N s ≤ C₂ * (uu b * ρ) := fun s hs' => by
    have hus := uu_pos s₂
    simp only [N]
    rw [hJb s (hs'.2.trans hb), hm.zero s (hs'.2.trans (hb.trans hbS)), abs_zero, mul_zero, add_zero, mul_zero, add_zero]
    have h3 : (uu s)⁻¹ ≤ (uu s₂)⁻¹ := inv_anti₀ hus (uanti hs'.2)
    calc _ ≤ C₁ * (ρ * uu b) * (1 + (uu s₂)⁻¹) := by gcongr
      _ = C₁ * (1 + (uu s₂)⁻¹) * (uu b * ρ) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ C₁ * ((B + 1) * B) + K * (1 + B) ^ 2 * (1 + (k + 1) * 4) := by positivity
          linarith
  have h3 : ∀ b' ≥ s₂, ∫ s in s₂..b', N s * uu s ^ 2 ≤ C₂ * (uu b * ρ) := fun b' hb' => by
    have i1 : ∫ s in s₂..b', C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) * uu s ^ 2 ≤ C₁ * ((B + 1) * B) * (uu b * ρ) := by
      have e : ∫ s in s₂..b', C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) * uu s ^ 2 ≤ ∫ s in s₂..b', C₁ * (ρ * uu b) * (B + 1) * uu s := by
        refine intervalIntegral.integral_mono_on hb' ((by fun_prop : Continuous fun s => C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) * uu s ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun s => C₁ * (ρ * uu b) * (B + 1) * uu s).intervalIntegrable _ _) fun s hs' => ?_
        have hus := uu_pos s
        have : (1 + (uu s)⁻¹) * uu s ^ 2 = (uu s + 1) * uu s := by field_simp
        rw [mul_assoc, this, ← mul_assoc]
        gcongr; exact b1s s (hs.le.trans hs'.1)
      rw [intervalIntegral.integral_const_mul, int_uu] at e
      refine e.trans ?_
      calc _ ≤ C₁ * (ρ * uu b) * (B + 1) * B := by gcongr; linarith [b1s s₂ hs.le, uu_pos b']
        _ = _ := by ring
    have i2 : ∫ s in s₂..b', uu s ^ 4 * |J s| ≤ uu b * (1 + B) ^ 2 * ρ := by
      refine (supp_int (f := fun s => uu s ^ 4 * |J s|) (by fun_prop) (fun s => by have := uu_pos s; positivity) (b := b) (S := S) (fun s hs' => by rw [hJb s hs', abs_zero, mul_zero]) (fun s hs' => by rw [h.J0 s hs', abs_zero, mul_zero]) hbS s₂ b').trans ?_
      rw [hρ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hbS ((by fun_prop : Continuous fun s => uu s ^ 4 * |J s|).intervalIntegrable _ _) ((by fun_prop : Continuous fun s => uu b * (1 + B) ^ 2 * (uu s ^ dd k * |J s|)).intervalIntegrable _ _) fun s hs' => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpow s hs'.1) (abs_nonneg _)
    have i3 : ∫ s in s₂..b', uu s ^ 4 * |Jm s| ≤ uu b * (1 + B) ^ 2 * 4 := by
      refine (supp_int (f := fun s => uu s ^ 4 * |Jm s|) (by fun_prop) (fun s => by have := uu_pos s; positivity) (b := S) (S := Sm) (fun s hs' => by rw [hm.zero s hs', abs_zero, mul_zero]) (fun s hs' => by rw [hm.src.J0 s hs', abs_zero, mul_zero]) hm.le s₂ b').trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mono_int (f := fun s => uu s ^ dd k * |Jm s|) (by fun_prop) (fun r => by have := uu_pos r; positivity) (hs.le.trans (hb.trans hbS))).trans hm.bd) (by positivity))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hm.le ((by fun_prop : Continuous fun s => uu s ^ 4 * |Jm s|).intervalIntegrable _ _) ((by fun_prop : Continuous fun s => uu b * (1 + B) ^ 2 * (uu s ^ dd k * |Jm s|)).intervalIntegrable _ _) fun s hs' => ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpow s (hbS.trans hs'.1)) (abs_nonneg _)
    have e : ∀ s, N s * uu s ^ 2 = C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) * uu s ^ 2 + (K * (uu s ^ 4 * |J s|) + K * ((k + 1) * ρ) * (uu s ^ 4 * |Jm s|)) := fun s => by simp only [N]; ring
    simp only [e]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun s => C₁ * (ρ * uu b) * (1 + (uu s)⁻¹) * uu s ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun s => K * (uu s ^ 4 * |J s|) + K * ((k + 1) * ρ) * (uu s ^ 4 * |Jm s|)).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous fun s => K * (uu s ^ 4 * |J s|)).intervalIntegrable _ _) ((by fun_prop : Continuous fun s => K * ((k + 1) * ρ) * (uu s ^ 4 * |Jm s|)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have i4 := mul_le_mul_of_nonneg_left i2 hK
    have i5 := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ K * ((k + 1) * ρ))
    have i6 : 0 ≤ C₁ * (1 + (uu s₂)⁻¹) * (uu b * ρ) := by have := uu_pos s₂; positivity
    calc _ ≤ C₁ * ((B + 1) * B) * (uu b * ρ) + (K * (uu b * (1 + B) ^ 2 * ρ) + K * ((k + 1) * ρ) * (uu b * (1 + B) ^ 2 * 4)) := add_le_add i1 (add_le_add i4 i5)
      _ ≤ C₁ * (1 + (uu s₂)⁻¹) * (uu b * ρ) + (C₁ * ((B + 1) * B) * (uu b * ρ) + (K * (uu b * (1 + B) ^ 2 * ρ) + K * ((k + 1) * ρ) * (uu b * (1 + B) ^ 2 * 4))) := le_add_of_nonneg_left i6
      _ = _ := by simp only [C₂]; ring
  refine (H cN h1 h2 h3 p hp).trans (le_of_eq (by ring))

end WaveTransform.RComp
