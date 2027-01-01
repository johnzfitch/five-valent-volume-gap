/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 11: the mass of a state outside a large window of the pair `(1, 2)` is small (`state_mass`).
-/
import ConservedQuantity.DigamLocal

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ThreePairings PairingMeasurements PairingMeasurements.Radial PairingMeasurements.State PairingMeasurements.StateSite SectorRow SectorDat Filter Topology
open PairingMeasurements.Wave (md md_bounds norm_ew harmonic_bounds)

lemma sum_sq_inv (n : ℕ) : ∑ i ∈ range n, (1 / (1 + (i : ℝ))) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; norm_num
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have : (1 / (1 + (n : ℝ))) ^ 2 ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hn'.ne' (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- The harmonic sum outside a window. -/
lemma harm_out {n : ℕ} {M B y : ℝ} (hn : 0 < n) (hB : 1 ≤ B) (hy : 1 ≤ y) (hM : 0 < M) (hnM : n ≤ 2 * M) :
    ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y ∨ M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) ≤ 7 + Real.log B + 2 * Real.log y := by
  have hlB := Real.log_nonneg hB
  have hly := Real.log_nonneg hy
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  have a1 : ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y), 1 / (1 + (i : ℝ)) ≤ 3 + Real.log y := by
    have h1 : ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y), 1 / (1 + (i : ℝ)) ≤ ∑ i ∈ range ⌊y⌋₊, 1 / (1 + (i : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity
      have h2 := (mem_filter.1 hi).2
      exact mem_range.2 (Nat.le_floor (by push_cast; linarith))
    refine h1.trans ((harmonic_bounds _).2.trans ?_)
    have h3 : Real.log (1 + (⌊y⌋₊ : ℝ)) ≤ Real.log (2 * y) := Real.log_le_log (by positivity) (by linarith [Nat.floor_le (show 0 ≤ y by linarith)])
    rw [Real.log_mul two_ne_zero (by positivity)] at h3
    linarith
  have a2 : ∑ i ∈ (range n).filter (fun i : ℕ => M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) ≤ 4 + Real.log B + Real.log y := by
    have hx : 0 < M / (y * B) := by positivity
    set k := ⌊M / (y * B)⌋₊ with hk
    have hsub : ∀ i ∈ (range n).filter (fun i : ℕ => M / y < B * (1 + (i : ℝ))), k ≤ i ∧ i < n := fun i hi => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      refine ⟨?_, mem_range.1 h1⟩
      have h3 : M / (y * B) < 1 + i := by rw [← div_div, div_lt_iff₀ (by linarith)]; linarith
      have h4 := (Nat.floor_le hx.le).trans_lt h3
      have : k < 1 + i := by exact_mod_cast h4
      omega
    by_cases hkn : k ≤ n
    · have h1 : ∑ i ∈ (range n).filter (fun i : ℕ => M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) ≤ ∑ i ∈ Ico k n, 1 / (1 + (i : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Ico.2 (hsub i hi)) fun _ _ _ => by positivity
      refine h1.trans ?_
      rw [sum_Ico_eq_sub _ hkn]
      have h2 := (harmonic_bounds n).2
      have h3 := (harmonic_bounds k).1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h4 : Real.log (1 + n) ≤ Real.log (2 * 2 * M) := Real.log_le_log (by positivity) (by linarith)
      have h5 : Real.log (M / (y * B)) ≤ Real.log (1 + k) := Real.log_le_log hx (by rw [add_comm]; exact (Nat.lt_floor_add_one _).le)
      rw [Real.log_mul (by norm_num) hM.ne', Real.log_mul two_ne_zero two_ne_zero] at h4
      rw [Real.log_div hM.ne' (by positivity), Real.log_mul (by positivity) (by positivity)] at h5
      linarith
    · rw [sum_eq_zero]
      · linarith
      · intro i hi
        have := hsub i hi
        omega
  have a3 : ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y ∨ M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) ≤
      ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y), 1 / (1 + (i : ℝ)) + ∑ i ∈ (range n).filter (fun i : ℕ => M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) := by
    rw [filter_or]
    have := sum_union_inter (s₁ := (range n).filter fun i : ℕ => 1 + (i : ℝ) < y) (s₂ := (range n).filter fun i : ℕ => M / y < B * (1 + (i : ℝ))) (f := fun i : ℕ => 1 / (1 + (i : ℝ)))
    have h0 : 0 ≤ ∑ i ∈ (range n).filter (fun i : ℕ => 1 + (i : ℝ) < y) ∩ (range n).filter (fun i : ℕ => M / y < B * (1 + (i : ℝ))), 1 / (1 + (i : ℝ)) := sum_nonneg fun _ _ => by positivity
    linarith
  linarith

/-- One sector. -/
lemma mass_one {S i : ℕ} {r : ℕ × ℕ} (hS : 0 < S) (hS2 : Even S) (hR0 : 0 < r.1) (hR : r.1 ≤ S) (hR2 : r.1 % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {p : ℕ → ℝ} (hg : ∀ᶠ b in atTop, GridWave S i r Cg b (p b))
    {H : ℤ} (hH : H ∈ sectors S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b : ℕ in atTop, ∀ y : ℝ, 1 ≤ y → ∀ ψ, IsState S 0 b i ψ →
      ‖inner ℂ ψ (op (spins S 0 b) 1 2 (fun l => 1 - win y (((b : ℝ) + 1) / y) l) (pr (spins S 0 b) (yy 0 b H) ψ))‖ ≤ C * (1 + Real.log y) / bigL 0 b := by
  obtain ⟨al, be, Δ, C₀, K, hbe, hsum, hK, hc⟩ := sec_coords hS hS2 hR0 hR hR2 hCg hg hH
  obtain ⟨_, C₂, _, hC₂, hmd⟩ := md_bounds al be Δ 1 hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  have hlB : 0 ≤ Real.log (1 + al) := Real.log_nonneg (by linarith)
  refine ⟨3 * (K ^ 2 * C₂) * (7 + Real.log (1 + al)) + 18 * K ^ 2 + 12 * K, by positivity, ?_⟩
  have hL : Tendsto (bigL 0) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto 0)
  filter_upwards [hc, hL.eventually_ge_atTop 1] with b hb hL1 y hy ψ hψ
  obtain ⟨m, P, P', hP, hD, -, hn1, -, hst⟩ := hb
  obtain ⟨t, c, ρ, ht, hct, -, hρ0, hρ, hz⟩ := hst ψ hψ
  have hψi : ψ ∈ invariantSpace (spins S 0 b) := by rcases hψ with h | h <;> exact h.1
  generalize hDD : dat _ _ _ _ m.F = D at *
  have hly := Real.log_nonneg hy
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  obtain ⟨L, hLd⟩ : ∃ L, L = bigL 0 b := ⟨_, rfl⟩
  rw [← hLd] at hct hz hL1 ⊢
  have hL0 : 0 < L := by linarith
  have hsL : √L ^ 2 = L := Real.sq_sqrt hL0.le
  rw [mass_sec hP.frame _ hψi, Complex.norm_real]
  have hN : ∀ l, 0 ≤ 1 - win y (((b : ℝ) + 1) / y) l ∧ 1 - win y (((b : ℝ) + 1) / y) l ≤ 1 := fun l => by unfold win; split_ifs <;> simp
  rw [Real.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hN _).1 (sq_nonneg _))]
  -- one coordinate
  have h1 : ∀ i ∈ range D.n, (1 - win y (((b : ℝ) + 1) / y) (D.ell i)) * ‖co m.e ψ i‖ ^ 2 ≤
      3 * (K ^ 2 * C₂ / L) * (if (1 + (i : ℝ) < y ∨ ((b : ℝ) + 1) / y < (1 + al) * (1 + (i : ℝ))) then 1 / (1 + (i : ℝ)) else 0) + 6 * K ^ 2 / L * ((1 / (1 + (i : ℝ))) ^ 2 + 1 / D.n) + 3 * ρ i ^ 2 := fun i hi => by
    have hi' := mem_range.1 hi
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hp : (0 : ℝ) < 1 + i := by positivity
    have a1 : ‖c * Wave.ew D t i‖ ^ 2 ≤ K ^ 2 * C₂ / L * (1 / (1 + (i : ℝ))) := by
      rw [norm_mul, mul_pow, norm_ew]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hct 2
      rw [div_pow, hsL] at h2
      refine (mul_le_mul h2 (hmd D hD t ht i hi').1 (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have a2 : (K / √L * er D.n i) ^ 2 ≤ 2 * K ^ 2 / L * ((1 / (1 + (i : ℝ))) ^ 2 + 1 / D.n) := by
      have h3 : (1 / √(D.n : ℝ)) ^ 2 = 1 / D.n := by rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      have h4 : er D.n i ^ 2 ≤ 2 * ((1 / (1 + (i : ℝ))) ^ 2 + 1 / D.n) := by
        unfold er; rw [← h3]; nlinarith [sq_nonneg (1 / (1 + (i : ℝ)) - 1 / √(D.n : ℝ))]
      rw [mul_pow, div_pow, hsL]
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (by ring))
    have a3 : ‖co m.e ψ i‖ ≤ ‖c * Wave.ew D t i‖ + K / √L * er D.n i + ρ i := by
      have h5 := norm_add_le (c * Wave.ew D t i) (co m.e ψ i - c * Wave.ew D t i)
      rw [add_sub_cancel] at h5
      linarith [hz i hi']
    have a4 : ‖co m.e ψ i‖ ^ 2 ≤ 3 * ‖c * Wave.ew D t i‖ ^ 2 + 3 * (K / √L * er D.n i) ^ 2 + 3 * ρ i ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) a3 2).trans ?_
      nlinarith [sq_nonneg (‖c * Wave.ew D t i‖ - K / √L * er D.n i), sq_nonneg (‖c * Wave.ew D t i‖ - ρ i), sq_nonneg (K / √L * er D.n i - ρ i)]
    have r0 : 0 ≤ 6 * K ^ 2 / L * ((1 / (1 + (i : ℝ))) ^ 2 + 1 / D.n) + 3 * ρ i ^ 2 := by positivity
    by_cases hw : (1 + (i : ℝ) < y ∨ ((b : ℝ) + 1) / y < (1 + al) * (1 + (i : ℝ)))
    · rw [ite_eq_left hw]
      refine (mul_le_of_le_one_left (sq_nonneg _) (hN _).2).trans (a4.trans ?_)
      calc _ ≤ 3 * (K ^ 2 * C₂ / L * (1 / (1 + (i : ℝ)))) + 3 * (2 * K ^ 2 / L * ((1 / (1 + (i : ℝ))) ^ 2 + 1 / D.n)) + 3 * ρ i ^ 2 := by linarith
        _ = _ := by ring
    · rw [not_or, not_lt, not_lt] at hw
      have h6 : win y (((b : ℝ) + 1) / y) (D.ell i) = 1 := by
        unfold win Dat.ell
        rw [hD.al]
        exact ite_eq_left ⟨by linarith [hw.1], by nlinarith [hw.2, mul_nonneg hal hi0]⟩
      rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; exact hw), h6, sub_self, zero_mul, mul_zero, zero_add]
      exact r0
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel (by linarith), ← sum_filter]
  have b1 := harm_out (n := D.n) (M := (b : ℝ) + 1) (B := 1 + al) (y := y) D.hn (by linarith) hy (by positivity) (by linarith)
  have b2 : ∑ i ∈ range D.n, (1 / (1 + (i : ℝ))) ^ 2 ≤ 2 := by
    have h0 : 0 ≤ 1 / (D.n : ℝ) := by positivity
    linarith [sum_sq_inv D.n]
  have b3 : bigM 0 b ^ (-(1 / 4) : ℝ) ≤ 4 / L := by
    have hM0 : (0 : ℝ) < bigM 0 b := by rw [bigM_zero]; positivity
    have h7 : Real.exp (L / 4) ≥ L / 4 := by linarith [Real.add_one_le_exp (L / 4)]
    rw [Real.rpow_def_of_pos hM0, show Real.log (bigM 0 b) = L from hLd.symm, show L * -(1 / 4) = -(L / 4) by ring, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hL0]
    linarith
  have b4 : 3 * ∑ i ∈ range D.n, ρ i ^ 2 ≤ 12 * K / L := by
    calc _ ≤ 3 * (K * (4 / L)) := by linarith [hρ.trans (mul_le_mul_of_nonneg_left b3 hK)]
      _ = _ := by ring
  have b5 : 6 * K ^ 2 / L * (∑ i ∈ range D.n, (1 / (1 + (i : ℝ))) ^ 2 + 1) ≤ 18 * K ^ 2 / L := by
    calc _ ≤ 6 * K ^ 2 / L * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have b6 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 3 * (K ^ 2 * C₂ / L) by positivity)
  refine (add_le_add (add_le_add b6 b5) b4).trans ?_
  rw [show 3 * (K ^ 2 * C₂ / L) * (7 + Real.log (1 + al) + 2 * Real.log y) + 18 * K ^ 2 / L + 12 * K / L = (3 * (K ^ 2 * C₂) * (7 + Real.log (1 + al) + 2 * Real.log y) + 18 * K ^ 2 + 12 * K) / L by ring]
  refine div_le_div_of_nonneg_right ?_ hL0.le
  have c1 : 0 ≤ 3 * (K ^ 2 * C₂) := by positivity
  nlinarith [mul_nonneg c1 (mul_nonneg hlB hly), mul_nonneg c1 hly, mul_nonneg (sq_nonneg K) hly, mul_nonneg hK hly]

/-- **The mass outside the window.** -/
theorem state_mass {S i : ℕ} {r : ℕ × ℕ} (hS : 0 < S) (hS2 : Even S) (hR0 : 0 < r.1) (hR : r.1 ≤ S) (hR2 : r.1 % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {p : ℕ → ℝ} (hg : ∀ᶠ b in atTop, GridWave S i r Cg b (p b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b : ℕ in atTop, ∀ y : ℝ, 1 ≤ y → ∀ ψ, IsState S 0 b i ψ →
      ‖inner ℂ ψ (op (spins S 0 b) 1 2 (fun l => 1 - win y (((b : ℝ) + 1) / y) l) ψ)‖ ≤ C * (1 + Real.log y) / bigL 0 b := by
  have h : ∀ H ∈ sectors S, _ := fun H hH => mass_one (i := i) hS hS2 hR0 hR hR2 hCg hg hH
  choose! C hC h using h
  refine ⟨∑ H ∈ sectors S, C H, sum_nonneg hC, ?_⟩
  filter_upwards [(eventually_all_finset _).2 h, eventually_ge_atTop S] with b hb hbS y hy ψ hψ
  have e : ∀ f : ℝ → ℝ, op (spins S 0 b) 1 2 f ψ = ∑ H ∈ sectors S, op (spins S 0 b) 1 2 f (pr (spins S 0 b) (yy 0 b H) ψ) := fun f => by
    conv_lhs => rw [← pr_sum hbS ψ]
    exact map_sum _ _ _
  rw [e, inner_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun H hH => hb H hH y hy ψ hψ).trans (le_of_eq ?_))
  rw [sum_mul, sum_div]

end ConservedQuantity.Digam
