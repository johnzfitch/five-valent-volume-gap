/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: for four equal outer spins the unit vectors at a level are, near the low end, one left solution with one
phase (`exists_wave`). This is `ConservedQuantity.Share.exists_wave` with the values of the wave in place of their moduli.
-/
import ConservedQuantity.ShareWave

namespace PairingMeasurements.Prof

open TwoReflections TwoReflections.Left TwoReflections.Count HalfStrip PhaseRule PhaseRule.Rule VolumeGap Filter Topology Finset ConservedQuantity ConservedQuantity.Share

/-- What is used of the wave at one level, with the phase of the wave. -/
structure WaveOn (S R b i : ℕ) (C p : ℝ) (g : Fun) (W : ℤ × ℤ → ℂ) : Prop where
  one : 1 ≤ Real.log (b + 1)
  pos : 0 < p
  small : p * Real.log (b + 1) ≤ C
  near : Near S R C p g
  low : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ s ∈ gridSite S b b b b, Mode.row s ≤ √((b : ℝ) + 1) →
    W s = Complex.I ^ ((s.1 + s.2 - S) / 2) * (Mode.wt S (Mode.dia S s) (Mode.row s) : ℂ) * (κ * Mode.lat S 0 0 g (s.1 / 2) (s.2 / 2))
  bound : ∀ s ∈ gridSite S b b b b, ‖W s‖ ^ 2 ≤ C / Mode.row s
  norm : |∑ s : gridSite S b b b b, ‖W s‖ ^ 2 - 2 * Mode.kappa S R * Real.log (b + 1)| ≤ C
  close : ∀ u : gridSite S b b b b → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S b b b b s s' : ℂ) * u s' = level (gridMatrix 2 2 S b b b b) i * u s) → ∑ s, ‖u s‖ ^ 2 = 1 →
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∑ s, ‖u s - ζ * (((√(∑ s : gridSite S b b b b, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)‖ ^ 2 ≤ C * ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ)

/-- The mode near the low end. -/
lemma mode_at {S R b : ℕ} (hS2 : Even S) {p : ℝ} (g : Fun) (b' : ℕ → ℝ → ℂ) {s : ℤ × ℤ} (hs : s ∈ gridSite S b b b b)
    (hr : Mode.row s ≤ √((b : ℝ) + 1)) :
    Mode.mode S 0 0 R 0 p ((b : ℝ) + 1) g b' s = Complex.I ^ ((s.1 + s.2 - S) / 2) * (Mode.wt S (Mode.dia S s) (Mode.row s) : ℂ) * (Mode.kap S R 0 p ((b : ℝ) + 1) * Mode.lat S 0 0 g (s.1 / 2) (s.2 / 2)) := by
  have hS0 : S % 2 = 0 := Nat.even_iff.1 hS2
  have hM0 : (0 : ℝ) < b + 1 := by positivity
  obtain ⟨i, k, rfl, hon⟩ := Mode.site_left (S := S) (a := 0) (dn := 0) (lam := 0) (by omega) (pattern_zero b) hs
  obtain ⟨c1, -, c3⟩ := Mode.coord_left (S := S) (i := i) (k := k)
  obtain ⟨n1, n2⟩ := Mode.diag_real hon
  rw [← c3] at n1 n2
  have e1 : (2 * i) / 2 = i := by omega
  have e2 : (2 * k + (S : ℤ) % 2) / 2 = k := by omega
  dsimp only
  rw [e1, e2]
  set q : ℤ × ℤ := (2 * i, 2 * k + (S : ℤ) % 2) with hqd
  have eL : Mode.leftAmp S 0 0 g (Mode.dia S q + 1) (Mode.row q) = Mode.lat S 0 0 g i k :=
    Mode.leftAmp_eq (by push_cast; rw [n1, c1]; ring) (by push_cast; rw [n1, c1]; ring) (by omega)
  unfold Mode.mode Mode.vec Mode.modeAmp Mode.mixAmp
  rw [Mode.chi_one (Real.sqrt_pos.2 hM0) hr, eL]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul]
  rfl

theorem exists_wave {S : ℕ} (hS : 0 < S) (hS2 : Even S) {e : ℕ → {q // IsFixedRecord S q}} (H : Good S 0 0 0 e) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ B₀ : ℕ, ∀ b, B₀ ≤ b → ∃ p g W, WaveOn S (e i).1.1 b i C p g W := by
  have hS0 : S % 2 = 0 := Nat.even_iff.1 hS2
  obtain ⟨n, a, ha, hg⟩ := H.gap i
  obtain ⟨C, F, K, hC, B₁, hQ⟩ := Mode.quasi_mode_vector (m := 0) (dn := 0) (lam := 0) hS (by omega) (by simp) (by simp) (e i).2
  obtain ⟨B, hB⟩ := Count.profile_bound S (e i).1.1
  obtain ⟨hp1, hp2, Kp, hKp, hp3⟩ := psi_facts S 0 0 0 (e i).1.1
  set D : ℝ := S + 1 with hD
  have hSr : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hκ := Mode.kappa_pos S (e i).1.1
  have hz := Mode.zz_nonneg
  have hT := target_pos (m := 0) (dn := 0) (lam := 0) (e i).1
  set c3 : ℝ := (F + K + B * 2) ^ 2 * ((S + 1) * 32) + Mode.kappa S (e i).1.1 * (168 * (2 * S + 2 + 2 * D)) with hc3
  set c4 : ℝ := 600 * C / a ^ 2 with hc4
  set CC : ℝ := |F| + (F + K) ^ 2 + c3 + c4 + (target 0 0 0 (e i).1 + Kp) with hCC
  have p3 : 0 ≤ c3 := by positivity
  have p4 : 0 ≤ c4 := by positivity
  have p1 := abs_nonneg F
  have p2 := sq_nonneg (F + K)
  refine ⟨CC, by positivity, ?_⟩
  have hsize : Tendsto (size) (patt 0 0 0) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left))
  obtain ⟨B₀, h⟩ := eventually_patt.1 (((hg.and (tendsto_len.eventually (eventually_log n))).and (tendsto_len.eventually_ge_atTop 1)).and
    (hsize.eventually_ge_atTop (10 * D + 16)))
  refine ⟨max B₀ B₁, fun b hb => ?_⟩
  have hp := pattern_zero b
  have hse := second_eq b
  obtain ⟨⟨⟨⟨hL0, g1, g2, g3, j₀, g0, g4⟩, hl⟩, hL1⟩, hbig⟩ := h b b b b hp (by rw [hse]; exact (le_max_left _ _).trans hb)
  obtain ⟨p, hp0, -, heq, g, b', b'', b''', E, q1, q2⟩ := hQ b b b b hp (by rw [hse]; exact (le_max_right _ _).trans hb) (b + 1) (by rw [hse])
  have hsz : size (b, b, b, b) = (b : ℝ) + 1 := by unfold size; rw [hse]
  have P := Mode.pat_of_pattern (S := S) hp
  have hcast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
  rw [hse, hcast, show ((S : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) + |((0 : ℤ) : ℝ)| + 1) = D by rw [hD]; simp] at P
  rw [hcast] at heq E q1 q2
  rw [hsz] at hL0 g1 g2 g3 hl hL1 hbig
  simp only [hsz] at g0 g4
  have hM16 : (16 : ℝ) ≤ (b : ℝ) + 1 := by linarith
  have hM0 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hy := g2 _ ⟨p, hp0, rfl, heq⟩
  have hn0 : (0 : ℕ) % 2 = S % 2 := by omega
  refine ⟨p, g, Mode.mode S 0 0 (e i).1.1 0 p ((b : ℝ) + 1) g b', hL1, hp0.1, ?_, near_mono ⟨E.left, E.waveS⟩ ?_, ⟨_, ?_, fun s hs hr => mode_at hS2 g b' hs hr⟩, fun s hs => ?_, ?_, fun u hu hu1 => ?_⟩
  · have h5 := hp3 0 ⟨le_rfl, zero_le_one⟩ p ⟨hp0.1.le, hp0.2.le⟩
    rw [hp1, sub_zero, sub_zero, abs_of_pos hp0.1] at h5
    have h6 : p * Real.log ((b : ℝ) + 1) + psi S 0 0 0 (e i).1.1 p = target 0 0 0 (e i).1 := by unfold psi target; linarith
    have h7 := mul_le_mul_of_nonneg_left hp0.2.le hKp.le
    linarith [(abs_le.1 h5).1]
  · linarith [le_abs_self F]
  · have := (Mode.norm_pow_I hM0 p).1
    rw [Mode.kap, norm_mul, Mode.norm_reflRight _ _ _ hp0.1, one_mul]; exact this
  · obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := Mode.site_facts hS hs
    have hN0 : 0 < Mode.row s := by linarith
    have h5 := (Mode.amp_close hn0 hS hp hp0.1 hM16 hB E hs).2
    unfold Mode.mode Mode.vec
    rw [norm_mul, norm_mul, Mode.norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (Mode.wt_nonneg _ _ _), mul_pow]
    calc _ ≤ 1 / Mode.row s * (F + K) ^ 2 := mul_le_mul (Mode.wt_sq_le hdS hN0) (pow_le_pow_left₀ (norm_nonneg _) h5 2) (sq_nonneg _) (by positivity)
      _ = (F + K) ^ 2 / Mode.row s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hN0.le
  · have k1 := Mode.mode_norm hn0 hS hp P hp0.1 hM16 (by linarith) hB E
    have k2 := Mode.flat_norm hn0 hS hp P (by push_cast; linarith) (e i).2.1 (e i).2.2.1 (e i).2.2.2 hp0.1 hp0.2.le
    refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans ?_)
    push_cast
    have : (F + K + B * 2) ^ 2 * ((S + 1) * 32) + Mode.kappa S (e i).1.1 * (168 * (2 * 0 + 0 + 2 * S + 2 + 2 * D)) = c3 := by rw [hc3]; ring
    linarith
  · have hg0 : 0 < 2 * ((b : ℝ) + 1) * (a / Real.log ((b : ℝ) + 1) ^ n) := by positivity
    rw [← hy] at g3 g4
    obtain ⟨ζ, z1, z2⟩ := Mode.near_eigenvector (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := b) (a₃ := b) (a₄ := b) (a₅ := b))
      (W := fun s => Mode.mode S 0 0 (e i).1.1 0 p ((b : ℝ) + 1) g b' s) (u := u) (t := 2 * ((b : ℝ) + 1) * ((e i).1.1 * p)) (ε := √((2 * ((b : ℝ) + 1)) ^ 2 * (300 * C * (1 / √((b : ℝ) + 1)))))
      (μ := level (gridMatrix 2 2 S b b b b) i) (by linarith) hg0 (Real.sqrt_nonneg _) (by
        rw [Real.sq_sqrt (by positivity)]
        refine q2.trans ?_
        have h5 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (2 * ((b : ℝ) + 1)) ^ 2 * (300 * C * (1 / √((b : ℝ) + 1))) by positivity)
        linarith) g4 g3 hu hu1
    exact ⟨ζ, z1, z2.trans ((vector_rate hM0 ha hL0 hC hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))⟩

end PairingMeasurements.Prof
