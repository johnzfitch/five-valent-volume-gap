/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the bounds that one quadratic factor
carries over. The auxiliary quantity `γ_j` is comparable to the scale `1/ρ_j`; this gives the lower bound of
the ratios, `|2β_j - 1| ≲ ρ_j`, and the quotients `(1 - β_j)/β_j` up to a factor that telescopes.
-/
import LowerDegrees.EndsChain

namespace LowerDegrees

/-- The scale `1/ρ` changes by a bounded amount. -/
structure EndsScale (a : ℕ) (ρ : ℕ → ℝ) (Λ R : ℝ) : Prop where
  pos : ∀ j ≤ a + 1, 0 < ρ j
  le : ∀ j ≤ a + 1, ρ j ≤ R
  lip : ∀ j ≤ a, |1 / ρ (j + 1) - 1 / ρ j| ≤ Λ
  first : 1 ≤ ρ 0
  last : 1 ≤ ρ (a + 1)

/-- What is known about the ratios after `i` factors; `q` is the quotient `(1 - β)/β` of the original
measure. -/
structure EndsState (a : ℕ) (ρ q : ℕ → ℝ) (i : ℕ) (K : ℝ) (β : ℕ → ℝ) : Prop where
  floor : ∀ j ≤ a + 1, 1 / K ≤ β j
  near : ∀ j ≤ a + 1, |2 * β j - 1| ≤ K * ρ j
  last : β (a + 1) = 1
  quot : ∃ Ω : ℕ → ℝ, (∀ j ≤ a, ρ j ^ (2 * i) / K ≤ Ω j ∧ Ω j ≤ K * ρ j ^ (2 * i)) ∧
    ∀ j < a, (1 - β (j + 1)) / β (j + 1) = q (j + 1) * (Ω (j + 1) / Ω j)

section
variable {a : ℕ} {ρ q q₂ : ℕ → ℝ} {Λ R : ℝ}

theorem EndsScale.R1 (h : EndsScale a ρ Λ R) : 1 ≤ R := h.first.trans (h.le 0 (by omega))
theorem EndsScale.Λ0 (h : EndsScale a ρ Λ R) : 0 ≤ Λ := (abs_nonneg _).trans (h.lip 0 (by omega))

theorem ends_adj {x y Λ R : ℝ} (hx : 0 < x) (hy : 0 < y) (hyR : y ≤ R) (hΛ : 0 ≤ Λ) (h : 1 / x ≤ 1 / y + Λ) :
    y ≤ (1 + Λ * R) * x := by
  have : y * (1 / x) ≤ 1 + Λ * R := by
    calc _ ≤ y * (1 / y + Λ) := mul_le_mul_of_nonneg_left h hy.le
      _ = 1 + Λ * y := by field_simp
      _ ≤ _ := by gcongr
  rwa [mul_one_div, div_le_iff₀ hx] at this

theorem EndsScale.adj (h : EndsScale a ρ Λ R) {j : ℕ} (hj : j ≤ a) :
    ρ (j + 1) ≤ (1 + Λ * R) * ρ j ∧ ρ j ≤ (1 + Λ * R) * ρ (j + 1) := by
  have l := abs_le.1 (h.lip j hj)
  exact ⟨ends_adj (h.pos j (by omega)) (h.pos _ (by omega)) (h.le _ (by omega)) h.Λ0 (by linarith),
    ends_adj (h.pos _ (by omega)) (h.pos j (by omega)) (h.le _ (by omega)) h.Λ0 (by linarith)⟩

/-- The scalar step of the lower bound for `γ`. -/
theorem ends_low_step {N N' κ c C Λ E b b' : ℝ} (hN : 0 < N) (hN' : 0 < N') (hκ : 0 ≤ κ)
    (hb : c ≤ b) (hb1 : b ≤ 1) (h1 : 2 * b - 1 ≤ C / N') (h2 : 2 * b' - 1 ≤ C / N) (hb' : 0 < b')
    (hC : 0 ≤ C) (hΛ : N' ≤ N + Λ) (hE : N / N' ≤ E) (hκ2 : κ * (Λ + C + C * E) ≤ c) {g : ℝ}
    (hg : κ * N ≤ g) : κ * N' ≤ b + (1 - b) / b' * g := by
  have g0 : 0 ≤ g := (by positivity : 0 ≤ κ * N).trans hg
  have r : 1 - C / N' - C / N ≤ (1 - b) / b' := by
    rw [le_div_iff₀ hb']
    have x0 : 0 ≤ C / N' := by positivity
    have y0 : 0 ≤ C / N := by positivity
    rcases le_or_gt (1 - C / N' - C / N) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hb'.le).trans (by linarith)
    · nlinarith [mul_nonneg x0 y0, mul_nonneg y0 y0]
  have r0 : 0 ≤ (1 - b) / b' := div_nonneg (by linarith) hb'.le
  have s1 : (1 - C / N' - C / N) * (κ * N) ≤ (1 - b) / b' * g :=
    (mul_le_mul_of_nonneg_right r (by positivity)).trans (mul_le_mul_of_nonneg_left hg r0)
  have s2 : (1 - C / N' - C / N) * (κ * N) = κ * N - κ * (C * (N / N')) - κ * C := by field_simp
  have s3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hC) hκ
  have s4 := mul_le_mul_of_nonneg_left hΛ hκ
  rw [s2] at s1
  nlinarith

section
variable {s t K : ℝ} {u u' βs βt β' : ℕ → ℝ} {i : ℕ}

theorem ends_gam_low (H : EndsScale a ρ Λ R) (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs)
    (h2 : EndsRatio t u βt) (hK : 1 ≤ K) (S1 : EndsState a ρ q i K βs) (S2 : EndsState a ρ q₂ i K βt) :
    ∀ j ≤ a + 1, 1 / (K * (Λ + K + K * (1 + Λ * R) + 1)) * (1 / ρ j) ≤ endsGam s t βs βt j := by
  have hΛ := H.Λ0
  have hR := H.R1
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (K * (Λ + K + K * (1 + Λ * R) + 1)) := ⟨_, rfl⟩
  have hd : 0 < Λ + K + K * (1 + Λ * R) + 1 := by positivity
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ * (Λ + K + K * (1 + Λ * R)) ≤ 1 / K := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hK0]; nlinarith
  rw [← hκ]
  intro j
  induction j with
  | zero =>
    intro _
    rw [ends_gam_zero hs hst h1 h2]
    have r0 := H.pos 0 (by omega)
    have e1 : 1 / ρ 0 ≤ 1 := by rw [div_le_one r0]; exact H.first
    have e2 : κ ≤ 1 := by
      rw [hκ, div_le_one (by positivity)]
      have : 0 ≤ K * (1 + Λ * R) := by positivity
      nlinarith
    calc _ ≤ 1 * 1 := mul_le_mul e2 e1 (by positivity) zero_le_one
      _ = 1 := one_mul _
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have r0 := H.pos j (by omega)
    have r1 := H.pos (j + 1) hj
    have p := h2.pos j
    have e : endsGam s t βs βt (j + 1) = βs (j + 1) + (1 - βs (j + 1)) / βt j * endsGam s t βs βt j := by
      have := ends_gam_succ hs hst h1 h2 j
      field_simp; linear_combination this
    rw [e]
    refine ends_low_step (c := 1 / K) (C := K) (Λ := Λ) (E := 1 + Λ * R) (by positivity) (by positivity) κ0.le (S1.floor _ hj)
      (h1.le_one _) ?_ ?_ p hK0.le ?_ ?_ κ1 i1
    · rw [div_div_eq_mul_div, div_one]; exact (abs_le.1 (S1.near _ hj)).2
    · rw [div_div_eq_mul_div, div_one]; exact (abs_le.1 (S2.near _ (by omega))).2
    · linarith [(abs_le.1 (H.lip j (by omega))).2]
    · rw [div_div_eq_mul_div, div_one, one_div_mul_eq_div, div_le_iff₀ r0]; exact (H.adj (by omega)).1

theorem ends_gam_up (H : EndsScale a ρ Λ R) (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs)
    (h2 : EndsRatio t u βt) (hK : 1 ≤ K) (S1 : EndsState a ρ q i K βs) {c : ℝ} (hc : 0 < c)
    (hq : ∀ j < a, 0 ≤ q (j + 1) ∧ q (j + 1) * (ρ (j + 1) / ρ j) ^ (2 * i + 1) ≤ 1 - c * ρ (j + 1)) :
    ∀ j ≤ a + 1, endsGam s t βs βt j ≤ (K * (K / c + K * R) + R) * (1 / ρ j) := by
  have hR := H.R1
  have hK0 : 0 < K := by linarith
  obtain ⟨Ω, hΩ, hquot⟩ := S1.quot
  obtain ⟨L, hL⟩ : ∃ L, L = K / c + K * R := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Lc : K ≤ L * c := by rw [hL, add_mul, div_mul_cancel₀ _ hc.ne']; linarith [(by positivity : 0 < K * R * c)]
  have Ω0 : ∀ j ≤ a, 0 < Ω j := fun j hj =>
    lt_of_lt_of_le (by have := H.pos j (by omega); positivity) (hΩ j hj).1
  have key : ∀ j ≤ a, endsGam s t βs βt j / (βs j * Ω j) ≤ L * (1 / ρ j) ^ (2 * i + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have r0 := H.pos 0 (by omega)
      rw [ends_gam_zero hs hst h1 h2, h1.zero, one_mul]
      have b := (hΩ 0 hj).1
      have p := Ω0 0 hj
      calc 1 / Ω 0 ≤ 1 / (ρ 0 ^ (2 * i) / K) := one_div_le_one_div_of_le (by positivity) b
        _ = K * ρ 0 * (1 / ρ 0) ^ (2 * i + 1) := by rw [one_div_pow, pow_succ]; field_simp
        _ ≤ L * (1 / ρ 0) ^ (2 * i + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hL]
          have := mul_le_mul_of_nonneg_left (H.le 0 (by omega)) hK0.le
          linarith [(by positivity : 0 < K / c)]
    | succ j ih =>
      intro hj
      have i1 := ih (by omega)
      have r0 := H.pos j (by omega)
      have r1 := H.pos (j + 1) (by omega)
      have b0 := h1.pos j
      have b1 := h1.pos (j + 1)
      have bt := h2.pos j
      have o0 := Ω0 j (by omega)
      have o1 := Ω0 (j + 1) hj
      have g0 := ends_gam_pos hs hst h1 h2 j
      obtain ⟨q0, q1⟩ := hq j (by omega)
      have e : endsGam s t βs βt (j + 1) = βs (j + 1) + (1 - βs (j + 1)) / βt j * endsGam s t βs βt j := by
        have := ends_gam_succ hs hst h1 h2 j
        field_simp; linear_combination this
      have m := ends_mono hs hst h1 h2 j
      have n1 : 0 ≤ 1 - βs (j + 1) := by linarith [h1.le_one (j + 1)]
      have e1 : endsGam s t βs βt (j + 1) ≤ βs (j + 1) + (1 - βs (j + 1)) / βs j * endsGam s t βs βt j := by
        rw [e]; gcongr
      have e2 := hquot j (by omega)
      rw [div_eq_iff b1.ne'] at e2
      calc _ ≤ (βs (j + 1) + (1 - βs (j + 1)) / βs j * endsGam s t βs βt j) / (βs (j + 1) * Ω (j + 1)) := by
            gcongr
        _ = 1 / Ω (j + 1) + q (j + 1) * (endsGam s t βs βt j / (βs j * Ω j)) := by
            rw [e2]; field_simp
        _ ≤ 1 / (ρ (j + 1) ^ (2 * i) / K) + q (j + 1) * (L * (1 / ρ j) ^ (2 * i + 1)) :=
            add_le_add (one_div_le_one_div_of_le (by positivity) (hΩ _ hj).1)
              (mul_le_mul_of_nonneg_left i1 q0)
        _ = (K * ρ (j + 1) + L * (q (j + 1) * (ρ (j + 1) / ρ j) ^ (2 * i + 1))) *
              (1 / ρ (j + 1)) ^ (2 * i + 1) := by
            rw [one_div_pow, one_div_pow, div_pow]; field_simp; ring
        _ ≤ (K * ρ (j + 1) + L * (1 - c * ρ (j + 1))) * (1 / ρ (j + 1)) ^ (2 * i + 1) := by gcongr
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith [mul_le_mul_of_nonneg_right Lc r1.le]
  intro j hj
  have r0 := H.pos j hj
  rw [← hL]
  rcases Nat.lt_or_ge j (a + 1) with h | h
  · have k := key j (by omega)
    have b0 := h1.pos j
    have o0 := Ω0 j (by omega)
    rw [div_le_iff₀ (by positivity)] at k
    refine k.trans ?_
    calc _ ≤ L * (1 / ρ j) ^ (2 * i + 1) * (1 * (K * ρ j ^ (2 * i))) := by
          have := h1.le_one j
          have := (hΩ j (by omega)).2
          gcongr
      _ = K * L * (1 / ρ j) := by rw [one_div_pow, pow_succ]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
  · obtain rfl : j = a + 1 := by omega
    have bt := h2.pos a
    have := ends_gam_succ hs hst h1 h2 a
    rw [S1.last] at this
    have e : endsGam s t βs βt (a + 1) = 1 := by
      refine mul_left_cancel₀ bt.ne' ?_
      linear_combination this
    rw [e, mul_one_div, le_div_iff₀ r0]
    have := H.le _ hj
    have : 0 < K * L := by positivity
    linarith

end
end

/-- **One factor.** -/
theorem ends_stage (i : ℕ) {Λ R K c : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 ≤ R) (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ (a : ℕ) (ρ q q₂ : ℕ → ℝ) (s t : ℝ) (u u' βs βt β' : ℕ → ℝ), EndsScale a ρ Λ R →
      0 < s → s < t → EndsRatio s u βs → EndsRatio t u βt → EndsRatio s u' β' →
      (∀ j < a, u' j * βt j = u j * βt (j + 2)) → β' (a + 1) = 1 →
      EndsState a ρ q i K βs → EndsState a ρ q₂ i K βt →
      (∀ j < a, 0 ≤ q (j + 1) ∧ q (j + 1) * (ρ (j + 1) / ρ j) ^ (2 * i + 1) ≤ 1 - c * ρ (j + 1)) →
      EndsState a ρ q (i + 1) K' β' := by
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (K * (Λ + K + K * (1 + Λ * R) + 1)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = K * (K / c + K * R) + R := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + Λ * R := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; linarith [(by positivity : 0 ≤ Λ * R)]
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨T1, h1⟩ : ∃ T, T = K * M * A / κ := ⟨_, rfl⟩
  obtain ⟨T2, h2⟩ : ∃ T, T = K * A + 2 / κ := ⟨_, rfl⟩
  obtain ⟨T3, h3⟩ : ∃ T, T = K * A / κ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T4, h4⟩ : ∃ T, T = K ^ 3 * M ^ 2 * A := ⟨_, rfl⟩
  have t1 : 0 < T1 := by rw [h1]; positivity
  have t2 : 0 < T2 := by rw [h2]; positivity
  have t3 : 0 < T3 := by rw [h3]; positivity
  have t4 : 0 < T4 := by rw [h4]; positivity
  refine ⟨T1 + T2 + T3 + T4 + 1, by linarith, fun a ρ q q₂ s t u u' βs βt β' H hs hst r1 r2 r3 hu hl S1 S2 hq => ?_⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = T1 + T2 + T3 + T4 + 1 := ⟨_, rfl⟩
  rw [← hK']
  have K0 : 0 < K' := by rw [hK']; positivity
  have low := ends_gam_low H hs hst r1 r2 hK S1 S2
  have up := ends_gam_up H hs hst r1 r2 hK S1 hc hq
  rw [← hκ] at low
  rw [← hM] at up
  have gp := ends_gam_pos hs hst r1 r2
  have adj : ∀ j ≤ a, ρ (j + 1) ≤ A * ρ j ∧ ρ j ≤ A * ρ (j + 1) := fun j hj => by
    rw [hA]; exact H.adj hj
  refine ⟨fun j hj => ?_, fun j hj => ?_, hl, ?_⟩
  · rcases Nat.lt_or_ge j (a + 1) with h | h
    · have n := ends_new hs hst r1 r2 r3 hu j (by omega)
      have p0 := H.pos j hj
      have p1 := H.pos (j + 1) (by omega)
      have g := gp j
      have : 1 / T1 ≤ β' j := by
        have e : β' j = βs j * endsGam s t βs βt (j + 1) / endsGam s t βs βt j := by
          rw [eq_div_iff g.ne']; exact n
        rw [e, le_div_iff₀ g]
        have f := S1.floor j hj
        calc 1 / T1 * endsGam s t βs βt j ≤ 1 / T1 * (M * (1 / ρ j)) := by gcongr; exact up j hj
          _ = 1 / K * (κ * (1 / (A * ρ j))) := by rw [h1]; field_simp
          _ ≤ 1 / K * (κ * (1 / ρ (j + 1))) := by gcongr; exact (adj j (by omega)).1
          _ ≤ _ := mul_le_mul f (low _ (by omega)) (by positivity) (r1.pos j).le
      refine le_trans ?_ this
      exact one_div_le_one_div_of_le t1 (by rw [hK']; linarith)
    · obtain rfl : j = a + 1 := by omega
      rw [hl, div_le_one K0, hK']; linarith
  · have p0 := H.pos j hj
    rcases Nat.lt_or_ge j (a + 1) with h | h
    · have n := ends_new hs hst r1 r2 r3 hu j (by omega)
      have n2 := ends_gam_succ' hs hst r1 r2 j
      have g := gp j
      have e : 2 * β' j - 1 = -(2 * βt (j + 1) - 1) + 2 * (βs j * βt (j + 1) / endsGam s t βs βt j) := by
        field_simp; linear_combination 2 * n + 2 * n2
      have b := S2.near (j + 1) (by omega)
      have x0 : 0 ≤ βs j * βt (j + 1) / endsGam s t βs βt j :=
        div_nonneg (mul_nonneg (r1.pos _).le (r2.pos _).le) g.le
      have x1 : βs j * βt (j + 1) / endsGam s t βs βt j ≤ ρ j / κ := by
        rw [div_le_div_iff₀ g κ0]
        have l := low j hj
        rw [mul_one_div, div_le_iff₀ p0] at l
        have : βs j * βt (j + 1) ≤ 1 :=
          (mul_le_mul (r1.le_one _) (r2.le_one _) (r2.pos _).le zero_le_one).trans (one_mul _).le
        nlinarith
      have y := (adj j (by omega)).1
      have : |2 * β' j - 1| ≤ T2 * ρ j := by
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * (βs j * βt (j + 1) / endsGam s t βs βt j)), h2]
        have := mul_le_mul_of_nonneg_left y hK0.le
        have e3 : (K * A + 2 / κ) * ρ j = K * (A * ρ j) + 2 * (ρ j / κ) := by ring
        rw [e3]; linarith
      refine this.trans (mul_le_mul_of_nonneg_right (by rw [hK']; linarith) p0.le)
    · obtain rfl : j = a + 1 := by omega
      rw [hl]; norm_num
      have : 1 ≤ K' := by rw [hK']; linarith
      nlinarith [H.last]
  · obtain ⟨Ω, hΩ, hquot⟩ := S1.quot
    refine ⟨fun j => Ω j * (βt j * βt (j + 1) / (endsGam s t βs βt j * endsGam s t βs βt (j + 1))),
      fun j hj => ?_, fun j hj => ?_⟩
    · have p0 := H.pos j (by omega)
      have p1 := H.pos (j + 1) (by omega)
      have g0 := gp j
      have g1 := gp (j + 1)
      obtain ⟨y1, y2⟩ := adj j hj
      obtain ⟨o1, o2⟩ := hΩ j hj
      have oo : 0 < Ω j := lt_of_lt_of_le (by positivity) o1
      have f0 := S2.floor j (by omega)
      have f1 := S2.floor (j + 1) (by omega)
      have l0 := low j (by omega)
      have l1 := low (j + 1) (by omega)
      have b0 := r2.pos j
      have b1 := r2.pos (j + 1)
      constructor
      · have : ρ j ^ (2 * (i + 1)) / T4 ≤
            Ω j * (βt j * βt (j + 1) / (endsGam s t βs βt j * endsGam s t βs βt (j + 1))) := by
          calc _ = ρ j ^ (2 * i) / K * (1 / K * (1 / K) / (M * (1 / ρ j) * (M * (1 / (ρ j / A))))) := by
                rw [h4, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]; field_simp
            _ ≤ ρ j ^ (2 * i) / K * (1 / K * (1 / K) / (M * (1 / ρ j) * (M * (1 / ρ (j + 1))))) := by
                gcongr
                rw [div_le_iff₀ (by positivity)]; linarith
            _ ≤ _ := by
                refine mul_le_mul o1 ?_ (by positivity) oo.le
                exact div_le_div₀ (by positivity) (mul_le_mul f0 f1 (by positivity) b0.le) (by positivity)
                  (mul_le_mul (up j (by omega)) (up (j + 1) (by omega)) g1.le (by positivity))
        refine le_trans ?_ this
        exact div_le_div_of_nonneg_left (by positivity) t4 (by rw [hK']; linarith)
      · have : Ω j * (βt j * βt (j + 1) / (endsGam s t βs βt j * endsGam s t βs βt (j + 1))) ≤
            T3 * ρ j ^ (2 * (i + 1)) := by
          calc _ ≤ K * ρ j ^ (2 * i) * (1 * 1 / (κ * (1 / ρ j) * (κ * (1 / ρ (j + 1))))) := by
                refine mul_le_mul o2 ?_ (by positivity) (by positivity)
                exact div_le_div₀ (by norm_num) (mul_le_mul (r2.le_one _) (r2.le_one _) b1.le zero_le_one)
                  (by positivity) (mul_le_mul l0 l1 (by positivity) g0.le)
            _ ≤ K * ρ j ^ (2 * i) * (1 * 1 / (κ * (1 / ρ j) * (κ * (1 / (A * ρ j))))) := by gcongr
            _ = _ := by rw [h3, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]; field_simp
        refine this.trans (mul_le_mul_of_nonneg_right (by rw [hK']; linarith) (by positivity))
    · have e := ends_new_quot hs hst r1 r2 r3 hu hj
      rw [e, hquot j hj]
      dsimp only
      have o0 : 0 < Ω j := lt_of_lt_of_le (by have := H.pos j (by omega); positivity) (hΩ j hj.le).1
      have := (gp j).ne'; have := (gp (j + 1)).ne'; have := (gp (j + 2)).ne'
      have := (r2.pos j).ne'; have := (r2.pos (j + 1)).ne'
      rw [show j + 1 + 1 = j + 2 by ring]
      field_simp

end LowerDegrees
