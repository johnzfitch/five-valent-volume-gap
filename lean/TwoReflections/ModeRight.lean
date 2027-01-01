/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the right: the sampled solution of the cap problem satisfies the equation of the grid up to
`C (1 / N + 1 / (|M - N| + 1))`.
-/
import TwoReflections.ModeGrid

namespace TwoReflections.Mode

open Set Real VolumeGap

/-- The sizes of a pattern with the length `M` and a bound `D` for all differences. -/
structure Pat (S : ℕ) (lam : ℤ) (x y z w : ℕ) (M D : ℝ) : Prop where
  one : 1 ≤ D
  left : |((x : ℝ) + y) / 2 + 1 - M| ≤ D
  right : |((z : ℝ) + w) / 2 + 1 - M| ≤ D
  diff : (((x : ℝ) + y) / 2 + 1) - (((z : ℝ) + w) / 2 + 1) = lam / 2
  lam : |(lam : ℝ) / 2| ≤ D
  spin : (S : ℝ) / 2 + 1 ≤ D
  pair : |((x : ℝ) - y) / 2| ≤ D
  pair' : |((z : ℝ) - w) / 2| ≤ D

/-- The size of the error. -/
noncomputable def er (M N : ℝ) : ℝ := 1 / N + 1 / (|M - N| + 1)

lemma er_pos {M N : ℝ} (hN : 0 < N) : 0 < er M N := by unfold er; positivity

section

variable {D M N h k M₁ M₂ U V K ω₁ ω₂ : ℝ} {a a' a'' : ℝ → ℂ}

/-- The correction factors cost `O(1 / N)`. -/
lemma corr_bound (hD : 1 ≤ D) (hN : 0 < N) (hM : 0 < M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hU1 : U ≤ 2 * M) (hV1 : V ≤ 2 * M)
    (h1 : |ω₁ - 1| ≤ 12 * D ^ 2 / N ^ 2) (h2 : |ω₂ - 1| ≤ 12 * D ^ 2 / N ^ 2) {A B : ℂ} (hA : ‖A‖ ≤ K) (hB : ‖B‖ ≤ K) :
    ‖(N / M : ℝ) • ((U * ω₁) • A - (V * ω₂) • B) - (N / M : ℝ) • (U • A - V • B)‖ ≤ 48 * D ^ 2 * K * (1 / N) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have e : (N / M : ℝ) • ((U * ω₁) • A - (V * ω₂) • B) - (N / M : ℝ) • (U • A - V • B) =
      (N / M : ℝ) • ((U * (ω₁ - 1)) • A - (V * (ω₂ - 1)) • B) := by module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have b : ∀ W ω : ℝ, ∀ E : ℂ, 0 ≤ W → W ≤ 2 * M → |ω - 1| ≤ 12 * D ^ 2 / N ^ 2 → ‖E‖ ≤ K → ‖(W * (ω - 1)) • E‖ ≤ 2 * M * (12 * D ^ 2 / N ^ 2) * K :=
    fun W ω E c1 c2 c3 c4 => by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg c1]
      exact mul_le_mul (mul_le_mul c2 c3 (abs_nonneg _) (by linarith)) c4 (norm_nonneg _) (by positivity)
  calc _ ≤ N / M * (2 * M * (12 * D ^ 2 / N ^ 2) * K + 2 * M * (12 * D ^ 2 / N ^ 2) * K) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (b _ _ _ hU hU1 h1 hA) (b _ _ _ hV hV1 h2 hB))) (by positivity)
    _ = _ := by field_simp; ring

lemma tn_row (hN : 0 < N) (hNM : N < M) : M * tn (N / M) ^ 2 = (M - N) * (M + N) / M := by
  have hM : 0 < M := by linarith
  rw [tn_sq (by positivity) ((div_le_one hM).2 hNM.le)]
  field_simp
  ring

lemma far_er (hD : 1 ≤ D) (hN : 0 < N) (hNM : N < M) (hx : 40 * D ^ 2 ≤ M * tn (N / M) ^ 2) : 1 / (N * tn (N / M) ^ 2) ≤ 2 * er M N := by
  have hM : 0 < M := by linarith
  have h1 := tn_row hN hNM
  have h2 : 0 < M - N := by linarith
  have h3 : 1 ≤ M - N := by
    rw [h1, le_div_iff₀ hM] at hx
    have : 40 * 1 * M ≤ 40 * D ^ 2 * M := by gcongr; exact one_le_pow₀ hD
    nlinarith
  have h4 : tn (N / M) ^ 2 = (M - N) * (M + N) / M ^ 2 := by
    rw [eq_div_iff (by positivity)]
    calc _ = M * (M * tn (N / M) ^ 2) := by ring
      _ = _ := by rw [h1]; field_simp
  have h5 : 1 / (N * tn (N / M) ^ 2) ≤ 1 / N + 1 / (M - N) := by
    rw [h4, div_add_div _ _ hN.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have : N * ((M - N) * (M + N) / M ^ 2) = N * (M - N) * (M + N) / M ^ 2 := by ring
    rw [this, one_mul, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h6 : 0 ≤ N * (M - N) := by positivity
    have h7 : M ^ 2 ≤ M * (M + N) := by nlinarith
    calc N * (M - N) * M ^ 2 ≤ N * (M - N) * (M * (M + N)) := mul_le_mul_of_nonneg_left h7 h6
      _ = _ := by ring
  refine h5.trans ?_
  unfold er
  rw [abs_of_pos h2]
  have h8 : 1 / (M - N) ≤ 2 * (1 / (M - N + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ h2 (by linarith)]; linarith
  have h9 : 0 < 1 / N := by positivity
  linarith

lemma near_er (hD : 1 ≤ D) (hN : 0 < N) (hd : |M - N| ≤ 40 * D ^ 2) : 1 ≤ 41 * D ^ 2 * er M N := by
  have h1 : |M - N| + 1 ≤ 41 * D ^ 2 := by linarith [one_le_pow₀ hD (n := 2)]
  have h2 : 1 ≤ 41 * D ^ 2 * (1 / (|M - N| + 1)) := by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have h3 : 0 ≤ 41 * D ^ 2 * (1 / N) := by positivity
  unfold er
  linarith

lemma near_diff (hD : 1 ≤ D) (hM : 160 * D ^ 2 ≤ M) (hN : 0 < N) (hNM : N ≤ M + D) (hx : M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M) : |M - N| ≤ 40 * D ^ 2 := by
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hM0 : 0 < M := by linarith
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  by_contra! h3
  have h5 : 40 * D ^ 2 * M < (M - N) * M := mul_lt_mul_of_pos_right h3 hM0
  have h4 : 0 < (M - N) * N := mul_pos (by linarith) hN
  linarith [show M ^ 2 - N ^ 2 = (M - N) * M + (M - N) * N by ring]

lemma near_sum {s E : ℝ} (hD : 1 ≤ D) (hs : 0 ≤ s) (hK : 0 ≤ K) (hE : 1 ≤ 41 * D ^ 2 * E) :
    (s + 2) * (848 * D ^ 2 * K) + s * K ≤ 35000 * D ^ 4 * K * (s + 2) * E := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have d1 : s * K ≤ D ^ 2 * (K * (s + 2)) := by
    have c1 : 1 * (K * (s + 2)) ≤ D ^ 2 * (K * (s + 2)) := mul_le_mul_of_nonneg_right hD2 (by positivity)
    linarith
  have d2 : 849 * D ^ 2 * K * (s + 2) * 1 ≤ 849 * D ^ 2 * K * (s + 2) * (41 * D ^ 2 * E) := mul_le_mul_of_nonneg_left hE (by positivity)
  have hE0 : 0 < E := by
    by_contra! c
    linarith [mul_nonneg (show 0 ≤ 41 * D ^ 2 by positivity) (neg_nonneg.2 c)]
  have d3 : 0 ≤ D ^ 4 * (K * (s + 2) * E) := by positivity
  have d4 : 849 * D ^ 2 * K * (s + 2) * (41 * D ^ 2 * E) = 34809 * (D ^ 4 * (K * (s + 2) * E)) := by ring
  linarith

end

section

variable {S R x y z w : ℕ} {lam : ℤ} {M D K p : ℝ} {a a' a'' : ℕ → ℝ → ℂ}

lemma whole_good (hS : 0 ≤ K) (h : GlueNeeds.IsWhole S lam R p K a a' a'') {j : ℕ} (hj : j ≤ S + 2) :
    Good (a j) (a' j) (a'' j) K ((lam : ℝ) / 2 - ((j : ℝ) - 1 - S / 2)) where
  cont := h.cont j
  deriv := h.deriv j
  deriv2 := h.deriv2 j
  bound := h.bound j
  bound1 := h.bound1 j
  bound2 := h.bound2 j
  vanish t ht := by
    have h0 : 0 ≤ K * tanh t := mul_nonneg hS (by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.2 ht) (cosh_pos t).le)
    rcases j with _ | j
    · rw [(h.zero t).1, norm_zero, mul_zero]; exact h0
    · rcases Nat.lt_or_ge S j with h1 | h1
      · rw [(h.top j h1 t).1, norm_zero, mul_zero]; exact h0
      · have := h.vanish j h1 t ht
        rwa [show (((j + 1 : ℕ) : ℝ) - 1 - S / 2) = j - S / 2 by push_cast; ring]

/-- The amplitudes of the right end. -/
noncomputable def rightAmp (M : ℝ) (a : ℕ → ℝ → ℂ) (n : ℕ) (N : ℝ) : ℂ := a n (arc (N / M))

lemma sd_sq {W L : ℝ} (h0 : 0 ≤ L) (h : L ≤ W) : sd W L ^ 2 = W ^ 2 - L ^ 2 := sq_sqrt (by nlinarith)
lemma sd_le {W L : ℝ} (h0 : 0 ≤ W) (h : W ≤ 2 * M) : sd W L ≤ 2 * M :=
  (sqrt_le_sqrt (show W ^ 2 - L ^ 2 ≤ W ^ 2 by linarith [sq_nonneg L])).trans ((sqrt_sq h0).trans_le h)
lemma sd_nonneg (W L : ℝ) : 0 ≤ sd W L := sqrt_nonneg _

set_option maxHeartbeats 800000 in
/-- One pair of links, with the corrections, on the function of the diagonal `j - 1`. -/
theorem pair_links (P : Pat S lam x y z w M D) (hM : 160 * D ^ 2 ≤ M)
    (h : GlueNeeds.IsWhole S lam R p K a a' a'') {N : ℝ} (hN : 4 * D ≤ N) (hNM : N ≤ M + D) {j : ℕ} (hj : j ≤ S + 2) {M₁ M₂ L L' : ℝ}
    (hM₁ : M₁ = ((x : ℝ) + y) / 2 + 1) (hM₂ : M₂ = ((z : ℝ) + w) / 2 + 1) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hLM : L ≤ M₁) (hLM' : L' ≤ M₂)
    (eL : L = N + ((j : ℝ) - 1 - S / 2) / 2) (eL' : L' = N - ((j : ℝ) - 1 - S / 2) / 2) {ω₁ ω₂ : ℝ}
    (ho1 : |ω₁ - 1| ≤ 12 * D ^ 2 / N ^ 2) (ho2 : |ω₂ - 1| ≤ 12 * D ^ 2 / N ^ 2) :
    (40 * D ^ 2 * M < M ^ 2 - N ^ 2 → 0 < arc (N / M) ∧
      ‖(N / M : ℝ) • ((sd M₁ L * ω₁) • a j (arc ((N - 1 / 2) / M)) - (sd M₂ L' * ω₂) • a j (arc ((N + 1 / 2) / M))) -
        (a' j (arc (N / M)) + (((lam : ℝ) / 2 - ((j : ℝ) - 1 - S / 2) / cosh (arc (N / M))) / sinh (arc (N / M))) • a j (arc (N / M)))‖ ≤ 230 * D ^ 3 * K * er M N ∧
      ‖(N / M : ℝ) • ((sd M₁ L * ω₁) • a j (arc ((N + 1 / 2) / M)) - (sd M₂ L' * ω₂) • a j (arc ((N - 1 / 2) / M))) +
        (a' j (arc (N / M)) - (((lam : ℝ) / 2 - ((j : ℝ) - 1 - S / 2) / cosh (arc (N / M))) / sinh (arc (N / M))) • a j (arc (N / M)))‖ ≤ 230 * D ^ 3 * K * er M N) ∧
    (M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M →
      ‖(N / M : ℝ) • ((sd M₁ L * ω₁) • a j (arc ((N - 1 / 2) / M)) - (sd M₂ L' * ω₂) • a j (arc ((N + 1 / 2) / M)))‖ ≤ 848 * D ^ 2 * K ∧
      ‖(N / M : ℝ) • ((sd M₁ L * ω₁) • a j (arc ((N + 1 / 2) / M)) - (sd M₂ L' * ω₂) • a j (arc ((N - 1 / 2) / M)))‖ ≤ 848 * D ^ 2 * K) := by
  have hD := P.one
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bound 0 0 le_rfl)
  have hD21 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hM0 : 0 < M := by linarith
  have hDM : D ≤ M := by nlinarith
  have hN0 : 0 < N := by linarith
  have hsp := P.spin
  have hSR : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hl := P.left
  have hr := P.right
  have hdf := P.diff
  rw [← hM₁] at hl hdf
  rw [← hM₂] at hr hdf
  have hM₁0 : 0 ≤ M₁ := hL.trans hLM
  have hM₂0 : 0 ≤ M₂ := hL'.trans hLM'
  have hM₁2 : M₁ ≤ 2 * M := by linarith [(abs_le.1 hl).2]
  have hM₂2 : M₂ ≤ 2 * M := by linarith [(abs_le.1 hr).2]
  have g := whole_good hK h hj
  have hjR : (j : ℝ) ≤ S + 2 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hh : |(j : ℝ) - 1 - S / 2| ≤ D := abs_le.2 ⟨by linarith, by linarith⟩
  have hU2 : sd M₁ L ^ 2 = M₁ ^ 2 - (N + ((j : ℝ) - 1 - S / 2) / 2) ^ 2 := (sd_sq hL hLM).trans (by rw [eL])
  have hV2 : sd M₂ L' ^ 2 = M₂ ^ 2 - (N - ((j : ℝ) - 1 - S / 2) / 2) ^ 2 := (sd_sq hL' hLM').trans (by rw [eL'])
  have c1 := corr_bound (K := K) hD hN0 hM0 (sd_nonneg M₁ L) (sd_nonneg M₂ L') (sd_le (L := L) hM₁0 hM₁2) (sd_le (L := L') hM₂0 hM₂2) ho1 ho2
    (h.bound j _ (arc_nonneg ((N - 1 / 2) / M))) (h.bound j _ (arc_nonneg ((N + 1 / 2) / M)))
  have c2 := corr_bound (K := K) hD hN0 hM0 (sd_nonneg M₁ L) (sd_nonneg M₂ L') (sd_le (L := L) hM₁0 hM₁2) (sd_le (L := L') hM₂0 hM₂2) ho1 ho2
    (h.bound j _ (arc_nonneg ((N + 1 / 2) / M))) (h.bound j _ (arc_nonneg ((N - 1 / 2) / M)))
  have hN1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; linarith
  have hNer : 1 / N ≤ er M N := by unfold er; linarith [show 0 < 1 / (|M - N| + 1) by positivity]
  constructor
  · intro hfar
    have hNM' : N < M := by
      by_contra! c
      linarith [pow_le_pow_left₀ hM0.le c 2, show 0 < 40 * D ^ 2 * M by positivity]
    have hx : 40 * D ^ 2 ≤ M * tn (N / M) ^ 2 := by
      rw [tn_row hN0 hNM', le_div_iff₀ hM0]; linarith
    obtain ⟨f1, f2⟩ := rows_far g hD (by linarith) hDM (by linarith) hNM' hl hr hdf P.lam hh hx (sd_nonneg M₁ L) (sd_nonneg M₂ L') hU2
      hV2
    have hfe : 91 * D ^ 3 * K / (N * tn (N / M) ^ 2) + 48 * D ^ 2 * K * (1 / N) ≤ 230 * D ^ 3 * K * er M N := by
      have d1 := mul_le_mul_of_nonneg_left (far_er hD hN0 hNM' hx) (show 0 ≤ 91 * D ^ 3 * K by positivity)
      have d2 := mul_le_mul_of_nonneg_left hNer (show 0 ≤ 48 * D ^ 2 * K by positivity)
      have d3 : 48 * D ^ 2 * K * er M N ≤ 48 * D ^ 3 * K * er M N := by
        have := (er_pos (M := M) hN0).le
        have d4 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD (by norm_num)
        gcongr
      rw [mul_one_div] at d1
      linarith
    refine ⟨arc_pos (by positivity) ((div_lt_one hM0).2 hNM'), ?_, ?_⟩
    · refine le_trans ?_ ((add_le_add f1 c1).trans hfe)
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; ring
    · refine le_trans ?_ ((add_le_add f2 c2).trans hfe)
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; ring
  · intro hnear
    have hint : (lam : ℝ) / 2 = (j : ℝ) - 1 - S / 2 ∨ 1 / 2 ≤ |(lam : ℝ) / 2 - ((j : ℝ) - 1 - S / 2)| := by
      have e : (lam : ℝ) / 2 - ((j : ℝ) - 1 - S / 2) = ((lam - 2 * j + 2 + S : ℤ) : ℝ) / 2 := by push_cast; ring
      rcases eq_or_ne (lam - 2 * j + 2 + S : ℤ) 0 with c | c
      · left; rw [c] at e; push_cast at e; linarith
      · right
        rw [e, abs_div, abs_two]
        have : (1 : ℝ) ≤ |((lam - 2 * j + 2 + S : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs c
        linarith
    have hl48 : 48 * D ^ 2 * K * (1 / N) ≤ 48 * D ^ 2 * K := mul_le_of_le_one_right (by positivity) hN1
    have n1 := rows_near g hD hM hN0 hNM hl hr hdf P.lam hh hint hnear (sd_nonneg M₁ L) (sd_nonneg M₂ L') hU2 hV2 (.inl rfl) (.inr rfl)
    have n2 := rows_near g hD hM hN0 hNM hl hr hdf P.lam hh hint hnear (sd_nonneg M₁ L) (sd_nonneg M₂ L') hU2 hV2 (.inr rfl) (.inl rfl)
    constructor
    · refine (norm_le_insert' _ _).trans ((add_le_add n1 c1).trans (by linarith))
    · refine (norm_le_insert' _ _).trans ((add_le_add n2 c2).trans (by linarith))

set_option maxHeartbeats 800000 in
/-- **The residual on the right.** -/
theorem right_residual (hS : 0 < S) (hRS : R ≤ S) (P : Pat S lam x y z w M D) (hM : 160 * D ^ 2 ≤ M) (hp : p ∈ Ioc (0 : ℝ) 1)
    (h : GlueNeeds.IsWhole S lam R p K a a' a'') {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) (hN : 4 * D ≤ row q) :
    ‖Complex.I * ((row q / M : ℝ) • star S x y z w (rightAmp M a) q) - (R * p : ℝ) * rightAmp M a (dia S q + 1) (row q)‖ ≤
      35000 * D ^ 4 * K * (S + 2) * er M (row q) := by
  have hD := P.one
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.bound 0 0 le_rfl)
  have hD21 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hM0 : 0 < M := by linarith
  have hDM : D ≤ M := by nlinarith
  obtain ⟨hd, hdS, p1, p2, p3, p4, p5, -⟩ := site_facts hS hq
  set n := dia S q with hn
  set N := row q with hNd
  have hN0 : 0 < N := by linarith
  have hNe : N = ((q.1 : ℝ) + q.2) / 4 + 1 / 2 := rfl
  have hdR : 2 * (n : ℝ) = S + q.1 - q.2 := by exact_mod_cast hd
  have p1' : (0 : ℝ) ≤ q.1 := by exact_mod_cast p1
  have p2' : (0 : ℝ) ≤ q.2 := by exact_mod_cast p2
  have p3' : (q.1 : ℝ) ≤ x + y := by exact_mod_cast p3
  have p4' : (q.2 : ℝ) ≤ z + w := by exact_mod_cast p4
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hdS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨l1, l2⟩ := abs_le.1 P.left
  obtain ⟨r1, r2⟩ := abs_le.1 P.right
  have hsp := P.spin
  set M₁ := ((x : ℝ) + y) / 2 + 1 with hM₁
  set M₂ := ((z : ℝ) + w) / 2 + 1 with hM₂
  have hNM : N ≤ M + D := by linarith
  have hM₁0 : 0 ≤ M₁ := by positivity
  have hM₂0 : 0 ≤ M₂ := by positivity
  have omn : ∀ m L u, |m| ≤ D → N / 2 ≤ L → N ≤ u → |om m L (S / 2) u - 1| ≤ 12 * D ^ 2 / N ^ 2 := fun m L u c1 c2 c3 =>
    om_near hD c1 (by positivity) (by linarith) hN c2 c3
  -- the two pairs at the site
  have q1 := pair_links P hM h hN hNM (j := n + 2) (by omega) (L := q.1 / 2 + 1) (L' := q.2 / 2) hM₁ hM₂ (by linarith) (by linarith) (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    (omn _ (q.1 / 2 + 1) (2 * N) P.pair (by linarith) (by linarith)) (omn _ (q.2 / 2) (2 * N - 1) P.pair' (by linarith) (by linarith))
  have q2 := pair_links P hM h hN hNM (j := n) (by omega) (L := q.1 / 2) (L' := q.2 / 2 + 1) hM₁ hM₂ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (omn _ (q.1 / 2) (2 * N - 1) P.pair (by linarith) (by linarith)) (omn _ (q.2 / 2 + 1) (2 * N) P.pair' (by linarith) (by linarith))
  unfold star rightAmp
  simp only [← hn, ← hNd]
  set X := (sd M₁ (q.1 / 2 + 1) * om (((x : ℝ) - y) / 2) (q.1 / 2 + 1) (S / 2) (2 * N)) • a (n + 2) (arc ((N + 1 / 2) / M)) -
    (sd M₂ (q.2 / 2) * om (((z : ℝ) - w) / 2) (q.2 / 2) (S / 2) (2 * N - 1)) • a (n + 2) (arc ((N - 1 / 2) / M)) with hX
  set Y := (sd M₁ (q.1 / 2) * om (((x : ℝ) - y) / 2) (q.1 / 2) (S / 2) (2 * N - 1)) • a n (arc ((N - 1 / 2) / M)) -
    (sd M₂ (q.2 / 2 + 1) * om (((z : ℝ) - w) / 2) (q.2 / 2 + 1) (S / 2) (2 * N)) • a n (arc ((N + 1 / 2) / M)) with hY
  have hc1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc2 : ‖(S : ℂ) - n + 1‖ = S - n + 1 := by
    rw [show (S : ℂ) - n + 1 = ((S - n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have combine : ∀ (A B : ℂ) (β : ℝ), ‖A‖ ≤ β → ‖B‖ ≤ β → ‖((n : ℂ) + 1) * A - ((S : ℂ) - n + 1) * B‖ ≤ (S + 2) * β := fun A B β c1 c2 => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hc1, hc2]
    have d1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ (n : ℝ) + 1 by linarith)
    have d2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ (S : ℝ) - n + 1 by linarith)
    linarith
  have her := er_pos (M := M) hN0
  rcases lt_or_ge (40 * D ^ 2 * M) (M ^ 2 - N ^ 2) with hfar | hnear
  · obtain ⟨ht, -, b1⟩ := q1.1 hfar
    obtain ⟨-, b2, -⟩ := q2.1 hfar
    have heq := h.eq n hdS _ ht
    have c := combine _ _ _ b1 b2
    have e : Complex.I * ((N / M : ℝ) • (((n : ℂ) + 1) * X - ((S : ℂ) - n + 1) * Y)) - (R * p : ℝ) * a (n + 1) (arc (N / M)) =
        Complex.I * (((n : ℂ) + 1) * ((N / M : ℝ) • X + (a' (n + 2) (arc (N / M)) -
          (((lam : ℝ) / 2 - (((n + 2 : ℕ) : ℝ) - 1 - S / 2) / cosh (arc (N / M))) / sinh (arc (N / M))) • a (n + 2) (arc (N / M)))) -
          ((S : ℂ) - n + 1) * ((N / M : ℝ) • Y - (a' n (arc (N / M)) +
          (((lam : ℝ) / 2 - ((n : ℝ) - 1 - S / 2) / cosh (arc (N / M))) / sinh (arc (N / M))) • a n (arc (N / M))))) := by
      rw [show (((n + 2 : ℕ) : ℝ) - 1 - S / 2) = n + 1 - S / 2 by push_cast; ring]
      simp only [Complex.real_smul]
      have hI := Complex.I_sq
      push_cast at heq ⊢
      linear_combination (-Complex.I) * heq - (R * p * a (n + 1) (arc (N / M))) * hI
    rw [e, norm_mul, Complex.norm_I, one_mul]
    refine c.trans ?_
    have d1 : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
    have d2 : D ^ 3 * (K * (S + 2) * er M N) ≤ D ^ 4 * (K * (S + 2) * er M N) := mul_le_mul_of_nonneg_right d1 (by positivity)
    have d3 : 0 ≤ D ^ 4 * (K * (S + 2) * er M N) := by positivity
    linarith
  · obtain ⟨-, b1⟩ := q1.2 hnear
    obtain ⟨b2, -⟩ := q2.2 hnear
    have c := combine _ _ _ b1 b2
    have hne := near_er hD hN0 (near_diff hD hM hN0 hNM hnear)
    have hRp : ‖((R * p : ℝ) : ℂ) * a (n + 1) (arc (N / M))‖ ≤ S * K := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1.le)]
      have : (R : ℝ) * p ≤ S := by
        have c1 : (R : ℝ) ≤ S := by exact_mod_cast hRS
        nlinarith [hp.1, hp.2, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
      exact mul_le_mul this (h.bound _ _ (arc_nonneg _)) (norm_nonneg _) hSR.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, show (N / M : ℝ) • (((n : ℂ) + 1) * X - ((S : ℂ) - n + 1) * Y) =
      ((n : ℂ) + 1) * ((N / M : ℝ) • X) - ((S : ℂ) - n + 1) * ((N / M : ℝ) • Y) by simp only [Complex.real_smul]; ring]
    exact (add_le_add c hRp).trans (near_sum hD hSR.le hK hne)

end

end TwoReflections.Mode
