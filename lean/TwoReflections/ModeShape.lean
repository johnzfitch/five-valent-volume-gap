/-
"Two Reflections at Fixed Common Spin", the wave: the quasi-mode differs from the explicit wave by a vector of bounded norm.
-/
import TwoReflections.ModeTotal

namespace TwoReflections.Mode

open Finset Real VolumeGap PhaseRule

/-- The explicit wave on the diagonal `n` at the row `N`. -/
noncomputable def midAmp (S R : ℕ) (lam : ℤ) (p M : ℝ) (n : ℕ) (N : ℝ) : ℂ :=
  Left.profile S R n * (Right.reflRight S lam R p * ((N / M : ℝ) : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (n + 1) * ((N / M : ℝ) : ℂ) ^ (p * Complex.I))

/-- The explicit wave on the grid. -/
noncomputable def flat (S R : ℕ) (lam : ℤ) (p M : ℝ) (q : ℤ × ℤ) : ℂ :=
  Complex.I ^ ((q.1 + q.2 - S) / 2) * (wt S (dia S q) (row q) : ℂ) * midAmp S R lam p M (dia S q) (row q)

lemma norm_midAmp {S R : ℕ} {lam : ℤ} {p M N B : ℝ} {n : ℕ} (hp : 0 < p) (hM : 0 < M) (hN : 0 < N) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) :
    ‖midAmp S R lam p M n N‖ ≤ B * 2 := by
  obtain ⟨h1, h2⟩ := norm_pow_I (show 0 < N / M by positivity) p
  unfold midAmp
  rw [norm_mul]
  refine mul_le_mul (hB n) ((norm_add_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hB n))
  rw [norm_mul, norm_mul, h1, h2, norm_reflRight _ _ _ hp, norm_pow, norm_neg, norm_one, one_pow]
  norm_num

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- The amplitudes of the quasi-mode are the wave up to the error `ω` of the left solution and `(N / M)^{1/2}`. -/
lemma amp_close_gen (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {ω : ℝ → ℝ} (hω : ∀ N, 0 < N → 0 ≤ ω N)
    (hω' : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F * ω (Left.rowN S i k))
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    ‖modeAmp S a dn R lam p M g b (dia S q + 1) (row q) - midAmp S R lam p M (dia S q) (row q)‖ ≤ (F + K + B * 2) * (ω (row q) + √(row q / M)) ∧
      ‖modeAmp S a dn R lam p M g b (dia S q + 1) (row q)‖ ≤ F + K := by
  have hM0 : 0 < M := by linarith
  have hs1 : 0 < √M := sqrt_pos.2 hM0
  have hsM : 4 ≤ √M := le_sqrt_of_sq_le (by linarith)
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  have hK : 0 ≤ K := (norm_nonneg _).trans (E.whole.bound 0 0 le_rfl)
  have hF := E.Fpos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := site_facts hS hq
  obtain ⟨i, k, rfl, hon⟩ := site_left hpar hp hq
  obtain ⟨c1, -, c3⟩ := coord_left (S := S) (i := i) (k := k)
  obtain ⟨n1, n2⟩ := diag_real hon
  rw [← c3] at n1 n2
  set q : ℤ × ℤ := (2 * i, 2 * k + (S : ℤ) % 2) with hqd
  set n := dia S q with hn
  set N := row q with hN
  have hN0 : 0 < N := by linarith
  have hrow : Left.rowN S i k = N := by
    have : Left.rowN S i k = (i + tv S k + 1) / 2 := by unfold Left.rowN tv; ring
    rw [this, c1]
  have eL : leftAmp S a dn g (n + 1) N = lat S a dn g i k := leftAmp_eq (by push_cast; rw [n1, c1]; ring) (by push_cast; rw [n1, c1]; ring) (by omega)
  have hκ : ‖kap S R lam p M‖ = 1 := by rw [kap, norm_mul, norm_reflRight _ _ _ hp0, (norm_pow_I hM0 p).1, one_mul]
  have wm := waves_match (n := n) hdS hN0 hM0 E.rule
  change kap S R lam p M * waveL S a dn R p n N = midAmp S R lam p M n N at wm
  have l1 : ‖kap S R lam p M * leftAmp S a dn g (n + 1) N - midAmp S R lam p M n N‖ ≤ F * ω N := by
    have := hω' i k hon
    rw [← c3, hrow] at this
    rw [eL, ← wm, ← mul_sub, norm_mul, hκ, one_mul]; exact this
  have l2 : ‖kap S R lam p M * leftAmp S a dn g (n + 1) N‖ ≤ F := by rw [eL, norm_mul, hκ, one_mul]; exact E.bound i k hon
  have arc0 : 0 ≤ arc (N / M) := by
    rcases lt_or_ge (N / M) 1 with h | h
    · exact (arc_pos (by positivity) h).le
    · rw [arc_of_ge (by positivity) h]
  have r2 : ‖rightAmp M b (n + 1) N‖ ≤ K := E.whole.bound _ _ arc0
  have r1 : ‖rightAmp M b (n + 1) N - midAmp S R lam p M n N‖ ≤ (K + B * 2) * √(N / M) := by
    rcases lt_or_ge (N / M) 1 with h | h
    · have h3 := E.waveR n hdS _ (arc_pos (by positivity) h)
      rw [cosh_arc (by positivity) h.le, one_div_one_div] at h3
      refine h3.trans ((mul_le_mul_of_nonneg_left (exp_arc (by positivity) h.le) hK).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
    · have h4 : 1 ≤ √(N / M) := one_le_sqrt.2 h
      refine (norm_sub_le _ _).trans ((add_le_add r2 (norm_midAmp hp0 hM0 hN0 hB)).trans (le_mul_of_one_le_right (by positivity) h4))
  obtain ⟨x0, x1⟩ := chi_mem M N
  have nx : ‖((chi M N : ℝ) : ℂ)‖ = chi M N := by rw [Complex.norm_real, Real.norm_of_nonneg x0]
  have nx' : ‖((1 - chi M N : ℝ) : ℂ)‖ = 1 - chi M N := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  constructor
  · have e : modeAmp S a dn R lam p M g b (n + 1) N - midAmp S R lam p M n N = ((chi M N : ℝ) : ℂ) * (kap S R lam p M * leftAmp S a dn g (n + 1) N - midAmp S R lam p M n N) +
        ((1 - chi M N : ℝ) : ℂ) * (rightAmp M b (n + 1) N - midAmp S R lam p M n N) := by
      unfold modeAmp mixAmp; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nx, nx']
    have u1 := (mul_le_of_le_one_left (norm_nonneg _) x1).trans l1
    have u2 := (mul_le_of_le_one_left (norm_nonneg _) (show 1 - chi M N ≤ 1 by linarith)).trans r1
    have v1 : 0 ≤ (K + B * 2) * ω N := mul_nonneg (by positivity) (hω N hN0)
    have v2 : 0 ≤ F * √(N / M) := by positivity
    linarith
  · unfold modeAmp mixAmp
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul (_ : ℂ) (rightAmp _ _ _ _), nx, nx']
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) x1).trans l2) ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans r2)

/-- The amplitudes of the quasi-mode are the wave up to `N^{-1/2} + (N / M)^{1/2}`. -/
theorem amp_close (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    ‖modeAmp S a dn R lam p M g b (dia S q + 1) (row q) - midAmp S R lam p M (dia S q) (row q)‖ ≤ (F + K + B * 2) * (1 / √(row q) + √(row q / M)) ∧
      ‖modeAmp S a dn R lam p M g b (dia S q + 1) (row q)‖ ≤ F + K :=
  amp_close_gen hpar hS hp hp0 hM hB E (ω := fun N => 1 / √N) (fun N _ => by positivity) (fun i k h => (E.waveL i k h).trans_eq (by ring)) hq

/-- The quasi-mode at a site, with an error `ω`. -/
lemma mode_close_gen (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {ω : ℝ → ℝ} (hω : ∀ N, 0 < N → 0 ≤ ω N)
    (hω' : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k - waveL S a dn R p (Left.diag S i k) (Left.rowN S i k)‖ ≤ F * ω (Left.rowN S i k))
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    ‖mode S a dn R lam p M g b q - flat S R lam p M q‖ ^ 2 ≤ 2 * (F + K + B * 2) ^ 2 * (ω (row q) ^ 2 / row q + 1 / M) := by
  obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := site_facts hS hq
  have hN0 : 0 < row q := by linarith
  have hM0 : 0 < M := by linarith
  have h1 := (amp_close_gen hpar hS hp hp0 hM hB E hω hω' hq).1
  have e : mode S a dn R lam p M g b q - flat S R lam p M q = Complex.I ^ ((q.1 + q.2 - S) / 2) * (wt S (dia S q) (row q) : ℂ) *
      (modeAmp S a dn R lam p M g b (dia S q + 1) (row q) - midAmp S R lam p M (dia S q) (row q)) := by unfold mode vec flat; ring
  rw [e, norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _), mul_pow]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  have h3 : (ω (row q) + √(row q / M)) ^ 2 ≤ 2 * (ω (row q) ^ 2 + row q / M) := by
    have h5 : √(row q / M) ^ 2 = row q / M := sq_sqrt (by positivity)
    linarith [sq_nonneg (ω (row q) - √(row q / M)), show (ω (row q) + √(row q / M)) ^ 2 + (ω (row q) - √(row q / M)) ^ 2 = 2 * (ω (row q) ^ 2 + √(row q / M) ^ 2) by ring]
  calc _ ≤ 1 / row q * ((F + K + B * 2) ^ 2 * (2 * (ω (row q) ^ 2 + row q / M))) :=
        mul_le_mul (wt_sq_le hdS hN0) (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- The quasi-mode at a site, with the exponent `5/2`. -/
theorem mode_close_strong (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    ‖mode S a dn R lam p M g b q - flat S R lam p M q‖ ^ 2 ≤ 2 * (F + K + B * 2) ^ 2 * (row q ^ (-(5 / 2) : ℝ) + 1 / M) := by
  have hN0 : 0 < row q := by obtain ⟨-, -, -, -, -, -, -, hr⟩ := site_facts hS hq; linarith
  refine (mode_close_gen hpar hS hp hp0 hM hB E (ω := fun N => N ^ (-(3 / 4) : ℝ)) (fun N h => (rpow_pos_of_pos h _).le) E.waveS hq).trans_eq ?_
  have : (row q ^ (-(3 / 4) : ℝ)) ^ 2 / row q = row q ^ (-(5 / 2) : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hN0.le, ← rpow_sub_one hN0.ne']; norm_num
  rw [← this]

/-- The quasi-mode at a site. -/
theorem mode_close (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    ‖mode S a dn R lam p M g b q - flat S R lam p M q‖ ^ 2 ≤ 2 * (F + K + B * 2) ^ 2 * (1 / row q ^ 2 + 1 / M) := by
  have hN0 : 0 < row q := by obtain ⟨-, -, -, -, -, -, -, hr⟩ := site_facts hS hq; linarith
  refine (mode_close_gen hpar hS hp hp0 hM hB E (ω := fun N => 1 / √N) (fun N _ => by positivity) (fun i k h => (E.waveL i k h).trans_eq (by ring)) hq).trans_eq ?_
  have : (1 / √(row q)) ^ 2 / row q = 1 / row q ^ 2 := by rw [div_pow, one_pow, sq_sqrt hN0.le]; field_simp
  rw [← this]

/-- **The quasi-mode is the explicit wave up to a bounded vector.** -/
theorem mode_flat (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D p F K B : ℝ} (P : Pat S lam x y z w M D) {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hD : D ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'') :
    ∑ q : gridSite S x y z w, ‖mode S a dn R lam p M g b q - flat S R lam p M q‖ ^ 2 ≤ 2 * (F + K + B * 2) ^ 2 * ((S + 1) * (16 * zz + 9)) := by
  have hM0 : 0 < M := by linarith
  refine (sum_le_sum fun q _ => mode_close hpar hS hp hp0 hM hB E q.2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_coe_sort (gridSite S x y z w) fun q => 1 / row q ^ 2 + 1 / M]
  let G : ℤ → ℝ := fun r => 16 * (1 / (|((r - 0 : ℤ) : ℝ)| + 1) ^ 2) + 1 / M
  have h1 : ∀ q ∈ gridSite S x y z w, 1 / row q ^ 2 + 1 / M ≤ G (q.1 + q.2) := fun q hq => by
    obtain ⟨-, -, p1, p2, -, -, -, hr⟩ := site_facts hS hq
    have e : row q = (((q.1 + q.2 : ℤ) : ℝ) + 2) / 4 := by unfold row; push_cast; ring
    have hr0 : (0 : ℝ) ≤ ((q.1 + q.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ q.1 + q.2)
    refine add_le_add ?_ le_rfl
    rw [e, sub_zero, abs_of_nonneg hr0, div_pow, one_div_div, mul_one_div]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine (sum_le_sum h1).trans ((sum_sites fun r => by positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have h2 := sum_shift (Icc (0 : ℤ) (x + y + z + w)) 0
  have h3 : ((Icc (0 : ℤ) (x + y + z + w)).card : ℝ) ≤ 9 * M := by
    have h4 : (Icc (0 : ℤ) (x + y + z + w)).card = x + y + z + w + 1 := by rw [Int.card_Icc]; omega
    rw [h4]; push_cast
    linarith [(abs_le.1 P.left).2, (abs_le.1 P.right).2]
  have h5 : ((Icc (0 : ℤ) (x + y + z + w)).card : ℝ) * (1 / M) ≤ 9 := by rw [mul_one_div, div_le_iff₀ hM0]; exact h3
  linarith

end

end TwoReflections.Mode
