/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the left: the residual on the finite grid, in the rows `N ≤ 3 √M`.
-/
import TwoReflections.ModeLeftRes

namespace TwoReflections.Mode

open Set Real VolumeGap

lemma om_le {m L J u : ℝ} (hL : L = 0 ∨ L = 1 / 2 ∨ 1 ≤ L) (hm : m ^ 2 ≤ L ^ 2) (hJ0 : 0 ≤ J) (hJ : J ≤ u) (hu : 0 < u) : om m L J u ≤ 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rcases hL with rfl | rfl | hL
  · have : m = 0 := by nlinarith [sq_nonneg m]
    rw [om, this]; norm_num
  · rw [om]; norm_num
  · rw [om]
    refine (sqrt_le_sqrt (?_ : _ ≤ (2 : ℝ) ^ 2)).trans_eq (sqrt_sq h2)
    have h1 : 0 < 4 * L ^ 2 - 1 := by nlinarith
    have h3 : (L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1) ≤ 1 := by rw [div_le_one h1]; nlinarith [sq_nonneg m]
    have h4 : (u + J + 1) * (u - J) / (u * (u + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h5 : 0 ≤ (u + J + 1) * (u - J) / (u * (u + 1)) := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h3 h5
    linarith

lemma om_nonneg (m L J u : ℝ) : 0 ≤ om m L J u := sqrt_nonneg _

lemma om_sq_eq {m m' : ℝ} (h : m ^ 2 = m' ^ 2) (L J u : ℝ) : om m L J u = om m' L J u := by unfold om; rw [h]

lemma sd_low {D M N M₁ L : ℝ} (hD : 1 ≤ D) (hM : 0 < M) (hDM : D ≤ M) (h1 : |M₁ - M| ≤ D) (hL : 0 ≤ L) (hLM : L ≤ M₁) (hLN : L ≤ 2 * N)
    (hN : N ^ 2 ≤ 9 * M) : |sd M₁ L / M - 1| ≤ 39 * D / M := by
  have h2 : (sd M₁ L / M) ^ 2 - 1 ^ 2 = ((M₁ - M) * (M₁ + M) - L ^ 2) / M ^ 2 := by
    rw [div_pow, sd_sq hL hLM]; field_simp; ring
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  have h3 : |(M₁ - M) * (M₁ + M)| ≤ D * (3 * M) := by
    rw [abs_mul]
    exact mul_le_mul h1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
  have h4 : L ^ 2 ≤ 36 * M := by nlinarith [pow_le_pow_left₀ hL hLN 2]
  have h5 : |(M₁ - M) * (M₁ + M) - L ^ 2| ≤ 39 * D * M := by
    obtain ⟨b1, b2⟩ := abs_le.1 h3
    have : 36 * M ≤ 36 * D * M := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg L]
  have := near_sqrt (U := sd M₁ L / M) (W := 1) (div_nonneg (sd_nonneg _ _) hM.le) one_pos (e := 39 * D / M) (by
    rw [h2, abs_div, abs_of_pos (by positivity : 0 < M ^ 2), div_le_div_iff₀ (by positivity) hM]
    calc _ ≤ 39 * D * M * M := mul_le_mul_of_nonneg_right h5 hM.le
      _ = _ := by ring)
  rwa [div_one] at this

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- The site of the left problem that belongs to a site of the grid. -/
lemma site_left (hpar : dn % 2 = S % 2) (hp : HalfStrip.HasPattern a dn lam x y z w) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) : ∃ i k : ℤ,
    q = (2 * i, 2 * k + S % 2) ∧ Left.OnGrid S (-a) dn i k := by
  rw [mem_gridSite] at hq
  obtain ⟨h1, h2, -⟩ := hp
  rw [abs_eq (by omega)] at h1 h2
  refine ⟨q.1 / 2, (q.2 - S % 2) / 2, Prod.ext ?_ ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · have e1 : 2 * (q.1 / 2) = q.1 := by omega
    have e2 : 2 * ((q.2 - S % 2) / 2) + S % 2 = q.2 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_neg, Nat.abs_cast]; omega
    · rw [Nat.abs_cast, e2]; omega
    · rw [e1, e2, abs_le]; omega
    · rw [e1, e2]; omega

lemma mod_cast_real (S : ℕ) : (((S : ℤ) % 2 : ℤ) : ℝ) = ((S % 2 : ℕ) : ℝ) := by
  rw [show (S : ℤ) % 2 = ((S % 2 : ℕ) : ℤ) by push_cast; rfl, Int.cast_natCast]

/-- The coordinates of a site. -/
lemma coord_left {i k : ℤ} : row (2 * i, 2 * k + (S : ℤ) % 2) = (i + tv S k + 1) / 2 ∧ row (2 * i, 2 * k + (S : ℤ) % 2) = Left.rowN S i k ∧
    dia S (2 * i, 2 * k + (S : ℤ) % 2) = Left.diag S i k := by
  have e : row (2 * i, 2 * k + (S : ℤ) % 2) = (i + tv S k + 1) / 2 := by
    unfold row tv; push_cast; rw [mod_cast_real]; ring
  refine ⟨e, ?_, ?_⟩
  · rw [e]; unfold Left.rowN tv; ring
  · unfold dia Left.diag; dsimp only; congr 1; omega

lemma diag_real {i k : ℤ} (h : Left.OnGrid S (-a) dn i k) : ((Left.diag S i k : ℕ) : ℝ) = S / 2 + (i - tv S k) ∧ Left.diag S i k ≤ S := by
  obtain ⟨-, -, h3, h4⟩ := h
  rw [abs_le] at h3
  have h5 : 2 * (Left.diag S i k : ℤ) = S + (2 * i - (2 * k + S % 2)) := by unfold Left.diag; omega
  refine ⟨?_, by omega⟩
  have h6 := congrArg (fun r : ℤ => (r : ℝ)) h5
  push_cast at h6
  rw [mod_cast_real] at h6
  unfold tv
  linarith

/-- The value of the amplitudes at a site. -/
lemma leftAmp_site {i k : ℤ} (h : Left.OnGrid S (-a) dn i k) :
    leftAmp S a dn g (Left.diag S i k + 1) ((i + tv S k + 1) / 2) = lat S a dn g i k := by
  obtain ⟨h1, h2⟩ := diag_real h
  refine leftAmp_eq ?_ ?_ fun h => ?_
  · push_cast; rw [h1]; ring
  · push_cast; rw [h1]; ring
  · omega

lemma lat_bound {F : ℝ} (hF : 0 ≤ F) (hg : ∀ i k, ¬Left.OnGrid S (-a) dn i k → g i k = 0)
    (h : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k‖ ≤ F) (i k : ℤ) : ‖lat S a dn g i k‖ ≤ F := by
  by_cases h1 : Left.OnGrid S (-a) dn i k
  · exact h i k h1
  · rw [lat, hg i k h1, mul_zero, norm_zero]; exact hF

set_option maxHeartbeats 800000 in
/-- **The residual on the left.** -/
theorem left_residual (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) (hDM : D ≤ M) {p F : ℝ}
    (hF : 0 ≤ F) (hg : Left.IsLeft S (-a) dn R (p * Complex.I) g) (hb : ∀ i k, Left.OnGrid S (-a) dn i k → ‖lat S a dn g i k‖ ≤ F)
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) (hN : row q ^ 2 ≤ 9 * M) :
    ‖Complex.I * ((row q / M : ℝ) • star S x y z w (leftAmp S a dn g) q) - (R * p : ℝ) * leftAmp S a dn g (dia S q + 1) (row q)‖ ≤
      156 * D * F * (S + 2) * (row q / M) := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  obtain ⟨-, -, p1, p2, p3, p4, p5, hr⟩ := site_facts hS hq
  obtain ⟨i, k, rfl, hon⟩ := site_left hpar hp hq
  obtain ⟨c1, -, c3⟩ := coord_left (S := S) (i := i) (k := k)
  obtain ⟨n1, n2⟩ := diag_real hon
  obtain ⟨o1, o2, o3, o4⟩ := onGrid_real hon
  have hsite := leftAmp_site (g := g) hon
  rw [c1] at hN hr ⊢
  rw [c3]
  have B := lat_bound hF hg.support hb
  set n := Left.diag S i k with hn
  set N : ℝ := (i + tv S k + 1) / 2 with hNd
  have eq := left_eq hg hon (n := n) hNd n1
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hN0 : 0 < N := by linarith
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast n2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (((2 * i : ℤ)) : ℝ) / 2 = i := by push_cast; ring
  have e2 : (((2 * k + (S : ℤ) % 2 : ℤ)) : ℝ) / 2 = tv S k := by push_cast; rw [mod_cast_real]; unfold tv; ring
  -- the four neighbours
  have f1 : leftAmp S a dn g (n + 2) (N + 1 / 2) = lat S a dn g (i + 1) k := leftAmp_eq (by push_cast; rw [n1, hNd]; ring) (by push_cast; rw [n1, hNd]; ring)
    fun h => hg.support _ _ fun h' => by have := (diag_real h').1; push_cast at this; have h2 : n = S := by omega
                                         have := (onGrid_real h').2.2.2; rw [abs_le] at this; push_cast at this; rw [h2] at n1; linarith
  have f4 : leftAmp S a dn g (n + 2) (N - 1 / 2) = lat S a dn g i (k - 1) := leftAmp_eq (by push_cast; rw [n1, hNd]; ring) (by rw [tv_down]; push_cast; rw [n1, hNd]; ring)
    fun h => hg.support _ _ fun h' => by have h2 : n = S := by omega
                                         have := (onGrid_real h').2.2.2; rw [abs_le, tv_down] at this; rw [h2] at n1; linarith
  have f2 : leftAmp S a dn g n (N - 1 / 2) = lat S a dn g (i - 1) k := leftAmp_eq (by push_cast; rw [n1, hNd]; ring) (by rw [n1, hNd]; ring)
    fun h => hg.support _ _ fun h' => by have h2 : n = 0 := by omega
                                         have := (onGrid_real h').2.2.2; rw [abs_le] at this; push_cast at this; rw [h2, Nat.cast_zero] at n1; linarith
  have f3 : leftAmp S a dn g n (N + 1 / 2) = lat S a dn g i (k + 1) := leftAmp_eq (by rw [n1, hNd]; ring) (by rw [tv_up, n1, hNd]; ring)
    fun h => hg.support _ _ fun h' => by have h2 : n = 0 := by omega
                                         have := (onGrid_real h').2.2.2; rw [abs_le, tv_up] at this; rw [h2, Nat.cast_zero] at n1; linarith
  -- the factors
  have g1 : (((x : ℝ) - y) / 2) ^ 2 = (-(a : ℝ)) ^ 2 := by
    have := congrArg (fun r : ℤ => (r : ℝ)) hp.1
    push_cast at this
    rw [div_pow, ← sq_abs, this]; ring
  have g2 : (((z : ℝ) - w) / 2) ^ 2 = ((dn : ℝ) / 2) ^ 2 := by
    have := congrArg (fun r : ℤ => (r : ℝ)) hp.2.1
    push_cast at this
    rw [div_pow, ← sq_abs, this]; ring
  unfold star
  rw [c3, c1]
  dsimp only
  rw [e1, e2, f1, f2, f3, f4, hsite, om_sq_eq g1, om_sq_eq g1, om_sq_eq g2, om_sq_eq g2]
  have p1' : (0 : ℝ) ≤ i := by linarith
  have p2' : (0 : ℝ) ≤ tv S k := by linarith
  have p3' : (i : ℝ) + 1 ≤ ((x : ℝ) + y) / 2 + 1 := by
    have : ((2 * i : ℤ) : ℝ) ≤ x + y := by exact_mod_cast p3
    push_cast at this; linarith
  have p4' : tv S k + 1 ≤ ((z : ℝ) + w) / 2 + 1 := by
    have h := (Int.cast_le (R := ℝ)).2 p4
    push_cast at h; rw [mod_cast_real] at h; unfold tv; linarith
  have i3 : (i : ℝ) = 0 ∨ (i : ℝ) = 1 / 2 ∨ 1 ≤ (i : ℝ) := by
    have h0 : 0 ≤ i := by exact_mod_cast p1'
    rcases h0.eq_or_lt with h | h
    · left; rw [← h]; simp
    · right; right; exact_mod_cast h
  have k3 : tv S k = 0 ∨ tv S k = 1 / 2 ∨ 1 ≤ tv S k := by
    have h0 : tv S k = ((2 * k + (S : ℤ) % 2 : ℤ) : ℝ) / 2 := e2.symm
    rw [h0]
    have h1 : 0 ≤ 2 * k + (S : ℤ) % 2 := p2
    generalize 2 * k + (S : ℤ) % 2 = e at *
    have h2 : e = 0 ∨ e = 1 ∨ 2 ≤ e := by omega
    rcases h2 with h | h | h
    · left; rw [h]; simp
    · right; left; rw [h]; simp
    · right; right; have : (2 : ℝ) ≤ e := by exact_mod_cast h
      linarith
  have b1 := sd_low hD hM0 hDM P.left (L := i + 1) (N := N) (by linarith) p3' (by linarith) hN
  have b2 := sd_low hD hM0 hDM P.left (L := i) (N := N) p1' (by linarith) (by linarith) hN
  have b3 := sd_low hD hM0 hDM P.right (L := tv S k + 1) (N := N) (by linarith) p4' (by linarith) hN
  have b4 := sd_low hD hM0 hDM P.right (L := tv S k) (N := N) p2' (by linarith) (by linarith) hN
  have o1' : om (-a) (i + 1) (S / 2) (2 * N) ≤ 2 := om_le (.inr (.inr (by linarith))) (by nlinarith) (by positivity) (by linarith) (by linarith)
  have o2' : om (-a) i (S / 2) (2 * N - 1) ≤ 2 := om_le i3 (by nlinarith) (by positivity) (by linarith) (by linarith)
  have o3' : om (dn / 2) (tv S k + 1) (S / 2) (2 * N) ≤ 2 := om_le (.inr (.inr (by linarith))) (by nlinarith) (by positivity) (by linarith) (by linarith)
  have o4' : om (dn / 2) (tv S k) (S / 2) (2 * N - 1) ≤ 2 := om_le k3 (by nlinarith) (by positivity) (by linarith) (by linarith)
  have h1' := om_nonneg (-a) (i + 1) (S / 2) (2 * N)
  have h2' := om_nonneg (-a) i (S / 2) (2 * N - 1)
  have h3' := om_nonneg (dn / 2) (tv S k + 1) (S / 2) (2 * N)
  have h4' := om_nonneg (dn / 2) (tv S k) (S / 2) (2 * N - 1)
  generalize om (-a) (i + 1) (S / 2) (2 * N) = w1 at *
  generalize om (-a) i (S / 2) (2 * N - 1) = w2 at *
  generalize om (dn / 2) (tv S k + 1) (S / 2) (2 * N) = w3 at *
  generalize om (dn / 2) (tv S k) (S / 2) (2 * N - 1) = w4 at *
  have key : ∀ (s t : ℝ) (v : ℂ), |s / M - 1| ≤ 39 * D / M → 0 ≤ t → t ≤ 2 → ‖v‖ ≤ F → ‖(((s / M - 1) * (N * t) : ℝ) : ℂ) * v‖ ≤ 78 * D * F * (N / M) :=
    fun s t v c1 c2 c3 c4 => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hN0.le c2)]
      calc _ ≤ 39 * D / M * (N * 2) * F := mul_le_mul (mul_le_mul c1 (mul_le_mul_of_nonneg_left c3 hN0.le) (by positivity) (by positivity)) c4 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have k1 := key _ w1 _ b1 h1' o1' (B (i + 1) k)
  have k2 := key _ w2 _ b2 h2' o2' (B (i - 1) k)
  have k3' := key _ w3 _ b3 h3' o3' (B i (k + 1))
  have k4 := key _ w4 _ b4 h4' o4' (B i (k - 1))
  generalize sd (((x : ℝ) + y) / 2 + 1) (i + 1) = s1 at *
  generalize sd (((x : ℝ) + y) / 2 + 1) i = s2 at *
  generalize sd (((z : ℝ) + w) / 2 + 1) (tv S k + 1) = s3 at *
  generalize sd (((z : ℝ) + w) / 2 + 1) (tv S k) = s4 at *
  have hc1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc2 : ‖(S : ℂ) - n + 1‖ = S - n + 1 := by
    rw [show (S : ℂ) - n + 1 = ((S - n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have e : Complex.I * ((N / M : ℝ) • (((n : ℂ) + 1) * ((s1 * w1) • lat S a dn g (i + 1) k - (s4 * w4) • lat S a dn g i (k - 1)) -
      ((S : ℂ) - n + 1) * ((s2 * w2) • lat S a dn g (i - 1) k - (s3 * w3) • lat S a dn g i (k + 1)))) - (R * p : ℝ) * lat S a dn g i k =
      Complex.I * (((n : ℂ) + 1) * ((((s1 / M - 1) * (N * w1) : ℝ) : ℂ) * lat S a dn g (i + 1) k - (((s4 / M - 1) * (N * w4) : ℝ) : ℂ) * lat S a dn g i (k - 1)) -
      ((S : ℂ) - n + 1) * ((((s2 / M - 1) * (N * w2) : ℝ) : ℂ) * lat S a dn g (i - 1) k - (((s3 / M - 1) * (N * w3) : ℝ) : ℂ) * lat S a dn g i (k + 1))) := by
    simp only [Complex.real_smul]
    push_cast at eq ⊢
    field_simp
    linear_combination (Complex.I * M) * eq - (R * p * lat S a dn g i k * M) * Complex.I_sq
  rw [e, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hc1, hc2]
  have d1 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add k1 k4)) (show 0 ≤ (n : ℝ) + 1 by linarith)
  have d2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add k2 k3')) (show 0 ≤ (S : ℝ) - n + 1 by linarith)
  refine (add_le_add d1 d2).trans (le_of_eq ?_)
  ring

end

end TwoReflections.Mode
