/-
"Two Reflections at Fixed Common Spin", the quasi-mode: the residual of the joined vector at a site.
-/
import TwoReflections.ModeGlue

namespace TwoReflections.Mode

open Set Real VolumeGap PhaseRule

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- The four links at a site are at most `4 M`. -/
lemma link_bounds (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D) (hDM : D ≤ M) {i k : ℤ}
    (hon : Left.OnGrid S (-a) dn i k) {N : ℝ} (hN : 1 / 2 < N) (hNe : N = (i + tv S k + 1) / 2) :
    (0 ≤ sd (((x : ℝ) + y) / 2 + 1) (i + 1) * om (((x : ℝ) - y) / 2) (i + 1) (S / 2) (2 * N) ∧
        sd (((x : ℝ) + y) / 2 + 1) (i + 1) * om (((x : ℝ) - y) / 2) (i + 1) (S / 2) (2 * N) ≤ 4 * M) ∧
      (0 ≤ sd (((x : ℝ) + y) / 2 + 1) i * om (((x : ℝ) - y) / 2) i (S / 2) (2 * N - 1) ∧
        sd (((x : ℝ) + y) / 2 + 1) i * om (((x : ℝ) - y) / 2) i (S / 2) (2 * N - 1) ≤ 4 * M) ∧
      (0 ≤ sd (((z : ℝ) + w) / 2 + 1) (tv S k + 1) * om (((z : ℝ) - w) / 2) (tv S k + 1) (S / 2) (2 * N) ∧
        sd (((z : ℝ) + w) / 2 + 1) (tv S k + 1) * om (((z : ℝ) - w) / 2) (tv S k + 1) (S / 2) (2 * N) ≤ 4 * M) ∧
      (0 ≤ sd (((z : ℝ) + w) / 2 + 1) (tv S k) * om (((z : ℝ) - w) / 2) (tv S k) (S / 2) (2 * N - 1) ∧
        sd (((z : ℝ) + w) / 2 + 1) (tv S k) * om (((z : ℝ) - w) / 2) (tv S k) (S / 2) (2 * N - 1) ≤ 4 * M) := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hSR : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  obtain ⟨o1, o2, o3, o4⟩ := onGrid_real hon
  have e2 : (((2 * k + (S : ℤ) % 2 : ℤ)) : ℝ) / 2 = tv S k := by push_cast; rw [mod_cast_real]; unfold tv; ring
  have hl := abs_le.1 P.left
  have hl' := abs_le.1 P.right
  have sdb : ∀ W L t : ℝ, 0 ≤ W → W ≤ 2 * M → 0 ≤ t → t ≤ 2 → 0 ≤ sd W L * t ∧ sd W L * t ≤ 4 * M := fun W L t c1 c2 c3 c4 =>
    ⟨mul_nonneg (sd_nonneg _ _) c3, by linarith [mul_le_mul (sd_le (L := L) c1 c2) c4 c3 (by linarith)]⟩
  have M1 : (0 : ℝ) ≤ ((x : ℝ) + y) / 2 + 1 ∧ ((x : ℝ) + y) / 2 + 1 ≤ 2 * M := ⟨by positivity, by linarith⟩
  have M2 : (0 : ℝ) ≤ ((z : ℝ) + w) / 2 + 1 ∧ ((z : ℝ) + w) / 2 + 1 ≤ 2 * M := ⟨by positivity, by linarith⟩
  have g1 : (((x : ℝ) - y) / 2) ^ 2 = (a : ℝ) ^ 2 := by
    have := congrArg (fun r : ℤ => (r : ℝ)) hp.1
    push_cast at this
    rw [div_pow, ← sq_abs, this]; ring
  have g2 : (((z : ℝ) - w) / 2) ^ 2 = ((dn : ℝ) / 2) ^ 2 := by
    have := congrArg (fun r : ℤ => (r : ℝ)) hp.2.1
    push_cast at this
    rw [div_pow, ← sq_abs, this]; ring
  have p1' : (0 : ℝ) ≤ i := by linarith
  have p2' : (0 : ℝ) ≤ tv S k := by linarith
  have i3 : (i : ℝ) = 0 ∨ (i : ℝ) = 1 / 2 ∨ 1 ≤ (i : ℝ) := by
    have h0 : 0 ≤ i := by exact_mod_cast p1'
    rcases h0.eq_or_lt with h | h
    · left; rw [← h]; simp
    · right; right; exact_mod_cast h
  have k3 : tv S k = 0 ∨ tv S k = 1 / 2 ∨ 1 ≤ tv S k := by
    rw [← e2]
    have h1 : 0 ≤ 2 * k + (S : ℤ) % 2 := by have := hon.2.1; rw [Nat.abs_cast] at this; omega
    generalize 2 * k + (S : ℤ) % 2 = e at *
    have h2 : e = 0 ∨ e = 1 ∨ 2 ≤ e := by omega
    rcases h2 with h | h | h
    · left; rw [h]; simp
    · right; left; rw [h]; simp
    · right; right; have : (2 : ℝ) ≤ e := by exact_mod_cast h
      linarith
  have o1' := sdb (((x : ℝ) + y) / 2 + 1) (i + 1) _ M1.1 M1.2 (om_nonneg (((x : ℝ) - y) / 2) (i + 1) (S / 2) (2 * N))
    (om_le (.inr (.inr (by linarith))) (by rw [g1]; nlinarith) (by positivity) (by linarith) (by linarith))
  have o2' := sdb (((x : ℝ) + y) / 2 + 1) i _ M1.1 M1.2 (om_nonneg (((x : ℝ) - y) / 2) i (S / 2) (2 * N - 1))
    (om_le i3 (by rw [g1]; nlinarith) (by positivity) (by linarith) (by linarith))
  have o3' := sdb (((z : ℝ) + w) / 2 + 1) (tv S k + 1) _ M2.1 M2.2 (om_nonneg (((z : ℝ) - w) / 2) (tv S k + 1) (S / 2) (2 * N))
    (om_le (.inr (.inr (by linarith))) (by rw [g2]; nlinarith) (by positivity) (by linarith) (by linarith))
  have o4' := sdb (((z : ℝ) + w) / 2 + 1) (tv S k) _ M2.1 M2.2 (om_nonneg (((z : ℝ) - w) / 2) (tv S k) (S / 2) (2 * N - 1))
    (om_le k3 (by rw [g2]; nlinarith) (by positivity) (by linarith) (by linarith))
  exact ⟨o1', o2', o3', o4'⟩

set_option maxHeartbeats 800000 in
/-- **The residual at a site.** -/
theorem site_residual (hpar : dn % 2 = S % 2) (hS : 0 < S) (hRS : R ≤ S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D : ℝ} (P : Pat S lam x y z w M D)
    {p F K : ℝ} {b b' b'' : ℕ → ℝ → ℂ} (hp0 : p ∈ Ioc (0 : ℝ) 1) (hM : 160 * D ^ 2 ≤ M) (hM2 : 8 * D + 2 * (a + dn + S + 3) ≤ √M)
    (E : Ends S a dn R lam p M F K g b b' b'') {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    1 / row q * ‖Complex.I * ((row q / M : ℝ) • star S x y z w (modeAmp S a dn R lam p M g b) q) -
        (R * p : ℝ) * modeAmp S a dn R lam p M g b (dia S q + 1) (row q)‖ ^ 2 ≤
      resC S D F K * ((if row q ≤ 3 * √M then 1 / M else 0) + 1 / √M * (1 / row q ^ 2 + 1 / (|M - row q| + 1) ^ 2)) := by
  have hD := P.one
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hM16 : 16 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hDM : D ≤ M := by nlinarith
  have hs1 : 0 < √M := sqrt_pos.2 hM0
  have hss : √M * √M = M := mul_self_sqrt hM0.le
  have hK : 0 ≤ K := (norm_nonneg _).trans (E.whole.bound 0 0 le_rfl)
  have hF := E.Fpos
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hSR : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  obtain ⟨-, hdS, p1, p2, p3, p4, p5, hr⟩ := site_facts hS hq
  have r1 := left_residual hpar hS hp P hDM hF E.left E.bound hq
  have r2 := right_residual hS hRS P hM hp0 E.whole hq
  obtain ⟨i, k, rfl, hon⟩ := site_left hpar hp hq
  obtain ⟨c1, -, c3⟩ := coord_left (S := S) (i := i) (k := k)
  obtain ⟨n1, n2⟩ := diag_real hon
  obtain ⟨o1, o2, o3, o4⟩ := onGrid_real hon
  rw [← c3] at n1 n2
  have e1 : (((2 * i : ℤ)) : ℝ) / 2 = i := by push_cast; ring
  have e2 : (((2 * k + (S : ℤ) % 2 : ℤ)) : ℝ) / 2 = tv S k := by push_cast; rw [mod_cast_real]; unfold tv; ring
  set q : ℤ × ℤ := (2 * i, 2 * k + (S : ℤ) % 2) with hqd
  have e1' : (q.1 : ℝ) / 2 = i := e1
  have e2' : (q.2 : ℝ) / 2 = tv S k := e2
  set κ := kap S R lam p M with hκd
  have hκ : ‖κ‖ = 1 := by
    rw [hκd, kap, norm_mul, norm_reflRight _ _ _ hp0.1, (norm_pow_I hM0 p).1, one_mul]
  -- the difference of the two solutions at the four neighbours
  have hΔ : 0 ≤ 2 * (F + K) / √(√M) := by positivity
  have mb : ∀ (j : ℕ) (N' : ℝ) (i' k' : ℤ), j ≤ S + 2 → (i' : ℝ) = N' - 1 / 2 + ((j : ℝ) - 1 - S / 2) / 2 → tv S k' = N' - 1 / 2 - ((j : ℝ) - 1 - S / 2) / 2 →
      √M / 2 ≤ N' → N' ≤ 3 * √M → ‖κ * leftAmp S a dn g j N' - rightAmp M b j N'‖ ≤ 2 * (F + K) / √(√M) := fun j N' i' k' h1 h2 h3 h4 h5 =>
    match_bound hp0.1 hM16 hF E.whole E.waveR E.waveL E.rule h1 h2 h3 (by linarith) h4 h5
  have sm := star_mix (S := S) (x := x) (y := y) (z := z) (w := w) M κ (leftAmp S a dn g) (rightAmp M b) q (row q / M)
  rw [e1', e2'] at sm
  change 1 / row q * ‖Complex.I * ((row q / M : ℝ) • star S x y z w (mixAmp M κ (leftAmp S a dn g) (rightAmp M b)) q) -
    (R * p : ℝ) * mixAmp M κ (leftAmp S a dn g) (rightAmp M b) (dia S q + 1) (row q)‖ ^ 2 ≤ _
  rw [sm]
  set N := row q with hN
  set n := dia S q with hn
  have hNe : N = (i + tv S k + 1) / 2 := c1
  have hN0 : 0 < N := by linarith
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hdS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨o1', o2', o3', o4'⟩ := link_bounds hS hp P hDM hon hr hNe
  have d1 : |N + 1 / 2 - N| ≤ 1 / 2 := by rw [add_sub_cancel_left]; norm_num
  have d2 : |N - 1 / 2 - N| ≤ 1 / 2 := by rw [sub_sub_cancel_left]; norm_num
  have t1 := cut_term (N := N) hM16 hN0 d1 o1'.1 o1'.2 (mb (n + 2) (N + 1 / 2) (i + 1) k (by omega) (by push_cast; rw [n1, hNe]; ring) (by push_cast; rw [n1, hNe]; ring)) hΔ
  have t4 := cut_term (N := N) hM16 hN0 d2 o4'.1 o4'.2 (mb (n + 2) (N - 1 / 2) i (k - 1) (by omega) (by push_cast; rw [n1, hNe]; ring) (by rw [tv_down]; push_cast; rw [n1, hNe]; ring)) hΔ
  have t2 := cut_term (N := N) hM16 hN0 d2 o2'.1 o2'.2 (mb n (N - 1 / 2) (i - 1) k (by omega) (by push_cast; rw [n1, hNe]; ring) (by rw [n1, hNe]; ring)) hΔ
  have t3 := cut_term (N := N) hM16 hN0 d1 o3'.1 o3'.2 (mb n (N + 1 / 2) i (k + 1) (by omega) (by rw [n1, hNe]; ring) (by rw [tv_up, n1, hNe]; ring)) hΔ
  obtain ⟨hc0, hc1⟩ := chi_mem M N
  have hc2 := chi_zero (M := M) (N := N) hs1
  have hc3 := chi_one (M := M) (N := N) hs1
  generalize ((N / M : ℝ) • ((sd (((x : ℝ) + y) / 2 + 1) (i + 1) * om (((x : ℝ) - y) / 2) (i + 1) (S / 2) (2 * N)) • _) : ℂ) = T1 at *
  generalize ((N / M : ℝ) • ((sd (((z : ℝ) + w) / 2 + 1) (tv S k) * om (((z : ℝ) - w) / 2) (tv S k) (S / 2) (2 * N - 1)) • _) : ℂ) = T4 at *
  generalize ((N / M : ℝ) • ((sd (((x : ℝ) + y) / 2 + 1) i * om (((x : ℝ) - y) / 2) i (S / 2) (2 * N - 1)) • _) : ℂ) = T2 at *
  generalize ((N / M : ℝ) • ((sd (((z : ℝ) + w) / 2 + 1) (tv S k + 1) * om (((z : ℝ) - w) / 2) (tv S k + 1) (S / 2) (2 * N)) • _) : ℂ) = T3 at *
  unfold mixAmp
  generalize Complex.I * ((N / M : ℝ) • star S x y z w (leftAmp S a dn g) q) = A at *
  generalize Complex.I * ((N / M : ℝ) • star S x y z w (rightAmp M b) q) = B at *
  generalize leftAmp S a dn g (n + 1) N = v at *
  generalize rightAmp M b (n + 1) N = v' at *
  have hnc1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnc2 : ‖(S : ℂ) - n + 1‖ = S - n + 1 := by
    rw [show (S : ℂ) - n + 1 = ((S - n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  set C := Complex.I * (((n : ℂ) + 1) * (T1 - T4) - ((S : ℂ) - n + 1) * (T2 - T3)) with hC
  have hCb : ‖C‖ ≤ if √M / 2 ≤ N ∧ N ≤ 3 * √M then ((S : ℝ) + 2) * (16 * (2 * (F + K) / √(√M))) else 0 := by
    rw [hC, norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnc1, hnc2]
    have u1 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add t1 t4)) (show 0 ≤ (n : ℝ) + 1 by linarith)
    have u2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add t2 t3)) (show 0 ≤ (S : ℝ) - n + 1 by linarith)
    refine (add_le_add u1 u2).trans (le_of_eq ?_)
    split_ifs <;> ring
  have e : ((chi M N : ℝ) : ℂ) * (κ * A) + ((1 - chi M N : ℝ) : ℂ) * B + C - ((R * p : ℝ) : ℂ) * (((chi M N : ℝ) : ℂ) * (κ * v) + ((1 - chi M N : ℝ) : ℂ) * v') =
      ((chi M N : ℝ) : ℂ) * (κ * (A - (R * p : ℝ) * v)) + ((1 - chi M N : ℝ) : ℂ) * (B - (R * p : ℝ) * v') + C := by ring
  rw [e]
  have hnorm : ‖((chi M N : ℝ) : ℂ) * (κ * (A - (R * p : ℝ) * v)) + ((1 - chi M N : ℝ) : ℂ) * (B - (R * p : ℝ) * v') + C‖ ≤
      chi M N * ‖A - (R * p : ℝ) * v‖ + (1 - chi M N) * ‖B - (R * p : ℝ) * v'‖ + ‖C‖ := by
    refine (norm_add₃_le).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, hκ, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - chi M N)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)).trans ?_
  unfold resC
  refine square_bound hM16 hr.le hc0 hc1 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hc2 hc3
    (fun h => r1 ?_) (fun h => r2 ?_) hCb
  · have h5 : N < 2 * √M := by by_contra! h4; exact h.ne' (hc2 h4)
    have h6 := pow_le_pow_left₀ hN0.le h5.le 2
    linarith [show (2 * √M) ^ 2 = 4 * (√M * √M) by ring]
  · have : √M < N := by by_contra! h4; exact h.ne (hc3 h4)
    linarith

end

end TwoReflections.Mode
