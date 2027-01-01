/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: the program of `LevelCrossing/Prog.lean` is correct, continued: the Taylor steps on the positive
ray and the quotient at infinity.
-/
import LevelCrossing.Quot
import LevelCrossing.Step

namespace LevelCrossing.Loc

open Ser Ball PhaseRule.Connection ThreeSpin.Sh SquareRootGrowth.Cert Complex

variable {W : ℕ} {a D H : ℂ} {A D' H' : B}

/-- One step for one solution. -/
theorem st_ok (hW : 0 < W) {z : ℝ} (hz : 0 < z) {p : ℂ × ℂ} {M : ℕ} {T Q0 Q1 Q2 y0 y1 : B} (hT : In W ((z / (1 + z) : ℝ) : ℂ) T)
    (h0 : In W (2 * ((z / (1 + z) : ℝ) * (1 / 2 - a - D * z - H * z ^ 2))) Q0) (h1 : In W (-((z / (1 + z) : ℝ) * z * (D + 2 * H * z)) / 2) Q1)
    (h2 : In W (-((z / (1 + z) : ℝ) * z ^ 2 * H) / 8) Q2) (hM : 9 * sz Q0 + (12 * sz Q1 + 16 * sz Q2) ≤ 36 * W * ((M + 1) * (M + 2)))
    (hy0 : In W p.1 y0) (hy1 : In W p.2 y1) {k : B → B → Bool} (h : st W M T Q0 Q1 Q2 y0 y1 k = true) :
    ∃ y0 y1, In W (nxt a D H z p).1 y0 ∧ In W (nxt a D H z p).2 y1 ∧ k y0 y1 = true := by
  unfold st at h
  simp only [fB_eq] at h
  set q0 : ℂ := (z / (1 + z) : ℝ) * (1 / 2 - a - D * z - H * z ^ 2)
  set q1 : ℂ := -((z / (1 + z) : ℝ) * z * (D + 2 * H * z))
  set q2 : ℂ := -((z / (1 + z) : ℝ) * z ^ 2 * H)
  have x1 : In W (p.2 / 4) (rd y1 4) := In.dvn (by norm_num) (by convert hy1 using 1; push_cast; ring)
  have b0 : tc ((z / (1 + z) : ℝ) : ℂ) q0 q1 q2 p.1 p.2 0 = p.1 := rfl
  have b1 : tc ((z / (1 + z) : ℝ) : ℂ) q0 q1 q2 p.1 p.2 1 = p.2 := by simp [tc, ts]
  have i0 : TayInv W (tc ((z / (1 + z) : ℝ) : ℂ) q0 q1 q2 p.1 p.2) 0 (rd y1 4) y0 zero zero (add y0 (rd y1 4)) (rd y1 4) := by
    refine ⟨?_, ?_, by simpa [sh] using in_zero, by simpa [sh] using in_zero, ?_, ?_⟩
    · convert x1 using 1; rw [zero_add, b1]; ring
    · convert hy0 using 1; rw [b0]; ring
    · convert hy0.add x1 using 1; simp only [ps, Finset.sum_range_succ, Finset.sum_range_zero, b0, b1]; ring
    · convert x1 using 1; simp only [ps1, Finset.sum_range_succ, Finset.sum_range_zero, b0, b1]; push_cast; ring
  obtain ⟨x1, x2, x3, x4, S, S1, hi, hk⟩ := tay_step hW hT h0 h1 h2 _ M 0 _ _ _ _ _ _ i0 h
  rw [zero_add] at hi
  simp only [fN_eq] at hk
  have hM' : (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 27 ≤ (3 - 7 / 3) * (((M : ℝ) + 1) * (M + 2)) := by
    have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
    have k0 := h0.sz hW'.le
    have k1 := h1.sz hW'.le
    have k2 := h2.sz hW'.le
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at k0
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at k1
    rw [norm_div, show ‖(8 : ℂ)‖ = 8 by norm_num] at k2
    have k3 : (9 * sz Q0 + (12 * sz Q1 + 16 * sz Q2) : ℝ) ≤ 36 * W * ((M + 1) * (M + 2)) := by exact_mod_cast hM
    have k4 : W * (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) ≤ W * (18 * ((M + 1) * (M + 2))) := by linarith
    have := le_of_mul_le_mul_left k4 hW'
    linarith
  obtain ⟨c1, c2⟩ := tay_close (t_mem hz).1 (t_mem hz).2 hM' hi
  refine ⟨_, _, c1, ?_, hk⟩
  have e : (nxt a D H z p).2 = ((5 : ℕ) : ℂ) * (1 / 4 * psum (dco (tc ((z / (1 + z) : ℝ) : ℂ) q0 q1 q2 p.1 p.2)) (1 / 4)) := by rw [nxt, Nat.cast_ofNat]; rfl
  rw [e]
  exact c2.nml 5

theorem chain_succ (M : ℕ) (k : B → B → B → B → Bool) (f P Q : ℕ) (u u1 v v1 : B) : Ball.chain W M A D' H' k (f + 1) P Q u u1 v v1 =
    let T := rd (nat W P) (P + Q)
    let Q0 := rd (nml P (add (add (nat W (Q * Q)) (neg (nml (2 * (Q * Q)) A))) (neg (add (nml (2 * (P * Q)) D') (nml (2 * (P * P)) H'))))) ((P + Q) * (Q * Q))
    let Q1 := neg (rd (nml (P * P) (add (nml Q D') (nml (2 * P) H'))) (2 * ((P + Q) * (Q * Q))))
    let Q2 := neg (rd (nml (P * P * P) H') (8 * ((P + Q) * (Q * Q))))
    cond (Nat.ble (9 * sz Q0 + (12 * sz Q1 + 16 * sz Q2)) (36 * W * ((M + 1) * (M + 2))))
      (st W M T Q0 Q1 Q2 u u1 fun u u1 => st W M T Q0 Q1 Q2 v v1 fun v v1 => Ball.chain W M A D' H' k f (5 * P) (4 * Q) u u1 v v1) false := by
  unfold Ball.chain
  simp only [fN_eq, fB_eq]
  rfl

theorem chain_ok (hW : 0 < W) (hA : In W a A) (hD : In W D D') (hH : In W H H') {M : ℕ} {p q : ℂ × ℂ} {k : B → B → B → B → Bool} (f : ℕ) :
    ∀ (n P Q : ℕ) (u u1 v v1 : B), 0 < P → 0 < Q → zn n = (P : ℝ) / Q → In W (ch a D H p n).1 u → In W (ch a D H p n).2 u1 →
      In W (ch a D H q n).1 v → In W (ch a D H q n).2 v1 → Ball.chain W M A D' H' k f P Q u u1 v v1 = true →
      ∃ u u1 v v1, In W (ch a D H p (n + f)).1 u ∧ In W (ch a D H q (n + f)).1 v ∧ k u u1 v v1 = true := by
  induction f with
  | zero => exact fun n P Q u u1 v v1 _ _ _ hu _ hv _ h => ⟨u, u1, v, v1, hu, hv, h⟩
  | succ f ih =>
    intro n P Q u u1 v v1 hP hQ hz hu hu1 hv hv1 h
    rw [chain_succ] at h
    obtain ⟨hM, h⟩ := cond_split h
    have hM := Nat.le_of_ble_eq_true hM
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hPQ : (P : ℂ) + Q ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
    have hzc : (zn n : ℂ) = P / Q := by rw [hz]; push_cast; rfl
    have ht : ((zn n / (1 + zn n) : ℝ) : ℂ) = P / (P + Q) := by
      push_cast; rw [hzc]
      rw [div_eq_div_iff (by rw [show (1 : ℂ) + P / Q = (P + Q) / Q by field_simp; ring]; exact div_ne_zero hPQ hQc) hPQ]
      field_simp; ring
    have hd : 0 < (P + Q) * (Q * Q) := by positivity
    have hT : In W ((zn n / (1 + zn n) : ℝ) : ℂ) (rd (nat W P) (P + Q)) := In.dvn (Nat.add_pos_left hP Q) (by
      convert in_nat W P using 1; rw [ht]; push_cast; field_simp)
    have h0 : In W (2 * ((zn n / (1 + zn n) : ℝ) * (1 / 2 - a - D * zn n - H * zn n ^ 2)))
        (rd (nml P (add (add (nat W (Q * Q)) (neg (nml (2 * (Q * Q)) A))) (neg (add (nml (2 * (P * Q)) D') (nml (2 * (P * P)) H'))))) ((P + Q) * (Q * Q))) := In.dvn hd (by
      convert (((in_nat W (Q * Q)).add (hA.nml (2 * (Q * Q))).neg).add ((hD.nml (2 * (P * Q))).add (hH.nml (2 * (P * P)))).neg).nml P using 1
      rw [ht, hzc]; push_cast; field_simp; ring)
    have h1 : In W (-((zn n / (1 + zn n) : ℝ) * zn n * (D + 2 * H * zn n)) / 2)
        (neg (rd (nml (P * P) (add (nml Q D') (nml (2 * P) H'))) (2 * ((P + Q) * (Q * Q))))) := by
      rw [neg_div]
      refine In.neg (In.dvn (n := 2 * ((P + Q) * (Q * Q))) (by positivity) ?_)
      convert ((hD.nml Q).add (hH.nml (2 * P))).nml (P * P) using 1
      rw [ht, hzc]; push_cast; field_simp
    have h2 : In W (-((zn n / (1 + zn n) : ℝ) * zn n ^ 2 * H) / 8)
        (neg (rd (nml (P * P * P) H') (8 * ((P + Q) * (Q * Q))))) := by
      rw [neg_div]
      refine In.neg (In.dvn (n := 8 * ((P + Q) * (Q * Q))) (by positivity) ?_)
      convert hH.nml (P * P * P) using 1
      rw [ht, hzc]; push_cast; field_simp
    obtain ⟨u', u1', hu', hu1', h⟩ := st_ok hW (zn_pos n) hT h0 h1 h2 hM hu hu1 h
    obtain ⟨v', v1', hv', hv1', h⟩ := st_ok hW (zn_pos n) hT h0 h1 h2 hM hv hv1 h
    obtain ⟨u, u1, v, v1, k1, k2, k3⟩ := ih (n + 1) (5 * P) (4 * Q) u' u1' v' v1' (by positivity) (by positivity)
      (by rw [show zn (n + 1) = 5 / 4 * zn n by unfold zn; ring, hz]; push_cast; field_simp) hu' hu1' hv' hv1' h
    rw [show n + 1 + f = n + (f + 1) by ring] at k1 k2
    exact ⟨u, u1, v, v1, k1, k2, k3⟩

/-- the two solutions on the ray, without the common factor -/
noncomputable def yU (a D H : ℂ) (n : ℕ) : ℂ := (ch a D H (iU a D H) n).1
noncomputable def yV (a D H : ℂ) (n : ℕ) : ℂ := (ch a D H (iV a D H) n).1
/-- the Wronskian at `z = 1/2` -/
noncomputable def w0 (a D H : ℂ) : ℂ := (iU a D H).1 * (iV a D H).2 - (iV a D H).1 * (iU a D H).2

theorem infty_ok (hW : 0 < W) (ha : ‖a‖ ≤ 1) (hD1 : ‖D‖ ≤ 1) (hH1 : ‖H‖ ≤ 1) {M N M' : ℕ} (hM : 14 ≤ M)
    (hA : In W a A) (hD : In W D D') (hH : In W H H') {k : B → Bool} (h : infty W M N M' A D' H' k = true) :
    ((iU a D H).1 ≠ 0 ∧ -0.66 ≤ ((iU a D H).2 / (iU a D H).1).re ∧ yU a D H N ≠ 0 ∧ w0 a D H ≠ 0) ∧
      ∃ b, k b = true ∧ ∀ L : ℂ, ‖yV a D H N / yU a D H N - L‖ ≤ 6 * ‖w0 a D H‖ / ‖yU a D H N‖ ^ 2 → In W L b := by
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  unfold infty at h
  obtain ⟨u, u1, r, r1, hu, hu1, hr, hr1, h⟩ := uvS_ok hW ha hD1 hH1 hM true hA hD hH h
  simp only [fB_eq] at h
  simp only [ite_true] at hu hu1 hr hr1
  have k1 : In W (iU a D H).1 u := hu
  have k2 : In W (iU a D H).2 u1 := hu1
  have k3 : In W (iV a D H).1 (Ball.sub r (nat W 2)) := by convert hr.sub (in_nat W 2) using 1; rw [iV]; push_cast; ring
  have k4 : In W (iV a D H).2 (Ball.sub (add (nat W 2) r1) (Ball.mul W A u)) := ((in_nat W 2).add hr1).sub (hA.mul hW hu)
  have k5 := (k1.det hW k4 k3 k2).sz hW'.le
  obtain ⟨n3, h⟩ := cond_split h
  have n3 := nz_ne (k1.det hW k4 k3 k2) n3
  obtain ⟨n1, q, hq, h⟩ := dv_ok hW k2 k1 h
  obtain ⟨h1, h⟩ := cond_split h
  have hre : -0.66 ≤ ((iU a D H).2 / (iU a D H).1).re := by
    have h2 : 0 ≤ 100 * (q.re - q.er) + (66 * W : ℕ) := by
      have : iadd (imul (Int.ofNat 100) (iadd q.re (ineg (Int.ofNat q.er)))) (Int.ofNat (Nat.mul 66 W)) = 100 * (q.re - q.er) + (66 * W : ℕ) := by
        simp only [iadd_eq, imul_eq, ineg_eq]; rfl
      rw [this] at h1
      cases h3 : (100 * (q.re - q.er) + (66 * W : ℕ) : ℤ) with
      | ofNat n => simp
      | negSucc n => rw [h3] at h1; simp at h1
    have h3 : (0 : ℝ) ≤ 100 * (q.re - q.er) + 66 * W := by exact_mod_cast h2
    have h4 := (abs_re_le_norm _).trans (show _ ≤ (q.er : ℝ) from hq)
    set x := (iU a D H).2 / (iU a D H).1
    have h5 : (((W : ℝ) : ℂ) * x - q.c).re = W * x.re - q.re := by simp [B.c]
    rw [h5] at h4
    have h6 := (abs_le.1 h4).1
    have h7 : (W : ℝ) * (-0.66) ≤ W * x.re := by norm_num; linarith
    exact le_of_mul_le_mul_left h7 hW'
  obtain ⟨y, y1, v, v1, hy, hv, h⟩ := chain_ok hW hA hD hH N 0 1 2 _ _ _ _ one_pos two_pos (by simp [zn]) k1 k2 k3 k4 h
  rw [zero_add] at hy hv
  simp only [fN_eq] at h
  obtain ⟨h1, h⟩ := cond_split h
  obtain ⟨n2, q, hq, h⟩ := dv_ok hW hv hy h
  refine ⟨⟨n1, hre, n2, n3⟩, _, h, fun L hL => hq.wd ?_⟩
  set l := nrm y - 2 * y.er with hl
  have hl1 : 1 ≤ l := Nat.le_of_ble_eq_true h1
  have hl' : (l : ℝ) ≤ 2 * (W * ‖yU a D H N‖) := (hy.low hl).resolve_right (by omega)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hyn : 0 < ‖yU a D H N‖ := norm_pos_iff.2 n2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW'.le, norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left hL hW'.le).trans ?_
  generalize sz (Ball.det W u _ _ u1) = s at k5 h ⊢
  change _ ≤ (((24 * (s * (W * W))) / (l * l) + 1 : ℕ) : ℝ)
  have hll : 0 < l * l := by positivity
  have h3 : ((24 * (s * (W * W)) : ℕ) : ℝ) / ((l * l : ℕ) : ℝ) ≤ (((24 * (s * (W * W))) / (l * l) + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hll)]
    have : 24 * (s * (W * W)) ≤ (24 * (s * (W * W)) / (l * l) + 1) * (l * l) := by
      have := Nat.lt_div_mul_add (a := 24 * (s * (W * W))) hll; linarith [Nat.add_mul (24 * (s * (W * W)) / (l * l)) 1 (l * l)]
    exact_mod_cast this
  refine le_trans ?_ h3
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (l : ℝ) * l ≤ 4 * (W * W) * ‖yU a D H N‖ ^ 2 := by nlinarith [mul_self_le_mul_self hl0.le hl']
  have h5 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have k5' : W * ‖w0 a D H‖ ≤ s := k5
  calc _ = 6 * (W * ‖w0 a D H‖) * (l * l) := by ring
    _ ≤ 6 * s * (4 * (W * W) * ‖yU a D H N‖ ^ 2) := mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    _ = _ := by ring

end LevelCrossing.Loc
