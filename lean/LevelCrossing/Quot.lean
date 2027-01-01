/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: the program of `LevelCrossing/Prog.lean` is correct. This file has the quotient, the loops with
their tails and the corner `z = -1`.
-/
import LevelCrossing.Prog
import LevelCrossing.Tail
import LevelCrossing.Match

namespace LevelCrossing.Ball

open ThreeSpin.Sh SquareRootGrowth.Cert Complex

theorem cond_split {b x : Bool} (h : cond b x false = true) : b = true ∧ x = true := by cases b <;> simp_all
theorem and_split {b x : Bool} (h : and b x = true) : b = true ∧ x = true := by cases b <;> simp_all

variable {W : ℕ} {x y z t : ℂ} {a b c d : B}

theorem In.sub (h : In W x a) (h' : In W y b) : In W (x - y) (Ball.sub a b) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem In.mul (hW : 0 < W) (h : In W x a) (h' : In W y b) : In W (x * y) (Ball.mul W a b) :=
  In.rd' hW (by simpa using In.mac in_zero h h') rfl
theorem In.det (hW : 0 < W) (h1 : In W x a) (h2 : In W y b) (h3 : In W z c) (h4 : In W t d) : In W (x * y - z * t) (Ball.det W a b c d) :=
  In.rd' hW (by simpa [sub_eq_add_neg] using In.mac (In.mac in_zero h1 h2) h3.neg h4) rfl
/-- a ball for `d x` gives a ball for `x` -/
theorem In.dvn {n : ℕ} (hn : 0 < n) (h : In W (n * x) a) : In W x (Ball.rd a n) := by
  refine In.rd (v := W * n) hn rfl ?_
  unfold In at h ⊢
  convert h using 3
  push_cast; ring

theorem half_le (b : B) : (nrm b : ℝ) ≤ 2 * ‖b.c‖ := by
  have h : ((nrm b : ℕ) : ℝ) = |(b.re : ℝ)| + |(b.im : ℝ)| := by
    rw [← iabs_eq, ← iabs_eq]; exact Nat.cast_add _ _
  have h1 : b.c.re = b.re := by simp [B.c]
  have h2 : b.c.im = b.im := by simp [B.c]
  have := abs_re_le_norm b.c
  have := abs_im_le_norm b.c
  rw [h1] at *; rw [h2] at *
  rw [h]; linarith

/-- the lower bound for the norm -/
theorem In.low (h : In W y b) {l : ℕ} (hl : l = nrm b - 2 * b.er) : (l : ℝ) ≤ 2 * (W * ‖y‖) ∨ l = 0 := by
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · exact Or.inr h0
  left
  have h1 : l + 2 * b.er = nrm b := by omega
  have h2 : (l : ℝ) + 2 * b.er = nrm b := by exact_mod_cast h1
  have h3 := half_le b
  have h4 : ‖b.c‖ ≤ ‖(W : ℂ) * y‖ + b.er := by
    have : ‖b.c‖ ≤ ‖(W : ℂ) * y‖ + ‖(W : ℂ) * y - b.c‖ := by
      calc ‖b.c‖ = ‖(W : ℂ) * y - ((W : ℂ) * y - b.c)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h5 : ‖(W : ℂ) * y - b.c‖ ≤ b.er := by simpa [In] using h
    linarith
  rw [norm_mul, Complex.norm_natCast] at h4
  linarith

theorem nz_ne (h : In W y b) (hb : nz b = true) : y ≠ 0 := by
  have h1 : 1 ≤ nrm b - 2 * b.er := Nat.le_of_ble_eq_true hb
  rintro rfl
  rcases h.low rfl with h2 | h2
  · have : (1 : ℝ) ≤ (nrm b - 2 * b.er : ℕ) := by exact_mod_cast h1
    simp only [norm_zero, mul_zero] at h2; linarith
  · omega

/-- The quotient is correct. -/
theorem dv_ok (hW : 0 < W) (hx : In W x a) (hy : In W y b) {k : B → Bool} (h : dv W a b k = true) : y ≠ 0 ∧ ∃ q, In W (x / y) q ∧ k q = true := by
  unfold dv at h
  simp only [fN_eq, fI_eq, fB_eq] at h
  obtain ⟨h1, h⟩ := cond_split h
  refine ⟨nz_ne hy h1, _, ?_, h⟩
  have hy0 := nz_ne hy h1
  generalize idv _ _ = qr at h1 ⊢
  generalize idv _ _ = qi at h1 ⊢
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  set q : ℂ := ((qr : ℂ) + qi * I) / W with hq
  have hqi : In W (-q) ⟨ineg qr, ineg qi, 0⟩ := by
    simp only [In, B.c, ineg_eq, hq]
    rw [show ((W : ℝ) : ℂ) * -(((qr : ℂ) + qi * I) / W) - (((-qr : ℤ) : ℂ) + ((-qi : ℤ) : ℂ) * I) = 0 by push_cast; field_simp; ring]
    simp
  have hxx : In (W * W) x (nml W a) := by
    have := hx.nml W
    unfold In at this ⊢
    convert this using 3
    push_cast; ring
  have hr := In.mac hxx hqi hy
  have hs := hr.sz (by positivity)
  set r := sz (mac (nml W a) ⟨ineg qr, ineg qi, 0⟩ b)
  set l := nrm b - 2 * b.er with hl
  have hl1 : 1 ≤ l := Nat.le_of_ble_eq_true h1
  have hl' : (l : ℝ) ≤ 2 * (W * ‖y‖) := (hy.low hl).resolve_right (by omega)
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have e1 : ((W : ℝ) : ℂ) * (x / y) - B.c ⟨qr, qi, Nat.succ (Nat.div (Nat.mul 2 r) l)⟩ = W * ((x + -q * y) / y) := by
    simp only [B.c]
    have : (qr : ℂ) + qi * I = W * q := by rw [hq]; field_simp
    rw [this]; push_cast; field_simp; ring
  change ‖((W : ℝ) : ℂ) * (x / y) - B.c ⟨qr, qi, Nat.succ (Nat.div (Nat.mul 2 r) l)⟩‖ ≤ ((Nat.succ (Nat.div (Nat.mul 2 r) l) : ℕ) : ℝ)
  rw [e1, norm_mul, norm_div, Complex.norm_natCast]
  have h3 : (2 * r : ℝ) / l ≤ ((Nat.succ (Nat.div (Nat.mul 2 r) l) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hl0]
    have : 2 * r ≤ (2 * r / l + 1) * l := by have := Nat.lt_div_mul_add (a := 2 * r) hl1; linarith [Nat.add_mul (2 * r / l) 1 l]
    exact_mod_cast this
  refine le_trans ?_ h3
  rw [le_div_iff₀ hl0, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hyn]
  have h4 : 0 ≤ W * ‖x + -q * y‖ := by positivity
  calc _ ≤ W * ‖x + -q * y‖ * (2 * (W * ‖y‖)) := mul_le_mul_of_nonneg_left hl' h4
    _ = 2 * (W * W * ‖x + -q * y‖) * ‖y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hyn.le

open Ser PhaseRule.Connection

theorem uvS_ok (hW : 0 < W) {a D H : ℂ} {A D' H' : B} (ha : ‖a‖ ≤ 1) (hD1 : ‖D‖ ≤ 1) (hH1 : ‖H‖ ≤ 1) {M : ℕ} (hM : 14 ≤ M) (s : Bool)
    (hA : In W a A) (hD : In W D D') (hH : In W H H') {k : B → B → B → B → Bool} (h : uvS W M s A D' H' k = true) :
    ∃ S S1 R R1, In W (psum (uc a D H) ((if s then 1 else -1) / 2)) S ∧ In W (((if s then 1 else -1) / 2) * psum (dco (uc a D H)) ((if s then 1 else -1) / 2)) S1 ∧
      In W (psum (vc a D H) ((if s then 1 else -1) / 2)) R ∧ In W (((if s then 1 else -1) / 2) * psum (dco (vc a D H)) ((if s then 1 else -1) / 2)) R1 ∧
      k S S1 R R1 = true := by
  unfold uvS at h
  have i0 : UvInv W (uc a D H) (vc a D H) ((if s then 1 else -1) / 2) 0 (nat W 1) zero zero zero (sg s (neg (nat W 2))) zero (nat W 1) zero zero zero := by
    have e1 : In W 1 (nat W 1) := by simpa using in_nat W 1
    have e2 : In W ((if s then 1 else -1) * -2) (sg s (neg (nat W 2))) := In.sg s (by simpa using (in_nat W 2).neg)
    refine ⟨by simpa [uc, us] using e1, by simpa [sh] using in_zero, by simpa [sh] using in_zero, by simpa [vc, vs] using in_zero, ?_, by simpa [sh] using in_zero,
      by simpa [ps, uc, us] using e1, by simpa [ps1] using in_zero, by simpa [ps, vc, vs] using in_zero, by simpa [ps1] using in_zero⟩
    convert e2 using 1
    cases s <;> simp [sh]
  obtain ⟨u1, u2, u3, v1, v2, v3, S, S1, R, R1, hi, hk⟩ := uv_loop hW s rfl hA hD hH _ M 0 _ _ _ _ _ _ _ _ _ _ i0 h
  rw [zero_add] at hi
  simp only [fN_eq, fB_eq] at hk
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := uv_close ha hD1 hH1 (by cases s <;> norm_num) hM hi
  exact ⟨_, _, _, _, h1, h2, h3, h4, hk⟩

theorem wlS_ok (hW : 0 < W) {a D H : ℂ} {A D' H' : B} (ha : ‖a‖ ≤ 1) (hD1 : ‖D‖ ≤ 1) (hH1 : ‖H‖ ≤ 1) {M : ℕ} (hM : 14 ≤ M) {e : ℕ} (he : e = 0 ∨ e = 1)
    (hA : In W (a - D + H) A) (hD : In W (D - 2 * H) D') (hH : In W H H') {k : B → B → Bool} (h : wlS W M e A D' H' k = true) :
    ∃ S S1, In W (psum (wc e a D H) (1 / 2)) S ∧ In W (1 / 2 * psum (dco (wc e a D H)) (1 / 2)) S1 ∧ k S S1 = true := by
  unfold wlS at h
  have i0 : WlInv W (wc e a D H) 0 (nat W 1) zero zero (nat W 1) zero := by
    have e1 : In W 1 (nat W 1) := by simpa using in_nat W 1
    exact ⟨by simpa [wc, ws] using e1, by simpa [sh] using in_zero, by simpa [sh] using in_zero, by simpa [ps, wc, ws] using e1, by simpa [ps1] using in_zero⟩
  obtain ⟨x1, x2, x3, S, S1, hi, hk⟩ := wl_loop hW he hA hD hH _ M 0 _ _ _ _ _ i0 h
  rw [zero_add] at hi
  simp only [fN_eq, fB_eq] at hk
  obtain ⟨h1, h2⟩ := wl_close (by rcases he with rfl | rfl <;> simp) ha hD1 hH1 hM hi
  exact ⟨_, _, h1, h2, hk⟩

end LevelCrossing.Ball

namespace LevelCrossing.Loc

open Ser Ball PhaseRule.Connection ThreeSpin.Sh SquareRootGrowth.Cert Complex

noncomputable section

/-- the values and derivatives of the two solutions at `z = -1`, at the point `z = -1/2` -/
def wE (a D H : ℂ) : ℂ := psum (wc 0 a D H) (1 / 2)
def wE1 (a D H : ℂ) : ℂ := psum (dco (wc 0 a D H)) (1 / 2)
def wO (a D H : ℂ) : ℂ := psum (wc 1 a D H) (1 / 2)
def wO1 (a D H : ℂ) : ℂ := psum (wc 1 a D H) (1 / 2) + psum (dco (wc 1 a D H)) (1 / 2)
def m0 (a D H : ℂ) : ℂ := psum (uc a D H) (-1 / 2)
def m1 (a D H : ℂ) : ℂ := psum (dco (uc a D H)) (-1 / 2)
def dl (a D H : ℂ) : ℂ := wE a D H * wO1 a D H - wE1 a D H * wO a D H
def nA (a D H : ℂ) : ℂ := m0 a D H * wO1 a D H - wO a D H * m1 a D H
def nB (a D H : ℂ) : ℂ := wE a D H * m1 a D H - wE1 a D H * m0 a D H
def nC (a D H : ℂ) : ℂ := X0 a D H * wO1 a D H - wO a D H * X1 a D H
def nF (a D H : ℂ) : ℂ := wE a D H * X1 a D H - wE1 a D H * X0 a D H

theorem cross_of {a D H : ℂ} (h : dl a D H ≠ 0) : Cross a D H (nA a D H / dl a D H) (nB a D H / dl a D H) (nC a D H / dl a D H) (nF a D H / dl a D H) := by
  constructor
  · change m0 a D H = _ / _ * wE a D H + _ / _ * wO a D H
    field_simp; simp only [dl, nA, nB]; ring
  · change m1 a D H = _ / _ * wE1 a D H + _ / _ * wO1 a D H
    field_simp; simp only [dl, nA, nB]; ring
  · change _ = _ / _ * wE a D H + _ / _ * wO a D H
    field_simp; simp only [dl, nC, nF]; ring
  · change _ = _ / _ * wE1 a D H + _ / _ * wO1 a D H
    field_simp; simp only [dl, nC, nF]; ring

theorem corner_ok {W : ℕ} (hW : 0 < W) {a D H : ℂ} {A D' H' : B} (ha : ‖a‖ ≤ 1) (hD1 : ‖D‖ ≤ 1) (hH1 : ‖H‖ ≤ 1) {M : ℕ} (hM : 14 ≤ M)
    (hA : In W a A) (hD : In W D D') (hH : In W H H') {k : B → B → Bool} (h : corner W M A D' H' k = true) :
    (dl a D H ≠ 0 ∧ nA a D H ≠ 0 ∧ nB a D H ≠ 0) ∧ ∃ R0 R1, In W (nC a D H / nA a D H) R0 ∧ In W (nF a D H / nB a D H) R1 ∧ k R0 R1 = true := by
  unfold corner at h
  obtain ⟨s, s1, t, t1, hs, hs1, ht, ht1, h⟩ := uvS_ok hW ha hD1 hH1 hM false hA hD hH h
  simp only [fB_eq] at h
  obtain ⟨e, e1, he, he1, h⟩ := wlS_ok hW ha hD1 hH1 hM (Or.inl rfl) ((hA.sub hD).add hH) (hD.sub (by simpa using hH.nml 2)) hH h
  obtain ⟨o, o1, ho, ho1, h⟩ := wlS_ok hW ha hD1 hH1 hM (Or.inr rfl) ((hA.sub hD).add hH) (hD.sub (by simpa using hH.nml 2)) hH h
  simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, Nat.cast_one] at hs hs1 ht ht1 he he1 ho ho1
  have k0 : In W (wE a D H) e := he
  have k1 : In W (wE1 a D H) (nml 2 e1) := by convert he1.nml 2 using 1; rw [wE1]; push_cast; ring
  have k2 : In W (wO a D H) o := ho
  have k3 : In W (wO1 a D H) (add o (nml 2 o1)) := by convert ho.add (ho1.nml 2) using 1; rw [wO1]; push_cast; ring
  have k4 : In W (m0 a D H) s := hs
  have k5 : In W (m1 a D H) (neg (nml 2 s1)) := by convert (hs1.nml 2).neg using 1; rw [m1]; push_cast; ring
  have k6 : In W (X0 a D H) (add (nat W 2) t) := (in_nat W 2).add ht
  have k7 : In W (X1 a D H) (add (Ball.sub (nat W 4) (nml 2 t1)) (nml 2 (Ball.mul W A s))) := by
    convert ((in_nat W 4).sub (ht1.nml 2)).add ((hA.mul hW hs).nml 2) using 1; rw [X1]; push_cast; ring
  obtain ⟨h1, h⟩ := cond_split h
  obtain ⟨h1, h2⟩ := and_split h1
  obtain ⟨h2, h3⟩ := and_split h2
  refine ⟨⟨nz_ne (k0.det hW k3 k1 k2) h1, nz_ne (k4.det hW k3 k2 k5) h2, nz_ne (k0.det hW k5 k1 k4) h3⟩, ?_⟩
  obtain ⟨-, R0, r0, h⟩ := dv_ok hW (k6.det hW k3 k2 k7) (k4.det hW k3 k2 k5) h
  obtain ⟨-, R1, r1, h⟩ := dv_ok hW (k0.det hW k7 k1 k6) (k0.det hW k5 k1 k4) h
  exact ⟨R0, R1, r0, r1, h⟩

end

end LevelCrossing.Loc
