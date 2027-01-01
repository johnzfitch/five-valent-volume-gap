/-
The operations of `LevelCrossing/BallCode.lean` are correct: a ball contains the number that it stands for.
-/
import LevelCrossing.BallCode
import SquareRootGrowth.CertPoly
import Mathlib

namespace LevelCrossing.Ball

open ThreeSpin.Sh SquareRootGrowth.Cert Complex

/-- The centre of a ball. -/
def B.c (b : B) : ℂ := (b.re : ℂ) + b.im * I

/-- `x` lies in the ball `b` with the scale `w`. -/
def In (w : ℝ) (x : ℂ) (b : B) : Prop := ‖w * x - b.c‖ ≤ b.er

@[simp] theorem fB_eq {α : Type} (b : B) (k : B → α) : fB b k = k b := by simp [fB, fI_eq, fN_eq]

theorem iabs_eq (a : ℤ) : ((iabs a : ℕ) : ℝ) = |(a : ℝ)| := by
  cases a with
  | ofNat n => change (n : ℝ) = |((n : ℤ) : ℝ)|; simp
  | negSucc n =>
    change ((n.succ : ℕ) : ℝ) = _
    rw [Int.negSucc_eq]; push_cast
    rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]; ring

theorem norm_c_le (b : B) : ‖b.c‖ ≤ (nrm b : ℕ) := by
  have h : ((nrm b : ℕ) : ℝ) = |(b.re : ℝ)| + |(b.im : ℝ)| := by
    rw [← iabs_eq, ← iabs_eq]; exact Nat.cast_add _ _
  rw [h]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]

theorem In.norm_le {w : ℝ} {x : ℂ} {b : B} (h : In w x b) (hw : 0 ≤ w) : w * ‖x‖ ≤ (nrm b : ℝ) + b.er := by
  have h1 : ‖(w : ℂ) * x‖ ≤ ‖(w : ℂ) * x - b.c‖ + ‖b.c‖ := by simpa using norm_add_le ((w : ℂ) * x - b.c) b.c
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw] at h1
  linarith [norm_c_le b, show _ ≤ _ from h]

theorem idv_err (a : ℤ) {d : ℕ} (hd : 0 < d) : |(a : ℝ) / d - idv a d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have key : ∀ n : ℕ, |(n : ℝ) / d - (n / d : ℕ)| ≤ 1 := fun n => by
    have h1 : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
    have h2 : (n : ℝ) / d < (n / d : ℕ) + 1 := by
      rw [div_lt_iff₀ hd']; exact_mod_cast (by have := Nat.lt_div_mul_add (a := n) hd; linarith : n < (n / d + 1) * d)
    rw [abs_le]; constructor <;> linarith
  cases a with
  | ofNat n =>
    have h : idv (Int.ofNat n) d = ((n / d : ℕ) : ℤ) := pos_eq _
    rw [h, Int.cast_natCast]; exact key n
  | negSucc n =>
    have h : idv (Int.negSucc n) d = -((n.succ / d : ℕ) : ℤ) := by
      refine (isub_eq _ _).trans ?_
      rw [Int.natCast_zero, zero_sub]; rfl
    rw [h, Int.cast_neg, Int.cast_natCast, Int.negSucc_eq, abs_sub_comm]
    have := key n.succ
    rw [Nat.cast_succ] at this
    push_cast at this ⊢
    convert this using 2; ring

section ops
variable {w : ℝ} {x y z : ℂ} {a b c : B}

theorem In.mono (h : In w x a) (h1 : a.re = b.re) (h2 : a.im = b.im) (h3 : a.er ≤ b.er) : In w x b := by
  have : a.c = b.c := by simp [B.c, h1, h2]
  unfold In at h ⊢
  rw [← this]
  exact h.trans (Nat.cast_le.2 h3)

theorem in_zero : In w 0 zero := by simp [In, zero, B.c]

theorem in_nat (W n : ℕ) : In W (n : ℂ) (nat W n) := by
  have : (nat W n).c = (W : ℂ) * n := by
    simp only [B.c, nat]
    simp [mul_comm]
  simp only [In, this]; simp

theorem In.add (h : In w x a) (h' : In w y b) : In w (x + y) (add a b) := by
  have : (Ball.add a b).c = a.c + b.c := by simp [B.c, Ball.add]; ring
  simp only [In, this]
  have h2 : ((Ball.add a b).er : ℝ) = a.er + b.er := Nat.cast_add _ _
  rw [h2]
  calc _ = ‖(w * x - a.c) + (w * y - b.c)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h h')

theorem In.neg (h : In w x a) : In w (-x) (neg a) := by
  have : (Ball.neg a).c = -a.c := by simp [B.c, Ball.neg]; ring
  simp only [In, this]
  calc _ = ‖-(w * x - a.c)‖ := by congr 1; ring
    _ ≤ _ := by rw [norm_neg]; exact h

theorem In.nml (n : ℕ) (h : In w x a) : In w (n * x) (nml n a) := by
  have : (Ball.nml n a).c = n * a.c := by simp [B.c, Ball.nml]; ring
  simp only [In, this]
  have h2 : ((Ball.nml n a).er : ℝ) = n * a.er := Nat.cast_mul _ _
  rw [h2]
  calc _ = ‖(n : ℂ) * (w * x - a.c)‖ := by congr 1; ring
    _ ≤ _ := by rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem In.mac (hz : In (w * w) z a) (h : In w x c) (h' : In w y b) : In (w * w) (z + x * y) (mac a c b) := by
  have h1 : (Ball.mac a c b).c = a.c + c.c * b.c := by
    simp only [B.c, Ball.mac, iadd_eq, imul_eq, ineg_eq]; push_cast; linear_combination -(c.im * b.im : ℂ) * I_sq
  have h2 : ((Ball.mac a c b).er : ℝ) = a.er + ((nrm c : ℝ) * b.er + c.er * (nrm b + b.er)) := by
    change ((_ + (_ * _ + _ * (_ + _)) : ℕ) : ℝ) = _; push_cast; ring
  simp only [In, h1, h2]
  have h3 : ‖(w : ℂ) * y‖ ≤ nrm b + b.er := by
    calc _ = ‖(w * y - b.c) + b.c‖ := by rw [sub_add_cancel]
      _ ≤ _ := by linarith [norm_add_le ((w : ℂ) * y - b.c) b.c, norm_c_le b, show _ ≤ _ from h']
  have h4 : ‖((w : ℂ) * x - c.c) * (w * y)‖ ≤ c.er * (nrm b + b.er) := by
    rw [norm_mul]; exact mul_le_mul h h3 (norm_nonneg _) (Nat.cast_nonneg _)
  have h5 : ‖c.c * ((w : ℂ) * y - b.c)‖ ≤ nrm c * b.er := by
    rw [norm_mul]; exact mul_le_mul (norm_c_le c) h' (norm_nonneg _) (Nat.cast_nonneg _)
  have h6 : ((w * w : ℝ) : ℂ) * (z + x * y) - (a.c + c.c * b.c) =
      (((w * w : ℝ) : ℂ) * z - a.c) + (c.c * ((w : ℂ) * y - b.c) + ((w : ℂ) * x - c.c) * (w * y)) := by push_cast; ring
  rw [h6]
  exact (norm_add_le _ _).trans (add_le_add hz ((norm_add_le _ _).trans (add_le_add h5 h4)))

/-- Division of a ball with the scale `w d` gives the scale `w`; the number is divided too. -/
theorem In.rd {d : ℕ} {v : ℝ} (hd : 0 < d) (hv : v = w * d) (h : In v x a) : In w x (rd a d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : ‖(w : ℂ) * x - a.c / d‖ ≤ a.er / d := by
    have : (w : ℂ) * x - a.c / d = ((v : ℂ) * x - a.c) / d := by rw [hv]; push_cast; field_simp
    rw [this, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right h hd'.le
  have h2 : ‖a.c / d - (Ball.rd a d).c‖ ≤ 2 := by
    have : a.c / d - (Ball.rd a d).c = (((a.re : ℝ) / d - idv a.re d : ℝ) : ℂ) + (((a.im : ℝ) / d - idv a.im d : ℝ) : ℂ) * I := by
      simp only [B.c, Ball.rd]; push_cast; ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    linarith [idv_err a.re hd, idv_err a.im hd, Real.norm_eq_abs ((a.re : ℝ) / d - idv a.re d), Real.norm_eq_abs ((a.im : ℝ) / d - idv a.im d)]
  have h3 : (a.er : ℝ) / d ≤ (a.er / d : ℕ) + 1 := by
    rw [div_le_iff₀ hd']; exact_mod_cast (by have := Nat.lt_div_mul_add (a := a.er) hd; linarith : a.er ≤ (a.er / d + 1) * d)
  have h4 : ((Ball.rd a d).er : ℝ) = (a.er / d : ℕ) + 3 := by change ((a.er / d + 3 : ℕ) : ℝ) = _; push_cast; ring
  simp only [In, h4]
  calc _ = ‖((w : ℂ) * x - a.c / d) + (a.c / d - (Ball.rd a d).c)‖ := by congr 1; ring
    _ ≤ _ := by linarith [norm_add_le ((w : ℂ) * x - a.c / d) (a.c / d - (Ball.rd a d).c)]

/-- The rounded quotient of a sum of products. -/
theorem In.rd' {d : ℕ} (hd : 0 < d) (hy : In (w * w) y a) (h : y * w = x * d) : In w x (Ball.rd a d) := by
  refine In.rd (v := w * d) hd rfl ?_
  unfold In at hy ⊢
  convert hy using 3
  push_cast
  linear_combination -(w : ℂ) * h

theorem In.wd (h : In w x a) {e : ℕ} (hy : ‖w * (y - x)‖ ≤ e) : In w y (wd a e) := by
  have h2 : ((Ball.wd a e).er : ℝ) = a.er + e := Nat.cast_add _ _
  have h3 : (Ball.wd a e).c = a.c := rfl
  simp only [In, h2, h3]
  calc _ = ‖(w * x - a.c) + w * (y - x)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h hy)

theorem In.sz (h : In w x a) (hw : 0 ≤ w) : w * ‖x‖ ≤ sz a := (h.norm_le hw).trans (le_of_eq (Nat.cast_add _ _).symm)

theorem In.sg (s : Bool) (h : In w x a) : In w ((if s then 1 else -1) * x) (sg s a) := by
  cases s
  · simpa [Ball.sg] using h.neg
  · simpa [Ball.sg] using h

end ops

end LevelCrossing.Ball
