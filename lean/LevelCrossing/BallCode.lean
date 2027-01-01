/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: the program that encloses the solutions of the ordinary equation. A complex number `x` is
given by integers `r`, `i` and an error `e` with `‖W x - (r + i 𝐢)‖ ≤ e`, where `W` is a power of two. The intermediate sums have the scale `W²` and
are exact. Every result is evaluated before it is used, so that the kernel does the arithmetic with literals.
-/
import SquareRootGrowth.CertCode

namespace LevelCrossing.Ball

open ThreeSpin.Sh SquareRootGrowth.Cert

/-- A ball: real part, imaginary part, error, in units of the scale. -/
structure B where
  re : Int
  im : Int
  er : Nat

noncomputable section

/-- evaluate a ball -/
def fB {α : Type} (b : B) (k : B → α) : α := fI b.re fun r => fI b.im fun i => fN b.er fun e => k ⟨r, i, e⟩

/-- the absolute value -/
def iabs (a : Int) : Nat := Int.rec (fun n => n) (fun n => Nat.succ n) a
/-- a bound for the norm of the centre -/
def nrm (b : B) : Nat := Nat.add (iabs b.re) (iabs b.im)
/-- the quotient, rounded towards zero -/
def idv (a : Int) (d : Nat) : Int := Int.rec (fun n => pos (Nat.div n d)) (fun n => isub 0 (Nat.div (Nat.succ n) d)) a

/-- `a + c x`, with the scale `W²` for `a` -/
def mac (a c x : B) : B where
  re := iadd a.re (iadd (imul c.re x.re) (ineg (imul c.im x.im)))
  im := iadd a.im (iadd (imul c.re x.im) (imul c.im x.re))
  er := Nat.add a.er (Nat.add (Nat.mul (nrm c) x.er) (Nat.mul c.er (Nat.add (nrm x) x.er)))
/-- `a / d`, rounded -/
def rd (a : B) (d : Nat) : B := ⟨idv a.re d, idv a.im d, Nat.add (Nat.div a.er d) 3⟩
def add (a b : B) : B := ⟨iadd a.re b.re, iadd a.im b.im, Nat.add a.er b.er⟩
def neg (a : B) : B := ⟨ineg a.re, ineg a.im, a.er⟩
/-- `n a` for a natural number `n` -/
def nml (n : Nat) (a : B) : B := ⟨imul (Int.ofNat n) a.re, imul (Int.ofNat n) a.im, Nat.mul n a.er⟩
/-- the exact integer `n` with the scale `W` -/
def nat (W n : Nat) : B := ⟨Int.ofNat (Nat.mul n W), Int.ofNat 0, 0⟩
def zero : B := ⟨Int.ofNat 0, Int.ofNat 0, 0⟩

/-- The sums `S = ∑ b_n h^n` and `S₁ = ∑ n b_n h^n` of the Taylor series with `h = 1/4`. `x₁, …, x₄` are the last terms, `x₁` with the index `n + 1`. -/
def tay {α : Type} (W : Nat) (T Q0 Q1 Q2 : B) (k : B → B → B → B → B → B → α) (fuel : Nat) : Nat → B → B → B → B → B → B → α :=
  Nat.rec (fun _ x1 x2 x3 x4 S S1 => k x1 x2 x3 x4 S S1)
    (fun _ ih n x1 x2 x3 x4 S S1 =>
      fN (Nat.mul 2 n) fun m => fN (Nat.succ n) fun n1 =>
      fB (nml (Nat.mul 4 n1) (add (nat W (Nat.add m 4)) (nml (Nat.succ m) T))) fun c1 =>
      fB (add (nml (Nat.mul n (Nat.add m 3)) T) Q0) fun c2 =>
      fB (mac zero c1 x1) fun s => fB (mac s c2 x2) fun s => fB (mac s Q1 x3) fun s => fB (mac s Q2 x4) fun s =>
      fB (neg (rd s (Nat.mul (Nat.mul 32 W) (Nat.mul n1 (Nat.succ n1))))) fun x0 =>
      fB (add S x0) fun S => fB (add S1 (nml (Nat.succ n1) x0)) fun S1 => ih n1 x0 x1 x2 x3 S S1) fuel

/-- the sign `±` -/
def sg (s : Bool) (a : B) : B := cond s a (neg a)

/-- The two series at `z = 0`, evaluated at `z = ± 1/2` (`s = true` is `+`), and their sums `∑ x_n z^n`, `∑ n x_n z^n`. -/
def uv {α : Type} (W : Nat) (s : Bool) (a D H : B) (k : B → B → B → B → B → B → B → B → B → B → α) (fuel : Nat) :
    Nat → B → B → B → B → B → B → B → B → B → B → α :=
  Nat.rec (fun _ u1 u2 u3 v1 v2 v3 S S1 R R1 => k u1 u2 u3 v1 v2 v3 S S1 R R1)
    (fun _ ih n u1 u2 u3 v1 v2 v3 S S1 R R1 =>
      fN (Nat.mul 2 n) fun m => fN (Nat.succ n) fun n1 => fN (Nat.mul n1 (Nat.succ n1)) fun d =>
      fB (sg s (add (nml 4 a) (neg (nat W (Nat.mul 2 (Nat.mul n1 (Nat.succ m))))))) fun c1 =>
      fB (nml 2 D) fun c2 => fB (sg s H) fun c3 =>
      fB (rd (mac (mac (mac zero c1 u1) c2 u2) c3 u3) (Nat.mul (Nat.mul 8 W) d)) fun u0 =>
      fB (add (nml (Nat.mul 8 (Nat.add m 3)) u0) (nml (Nat.add (Nat.mul 4 m) 6) (sg s u1))) fun r =>
      fB (rd (mac (mac (mac (mac zero c1 v1) c2 v2) c3 v3) a r) (Nat.mul (Nat.mul 8 W) d)) fun v0 =>
      fB (add S u0) fun S => fB (add S1 (nml n1 u0)) fun S1 => fB (add R v0) fun R => fB (add R1 (nml n1 v0)) fun R1 =>
      ih n1 u0 u1 u2 v0 v1 v2 S S1 R R1) fuel

/-- The series at `z = -1` with the exponent `e / 2` at the distance `1/2`; `A = a - D + H`, `D' = D - 2H`. -/
def wl {α : Type} (W e : Nat) (A D' H : B) (k : B → B → B → B → B → α) (fuel : Nat) : Nat → B → B → B → B → B → α :=
  Nat.rec (fun _ x1 x2 x3 S S1 => k x1 x2 x3 S S1)
    (fun _ ih n x1 x2 x3 S S1 =>
      fN (Nat.succ n) fun n1 => fN (Nat.mul n1 (Nat.add (Nat.mul 2 n) (Nat.succ (Nat.mul 2 e)))) fun d =>
      fB (add (nat W (Nat.mul 4 d)) (neg (nml 8 A))) fun c1 => fB (neg (nml 4 D')) fun c2 => fB (neg (nml 2 H)) fun c3 =>
      fB (rd (mac (mac (mac zero c1 x1) c2 x2) c3 x3) (Nat.mul (Nat.mul 8 W) d)) fun x0 =>
      fB (add S x0) fun S => fB (add S1 (nml n1 x0)) fun S1 => ih n1 x0 x1 x2 S S1) fuel

/-- a bound for the number in a ball -/
def sz (b : B) : Nat := Nat.add (nrm b) b.er
/-- a larger error -/
def wd (b : B) (e : Nat) : B := ⟨b.re, b.im, Nat.add b.er e⟩

end

end LevelCrossing.Ball
