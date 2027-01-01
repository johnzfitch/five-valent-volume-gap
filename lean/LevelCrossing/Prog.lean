/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: the program for the two quotients that decide about a singular value, from balls for the
parameters `a`, `D`, `H`. All series are evaluated at `z = ± 1/2`, at the distance `1/2` from `z = -1`, and by Taylor steps on the positive ray.
-/
import LevelCrossing.BallCode

namespace LevelCrossing.Ball

open ThreeSpin.Sh SquareRootGrowth.Cert

noncomputable section

def sub (a b : B) : B := add a (neg b)
def mul (W : Nat) (x y : B) : B := rd (mac zero x y) W
/-- `a b - c d` -/
def det (W : Nat) (a b c d : B) : B := rd (mac (mac zero a b) (neg c) d) W

/-- The quotient `x / y`; the centre is a guess, and the error follows from the rest. -/
def dv (W : Nat) (x y : B) (k : B → Bool) : Bool :=
  fN (Nat.add (Nat.mul (iabs y.re) (iabs y.re)) (Nat.mul (iabs y.im) (iabs y.im))) fun d =>
  fI (idv (imul (iadd (imul x.re y.re) (imul x.im y.im)) (Int.ofNat W)) d) fun qr =>
  fI (idv (imul (iadd (imul x.im y.re) (ineg (imul x.re y.im))) (Int.ofNat W)) d) fun qi =>
  fB (mac (nml W x) ⟨ineg qr, ineg qi, 0⟩ y) fun r =>
  fN (Nat.sub (nrm y) (Nat.mul 2 y.er)) fun l =>
  cond (Nat.ble 1 l) (fB ⟨qr, qi, Nat.succ (Nat.div (Nat.mul 2 (sz r)) l)⟩ k) false

/-- one Taylor step for the data `y₀`, `y₁` with `M` terms -/
def st (W M : Nat) (T Q0 Q1 Q2 y0 y1 : B) (k : B → B → Bool) : Bool :=
  fB (rd y1 4) fun x1 => fB (add y0 x1) fun S =>
  tay W T Q0 Q1 Q2 (fun x1 x2 x3 x4 S S1 => fN (Nat.add (sz x1) (Nat.add (sz x2) (Nat.add (sz x3) (sz x4)))) fun m =>
    fB (wd S (Nat.mul 3 m)) fun y0 => fB (nml 5 (wd S1 (Nat.mul (Nat.add (Nat.mul 3 (Nat.succ M)) 12) m))) fun y1 => k y0 y1) M 0 x1 y0 zero zero S x1

/-- `N` Taylor steps for two solutions, from the point `P / Q` -/
def chain (W M : Nat) (a D H : B) (k : B → B → B → B → Bool) (N : Nat) : Nat → Nat → B → B → B → B → Bool :=
  Nat.rec (fun _ _ u u1 v v1 => k u u1 v v1)
    (fun _ ih P Q u u1 v v1 =>
      fN (Nat.mul Q Q) fun QQ => fN (Nat.mul P P) fun PP => fN (Nat.mul (Nat.add P Q) QQ) fun d =>
      fB (rd (nat W P) (Nat.add P Q)) fun T =>
      fB (rd (nml P (add (add (nat W QQ) (neg (nml (Nat.mul 2 QQ) a))) (neg (add (nml (Nat.mul 2 (Nat.mul P Q)) D) (nml (Nat.mul 2 PP) H))))) d) fun Q0 =>
      fB (neg (rd (nml PP (add (nml Q D) (nml (Nat.mul 2 P) H))) (Nat.mul 2 d))) fun Q1 =>
      fB (neg (rd (nml (Nat.mul PP P) H) (Nat.mul 8 d))) fun Q2 =>
      cond (Nat.ble (Nat.add (Nat.mul 9 (sz Q0)) (Nat.add (Nat.mul 12 (sz Q1)) (Nat.mul 16 (sz Q2)))) (Nat.mul (Nat.mul 36 W) (Nat.mul (Nat.succ M) (Nat.succ (Nat.succ M)))))
        (st W M T Q0 Q1 Q2 u u1 fun u u1 => st W M T Q0 Q1 Q2 v v1 fun v v1 => fN (Nat.mul 5 P) fun P => fN (Nat.mul 4 Q) fun Q => ih P Q u u1 v v1) false) N

/-- the sums of the two series at `z = ± 1/2` with their tails -/
def uvS (W M : Nat) (s : Bool) (a D H : B) (k : B → B → B → B → Bool) : Bool :=
  uv W s a D H (fun u1 u2 u3 v1 v2 v3 S S1 R R1 =>
    fN (Nat.add (Nat.add (sz u1) (Nat.add (sz u2) (sz u3))) (Nat.add (sz v1) (Nat.add (sz v2) (sz v3)))) fun m =>
    fN (Nat.mul (Nat.add (Nat.mul 3 M) 12) m) fun e =>
    fB (wd S (Nat.mul 3 m)) fun S => fB (wd S1 e) fun S1 => fB (wd R (Nat.mul 3 m)) fun R => fB (wd R1 e) fun R1 => k S S1 R R1)
    M 0 (nat W 1) zero zero zero (sg s (neg (nat W 2))) zero (nat W 1) zero zero zero

/-- the sums of a series at `z = -1` with their tails -/
def wlS (W M e : Nat) (A D' H : B) (k : B → B → Bool) : Bool :=
  wl W e A D' H (fun x1 x2 x3 S S1 => fN (Nat.add (sz x1) (Nat.add (sz x2) (sz x3))) fun m =>
    fB (wd S (Nat.mul 3 m)) fun S => fB (wd S1 (Nat.mul (Nat.add (Nat.mul 3 M) 12) m)) fun S1 => k S S1)
    M 0 (nat W 1) zero zero (nat W 1) zero

/-- a ball does not contain zero -/
def nz (b : B) : Bool := Nat.ble 1 (Nat.sub (nrm b) (Nat.mul 2 b.er))

/-- the quotients `R₀` and `R₁` at the corner `z = -1` -/
def corner (W M : Nat) (a D H : B) (k : B → B → Bool) : Bool :=
  uvS W M false a D H fun s s1 t t1 =>
  fB (add (sub a D) H) fun A' => fB (sub D (nml 2 H)) fun D' =>
  wlS W M 0 A' D' H fun e e1 => wlS W M 1 A' D' H fun o o1 =>
  fB (nml 2 e1) fun e1 => fB (add o (nml 2 o1)) fun o1 => fB (neg (nml 2 s1)) fun u1 =>
  fB (add (nat W 2) t) fun x0 => fB (add (sub (nat W 4) (nml 2 t1)) (nml 2 (mul W a s))) fun x1 =>
  fB (det W e o1 e1 o) fun dl => fB (det W s o1 o u1) fun A => fB (det W e u1 e1 s) fun B' =>
  fB (det W x0 o1 o x1) fun C => fB (det W e x1 e1 x0) fun F =>
  cond (and (nz dl) (and (nz A) (nz B'))) (dv W C A fun R0 => dv W F B' fun R1 => k R0 R1) false

/-- the limit of `V / U` at infinity -/
def infty (W M N M' : Nat) (a D H : B) (k : B → Bool) : Bool :=
  uvS W M true a D H fun u u1 r r1 =>
  fB (sub r (nat W 2)) fun v => fB (sub (add (nat W 2) r1) (mul W a u)) fun v1 =>
  fB (det W u v1 v u1) fun w0 =>
  cond (nz w0) (dv W u1 u fun q => cond (Int.rec (fun _ => true) (fun _ => false) (iadd (imul (Int.ofNat 100) (iadd q.re (ineg (Int.ofNat q.er)))) (Int.ofNat (Nat.mul 66 W))))
    (chain W M' a D H (fun u _ v _ => fN (Nat.sub (nrm u) (Nat.mul 2 u.er)) fun l => cond (Nat.ble 1 l)
      (dv W v u fun q => fB (wd q (Nat.succ (Nat.div (Nat.mul 24 (Nat.mul (sz w0) (Nat.mul W W))) (Nat.mul l l)))) k) false) N 1 2 u u1 v v1) false) false

/-- **The two quotients.** -/
def quot (W M N M' : Nat) (a D H : B) (k : B → B → Bool) : Bool :=
  cond (and (Nat.ble (sz a) W) (and (Nat.ble (sz D) W) (Nat.ble (sz H) W)))
    (corner W M a D H fun R0 R1 => infty W M N M' a D H fun L => fB (sub R1 R0) fun x => fB (sub L R0) fun y => dv W x a fun g1 => dv W y a fun g2 => k g1 g2) false

/-- the parameters from `E` and `ρ` -/
def quotE (W M N M' : Nat) (E r : B) (k : B → B → Bool) : Bool :=
  fB (mul W r r) fun r2 => fB (add E (rd (add (nml 6 r) (sub r2 (nat W 1))) 16)) fun a => fB (rd (add (nml 3 r) r2) 4) fun D => fB (rd r2 4) fun H =>
  quot W M N M' a D H k

/-- the ball `b` has at most the distance `e` from the number `(r + i 𝐢) / W` -/
def near (b : B) (r i : Int) (e : Nat) : Bool := Nat.ble (sz (sub b ⟨r, i, 0⟩)) e

end

end LevelCrossing.Ball
