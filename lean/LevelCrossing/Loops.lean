/-
The loops of `LevelCrossing/BallCode.lean` enclose the terms and the partial sums of the series of `LevelCrossing/Series.lean`.
-/
import LevelCrossing.Ball
import LevelCrossing.Bounds

namespace LevelCrossing.Ser

open PhaseRule.Connection Complex Ball SquareRootGrowth.Cert

/-- the partial sum up to the index `n` -/
noncomputable def ps (b : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range (n + 1), b i * z ^ i
/-- the partial sum with the factor `i` -/
noncomputable def ps1 (b : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range (n + 1), i * (b i * z ^ i)

theorem ps_succ (b : ℕ → ℂ) (z : ℂ) (n : ℕ) : ps b z (n + 1) = ps b z n + b (n + 1) * z ^ (n + 1) := Finset.sum_range_succ _ _
theorem ps1_succ (b : ℕ → ℂ) (z : ℂ) (n : ℕ) : ps1 b z (n + 1) = ps1 b z n + (n + 1 : ℕ) * (b (n + 1) * z ^ (n + 1)) := Finset.sum_range_succ _ _

variable {W : ℕ}

/-! ### One turn of the loops -/

/-- the new term of the Taylor loop -/
noncomputable def tayNew (W : ℕ) (T Q0 Q1 Q2 : B) (n : ℕ) (x1 x2 x3 x4 : B) : B :=
  neg (rd (mac (mac (mac (mac zero (nml (4 * (n + 1)) (add (nat W (2 * n + 4)) (nml (2 * n + 1) T))) x1) (add (nml (n * (2 * n + 3)) T) Q0) x2) Q1 x3)
    Q2 x4) (32 * W * ((n + 1) * (n + 2))))

theorem tay_succ (T Q0 Q1 Q2 : B) (k : B → B → B → B → B → B → Bool) (f n : ℕ) (x1 x2 x3 x4 S S1 : B) :
    tay W T Q0 Q1 Q2 k (f + 1) n x1 x2 x3 x4 S S1 = tay W T Q0 Q1 Q2 k f (n + 1) (tayNew W T Q0 Q1 Q2 n x1 x2 x3 x4) x1 x2 x3
      (add S (tayNew W T Q0 Q1 Q2 n x1 x2 x3 x4)) (add S1 (nml (n + 2) (tayNew W T Q0 Q1 Q2 n x1 x2 x3 x4))) := by
  unfold tay
  simp only [fB_eq, ThreeSpin.Sh.fN_eq]
  rfl

/-- the new terms of the loop at `z = 0` -/
noncomputable def uNew (W : ℕ) (s : Bool) (a D H : B) (n : ℕ) (u1 u2 u3 : B) : B :=
  rd (mac (mac (mac zero (sg s (add (nml 4 a) (neg (nat W (2 * ((n + 1) * (2 * n + 1))))))) u1) (nml 2 D) u2) (sg s H) u3) (8 * W * ((n + 1) * (n + 2)))
noncomputable def vNew (W : ℕ) (s : Bool) (a D H : B) (n : ℕ) (u0 u1 v1 v2 v3 : B) : B :=
  rd (mac (mac (mac (mac zero (sg s (add (nml 4 a) (neg (nat W (2 * ((n + 1) * (2 * n + 1))))))) v1) (nml 2 D) v2) (sg s H) v3) a
    (add (nml (8 * (2 * n + 3)) u0) (nml (4 * (2 * n) + 6) (sg s u1)))) (8 * W * ((n + 1) * (n + 2)))

theorem uv_succ (s : Bool) (a D H : B) (k : B → B → B → B → B → B → B → B → B → B → Bool) (f n : ℕ) (u1 u2 u3 v1 v2 v3 S S1 R R1 : B) :
    uv W s a D H k (f + 1) n u1 u2 u3 v1 v2 v3 S S1 R R1 = uv W s a D H k f (n + 1) (uNew W s a D H n u1 u2 u3) u1 u2
      (vNew W s a D H n (uNew W s a D H n u1 u2 u3) u1 v1 v2 v3) v1 v2 (add S (uNew W s a D H n u1 u2 u3))
      (add S1 (nml (n + 1) (uNew W s a D H n u1 u2 u3))) (add R (vNew W s a D H n (uNew W s a D H n u1 u2 u3) u1 v1 v2 v3))
      (add R1 (nml (n + 1) (vNew W s a D H n (uNew W s a D H n u1 u2 u3) u1 v1 v2 v3))) := by
  unfold uv
  simp only [fB_eq, ThreeSpin.Sh.fN_eq]
  rfl

/-- the new term of the loop at `z = -1` -/
noncomputable def wNew (W e : ℕ) (A D' H : B) (n : ℕ) (x1 x2 x3 : B) : B :=
  rd (mac (mac (mac zero (add (nat W (4 * ((n + 1) * (2 * n + (2 * e + 1))))) (neg (nml 8 A))) x1) (neg (nml 4 D')) x2) (neg (nml 2 H)) x3)
    (8 * W * ((n + 1) * (2 * n + (2 * e + 1))))

theorem wl_succ (e : ℕ) (A D' H : B) (k : B → B → B → B → B → Bool) (f n : ℕ) (x1 x2 x3 S S1 : B) :
    wl W e A D' H k (f + 1) n x1 x2 x3 S S1 = wl W e A D' H k f (n + 1) (wNew W e A D' H n x1 x2 x3) x1 x2
      (add S (wNew W e A D' H n x1 x2 x3)) (add S1 (nml (n + 1) (wNew W e A D' H n x1 x2 x3))) := by
  unfold wl
  simp only [fB_eq, ThreeSpin.Sh.fN_eq]
  rfl

/-! ### The invariants -/

/-- the state of the Taylor loop -/
structure TayInv (W : ℕ) (b : ℕ → ℂ) (n : ℕ) (x1 x2 x3 x4 S S1 : B) : Prop where
  h1 : In W (b (n + 1) * (1 / 4) ^ (n + 1)) x1
  h2 : In W (b n * (1 / 4) ^ n) x2
  h3 : In W (sh 0 b n * (1 / 4) ^ n * 4) x3
  h4 : In W (sh 0 (sh 0 b) n * (1 / 4) ^ n * 16) x4
  hS : In W (ps b (1 / 4) (n + 1)) S
  hS1 : In W (ps1 b (1 / 4) (n + 1)) S1

theorem tay_step (hW : 0 < W) {t q0 q1 q2 y0 y1 : ℂ} {T Q0 Q1 Q2 : B} (hT : In W t T) (h0 : In W (2 * q0) Q0) (h1 : In W (q1 / 2) Q1)
    (h2 : In W (q2 / 8) Q2) (k : B → B → B → B → B → B → Bool) (fuel : ℕ) : ∀ (n : ℕ) (x1 x2 x3 x4 S S1 : B),
      TayInv W (tc t q0 q1 q2 y0 y1) n x1 x2 x3 x4 S S1 → tay W T Q0 Q1 Q2 k fuel n x1 x2 x3 x4 S S1 = true →
        ∃ x1 x2 x3 x4 S S1, TayInv W (tc t q0 q1 q2 y0 y1) (n + fuel) x1 x2 x3 x4 S S1 ∧ k x1 x2 x3 x4 S S1 = true := by
  induction fuel with
  | zero => exact fun n x1 x2 x3 x4 S S1 h hk => ⟨_, _, _, _, _, _, h, hk⟩
  | succ f ih =>
    intro n x1 x2 x3 x4 S S1 h hk
    set b := tc t q0 q1 q2 y0 y1 with hb
    rw [tay_succ] at hk
    have c1 := (((in_nat W (2 * n + 4)).add (hT.nml (2 * n + 1))).nml (4 * (n + 1)))
    have c2 := (hT.nml (n * (2 * n + 3))).add h0
    have s := (((in_zero.mac c1 h.h1).mac c2 h.h2).mac h1 h.h3).mac h2 h.h4
    have hx := (In.rd' (d := 32 * W * ((n + 1) * (n + 2))) (x := -(b (n + 2) * (1 / 4) ^ (n + 2))) (by positivity) s (by
      push_cast
      have hr := tc_rec t q0 q1 q2 y0 y1 n
      rw [← hb] at hr
      linear_combination (2 * (1 / 4) ^ n * W : ℂ) * hr)).neg
    rw [neg_neg] at hx
    have hr' := ih (n + 1) _ _ _ _ _ _ ⟨hx, h.h1, ?_, ?_, ?_, ?_⟩ hk
    · rwa [Nat.succ_add_eq_add_succ] at hr'
    · convert h.h2 using 1; simp only [sh]; ring
    · convert h.h3 using 1; simp only [sh]; ring
    · rw [ps_succ]; exact h.hS.add hx
    · rw [ps1_succ]; exact h.hS1.add (hx.nml (n + 2))

/-- the state of the loop at `z = 0` -/
structure UvInv (W : ℕ) (u v : ℕ → ℂ) (z : ℂ) (n : ℕ) (u1 u2 u3 v1 v2 v3 S S1 R R1 : B) : Prop where
  h1 : In W (u n * z ^ n) u1
  h2 : In W (sh 0 u n * z ^ n / z) u2
  h3 : In W (sh 0 (sh 0 u) n * z ^ n / z ^ 2) u3
  k1 : In W (v n * z ^ n) v1
  k2 : In W (sh (-1) v n * z ^ n / z) v2
  k3 : In W (sh 0 (sh (-1) v) n * z ^ n / z ^ 2) v3
  hS : In W (ps u z n) S
  hS1 : In W (ps1 u z n) S1
  hR : In W (ps v z n) R
  hR1 : In W (ps1 v z n) R1

theorem uv_loop (hW : 0 < W) {a D H z : ℂ} {A D' H' : B} (s : Bool) (hz : z = (if s then 1 else -1) / 2) (hA : In W a A) (hD : In W D D') (hH : In W H H')
    (k : B → B → B → B → B → B → B → B → B → B → Bool) (fuel : ℕ) : ∀ (n : ℕ) (u1 u2 u3 v1 v2 v3 S S1 R R1 : B),
      UvInv W (uc a D H) (vc a D H) z n u1 u2 u3 v1 v2 v3 S S1 R R1 → uv W s A D' H' k fuel n u1 u2 u3 v1 v2 v3 S S1 R R1 = true →
        ∃ u1 u2 u3 v1 v2 v3 S S1 R R1, UvInv W (uc a D H) (vc a D H) z (n + fuel) u1 u2 u3 v1 v2 v3 S S1 R R1 ∧
          k u1 u2 u3 v1 v2 v3 S S1 R R1 = true := by
  induction fuel with
  | zero => exact fun n u1 u2 u3 v1 v2 v3 S S1 R R1 h hk => ⟨_, _, _, _, _, _, _, _, _, _, h, hk⟩
  | succ f ih =>
    intro n u1 u2 u3 v1 v2 v3 S S1 R R1 h hk
    rw [uv_succ] at hk
    have hs : (if s then (1 : ℂ) else -1) = 2 * z := by rw [hz]; ring
    have hz2 : z ^ 2 = 1 / 4 := by rw [hz]; cases s <;> norm_num
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz2
    have c1 := ((hA.nml 4).add (in_nat W (2 * ((n + 1) * (2 * n + 1)))).neg).sg s
    have c2 := hD.nml 2
    have c3 := hH.sg s
    rw [hs] at c1 c3
    have hr := uc_rec a D H n
    have hr2 := vc_rec a D H n
    have hu := In.rd' (d := 8 * W * ((n + 1) * (n + 2))) (x := uc a D H (n + 1) * z ^ (n + 1)) (by positivity)
      (((in_zero.mac c1 h.h1).mac c2 h.h2).mac c3 h.h3) (by
        push_cast
        have e2 : ∀ y : ℂ, 2 * D * (y * z ^ n / z) = 8 * D * y * (z ^ n * z) := fun y => by
          field_simp; linear_combination -8 * y * D * hz2
        have e3 : ∀ y : ℂ, 2 * z * H * (y * z ^ n / z ^ 2) = 8 * H * y * (z ^ n * z) := fun y => by
          rw [hz2]; ring
        rw [e2, e3]
        linear_combination (-8 * (z ^ n * z) * W : ℂ) * hr)
    have r := (hu.nml (8 * (2 * n + 3))).add ((h.h1.sg s).nml (4 * (2 * n) + 6))
    rw [hs] at r
    have hv := In.rd' (d := 8 * W * ((n + 1) * (n + 2))) (x := vc a D H (n + 1) * z ^ (n + 1)) (by positivity)
      ((((in_zero.mac c1 h.k1).mac c2 h.k2).mac c3 h.k3).mac hA r) (by
        push_cast
        have e2 : ∀ y : ℂ, 2 * D * (y * z ^ n / z) = 8 * D * y * (z ^ n * z) := fun y => by
          field_simp; linear_combination -8 * y * D * hz2
        have e3 : ∀ y : ℂ, 2 * z * H * (y * z ^ n / z ^ 2) = 8 * H * y * (z ^ n * z) := fun y => by
          rw [hz2]; ring
        rw [e2, e3]
        linear_combination (-8 * (z ^ n * z) * W : ℂ) * hr2)
    have hr' := ih (n + 1) _ _ _ _ _ _ _ _ _ _ ⟨hu, ?_, ?_, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩ hk
    · rwa [Nat.succ_add_eq_add_succ] at hr'
    · convert h.h1 using 1; simp only [sh]; field_simp; ring
    · convert h.h2 using 1; simp only [sh]; field_simp; ring
    · convert h.k1 using 1; simp only [sh]; field_simp; ring
    · convert h.k2 using 1; simp only [sh]; field_simp; ring
    · rw [ps_succ]; exact h.hS.add hu
    · rw [ps1_succ]; exact h.hS1.add (hu.nml (n + 1))
    · rw [ps_succ]; exact h.hR.add hv
    · rw [ps1_succ]; exact h.hR1.add (hv.nml (n + 1))

/-- the state of the loop at `z = -1` -/
structure WlInv (W : ℕ) (b : ℕ → ℂ) (n : ℕ) (x1 x2 x3 S S1 : B) : Prop where
  h1 : In W (b n * (1 / 2) ^ n) x1
  h2 : In W (sh 0 b n * (1 / 2) ^ n * 2) x2
  h3 : In W (sh 0 (sh 0 b) n * (1 / 2) ^ n * 4) x3
  hS : In W (ps b (1 / 2) n) S
  hS1 : In W (ps1 b (1 / 2) n) S1

theorem wl_loop (hW : 0 < W) {a D H : ℂ} {A D' H' : B} {e : ℕ} (he : e = 0 ∨ e = 1) (hA : In W (a - D + H) A) (hD : In W (D - 2 * H) D') (hH : In W H H')
    (k : B → B → B → B → B → Bool) (fuel : ℕ) : ∀ (n : ℕ) (x1 x2 x3 S S1 : B),
      WlInv W (wc e a D H) n x1 x2 x3 S S1 → wl W e A D' H' k fuel n x1 x2 x3 S S1 = true →
        ∃ x1 x2 x3 S S1, WlInv W (wc e a D H) (n + fuel) x1 x2 x3 S S1 ∧ k x1 x2 x3 S S1 = true := by
  induction fuel with
  | zero => exact fun n x1 x2 x3 S S1 h hk => ⟨_, _, _, _, _, h, hk⟩
  | succ f ih =>
    intro n x1 x2 x3 S S1 h hk
    rw [wl_succ] at hk
    have c1 := (in_nat W (4 * ((n + 1) * (2 * n + (2 * e + 1))))).add (hA.nml 8).neg
    have c2 := (hD.nml 4).neg
    have c3 := (hH.nml 2).neg
    have hr := wc_rec a D H (show (e : ℂ) = 0 ∨ (e : ℂ) = 1 by exact_mod_cast he) n
    have hu := In.rd' (d := 8 * W * ((n + 1) * (2 * n + (2 * e + 1)))) (x := wc e a D H (n + 1) * (1 / 2) ^ (n + 1)) (by positivity)
      (((in_zero.mac c1 h.h1).mac c2 h.h2).mac c3 h.h3) (by
        push_cast
        linear_combination (-8 * (1 / 2) ^ n * W : ℂ) * hr)
    have hr' := ih (n + 1) _ _ _ _ _ ⟨hu, ?_, ?_, ?_, ?_⟩ hk
    · rwa [Nat.succ_add_eq_add_succ] at hr'
    · convert h.h1 using 1; simp only [sh]; ring
    · convert h.h2 using 1; simp only [sh]; ring
    · rw [ps_succ]; exact h.hS.add hu
    · rw [ps1_succ]; exact h.hS1.add (hu.nml (n + 1))

end LevelCrossing.Ser
