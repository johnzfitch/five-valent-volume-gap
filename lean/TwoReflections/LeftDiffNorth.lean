/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: the difference along the diagonal `0`, by the equation `North`, and all differences
together (`Lev.diff`).
-/
import TwoReflections.LeftDiffEast

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

theorem Lev.diff_north (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) :
    App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * (qf S κ G 0 (z.1, z.2 + 1) - qf S κ G 0 z)) (dd S R α β 0) := by
  have hSC : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hκ' : (κ : ℝ) = (S / 2 : ℝ) + 2 + (dn / 2 : ℝ) + m := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this; linarith
  have hb1 : ((S.choose 2 : ℕ) : ℝ) * 2 = S * (S - 1) := by
    have h1 := Nat.choose_succ_right_eq S 1
    rw [Nat.choose_one_right] at h1
    have e : ((S - 1 : ℕ) : ℝ) = S - 1 := by push_cast [Nat.cast_sub (show 1 ≤ S from hS)]; rfl
    rw [← e]; exact_mod_cast h1
  set σ : ℂ := 1 / S with hσ
  have wz : ∀ p, 0 < p → p ≤ P → ∀ t : ℕ, S.choose 2 = 0 → G p (((t + 1 : ℕ) : ℤ) + 1) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ) - 1) = 0 := fun p hp hp' t h0 =>
    (h.left p hp hp').support _ _ fun hh => by
      have h1 : S = 1 := by
        by_contra h1
        exact (Nat.choose_pos (by omega : 2 ≤ S)).ne' h0
      subst h1
      have := (abs_le.1 hh.2.2.1).2
      push_cast at this
      omega
  have K := step_abs (P := P) (S / 2 : ℝ) (S / 2 - 1 : ℝ) (dn / 2 : ℝ) m κ hκ' (by linarith) (2 + (1 : ℕ) + S / 2) (one_ne_zero' ℝ) hSr.ne' (Bw := ((S.choose 2 : ℕ) : ℝ))
    (by linear_combination hb1) (by ring)
    (e := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + (1 : ℕ)) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ) + 1)) (w := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + 1) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ) - 1))
    (s := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + (1 : ℕ) - 1) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ))) (As := fun z => pr S R 0 * ww α β 0 z)
    (Aw := fun z => pr S R 2 * ww α β 2 z) (fun h0 => ev_late S m dn 0 fun p hp hp' t _ => wz p hp hp' t (by exact_mod_cast h0))
    (ev_late S m dn 0 fun p hp hp' t ht => ?_) ?_ ?_ (h.center (jc := 1) hS σ)
  · have K2 : App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * (qf S κ G 0 (z.1, z.2 + 1 + 1) - qf S κ G 0 (z.1, z.2 + 1))) (dd S R α β 0) := by
      refine K.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · have n1 : (2 * (z.2 : ℝ) + (2 + (1 : ℕ) + S / 2) + 2) / 2 = ni S 0 (z.2 + 1 + 1) := by unfold ni; push_cast; ring
        have n2 : (2 * (z.2 : ℝ) + (2 + (1 : ℕ) + S / 2)) / 2 = ni S 0 (z.2 + 1) := by unfold ni; push_cast; ring
        simp only [qf]
        rw [n1, n2]
        congr 4 <;> push_cast <;> ring
      · have T1 := pr_three hRS hR 1
        have T0 := pr_three hRS hR 0
        have c2 : ((S.choose 2 : ℕ) : ℂ) * 2 = S * (S - 1) := by exact_mod_cast hb1
        have r2 : (1 / (S.choose 2 : ℂ)) * (S - 1) * pr S R 2 = 2 / S * pr S R 2 := by
          rcases (show 1 ≤ S from hS).eq_or_lt with h1 | h1
          · rw [pr_out hRS hR (by omega : S < 2)]; ring
          · have c3 : ((S.choose 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h1).ne'
            congr 1
            field_simp
            linear_combination -c2
        simp only [ww, dd, zz, pm, one_ne_zero, ite_false, Nat.sub_self]
        rw [pm] at T1 T0
        simp only [one_ne_zero, ite_false, Nat.sub_self, ite_true, Nat.cast_one, Nat.cast_zero, zero_add, mul_zero, add_zero, one_add_one_eq_two] at T1 T0 ⊢
        generalize wave (-1) z = w₁, wave 1 z = w₂, xx z = x, α z.1 = a, β z.1 = b, pr S R 2 = q₂, pr S R 1 = q₁, pr S R 0 = q₀ at *
        rw [ofReal_natCast, ofReal_natCast]
        have key : -((S : ℂ) - 1) / 2 * (q₀ * (a * w₁ + b * w₂)) + 1 / 2 * (2 / S * q₂) * (a * w₁ + b * w₂) - 1 / S * (R / S * x * (q₁ * (a * w₁ - b * w₂))) +
            1 / S * (1 / S * ((S * (S - 1 + 1) * q₀ - 1 * R * q₁) * ((S / 2 - x) * (a * w₁) + (S / 2 + x) * (b * w₂)))) = q₀ * (x * (-(a * w₁) + b * w₂)) := by
          field_simp
          linear_combination (S : ℂ) * (a * w₁ + b * w₂) * T1
        push_cast
        linear_combination key + 1 / 2 * (a * w₁ + b * w₂) * r2
    refine app_prev ?_ ?_
    · have R1 := ((app_exp (P := P) (Expand.exp2_lin 4 2) 0).1.mul K2).trans ((app_const ((1 : ℝ) : ℂ)).mul (app_self K2.bdd))
      have w1 : App P (fun z => dd S R α β 0 (z.1, z.2 + 1)) (dd S R α β 0) :=
        (app_const (pr S R 0)).mul ((app_self xx_bdd).mul (((app_const (-1)).mul ((app_self h.ha).mul (wave_next (-1))) |>.congr (Eventually.of_forall fun z => by ring) (Eventually.of_forall fun z => by ring)).add
          (((app_const ((-1) ^ 0)).mul (app_self h.hb)).mul (wave_next 1))))
      have w2 : (fun z => dd S R α β 0 (z.1, z.2 + 1)) =O[lim P] fun _ => (1 : ℝ) := w1.bound
      have R2 : App P (fun z => (((z.2 + 1 : ℕ) : ℝ) + 1 : ℝ) * (qf S κ G 0 (z.1, z.2 + 1 + 1) - qf S κ G 0 (z.1, z.2 + 1)) : ℝ × ℕ → ℂ) (dd S R α β 0) := by
        refine R1.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => by rw [ofReal_one, one_mul])
        have : (2 * (z.2 : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * z.2 + 2 ≠ 0)
        push_cast
        rw [add_zero]
        field_simp
        ring
      refine ⟨(R2.err.sub w1.err).congr_left fun z => by ring, w2⟩
    · exact K2.bdd
  · obtain ⟨E1, E2⟩ := late_eq (R := R) hpar (h.left p hp hp') (i := ((t + 1 : ℕ) : ℤ) + (1 : ℕ)) (k := ((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) (by push_cast; omega) (by push_cast; omega)
    have cl : ((((t + 1 : ℕ) : ℤ) + (1 : ℕ) : ℤ) : ℂ) = (((2 * (t : ℝ) + (2 + (1 : ℕ) + S / 2) - (S / 2 - 1)) / 2 : ℝ) : ℂ) := by push_cast; ring
    have ck : off S + ((((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ) : ℤ) : ℂ) = (((2 * (t : ℝ) + (2 + (1 : ℕ) + S / 2) + (S / 2 - 1)) / 2 : ℝ) : ℂ) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast]
      push_cast [← off_half S]
      ring
    have D : 2 * (off S + ((((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ) : ℤ) : ℂ)) + 1 ≠ 0 := by
      rw [ck]
      have : (0 : ℝ) < 2 * ((2 * (t : ℝ) + (2 + (1 : ℕ) + S / 2) + (S / 2 - 1)) / 2) + 1 := by push_cast; ring_nf; positivity
      exact_mod_cast this.ne'
    have E := north_source D E1 (L := lower' (off S) (S / 2) m (dn / 2) (G p) (((t + 1 : ℕ) : ℤ) + (1 : ℕ)) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ))) rfl
    rw [cl, ck] at E
    unfold East
    have u0 : ((2 * (t : ℂ) + (2 + 1 + S / 2) + (S / 2 + 1))) ≠ 0 := by
      have : (0 : ℝ) < 2 * (t : ℝ) + (2 + 1 + S / 2) + (S / 2 + 1) := by positivity
      have h := ofReal_ne_zero.2 this.ne'
      push_cast at h; exact h
    refine mul_left_cancel₀ hSC ?_
    simp only [xx]
    generalize lower' (off S) (S / 2) m (dn / 2) (G p) (((t + 1 : ℕ) : ℤ) + (1 : ℕ)) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) = L at *
    have hu : (1 / (2 * (t : ℂ) + (2 + 1 + S / 2) + (S / 2 + 1))) * (2 * (t : ℂ) + (2 + 1 + S / 2) + (S / 2 + 1)) = 1 := one_div_mul_cancel u0
    have hs2 : σ * S = 1 := by rw [hσ]; field_simp
    have hs3 : (R / S : ℂ) * S = R := div_mul_cancel₀ _ hSC
    push_cast at E ⊢
    generalize G p ((t : ℤ) + 1 + 1) ((t : ℤ) + 1 + (S : ℤ) / 2) = g₀ at *
    linear_combination E + (2 * ((2 * (t : ℂ) + (2 + 1 + S / 2) + (S / 2 - 1)) / 2) + 1) * ((2 * (t : ℂ) + (2 + 1 + S / 2) + (S / 2 + 1)) * (p * I) * g₀ * hs3 +
      L * (S * σ * hu + hs2))
  · have := ((h.exp 0).next).trans ((app_const (pr S R 0)).mul (ww_app h.ha h.hb 0))
    refine this.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => rfl)
    have n2 : (2 * (z.2 : ℝ) + (2 + (1 : ℕ) + S / 2)) / 2 = ni S 0 (z.2 + 1) := by unfold ni; push_cast; ring
    simp only [qf]
    rw [n2]
    congr 2; push_cast; ring
  · refine (h.exp 2).congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => rfl)
    have n2 : (2 * (z.2 : ℝ) + (2 + (1 : ℕ) + S / 2)) / 2 = ni S 2 z.2 := by unfold ni; push_cast; ring
    simp only [qf]
    rw [n2]
    congr 2 <;> push_cast <;> ring

/-- **The differences along the diagonals.** -/
theorem Lev.diff (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) (j : ℕ) :
    App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * (qf S κ G j (z.1, z.2 + 1) - qf S κ G j z)) (dd S R α β j) := by
  rcases Nat.lt_or_ge S j with hj | hj
  · have z0 : ∀ p, 0 < p → p ≤ P → ∀ t : ℕ, qf S κ G j (p, t) = 0 := fun p hp hp' t => by
      rw [qf, (h.left p hp hp').support _ _ fun hh => ?_, mul_zero]
      have := (abs_le.1 hh.2.2.1).2
      push_cast at this
      omega
    refine (app_const 0).congr (lim_iff.2 ⟨0, fun p hp hp' t _ => by rw [z0 p hp hp', z0 p hp hp']; ring⟩) (Eventually.of_forall fun z => by
      rw [dd, pr_out hRS hR hj, zero_mul])
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact h.diff_north hS hRS hR hpar hκ
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact h.diff_east hS hRS hR hpar hκ hj

end TwoReflections.Left
