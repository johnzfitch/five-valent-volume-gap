/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: the differences along the diagonals `j ≥ 1`, by the equation `East`.
-/
import TwoReflections.LeftDiff

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

/-- The expected derivative on the diagonal `j`. -/
noncomputable def dd (S R : ℕ) (α β : ℝ → ℂ) (j : ℕ) (z : ℝ × ℕ) : ℂ := pr S R j * (xx z * (-(α z.1 * wave (-1) z) + (-1) ^ j * β z.1 * wave 1 z))

lemma off_half (S : ℕ) : off S + ((S / 2 : ℕ) : ℂ) = S / 2 := by
  have := congrArg (fun r : ℝ => (r : ℂ)) (half_cast S)
  push_cast at this
  rw [off]; push_cast; linear_combination this

/-- For `0 < p ≤ P` and late `t`. -/
lemma ev_late {q : ℝ × ℕ → Prop} (S : ℕ) (m dn : ℤ) (j : ℕ) (h : ∀ p, 0 < p → p ≤ P → ∀ t : ℕ, |m| + |dn| + S + j + 4 ≤ (t : ℤ) → q (p, t)) : ∀ᶠ z in lim P, q z := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (late_grid S m dn j)
  exact lim_iff.2 ⟨t₀, fun p hp hp' t ht => h p hp hp' t (ht₀ t ht)⟩

theorem Lev.diff_east (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) {jc : ℕ}
    (hj : jc + 1 ≤ S) : App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * (qf S κ G (jc + 1) (z.1, z.2 + 1) - qf S κ G (jc + 1) z)) (dd S R α β (jc + 1)) := by
  have hSC : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  have hjR : ((jc : ℝ) + 1) ≤ S := by exact_mod_cast hj
  have hq : (S : ℂ) - jc ≠ 0 := by
    have : (S : ℝ) - jc ≠ 0 := by linarith
    exact_mod_cast this
  have hκ' : (κ : ℝ) = (S / 2 : ℝ) + 2 + m + (dn / 2 : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this; linarith
  have hb1 := cho_two hj
  have hb2 : ((S.choose (jc + 1) : ℕ) : ℝ) * (jc + 1) = S.choose jc * (S - jc) := by
    have := Nat.choose_succ_right_eq S jc
    have e : ((S - jc : ℕ) : ℝ) = S - jc := by push_cast [Nat.cast_sub (by omega : jc ≤ S)]; rfl
    rw [← e]; exact_mod_cast this
  have pe : ((S.choose (jc + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have pc : ((S.choose jc : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : jc ≤ S)).ne'
  set σ : ℂ := -1 / (S * (S - jc)) with hσ
  have wz : ∀ p, 0 < p → p ≤ P → ∀ t : ℕ, jc = 0 → G p (((t + 1 : ℕ) : ℤ) + jc - 1) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) = 0 := fun p hp hp' t h0 =>
    (h.left p hp hp').support _ _ fun hh => by
      have := (abs_le.1 hh.2.2.1).1
      push_cast at this
      omega
  have K := step_abs (P := P) (S / 2 : ℝ) ((jc : ℝ) - S / 2) m (dn / 2 : ℝ) κ hκ' (by ring_nf; positivity) (2 + jc + S / 2) pe pc (Bw := (cho S jc : ℝ))
    (by linear_combination hb1) (by linear_combination -hb2)
    (e := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + jc + 1) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ))) (w := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + jc - 1) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ)))
    (s := fun z => G z.1 (((z.2 + 1 : ℕ) : ℤ) + jc) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ) - 1)) (As := fun z => pr S R (jc + 1) * ww α β (jc + 1) z)
    (Aw := fun z => pm S R jc * ww α β (jc + 1) z) (fun h0 => ev_late S m dn jc fun p hp hp' t _ => wz p hp hp' t (by
      by_contra h1
      rw [cho, ite_eq_right h1] at h0
      exact (Nat.choose_pos (by omega : jc - 1 ≤ S)).ne' (by exact_mod_cast h0)))
    (ev_late S m dn jc fun p hp hp' t ht => ?_) ?_ ?_ (h.center (by omega : jc ≤ S) σ)
  · refine K.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have n1 : (2 * (z.2 : ℝ) + (2 + jc + S / 2) + 2) / 2 = ni S (jc + 1) (z.2 + 1) := by unfold ni; push_cast; ring
      have n2 : (2 * (z.2 : ℝ) + (2 + jc + S / 2)) / 2 = ni S (jc + 1) z.2 := by unfold ni; push_cast; ring
      simp only [qf]
      rw [n1, n2]
      congr 4 <;> push_cast <;> ring_nf
    · -- the identity
      have T := pr_three hRS hR jc
      have c1 : ((S.choose (jc + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pe
      have c2 : ((S.choose jc : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pc
      have j1 : (jc : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero jc
      have cb1 : ((S : ℂ) - jc) * (S - jc + 1) * (cho S jc : ℂ) = jc * (jc + 1) * S.choose (jc + 1) := by exact_mod_cast hb1
      have cb2 : ((S.choose (jc + 1) : ℕ) : ℂ) * (jc + 1) = S.choose jc * (S - jc) := by exact_mod_cast hb2
      have r1 : ((S.choose (jc + 1) : ℕ) : ℂ) * (1 / (S.choose jc : ℂ)) = (S - jc) / (jc + 1) := by
        rw [mul_one_div, div_eq_div_iff c2 j1]; linear_combination cb2
      have r2 : ((S.choose (jc + 1) : ℕ) : ℂ) * (1 / (cho S jc : ℂ)) * jc * pm S R jc = (S - jc) * (S - jc + 1) / (jc + 1) * pm S R jc := by
        rcases Nat.eq_zero_or_pos jc with h0 | h0
        · rw [pm, ite_eq_left h0]; ring
        · have c3 : (cho S jc : ℂ) ≠ 0 := by
            rw [cho, ite_eq_right h0.ne']; exact_mod_cast (Nat.choose_pos (by omega : jc - 1 ≤ S)).ne'
          congr 1
          rw [mul_one_div, div_mul_eq_mul_div, div_eq_div_iff c3 j1]
          linear_combination -cb1
      have r3 : ((S.choose (jc + 1) : ℕ) : ℂ) * (1 / (S.choose (jc + 1) : ℂ)) = 1 := mul_one_div_cancel c1
      have r4 : ((S : ℂ) - jc) / (jc + 1) * σ = -1 / (S * (jc + 1)) := by rw [hσ]; field_simp
      simp only [ww, dd]
      generalize hzz : zz S R jc = z₀
      rw [zz] at hzz
      generalize wave (-1) z = w₁, wave 1 z = w₂, xx z = x, α z.1 = a, β z.1 = b, pr S R (jc + 1) = q₁, pr S R jc = q₀, pm S R jc = q₂ at *
      rw [ofReal_natCast, ofReal_natCast, ofReal_natCast]
      have key : -(jc : ℂ) / 2 * q₁ * (a * w₁ + (-1) ^ (jc + 1) * b * w₂) + 1 / 2 * ((S - jc) * (S - jc + 1) / (jc + 1) * q₂) * (a * w₁ + (-1) ^ (jc + 1) * b * w₂) -
          (S - jc) / (jc + 1) * (R / S * x * (q₀ * (a * w₁ + (-1) ^ jc * b * w₂))) +
          -1 / (S * (jc + 1)) * (z₀ * ((S / 2 - x) * (a * w₁) + (S / 2 + x) * ((-1) ^ (jc + 1) * b * w₂))) = q₁ * (x * (-(a * w₁) + (-1) ^ (jc + 1) * b * w₂)) := by
        rw [← hzz, pow_succ]
        generalize (-1 : ℂ) ^ jc = ε
        field_simp
        linear_combination (2 * x * (a * w₁ + ε * b * w₂) - jc * (a * w₁ - ε * b * w₂)) * S * T
      push_cast
      linear_combination key - (jc : ℂ) / 2 * q₁ * (a * w₁ + (-1) ^ (jc + 1) * b * w₂) * r3 + 1 / 2 * (a * w₁ + (-1) ^ (jc + 1) * b * w₂) * r2 -
        ((R / S * x * (q₀ * (a * w₁ + (-1) ^ jc * b * w₂))) + σ * (1 / 2 * (-2 * z₀ * ((S / 2 - x) * (a * w₁) + (S / 2 + x) * ((-1) ^ (jc + 1) * b * w₂))))) * r1 +
        z₀ * ((S / 2 - x) * (a * w₁) + (S / 2 + x) * ((-1) ^ (jc + 1) * b * w₂)) * r4
  · obtain ⟨E1, E2⟩ := late_eq (R := R) hpar (h.left p hp hp') (i := ((t + 1 : ℕ) : ℤ) + jc) (k := ((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) (by push_cast; omega) (by push_cast; omega)
    have cl : ((((t + 1 : ℕ) : ℤ) + jc : ℤ) : ℂ) = (((2 * (t : ℝ) + (2 + jc + S / 2) + ((jc : ℝ) - S / 2)) / 2 : ℝ) : ℂ) := by push_cast; ring
    have ck : off S + ((((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ) : ℤ) : ℂ) = (((2 * (t : ℝ) + (2 + jc + S / 2) - ((jc : ℝ) - S / 2)) / 2 : ℝ) : ℂ) := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast]
      push_cast [← off_half S]
      ring
    have D : 2 * (off S + ((((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ) : ℤ) : ℂ)) + 1 ≠ 0 := by
      rw [ck]
      have : (0 : ℝ) < 2 * ((2 * (t : ℝ) + (2 + jc + S / 2) - ((jc : ℝ) - S / 2)) / 2) + 1 := by ring_nf; positivity
      exact_mod_cast this.ne'
    have E := east_source D E1 (L := lower' (off S) (S / 2) m (dn / 2) (G p) (((t + 1 : ℕ) : ℤ) + jc) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ))) rfl
    rw [cl, ck] at E
    unfold East
    have u0 : ((2 * (t : ℂ) + (2 + jc + S / 2) + (S / 2 + 1))) ≠ 0 := by
      have : (0 : ℝ) < 2 * (t : ℝ) + (2 + jc + S / 2) + (S / 2 + 1) := by positivity
      have h := ofReal_ne_zero.2 this.ne'
      push_cast at h; exact h
    refine mul_left_cancel₀ hSC ?_
    simp only [xx]
    generalize lower' (off S) (S / 2) m (dn / 2) (G p) (((t + 1 : ℕ) : ℤ) + jc) (((t + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) = L at *
    have hu : (1 / (2 * (t : ℂ) + (2 + jc + S / 2) + (S / 2 + 1))) * (2 * (t : ℂ) + (2 + jc + S / 2) + (S / 2 + 1)) = 1 := one_div_mul_cancel u0
    have hs2 : σ * (S * (S - jc)) = -1 := by rw [hσ]; field_simp
    have hs3 : (R / S : ℂ) * S = R := div_mul_cancel₀ _ hSC
    push_cast at E ⊢
    generalize G p ((t : ℤ) + 1 + jc) ((t : ℤ) + 1 + (S : ℤ) / 2) = g₀ at *
    linear_combination E + (2 * ((2 * (t : ℂ) + (2 + jc + S / 2) + (jc - S / 2)) / 2) + 1) * ((S - jc) * (2 * (t : ℂ) + (2 + jc + S / 2) + (S / 2 + 1)) * (p * I) * g₀ * hs3 +
      L * (S * (S - jc) * σ * hu + hs2))
  · refine (h.exp (jc + 1)).congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => rfl)
    have n2 : (2 * (z.2 : ℝ) + (2 + jc + S / 2)) / 2 = ni S (jc + 1) z.2 := by unfold ni; push_cast; ring
    simp only [qf]
    rw [n2]
    congr 2 <;> push_cast <;> ring
  · rcases Nat.eq_zero_or_pos jc with h0 | h0
    · refine (app_const 0).congr (ev_late S m dn jc fun p hp hp' t _ => by simp only; rw [wz p hp hp' t h0, mul_zero]) (Eventually.of_forall fun z => by
        simp only [pm]; rw [ite_eq_left h0, zero_mul])
    · obtain ⟨i, rfl⟩ : ∃ i, jc = i + 1 := ⟨jc - 1, by omega⟩
      have := ((h.exp i).next).trans ((app_const (pr S R i)).mul (ww_app h.ha h.hb i))
      refine this.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · have n2 : (2 * (z.2 : ℝ) + (2 + ((i + 1 : ℕ) : ℝ) + S / 2)) / 2 = ni S i (z.2 + 1) := by unfold ni; push_cast; ring
        simp only [qf]
        rw [n2]
        congr 2; push_cast; ring
      · simp only [pm, ww]
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ, pow_succ]; ring

end TwoReflections.Left
