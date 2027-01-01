/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: the step from `J` to `J + 1`.
-/
import TwoReflections.LeftRaiseStep

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

/-- The values of the raised family. -/
theorem Lev.next_exp (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) (j : ℕ) :
    App P (qf (S + 2) (κ + 1) (raiseG S m dn G) j) fun z => pr (S + 2) R j * ww (nextA S α) (nextB S β) j z := by
  have hκ' : (κ : ℝ) = (S / 2 : ℝ) + 2 + m + (dn / 2 : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this; linarith
  set c : ℝ := j + 1 + S / 2 with hc
  set δ : ℝ := j - 1 - S / 2 with hδ
  -- the pair east and south
  obtain ⟨f1, f2⟩ := pair_coef (δ + 2 + 2 * m) (δ + 1) (-δ - dn) (-δ + 1) κ (S / 2) (by rw [hκ']; ring)
  have A := (app_exp (P := P) (Expand.exp2_lin 1 (2 - c)) c).1.mul (pair_app hS hRS hR hpar hκ h j (c := c) f1 f2)
  -- the pair north and west
  obtain ⟨g1, g2⟩ := pair_coef (-δ + 2 + dn) (-δ + 1) (δ - 2 * m) (δ + 1) κ (S / 2) (by rw [hκ']; ring)
  have B : App P (fun z => if j < 2 then 0 else (((2 * (z.2 : ℝ) + c + 1) / (2 * (z.2 : ℝ) + c + (4 - c)) : ℝ) : ℂ) * ((((z.2 + 1 : ℕ) : ℝ) + 1 : ℝ) *
        ((((fun u : ℝ => (u + (-δ + 2 + dn)) / (u + (-δ + 1)) * ((u + 1) / (u + 2)) ^ κ * (1 / 2)) (2 * ((z.2 + 1 : ℕ) : ℝ) + (c - 2)) : ℝ) : ℂ) * qf S κ G (j - 2) (z.1, z.2 + 1 + 1) +
          (((fun u : ℝ => (u + (δ - 2 * m)) / (u + (δ + 1)) * ((u + 1) / (u + 0)) ^ κ * (-1 / 2)) (2 * ((z.2 + 1 : ℕ) : ℝ) + (c - 2)) : ℝ) : ℂ) * qf S κ G (j - 2) (z.1, z.2 + 1))))
      fun z => if j < 2 then 0 else ((1 : ℝ) : ℂ) * (1 / 2 * dd S R α β (j - 2) z + ((-(S / 2 + 1) / 2 : ℝ) : ℂ) * (pr S R (j - 2) * ww α β (j - 2) z)) := by
    by_cases hj : j < 2
    · simp only [hj, if_true]; exact app_const 0
    · simp only [hj, if_false]
      have w1 : App P (fun z => dd S R α β (j - 2) (z.1, z.2 + 1)) (dd S R α β (j - 2)) :=
        (app_const (pr S R (j - 2))).mul ((app_self xx_bdd).mul ((((app_const (-1)).mul ((app_self h.ha).mul (wave_next (-1)))).congr (Eventually.of_forall fun z => by ring)
          (Eventually.of_forall fun z => by ring)).add (((app_const ((-1) ^ (j - 2))).mul (app_self h.hb)).mul (wave_next 1))))
      exact (app_exp (P := P) (Expand.exp2_lin 1 (4 - c)) c).1.mul ((pair_app hS hRS hR hpar hκ h (j - 2) (c := c - 2) g1 g2).next.trans
        (((app_const (1 / 2)).mul w1).add ((app_const _).mul ((app_const (pr S R (j - 2))).mul (ww_app h.ha h.hb (j - 2))))))
  refine (A.sub B).congr (ev_late S m dn j fun p hp hp' t ht => ?_) (Eventually.of_forall fun z => ?_)
  · have h1 := abs_nonneg m
    have h2 := abs_nonneg dn
    have L := h.left p hp hp'
    have e1 : ((S + 2) / 2 : ℕ) = S / 2 + 1 := by omega
    have R1 := raise_late hpar L.support (i := (t : ℤ) + j) (k := (t : ℤ) + ((S + 2) / 2 : ℕ)) (by omega) (by omega)
    have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
    have hSr : (0 : ℝ) ≤ S := S.cast_nonneg
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have big : ((|m| + |dn| + S + j + 4 : ℤ) : ℝ) ≤ t := by exact_mod_cast ht
    set u : ℝ := 2 * t + c with hu
    have cl : (((t : ℤ) + j : ℤ) : ℂ) = (((u + δ) / 2 : ℝ) : ℂ) := by rw [hu, hc, hδ]; push_cast; ring
    have ck : off S + (((t : ℤ) + ((S + 2) / 2 : ℕ) : ℤ) : ℂ) = (((u - δ) / 2 : ℝ) : ℂ) := by
      rw [e1, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, hu, hc, hδ]
      push_cast [← off_half S]
      ring
    have n0 : ni (S + 2) j t = (u + 1) / 2 := by rw [hu, hc]; unfold ni; push_cast; ring
    have n1 : ni S j (t + 1) = (u + 2) / 2 := by rw [hu, hc]; unfold ni; push_cast; ring
    have n2 : ni S j t = (u + 0) / 2 := by rw [hu, hc]; unfold ni; ring
    have u0 : 0 < u := by rw [hu, hc]; positivity
    have d1 : 0 < u + (δ + 1) := by rw [hu, hc, hδ]; push_cast at big; have := abs_nonneg (m : ℝ); have := abs_nonneg (dn : ℝ); linarith
    have d2 : 0 < u + (-δ + 1) := by rw [hu, hc, hδ]; push_cast at big; linarith
    have P2 : ((((u + 1) / 2 : ℝ)) : ℂ) ^ κ = (((((u + 1) / (u + 2)) ^ κ : ℝ)) : ℂ) * (((u + 2) / 2 : ℝ) : ℂ) ^ κ := by
      rw [← ofReal_zpow, ← ofReal_zpow, ← ofReal_mul, ← mul_zpow]; congr 3; field_simp
    have P0 : ((((u + 1) / 2 : ℝ)) : ℂ) ^ κ = (((((u + 1) / (u + 0)) ^ κ : ℝ)) : ℂ) * (((u + 0) / 2 : ℝ) : ℂ) ^ κ := by
      rw [← ofReal_zpow, ← ofReal_zpow, ← ofReal_mul, ← mul_zpow]; congr 3; field_simp
    have nn : ((((u + 1) / 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (u + 1) / 2 ≠ 0)
    have T1 : (((u + 1) / (u + (2 - c)) : ℝ) : ℂ) * (((t : ℝ) + 1 : ℝ) : ℂ) = (((u + 1) / 2 : ℝ) : ℂ) := by
      rw [← ofReal_mul]; congr 1
      have : u + (2 - c) = 2 * ((t : ℝ) + 1) := by rw [hu]; ring
      rw [this]; field_simp
    have T2 : (((u + 1) / (u + (4 - c)) : ℝ) : ℂ) * ((((t + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = (((u + 1) / 2 : ℝ) : ℂ) := by
      rw [← ofReal_mul]; congr 1
      have : u + (4 - c) = 2 * (((t + 1 : ℕ) : ℝ) + 1) := by rw [hu]; push_cast; ring
      rw [this]; field_simp
    have uu : 2 * ((t + 1 : ℕ) : ℝ) + (c - 2) = u := by rw [hu]; push_cast; ring
    -- the coefficients
    have k1 : rE (m : ℂ) (((t : ℤ) + j : ℤ) : ℂ) = (((u + (δ + 2 + 2 * m)) / (u + (δ + 1)) * (1 / 2) : ℝ) : ℂ) := by
      rw [rE, cl]
      have : (((u + (δ + 1) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast d1.ne'
      push_cast at this ⊢
      rw [show (2 * (((u : ℂ) + δ) / 2) + 1) = u + (δ + 1) by ring]
      field_simp; ring
    have k2 : rS (dn / 2 : ℂ) (off S + (((t : ℤ) + ((S + 2) / 2 : ℕ) : ℤ) : ℂ)) = (((u + (-δ - dn)) / (u + (-δ + 1)) * (-1 / 2) : ℝ) : ℂ) := by
      rw [rS, ck]
      have : (((u + (-δ + 1) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast d2.ne'
      push_cast at this ⊢
      rw [show (2 * (((u : ℂ) - δ) / 2) + 1) = u + (-δ + 1) by ring]
      field_simp; ring
    have k3 : rW (m : ℂ) (((t : ℤ) + j : ℤ) : ℂ) = -(((u + (δ - 2 * m)) / (u + (δ + 1)) * (-1 / 2) : ℝ) : ℂ) := by
      rw [rW, cl]
      have : (((u + (δ + 1) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast d1.ne'
      push_cast at this ⊢
      rw [show (2 * (((u : ℂ) + δ) / 2) + 1) = u + (δ + 1) by ring]
      field_simp; ring
    have k4 : rN (dn / 2 : ℂ) (off S + (((t : ℤ) + ((S + 2) / 2 : ℕ) : ℤ) : ℂ)) = -(((u + (-δ + 2 + dn)) / (u + (-δ + 1)) * (1 / 2) : ℝ) : ℂ) := by
      rw [rN, ck]
      have : (((u + (-δ + 1) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast d2.ne'
      push_cast at this ⊢
      rw [show (2 * (((u : ℂ) - δ) / 2) + 1) = u + (-δ + 1) by ring]
      field_simp; ring
    -- the values
    have v1 : qf S κ G j (p, t + 1) = (((u + 2) / 2 : ℝ) : ℂ) ^ κ * G p ((t : ℤ) + j + 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) := by
      simp only [qf]; rw [n1, e1]; congr 2 <;> push_cast <;> ring
    have v2 : qf S κ G j (p, t) = (((u + 0) / 2 : ℝ) : ℂ) ^ κ * G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) - 1) := by
      simp only [qf]; rw [n2, e1]; congr 2; push_cast; ring
    have main : (((u + 1) / 2 : ℝ) : ℂ) ^ (κ + 1) = (((u + 1) / 2 : ℝ) : ℂ) * (((u + 1) / 2 : ℝ) : ℂ) ^ κ := by rw [zpow_add_one₀ nn]; ring
    have split : ∀ x ρ y : ℝ, ((x * ρ * y : ℝ) : ℂ) = ((x * y : ℝ) : ℂ) * (ρ : ℂ) := fun x ρ y => by rw [← ofReal_mul]; congr 1; ring
    have first : (((u + 1) / (u + (2 - c)) : ℝ) : ℂ) * ((((t : ℝ) + 1 : ℝ) : ℂ) * ((((u + (δ + 2 + 2 * m)) / (u + (δ + 1)) * ((u + 1) / (u + 2)) ^ κ * (1 / 2) : ℝ) : ℂ) * qf S κ G j (p, t + 1) +
        (((u + (-δ - dn)) / (u + (-δ + 1)) * ((u + 1) / (u + 0)) ^ κ * (-1 / 2) : ℝ) : ℂ) * qf S κ G j (p, t))) =
        (((u + 1) / 2 : ℝ) : ℂ) * (((u + 1) / 2 : ℝ) : ℂ) ^ κ * ((((u + (δ + 2 + 2 * m)) / (u + (δ + 1)) * (1 / 2) : ℝ) : ℂ) * G p ((t : ℤ) + j + 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) +
          (((u + (-δ - dn)) / (u + (-δ + 1)) * (-1 / 2) : ℝ) : ℂ) * G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) - 1)) := by
      rw [v1, v2, split, split]
      generalize G p ((t : ℤ) + j + 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) = y₁
      generalize G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) - 1) = y₂
      generalize (((u + (δ + 2 + 2 * m)) / (u + (δ + 1)) * (1 / 2) : ℝ) : ℂ) = K₁
      generalize (((u + (-δ - dn)) / (u + (-δ + 1)) * (-1 / 2) : ℝ) : ℂ) = K₂
      linear_combination (K₁ * (((((u + 1) / (u + 2)) ^ κ : ℝ)) : ℂ) * ((((u + 2) / 2 : ℝ) : ℂ) ^ κ * y₁) + K₂ * (((((u + 1) / (u + 0)) ^ κ : ℝ)) : ℂ) * ((((u + 0) / 2 : ℝ) : ℂ) ^ κ * y₂)) * T1 -
        (((u + 1) / 2 : ℝ) : ℂ) * K₁ * y₁ * P2 - (((u + 1) / 2 : ℝ) : ℂ) * K₂ * y₂ * P0
    have second : (if j < 2 then 0 else (((u + 1) / (u + (4 - c)) : ℝ) : ℂ) * ((((t + 1 : ℕ) : ℝ) + 1 : ℝ) *
        ((((2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + (-δ + 2 + dn)) / (2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + (-δ + 1)) * ((2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + 1) / (2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + 2)) ^ κ * (1 / 2) : ℝ) : ℂ) *
            qf S κ G (j - 2) (p, t + 1 + 1) +
          (((2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + (δ - 2 * m)) / (2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + (δ + 1)) * ((2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + 1) / (2 * ((t + 1 : ℕ) : ℝ) + (c - 2) + 0)) ^ κ * (-1 / 2) : ℝ) : ℂ) *
            qf S κ G (j - 2) (p, t + 1))) : ℂ) =
        (((u + 1) / 2 : ℝ) : ℂ) * (((u + 1) / 2 : ℝ) : ℂ) ^ κ * ((((u + (-δ + 2 + dn)) / (u + (-δ + 1)) * (1 / 2) : ℝ) : ℂ) * G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) + 1) +
          (((u + (δ - 2 * m)) / (u + (δ + 1)) * (-1 / 2) : ℝ) : ℂ) * G p ((t : ℤ) + j - 1) ((t : ℤ) + ((S + 2) / 2 : ℕ))) := by
      by_cases hj : j < 2
      · rw [ite_eq_left hj, L.support ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) + 1) fun hh => ?_, L.support ((t : ℤ) + j - 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) fun hh => ?_]
        · ring
        all_goals
          have := (abs_le.1 hh.2.2.1).1
          push_cast [e1] at this
          omega
      · rw [ite_eq_right hj, uu]
        obtain ⟨q, rfl⟩ : ∃ q, j = q + 2 := ⟨j - 2, by omega⟩
        rw [Nat.add_sub_cancel]
        have n3 : ni S q (t + 1 + 1) = (u + 2) / 2 := by rw [hu, hc]; unfold ni; push_cast; ring
        have n4 : ni S q (t + 1) = (u + 0) / 2 := by rw [hu, hc]; unfold ni; push_cast; ring
        have v3 : qf S κ G q (p, t + 1 + 1) = (((u + 2) / 2 : ℝ) : ℂ) ^ κ * G p ((t : ℤ) + (q + 2 : ℕ)) ((t : ℤ) + ((S + 2) / 2 : ℕ) + 1) := by
          simp only [qf]; rw [n3, e1]; congr 2 <;> push_cast <;> ring
        have v4 : qf S κ G q (p, t + 1) = (((u + 0) / 2 : ℝ) : ℂ) ^ κ * G p ((t : ℤ) + (q + 2 : ℕ) - 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) := by
          simp only [qf]; rw [n4, e1]; congr 2 <;> push_cast <;> ring
        rw [v3, v4, split, split]
        generalize G p ((t : ℤ) + (q + 2 : ℕ)) ((t : ℤ) + ((S + 2) / 2 : ℕ) + 1) = y₁
        generalize G p ((t : ℤ) + (q + 2 : ℕ) - 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) = y₂
        generalize (((u + (-δ + 2 + dn)) / (u + (-δ + 1)) * (1 / 2) : ℝ) : ℂ) = K₁
        generalize (((u + (δ - 2 * m)) / (u + (δ + 1)) * (-1 / 2) : ℝ) : ℂ) = K₂
        linear_combination (K₁ * (((((u + 1) / (u + 2)) ^ κ : ℝ)) : ℂ) * ((((u + 2) / 2 : ℝ) : ℂ) ^ κ * y₁) + K₂ * (((((u + 1) / (u + 0)) ^ κ : ℝ)) : ℂ) * ((((u + 0) / 2 : ℝ) : ℂ) ^ κ * y₂)) * T2 -
          (((u + 1) / 2 : ℝ) : ℂ) * K₁ * y₁ * P2 - (((u + 1) / 2 : ℝ) : ℂ) * K₂ * y₂ * P0
    refine (congrArg₂ (· - ·) first second).trans ?_
    have last : qf (S + 2) (κ + 1) (raiseG S m dn G) j (p, t) = (((u + 1) / 2 : ℝ) : ℂ) ^ (κ + 1) *
        (rW (m : ℂ) (((t : ℤ) + j : ℤ) : ℂ) * G p ((t : ℤ) + j - 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) + rE (m : ℂ) (((t : ℤ) + j : ℤ) : ℂ) * G p ((t : ℤ) + j + 1) ((t : ℤ) + ((S + 2) / 2 : ℕ)) +
          rS (dn / 2 : ℂ) (off S + (((t : ℤ) + ((S + 2) / 2 : ℕ) : ℤ) : ℂ)) * G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) - 1) +
          rN (dn / 2 : ℂ) (off S + (((t : ℤ) + ((S + 2) / 2 : ℕ) : ℤ) : ℂ)) * G p ((t : ℤ) + j) ((t : ℤ) + ((S + 2) / 2 : ℕ) + 1)) := by
      simp only [qf, raiseG]
      rw [n0, R1, raise]
    rw [last, k1, k2, k3, k4, main]
    ring
  · rw [pr_step hRS hR j]
    by_cases hj : j < 2
    · simp only [hj, if_true, dd, ww, nextA, nextB, xx]
      push_cast; ring
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 2 := ⟨j - 2, by omega⟩
      simp only [hj, if_false, dd, ww, nextA, nextB, xx, Nat.add_sub_cancel]
      rw [pow_add]
      push_cast; ring

/-- **From `J` to `J + 1`.** -/
theorem Lev.next (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) :
    Lev (S + 2) R m dn (κ + 1) P (raiseG S m dn G) (nextA S α) (nextB S β) where
  left p hp hp' := left_raise_aux hpar (h.left p hp hp')
  ha := by
    have := ((app_const (P := P) (-(1 / 2 : ℂ))).mul ((app_const (S / 2 + 1 : ℂ)).add (app_self xx_bdd))).mul (app_self h.ha)
    exact this.bdd
  hb := by
    have := ((app_const (P := P) (-(1 / 2 : ℂ))).mul ((app_const (S / 2 + 1 : ℂ)).sub (app_self xx_bdd))).mul (app_self h.hb)
    exact this.bdd
  exp := h.next_exp hS hRS hR hpar hκ
  low j hj := by
    have e1 : ((S + 2) / 2 : ℕ) = S / 2 + 1 := by omega
    have ho : off (S + 2) = off S := by rw [off, off, Nat.add_mod_right]
    have cS : (((S + 2 : ℕ) : ℂ) / 2) = S / 2 + 1 := by push_cast; ring
    have E : App P (fun z => ((S + 2 : ℂ) ^ 2 - R ^ 2) * (((S / 2 + 1 : ℂ) ^ 2 - xx z * xx z) * (if j = 0 then 0 else qf S κ G (j - 1) (z.1, z.2 + 1))))
        fun z => ((S + 2 : ℂ) ^ 2 - R ^ 2) * (((S / 2 + 1 : ℂ) ^ 2 - xx z * xx z) * (pm S R j * ww α β (j + 1) z)) := by
      refine (app_const _).mul (((app_const _).sub ((app_self xx_bdd).mul (app_self xx_bdd))).mul ?_)
      by_cases hj0 : j = 0
      · simp only [hj0, if_true, pm, zero_mul]; exact app_const 0
      · simp only [hj0, if_false, pm]
        refine ((h.exp (j - 1)).next.trans ((app_const (pr S R (j - 1))).mul (ww_app h.ha h.hb (j - 1)))).congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun z => ?_)
        obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
        simp only [ww, Nat.add_sub_cancel, pow_succ]; ring
    refine E.congr (ev_late S m dn j fun p hp hp' t ht => ?_) (Eventually.of_forall fun z => ?_)
    · have L := h.left p hp hp'
      have h1 := abs_nonneg m
      have h2 := abs_nonneg dn
      have Lw := low_late hpar L (i := (t : ℤ) + j) (k := (t : ℤ) + ((S + 2) / 2 : ℕ)) (by omega) (by omega)
      simp only [lf, raiseG]
      rw [ho, cS, Lw, add_sub_cancel_right]
      by_cases hj0 : j = 0
      · rw [ite_eq_left hj0, L.support _ _ fun hh => ?_]
        · ring
        · have := (abs_le.1 hh.2.2.1).1
          push_cast [e1] at this
          omega
      · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
        rw [ite_eq_right hj0, Nat.add_sub_cancel]
        have n1 : ni S q (t + 1) = ni (S + 2) (q + 1) t := by unfold ni; push_cast; ring
        have v : qf S κ G q (p, t + 1) = (ni (S + 2) (q + 1) t : ℂ) ^ κ * G p ((t : ℤ) + (q + 1 : ℕ)) ((t : ℤ) + ((S + 2) / 2 : ℕ)) := by
          simp only [qf]; rw [n1, e1]; congr 2 <;> push_cast <;> ring
        rw [v]
        simp only [xx]
        ring
    · rw [zz_step hRS hR j]
      simp only [ww, nextA, nextB, xx]
      push_cast; ring

end TwoReflections.Left
