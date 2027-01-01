/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: the differences of the values along a diagonal, to the order `1 / N`
(`Lev.diff`). They are the derivatives of the two waves.
-/
import TwoReflections.LeftLevel

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

lemma ww_app (ha : (fun z : ℝ × ℕ => α z.1) =O[lim P] fun _ => (1 : ℝ)) (hb : (fun z : ℝ × ℕ => β z.1) =O[lim P] fun _ => (1 : ℝ)) (j : ℕ) :
    App P (fun z => ww α β j (z.1, z.2 + 1)) (ww α β j) :=
  (((app_self ha).mul (wave_next (-1))).add (((app_const ((-1) ^ j)).mul (app_self hb)).mul (wave_next 1)))

/-- The previous `t`. -/
lemma app_prev {F A : ℝ × ℕ → ℂ} (h : App P (fun z => F (z.1, z.2 + 1)) fun z => A (z.1, z.2 + 1)) (hA : A =O[lim P] fun _ => (1 : ℝ)) : App P F A := by
  obtain ⟨K, t₀, hK, H⟩ := h.exists_bound
  refine app_iff_bound ⟨2 * K, t₀ + 1, fun p hp hp' t ht => ?_⟩ hA
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine (H p hp hp' s (by omega)).trans ?_
  have h1 : ((((s + 1 : ℕ) : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ 2 * (((s : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
    have : (0 : ℝ) ≤ s := s.cast_nonneg
    have h2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := Waves.root_le (by norm_num)
    calc (((s + 1 : ℕ) : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ (2 * ((s : ℝ) + 1)) ^ (3 / 4 : ℝ) := by gcongr; push_cast; linarith
      _ = 2 ^ (3 / 4 : ℝ) * ((s : ℝ) + 1) ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A late site. -/
lemma late_grid (S : ℕ) (m dn : ℤ) (j : ℕ) : ∀ᶠ t : ℕ in atTop, |m| + |dn| + S + j + 4 ≤ (t : ℤ) := by
  filter_upwards [eventually_ge_atTop (|m| + |dn| + S + j + 4).toNat] with t ht
  omega

/-- The two eigenvalue equations at all late sites, on the grid or not. -/
lemma late_eq {x : ℂ} {g : Fun} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) {i k : ℤ} (hi : |m| + |dn| + S ≤ i) (hk : |m| + |dn| + S ≤ k) :
    opM (off S) (S / 2) m (dn / 2) g i k = R * x * g i k ∧ opC (off S) (S / 2) m (dn / 2) g i k = ((R / 2) ^ 2 + x ^ 2) * g i k := by
  have h1 := abs_nonneg m
  have h2 := abs_nonneg dn
  by_cases hon : OnGrid S m dn i k
  · exact ⟨h.eqM i k hon, h.eqC i k hon⟩
  · obtain ⟨a, b⟩ := op_off hpar h.support hon (.inr (by omega)) (.inr (by omega)) (by omega)
    rw [a, b, h.support i k hon, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

/-- The value at the centre, with the source. -/
lemma Lev.center (h : Lev S R m dn κ P G α β) {jc : ℕ} (hj : jc ≤ S) (σ : ℂ) : App P (fun z => (((2 * (z.2 : ℝ) + (2 + jc + S / 2) + 1) / 2 : ℝ) : ℂ) ^ κ *
      ((R / S : ℂ) * xx z * G z.1 (((z.2 + 1 : ℕ) : ℤ) + jc) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ)) +
        σ * (((1 / (2 * (z.2 : ℝ) + (2 + jc + S / 2) + (S / 2 + 1)) : ℝ) : ℂ) * lower' (off S) (S / 2) m (dn / 2) (G z.1) (((z.2 + 1 : ℕ) : ℤ) + jc) (((z.2 + 1 : ℕ) : ℤ) + (S / 2 : ℕ)))))
    fun z => (R / S : ℂ) * xx z * (pr S R jc * ww α β jc z) +
      σ * ((1 / 2 : ℂ) * (-2 * zz S R jc * ((S / 2 - xx z) * (α z.1 * wave (-1) z) + (S / 2 + xx z) * ((-1) ^ (jc + 1) * β z.1 * wave 1 z)))) := by
  have A := ((app_const (P := P) (R / S : ℂ)).mul (app_self xx_bdd)).mul (((h.exp jc).next).trans ((app_const (pr S R jc)).mul (ww_app h.ha h.hb jc)))
  have w1 : ∀ e, App P (fun z => wave e (z.1, z.2 + 1)) (wave e) := wave_next
  have E : App P (fun z => -2 * zz S R jc * ((S / 2 - xx (z.1, z.2 + 1)) * (α z.1 * wave (-1) (z.1, z.2 + 1)) + (S / 2 + xx (z.1, z.2 + 1)) * ((-1) ^ (jc + 1) * β z.1 * wave 1 (z.1, z.2 + 1))))
      fun z => -2 * zz S R jc * ((S / 2 - xx z) * (α z.1 * wave (-1) z) + (S / 2 + xx z) * ((-1) ^ (jc + 1) * β z.1 * wave 1 z)) :=
    (app_const (-2 * zz S R jc)).mul ((((app_const (S / 2 : ℂ)).sub (app_self xx_bdd)).mul ((app_self h.ha).mul (w1 (-1)))).add
      (((app_const (S / 2 : ℂ)).add (app_self xx_bdd)).mul (((app_const ((-1) ^ (jc + 1))).mul (app_self h.hb)).mul (w1 1))))
  have B := (((app_const (P := P) (1 / 2 : ℂ)).mul (app_exp (Expand.exp2_lin 1 (S / 2 + 1)) (2 + jc + S / 2)).1).mul (((h.low jc hj).next).trans E))
  refine (A.add ((app_const σ).mul B)).congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => by push_cast; ring)
  have n1 : (2 * (z.2 : ℝ) + (2 + jc + S / 2) + 1) / 2 = ni S jc (z.2 + 1) := by unfold ni; push_cast; ring
  have n0 : (ni S jc (z.2 + 1) : ℂ) ≠ 0 := by exact_mod_cast (ni_pos S jc (z.2 + 1)).ne'
  have n2 : (2 * (z.2 : ℝ) + (2 + jc + S / 2) + 1) = 2 * ni S jc (z.2 + 1) := by rw [← n1]; ring
  simp only [qf, lf]
  rw [n1, n2, show (ni S jc (z.2 + 1) : ℂ) ^ κ = (ni S jc (z.2 + 1) : ℂ) ^ (κ - 1) * (ni S jc (z.2 + 1) : ℂ) by rw [zpow_sub_one₀ n0]; field_simp]
  push_cast
  ring

end TwoReflections.Left
