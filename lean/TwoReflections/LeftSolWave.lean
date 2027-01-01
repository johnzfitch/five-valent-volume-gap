/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the expansion of all solutions in two waves, uniform for `|p| ≤ P`, `p = 0` included.
-/
import TwoReflections.LeftSolExpand

namespace TwoReflections.Left

open Waves Finset Complex

variable {S : ℕ} {m dn κ : ℤ}

/-- **The expansion for `J = r`.** `v` and `v'` are the coefficients of the two waves; the error is relative to the size of the values at one fixed `t₀`. -/
theorem sol_expand (hS : 0 < S) (hκ : 2 * κ = S + 4 + 2 * m + dn) (P : ℝ) : ∃ (K : ℝ) (t₀ : ℕ), 0 ≤ K ∧ ∀ (p : ℝ) (g : Fun), |p| ≤ P →
    Sol S m dn (p * I) g → ∃ v v' : ℂ, ∀ t, t₀ ≤ t → ∀ j ≤ S,
      ‖qv S κ g t j - (v * (nu S t : ℂ) ^ (-(p * I)) + (-1) ^ j * v' * (nu S t : ℂ) ^ (p * I))‖ ≤ K * sz S κ g t₀ / ((nu S t) ^ (3 / 4 : ℝ)) := by
  by_cases hP : 0 ≤ P
  swap
  · exact ⟨0, 0, le_rfl, fun p g hp => absurd ((abs_nonneg p).trans hp) hP⟩
  obtain ⟨C, t₀, hC, H⟩ := steps (m := m) (dn := dn) (κ := κ) hS hκ P
  set K1 := 4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P with hK1
  set K2 := 4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P * (1 + 2 * S + 2 * P + 3 * C) + P * (2 * S + K1 + P) with hK2
  set K3 := 2 * S * (4 * C * (3 + 2 * S + 2 * P + 3 * C)) with hK3
  have k1 : 0 ≤ K1 := by positivity
  have k2 : 0 ≤ K2 := by positivity
  have k3 : 0 ≤ K3 := by positivity
  set t₁ := max t₀ S with ht₁
  obtain ⟨K, hK, W⟩ := two_waves (2 * S + K1 + K2 + K3) P (nu S t₁) (nu_pos S t₁) (by positivity)
  refine ⟨3 * K, t₁, by positivity, fun p g hp hg => ?_⟩
  have hx : ‖(p : ℂ) * I‖ ≤ P := by simpa using hp
  have hA : ∀ τ : ℕ, At S κ C (t₁ + τ) (p * I) g := fun τ => by
    obtain ⟨h1, h2⟩ := H (t₁ + τ) ((le_max_left _ _).trans (Nat.le_add_right _ _)) (p * I) g hx hg
    exact ⟨h1, h2⟩
  have key : ∀ τ : ℕ, ‖qv S κ g (t₁ + τ + 1) 0 - qv S κ g (t₁ + τ) 0 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 1‖ +
      ‖qv S κ g (t₁ + τ + 1) 1 - qv S κ g (t₁ + τ) 1 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 0‖ ≤
      (2 * S + K1 + K2 + K3) / (nu S t₁ + τ) * dsum S κ g (t₁ + τ) + (2 * S + K1 + K2 + K3) / (nu S t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) := fun τ => by
    have h1 := (hA τ).zero hS hC hx
    have h2 := (hA τ).one hS hC hx
    rw [← hK1] at h1 h2
    rw [← hK2] at h2
    rw [← nu_succ]
    have n0 : 0 < nu S (t₁ + τ) := by linarith [nu_pos S (t₁ + τ)]
    have s0 := sz_nonneg (S := S) (κ := κ) (g := g) (t₁ + τ)
    have d0 := dsum_nonneg (S := S) (κ := κ) (g := g) (t₁ + τ)
    have a1 : 2 * S / nu S (t₁ + τ) * dsum S κ g (t₁ + τ) ≤ (2 * S + K1 + K2 + K3) / nu S (t₁ + τ) * dsum S κ g (t₁ + τ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) n0.le) d0
    have a2 : (K1 + K2) / nu S (t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) ≤ (2 * S + K1 + K2 + K3) / nu S (t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) := by
      have : (0 : ℝ) ≤ S := S.cast_nonneg
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) s0
    have e : (K1 + K2) / nu S (t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) = K1 / nu S (t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) + K2 / nu S (t₁ + τ) ^ 2 * sz S κ g (t₁ + τ) := by ring
    linarith
  obtain ⟨L, L', hL⟩ := W p (fun τ => zv S κ g (t₁ + τ)) (fun τ => wv S κ g (t₁ + τ)) (fun τ => dsum S κ g (t₁ + τ)) hp (fun τ => dsum_nonneg _)
    (fun τ => by
      refine le_trans ?_ (key τ)
      rw [← nu_succ]
      have e : zv S κ g (t₁ + (τ + 1)) - (1 - p * I / (nu S (t₁ + τ) : ℂ)) * zv S κ g (t₁ + τ) =
        (qv S κ g (t₁ + τ + 1) 0 - qv S κ g (t₁ + τ) 0 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 1) +
          (qv S κ g (t₁ + τ + 1) 1 - qv S κ g (t₁ + τ) 1 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 0) := by
        rw [zv, zv, ← add_assoc]; ring
      rw [e]
      exact norm_add_le _ _)
    (fun τ => by
      refine le_trans ?_ (key τ)
      rw [← nu_succ]
      have e : wv S κ g (t₁ + (τ + 1)) - (1 + p * I / (nu S (t₁ + τ) : ℂ)) * wv S κ g (t₁ + τ) =
        (qv S κ g (t₁ + τ + 1) 0 - qv S κ g (t₁ + τ) 0 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 1) -
          (qv S κ g (t₁ + τ + 1) 1 - qv S κ g (t₁ + τ) 1 + p * I / (nu S (t₁ + τ) : ℂ) * qv S κ g (t₁ + τ) 0) := by
        rw [wv, wv, ← add_assoc]; ring
      rw [e]
      exact norm_sub_le _ _)
    (fun τ => by
      refine ((hA τ).diff hS hC hx (by omega)).trans ?_
      rw [← hK3, ← nu_succ]
      have s0 := sz_nonneg (S := S) (κ := κ) (g := g) (t₁ + τ)
      have hS0 : (0 : ℝ) ≤ S := S.cast_nonneg
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) s0))
  refine ⟨L / 2, L' / 2, fun t ht j hj => ?_⟩
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨h1, h2, h3, -⟩ := hL τ
  rw [← nu_succ] at h1 h2 h3
  have e0 : size (fun τ => zv S κ g (t₁ + τ)) (fun τ => wv S κ g (t₁ + τ)) (fun τ => dsum S κ g (t₁ + τ)) 0 = sz S κ g t₁ := by simp only [size, sz, add_zero]
  rw [e0] at h1 h2 h3
  have h4 := (qv_near' (κ := κ) (g := g) (t₁ + τ) j hj).trans h3
  have hj2 : ((-1 : ℂ)) ^ j = (-1) ^ (j % 2) := by rw [neg_one_pow_eq_pow_mod_two]
  have e : qv S κ g (t₁ + τ) j - (L / 2 * (nu S (t₁ + τ) : ℂ) ^ (-(p * I)) + (-1) ^ j * (L' / 2) * (nu S (t₁ + τ) : ℂ) ^ (p * I)) =
      (qv S κ g (t₁ + τ) j - qv S κ g (t₁ + τ) (j % 2)) + (1 / 2 : ℂ) * (zv S κ g (t₁ + τ) - L * (nu S (t₁ + τ) : ℂ) ^ (-(p * I))) +
        (-1) ^ j * (1 / 2) * (wv S κ g (t₁ + τ) - L' * (nu S (t₁ + τ) : ℂ) ^ (p * I)) := by
    rw [hj2]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> unfold zv wv <;> ring
  rw [e]
  refine norm_add₃_le.trans ?_
  have n1 : ‖(-1 : ℂ) ^ j * (1 / 2)‖ = 1 / 2 := by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow]; norm_num
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul ((-1 : ℂ) ^ j * (1 / 2)), n1, n2]
  have e3 : 3 * K * sz S κ g t₁ / ((nu S (t₁ + τ)) ^ (3 / 4 : ℝ)) = 3 * (K * sz S κ g t₁ / ((nu S (t₁ + τ)) ^ (3 / 4 : ℝ))) := by ring
  rw [e3]
  have := (norm_nonneg _).trans h1
  linarith

end TwoReflections.Left
