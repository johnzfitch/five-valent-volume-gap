/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": on a packet `N^(-1/2) g(log N) o(d)` the operator `𝒬` gives the packet
`N^(-1/2) (g'' o + g J_x² o)` up to a small relative error.
-/
import ConservedQuantity.MiddleMain

namespace ConservedQuantity.Middle

open VolumeGap Set

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- `x^(-a) h(log x)`. -/
noncomputable def lp (a : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ := ((x ^ (-a) : ℝ) : ℂ) * h (Real.log x)

theorem lp_deriv {a x : ℝ} {h : ℝ → ℂ} {h' : ℂ} (hx : 0 < x) (hh : HasDerivAt h h' (Real.log x)) : HasDerivAt (lp a h) (((x ^ (-(a + 1)) : ℝ) : ℂ) * (h' - a * h (Real.log x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((x ^ (-a) : ℝ) : ℂ)) ((-a * x ^ (-a - 1) : ℝ) : ℂ) x := (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).ofReal_comp
  have h2 : HasDerivAt (fun x => h (Real.log x)) ((x⁻¹ : ℝ) • h') x := hh.scomp x (Real.hasDerivAt_log hx.ne')
  refine (h1.mul h2).congr_deriv ?_
  have e1 : x ^ (-a - 1) = x ^ (-(a + 1)) := by congr 1; ring
  have e2 : x ^ (-a) * x⁻¹ = x ^ (-(a + 1)) := by rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  rw [e1, ← e2, Complex.real_smul]; push_cast; ring

theorem rpow_half {a x N : ℝ} (ha : 0 ≤ a) (hN : 0 < N) (hx : N / 2 ≤ x) : x ^ (-a) ≤ 2 ^ a * N ^ (-a) := by
  have h1 : 0 < x := by linarith
  calc x ^ (-a) ≤ (N / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
    _ = _ := by rw [Real.div_rpow hN.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; field_simp

/-- The operator on a packet. -/
theorem packet_near (S : ℕ) (m n h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ 1 ≤ N₀ ∧ ∀ a₂ a₃ a₄ a₅ : ℕ, IsPat m n h a₂ a₃ a₄ a₅ → ∀ p : gridSite S a₂ a₃ a₄ a₅, N₀ ≤ nu p →
    2 * (S / 2 + 5) * (nu p + 1) ≤ scA a₂ a₃ a₄ a₅ → ∀ (g g₁ g₂ g₃ : ℝ → ℂ) (o : ℤ → ℂ) (G W : ℝ),
      (∀ x, HasDerivAt g (g₁ x) x ∧ HasDerivAt g₁ (g₂ x) x ∧ HasDerivAt g₂ (g₃ x) x ∧ ‖g x‖ ≤ G ∧ ‖g₁ x‖ ≤ G ∧ ‖g₂ x‖ ≤ G ∧ ‖g₃ x‖ ≤ G) → (∀ D, ‖o D‖ ≤ W) →
        ‖act S a₂ a₃ a₄ a₅ (pk (lp (1 / 2) g) o) p - (lp (1 / 2) g₂ (nu p) * o (p.1.1 - p.1.2) + lp (1 / 2) g (nu p) * jx2 S o (p.1.1 - p.1.2))‖ ≤
          K * W * G * err (scA a₂ a₃ a₄ a₅) (nu p) * nu p ^ (-(1 / 2) : ℝ) := by
  obtain ⟨K, N₀, hK, hN₀, hm⟩ := act_near S m n h
  refine ⟨K * 400, max 2 N₀, by positivity, le_trans hN₀ (le_max_right _ _), fun a₂ a₃ a₄ a₅ hp p hN hA g g₁ g₂ g₃ o G W hg ho => ?_⟩
  set N := nu p
  set A := scA a₂ a₃ a₄ a₅ with hAd
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by rw [hAd]; unfold scA; positivity
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0).2.2.2.1
  have hW : 0 ≤ W := (norm_nonneg _).trans (ho 0)
  have hE := err_nonneg hA0 hN0
  let h₁ : ℝ → ℂ := fun x => g₁ x - (1 / 2 : ℝ) * g x
  let h₂ : ℝ → ℂ := fun x => (g₂ x - (1 / 2 : ℝ) * g₁ x) - (1 / 2 + 1 : ℝ) * h₁ x
  let h₃ : ℝ → ℂ := fun x => ((g₃ x - (1 / 2 : ℝ) * g₂ x) - (1 / 2 + 1 : ℝ) * (g₂ x - (1 / 2 : ℝ) * g₁ x)) - (1 / 2 + 1 + 1 : ℝ) * h₂ x
  have d₁ : ∀ x, HasDerivAt h₁ (g₂ x - (1 / 2 : ℝ) * g₁ x) x := fun x => (hg x).2.1.sub ((hg x).1.const_mul _)
  have d₂ : ∀ x, HasDerivAt h₂ ((g₃ x - (1 / 2 : ℝ) * g₂ x) - (1 / 2 + 1 : ℝ) * (g₂ x - (1 / 2 : ℝ) * g₁ x)) x := fun x =>
    ((hg x).2.2.1.sub ((hg x).2.1.const_mul _)).sub ((d₁ x).const_mul _)
  have tri : ∀ {a b : ℂ} {c x y : ℝ}, ‖a‖ ≤ x → ‖b‖ ≤ y → 0 ≤ c → ‖a - (c : ℂ) * b‖ ≤ x + c * y := fun {a b c x y} h1 h2 h3 => by
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]; gcongr
  have b₁ : ∀ x, ‖h₁ x‖ ≤ 2 * G := fun x => (tri (hg x).2.2.2.2.1 (hg x).2.2.2.1 (by norm_num)).trans (by linarith)
  have b₁' : ∀ x, ‖g₂ x - (1 / 2 : ℝ) * g₁ x‖ ≤ 2 * G := fun x => (tri (hg x).2.2.2.2.2.1 (hg x).2.2.2.2.1 (by norm_num)).trans (by linarith)
  have b₂ : ∀ x, ‖h₂ x‖ ≤ 5 * G := fun x => (tri (b₁' x) (b₁ x) (by norm_num)).trans (by linarith)
  have b₂' : ∀ x, ‖(g₃ x - (1 / 2 : ℝ) * g₂ x) - (1 / 2 + 1 : ℝ) * (g₂ x - (1 / 2 : ℝ) * g₁ x)‖ ≤ 5 * G := fun x =>
    (tri ((tri (hg x).2.2.2.2.2.2 (hg x).2.2.2.2.2.1 (by norm_num)).trans (by linarith : _ ≤ 2 * G)) (b₁' x) (by norm_num)).trans (by linarith)
  have b₃ : ∀ x, ‖h₃ x‖ ≤ 20 * G := fun x => (tri (b₂' x) (b₂ x) (by norm_num)).trans (by linarith)
  have bd : ∀ (a c : ℝ) (f : ℝ → ℂ), 0 ≤ a → (∀ x, ‖f x‖ ≤ c * G) → ∀ x, N / 2 ≤ x → ‖lp a f x‖ ≤ 2 ^ a * N ^ (-a) * (c * G) := fun a c f ha hf x hx => by
    have hx0 : 0 < x := by linarith
    unfold lp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have := rpow_half ha hN0 hx
    have := hf (Real.log x)
    gcongr
  have h0 := hm a₂ a₃ a₄ a₅ hp p ((le_max_right _ _).trans hN) hA (lp (1 / 2) g) (lp (1 / 2 + 1) h₁) (lp (1 / 2 + 1 + 1) h₂) (lp (1 / 2 + 1 + 1 + 1) h₃) o
    (2 ^ (1 / 2 : ℝ) * N ^ (-(1 / 2) : ℝ) * (1 * G)) (2 ^ (1 / 2 + 1 : ℝ) * N ^ (-(1 / 2 + 1) : ℝ) * (2 * G))
    (2 ^ (1 / 2 + 1 + 1 + 1 : ℝ) * N ^ (-(1 / 2 + 1 + 1 + 1) : ℝ) * (20 * G)) W (fun x hx => by
      have hx1 : N / 2 ≤ x := by linarith [hx.1]
      have hx0 : 0 < x := by linarith
      exact ⟨lp_deriv hx0 (hg _).1, lp_deriv hx0 (d₁ _), lp_deriv hx0 (d₂ _), bd _ 1 _ (by norm_num) (fun y => by simpa using (hg y).2.2.2.1) x hx1,
        bd _ 2 _ (by norm_num) b₁ x hx1, bd _ 20 _ (by norm_num) b₃ x hx1⟩) ho
  -- powers of `N`
  have hi : 1 / N = N ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have p1 : N ^ (-(1 / 2 + 1) : ℝ) = N ^ (-(1 / 2) : ℝ) * (1 / N) := by
    rw [hi, ← Real.rpow_add hN0]; congr 1; ring
  have p2 : N ^ (-(1 / 2 + 1 + 1) : ℝ) = N ^ (-(1 / 2) : ℝ) * (1 / N) * (1 / N) := by
    rw [hi, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have p3 : N ^ (-(1 / 2 + 1 + 1 + 1) : ℝ) = N ^ (-(1 / 2) : ℝ) * (1 / N) * (1 / N) * (1 / N) := by
    rw [hi, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have e1 : (N : ℂ) ^ 2 * lp (1 / 2 + 1 + 1) h₂ N + 2 * N * lp (1 / 2 + 1) h₁ N + lp (1 / 2) g N / 4 = lp (1 / 2) g₂ N := by
    unfold lp
    rw [p1, p2]
    have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
    simp only [h₂, h₁]
    push_cast; field_simp; ring
  rw [e1] at h0
  refine h0.trans ?_
  have hr : 0 < N ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hN0 _
  have t1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by norm_num)
  have t2 : (2 : ℝ) ^ (1 / 2 + 1 : ℝ) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 + 1 : ℝ) ≤ (2 : ℕ))).trans (by rw [Real.rpow_natCast]; norm_num)
  have t3 : (2 : ℝ) ^ (1 / 2 + 1 + 1 + 1 : ℝ) ≤ 16 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 + 1 + 1 + 1 : ℝ) ≤ (4 : ℕ))).trans (by rw [Real.rpow_natCast]; norm_num)
  have r1 : 1 / N ≤ err A N := by unfold err; have : 0 ≤ N / A := by positivity
                                  have : 0 ≤ N ^ 4 / A ^ 2 := by positivity
                                  linarith
  rw [p1, p3]
  have q3 : N ^ 2 * (2 ^ (1 / 2 + 1 + 1 + 1 : ℝ) * (N ^ (-(1 / 2) : ℝ) * (1 / N) * (1 / N) * (1 / N)) * (20 * G)) = 2 ^ (1 / 2 + 1 + 1 + 1 : ℝ) * (N ^ (-(1 / 2) : ℝ) * (1 / N)) * (20 * G) := by field_simp
  rw [q3]
  calc _ ≤ K * W * (err A N * (2 * N ^ (-(1 / 2) : ℝ) * (1 * G)) + 4 * (N ^ (-(1 / 2) : ℝ) * err A N) * (2 * G) + 16 * (N ^ (-(1 / 2) : ℝ) * err A N) * (20 * G)) := by gcongr
    _ = K * W * G * err A N * N ^ (-(1 / 2) : ℝ) * 330 := by ring
    _ ≤ K * W * G * err A N * N ^ (-(1 / 2) : ℝ) * 400 := by gcongr; norm_num
    _ = _ := by ring

end ConservedQuantity.Middle
