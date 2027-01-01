/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy estimate for the eigenvectors of `Q` on the invariant space (`energy_poly`). With `V = (J₂ + J₃)²` and
`W = (J₃ + J₄)²` it bounds `⟨V ψ, W V ψ⟩` by the masses `⟨ψ, V ψ⟩` and `‖V ψ‖²`.
-/
import PairingMeasurements.StateCaccB

namespace PairingMeasurements.StateQuad

open Matrix Finset VolumeGap ConservedQuantity Racah

variable {a : Fin 5 → ℕ} {s m : ℝ}

/-- The form of `J₄` with the total spin of the first pair. -/
lemma pair_three (h3 : (a 3 : ℝ) / 2 + 1 ≤ m) (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    ‖(inner ℂ ψ (toEuclideanLin (dot (spinOn a 3) (spinOn a 1 + spinOn a 2)) ψ) : ℂ)‖ ≤ m * ∑ k, ‖toEuclideanLin (Ka a k) ψ‖ ^ 2 + 3 * m * ‖ψ‖ ^ 2 := by
  have hm0 : 0 ≤ m := le_trans (by positivity) h3
  rw [act_dot, inner_sum]
  have h : ∀ k, ‖(inner ℂ ψ (toEuclideanLin (spinOn a 3 k) (toEuclideanLin (Ka a k) ψ)) : ℂ)‖ ≤ m * ‖toEuclideanLin (Ka a k) ψ‖ ^ 2 + m * ‖ψ‖ ^ 2 := fun k => by
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) ψ (toEuclideanLin (spinOn a 3 k) (toEuclideanLin (Ka a k) ψ))).trans (mul_le_mul_of_nonneg_left (((bd_spin 3 k).mono h3) _) (norm_nonneg ψ))
    have h2 := mul_nonneg hm0 (sq_nonneg (‖toEuclideanLin (Ka a k) ψ‖ - ‖ψ‖))
    have h4 := mul_nonneg hm0 (sq_nonneg ‖toEuclideanLin (Ka a k) ψ‖)
    have h5 := mul_nonneg hm0 (sq_nonneg ‖ψ‖)
    nlinarith
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => h k).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **The energy of `V ψ`.** -/
theorem energy_poly {s G : ℝ} (hs1 : 1 ≤ s) (hG : 0 ≤ G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (m : ℝ), 1 ≤ m → (a 0 : ℝ) / 2 + 1 ≤ s → (∀ i : Fin 5, i ≠ 0 → (a i : ℝ) / 2 + 1 ≤ m) →
    ‖cas (a 3) - cas (a 2)‖ ≤ G * m → ‖cas (a 0) + cas (a 4) - cas (a 2)‖ ≤ G * m → ‖cas (a 1) - cas (a 2)‖ ≤ G * m → ∀ ψ ∈ invariantSpace a, ∀ q : ℂ, toEuclideanLin (opQ a) ψ = q • ψ →
      ‖2 * (cas (a 1) * cas (a 3) + cas (a 2) * cas (a 4) - cas (a 0) * cas (a 2)) - 4 * q‖ ≤ G * m ^ 2 →
        ∑ b, ‖toEuclideanLin (La a b) (toEuclideanLin (pairCas a 1 2) ψ)‖ ^ 2 ≤ C * (m ^ 2 * (∑ k, ‖toEuclideanLin (Ka a k) ψ‖ ^ 2 + ‖ψ‖ ^ 2) + ‖toEuclideanLin (pairCas a 1 2) ψ‖ ^ 2) := by
  refine ⟨2000 * s ^ 2 * (1 + G) , by positivity, fun a m hm hs hi g1 g2 g3 ψ hψ q hq hκ => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hm0 : 0 ≤ m := by linarith
  set U := toEuclideanLin (pairCas a 1 2) ψ with hU
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ b, ‖toEuclideanLin (La a b) U‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k, ‖toEuclideanLin (Ka a k) ψ‖ ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hKK : pairCas a 1 2 = dot (Ka a) (Ka a) := rfl
  have hUK : U = toEuclideanLin (dot (Ka a) (Ka a)) ψ := rfl
  have kh : ∀ k, (Ka a k)ᴴ = Ka a k := pair_herm (a := a) 1 2
  have b0 : ∀ i : Fin 5, i ≠ 0 → ∀ k, Bd (spinOn a i k) m := fun i h k => (bd_spin i k).mono (hi i h)
  have b00 : ∀ k, Bd (spinOn a 0 k) s := fun k => (bd_spin 0 k).mono hs
  have d0 : ∀ i : Fin 5, i ≠ 0 → ∀ k, Cd (Ka a) (spinOn a i k) m := fun i h k j => (cd_spin (by decide : (1 : Fin 5) ≠ 2) i k j).mono (hi i h)
  have d00 : ∀ k, Cd (Ka a) (spinOn a 0 k) s := fun k j => (cd_spin (by decide : (1 : Fin 5) ≠ 2) 0 k j).mono hs
  -- the products with the common spin
  have f1 : ∀ i : Fin 5, i ≠ 0 → Bd (dot (spinOn a 0) (spinOn a i)) (3 * (s * m)) := fun i h => Bd.dot b00 (b0 i h) hs0
  have f2 : ∀ i : Fin 5, i ≠ 0 → Cd (Ka a) (dot (spinOn a 0) (spinOn a i)) (3 * (s * m + s * m)) := fun i h => Cd.dot d00 (d0 i h) b00 (b0 i h) hs0 hs0
  have t1 : ∀ i : Fin 5, i ≠ 0 → ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a i)) ψ) : ℂ)‖ ≤ 9 * s * m * A + 18 * s * m * ‖ψ‖ ^ 2 := fun i h => by
    have := pair_form kh (by positivity) (f1 i h) (f2 i h) ψ
    refine this.trans (le_of_eq ?_)
    rw [hA]; unfold Ka; ring
  have t2 : ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (dot (spinOn a 0) (spinOn a 4)) ψ)) : ℂ)‖ ≤ 45 * s ^ 2 * m ^ 2 * A + 108 * s ^ 2 * m ^ 2 * ‖ψ‖ ^ 2 := by
    rw [← Form.act_mul]
    have := pair_form kh (by positivity) ((f1 2 (by decide)).mul (f1 4 (by decide)) (by positivity)) ((f2 2 (by decide)).mul (f2 4 (by decide)) (f1 2 (by decide)) (f1 4 (by decide)) (by positivity) (by positivity)) ψ
    refine this.trans (le_of_eq ?_)
    rw [hA]; unfold Ka; ring
  have t3 : ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 3) (spinOn a 1 - spinOn a 2)) ψ) : ℂ)‖ ≤ 18 * m ^ 2 * A + 36 * m ^ 2 * ‖ψ‖ ^ 2 := by
    have := pair_form kh (by positivity) (Bd.dot (b0 3 (by decide)) (fun k => (b0 1 (by decide) k).sub (b0 2 (by decide) k)) hm0)
      (Cd.dot (d0 3 (by decide)) (fun k => (d0 1 (by decide) k).sub (d0 2 (by decide) k)) (b0 3 (by decide)) (fun k => (b0 1 (by decide) k).sub (b0 2 (by decide) k)) hm0 hm0) ψ
    refine this.trans (le_of_eq ?_)
    rw [hA]; unfold Ka; ring
  have t4 := pair_three (hi 3 (by decide)) ψ
  rw [← hA] at t4
  have t5 : inner ℂ U ψ = ((A : ℝ) : ℂ) := by
    rw [hUK, hA, ← form_dot kh, Form.inner_act, show (dot (Ka a) (Ka a))ᴴ = dot (Ka a) (Ka a) from (pairCas_isHermitian a 1 2).eq]
  have t6 := r_term hs U
  have t7 := p_term hs (hi 2 (by decide)) (hi 3 (by decide)) U ψ
  rw [← hE] at t6 t7
  rw [← hA] at t7
  -- the identity
  have h1 := quad_state hψ hq
  rw [← hU] at h1
  have h2 := comm_form ψ
  rw [← hU] at h2
  have h3 : (inner ℂ U (toEuclideanLin (pairCas a 2 3) U) : ℂ).re = E := by
    have := form_dot (pair_herm (a := a) 2 3) U
    rw [hE]
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have h4 := congrArg (fun v => (inner ℂ U v : ℂ).re) h1
  simp only [inner_add_right, inner_sub_right, inner_smul_right, t5, Complex.add_re, Complex.sub_re] at h4
  rw [inner_add_right] at t6 t7
  have re : ∀ {c z : ℂ} {g B : ℝ}, ‖c‖ ≤ g → ‖z‖ ≤ B → |(c * z).re| ≤ g * B := fun {c z g B} hc hz => by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_mul hc hz (norm_nonneg _) ((norm_nonneg _).trans hc)
  have tw : ∀ {c : ℂ} {g : ℝ}, ‖c‖ ≤ g → ‖2 * c‖ ≤ 2 * g := fun {c g} hc => by rw [norm_mul, Complex.norm_ofNat]; linarith
  have r1 := abs_le.1 (re hκ (show ‖((A : ℝ) : ℂ)‖ ≤ A by rw [Complex.norm_real, Real.norm_of_nonneg hA0]))
  have r2 := abs_le.1 (re (tw g1) (t1 1 (by decide)))
  have r3 := abs_le.1 (re (tw g2) (t1 2 (by decide)))
  have r4 := abs_le.1 (re (tw g3) (t1 3 (by decide)))
  have r5 := abs_le.1 (re (show ‖(4 : ℂ)‖ ≤ 4 by rw [Complex.norm_ofNat]) t2)
  have r6 := abs_le.1 (re (show ‖(2 : ℂ)‖ ≤ 2 by rw [Complex.norm_ofNat]) (le_refl ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) U) + inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 3)) U) : ℂ)‖))
  have r7 := abs_le.1 (re (show ‖(2 : ℂ)‖ ≤ 2 by rw [Complex.norm_ofNat]) (le_refl ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 1)) (toEuclideanLin (pairCas a 2 3) ψ)) +
    inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (pairCas a 2 3) ψ)) : ℂ)‖))
  have r8 := abs_le.1 (re (tw g3) t4)
  have r9 := abs_le.1 (re (show ‖(2 : ℂ)‖ ≤ 2 by rw [Complex.norm_ofNat]) t3)
  rw [Complex.sub_re] at h2
  rw [← hE]
  have k1 : 3 / 2 * E ≤ G * m ^ 2 * A + 2 * (G * m) * (9 * s * m * A + 18 * s * m * ‖ψ‖ ^ 2) * 3 + 4 * (45 * s ^ 2 * m ^ 2 * A + 108 * s ^ 2 * m ^ 2 * ‖ψ‖ ^ 2) + 12 * s ^ 2 * ‖U‖ ^ 2 +
      (288 * s ^ 2 * m ^ 2 * A + 864 * s ^ 2 * m ^ 2 * ‖ψ‖ ^ 2 + 9 * s ^ 2 * ‖U‖ ^ 2 + 9 * m ^ 2 * ‖ψ‖ ^ 2) + 2 * (G * m) * (m * A + 3 * m * ‖ψ‖ ^ 2) + 2 * (18 * m ^ 2 * A + 36 * m ^ 2 * ‖ψ‖ ^ 2) := by
    linear_combination r1.2 + r2.2 + r3.2 + r4.2 + r5.2 + r6.1 + r7.1 + r8.1 + r9.2 + t6 + t7 + h4 - h2 - 2 * h3
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 t1 t2 t3 t4 t5 t6 t7 h1 h2 h3 h4 f1 f2 d0 d00 b0 b00
  refine le_trans ?_ (show (1000 * s ^ 2 * (1 + G) * (m ^ 2 * (A + ‖ψ‖ ^ 2) + ‖U‖ ^ 2)) * 2 ≤ _ from le_of_eq (by rw [hA]; ring))
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs3 : 1 ≤ s ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, n = ‖ψ‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ‖U‖ ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  rw [← hn, ← hu] at k1 ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = m ^ 2 * A := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = m ^ 2 * n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have k2 : 3 / 2 * E ≤ (57 * G * s ^ 2 + 504 * s ^ 2) * x + (114 * G * s ^ 2 + 1377 * s ^ 2) * y + 21 * s ^ 2 * u := by
    refine k1.trans ?_
    have p1 : (3 * G + 54 * G * s + 468 * s ^ 2 + 36) * x ≤ (57 * G * s ^ 2 + 504 * s ^ 2) * x := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hs2 hG, mul_le_mul_of_nonneg_left hs3 hG]) hx0
    have p2 : (6 * G + 108 * G * s + 1296 * s ^ 2 + 81) * y ≤ (114 * G * s ^ 2 + 1377 * s ^ 2) * y := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hs2 hG, mul_le_mul_of_nonneg_left hs3 hG]) hy0
    rw [hx] at p1; rw [hy] at p2; rw [hx, hy]
    linarith
  have g0 := mul_nonneg hG (sq_nonneg s)
  have z1 := mul_nonneg g0 hx0; have z2 := mul_nonneg g0 hy0; have z3 := mul_nonneg g0 hu0
  have z4 := mul_nonneg (sq_nonneg s) hx0; have z5 := mul_nonneg (sq_nonneg s) hy0; have z6 := mul_nonneg (sq_nonneg s) hu0
  rw [mul_add (m ^ 2), ← hx, ← hy]
  linarith

end PairingMeasurements.StateQuad
