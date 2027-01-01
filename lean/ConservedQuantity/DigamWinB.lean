/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 8: the local equation of a sector for a test vector in a window of the first pair spin, with explicit powers
(`sector_win`).
-/
import ConservedQuantity.DigamWin

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave PairingMeasurements.State PairingMeasurements.StateSite SectorRow

variable {a : Fin 5 → ℕ} {y : ℕ} {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {e : ℕ → SpinIndex a → ℂ}

/-- The support of a test vector in the window. -/
lemma supp_win {al A M u : ℝ} (hal : 0 ≤ al) (hD : D.al = al) (hP : Pair a y 1 2 2 3 D D' P P' e) {φ : EuclideanSpace ℂ (SpinIndex a)} (hw : op a 1 2 (win (u ^ 4 / A) (A * M / u ^ 4)) φ = φ)
    {i : ℕ} (hi : i < D.n) (h0 : star (co e φ i) ≠ 0) : u ^ 4 / (A * (1 + al)) ≤ 1 + (i : ℝ) ∧ 1 + (i : ℝ) ≤ A * M / u ^ 4 := by
  have h2 : win (u ^ 4 / A) (A * M / u ^ 4) (D.ell i) ≠ 0 := fun h3 => h0 (by
    rw [← hw, co_op hP.frame _ _ hi, h3]; simp)
  obtain ⟨h3, h4⟩ := win_supp h2
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have h5 : D.ell i = al + i := by unfold Dat.ell; rw [hD]
  rw [h5] at h3 h4
  refine ⟨?_, by linarith⟩
  rw [← div_div, div_le_iff₀ (by linarith)]
  refine h3.trans ?_
  nlinarith

/-- The part of a test vector at the low end of the second basis. -/
lemma low_win {al be Δ A B M u : ℝ} (hbe : |be| ≤ al) (hsum : be + Δ = al) (hA : 1 ≤ A) (hB : B = 1 + al) (hP : Pair a y 1 2 2 3 D D' P P' e) (hD : Par al be Δ D) (hM : M ^ 2 ≤ (a 1 + 1 : ℝ) * (a 3 + 1)) (hu : 2 ≤ u) (huM : u ^ 4 ≤ M)
    {φ : EuclideanSpace ℂ (SpinIndex a)} (hφ : φ ∈ invariantSpace a) (hφ1 : ‖φ‖ ≤ 1) (hw : op a 1 2 (win (u ^ 4 / A) (A * M / u ^ 4)) φ = φ) :
    ∑ κ ∈ range D.n, ‖tv D P (fun i => star (co e φ i)) κ‖ ^ 2 / (1 + (κ : ℝ)) ≤ ((4 * A + 2 * B) / u) ^ 2 := by
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  have hB1 : 1 ≤ B := by linarith
  have hu0 : 0 < u := by linarith
  have pw : ∀ k : ℕ, 1 / u ^ (k + 1) ≤ 1 / u := fun k => one_div_le_one_div_of_le hu0 (by rw [pow_succ]; exact le_mul_of_one_le_left hu0.le (one_le_pow₀ (by linarith)))
  have h2 := low_part hP hM hA (by linarith) huM hφ hφ1 hw
  have h3 : ∑ κ ∈ range D.n, ‖tv D P (co e φ) κ‖ ^ 2 ≤ 1 := by
    have h4 := om_isometry hP.two.sys (co e φ)
    have h5 : ∑ i ∈ range D.n, ‖co e φ i‖ ^ 2 ≤ 1 := by
      have h6 := (nr_co hP.frame hφ).trans hφ1
      unfold nr at h6
      have := (Real.sqrt_le_left zero_le_one).1 h6
      linarith
    exact h4.le.trans h5
  have h4 : ∀ κ ∈ range D.n, ‖tv D P (fun i => star (co e φ i)) κ‖ ^ 2 / (1 + (κ : ℝ)) ≤
      ‖((if 1 + D.kay κ ≤ u ^ 2 then 1 else 0 : ℝ) : ℂ) * tv D P (co e φ) κ‖ ^ 2 + 2 * B / u ^ 2 * ‖tv D P (co e φ) κ‖ ^ 2 := fun κ hκ => by
    rw [tv_star, norm_star]
    have hκ0 : (0 : ℝ) ≤ κ := κ.cast_nonneg
    have hX := sq_nonneg ‖tv D P (co e φ) κ‖
    by_cases hc : 1 + D.kay κ ≤ u ^ 2
    · rw [ite_eq_left hc, Complex.ofReal_one, one_mul]
      have : ‖tv D P (co e φ) κ‖ ^ 2 / (1 + (κ : ℝ)) ≤ ‖tv D P (co e φ) κ‖ ^ 2 := div_le_self hX (by linarith)
      have : 0 ≤ 2 * B / u ^ 2 * ‖tv D P (co e φ) κ‖ ^ 2 := by positivity
      linarith
    · rw [ite_eq_right hc, Complex.ofReal_zero, zero_mul, norm_zero, zero_pow two_ne_zero, zero_add, div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by linarith) (by positivity), one_mul]
      have h5 : 1 + D.kay κ ≤ 2 * B * (1 + κ) := by
        have h6 := hD.CA
        have h7 := (abs_le.1 hbe).1
        unfold Dat.kay Dat.sig
        rw [hD.al, hD.be, hB]
        nlinarith [mul_nonneg hal hκ0]
      linarith [not_le.1 hc]
  refine (sum_le_sum h4).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h5 : 2 * B / u ^ 2 * ∑ κ ∈ range D.n, ‖tv D P (co e φ) κ‖ ^ 2 ≤ 2 * B / u ^ 2 := mul_le_of_le_one_right (by positivity) h3
  refine (add_le_add h2 h5).trans ?_
  have h6 : (4 * A / u ^ 2) ^ 2 ≤ (4 * A / u) ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [div_eq_mul_one_div, div_eq_mul_one_div (4 * A)]; exact mul_le_mul_of_nonneg_left (pw 1) (by positivity)) 2
  refine (add_le_add_left h6 _).trans ?_
  rw [div_pow, div_pow, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- The size of the error in the window. -/
lemma err_num {A B K M u q n r : ℝ} (hA : 1 ≤ A) (hB1 : 1 ≤ B) (hK : 0 ≤ K) (hM0 : 0 < M) (hu : 2 ≤ u) (hn : 0 < n) (hMn : M ≤ 4 * n) (hq1 : 1 ≤ q) (hρ : r ≤ K / u) :
    K * √((2 / (u ^ 4 / (A * B) / u ^ 2) + 2 * (u ^ 2 * (A * M / u ^ 4) / n)) * q) + r ≤ (K * √(2 * (A * B) + 8 * A) + K) * q / u := by
  have hu0 : 0 < u := by linarith
  have e1 : (2 / (u ^ 4 / (A * B) / u ^ 2) + 2 * (u ^ 2 * (A * M / u ^ 4) / n)) ≤ (2 * (A * B) + 8 * A) / u ^ 2 := by
    have e2 : 2 / (u ^ 4 / (A * B) / u ^ 2) = 2 * (A * B) / u ^ 2 := by field_simp
    have e3 : 2 * (u ^ 2 * (A * M / u ^ 4) / n) = 2 * A * (M / n) / u ^ 2 := by field_simp
    have e4 : M / n ≤ 4 := by rw [div_le_iff₀ hn]; exact hMn
    rw [e2, e3, add_div]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ (by positivity)) _
    nlinarith
  have e5 : √((2 / (u ^ 4 / (A * B) / u ^ 2) + 2 * (u ^ 2 * (A * M / u ^ 4) / n)) * q) ≤ √(2 * (A * B) + 8 * A) * q / u := by
    have e6 : (2 / (u ^ 4 / (A * B) / u ^ 2) + 2 * (u ^ 2 * (A * M / u ^ 4) / n)) * q ≤ (2 * (A * B) + 8 * A) * (q / u) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right e1 (by linarith)).trans ?_
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', sq q]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact le_mul_of_one_le_left (by linarith) hq1
    refine (Real.sqrt_le_sqrt e6).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have e7 : K / u ≤ K * q / u := div_le_div_of_nonneg_right (le_mul_of_one_le_right hK hq1) hu0.le
  calc _ ≤ K * (√(2 * (A * B) + 8 * A) * q / u) + K * q / u := add_le_add (mul_le_mul_of_nonneg_left e5 hK) (hρ.trans e7)
    _ = _ := by ring

theorem sector_win (al be Δ C₀ K T A : ℝ) (hbe : |be| ≤ al) (hsum : be + Δ = al) (hK : 0 ≤ K) (hT : 0 ≤ T) (hA : 1 ≤ A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y 1 2 2 3 D D' P P' e → Par al be Δ D →
      ∀ (M u L τ t : ℝ) (c : ℂ) (ρ : ℕ → ℝ) (z : ℕ → ℂ) (φ : EuclideanSpace ℂ (SpinIndex a)), M ^ 2 ≤ (a 1 + 1 : ℝ) * (a 3 + 1) → 2 ≤ u → u ^ 4 ≤ M → M ≤ 4 * D.n →
        |L - Real.log D.n| ≤ C₀ / D.n → |t| ≤ 1 → ‖c‖ ≤ 1 → |τ| ≤ T * (2 + Real.log D.n) → (c = 0 ∨ τ = L + mm (ga D) (2 * t)) → (∀ i, 0 ≤ ρ i) → √(∑ i ∈ range D.n, ρ i ^ 2) ≤ K / u →
          (∀ i < D.n, ‖z i - c * ew D t i‖ ≤ K * er D.n i + ρ i) → nr D z ≤ 1 → φ ∈ invariantSpace a → ‖φ‖ ≤ 1 → op a 1 2 (win (u ^ 4 / A) (A * M / u ^ 4)) φ = φ →
            ‖Bd D P τ (fun i => star (co e φ i)) z‖ ≤ C * (2 + Real.log D.n) ^ 3 / u := by
  obtain ⟨C₁, hC₁, h1⟩ := sector_local al be Δ C₀ T hbe hsum hT
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  set B : ℝ := 1 + al with hB
  have hB1 : 1 ≤ B := by linarith
  set G : ℝ := A * B + 4 + (4 * A + 2 * B) + (K * √(2 * (A * B) + 8 * A) + K) + 1 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨C₁ * G, by positivity, fun a y D D' P P' e hP hD M u L τ t c ρ z φ hM hu huM hMn hL ht hc hτ hcτ hρ0 hρ hz hz1 hφ hφ1 hw => ?_⟩
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  have hu0 : 0 < u := by linarith
  have hu4 : 0 < u ^ 4 := by positivity
  have hM0 : 0 < M := by linarith
  have hl : 0 ≤ Real.log D.n := Real.log_nonneg (by exact_mod_cast D.hn)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 + Real.log D.n := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by linarith
  have pw : ∀ k : ℕ, 1 / u ^ (k + 1) ≤ 1 / u := fun k => one_div_le_one_div_of_le hu0 (by rw [pow_succ]; exact le_mul_of_one_le_left hu0.le (one_le_pow₀ (by linarith)))
  -- the error in the window
  have hΛ : 2 ≤ u ^ 2 := by nlinarith
  have hδ := err_win (D := D) (g := fun i => z i - c * ew D t i) hK (x := u ^ 4 / (A * B) / u ^ 2) (y' := u ^ 2 * (A * M / u ^ 4)) (by positivity) (by positivity) hρ0 hz
  have hv1 : nr D (fun i => star (co e φ i)) ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((nr_co hP.frame hφ).trans hφ1)
    unfold nr; congr 1; exact sum_congr rfl fun i _ => by rw [norm_star]
  have main := h1 D D' P P' hD hP.two L hL t τ c ht hc hτ hcτ (fun i => star (co e φ i)) z (u ^ 4 / (A * B)) (A * M / u ^ 4) (u ^ 2) ((4 * A + 2 * B) / u) _ (by positivity) hΛ (by positivity) hv1 hz1
    (fun i hi h0 => supp_win hal hD.al hP hw hi h0) (low_win hbe hsum hA hB hP hD hM hu huM hφ hφ1 hw) (hδ.trans (err_num hA hB1 hK hM0 hu hn hMn (hq ▸ hq1) hρ))
  rw [← hq] at main
  refine main.trans ?_
  rw [← hq]
  have t1 : 1 / (u ^ 4 / (A * B)) ≤ A * B * q / u := by
    rw [one_div_div, div_eq_mul_one_div, div_eq_mul_one_div (A * B * q)]
    refine mul_le_mul ?_ (pw 3) (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) hq1
  have t2 : 1 / (D.n : ℝ) ≤ 4 * q / u := by
    rw [div_le_div_iff₀ hn hu0]
    have : u ≤ u ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have t3 : (4 * A + 2 * B) / u ≤ (4 * A + 2 * B) * q / u := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hq1) hu0.le
  have t4 : 1 / u ^ 2 ≤ 1 * q / u := (pw 1).trans (div_le_div_of_nonneg_right (by linarith) hu0.le)
  calc _ ≤ C₁ * q ^ 2 * (A * B * q / u + 4 * q / u + (4 * A + 2 * B) * q / u + (K * √(2 * (A * B) + 8 * A) + K) * q / u + 1 * q / u) := by gcongr
    _ = _ := by rw [hG]; ring

end ConservedQuantity.Digam
