/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the sum over the bands. A vector whose pieces in the bands of `l_A` are small, and whose pieces
have the energy of a wave in `l_B`, is small also after the action of `log (1 + l_A) + log (1 + l_B) - X` (`sum_bands`).
-/
import PairingMeasurements.StateBand

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Form ThreePairings

/-- The relative size of the error in the band `k`, with the exponent `θ`. -/
noncomputable def ep (θ X : ℝ) (k : ℕ) : ℝ := Real.exp (-(k : ℝ) * θ) + Real.exp ((k - X) * θ) + Real.exp (-X * (θ / 4))

lemma ep_pos (θ X : ℝ) (k : ℕ) : 0 < ep θ X k := by unfold ep; positivity

/-- The square root has half the exponent. -/
lemma ep_sqrt (θ X : ℝ) (k : ℕ) : √(ep θ X k) ≤ ep (θ / 2) X k := by
  have r : ∀ t : ℝ, Real.exp t = Real.exp (t / 2) ^ 2 := fun t => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine Real.sqrt_le_iff.2 ⟨(ep_pos _ X k).le, ?_⟩
  unfold ep
  rw [r (-(k : ℝ) * θ), r ((k - X) * θ), r (-X * (θ / 4)), show -(k : ℝ) * θ / 2 = -(k : ℝ) * (θ / 2) by ring, show (k - X) * θ / 2 = (k - X) * (θ / 2) by ring,
    show -X * (θ / 4) / 2 = -X * (θ / 2 / 4) by ring]
  have p1 := Real.exp_pos (-(k : ℝ) * (θ / 2)); have p2 := Real.exp_pos ((k - X) * (θ / 2)); have p3 := Real.exp_pos (-X * (θ / 2 / 4))
  nlinarith [mul_pos p1 p2, mul_pos p1 p3, mul_pos p2 p3]

lemma geom_sum {θ : ℝ} (h : 0 < θ) (n : ℕ) : ∑ k ∈ range n, Real.exp (-(k : ℝ) * θ) ≤ 1 + 1 / θ := by
  have h1 : Real.exp (-θ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : ∑ k ∈ range n, Real.exp (-(k : ℝ) * θ) = ∑ k ∈ range n, Real.exp (-θ) ^ k := sum_congr rfl fun k _ => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h2]
  have h4 : (Real.exp (-θ) - 1) * ∑ k ∈ range n, Real.exp (-θ) ^ k = Real.exp (-θ) ^ n - 1 := mul_geom_sum _ _
  have h5 : 0 ≤ Real.exp (-θ) ^ n := by positivity
  have h6 : Real.exp (-θ) * (1 + θ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp θ) (Real.exp_pos (-θ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm θ 1] at this
    exact this
  have h7 : ∑ k ∈ range n, Real.exp (-θ) ^ k ≤ 1 / (1 - Real.exp (-θ)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  refine h7.trans ?_
  rw [div_le_iff₀ (by linarith), show 1 + 1 / θ = (θ + 1) / θ by field_simp, div_mul_eq_mul_div, le_div_iff₀ h]
  nlinarith

/-- The errors of all bands add up to a constant. -/
theorem ep_sum {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (n : ℕ), 0 ≤ X → (n : ℝ) ≤ X + 8 → ∑ k ∈ range n, ep θ X k ≤ C ∧ ∑ k ∈ range n, √(ep θ X k) ≤ C := by
  have key : ∀ θ : ℝ, 0 < θ → ∀ (X : ℝ) (n : ℕ), 0 ≤ X → (n : ℝ) ≤ X + 8 →
      ∑ k ∈ range n, (Real.exp (-(k : ℝ) * θ) + Real.exp ((k - X) * θ) + Real.exp (-X * (θ / 4))) ≤ (1 + 1 / θ) + Real.exp (8 * θ) * (1 + 1 / θ) + (4 / θ + 8) := by
    intro θ h X n hX hn
    rw [sum_add_distrib, sum_add_distrib]
    refine add_le_add (add_le_add (geom_sum h n) ?_) ?_
    · rw [← sum_range_reflect]
      refine (sum_le_sum (g := fun k : ℕ => Real.exp (8 * θ) * Real.exp (-(k : ℝ) * θ)) fun k hk => ?_).trans ?_
      · rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hk' := mem_range.1 hk
        have : ((n - 1 - k : ℕ) : ℝ) ≤ n - k := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        nlinarith
      · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geom_sum h n) (Real.exp_pos _).le
    · rw [sum_const, card_range, nsmul_eq_mul]
      have h1 : X * (θ / 4) * Real.exp (-X * (θ / 4)) ≤ 1 := by
        have h2 := Real.add_one_le_exp (X * (θ / 4))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-X * (θ / 4))).le
        rw [← Real.exp_add, show X * (θ / 4) + -X * (θ / 4) = 0 by ring, Real.exp_zero] at h3
        nlinarith [Real.exp_pos (-X * (θ / 4))]
      have h2 : Real.exp (-X * (θ / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h3 : X * Real.exp (-X * (θ / 4)) ≤ 4 / θ := by
        rw [le_div_iff₀ h]; nlinarith
      have h4 := mul_le_mul_of_nonneg_right hn (Real.exp_pos (-X * (θ / 4))).le
      nlinarith [Real.exp_pos (-X * (θ / 4))]
  refine ⟨((1 + 1 / θ) + Real.exp (8 * θ) * (1 + 1 / θ) + (4 / θ + 8)) + ((1 + 1 / (θ / 2)) + Real.exp (8 * (θ / 2)) * (1 + 1 / (θ / 2)) + (4 / (θ / 2) + 8)), by positivity,
    fun X n hX hn => ⟨(key θ hθ X n hX hn).trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  exact (sum_le_sum fun k _ => ep_sqrt θ X k).trans ((key (θ / 2) (by positivity) X n hX hn).trans (le_add_of_nonneg_left (by positivity)))

section Bands

variable {n : ℕ} {a : Fin n → ℕ} {I K L : Fin n}

/-- A vector is the sum of its pieces in the bands. -/
lemma sum_hat (hIK : I ≠ K) {N : ℕ} (hN : Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ∑ k ∈ range N, op a I K (hat k) v = v := by
  rw [← op_sum, op_congr hIK (g := fun _ => 1) fun l hl h => hat_sum hl (lt_of_le_of_lt (by gcongr) hN), op_const]
  simp

lemma mul_exp_small {θ x : ℝ} (hθ : 0 < θ) : x * Real.exp (-x * θ) ≤ 2 / θ * Real.exp (-x * (θ / 2)) := by
  have h1 := Real.add_one_le_exp (x * (θ / 2))
  have h2 : Real.exp (-x * θ) = Real.exp (-x * (θ / 2)) * Real.exp (-x * (θ / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (x * (θ / 2)) * Real.exp (-x * (θ / 2)) = 1 := by rw [← Real.exp_add, show x * (θ / 2) + -x * (θ / 2) = 0 by ring, Real.exp_zero]
  have hp := Real.exp_pos (-x * (θ / 2))
  have h4 : x * (θ / 2) * Real.exp (-x * (θ / 2)) ≤ 1 := by nlinarith
  have h5 : x * Real.exp (-x * (θ / 2)) ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 hp.le

/-- The logarithm of the distance to the nearer end is paid by the exponent. -/
lemma log_ep {θ X : ℝ} (hθ : 0 < θ) (hX : 0 ≤ X) (k : ℕ) : min (k + 1 : ℝ) (max 0 (X - k)) * ep θ X k ≤ (1 + 10 / θ) * Real.exp θ * ep (θ / 2) X k := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (k + 1 : ℝ) (max 0 (X - k)) := ⟨_, rfl⟩
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have m0 : 0 ≤ m := by rw [hm]; exact le_min (by linarith) (le_max_left _ _)
  have m1 : m ≤ k + 1 := by rw [hm]; exact min_le_left _ _
  have m2 : m ≤ max 0 (X - k) := by rw [hm]; exact min_le_right _ _
  have m3 : m ≤ X := m2.trans (max_le hX (by linarith))
  have hE : 1 ≤ Real.exp θ := Real.one_le_exp hθ.le
  have hB : 0 ≤ 10 / θ := by positivity
  rw [← hm]
  have p1 := Real.exp_pos (-(k : ℝ) * (θ / 2)); have p2 := Real.exp_pos ((k - X) * (θ / 2)); have p3 := Real.exp_pos (-X * (θ / 2 / 4))
  have hBE : 10 / θ ≤ (1 + 10 / θ) * Real.exp θ := by nlinarith
  have hc : 2 / θ ≤ 10 / θ := by gcongr; norm_num
  have hc' : 2 / (θ / 4) ≤ 10 / θ := by rw [div_div_eq_mul_div]; gcongr; norm_num
  have q1 : m * Real.exp (-(k : ℝ) * θ) ≤ (1 + 10 / θ) * Real.exp θ * Real.exp (-(k : ℝ) * (θ / 2)) := by
    have h1 := mul_exp_small (x := (k : ℝ)) hθ
    have h2 : Real.exp (-(k : ℝ) * θ) ≤ Real.exp (-(k : ℝ) * (θ / 2)) := Real.exp_le_exp.2 (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_right m1 (Real.exp_pos (-(k : ℝ) * θ)).le
    have h4 := mul_le_mul_of_nonneg_right hc p1.le
    have h5 : (1 + 10 / θ) * Real.exp (-(k : ℝ) * (θ / 2)) ≤ (1 + 10 / θ) * Real.exp θ * Real.exp (-(k : ℝ) * (θ / 2)) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hE) p1.le
    linarith
  have q2 : m * Real.exp ((k - X) * θ) ≤ (1 + 10 / θ) * Real.exp θ * Real.exp ((k - X) * (θ / 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hBE p2.le)
    rcases le_total 0 (X - k) with h | h
    · rw [max_eq_right h] at m2
      have h1 := mul_exp_small (x := X - k) hθ
      rw [show -(X - k) * θ = (k - X) * θ by ring, show -(X - k) * (θ / 2) = (k - X) * (θ / 2) by ring] at h1
      exact (mul_le_mul_of_nonneg_right m2 (Real.exp_pos _).le).trans (h1.trans (mul_le_mul_of_nonneg_right hc p2.le))
    · rw [max_eq_left h] at m2
      rw [le_antisymm m2 m0, zero_mul]; positivity
  have q3 : m * Real.exp (-X * (θ / 4)) ≤ (1 + 10 / θ) * Real.exp θ * Real.exp (-X * (θ / 2 / 4)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hBE p3.le)
    have h1 := mul_exp_small (x := X) (by positivity : 0 < θ / 4)
    rw [show θ / 4 / 2 = θ / 2 / 4 by ring] at h1
    exact (mul_le_mul_of_nonneg_right m3 (Real.exp_pos _).le).trans (h1.trans (mul_le_mul_of_nonneg_right hc' p3.le))
  unfold ep
  linarith

/-- **All bands.** -/
theorem sum_bands {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {a : Fin n → ℕ} {I K L : Fin n}, I ≠ K → K ≠ L → I ≠ L → ∀ {X : ℝ}, 0 ≤ X → Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1) →
    Real.log (1 + ((a K : ℝ) + a L) / 2) ≤ X + 1 → ∀ {N : ℕ}, (N : ℝ) ≤ X + 8 → Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N → ∀ {δ G : ℝ}, 0 ≤ δ → 0 ≤ G → ∀ v : EuclideanSpace ℂ (SpinIndex a),
      (∀ k < N, ‖op a I K (hat k) v‖ ≤ δ * ep θ X k) → (∀ k < N, ‖op a K L (fun l => 1 + l) (op a I K (hat k) v)‖ ≤ δ * G * Real.exp (2 * (X - k))) →
        ‖op a I K (fun l => Real.log (1 + l)) v + op a K L (fun l => Real.log (1 + l) - X) v‖ ≤ δ * (25 * C + 2 * √G * C) := by
  obtain ⟨C₁, hC₁, h1⟩ := ep_sum hθ
  obtain ⟨C₂, hC₂, h2⟩ := ep_sum (by positivity : 0 < θ / 2)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + 10 / θ) * Real.exp θ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C₁ + B * C₂, by positivity, fun {n a I K L} hIK hKL hIL {X} hX0 hX hz {N} hN8 hN {δ G} hδ hG v h3 h4 => ?_⟩
  have e : op a I K (fun l => Real.log (1 + l)) v + op a K L (fun l => Real.log (1 + l) - X) v =
      ∑ k ∈ range N, (op a I K (fun l => Real.log (1 + l)) (op a I K (hat k) v) + op a K L (fun l => Real.log (1 + l) - X) (op a I K (hat k) v)) := by
    conv_lhs => rw [← sum_hat hIK hN v]
    rw [sum_add_distrib]
    unfold op
    rw [map_sum, map_sum]
  rw [e]
  have h5 : ∀ k ∈ range N, ‖op a I K (fun l => Real.log (1 + l)) (op a I K (hat k) v) + op a K L (fun l => Real.log (1 + l) - X) (op a I K (hat k) v)‖ ≤
      δ * (25 * ep θ X k + B * ep (θ / 2) X k + 2 * √G * √(ep θ X k)) := fun k hk => by
    refine (band_sum hIK hKL hIL hX hz k v).trans ?_
    have hk' := mem_range.1 hk
    have h4' : √(Real.exp (2 * (k - X)) * (‖op a I K (hat k) v‖ * ‖op a K L (fun l => 1 + l) (op a I K (hat k) v)‖)) ≤ δ * (√G * √(ep θ X k)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h5 := mul_le_mul (h3 k hk') (h4 k hk') (norm_nonneg _) (mul_nonneg hδ (ep_pos θ X k).le)
      refine (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt hG, Real.sq_sqrt (ep_pos θ X k).le]
      have : Real.exp (2 * (k - X)) * Real.exp (2 * (X - k)) = 1 := by rw [← Real.exp_add, show 2 * ((k : ℝ) - X) + 2 * (X - k) = 0 by ring, Real.exp_zero]
      linear_combination (δ ^ 2 * ep θ X k * G) * this
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have m0 : 0 ≤ 25 + min (k + 1 : ℝ) (max 0 (X - k)) := by have := le_min (by linarith : (0 : ℝ) ≤ k + 1) (le_max_left 0 (X - k)); linarith
    have h6 := mul_le_mul_of_nonneg_left (h3 k hk') m0
    have h7 := mul_le_mul_of_nonneg_left (log_ep hθ hX0 k) hδ
    rw [← hB] at h7
    linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum h5).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have b1 := h1 X N hX0 hN8
  have b2 := (h2 X N hX0 hN8).1
  have b3 := mul_le_mul_of_nonneg_left b1.2 (by positivity : 0 ≤ 2 * √G)
  have b4 := mul_le_mul_of_nonneg_left b2 hB0
  have b5 : 0 ≤ 2 * √G * (B * C₂) := by positivity
  have b6 : 0 ≤ B * C₂ := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith [b1.1]) hδ

end Bands

end PairingMeasurements.State
