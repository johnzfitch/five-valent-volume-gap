/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1: the weights of the sectors. In a good order of the outer spins the two sectors of the wave have the same weight up to `1 / L`, and
the other sectors have a weight of the order `1 / L` (`half_grid`).
-/
import PairingMeasurements.StateCoefK
import PairingMeasurements.StateRecB
import PairingMeasurements.StateStartB
import PairingMeasurements.StateOrder
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form
open ConservedQuantity.Middle (nu)

/-- The sum of the errors is bounded. -/
lemma er_sum : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℝ) (n : ℕ), 0 < M → (n : ℝ) ≤ 4 * M → ∑ i ∈ range n, (er M i * (√(1 + (i : ℝ)))⁻¹ + er M i ^ 2) ≤ K := by
  have s1 : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2))
    refine h.congr fun i => ?_
    push_cast; rfl
  refine ⟨3 * ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) + 20, by positivity, fun M n hM hn => ?_⟩
  have hs : 0 < √M := Real.sqrt_pos.2 hM
  have hs2 := Real.sq_sqrt hM.le
  have tel : ∀ n : ℕ, ∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ≤ 2 * √(n : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 := Real.sq_sqrt (n.cast_nonneg : (0 : ℝ) ≤ n)
      have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + n)
      have h3 : 0 < √(1 + (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
      have h4 : (√(1 + (n : ℝ)))⁻¹ ≤ 2 * √(1 + (n : ℝ)) - 2 * √(n : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ h3]
        nlinarith [sq_nonneg (√(1 + (n : ℝ)) - √(n : ℝ))]
      rw [show ((n + 1 : ℕ) : ℝ) = 1 + n by push_cast; ring]
      linarith
  have hterm : ∀ i ∈ range n, er M i * (√(1 + (i : ℝ)))⁻¹ + er M i ^ 2 ≤ 3 * (1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) + (1 / √M * (√(1 + (i : ℝ)))⁻¹ + 2 * (1 / M)) := fun i _ => by
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + (i : ℝ)) := ⟨_, rfl⟩
    have hr2 : r ^ 2 = 1 + i := by rw [hr]; exact Real.sq_sqrt (by positivity)
    have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have e1 : ((i : ℝ) + 1) ^ (3 / 2 : ℝ) = r ^ 3 := by
      rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), add_comm (i : ℝ)]; norm_num
    have e2 : 1 / M = (1 / √M) ^ 2 := by rw [div_pow, one_pow, hs2]
    unfold er
    rw [e1, e2, ← hr, ← hr2]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = r⁻¹ := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ 1 := by rw [hu]; exact inv_le_one_of_one_le₀ hr1
    rw [one_div (r ^ 2), one_div (r ^ 3), ← inv_pow, ← inv_pow, ← hu]
    generalize 1 / √M = m
    have h4 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    nlinarith [sq_nonneg (u ^ 2 - m)]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have h1 := s1.sum_le_tsum (range n) fun i _ => by positivity
  have h2 : 1 / √M * ∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ≤ 4 := by
    have h3 : √(n : ℝ) ≤ 2 * √M := by rw [Real.sqrt_le_left (by positivity), mul_pow, hs2]; linarith
    rw [one_div_mul_eq_div, div_le_iff₀ hs]
    linarith [tel n]
  have h3 : (n : ℝ) * (2 * (1 / M)) ≤ 8 := by
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ hM]; linarith
  linarith

lemma log_sum {n : ℕ} (hn : 1 ≤ n) : |∑ i ∈ range n, (1 + (i : ℝ))⁻¹ - Real.log n| ≤ 1 := by
  have e : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, (1 + (i : ℝ))⁻¹ := by
    unfold harmonic; push_cast; exact sum_congr rfl fun i _ => by rw [add_comm]
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  rw [e] at h1 h2
  have h3 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
  rw [abs_le]; constructor <;> linarith

/-- The weight of a wave. -/
lemma wave_weight {K C M p : ℝ} {n : ℕ} (hK : ∑ i ∈ range n, (er M i * (√(1 + (i : ℝ)))⁻¹ + er M i ^ 2) ≤ K) (hC : 0 ≤ C) (hn : 1 ≤ n) {z : ℕ → ℂ} {c : ℂ}
    (hz : ∀ i < n, ‖z i - c * wf p (1 + i)‖ ≤ C * er M i) : |∑ i ∈ range n, ‖z i‖ ^ 2 - ‖c‖ ^ 2 * Real.log n| ≤ (2 * ‖c‖ * C + C ^ 2) * K + ‖c‖ ^ 2 := by
  have h1 : |∑ i ∈ range n, ‖z i‖ ^ 2 - ‖c‖ ^ 2 * ∑ i ∈ range n, (1 + (i : ℝ))⁻¹| ≤ (2 * ‖c‖ * C + C ^ 2) * K := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i hi => ?_) ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hK (by positivity))))
    have h2 := hz i (mem_range.1 hi)
    have h3 : ‖c * wf p (1 + i)‖ = ‖c‖ * (√(1 + (i : ℝ)))⁻¹ := by rw [norm_mul, wf_norm]
    have h4 : (√(1 + (i : ℝ)))⁻¹ ^ 2 = (1 + (i : ℝ))⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
    have h5 := abs_norm_sub_norm_le (z i) (c * wf p (1 + i))
    rw [h3] at h5
    have h6 := h5.trans h2
    have hu : 0 ≤ (√(1 + (i : ℝ)))⁻¹ := by positivity
    have he := er_nonneg M i
    rw [← h4]
    generalize (√(1 + (i : ℝ)))⁻¹ = u at *
    generalize er M i = ε at *
    have h7 : 0 ≤ ‖c‖ * u := by positivity
    have h8 : 0 ≤ C * ε := by positivity
    rw [show ‖z i‖ ^ 2 - ‖c‖ ^ 2 * u ^ 2 = (‖z i‖ - ‖c‖ * u) * ((‖z i‖ - ‖c‖ * u) + 2 * (‖c‖ * u)) by ring, abs_mul]
    have h9 : |‖z i‖ - ‖c‖ * u + 2 * (‖c‖ * u)| ≤ C * ε + 2 * (‖c‖ * u) := (abs_add_le _ _).trans (add_le_add h6 (abs_of_nonneg (by positivity)).le)
    refine (mul_le_mul h6 h9 (abs_nonneg _) h8).trans ?_
    have h10 : 0 ≤ ‖c‖ * C * ε ^ 2 := by positivity
    have h11 : 0 ≤ C ^ 2 * (ε * u) := by positivity
    linarith [h10, h11, show C * ε * (C * ε + 2 * (‖c‖ * u)) = 2 * ‖c‖ * C * (ε * u) + C ^ 2 * ε ^ 2 by ring]
  have h2 := mul_le_mul_of_nonneg_left (log_sum hn) (sq_nonneg ‖c‖)
  rw [← abs_of_nonneg (sq_nonneg ‖c‖), ← abs_mul, abs_of_nonneg (sq_nonneg ‖c‖), mul_sub, mul_one] at h2
  refine (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- The weights of the sectors add up to one. -/
lemma pr_total {S : ℕ} (d : Fin 4 → ℕ) {b : ℕ} (hb : S ≤ b) {v : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hv : v ∈ invariantSpace (spins S d b)) :
    ∑ H ∈ sectors S, ‖pr (spins S d b) (yy d b H) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : ∀ H, ((‖pr (spins S d b) (yy d b H) v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v (pr (spins S d b) (yy d b H) v) := fun H => by
    have h2 := rest_ortho (v := v) (pr_mem (y := (yy d b H : ℕ)) hv)
    rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h2
    rw [h2]; push_cast; rfl
  have h3 : ((∑ H ∈ sectors S, ‖pr (spins S d b) (yy d b H) v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_congr rfl fun H _ => h1 H, ← inner_sum, pr_sum d hb, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact_mod_cast h3

/-- The weights of the sectors for the states of the level `i`. -/
def Half (S : ℕ) (d : Fin 4 → ℕ) (i R : ℕ) : Prop := ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
  |‖act (sector (spins S d b) R) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧ |‖act (sector (spins S d b) (-(R : ℤ))) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧
    ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ R ∧ H ≠ -(R : ℤ)), ‖act (sector (spins S d b) H) ψ‖ ^ 2 ≤ C / bigL d b

/-- Two equal halves from the weights. -/
lemma halves {s : Finset ℤ} {R : ℤ} (hR : R ≠ -R) (h1 : R ∈ s) (h2 : -R ∈ s) {f : ℤ → ℝ} {ε κ g : ℝ} (hs : ∑ H ∈ s, f H = 1) (hε : 0 ≤ ε)
    (h3 : ∀ H ∈ s, |f H - (if H = R ∨ H = -R then g else 0)| ≤ ε) (hκ : κ = 2 * #s + 2) :
    |f R - 1 / 2| ≤ κ * ε ∧ |f (-R) - 1 / 2| ≤ κ * ε ∧ ∑ H ∈ s.filter (fun H => H ≠ R ∧ H ≠ -R), f H ≤ κ * ε := by
  have e1 := h3 R h1
  have e2 := h3 (-R) h2
  rw [ite_eq_left (Or.inl rfl)] at e1
  rw [ite_eq_left (Or.inr rfl)] at e2
  have e3 : |∑ H ∈ s.filter (fun H => H ≠ R ∧ H ≠ -R), f H| ≤ #s * ε := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun H hH => ?_) (le_of_eq_of_le (by rw [sum_const, nsmul_eq_mul]) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le s _)) hε)))
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 hH
    have := h3 H a1
    rwa [ite_eq_right (by rintro (h | h); exacts [a2 h, a3 h]), sub_zero] at this
  have e4 : f R + f (-R) + ∑ H ∈ s.filter (fun H => H ≠ R ∧ H ≠ -R), f H = 1 := by
    rw [← hs, ← sum_filter_add_sum_filter_not s (fun H => H ≠ R ∧ H ≠ -R) f, add_comm]
    congr 1
    rw [← sum_pair hR]
    refine sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [mem_insert, mem_singleton, mem_filter]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨h1, fun h => h.1 rfl⟩
      · exact ⟨h2, fun h => h.2 rfl⟩
    · rintro ⟨-, h⟩; tauto
  have hc : (0 : ℝ) ≤ #s * ε := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨b1, b2⟩ := abs_le.1 e2
  obtain ⟨c1, c2⟩ := abs_le.1 e3
  have hκ' : κ * ε = 2 * (#s * ε) + 2 * ε := by rw [hκ]; ring
  rw [hκ']
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end PairingMeasurements.StateSite
