/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: a vector of one sector that is a multiple of an exact wave, up to errors which are summable over the
bands, is almost an eigenvector of the operator `D` and of the operators `W(s)` (`sector_test`).
-/
import PairingMeasurements.StateUnit
import PairingMeasurements.StateSum

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow

variable {a : Fin 5 → ℕ} {y : ℕ} {I K L : Fin 5} {D D' : Dat} {e : ℕ → SpinIndex a → ℂ} {P P' : ℕ → ℕ → ℝ}

/-- The sizes of the spins: `X` is close to `log n` and to the logarithms of the outer spins. -/
structure Size (a : Fin 5 → ℕ) (I K L : Fin 5) (n : ℕ) (C₀ X : ℝ) : Prop where
  pos : 0 ≤ X
  low : Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1)
  high : Real.log (1 + ((a I : ℝ) + a K) / 2) ≤ X + 1
  high' : Real.log (1 + ((a K : ℝ) + a L) / 2) ≤ X + 1
  near : |X - Real.log n| ≤ C₀ / n

/-- `v` is `c` times the wave with the frequency `t`, up to `δ` in the sense of the bands of the first pair. -/
def Near (a : Fin 5 → ℕ) (I K : Fin 5) (D : Dat) (e : ℕ → SpinIndex a → ℂ) (θ X δ t : ℝ) (c : ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : Prop :=
  ‖c‖ ≤ δ ∧ ∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a I K (hat k) (v - c • SectorRow.vec D e (ew D t))‖ ≤ δ * ep θ X k

/-- The energy bound of `v` in the bands of the first pair. -/
def Energy (a : Fin 5 → ℕ) (I K L : Fin 5) (X δ : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : Prop :=
  ∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a K L (fun l => 1 + l) (op a I K (hat k) v)‖ ≤ δ * Real.exp (2 * (X - k))

lemma exists_top {X : ℝ} (hX : 0 ≤ X) : ∃ N : ℕ, X + 2 < N ∧ (N : ℝ) ≤ X + 4 := by
  refine ⟨⌊X + 2⌋₊ + 1, by push_cast; exact Nat.lt_floor_add_one _, ?_⟩
  have := Nat.floor_le (by linarith : 0 ≤ X + 2)
  push_cast; linarith

/-- The size of the error. -/
theorem near_norm {θ : ℝ} (hθ : 0 < θ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Fin 5 → ℕ} {I K L : Fin 5} {n : ℕ} {C₀ X δ : ℝ}, I ≠ K → Size a I K L n C₀ X → 0 ≤ δ → ∀ r : EuclideanSpace ℂ (SpinIndex a),
    (∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a I K (hat k) r‖ ≤ δ * ep θ X k) → ‖r‖ ≤ C * δ := by
  obtain ⟨C, hC0, hC⟩ := ep_sum hθ
  refine ⟨C, hC0, fun {a I K L n C₀ X δ} hIK hS hδ r h => ?_⟩
  obtain ⟨N, hN1, hN2⟩ := exists_top hS.pos
  have h1 := sum_hat hIK (a := a) (by linarith [hS.high] : Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N) r
  rw [← h1]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => h k ?_).trans ?_)
  · have : (k : ℝ) < N := by exact_mod_cast mem_range.1 hk
    linarith
  · rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC X N hS.pos (by linarith)).1 hδ

/-- **The tests in one sector.** -/
theorem sector_test {θ : ℝ} (hθ : 0 < θ) (al be Δ C₀ A s₀ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hs₀ : 0 ≤ s₀) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K L : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y I K K L D D' P P' e → I ≠ L → Par al be Δ D → n₀ ≤ D.n →
      ∀ X, Size a I K L D.n C₀ X → ∀ l, |l - Real.log D.n| ≤ C₀ / D.n → ∀ t, |t| ≤ A → |t| * √(Real.log D.n) ≤ A → ∀ (δ : ℝ) (c : ℂ) (v : EuclideanSpace ℂ (SpinIndex a)), 0 ≤ δ →
        Near a I K D e θ X δ t c v → Energy a I K L X δ v →
          ‖op a I K (fun x => Real.log (1 + x)) v + op a K L (fun x => Real.log (1 + x) - l) v - (dg ((al - be + 1) / 2) : ℂ) • v‖ ≤ C * δ ∧
          ∀ s, |s| ≤ s₀ → ‖opc a I K (fun x => Complex.exp (Complex.I * s * Real.log (1 + x))) (opc a K L (fun x => Complex.exp (Complex.I * s * ((Real.log (1 + x) - l : ℝ) : ℂ))) v) -
            (Complex.Gamma (((al - be + 1) / 2 : ℝ) + Complex.I * (s / 2 : ℝ)) / Complex.Gamma (((al - be + 1) / 2 : ℝ) - Complex.I * (s / 2 : ℝ))) • v‖ ≤ C * δ := by
  obtain ⟨C₁, n₁, hC₁, h1⟩ := wave_D al be Δ A C₀ hbe hΔ hA
  obtain ⟨C₂, n₂, hC₂, h2⟩ := wave_W al be Δ A C₀ s₀ hbe hΔ hA hs₀ hC₀
  obtain ⟨C₃, hC₃, h3⟩ := wave_energy al be Δ hbe hΔ hA (Real.exp (C₀ + 4))
  obtain ⟨C₄, hC₄, h4⟩ := near_norm hθ
  obtain ⟨C₅, hC50, hC₅⟩ := sum_bands hθ
  set G : ℝ := 1 + C₃ * Real.exp C₀ * Real.exp 4 with hG
  have hG0 : 0 ≤ G := by positivity
  set τ := dg ((al - be + 1) / 2) with hτ
  refine ⟨C₁ * (1 + A * A) + (25 * C₅ + 2 * √G * C₅) + 2 * C₀ * C₄ + |τ| * C₄ + C₂ * (1 + A) + 2 * C₄, max n₁ n₂, by positivity,
    fun a y I K L D D' P P' e h hIL hD hn X hS l hl t ht ht' δ c v hδ hv hE => ?_⟩
  have hnpos : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hKL := h.ne'
  set w := SectorRow.vec D e (ew D t) with hw
  set r := v - c • w with hr
  have hvr : v = c • w + r := by rw [hr]; abel
  have hrn : ‖r‖ ≤ C₄ * δ := h4 h.ne hS hδ r hv.2
  have hX1 : Real.exp X ≤ Real.exp C₀ * D.n := by
    have h5 := (abs_le.1 hS.near).2
    have h6 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hnpos
    calc Real.exp X ≤ Real.exp (C₀ + Real.log D.n) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]
  have hX2 : (D.n : ℝ) ≤ Real.exp C₀ * Real.exp X := by
    have h5 := (abs_le.1 hS.near).1
    have h6 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hnpos
    rw [← Real.exp_add]
    calc (D.n : ℝ) = Real.exp (Real.log D.n) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have num1 : ∀ {q : ℝ} (s : ℝ), 0 < q → ‖Complex.Gamma ((q : ℂ) + Complex.I * (s / 2 : ℝ)) / Complex.Gamma ((q : ℂ) - Complex.I * (s / 2 : ℝ))‖ ≤ 1 := fun {q} s hq => by
    have h5 : (q : ℂ) - Complex.I * (s / 2 : ℝ) = (starRingEnd ℂ) ((q : ℂ) + Complex.I * (s / 2 : ℝ)) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h5, Complex.Gamma_conj, norm_div, RCLike.norm_conj]
    exact div_self_le_one _
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  constructor
  · -- the wave
    have b1 := h1 a y I K K L D D' P P' e h hD ((le_max_left _ _).trans hn) l hl t ht
    rw [← hw] at b1
    have b1' : C₁ * (1 + t ^ 2 * √(Real.log D.n)) ≤ C₁ * (1 + A * A) := by
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      rw [← sq_abs, sq, mul_assoc]
      have := mul_le_mul ht ht' (by positivity) hA
      linarith
    -- the rest
    obtain ⟨N, hN1, hN2⟩ := exists_top hS.pos
    have b2 := hC₅ h.ne hKL hIL hS.pos hS.low hS.high' (by linarith : (N : ℝ) ≤ X + 8) (by linarith [hS.high] : Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N) hδ hG0 r
      (fun k hk => hv.2 k (by have : (k : ℝ) < N := by exact_mod_cast hk
                              linarith)) (fun k hk => by
        have hk' : (k : ℝ) ≤ X + 4 := by have : (k : ℝ) < N := by exact_mod_cast hk
                                         linarith
        have b3 := h3 a y I K K L D D' P P' e h hD t ht k (by
          rw [Real.exp_add, mul_comm (Real.exp C₀), mul_assoc]
          refine (Real.exp_le_exp.2 hk').trans ?_
          rw [Real.exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_left hX1 (Real.exp_pos _).le)
        have b4 : op a K L (fun l => 1 + l) (op a I K (hat k) r) = op a K L (fun l => 1 + l) (op a I K (hat k) v) - c • op a K L (fun l => 1 + l) (op a I K (hat k) w) := by
          rw [hr]; unfold op; rw [map_sub, map_sub, map_smul, map_smul]
        rw [b4]
        refine (norm_sub_le _ _).trans ((add_le_add (hE k hk') ((norm_smul_le _ _).trans (mul_le_mul hv.1 b3 (norm_nonneg _) hδ))).trans ?_)
        have b5' : Real.exp (X - k) ≤ Real.exp 4 * Real.exp (2 * (X - k)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have b5 : C₃ * D.n * Real.exp (-k) ≤ C₃ * Real.exp C₀ * Real.exp 4 * Real.exp (2 * (X - k)) := by
          rw [mul_assoc (C₃ * Real.exp C₀)]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left b5' (by positivity))
          rw [sub_eq_add_neg X, Real.exp_add]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX2 hC₃) (Real.exp_pos (-(k : ℝ))).le
          linarith
        have := mul_le_mul_of_nonneg_left b5 hδ
        rw [hG]; linarith)
    have e1 : op a I K (fun x => Real.log (1 + x)) v + op a K L (fun x => Real.log (1 + x) - l) v - (τ : ℂ) • v =
        c • (op a I K (fun x => Real.log (1 + x)) w + op a K L (fun x => Real.log (1 + x) - l) w - (τ : ℂ) • w) +
          (op a I K (fun x => Real.log (1 + x)) r + op a K L (fun x => Real.log (1 + x) - X) r) + ((X - l : ℝ) : ℂ) • r - (τ : ℂ) • r := by
      have e2 : op a K L (fun x => Real.log (1 + x) - l) r = op a K L (fun x => Real.log (1 + x) - X) r + ((X - l : ℝ) : ℂ) • r := by
        rw [← op_const (I := K) (K := L), ← op_add]; congr 1; funext x; ring
      have e3 : ∀ (I K : Fin 5) (f : ℝ → ℝ), op a I K f v = c • op a I K f w + op a I K f r := fun I K f => by
        rw [hvr]; unfold op; rw [map_add, map_smul]
      rw [e3, e3, e2]
      conv_lhs => rw [hvr]
      module
    rw [e1]
    have b6 : ‖((X - l : ℝ) : ℂ) • r‖ ≤ 2 * C₀ * (C₄ * δ) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ hrn (norm_nonneg _) (by positivity)
      have h5 := abs_le.1 hS.near; have h6 := abs_le.1 hl
      have h7 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hnpos
      rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
    have b7 : ‖(τ : ℂ) • r‖ ≤ |τ| * (C₄ * δ) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hrn (abs_nonneg _)
    have b8 := (norm_smul_le c _).trans (mul_le_mul hv.1 (b1.trans b1') (norm_nonneg _) hδ)
    refine (norm_sub_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
    have b9 : 0 ≤ C₂ * (1 + A) * δ := by positivity
    have b10 : 0 ≤ C₄ * δ := by positivity
    linarith
  · intro s hs
    have b1 := h2 a y I K K L D D' P P' e h hD ((le_max_right _ _).trans hn) l hl t ht s hs
    rw [← hw] at b1
    have b1' : C₂ * (1 + |t| * √(Real.log D.n)) ≤ C₂ * (1 + A) := mul_le_mul_of_nonneg_left (by linarith) hC₂
    set F := opc a I K (fun x => Complex.exp (Complex.I * s * Real.log (1 + x))) with hF
    set F' := opc a K L (fun x => Complex.exp (Complex.I * s * ((Real.log (1 + x) - l : ℝ) : ℂ))) with hF'
    set z := Complex.Gamma (((al - be + 1) / 2 : ℝ) + Complex.I * (s / 2 : ℝ)) / Complex.Gamma (((al - be + 1) / 2 : ℝ) - Complex.I * (s / 2 : ℝ)) with hz
    have hz1 : ‖z‖ ≤ 1 := num1 s hq
    have hu : ‖F (F' r)‖ = ‖r‖ := by
      rw [hF, opc_unit (fun x => by rw [show Complex.I * s * (Real.log (1 + x) : ℂ) = ((s * Real.log (1 + x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]),
        hF', opc_unit (fun x => by rw [show Complex.I * s * ((Real.log (1 + x) - l : ℝ) : ℂ) = ((s * (Real.log (1 + x) - l) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])]
    have e1 : F (F' v) - z • v = c • (F (F' w) - z • w) + F (F' r) - z • r := by
      have e3 : F (F' v) = c • F (F' w) + F (F' r) := by
        rw [hvr, hF, hF']; unfold opc; rw [map_add, map_add, map_smul, map_smul]
      rw [e3]
      conv_lhs => rw [hvr]
      module
    rw [e1]
    have b8 := (norm_smul_le c _).trans (mul_le_mul hv.1 (b1.trans b1') (norm_nonneg _) hδ)
    have b9 : ‖z • r‖ ≤ 1 * (C₄ * δ) := by rw [norm_smul]; exact mul_le_mul hz1 hrn (norm_nonneg _) zero_le_one
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b8 (hu.le.trans hrn))) b9).trans ?_)
    have b10 : 0 ≤ (C₁ * (1 + A * A) + (25 * C₅ + 2 * √G * C₅) + 2 * C₀ * C₄ + |τ| * C₄) * δ := by positivity
    linarith

end PairingMeasurements.State
