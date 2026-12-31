/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the diagonal of the energy identity for
links which are close to those of the half-step family. The rows `i < J` below a large fixed multiple of `K` are cut
off, so the corrections of both links and the difference of the two sums of the outer spins are small.
-/
import SquareRootGrowth.DiamKernel
import SquareRootGrowth.GrowthDyadic

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The output for general links. -/
def zc (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  x (i + l + 1) * w (i + 1) (l + 1) + x (i + l) * w i l - y (i - l) * w i (l + 1) - y (i - l + 1) * w (i + 1) l

/-- The differences `4 x² - 4 y²` on the four edges at the source `(i + 1, l + 1)`, minus those of the pure polynomial
model, are small relative to `K U`, and their differences are small relative to `K`. -/
structure DiagOk (K : ℕ) (x : ℕ → ℝ) (y : ℤ → ℝ) (i l : ℕ) : Prop where
  e1 : |4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i| ≤ 1 / 20 * ((K : ℝ) * VV K i)
  e3 : |4 * x (i + l + 1) ^ 2 - 4 * y (i - l + 1) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1) + 1) * (VV K i + 1)| ≤
    1 / 20 * ((K : ℝ) * VV K i)
  e4 : |4 * x (i + l + 2) ^ 2 - 4 * y (i - l) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1)| ≤
    1 / 20 * ((K : ℝ) * VV K i)
  e12 : |(4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i) -
    (4 * x (i + l + 2) ^ 2 - 4 * y (i - l + 1) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 2))| ≤ 1 / 20 * (K : ℝ)
  e34 : |(4 * x (i + l + 1) ^ 2 - 4 * y (i - l + 1) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1) + 1) * (VV K i + 1)) -
    (4 * x (i + l + 2) ^ 2 - 4 * y (i - l) ^ 2 - ((K : ℝ) + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1))| ≤ 1 / 20 * (K : ℝ)

/-- The links, the grid and the cut row `J`. -/
structure Lks (Γ : ℝ) (K a J : ℕ) (N : Finset (ℕ × ℕ)) (x : ℕ → ℝ) (y : ℤ → ℝ) : Prop where
  win : Win Γ K a
  KJ : K ≤ J
  Ja : J ≤ a
  sub : ∀ i l, (i, l) ∈ N → 1 ≤ i ∧ i < a ∧ 1 ≤ l ∧ l ≤ K
  x0 : ∀ n, 0 ≤ x n
  y0 : ∀ m, 0 ≤ y m
  big : ∀ n : ℕ, J ≤ n → 2 * (n : ℝ) ≤ a → (a : ℝ) / 4 ≤ x n
  dx : ∀ i l : ℕ, J ≤ i → l < K → 2 * VV K i ≤ a → |4 * x (i + l) ^ 2 - a ^ 2| ≤ VV K i ^ 2 + 2 * Γ * a ∧
    |4 * x (i + l + 1) ^ 2 - a ^ 2| ≤ VV K i ^ 2 + 2 * Γ * a ∧ |4 * y (i - l) ^ 2 - a ^ 2| ≤ VV K i ^ 2 + 2 * Γ * a ∧
    |4 * y (i - l + 1) ^ 2 - a ^ 2| ≤ VV K i ^ 2 + 2 * Γ * a
  dxy : ∀ i l : ℕ, J ≤ i → l < K → 2 * VV K i ≤ a →
    |4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2 + K * VV K i| ≤ (2 * ((K : ℝ) - 1 - l) + 4) * VV K i + 3 * Γ * a ∧
    |4 * x (i + l) ^ 2 - 4 * y (i - l + 1) ^ 2 + K * VV K i| ≤ (2 * ((K : ℝ) - 1 - l) + 4) * VV K i + 3 * Γ * a
  diag : ∀ i l : ℕ, J ≤ i + 1 → (i + 1, l + 1) ∈ N → DiagOk K x y i l

/-- The array vanishes off the grid. -/
def OnN (N : Finset (ℕ × ℕ)) (w : ℕ → ℕ → ℝ) : Prop := ∀ i l, (i, l) ∉ N → w i l = 0

section
variable {x : ℕ → ℝ} {y : ℤ → ℝ} {ε c Γ : ℝ} {n K i l : ℕ}

/-- The diagonal in terms of the four differences. -/
lemma diag_eqG (hn : n ≤ i + 1) :
    4 * diagW x y (wα ε n K) (wβ ε c K) i l =
      (AA K l + AA K (l + 1)) / 2 * ((if i < n then 0 else ph ε K i) * (4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2) -
          ph ε K (i + 1) * (4 * x (i + l + 2) ^ 2 - 4 * y (i - l + 1) ^ 2))
      + 2 * K * (K - ((l : ℝ) + 1) + 1) * GG ε c K i l * (4 * x (i + l + 1) ^ 2 - 4 * y (i - l + 1) ^ 2)
      - 2 * K * (K - ((l : ℝ) + 1)) * GG ε c K i (l + 1) * (4 * x (i + l + 2) ^ 2 - 4 * y (i - l) ^ 2) := by
  unfold diagW am bm wα wβ GG
  simp only [show ¬ (i + 1 < n) by omega, ite_false]
  split_ifs <;> (push_cast; ring)

/-- The perturbation of the diagonal, in real variables. -/
lemma pert_real {K L V φm φp m G0 G1 D P1 P2 P3 P4 e1 e2 e3 e4 : ℝ} (hK : 1 ≤ K) (h1 : 1 ≤ L) (h2 : L ≤ K) (hV : K ≤ V)
    (hp : 0 ≤ φp) (hmp : φp ≤ φm) (he : (φm - φp) * V ≤ 1 / 20 * φp) (hm : 2 * K ≤ m) (hm' : m ≤ 2 * K + K / 8)
    (hG0 : 0 ≤ G0) (hG : G0 ≤ G1) (hD : G1 - G0 ≤ D) (hGV : G0 * V ≤ φm)
    (b1 : |e1| ≤ 1 / 20 * (K * V)) (b3 : |e3| ≤ 1 / 20 * (K * V)) (b4 : |e4| ≤ 1 / 20 * (K * V))
    (b12 : |e1 - e2| ≤ 1 / 20 * K) (b34 : |e3 - e4| ≤ 1 / 20 * K) :
    m * (φm * P1 - φp * P2) + 2 * K * (K - L + 1) * G0 * P3 - 2 * K * (K - L) * G1 * P4 -
        (2 / 5 * K ^ 2 * φm + 1 / 10 * K ^ 2 * D * (K * V)) ≤
      m * (φm * (P1 + e1) - φp * (P2 + e2)) + 2 * K * (K - L + 1) * G0 * (P3 + e3) - 2 * K * (K - L) * G1 * (P4 + e4) := by
  have hV0 : 0 < V := by linarith
  have hφm : 0 ≤ φm := hp.trans hmp
  have t1 : |m * ((φm - φp) * e1)| ≤ 17 / 8 * K * (1 / 400 * K * φp) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m), abs_mul, abs_of_nonneg (by linarith : 0 ≤ φm - φp)]
    refine mul_le_mul (by linarith) ?_ (mul_nonneg (by linarith) (abs_nonneg _)) (by linarith)
    calc (φm - φp) * |e1| ≤ (φm - φp) * (1 / 20 * (K * V)) := mul_le_mul_of_nonneg_left b1 (by linarith)
      _ = 1 / 20 * K * ((φm - φp) * V) := by ring
      _ ≤ 1 / 20 * K * (1 / 20 * φp) := mul_le_mul_of_nonneg_left he (by linarith)
      _ = _ := by ring
  have t2 : |m * (φp * (e1 - e2))| ≤ 17 / 8 * K * (φp * (1 / 20 * K)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m), abs_mul, abs_of_nonneg hp]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left b12 hp) (mul_nonneg hp (abs_nonneg _)) (by linarith)
  have t3 : |2 * K * (G0 * e3)| ≤ 2 * K * (1 / 20 * K * φm) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * K), abs_mul, abs_of_nonneg hG0]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc G0 * |e3| ≤ G0 * (1 / 20 * (K * V)) := mul_le_mul_of_nonneg_left b3 hG0
      _ = 1 / 20 * K * (G0 * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGV (by linarith)
  have hKG : K * G0 ≤ φm := (by nlinarith : K * G0 ≤ G0 * V).trans hGV
  have t4 : |2 * K * ((K - L) * (G0 * (e3 - e4)))| ≤ 2 * K * (1 / 20 * K * φm) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * K), abs_mul, abs_of_nonneg (by linarith : 0 ≤ K - L), abs_mul,
      abs_of_nonneg hG0]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc (K - L) * (G0 * |e3 - e4|) ≤ K * (G0 * (1 / 20 * K)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left b34 hG0) (mul_nonneg hG0 (abs_nonneg _)) (by linarith)
      _ = 1 / 20 * K * (K * G0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKG (by linarith)
  have t5 : |2 * K * ((K - L) * ((G1 - G0) * e4))| ≤ 2 * K * (K * (D * (1 / 20 * (K * V)))) := by
    have hG' : 0 ≤ G1 - G0 := sub_nonneg.2 hG
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * K), abs_mul, abs_of_nonneg (by linarith : 0 ≤ K - L), abs_mul,
      abs_of_nonneg hG']
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact mul_le_mul (by linarith) (mul_le_mul hD b4 (abs_nonneg _) (hG'.trans hD)) (mul_nonneg hG' (abs_nonneg _))
      (by linarith)
  have e : m * (φm * (P1 + e1) - φp * (P2 + e2)) + 2 * K * (K - L + 1) * G0 * (P3 + e3) - 2 * K * (K - L) * G1 * (P4 + e4)
      = m * (φm * P1 - φp * P2) + 2 * K * (K - L + 1) * G0 * P3 - 2 * K * (K - L) * G1 * P4 +
        (m * ((φm - φp) * e1) + m * (φp * (e1 - e2)) + 2 * K * (G0 * e3) + 2 * K * ((K - L) * (G0 * (e3 - e4))) -
          2 * K * ((K - L) * ((G1 - G0) * e4))) := by ring
  rw [e]
  have hK2 : K ^ 2 * φp ≤ K ^ 2 * φm := mul_le_mul_of_nonneg_left hmp (sq_nonneg K)
  have q1 := (abs_le.1 t1).1; have q2 := (abs_le.1 t2).1; have q3 := (abs_le.1 t3).1; have q4 := (abs_le.1 t4).1
  have q5 := (abs_le.1 t5).2
  have hK3 : 0 ≤ K ^ 2 * φm := by positivity
  nlinarith

/-- The facts on the weights which do not depend on the links. -/
lemma GG_facts (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hc : 0 ≤ c) (hK : 1 ≤ K) :
    0 ≤ GG ε c K i l ∧ GG ε c K i l ≤ GG ε c K i (l + 1) ∧
      GG ε c K i (l + 1) - GG ε c K i l ≤ ph ε K i * (c / (√((l : ℝ) + 1) * (K * √K))) ∧
      GG ε c K i l * VV K i ≤ ph ε K i := by
  have hφ := ph_anti h0 h1 hK i
  have hφ0 := (ph_pos (ε := ε) hK (i + 1)).le
  have g1 := gb_nonneg hc K i l
  have g2 := gb_nonneg hc K (i + 1) l
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GG
    have := mul_nonneg (hφ0.trans hφ) g1
    have := mul_nonneg hφ0 g2
    linarith
  · unfold GG
    have := mul_le_mul_of_nonneg_left (gb_mono hc K i l) (hφ0.trans hφ)
    have := mul_le_mul_of_nonneg_left (gb_mono hc K (i + 1) l) hφ0
    linarith
  · have d1 := gb_diff hc K i l
    have d2 := gb_diff hc K (i + 1) l
    have d0 : 0 ≤ c / (√((l : ℝ) + 1) * (K * √K)) := by positivity
    have e1 := mul_le_mul_of_nonneg_left d1 (hφ0.trans hφ)
    have e2 := (mul_le_mul_of_nonneg_left d2 hφ0).trans (mul_le_mul_of_nonneg_right hφ d0)
    unfold GG; linarith
  · have hV := VV_pos K i
    have k1 : gb c K i l * VV K i ≤ 1 := by
      have : gb c K i l ≤ 1 / VV K i := min_le_left _ _
      rwa [le_div_iff₀ hV] at this
    have k2 : gb c K (i + 1) l * VV K i ≤ 1 := (mul_le_mul_of_nonneg_right (gb_anti c K i l) hV.le).trans k1
    unfold GG
    have r1 := mul_le_mul_of_nonneg_left k1 (hφ0.trans hφ)
    have r2 := mul_le_mul hφ k2 (mul_nonneg g2 hV.le) (hφ0.trans hφ)
    linarith

/-- The perturbed diagonal is at least the model one minus a small error. -/
lemma diag_model (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hc : 0 ≤ c) (hK : 1 ≤ K) (hn : n ≤ i) (hl : l + 1 ≤ K)
    (h : DiagOk K x y i l) :
    (AA K l + AA K (l + 1)) / 2 * (ph ε K i * (0 + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 1 - 1) + 0) -
          ph ε K (i + 1) * (0 + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 1 + 1) + 0))
      + 2 * K * (K - ((l : ℝ) + 1) + 1) * GG ε c K i l *
          (0 + (K + 1 / 2 - 2 * ((l : ℝ) + 1) + 1) * (VV K i + 1) + 0)
      - 2 * K * (K - ((l : ℝ) + 1)) * GG ε c K i (l + 1) *
          (0 + (K + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1) + 0) -
      (2 / 5 * K ^ 2 * ph ε K i + 1 / 10 * K ^ 2 * (GG ε c K i (l + 1) - GG ε c K i l) * (K * VV K i)) ≤
    4 * diagW x y (wα ε n K) (wβ ε c K) i l := by
  rw [diag_eqG (by omega), ite_eq_right (by omega)]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hA := AA_bounds hK l
  have hA' := AA_bounds hK (l + 1)
  obtain ⟨g1, g2, -, g4⟩ := GG_facts (i := i) (l := l) h0 (by linarith : ε ≤ 1) hc hK
  have he := ph_he h0 h1 hK i
  rw [add_sub_cancel_right] at he
  have e12 := h.e12
  have := pert_real (P1 := (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i) (P2 := (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 2))
    (P3 := (K + 1 / 2 - 2 * ((l : ℝ) + 1) + 1) * (VV K i + 1)) (P4 := (K + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1))
    (D := GG ε c K i (l + 1) - GG ε c K i l) (m := (AA K l + AA K (l + 1)) / 2)
    hKr (by linarith : (1 : ℝ) ≤ l + 1) hlr hV (ph_pos hK _).le (ph_anti h0 (by linarith) hK i) he
    (by linarith [hA.1, hA'.1]) (by linarith [hA.2, hA'.2]) g1 g2 le_rfl g4 h.e1 h.e3 h.e4 h.e12 h.e34
  simp only [add_sub_cancel] at this
  refine le_trans (le_of_eq ?_) this
  ring

/-- The bulk. -/
lemma diag_bulkG (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hn : n ≤ i) (hl : l + 1 ≤ K) (h : DiagOk K x y i l)
    (hb : 1 / VV K i ≤ c * √(2 * l + 1 : ℝ) / (K * √K)) :
    1 / 2 * (ph ε K (i + 1) * K ^ 2) ≤ 4 * diagW x y (wα ε n K) (wβ ε c K) i l := by
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hV1 : VV K i ≤ VV K (i + 1) := by rw [VV_succ]; linarith
  have hc : 0 ≤ c := by
    by_contra hc
    have h3 : c * √(2 * l + 1 : ℝ) / (K * √K) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
    have : 0 < 1 / VV K i := one_div_pos.2 (VV_pos K i)
    linarith
  have hb' : c * √(2 * l + 1 : ℝ) / (K * √K) ≤ c * √(2 * (l + 1 : ℕ) + 1 : ℝ) / (K * √K) := by
    gcongr; linarith
  have hinv : 1 / VV K (i + 1) ≤ 1 / VV K i := one_div_le_one_div_of_le (VV_pos K i) hV1
  have g1 : gb c K i l = 1 / VV K i := min_eq_left hb
  have g2 : gb c K (i + 1) l = 1 / VV K (i + 1) := min_eq_left (hinv.trans hb)
  have g3 : gb c K i (l + 1) = 1 / VV K i := min_eq_left (hb.trans hb')
  have g4 : gb c K (i + 1) (l + 1) = 1 / VV K (i + 1) := min_eq_left ((hinv.trans hb).trans hb')
  have hG0 : GG ε c K i l = (ph ε K i / (VV K i + 1 - 1) + ph ε K (i + 1) / (VV K i + 1 + 1)) / 2 := by
    unfold GG; rw [g1, g2, VV_succ, show VV K i + 1 - 1 = VV K i by ring, show VV K i + 1 + 1 = VV K i + 2 by ring]; ring
  have hG1 : GG ε c K i (l + 1) = GG ε c K i l := by unfold GG; rw [g1, g2, g3, g4]
  have hmod := diag_model (n := n) h0 h1 hc (by omega) hn hl h
  rw [hG1, sub_self] at hmod
  have hA := AA_bounds (K := K) (by omega) l
  have hA' := AA_bounds (K := K) (by omega) (l + 1)
  have hφ := ph_anti h0 (by linarith : ε ≤ 1) (show 1 ≤ K by omega) i
  have hφ0 := (ph_pos (ε := ε) (show 1 ≤ K by omega) (i + 1)).le
  have he := ph_he h0 h1 (show 1 ≤ K by omega) i
  have hmain := bulk_real (K := K) (L := (l : ℝ) + 1) (U := VV K i + 1) (m := (AA K l + AA K (l + 1)) / 2) (a' := 0) (c0 := 0)
    (c1 := 0) (by linarith) (by linarith) hlr (by linarith) hφ0 hφ he (by linarith [hA.1, hA'.1])
    (by linarith [hA.2, hA'.2]) le_rfl le_rfl le_rfl hG0
  have h7 : ph ε K i ≤ 21 / 20 * ph ε K (i + 1) := by
    rw [add_sub_cancel_right] at he
    have : (ph ε K i - ph ε K (i + 1)) * 1 ≤ (ph ε K i - ph ε K (i + 1)) * VV K i :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (K : ℝ))
  have h9 : 0 ≤ (K : ℝ) ^ 2 * ph ε K (i + 1) := by positivity
  linarith

/-- The incoming strip. -/
lemma diag_stripG (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hΓ : 1 ≤ Γ) (hc : 4 ≤ c) (hn : n ≤ i)
    (hl : l + 1 ≤ K) (h : DiagOk K x y i l) (hL : 4 * ((l : ℝ) + 1) ≤ 3 * K) :
    -(50 * Γ ^ 2 * c * (ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1))) ≤
      4 * diagW x y (wα ε n K) (wβ ε c K) i l := by
  have hmod := diag_model (n := n) h0 h1 (by linarith : 0 ≤ c) (by omega) hn hl h
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hVp := VV_pos K i
  have hφ := ph_anti h0 (by linarith : ε ≤ 1) (show 1 ≤ K by omega) i
  have hφ0 := (ph_pos (ε := ε) (show 1 ≤ K by omega) (i + 1)).le
  obtain ⟨hG0, hGm, hD, -⟩ := GG_facts (i := i) (l := l) h0 (by linarith : ε ≤ 1) (by linarith : 0 ≤ c) (show 1 ≤ K by omega)
  have hA := AA_bounds (K := K) (by omega) l
  have hA' := AA_bounds (K := K) (by omega) (l + 1)
  have hmain := strip_real (K := K) (L := (l : ℝ) + 1) (U := VV K i + 1) (m := (AA K l + AA K (l + 1)) / 2)
    (a' := 0) (c0 := 0) (c1 := 0) (P := K * VV K i) (by linarith) (by linarith) hlr (by linarith)
    hφ0 hφ (ph_he h0 h1 (by omega) i) (by linarith [hA.1, hA'.1]) (by linarith [hA.2, hA'.2]) le_rfl
    le_rfl le_rfl hG0 hGm hD hL (by positivity) (by nlinarith)
  have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hsl2 : √((l : ℝ) + 1) ≤ √K := Real.sqrt_le_sqrt hlr
  have hK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt (by linarith)
  set T : ℝ := ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1) with hT
  have hφi : 0 ≤ ph ε K i := hφ0.trans hφ
  have hT0 : 0 ≤ T := by positivity
  have h7 : (K : ℝ) ^ 2 * ph ε K i ≤ T := by
    rw [hT, le_div_iff₀ hsl]
    calc (K : ℝ) ^ 2 * ph ε K i * √((l : ℝ) + 1) ≤ K ^ 2 * ph ε K i * √K := by gcongr
      _ = ph ε K i * (K * √K) * K := by ring
      _ ≤ _ := by gcongr
  have h7' : (K : ℝ) ^ 2 * ph ε K (i + 1) ≤ T := (mul_le_mul_of_nonneg_left hφ (sq_nonneg _)).trans h7
  have h8 : (K : ℝ) ^ 2 * (ph ε K i * (c / (√((l : ℝ) + 1) * (K * √K)))) * (K * VV K i) = c * T := by
    rw [hT]
    field_simp
    rw [show (√(K : ℝ)) ^ 2 = K by rw [sq, hK2]]; ring
  have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (sq_nonneg (K : ℝ))) (by positivity : 0 ≤ K * VV K i)
  rw [h8] at h9
  have h10 : c * T ≤ Γ ^ 2 * c * T := by
    have : 1 * (c * T) ≤ Γ ^ 2 * (c * T) := mul_le_mul_of_nonneg_right (one_le_pow₀ hΓ) (by positivity)
    linarith
  have h11 : 4 * T ≤ c * T := mul_le_mul_of_nonneg_right hc hT0
  have h12 : 0 ≤ c * T := by positivity
  linarith

/-- The row in which `α` starts. -/
lemma diag_cutG (h0 : 0 ≤ ε) (hK : 1 ≤ K) (h : DiagOk K x y i l) :
    4 * diagW x y (wα ε 0 K) (wβ ε c K) i l - 6 * K ^ 2 * VV K i ≤
      4 * diagW x y (wα ε (i + 1) K) (wβ ε c K) i l := by
  rw [diag_eqG (n := 0) (by omega), diag_eqG (n := i + 1) le_rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hA := AA_bounds hK l
  have hA' := AA_bounds hK (l + 1)
  have hφ := (ph_pos (ε := ε) hK i).le
  have hφ1 := ph_le_one h0 K i
  have hVp := VV_pos K i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : 4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2 ≤ 2 * (K * VV K i) := by
    have h3 := (abs_le.1 h.e1).2
    have h4 : (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i ≤ K * VV K i := mul_le_mul_of_nonneg_right (by linarith) hVp.le
    have : 0 ≤ (K : ℝ) * VV K i := by positivity
    linarith
  have hm0 : 0 ≤ (AA K l + AA K (l + 1)) / 2 := by linarith [hA.1, hA'.1]
  have hm : (AA K l + AA K (l + 1)) / 2 ≤ 3 * K := by linarith [hA.2, hA'.2]
  have h1 : (AA K l + AA K (l + 1)) / 2 * (ph ε K i * (4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2)) ≤ 6 * K ^ 2 * VV K i := by
    have h2 : ph ε K i * (4 * x (i + l + 1) ^ 2 - 4 * y (i - l) ^ 2) ≤ 1 * (2 * (K * VV K i)) :=
      (mul_le_mul_of_nonneg_left hs hφ).trans (mul_le_mul_of_nonneg_right hφ1 (by positivity))
    calc _ ≤ (AA K l + AA K (l + 1)) / 2 * (1 * (2 * (K * VV K i))) := mul_le_mul_of_nonneg_left h2 hm0
      _ ≤ 3 * K * (1 * (2 * (K * VV K i))) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  linarith

end

end SquareRootGrowth.Diam
