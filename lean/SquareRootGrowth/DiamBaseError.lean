/-
"Square-root growth for four outer spins of bounded diameter", Section 5, proof of Lemma (base): the errors below and
above the row `T = δ K`, and the bound of one value by the force, the first corner and the earlier values.
-/
import SquareRootGrowth.DiamBaseStep

namespace SquareRootGrowth.Diam.Wave

open Finset UniformGap

variable {D M i l : ℕ} {Γ R : ℝ} {c : Spins} {σ : ℤ}

/-- The constant of the errors below the row `T`. -/
noncomputable def c1 (D : ℕ) (Γ R δ : ℝ) : ℝ := 8 * (e1 D + e2 D Γ R * δ ^ 2) * cL D R * δ ^ (-(1 / 4) : ℝ)
/-- The constant of the errors above the row `T`. -/
noncomputable def c4 (D : ℕ) (Γ R δ : ℝ) : ℝ := (e1 D / δ ^ 2 + e2 D Γ R) * cL D R * (R + 1) ^ 2

lemma e1_pos (D : ℕ) : 0 < e1 D := by unfold e1; positivity
lemma cL_pos (D : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < cL D R := by have := cD_pos D; unfold cL; positivity

lemma Tgt.Γ_pos (h : Tgt D Γ R c M σ i l) : 0 < Γ := by
  have hκ := kap_pos c
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hR := h.far.R0
  have : 0 ≤ (R + 3) * kap c := by positivity
  exact pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le h.far.win.lo) (by linarith [h.far.cap])

lemma e2_nonneg (D : ℕ) (hΓ : 0 < Γ) (R : ℝ) : 0 ≤ e2 D Γ R := by unfold e2; positivity

/-- A bound of the entries through the level `p + 1`. -/
noncomputable def hh (c : Spins) (δ E Mx B : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) + 1 ≤ δ * kap c then E * (((p : ℝ) + 1) / (δ * kap c)) ^ (3 / 8 : ℝ) else Mx * B ^ (p + 2)

lemma hh_bound {w : ℕ → ℕ → ℝ} {δ E Mx B : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hw : OnNds c w) (hc : Fit c) (hcor : CornerB c w δ E)
    (hB : 1 ≤ B) (hMx : 0 ≤ Mx) (hbd : ∀ i' ≤ i, ∀ l', |w i' l'| ≤ Mx * B ^ (i' + l')) (p : ℕ) (i' l' : ℕ) (hi : i' ≤ i)
    (hp : i' + l' ≤ p + 2) : |w i' l'| ≤ hh c δ E Mx B p := by
  have hκ := kap_pos c
  unfold hh
  split_ifs with hs
  · by_cases h : (i', l') ∈ nds c
    · have h1 := (mem_nds hc).1 h
      have h2 : (i' : ℝ) + l' ≤ p + 2 := by exact_mod_cast hp
      have h3 : (1 : ℝ) ≤ i' := by exact_mod_cast h1.1
      have h4 : (1 : ℝ) ≤ l' := by exact_mod_cast h1.2.1
      refine (hcor i' l' h (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ hE)
      refine Real.rpow_le_rpow (div_nonneg (by linarith) (by positivity)) ?_ (by norm_num)
      gcongr; linarith
    · rw [hw _ _ h, abs_zero]; positivity
  · refine (hbd i' hi l').trans ?_
    gcongr

/-- The error at one level. -/
lemma err_level (h : Tgt D Γ R c M σ i l) {δ E Mx B : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hB : 1 ≤ B) (hMx : 0 ≤ Mx) {p : ℕ}
    (hp : p < i + l) :
    (∑ q ∈ lev i l p, |gk M σ i l q.1 q.2|) * (hh c δ E Mx B p * (e1 D * zz p + e2 D Γ R / kap c ^ 2)) ≤
      (if (p : ℝ) + 1 ≤ δ * kap c then E * (e1 D + e2 D Γ R * δ ^ 2) * cL D R * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) *
        (kap c ^ (1 / 4 : ℝ) * (δ * kap c) ^ (-(3 / 8) : ℝ)) * ((p : ℝ) + 1) ^ ((1 / 8 : ℝ) - 1) else 0) +
      c4 D Γ R δ / kap c * (Mx * B ^ (p + 2)) := by
  have hκ := kap_pos c
  have hR := h.far.R0
  have he1 := e1_pos D
  have he2 := e2_nonneg D h.Γ_pos R
  have hcL := cL_pos D hR
  have hlev := level_part h p
  have hzz := zz_nonneg p
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hx : 0 < δ * kap c := by positivity
  have hc4 : 0 ≤ c4 D Γ R δ / kap c * (Mx * B ^ (p + 2)) := by unfold c4; positivity
  have hh0 : 0 ≤ hh c δ E Mx B p := by unfold hh; split_ifs <;> positivity
  refine (mul_le_mul_of_nonneg_right hlev (by positivity)).trans ?_
  unfold hh
  split_ifs with hs
  · refine le_trans ?_ (le_add_of_nonneg_right hc4)
    have a1 : e1 D * zz p + e2 D Γ R / kap c ^ 2 ≤ (e1 D + e2 D Γ R * δ ^ 2) * ((p : ℝ) + 1) ^ (-2 : ℝ) := by
      have b1 : ((p : ℝ) + 1) ^ (-2 : ℝ) = 1 / ((p : ℝ) + 1) ^ 2 := by
        rw [Real.rpow_neg hp1.le, one_div]; norm_cast
      have b2 : 1 / kap c ^ 2 ≤ δ ^ 2 * (1 / ((p : ℝ) + 1) ^ 2) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
        gcongr
      have b3 : zz p = 1 / ((p : ℝ) + 1) ^ 2 := by unfold zz; rw [add_comm]
      rw [b1, b3]
      calc _ = e1 D * (1 / ((p : ℝ) + 1) ^ 2) + e2 D Γ R * (1 / kap c ^ 2) := by ring
        _ ≤ e1 D * (1 / ((p : ℝ) + 1) ^ 2) + e2 D Γ R * (δ ^ 2 * (1 / ((p : ℝ) + 1) ^ 2)) := by gcongr
        _ = _ := by ring
    have a2 : (((p : ℝ) + 1) / (δ * kap c)) ^ (3 / 8 : ℝ) = ((p : ℝ) + 1) ^ (3 / 8 : ℝ) * (δ * kap c) ^ (-(3 / 8) : ℝ) := by
      rw [Real.div_rpow hp1.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
    have a3 : ((p : ℝ) + 1) ^ (3 / 4 : ℝ) * ((p : ℝ) + 1) ^ (3 / 8 : ℝ) * ((p : ℝ) + 1) ^ (-2 : ℝ) =
        ((p : ℝ) + 1) ^ ((1 / 8 : ℝ) - 1) := by
      rw [← Real.rpow_add hp1, ← Real.rpow_add hp1]; norm_num
    rw [a2, ← a3]
    calc _ ≤ cL D R * kap c ^ (1 / 4 : ℝ) * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) * ((p : ℝ) + 1) ^ (3 / 4 : ℝ) *
          (E * (((p : ℝ) + 1) ^ (3 / 8 : ℝ) * (δ * kap c) ^ (-(3 / 8) : ℝ)) *
            ((e1 D + e2 D Γ R * δ ^ 2) * ((p : ℝ) + 1) ^ (-2 : ℝ))) := by gcongr
      _ = _ := by ring
  · rw [zero_add]
    push Not at hs
    have hp2 : (p : ℝ) + 1 ≤ (R + 1) * kap c := le_trans (by exact_mod_cast hp) h.sum_le
    have a1 : e1 D * zz p + e2 D Γ R / kap c ^ 2 ≤ (e1 D / δ ^ 2 + e2 D Γ R) / kap c ^ 2 := by
      have : zz p ≤ 1 / (δ * kap c) ^ 2 := by
        unfold zz; rw [add_comm]; gcongr
      calc _ ≤ e1 D * (1 / (δ * kap c) ^ 2) + e2 D Γ R / kap c ^ 2 := by gcongr
        _ = _ := by field_simp
    have a2 : ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) ≤ R + 1 := by
      have b1 : (i : ℝ) / kap c ≤ R + 1 := by rw [div_le_iff₀ hκ]; linarith [h.i_le]
      calc _ ≤ (R + 1) ^ (1 / 8 : ℝ) := by gcongr
        _ ≤ (R + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    have a3 : ((p : ℝ) + 1) ^ (3 / 4 : ℝ) ≤ (R + 1) * kap c ^ (3 / 4 : ℝ) := by
      calc _ ≤ ((R + 1) * kap c) ^ (3 / 4 : ℝ) := by gcongr
        _ = (R + 1) ^ (3 / 4 : ℝ) * kap c ^ (3 / 4 : ℝ) := Real.mul_rpow (by linarith) hκ.le
        _ ≤ (R + 1) ^ (1 : ℝ) * kap c ^ (3 / 4 : ℝ) := by
            gcongr
            · linarith
            · norm_num
        _ = _ := by rw [Real.rpow_one]
    have a4 : kap c ^ (1 / 4 : ℝ) * kap c ^ (3 / 4 : ℝ) = kap c := by
      rw [← Real.rpow_add hκ]; norm_num
    calc _ ≤ cL D R * kap c ^ (1 / 4 : ℝ) * (R + 1) * ((R + 1) * kap c ^ (3 / 4 : ℝ)) *
          (Mx * B ^ (p + 2) * ((e1 D / δ ^ 2 + e2 D Γ R) / kap c ^ 2)) := by gcongr
      _ = (e1 D / δ ^ 2 + e2 D Γ R) * cL D R * (R + 1) ^ 2 * (kap c ^ (1 / 4 : ℝ) * kap c ^ (3 / 4 : ℝ)) / kap c ^ 2 *
          (Mx * B ^ (p + 2)) := by ring
      _ = _ := by rw [a4]; unfold c4; field_simp

/-- The sites of the sources. -/
lemma site_nonneg (hc : Fit c) (hL : Lab c M σ) {i l : ℕ} (h : (i, l) ∈ nds c) : 0 ≤ σ + i - l := by
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := (mem_nds hc).1 h
  have g4' : (c.a₂ : ℝ) - c.a₃ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g4
  have g5' : (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g5
  have q2 : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * i - 2 * l := by rw [abs_le]; constructor <;> linarith
  have h1 := hL.bot
  have h2 : (c.S : ℝ) = 2 * σ + M := by exact_mod_cast hL.org
  unfold Spins.m at h1
  have : (0 : ℝ) ≤ σ + i - l := by linarith
  exact_mod_cast this

set_option maxHeartbeats 800000 in
/-- **One value.** -/
lemma one_value (h : Tgt D Γ R c M σ i l) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {δ E Mx B : ℝ} (hδ : 0 < δ) (hE : et c w ≤ E)
    (hcor : CornerB c w δ E) (hB : 1 ≤ B) (hMx : 0 ≤ Mx) (hbd : ∀ i' ≤ i, ∀ l', |w i' l'| ≤ Mx * B ^ (i' + l')) :
    |w i l| ≤ (cF D R + c1 D Γ R δ) * E * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) +
      c4 D Γ R δ / kap c * (Mx * ∑ p ∈ range (i + l), B ^ (p + 2)) := by
  have hκ := kap_pos c
  have hR := h.far.R0
  have hfit := h.far.win.fit
  have he1 := e1_pos D
  have he2 := e2_nonneg D h.Γ_pos R
  have hcL := cL_pos D hR
  have hx : 0 < δ * kap c := by positivity
  have hE0 : 0 ≤ E := le_trans (by
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have : 0 ≤ (R + 3) * kap c := by positivity
    have : 0 ≤ c.b := by linarith [h.far.cap]
    unfold et; positivity) hE
  have hrep := duhamel (M := M) σ (w := w) (fun l => hw 0 l fun h => by have := (mem_nds hfit).1 h; omega)
    (fun i => hw i 0 fun h => by have := (mem_nds hfit).1 h; omega)
    (fun i l hn => hw i l fun h' => by have := site_nonneg hfit h.lab h'; omega) i l
  unfold dh at hrep
  rw [← sum_product' (f := fun j m => gk M σ i l j m * rs M σ w j m)] at hrep
  rw [hrep]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q ∈ range i ×ˢ range l, |gk M σ i l q.1 q.2 * rs M σ w q.1 q.2| ≤
      |gk M σ i l q.1 q.2| * (2 / c.b * (if (q.1, q.2) ∈ cls c then |czZ c w q.1 q.2| else 0)) +
        |gk M σ i l q.1 q.2| * (hh c δ E Mx B (q.1 + q.2) * (e1 D * zz (q.1 + q.2) + e2 D Γ R / kap c ^ 2)) := fun q hq => by
    rw [mem_product, mem_range, mem_range] at hq
    rw [abs_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact rs_cell h.far h.lab hw hq.1 (hq.2.trans_le h.l_le) fun i' l' h1 h2 =>
      hh_bound hδ hE0 hw hfit hcor hB hMx hbd _ i' l' (by omega) h2
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib]
  have hF := force_part h w hE
  have hErr : ∑ q ∈ range i ×ˢ range l, |gk M σ i l q.1 q.2| *
      (hh c δ E Mx B (q.1 + q.2) * (e1 D * zz (q.1 + q.2) + e2 D Γ R / kap c ^ 2)) ≤
      c1 D Γ R δ * E * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) + c4 D Γ R δ / kap c * (Mx * ∑ p ∈ range (i + l), B ^ (p + 2)) := by
    rw [sum_lev]
    have e : ∀ p, ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| *
        (hh c δ E Mx B (q.1 + q.2) * (e1 D * zz (q.1 + q.2) + e2 D Γ R / kap c ^ 2)) =
        (∑ q ∈ lev i l p, |gk M σ i l q.1 q.2|) * (hh c δ E Mx B p * (e1 D * zz p + e2 D Γ R / kap c ^ 2)) := fun p => by
      rw [sum_mul]; exact sum_congr rfl fun q hq => by rw [(mem_lev.1 hq).2]
    simp only [e]
    refine (sum_le_sum fun p hp => err_level h hδ hE0 hB hMx (mem_range.1 hp)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine add_le_add ?_ le_rfl
    set A := E * (e1 D + e2 D Γ R * δ ^ 2) * cL D R * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) *
        (kap c ^ (1 / 4 : ℝ) * (δ * kap c) ^ (-(3 / 8) : ℝ)) with hA
    have hA0 : 0 ≤ A := by positivity
    rw [← sum_filter, ← mul_sum]
    have h1 : ∑ p ∈ (range (i + l)).filter (fun p : ℕ => (p : ℝ) + 1 ≤ δ * kap c), ((p : ℝ) + 1) ^ ((1 / 8 : ℝ) - 1) ≤
        8 * (δ * kap c) ^ (1 / 8 : ℝ) := by
      calc _ ≤ ∑ p ∈ range ⌊δ * kap c⌋₊, ((p : ℝ) + 1) ^ ((1 / 8 : ℝ) - 1) := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by positivity
            rw [mem_range]
            exact Nat.le_floor (by push_cast; exact (mem_filter.1 hp).2)
        _ ≤ 1 / (1 / 8) * (⌊δ * kap c⌋₊ : ℝ) ^ (1 / 8 : ℝ) := psum (by norm_num) (by norm_num) _
        _ ≤ 8 * (δ * kap c) ^ (1 / 8 : ℝ) := by
            rw [one_div_one_div]
            gcongr
            exact Nat.floor_le hx.le
    refine (mul_le_mul_of_nonneg_left h1 hA0).trans (le_of_eq ?_)
    have h2 : kap c ^ (1 / 4 : ℝ) * (δ * kap c) ^ (-(3 / 8) : ℝ) * (δ * kap c) ^ (1 / 8 : ℝ) = δ ^ (-(1 / 4) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hx, show (-(3 / 8) + 1 / 8 : ℝ) = -(1 / 4) by norm_num, Real.mul_rpow hδ.le hκ.le,
        mul_left_comm, ← Real.rpow_add hκ]
      norm_num
    rw [hA]; unfold c1; rw [← h2]; ring
  linarith

end SquareRootGrowth.Diam.Wave
