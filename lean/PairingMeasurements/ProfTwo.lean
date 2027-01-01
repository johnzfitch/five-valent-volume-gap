/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the limit of the mean for one end, from finitely many rows (`end_mean`), and the two families of projections: the
sectors `H = ±2` and the identity (`mild_sector`, `mild_one`).
-/
import PairingMeasurements.ProfOne

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- The rows below `T`. -/
noncomputable def ind (T : ℕ) (l : ℝ) : ℝ := if l < T then 1 else 0

lemma ind_row (T : ℕ) (s : ℤ × ℤ) : ind T ((s.1 : ℝ) / 2) = if s.1 < 2 * (T : ℤ) then 1 else 0 := by
  unfold ind
  by_cases h : s.1 < 2 * (T : ℤ)
  · have : (s.1 : ℝ) < 2 * T := by exact_mod_cast h
    rw [ite_eq_left h, ite_eq_left (by linarith)]
  · have : 2 * (T : ℝ) ≤ s.1 := by exact_mod_cast not_lt.1 h
    rw [ite_eq_right h, ite_eq_right (by linarith)]

lemma low_ind (T : ℕ) (κ : ℤ × ℤ → ℝ) (x : St i) : act (pairFun (spins 2 0 x.1) 1 2 (fun l => (ind T l : ℂ))) (iso x.1 (cut (lowK T κ) x)) = iso x.1 (cut (lowK T κ) x) := by
  rw [low_eq]; congr 2; funext s; rw [ind_row]; unfold lowK; split_ifs <;> simp

lemma high_ind (T : ℕ) (κ : ℤ × ℤ → ℝ) (x : St i) : act (pairFun (spins 2 0 x.1) 1 2 (fun l => (ind T l : ℂ))) (iso x.1 (cut (highK T κ) x)) = 0 := by
  rw [low_eq]
  have : (fun s : ℤ × ℤ => ind T ((s.1 : ℝ) / 2) * highK T κ s) = fun _ => 0 := by funext s; rw [ind_row]; unfold highK; split_ifs <;> simp
  rw [this]
  have h : cut (fun _ => 0) x = 0 := by ext p; change ((0 : ℝ) : ℂ) * coord x p = 0; simp
  rw [h, map_zero]

/-- The high rows with one half of the weight. -/
noncomputable def half (T : ℕ) (s : ℤ × ℤ) : ℝ := if s.1 < 2 * (T : ℤ) then 0 else gg s * √(1 + (s.1 : ℝ) / 2)

lemma half_cut (T : ℕ) (x : St i) : act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) (iso x.1 (cut (half T) x)) = iso x.1 (cut (highK T gg) x) := by
  rw [low_eq]
  congr 1
  ext p
  rw [fld_cut, fld_cut]
  congr 2
  unfold half highK
  split_ifs with h
  · simp
  · rw [wt_high h]
    have h1 := row_nonneg p.2
    have h2 : √(1 + (p.1.1 : ℝ) / 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [mul_comm (gg p.1), ← mul_assoc, one_div_mul_cancel h2, one_mul]

lemma half_le (T : ℕ) (x : St i) : ‖iso x.1 (cut (half T) x)‖ ≤ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ := by
  rw [tail_as]
  refine cut_le two_pos.le x fun s hs => ?_
  have h0 := row_nonneg hs
  unfold half
  split_ifs with h
  · rw [abs_zero]; positivity
  · have h1 : 0 < 1 + (s.1 : ℝ) / 2 := by linarith
    have h2 := Real.sqrt_pos.2 h1
    rw [wt_high h, abs_mul, abs_of_pos h2, abs_of_pos (a := 1 / √(1 + (s.1 : ℝ) / 2)) (by positivity)]
    refine (mul_le_mul_of_nonneg_right (gg_bound hs) h2.le).trans (le_of_eq ?_)
    have h3 := Real.mul_self_sqrt h1.le
    rw [mul_one_div, div_mul_eq_mul_div, div_eq_div_iff h1.ne' h2.ne', mul_assoc, h3]

variable {Q : (b : ℕ) → Op (spins 2 0 b)} (hQ : ∀ b, Mild (Q b)) {q : (ℤ × ℤ → ℝ) → ℕ → ℝ}
  (hlim : ∀ (κ : ℤ × ℤ → ℝ) (T : ℕ), (∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) → Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, q κ l)))

include hQ in
lemma mean_step {C : ℝ} {T : ℕ} {x : St i} (hx : rt x.1 ^ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2 ≤ C / (1 + T)) :
    |rt x.1 ^ 2 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re -
      rt x.1 ^ 2 * (inner ℂ (act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x))) : ℂ).re| ≤ 2 * (C / (1 + T)) := by
  have add : ∀ u v : EuclideanSpace ℂ (SpinIndex (spins 2 0 x.1)), act (Q x.1) (u + v) = act (Q x.1) u + act (Q x.1) v := fun u v => map_add _ _ _
  have z : (inner ℂ (act (Q x.1) (iso x.1 (cut (highK T fun _ => 1) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x))) : ℂ) = 0 := by
    rw [← low_ind T gg x, (hQ x.1).shift, high_ind]
    unfold act; rw [map_zero, inner_zero_left]
  have e : (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ) =
      inner ℂ (act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x))) +
        inner ℂ (act (Q x.1) (act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1)) (act (Q x.1) (iso x.1 (cut (half T) x))) := by
    rw [end_eq, cut_split T gg x, add, inner_add_right, ← half_cut, (hQ x.1).shift]
    congr 1
    conv_lhs => rw [← cut_one x, cut_split T (fun _ => 1) x, add, inner_add_left, z, add_zero]
  rw [e, ← mul_sub, Complex.add_re, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (act (Q x.1) (act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1)) (act (Q x.1) (iso x.1 (cut (half T) x))))
  have h2 := h1.trans (mul_le_mul ((hQ x.1).norm_le _) (((hQ x.1).norm_le _).trans (half_le T x)) (norm_nonneg _) (norm_nonneg _))
  calc _ ≤ rt x.1 ^ 2 * (‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ * (2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 2 * (rt x.1 ^ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2) := by ring
    _ ≤ _ := by linarith

include hQ hlim in
/-- **The mean for one end.** -/
theorem end_mean {S : ℝ} {m : ℕ → ℝ} (hm : ∀ T, ∀ l < T, (q (fun s => lowK T (fun _ => 1) s + lowK T gg s) l - q (fun s => lowK T (fun _ => 1) s - lowK T gg s) l) / 4 = m l)
    (hS : Tendsto (fun T => ∑ l ∈ range T, m l) atTop (𝓝 S)) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 S) := by
  obtain ⟨C, hC, ht⟩ := tail_mass i
  refine lim_swap (F := fun (T : ℕ) (x : St i) => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x))) : ℂ).re)
    (A := fun T : ℕ => ∑ l ∈ range T, m l) (δ := fun T : ℕ => 2 * (C / (1 + T))) (fun T => ?_) hS ?_ fun T => (ht T).mono fun x hx => mean_step hQ hx
  · have h1 := hlim (fun s => lowK T (fun _ => 1) s + lowK T gg s) T fun s hs => by rw [lowK_top T _ s hs, lowK_top T _ s hs, add_zero]
    have h2 := hlim (fun s => lowK T (fun _ => 1) s - lowK T gg s) T fun s hs => by rw [lowK_top T _ s hs, lowK_top T _ s hs, sub_zero]
    have h3 := (h1.sub h2).div_const 4
    rw [← sum_sub_distrib, sum_div, sum_congr rfl fun l hl => hm T l (mem_range.1 hl)] at h3
    refine h3.congr fun x => ?_
    rw [cut_add, cut_sub]
    have a1 : act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x) + iso x.1 (cut (lowK T gg) x)) = act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x)) + act (Q x.1) (iso x.1 (cut (lowK T gg) x)) := map_add _ _ _
    have a2 : act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x) - iso x.1 (cut (lowK T gg) x)) = act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x)) - act (Q x.1) (iso x.1 (cut (lowK T gg) x)) := map_sub _ _ _
    rw [a1, a2]
    have h4 := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) (act (Q x.1) (iso x.1 (cut (lowK T fun _ => 1) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x)))
    change (inner ℂ _ _ : ℂ).re = _ at h4
    rw [h4]; ring
  · have := (tail_zero C).const_mul 2
    rwa [mul_zero] at this

lemma cas_comm {a : Fin 5 → ℕ} {I K L N : Fin 5} (h1 : I ≠ L) (h2 : I ≠ N) (h3 : K ≠ L) (h4 : K ≠ N) : pairCas a I K * pairCas a L N = pairCas a L N * pairCas a I K := by
  have hc : ∀ k l, (spinOn a I k + spinOn a K k) * (spinOn a L l + spinOn a N l) = (spinOn a L l + spinOn a N l) * (spinOn a I k + spinOn a K k) := by
    intro k l
    simp only [add_mul, mul_add, spinOn_commute a h1 k l, spinOn_commute a h2 k l, spinOn_commute a h3 k l, spinOn_commute a h4 k l]
    abel
  unfold pairCas
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (spinOn a L l + spinOn a N l), hc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spinOn a I k + spinOn a K k), hc]
  simp only [Matrix.mul_assoc]

lemma fun_comm {a : Fin 5 → ℕ} {I K L N : Fin 5} (h1 : I ≠ L) (h2 : I ≠ N) (h3 : K ≠ L) (h4 : K ≠ N) (f g : ℝ → ℂ) :
    pairFun a I K f * pairFun a L N g = pairFun a L N g * pairFun a I K f :=
  pairFun_commute a I K (pairFun_commute a L N (cas_comm h1 h2 h3 h4).symm g).symm f

theorem mild_sector (a : Fin 5 → ℕ) (H : ℤ) : Mild (sector a H) := by
  refine ⟨by rw [sector_eq, sq_star], by rw [sector_eq, sq_idem], fun f => ?_, fun f => ?_⟩
  · unfold sector; exact fun_comm (by decide) (by decide) (by decide) (by decide) _ _
  · unfold sector; exact fun_comm (by decide) (by decide) (by decide) (by decide) _ _

theorem mild_one (a : Fin 5 → ℕ) : Mild (1 : Op a) := ⟨conjTranspose_one, Matrix.one_mul _, fun f => by rw [Matrix.one_mul, Matrix.mul_one], fun f => by rw [Matrix.one_mul, Matrix.mul_one]⟩

end PairingMeasurements.Prof
