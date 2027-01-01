/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the limits for one end, from finitely many rows (`end_square`, `end_mean`), for a projection that commutes with the
pairs `23` and `34`.
-/
import PairingMeasurements.ProfEnd

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- A projection that commutes with the pairs `23` and `34`. -/
structure Mild {a : Fin 5 → ℕ} (Q : Op a) : Prop where
  herm : Qᴴ = Q
  idem : Q * Q = Q
  low : ∀ f, Q * pairFun a 1 2 f = pairFun a 1 2 f * Q
  mid : ∀ f, Q * pairFun a 2 3 f = pairFun a 2 3 f * Q

section

variable {a : Fin 5 → ℕ} {Q : Op a}

lemma Mild.pair (h : Mild Q) (u v : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (act Q u) (act Q v) = inner ℂ (act Q u) v := by
  unfold act
  rw [inner_adjoint, h.herm]
  change inner ℂ (act Q (act Q u)) v = _
  rw [← MeanC.act_comp, h.idem]

lemma Mild.norm_le (h : Mild Q) (u : EuclideanSpace ℂ (SpinIndex a)) : ‖act Q u‖ ≤ ‖u‖ := by
  have h1 := h.pair u u
  have h2 : ‖act Q u‖ * ‖act Q u‖ ≤ ‖act Q u‖ * ‖u‖ := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (act Q u) u
    rw [← h1, inner_self_eq_norm_sq_to_K] at h3
    have h4 : ‖((‖act Q u‖ : ℂ)) ^ 2‖ = ‖act Q u‖ * ‖act Q u‖ := by rw [norm_pow, Complex.norm_real, norm_norm, pow_two]
    exact h4 ▸ h3
  by_cases h0 : ‖act Q u‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

lemma real_star (I K : Fin 5) (f : ℝ → ℝ) : (pairFun a I K (fun l => (f l : ℂ)))ᴴ = pairFun a I K (fun l => (f l : ℂ)) := by
  rw [pairFun_conjTranspose]; congr 1; funext l; rw [Complex.star_def, Complex.conj_ofReal]

/-- A real function of the pair `23` goes to the other side. -/
lemma Mild.shift (h : Mild Q) (f : ℝ → ℝ) (u v : EuclideanSpace ℂ (SpinIndex a)) :
    inner ℂ (act Q u) (act Q (act (pairFun a 1 2 (fun l => (f l : ℂ))) v)) = inner ℂ (act Q (act (pairFun a 1 2 (fun l => (f l : ℂ))) u)) (act Q v) := by
  rw [← MeanC.act_comp, h.low, MeanC.act_comp, ← MeanC.act_comp Q _ u, h.low, MeanC.act_comp]
  unfold act
  rw [inner_adjoint, real_star]

end

lemma lim_swap {α : Type*} {l : Filter α} {f : α → ℝ} {F : ℕ → α → ℝ} {A δ : ℕ → ℝ} {S : ℝ} (hF : ∀ T, Tendsto (F T) l (𝓝 (A T))) (hA : Tendsto A atTop (𝓝 S)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ T, ∀ᶠ x in l, |f x - F T x| ≤ δ T) : Tendsto f l (𝓝 S) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨T, h1, h2⟩ := (((Metric.tendsto_nhds.1 hA) (ε / 3) (by positivity)).and (hδ.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  filter_upwards [(Metric.tendsto_nhds.1 (hF T)) (ε / 3) (by positivity), h T] with x h3 h4
  rw [Real.dist_eq] at *
  have e : f x - S = (f x - F T x) + (F T x - A T) + (A T - S) := by ring
  rw [e]
  refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt ?_
  linarith

/-- A function on the grid below the row `T`. -/
noncomputable def lowK (T : ℕ) (κ : ℤ × ℤ → ℝ) (s : ℤ × ℤ) : ℝ := if s.1 < 2 * (T : ℤ) then κ s else 0

/-- The rest. -/
noncomputable def highK (T : ℕ) (κ : ℤ × ℤ → ℝ) (s : ℤ × ℤ) : ℝ := if s.1 < 2 * (T : ℤ) then 0 else κ s

lemma lowK_top (T : ℕ) (κ : ℤ × ℤ → ℝ) : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → lowK T κ s = 0 := fun _ hs => ite_eq_right (not_lt.2 hs)

lemma lowK_pt {T l : ℕ} (h : l < T) (κ : ℤ × ℤ → ℝ) (k : ℤ) : lowK T κ (pt l k) = κ (pt l k) := by
  unfold lowK; exact ite_eq_left (by unfold pt; dsimp only; omega)

lemma cut_split (T : ℕ) (κ : ℤ × ℤ → ℝ) (x : St i) : iso x.1 (cut κ x) = iso x.1 (cut (lowK T κ) x) + iso x.1 (cut (highK T κ) x) := by
  rw [← cut_add]; congr 2; funext s; unfold lowK highK; split_ifs <;> simp

lemma wt_nonneg (T : ℕ) (l : ℝ) : 0 ≤ wt T l := by unfold wt; split_ifs <;> positivity

lemma tail_as (T : ℕ) (x : St i) : act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1 = iso x.1 (cut (fun s => wt T ((s.1 : ℝ) / 2)) x) := by
  conv_lhs => rw [← cut_one x]
  rw [low_eq]; simp only [mul_one]

lemma row_nonneg {b : ℕ} {s : ℤ × ℤ} (hs : s ∈ Gs (spins 2 0 b)) : (0 : ℝ) ≤ (s.1 : ℝ) / 2 := by
  have h2 := mem_gridSite.1 hs
  have h3 : (0 : ℤ) ≤ s.1 := by
    have : (spins 2 0 b 1 : ℤ) = b := rfl
    have : (spins 2 0 b 2 : ℤ) = b := rfl
    omega
  have : (0 : ℝ) ≤ s.1 := by exact_mod_cast h3
  linarith

lemma wt_high {T : ℕ} {s : ℤ × ℤ} (h : ¬s.1 < 2 * (T : ℤ)) : wt T ((s.1 : ℝ) / 2) = 1 / √(1 + (s.1 : ℝ) / 2) := by
  have : (2 * (T : ℝ)) ≤ s.1 := by exact_mod_cast not_lt.1 h
  unfold wt; exact ite_eq_left (by linarith)

lemma high_le (T : ℕ) (x : St i) : ‖iso x.1 (cut (highK T gg) x)‖ ≤ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ := by
  rw [tail_as]
  refine cut_le two_pos.le x fun s hs => ?_
  have h0 := row_nonneg hs
  unfold highK
  split_ifs with h
  · rw [abs_zero]; positivity
  · rw [wt_high h, abs_of_pos (a := 1 / √(1 + (s.1 : ℝ) / 2)) (by positivity)]
    refine (gg_bound hs).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left two_pos.le (by positivity) (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)

variable {Q : (b : ℕ) → Op (spins 2 0 b)} (hQ : ∀ b, Mild (Q b)) {q : (ℤ × ℤ → ℝ) → ℕ → ℝ}
  (hlim : ∀ (κ : ℤ × ℤ → ℝ) (T : ℕ), (∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) → Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, q κ l)))

lemma tail_zero (C : ℝ) : Tendsto (fun T : ℕ => C / (1 + (T : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

lemma sqrt_two {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) : √(r ^ 2 * v ^ 2) = r * v := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hr hv)]

include hQ in
lemma square_step {C : ℝ} {T : ℕ} {x : St i} (hx : rt x.1 ^ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2 ≤ C / (1 + T)) :
    |rt x.1 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)‖ - rt x.1 * ‖act (Q x.1) (iso x.1 (cut (lowK T gg) x))‖| ≤ 2 * √(C / (1 + T)) := by
  rw [end_eq, cut_split T gg x, ← mul_sub, abs_mul, abs_of_nonneg (rt_nonneg _)]
  have h2 := abs_norm_sub_norm_le (act (Q x.1) (iso x.1 (cut (lowK T gg) x) + iso x.1 (cut (highK T gg) x))) (act (Q x.1) (iso x.1 (cut (lowK T gg) x)))
  have h3 : act (Q x.1) (iso x.1 (cut (lowK T gg) x) + iso x.1 (cut (highK T gg) x)) - act (Q x.1) (iso x.1 (cut (lowK T gg) x)) = act (Q x.1) (iso x.1 (cut (highK T gg) x)) := by
    unfold act; rw [map_add, add_sub_cancel_left]
  rw [h3] at h2
  have h4 := (h2.trans ((hQ x.1).norm_le _)).trans (high_le T x)
  have h5 := Real.sqrt_le_sqrt hx
  rw [sqrt_two (rt_nonneg _) (norm_nonneg _)] at h5
  calc _ ≤ rt x.1 * (2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖) := mul_le_mul_of_nonneg_left h4 (rt_nonneg _)
    _ ≤ _ := by linarith

include hQ hlim in
/-- **The square for one end.** -/
theorem end_square {S : ℝ} (hq0 : ∀ l, 0 ≤ q gg l) (hq : ∀ T, ∀ l < T, q (lowK T gg) l = q gg l) (hS : Tendsto (fun T => ∑ l ∈ range T, q gg l) atTop (𝓝 S)) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i) (𝓝 S) := by
  obtain ⟨C, hC, ht⟩ := tail_mass i
  have key : Tendsto (fun x : St i => rt x.1 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)‖) (Fl i) (𝓝 √S) := by
    refine lim_swap (F := fun (T : ℕ) (x : St i) => rt x.1 * ‖act (Q x.1) (iso x.1 (cut (lowK T gg) x))‖) (A := fun T : ℕ => √(∑ l ∈ range T, q gg l)) (δ := fun T : ℕ => 2 * √(C / (1 + T))) (fun T => ?_) hS.sqrt ?_ fun T => ?_
    · have h1 := (hlim (lowK T gg) T (lowK_top T gg)).sqrt
      rw [sum_congr rfl fun l hl => hq T l (mem_range.1 hl)] at h1
      exact h1.congr fun x => sqrt_two (rt_nonneg _) (norm_nonneg _)
    · have := ((tail_zero C).sqrt).const_mul 2
      rwa [Real.sqrt_zero, mul_zero] at this
    · filter_upwards [ht T] with x hx
      exact square_step hQ hx
  have hS0 : 0 ≤ S := ge_of_tendsto' hS fun T => sum_nonneg fun l _ => hq0 l
  have := key.pow 2
  rw [Real.sq_sqrt hS0] at this
  exact this.congr fun x => mul_pow _ _ _

end PairingMeasurements.Prof
