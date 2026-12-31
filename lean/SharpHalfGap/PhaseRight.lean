/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 3.1 at the right end: the functions `F, G`,
taken at `T = 2t/(1+t)` (`d = 1`) or `T = t²` (`d = 2`), `t = i/p`, satisfy the recurrence with finite `M`
up to `O(1/i² + 1/(i (p - i)))`.
-/
import SharpHalfGap.PhaseMoment
import SharpHalfGap.PhaseCoef

namespace SharpHalfGap

open Finset

/-- The variable of the right end, at the real site `s`. -/
noncomputable def tT (d M : ℕ) (s : ℝ) : ℝ :=
  if d = 1 then 2 * s / (M + 1 + s) else s ^ 2 / ((M : ℝ) + 1) ^ 2

/-- The resistance as a function of the site. -/
noncomputable def rS (d M : ℕ) (s : ℝ) : ℝ :=
  if d = 1 then 1 / s + 1 / (M + 1 - s) else 1 / s + s / (((M : ℝ) + 1) ^ 2 - s ^ 2)

/-- The mass as a function of the site. -/
noncomputable def mS (d M : ℕ) (s : ℝ) : ℝ := if d = 1 then 1 / s - 1 / (M + 1 + s) else 1 / s

/-- `F` at the site `s`. -/
noncomputable def ffS (d M : ℕ) (w s : ℝ) : ℝ := fF (w / d) (tT d M s)

/-- `G` at the site `s`. -/
noncomputable def ggS (d M : ℕ) (w s : ℝ) : ℝ := gG (w / d) (tT d M s)

variable {d M : ℕ} {w s K : ℝ} {C : ℂ}

lemma tT_mem (h0 : 0 < s) (h1 : s ≤ M + 1) : 0 < tT d M s ∧ tT d M s ≤ 1 ∧
    1 - tT d M s ≤ 2 * (M + 1 - s) / (M + 1) := by
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  unfold tT
  split_ifs
  · refine ⟨by positivity, by rw [div_le_one (by positivity)]; linarith, ?_⟩
    have e : 1 - 2 * s / (M + 1 + s) = (M + 1 - s) / (M + 1 + s) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hp]
    nlinarith
  · refine ⟨by positivity, by rw [div_le_one (by positivity)]; gcongr, ?_⟩
    have e : 1 - s ^ 2 / ((M : ℝ) + 1) ^ 2 = (M + 1 - s) * (M + 1 + s) / (M + 1) ^ 2 := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) hp]
    have : 0 ≤ (M + 1 - s) * (M + 1 - s) * (M + 1) := by
      have : 0 ≤ (M : ℝ) + 1 - s := by linarith
      positivity
    nlinarith

lemma tT_lt (h0 : 0 < s) (h1 : s < M + 1) : tT d M s < 1 := by
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  unfold tT
  split_ifs
  · rw [div_lt_one (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; gcongr

lemma ffS_deriv (hd : d = 1 ∨ d = 2) (hw : 0 ≤ w) (h0 : 0 < s) (h1 : s < M + 1) :
    HasDerivAt (ffS d M w) (w * rS d M s * ggS d M w s) s ∧
      HasDerivAt (ggS d M w) (-(w * mS d M s * ffS d M w s)) s := by
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨t0, -, -⟩ := tT_mem (d := d) h0 h1.le
  have t1 := tT_lt (d := d) h0 h1
  have hr : 0 ≤ w / d := by positivity
  have hF := fF_deriv hr t0 t1
  have hG := gG_deriv hr t0 (t1.trans one_lt_two)
  have h2 : (M : ℝ) + 1 - s ≠ 0 := by linarith
  have h3 : (M : ℝ) + 1 + s ≠ 0 := by positivity
  have h4 : ((M : ℝ) + 1) ^ 2 - s ^ 2 ≠ 0 := by
    have : ((M : ℝ) + 1) ^ 2 - s ^ 2 = (M + 1 - s) * (M + 1 + s) := by ring
    rw [this]; exact mul_ne_zero h2 h3
  rcases hd with rfl | rfl
  · have hT : HasDerivAt (tT 1 M) (2 * (M + 1) / (M + 1 + s) ^ 2) s := by
      have := ((hasDerivAt_id s).const_mul 2).div ((hasDerivAt_id s).const_add ((M : ℝ) + 1)) h3
      have hfun : tT 1 M = (fun y : ℝ => 2 * id y) / fun x => (M : ℝ) + 1 + id x := by
        funext x; rw [tT, ite_eq_left rfl]; rfl
      rw [hfun]
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    have e1 : 1 - tT 1 M s = (M + 1 - s) / (M + 1 + s) := by
      rw [tT, ite_eq_left rfl]; field_simp; ring
    have e2 : tT 1 M s = 2 * s / (M + 1 + s) := by rw [tT, ite_eq_left rfl]
    constructor
    · refine HasDerivAt.congr_deriv (f := ffS 1 M w) (hF.comp s hT) ?_
      rw [e1, e2, rS, ite_eq_left rfl, ggS, e2]; push_cast; field_simp; ring
    · refine HasDerivAt.congr_deriv (f := ggS 1 M w) (hG.comp s hT) ?_
      rw [e2, mS, ite_eq_left rfl, ffS, e2]; push_cast; field_simp; ring
  · have hT : HasDerivAt (tT 2 M) (2 * s / (M + 1) ^ 2) s := by
      have := (hasDerivAt_pow 2 s).div_const (((M : ℝ) + 1) ^ 2)
      have hfun : tT 2 M = fun x : ℝ => x ^ 2 / ((M : ℝ) + 1) ^ 2 := by
        funext x; rw [tT, ite_eq_right (by norm_num)]
      rw [hfun]
      refine this.congr_deriv ?_
      push_cast; ring
    have e1 : 1 - tT 2 M s = ((M + 1) ^ 2 - s ^ 2) / (M + 1) ^ 2 := by
      rw [tT, ite_eq_right (by norm_num)]; field_simp
    have e2 : tT 2 M s = s ^ 2 / (M + 1) ^ 2 := by rw [tT, ite_eq_right (by norm_num)]
    constructor
    · refine HasDerivAt.congr_deriv (f := ffS 2 M w) (hF.comp s hT) ?_
      rw [e1, e2, rS, ite_eq_right (by norm_num), ggS, e2]; push_cast; field_simp; ring
    · refine HasDerivAt.congr_deriv (f := ggS 2 M w) (hG.comp s hT) ?_
      rw [e2, mS, ite_eq_right (by norm_num), ffS, e2]; push_cast; field_simp

lemma rS_site {i : ℕ} (hi : i < M) : rS d M (i + 1) = phRho d M i := by
  have h0 := sub_pos' hi
  have e : (M : ℝ) + 1 - (i + 1) = M - i := by ring
  have e2 : ((M : ℝ) + 1) ^ 2 - (i + 1) ^ 2 = (M - i) * (M + 2 + i) := by ring
  unfold rS phRho
  rw [e, e2]
  split_ifs <;> field_simp <;> ring

/-- Bounds for the coefficient functions on one cell. -/
lemma rS_bounds {i : ℕ} (hi0 : 1 ≤ i) (hi : i < M) (h1 : i ≤ s) (h2 : s ≤ i + 1) :
    (0 ≤ rS d M s ∧ rS d M s ≤ 1 / i + 1 / (M + 1 - s)) ∧
      |rS d M s - phRho d M i| ≤ 1 / (i : ℝ) ^ 2 + 1 / ((M - i) * (M + 1 - s)) ∧
      (0 ≤ mS d M s ∧ mS d M s ≤ 1 / i) ∧ |mS d M s - phMu d M i| ≤ 2 / (i : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hM := sub_pos' hi
  have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < (M : ℝ) + 1 - s := by linarith
  have hs2 : 0 < (M : ℝ) + 1 + s := by linarith
  have q0 : 1 / s ≤ 1 / (i : ℝ) := one_div_le_one_div_of_le (by linarith) h1
  have q1 : 0 < 1 / s := by positivity
  have q2 : |1 / s - 1 / ((i : ℝ) + 1)| ≤ 1 / (i : ℝ) ^ 2 := by
    have a1 : 1 / ((i : ℝ) + 1) ≤ 1 / s := one_div_le_one_div_of_le hs0 h2
    rw [abs_of_nonneg (by linarith)]
    have a2 : 1 / (i : ℝ) - 1 / (i + 1) = 1 / (i * (i + 1)) := by field_simp; ring
    have a3 : 1 / ((i : ℝ) * (i + 1)) ≤ 1 / (i : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  have fac : ((M : ℝ) + 1) ^ 2 - s ^ 2 = (M + 1 - s) * (M + 1 + s) := by ring
  rw [← rS_site (d := d) hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rS
    split_ifs
    · exact ⟨by positivity, by linarith⟩
    · rw [fac]
      refine ⟨by positivity, add_le_add q0 ?_⟩
      rw [div_le_div_iff₀ (by positivity) hs1]
      nlinarith
  · unfold rS
    split_ifs
    · have e : 1 / s + 1 / ((M : ℝ) + 1 - s) - (1 / (i + 1) + 1 / (M + 1 - (i + 1))) =
          (1 / s - 1 / (i + 1)) - (i + 1 - s) / ((M - i) * (M + 1 - s)) := by
        have : (M : ℝ) + 1 - (i + 1) ≠ 0 := by linarith
        have : (M : ℝ) - i ≠ 0 := hM.ne'
        rw [show (M : ℝ) + 1 - (i + 1) = M - i by ring]
        field_simp; ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add q2 ?_)
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      gcongr; linarith
    · have e : 1 / s + s / (((M : ℝ) + 1) ^ 2 - s ^ 2) - (1 / (i + 1) + (i + 1) / ((M + 1) ^ 2 - (i + 1) ^ 2)) =
          (1 / s - 1 / (i + 1)) - (i + 1 - s) * ((M + 1) ^ 2 + s * (i + 1)) /
            ((M - i) * (M + 1 - s) * ((M + 1 + s) * (M + 2 + i))) := by
        rw [fac, show ((M : ℝ) + 1) ^ 2 - (i + 1) ^ 2 = (M - i) * (M + 2 + i) by ring]
        have : (M : ℝ) - i ≠ 0 := hM.ne'
        have : (M : ℝ) + 1 - s ≠ 0 := hs1.ne'
        field_simp; ring
      have hx : 0 ≤ (i : ℝ) + 1 - s := by linarith
      rw [e]
      refine (abs_sub _ _).trans (add_le_add q2 ?_)
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (M + 1) ^ 2 + s * ((i : ℝ) + 1) ≤ (M + 1 + s) * (M + 2 + i) := by nlinarith
      have h6 : ((i : ℝ) + 1 - s) * ((M + 1) ^ 2 + s * (i + 1)) ≤ 1 * ((M + 1 + s) * (M + 2 + i)) :=
        mul_le_mul (by linarith) h5 (by positivity) zero_le_one
      calc _ ≤ 1 * ((M + 1 + s) * (M + 2 + i)) * ((M - i) * (M + 1 - s)) := by gcongr
        _ = _ := by ring
  · unfold mS
    split_ifs
    · have a1 : 1 / ((M : ℝ) + 1 + s) ≤ 1 / s := one_div_le_one_div_of_le hs0 (by linarith)
      have a2 : 0 < 1 / ((M : ℝ) + 1 + s) := by positivity
      exact ⟨by linarith, by linarith⟩
    · exact ⟨q1.le, q0⟩
  · unfold mS phMu
    split_ifs
    · have e : 1 / s - 1 / ((M : ℝ) + 1 + s) - (M + 1) / ((i + 1) * (M + 2 + i)) =
          (1 / s - 1 / (i + 1)) - (i + 1 - s) / ((M + 1 + s) * (M + 2 + i)) := by field_simp; ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add q2 ?_).trans (le_of_eq (by ring : 1 / (i : ℝ) ^ 2 + 1 / (i : ℝ) ^ 2 = _)))
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      refine div_le_div₀ zero_le_one (by linarith) (by positivity) ?_
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    · have a1 : (2 * (i : ℝ) + 3) / (2 * ((i + 1) * (i + 2))) ≤ 1 / (i + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have a2 : 1 / ((i : ℝ) + 1) ≤ 1 / s := one_div_le_one_div_of_le hs0 h2
      have a3 : 1 / (i : ℝ) - (2 * i + 3) / (2 * ((i + 1) * (i + 2))) ≤ 2 / (i : ℝ) ^ 2 := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (i : ℝ) := by linarith
        ring_nf
        nlinarith [pow_nonneg this 2, pow_nonneg this 3]
      rw [abs_of_nonneg (by linarith)]
      linarith

lemma mvt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ Set.Icc a b, f b - f a = f' x * (b - a) := by
  obtain ⟨x, hx, h1⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx => (h x hx).continuousAt.continuousWithinAt) fun x hx => h x ⟨hx.1.le, hx.2.le⟩
  refine ⟨x, ⟨hx.1.le, hx.2.le⟩, ?_⟩
  rw [h1, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]

/-- A change bounded by the derivative, inside a cell. -/
lemma mvt_le {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (h1 : b ≤ a + 1)
    (h : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hB : ∀ x ∈ Set.Icc a b, |f' x| ≤ B) :
    |f b - f a| ≤ B := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans (hB a ⟨le_rfl, le_rfl⟩)
  · obtain ⟨x, hx, e⟩ := mvt hab h
    rw [e, abs_mul, abs_of_pos (sub_pos.2 hab)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (hB x hx)

/-- **The residuals.** -/
theorem residual (hd : d = 1 ∨ d = 2) {W : ℝ} (hw : 0 ≤ w) (hwW : w ≤ W) (h : RightData (w / d) K C)
    {i : ℕ} (hi0 : 1 ≤ i) (hi : i < M) :
    |ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i| +
      |ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1)| ≤
      8 * K * (1 + W) ^ 2 * (1 / (i : ℝ) ^ 2 + 1 / (i * (M - i))) := by
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi0
  have hi00 : (0 : ℝ) < i := by linarith
  have hM := sub_pos' hi
  have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
  have hW : 0 ≤ W := hw.trans hwW
  have hK := h.hK
  have hK0 : 0 < K := by linarith
  have hF : ∀ s ∈ Set.Icc (i : ℝ) (i + 1), |ffS d M w s| ≤ K := fun s hs => by
    obtain ⟨t0, t1, -⟩ := tT_mem (d := d) (M := M) (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    exact h.hF _ t0 t1
  have hG : ∀ s ∈ Set.Icc (i : ℝ) (i + 1), |ggS d M w s| ≤ 2 * K / (M + 1) * (M + 1 - s) := fun s hs => by
    obtain ⟨t0, t1, t2⟩ := tT_mem (d := d) (M := M) (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    refine (h.hG _ t0 t1).trans ((mul_le_mul_of_nonneg_left t2 hK0.le).trans (le_of_eq (by ring)))
  have hG' : ∀ s ∈ Set.Icc (i : ℝ) (i + 1), |ggS d M w s| ≤ K := fun s hs => by
    obtain ⟨t0, t1, -⟩ := tT_mem (d := d) (M := M) (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    exact h.G_le t0 t1
  have hder := fun s (hs : s ∈ Set.Icc (i : ℝ) (i + 1)) =>
    ffS_deriv (d := d) (M := M) (w := w) (s := s) hd hw (by linarith [hs.1]) (by linarith [hs.2])
  have hb := fun s (hs : s ∈ Set.Icc (i : ℝ) (i + 1)) => rS_bounds (d := d) (M := M) hi0 hi hs.1 hs.2
  have hp1 : 1 / ((M : ℝ) + 1) ≤ 1 / i := one_div_le_one_div_of_le hi00 (by linarith)
  -- the derivatives on the cell
  have dF : ∀ s ∈ Set.Icc (i : ℝ) (i + 1), |w * rS d M s * ggS d M w s| ≤ 3 * W * K / i := fun s hs => by
    obtain ⟨⟨a1, a2⟩, -⟩ := hb s hs
    have hs1 : 0 < (M : ℝ) + 1 - s := by linarith [hs.2]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ w * (1 / i + 1 / (M + 1 - s)) * |ggS d M w s| := by gcongr
      _ = w * (1 / i * |ggS d M w s| + 1 / (M + 1 - s) * |ggS d M w s|) := by ring
      _ ≤ W * (1 / i * K + 1 / (M + 1 - s) * (2 * K / (M + 1) * (M + 1 - s))) := by
          gcongr
          · exact hG' s hs
          · exact hG s hs
      _ = W * (1 / i * K + 2 * K * (1 / (M + 1))) := by field_simp
      _ ≤ W * (1 / i * K + 2 * K * (1 / i)) := by gcongr
      _ = _ := by ring
  have dG : ∀ s ∈ Set.Icc (i : ℝ) (i + 1), |-(w * mS d M s * ffS d M w s)| ≤ W * K / i := fun s hs => by
    obtain ⟨-, -, ⟨a1, a2⟩, -⟩ := hb s hs
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ W * (1 / i) * K := by
          gcongr
          exact hF s hs
      _ = _ := by ring
  have hii : (i : ℝ) < i + 1 := by linarith
  have mem0 : (i : ℝ) ∈ Set.Icc (i : ℝ) (i + 1) := ⟨le_rfl, hii.le⟩
  have mem1 : (i : ℝ) + 1 ∈ Set.Icc (i : ℝ) (i + 1) := ⟨hii.le, le_rfl⟩
  -- the first residual
  have r1 : |ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i| ≤
      W * (K / i ^ 2 + 2 * K * (1 / (i * (M - i))) + (1 / i + 1 / (M - i)) * (W * K / i)) := by
    obtain ⟨x, hx, e⟩ := mvt hii fun s hs => (hder s hs).1
    obtain ⟨-, b1, -⟩ := hb x hx
    have hx1 : 0 < (M : ℝ) + 1 - x := by linarith [hx.2]
    have b2 : |ggS d M w x - ggS d M w i| ≤ W * K / i :=
      mvt_le hx.1 hx.2 (fun s hs => (hder s ⟨hs.1, hs.2.trans hx.2⟩).2)
        fun s hs => dG s ⟨hs.1, hs.2.trans hx.2⟩
    have b3 : 0 ≤ phRho d M i ∧ phRho d M i ≤ 1 / i + 1 / (M - i) := by
      have a := (hb _ mem1).1
      rw [rS_site hi, show (M : ℝ) + 1 - (i + 1) = M - i by ring] at a
      exact a
    have e2 : ffS d M w (i + 1) - ffS d M w i - w * phRho d M i * ggS d M w i =
        w * ((rS d M x - phRho d M i) * ggS d M w x + phRho d M i * (ggS d M w x - ggS d M w i)) := by
      rw [e]; ring
    rw [e2, abs_mul, abs_of_nonneg hw]
    have c1 : |(rS d M x - phRho d M i) * ggS d M w x| ≤ K / i ^ 2 + 2 * K * (1 / (i * (M - i))) := by
      rw [abs_mul]
      calc _ ≤ (1 / (i : ℝ) ^ 2 + 1 / ((M - i) * (M + 1 - x))) * |ggS d M w x| := by gcongr
        _ = 1 / (i : ℝ) ^ 2 * |ggS d M w x| + 1 / ((M - i) * (M + 1 - x)) * |ggS d M w x| := by ring
        _ ≤ 1 / (i : ℝ) ^ 2 * K + 1 / ((M - i) * (M + 1 - x)) * (2 * K / (M + 1) * (M + 1 - x)) := by
            gcongr
            · exact hG' x hx
            · exact hG x hx
        _ = K / i ^ 2 + 2 * K * (1 / (M + 1) * (1 / (M - i))) := by field_simp
        _ ≤ K / i ^ 2 + 2 * K * (1 / i * (1 / (M - i))) := by gcongr
        _ = _ := by field_simp
    have c2 : |phRho d M i * (ggS d M w x - ggS d M w i)| ≤ (1 / i + 1 / (M - i)) * (W * K / i) := by
      rw [abs_mul, abs_of_nonneg b3.1]
      have := b3.2
      gcongr
    refine mul_le_mul hwW ((abs_add_le _ _).trans (add_le_add c1 c2)) (abs_nonneg _) hW
  -- the second residual
  have r2 : |ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1)| ≤
      W * (2 * K / i ^ 2 + 1 / i * (3 * W * K / i)) := by
    obtain ⟨x, hx, e⟩ := mvt hii fun s hs => (hder s hs).2
    obtain ⟨-, -, ⟨a1, a2⟩, b1⟩ := hb x hx
    have b2 : |ffS d M w (i + 1) - ffS d M w x| ≤ 3 * W * K / i :=
      mvt_le hx.2 (by linarith [hx.1]) (fun s hs => (hder s ⟨hx.1.trans hs.1, hs.2⟩).1)
        fun s hs => dF s ⟨hx.1.trans hs.1, hs.2⟩
    have e2 : ggS d M w (i + 1) - ggS d M w i + w * phMu d M i * ffS d M w (i + 1) =
        w * (mS d M x * (ffS d M w (i + 1) - ffS d M w x) - (mS d M x - phMu d M i) * ffS d M w (i + 1)) := by
      rw [e]; ring
    rw [e2, abs_mul, abs_of_nonneg hw]
    refine mul_le_mul hwW ?_ (abs_nonneg _) hW
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a1, add_comm]
    refine add_le_add ?_ (mul_le_mul a2 b2 (abs_nonneg _) (by positivity))
    calc _ ≤ 2 / (i : ℝ) ^ 2 * K := mul_le_mul b1 (hF _ mem1) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (add_le_add r1 r2).trans ?_
  have x0 : 0 < 1 / (i : ℝ) ^ 2 := by positivity
  have y0 : 0 < 1 / ((i : ℝ) * (M - i)) := by positivity
  have e : W * (K / i ^ 2 + 2 * K * (1 / (i * (M - i))) + (1 / i + 1 / (M - i)) * (W * K / i)) +
      W * (2 * K / i ^ 2 + 1 / i * (3 * W * K / i)) =
      K * (W * (3 + 4 * W)) * (1 / (i : ℝ) ^ 2) + K * (W * (2 + W)) * (1 / (i * (M - i))) := by
    field_simp; ring
  rw [e, mul_add (8 * K * (1 + W) ^ 2)]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ x0.le) (mul_le_mul_of_nonneg_right ?_ y0.le)
  · have : W * (3 + 4 * W) ≤ 8 * (1 + W) ^ 2 := by nlinarith
    calc _ ≤ K * (8 * (1 + W) ^ 2) := by gcongr
      _ = _ := by ring
  · have : W * (2 + W) ≤ 8 * (1 + W) ^ 2 := by nlinarith
    calc _ ≤ K * (8 * (1 + W) ^ 2) := by gcongr
      _ = _ := by ring

end SharpHalfGap
