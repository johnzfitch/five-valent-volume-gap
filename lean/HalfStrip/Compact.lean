/-
Lemma 2.1 (`cells`) of "Four Outer Spins at Fixed Differences" (`patterns.tex`), compactness: a bounded sequence of finite graph vectors
has a subsequence whose inputs converge strongly and whose outputs converge weakly, and the limit is in the domain of the strip operator.

The weak limits `F`, `G` exist along a subsequence. The array of the finite vector is a double sum of its outputs and of its inputs times
the errors of the links; hence it converges at every point to the double primitive of `G - V F`. This gives all properties of the limit.
-/
import HalfStrip.CompactPrim

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- In an even case the last column has no source. -/
lemma last_col (h : Grids m dn lam c S o) (he : Even dn) {k : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNds (sq S o k) w) (I : ℕ) :
    w I (cN (S k) Real.pi) = 0 := by
  have h1 : MM (S k) ≤ iT (S k) Real.pi := by
    have h2 := iT_lt_add (S k) Real.pi
    rw [Real.cos_pi] at h2
    have : (MM (S k) : ℝ) < ((iT (S k) Real.pi + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : MM (S k) < iT (S k) Real.pi + 1 := by exact_mod_cast this
    omega
  have h2 : cN (S k) Real.pi = MM (S k) := min_eq_right (by omega)
  have h3 : S k % 2 = 0 := by
    obtain ⟨-, h4, h5, h6, -⟩ := h.family k
    obtain ⟨e, he⟩ := he
    rcases abs_cases (((o k 2 : ℕ) : ℤ) - (o k 3 : ℕ)) with a | a <;> rcases abs_cases (((o k 0 : ℕ) : ℤ) - (o k 1 : ℕ)) with b | b <;>
      omega
  rw [h2]
  refine hw _ _ fun hn => ?_
  have h4 := (mem_nds (sq_data h k).1).1 hn
  rw [sq_S] at h4
  have : MM (S k) = S k / 2 + 1 := rfl
  omega

/-- The compactness, given the weak limits along the sequence. -/
theorem compact_of_weak (hc : 0 < c) (h : Grids m dn lam c S o) {q : ℕ → H × H}
    (hq : ∀ k, q k ∈ finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3)) {B : ℝ} (hb : ∀ k, ‖q k‖ ≤ B) {F G : H}
    (hF : ∀ y, Tendsto (fun k => inner ℝ (q k).1 y) atTop (𝓝 (inner ℝ F y)))
    (hG : ∀ y, Tendsto (fun k => inner ℝ (q k).2 y) atTop (𝓝 (inner ℝ G y))) :
    InDomain m (dn / 2) lam c (Even dn) (F, G) ∧ Tendsto (fun k => (q k).1) atTop (𝓝 F) := by
  choose w hw hf hg using fun k => graph_arr (sq_data h k).1 (hq k)
  have hfB : ∀ k, ‖(q k).1‖ ≤ B := fun k => (norm_fst_le _).trans (hb k)
  have hgB : ∀ k, ‖(q k).2‖ ≤ B := fun k => (norm_snd_le _).trans (hb k)
  have hin : ∀ k, √(massD (sq S o k) (w k)) ≤ B := fun k => by
    rw [← norm_in (sq_data h k).1 (hw k) (hf k), Real.sqrt_sq (norm_nonneg _)]; exact hfB k
  have hout : ∀ k, et (sq S o k) (w k) ≤ B := fun k => by
    rw [← norm_out (sq_data h k).1 (sq_bpos k) (w k) (hg k)]; exact hgB k
  obtain ⟨hband, htail⟩ := band_seq hc h hw hin hout
  have hS : ∀ k, 1 ≤ S k := fun k => (sq_data h k).1.pos
  set V := potential m (dn / 2) lam c with hV
  have lim := fun {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht : t ≤ Real.pi) =>
    rect_lim hc h hw hf hg hband hfB hgB hF hG hs ht0 ht
  have hGi : ∀ s t, t ≤ Real.pi → IntegrableOn G (rect s t) := fun s t ht => by
    have h1 : (volume.restrict (rect s t)) univ < ⊤ := by
      rw [Measure.restrict_apply_univ, rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (rect s t)) := ⟨h1⟩
    exact ((Lp.memLp G).mono_measure (Measure.restrict_mono (rect_sub ht) le_rfl)).integrable (by norm_num)
  set K : ℝ × ℝ → ℝ := fun p => G p - F p * V p with hK
  have hKi : ∀ s, 0 < s → IntegrableOn K (qd s Real.pi) := fun s hs =>
    IntegrableOn.congr_set_ae ((hGi s _ le_rfl).sub (lim hs Real.pi_pos le_rfl).1) (qd_ae _ _)
  -- the arrays converge to twice the double primitive
  have hL : ∀ {s t : ℝ}, 0 < s → 0 < t → t ≤ Real.pi →
      Tendsto (fun k => w k (iS (S k) s + 1) (cN (S k) t)) atTop (𝓝 (2 * prim K (s, t))) := by
    intro s t hs ht0 ht
    obtain ⟨h1, h2⟩ := lim hs ht0 ht
    refine h2.trans (le_of_eq (congrArg 𝓝 ?_))
    unfold prim
    rw [setIntegral_congr_set (qd_ae s t), hK, integral_sub (hGi s t ht) h1]; ring
  have hptw : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => (q k).1 p) atTop (𝓝 (prim K p)) := by
    filter_upwards [ae_all_iff.2 hf, ae_restrict_mem meas_strip] with p h1 hp
    have h2 := (hL hp.1 hp.2.1 hp.2.2.le).div (in_lim hc h hp) two_ne_zero
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h2
    refine h2.congr fun k => ?_
    have h3 : cN (S k) p.2 = iT (S k) p.2 + 1 := min_eq_left (iT_lt (S k) hp.2.1 hp.2.2)
    simp only [Pi.div_apply]
    rw [h1 k, h3]; rfl
  have hbdd : ∀ T : ℝ, ∃ C, ∀ᶠ k in atTop, ∀ᵐ p ∂(volume.restrict strip), p ∈ bs T → |(q k).1 p| ≤ C := by
    intro T
    obtain ⟨E, hE, h1⟩ := hband ((Real.cosh T + 1) / 2)
    refine ⟨E * ((Real.cosh T + 1) / 2) ^ ((1 : ℝ) / 8), h1.mono fun k hk => ?_⟩
    filter_upwards [hf k] with p h2 h3
    have hκ := kp_pos (S k)
    have h4 : Real.cosh p.1 ≤ Real.cosh T := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos (show 0 < p.1 from h3.1.1), abs_of_pos (show 0 < T from h3.1.1.trans h3.1.2)]; exact h3.1.2.le)
    have h5 : ((iS (S k) p.1 + 1 : ℕ) : ℝ) ≤ (Real.cosh T + 1) / 2 * kp (S k) :=
      (row_le (hS k) p.1).trans (mul_le_mul_of_nonneg_right (by linarith) hκ.le)
    rw [h2]
    refine (inF_le (sq_data h k).1 (hw k) _ _).trans ((hk _ _ h5).trans (mul_le_mul_of_nonneg_left ?_ hE))
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hκ.le) ((div_le_iff₀ hκ).2 h5) (by norm_num)
  have htl : ∀ ε > 0, ∃ T₀ : ℝ, ∀ᶠ k in atTop, ∫ p in strip, (far T₀).indicator (fun p => (q k).1 p ^ 2) p ≤ ε := by
    intro ε hε
    obtain ⟨R, hR, h1⟩ := htail ε hε
    refine ⟨2 * R + 2, h1.mono fun k hk => le_trans ?_ hk⟩
    rw [← tail_in (sq_data h k).1 (hw k) R]
    have hκ := kp_pos (S k)
    refine integral_mono_ae ((sq_int _).indicator (meas_far _)) ?_ ?_
    · refine (sq_int (q k).1).mono' (meas_step (S k) fun j n =>
        if R * kap (sq S o k) < (j : ℝ) + 1 then inF (S k) (w k) j n ^ 2 else 0).aestronglyMeasurable ?_
      filter_upwards [hf k] with p h2
      rw [h2]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le_rfl
      · rw [norm_zero]; exact sq_nonneg _
    · filter_upwards [hf k, ae_restrict_mem meas_strip] with p h2 hp
      by_cases h3 : p ∈ far (2 * R + 2)
      · have h4 : 2 * R + 2 ≤ p.1 := h3.1
        have h5 := cosh_ge hp.1
        have h6 := iS_lt_add (S k) p.1
        have h7 : R * kap (sq S o k) < (iS (S k) p.1 : ℝ) + 1 := by
          change R * kp (S k) < _
          refine lt_of_le_of_lt ?_ h6
          have : R ≤ (Real.cosh p.1 - 1) / 2 := by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2 * R + 2) h4]
          nlinarith [mul_le_mul_of_nonneg_right this hκ.le]
        rw [indicator_of_mem h3, h2]
        exact (ite_eq_left h7).ge
      · rw [indicator_of_notMem h3]
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
  have hFL := weak_ae hfB hF hptw hbdd
  refine ⟨⟨prim K, prim_cont hKi, hFL, ?_, ?_, ?_, ?_, ?_⟩, strong_of_weak hfB hF hptw hbdd htl⟩
  · intro t _
    unfold prim; rw [qd_left le_rfl, setIntegral_empty, mul_zero]
  · intro s _
    unfold prim; rw [qd_right s le_rfl, setIntegral_empty, mul_zero]
  · intro he s hs
    rcases hs.eq_or_lt with rfl | hs
    · unfold prim; rw [qd_left le_rfl, setIntegral_empty, mul_zero]
    · have h1 := hL hs Real.pi_pos le_rfl
      simp_rw [last_col h he (hw _)] at h1
      have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
      linarith
  · obtain ⟨E, hE, h1⟩ := hband ((Real.cosh 1 + 1) / 2)
    have hrow : ∀ p ∈ closedStrip, p.1 ≤ 1 → |prim K p| ≤ E * p.1 ^ ((1 : ℝ) / 4) := by
      rintro ⟨s, t⟩ ⟨hs, ht0, ht⟩ hs1
      have hs : 0 ≤ s := hs
      have ht0 : 0 ≤ t := ht0
      have ht : t ≤ Real.pi := ht
      have hs1 : s ≤ 1 := hs1
      have hpos : 0 ≤ E * s ^ ((1 : ℝ) / 4) := by positivity
      rcases hs.eq_or_lt with rfl | hs
      · unfold prim; rw [qd_left le_rfl, setIntegral_empty, mul_zero, abs_zero]; exact hpos
      rcases ht0.eq_or_lt with rfl | ht0
      · unfold prim; rw [qd_right s le_rfl, setIntegral_empty, mul_zero, abs_zero]; exact hpos
      have h2 : Tendsto (fun k => ((iS (S k) s + 1 : ℕ) : ℝ) / kp (S k)) atTop (𝓝 ((Real.cosh s - 1) / 2)) := by
        have h3 := ((iS_ratio hc h s).add (Trial.inv_zero (MM_top hc h) 1)).div (kp_MM hc h) one_ne_zero
        rw [add_zero, div_one] at h3
        refine h3.congr fun k => ?_
        have := MM_pos' (S k); have := kp_pos (S k)
        simp only [Pi.div_apply]; push_cast; field_simp
      have h4 := ((h2.rpow_const (p := (1 : ℝ) / 8) (Or.inr (by norm_num))).const_mul E)
      have h5 := le_of_tendsto_of_tendsto (hL hs ht0 ht).abs h4 (h1.mono fun k hk => hk _ _ ((row_le (hS k) s).trans
        (mul_le_mul_of_nonneg_right (by
          have := Real.cosh_le_cosh.2 (show |s| ≤ |(1 : ℝ)| by rw [abs_of_pos hs, abs_one]; exact hs1)
          linarith) (kp_pos (S k)).le)))
      have h6 := mul_le_mul_of_nonneg_left (corner_pow hs hs1) hE
      rw [abs_mul, abs_two] at h5
      have := abs_nonneg (prim K (s, t))
      change |prim K (s, t)| ≤ E * s ^ ((1 : ℝ) / 4)
      linarith
    exact ⟨1 / 4, by norm_num, E, fun p hp => ⟨corner_of_row hE hrow hp, corner_of_row hE hrow hp⟩⟩
  · intro s t hs ht
    have e : (fun p => G p - V p * prim K p) =ᵐ[volume.restrict (qd s t)] K := by
      rw [Measure.restrict_congr_set (qd_ae s t)]
      refine (ae_restrict_of_ae_restrict_of_subset (rect_sub ht.2) hFL).mono fun p hp => ?_
      simp only [hK]; rw [hp]; ring
    refine ⟨?_, ?_⟩
    · have h1 : IntegrableOn K (qd s t) := (hKi (s + 1) (by linarith)).mono_set (qd_sub (by linarith) ht.2)
      exact h1.congr e.symm
    · exact congrArg (1 / 2 * ·) (integral_congr_ae e).symm

/-- **Lemma 2.1**, compactness: a sequence of finite graph vectors with bounded norms has a subsequence with strongly convergent inputs and
weakly convergent outputs, and the limit is in the domain. -/
theorem compactness (hc : 0 < c) (h : Grids m dn lam c S o) {q : ℕ → H × H}
    (hq : ∀ k, q k ∈ finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3)) (hb : ∃ C, ∀ k, ‖q k‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ p : H × H, InDomain m (dn / 2) lam c (Even dn) p ∧
      Tendsto (fun k => (q (ψ k)).1) atTop (𝓝 p.1) ∧ ∀ y, Tendsto (fun k => inner ℝ (q (ψ k)).2 y) atTop (𝓝 (inner ℝ p.2 y)) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨φ, hφ, F, hF⟩ := weak_sub (f := fun k => (q k).1) fun k => (norm_fst_le _).trans (hB k)
  obtain ⟨χ, hχ, G, hG⟩ := weak_sub (f := fun k => (q (φ k)).2) fun k => (norm_snd_le _).trans (hB _)
  have hψ : StrictMono (φ ∘ χ) := hφ.comp hχ
  have h' : Grids m dn lam c (S ∘ (φ ∘ χ)) (o ∘ (φ ∘ χ)) :=
    ⟨fun k => h.family _, h.large.comp hψ.tendsto_atTop, h.ratio.comp hψ.tendsto_atTop⟩
  obtain ⟨h1, h2⟩ := compact_of_weak hc h' (q := fun k => q (φ (χ k))) (fun k => hq _) (fun k => hB _)
    (fun y => (hF y).comp hχ.tendsto_atTop) hG
  exact ⟨φ ∘ χ, hψ, (F, G), h1, h2, hG⟩

end HalfStrip
