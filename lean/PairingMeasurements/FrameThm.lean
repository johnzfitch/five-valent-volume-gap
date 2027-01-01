/-
**The frame bound**, uniformly in the size of the sector.
-/
import PairingMeasurements.FrameConst

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

open Classical in
set_option maxHeartbeats 800000 in
/-- **The frame bound.** -/
theorem frame (al be Δ E : ℝ) (hbe : |be| ≤ al) (hE : 0 ≤ E) : ∃ (Y c ε : ℝ) (l n₀ : ℕ), 0 < Y ∧ 0 < c ∧ 0 < ε ∧ ∀ D P, Par al be Δ D → D.Sys (wgt D) P → n₀ ≤ D.n → ∀ L, |L - Real.log D.n| ≤ 1 → ∀ v,
    En D P L v ≤ E * nsq D v → ∑ i ∈ range D.n with isBad D.n l i, ‖v i‖ ^ 2 ≤ ε * nsq D v →
      c * L * nsq D v ≤ ∑ s ∈ range (⌊2 * Y * L / Real.pi⌋₊ + 1), ‖Tr D L v s‖ ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨Cw, c₁, C₁, K₁, cJ, CJ, θ, ε₁, η₀, Y, C₂, Cm, G, lam, μ, ε, k, K, l, hc⟩ := exists_cst al be Δ E hbe hE
  obtain ⟨hCw, hc₁, hcJ, hθ, hθ4, hε₁, hε₁8, hη₀, hη₀4, hη₀K, hK0, hY, dY, hC₂, hCm, hG, dG, hμ, hμ2, hlam, hμe, dl, hε, hε4, k1, k2, k3, k4, k5, k6, k7, hK₁η, w1, w2, w3, w4, w5⟩ := hc
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (Real.exp (1 + η₀ / θ))
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * al)
  refine ⟨Y, c₁ ^ 2 / 32 / (2 * G), ε, l, max 12 (max n₁ n₂), hY, by positivity, hε, fun D P hD h hn L hL v hv hb => ?_⟩
  have hn12 : 12 ≤ D.n := (le_max_left _ _).trans hn
  have hnn₁ : n₁ ≤ D.n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn₂ : n₂ ≤ D.n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < D.n := by exact_mod_cast (by omega : 0 < D.n)
  have hal : 2 * al < D.n := hn₂.trans_le (by exact_mod_cast hnn₂)
  have hlogn : 1 + η₀ / θ < Real.log D.n := by
    rw [Real.lt_log_iff_exp_lt hn0]; exact hn₁.trans_le (by exact_mod_cast hnn₁)
  obtain ⟨L1, L2⟩ := abs_le.1 hL
  have hLθ : η₀ / θ < L := by linarith
  have hL0 : 0 < L := lt_trans (by positivity) hLθ
  obtain ⟨R, S, η, hη, hLR, hη2, hηsq, hηsq2, hη4, hKk, hkη, hS, hS1, hS2, hSR, hSL⟩ := grid hθ hθ4 hη₀ hη₀4 hη₀K hLθ
  have hYS : ∀ s < S, |ys L s| ≤ Y ∧ (s : ℝ) ≤ 2 * Y * L / Real.pi := fun s hs => by
    have h1 : (s : ℝ) ≤ 2 * θ / η₀ * L := (by exact_mod_cast hs.le : (s : ℝ) ≤ S).trans hSL
    have h2 : 2 * Y * L / Real.pi = 2 * θ / η₀ * L := by rw [dY]; field_simp
    refine ⟨?_, by rw [h2]; exact h1⟩
    unfold ys
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc Real.pi * s ≤ Real.pi * (2 * θ / η₀ * L) := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = _ := by rw [dY]; ring
  obtain ⟨m, dm⟩ : ∃ x, x = D.n / 4 := ⟨_, rfl⟩
  obtain ⟨r₁, dr₁⟩ : ∃ x, x = ⌈lam / (2 ^ k * η)⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨r₂, dr₂⟩ : ∃ x, x = ⌊(Real.log (1 + (m : ℝ)) - 1) / (2 ^ k * η)⌋₊ := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := geometry (l := l) (r₁ := r₁) (r₂ := r₂) (lam := lam) hη hkη hn12 dm dr₁ hlam dr₂ dl hLR (by linarith)
  have hmn : m ≤ D.n := dm ▸ Nat.div_le_self _ _
  have hA : ∀ i < m, D.ell i ≤ D.A / 2 := fun i hi => by
    have : 2 * i ≤ D.n / 2 := by omega
    have h1 : (2 * i : ℝ) ≤ D.n / 2 := by
      have h2 : 4 * i ≤ D.n := by omega
      have h3 : (4 * i : ℝ) ≤ D.n := by exact_mod_cast h2
      linarith
    unfold Dat.ell Dat.A; rw [hD.al]; linarith
  set ζ := 2 ^ k * η with hζd
  have hζ : 0 < ζ := by positivity
  set I := lab m ζ r₁ r₂ with hId
  have hIm : ∀ i ∈ I, i < m ∧ lam ≤ Real.log (1 + (i : ℝ)) ∧ Real.log (1 + (i : ℝ)) + 1 ≤ Real.log (1 + (m : ℝ)) := fun i hi => by
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hi
    obtain ⟨c1, c2⟩ := (blk_iff hζ i _).1 rfl
    have d1 : (r₁ : ℝ) ≤ blk ζ i := by exact_mod_cast b2
    have d2 : (blk ζ i : ℝ) + 1 ≤ r₂ := by exact_mod_cast b3
    exact ⟨mem_range.1 b1, g2.trans ((mul_le_mul_of_nonneg_right d1 hζ.le).trans c1), by linarith [mul_le_mul_of_nonneg_right d2 hζ.le]⟩
  have hIμ : ∀ i ∈ I, 1 / (1 + (i : ℝ)) ≤ μ := fun i hi => by
    have hx : (0 : ℝ) < 1 + i := by positivity
    have := Real.exp_le_exp.2 (neg_le_neg (hIm i hi).2.1)
    rwa [Real.exp_neg, Real.exp_log hx, hμe, ← one_div] at this
  have hIn : I ⊆ range D.n := fun i hi => mem_range.2 ((hIm i hi).1.trans_le hmn)
  have hQ : 0 ≤ nsq D v := sum_nonneg fun _ _ => sq_nonneg _
  -- the step function
  obtain ⟨g, hg⟩ := variance (by exact_mod_cast hK0 : 0 < K) hζ hKk (I := I) (m := m) (fun i hi => ⟨by
    have hx : (0 : ℝ) < 1 + i := by positivity
    have b1 := hIμ i hi
    have b2 : 4 * Real.exp 1 / ζ ≤ 4 * Real.exp 1 / (2 ^ k * (η₀ / 2)) := div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hη2 (by positivity))
    have b3 := (mul_le_mul_of_nonneg_left b1 (show 0 ≤ 4 * Real.exp 1 / (2 ^ k * (η₀ / 2)) by positivity)).trans k6
    rw [mul_one_div, div_le_one hx] at b3
    exact b2.trans b3, (hIm i hi).2.2⟩) v
  have hJ : J m v ≤ (E + CJ) / cJ * nsq D v := by
    have := w3 D P hD h L (by linarith) m hmn hA v
    rw [div_mul_eq_mul_div, le_div_iff₀ hcJ]; linarith
  have hg' : ∑ i ∈ I, ‖v i - g (blk ζ i) * ee i‖ ^ 2 ≤ ε₁ * nsq D v := by
    refine hg.trans ((mul_le_mul_of_nonneg_left hJ (by positivity)).trans ?_)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right k4 hQ
  -- the mass
  have hsub : range D.n \ I ⊆ (range D.n).filter (isBad D.n l) := fun i hi => mem_filter.2 ⟨(mem_sdiff.1 hi).1, g4 i hi⟩
  have hb1 : ∑ i ∈ range D.n \ I, ‖v i‖ ^ 2 ≤ ε * nsq D v := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans hb
  have hb2 : ∑ i ∈ range D.n \ I, 1 / (1 + (i : ℝ)) ≤ l + 32 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (bad_sum (by omega))
  have hsplit : ∑ i ∈ range D.n \ I, ‖v i‖ ^ 2 + ∑ i ∈ I, ‖v i‖ ^ 2 = nsq D v := sum_sdiff hIn
  have hI2 : ∑ i ∈ I, ‖v i‖ ^ 2 ≤ nsq D v := by
    have : 0 ≤ ∑ i ∈ range D.n \ I, ‖v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hI1 : 3 / 4 * nsq D v ≤ ∑ i ∈ I, ‖v i‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hε4 hQ
    linarith
  -- the blocks, again
  have hrη : ∀ r, 2 ^ k * r₁ ≤ r → lam ≤ r * η := fun r hr => by
    have h1 : ((2 ^ k * r₁ : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
    push_cast at h1
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rw [hζd] at g2; linarith
  have hexp : ∀ x : ℝ, lam ≤ x → Real.exp (-x) ≤ η ^ 2 := fun x hx => ((Real.exp_le_exp.2 (neg_le_neg hx)).trans (hμe.le.trans hμ2)).trans hηsq2
  have hrm : ∀ r, r + 1 ≤ 2 ^ k * r₂ → (r + 1) * η ≤ Real.log (1 + (m : ℝ)) := fun r hr => by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ k * r₂ : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at h1
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rw [hζd] at g3; linarith
  have hsm : 2 * η ^ 2 ≤ η := by linarith [mul_le_mul_of_nonneg_left hη4 hη.le]
  have main := core (D := D) (m := m) (k := k) (g := g) (v := v) (Q := nsq D v) (ε₁ := ε₁) hη hLR hS hSR hS1 hS2 hθ (dr₁ ▸ Nat.succ_pos _ : 0 < r₁) g1 hc₁ hCw
    (fun r h1 h2 => (w2 D hD h.weight m hmn hA η hη hη4 r (hexp _ (hrη r h1))).1 (hrm r h2))
    (fun r h1 h2 => (w2 D hD h.weight m hmn hA η hη hη4 r (hexp _ (hrη r h1))).2 (by have := hrm (r + 1) h2; push_cast at this; exact this))
    (fun i hi => by rw [mul_one_div]; exact w1 D hD i (hi.trans_le hmn))
    (fun r h1 h2 => by have := (abs_le.1 (block_sum hη (hrm r h2))).2; linarith [hexp _ (hrη r h1)])
    (fun q h1 h2 => by
      have e1 : lam ≤ q * ζ := g2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hζ.le)
      have e2 : ((q : ℝ) + 1) * ζ ≤ Real.log (1 + (m : ℝ)) := by
        have : ((q : ℝ) + 1) ≤ r₂ := by exact_mod_cast h2
        linarith [mul_le_mul_of_nonneg_right this hζ.le]
      have := (abs_le.1 (block_sum hζ e2)).2
      have : η ≤ ζ := le_mul_of_one_le_left hη.le (one_le_pow₀ (by norm_num))
      linarith [hexp _ e1])
    (by linarith [mul_le_mul_of_nonneg_left hηsq (sq_nonneg K₁)]) hI1 hI2 hg' hε₁8
  have wave : ∑ s ∈ range S, ‖∑ i ∈ I, (Real.sin (Real.pi * s / L * Real.log (1 + (i : ℝ))) : ℂ) * (w0 D i * v i)‖ ^ 2 ≤
      3 * Real.exp (8 * Y ^ 2) * (∑ s ∈ range S, ‖Tr D L v s‖ ^ 2 + S * ((Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v)) := by
    have e : (S : ℝ) * ((Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v) = ∑ s ∈ range S, (Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v := by rw [sum_const, card_range, nsmul_eq_mul]
    rw [e, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨y1, -⟩ := hYS s (mem_range.1 hs)
    have := one_wave (y := ys L s) (Y := Y) (v := v) (A := nsq D v) hIn hC₂ hCw.le hCm.le hμ.le (w4 D hD.al hD.be _ y1) (w5 D hD _ y1)
      (fun i hi => by rw [mul_one_div]; exact w1 D hD i (mem_range.1 (hIn hi))) hIμ hb2 hb1 hI2 (by omega)
    have e2 : ∀ i : ℕ, 2 * ys L s * Real.log (1 + (i : ℝ)) = Real.pi * s / L * Real.log (1 + (i : ℝ)) := fun i => by unfold ys; field_simp
    simp only [e2] at this
    exact this
  have hfin : ∑ s ∈ range S, ‖Tr D L v s‖ ^ 2 ≤ ∑ s ∈ range (⌊2 * Y * L / Real.pi⌋₊ + 1), ‖Tr D L v s‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun s hs => mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hYS s (mem_range.1 hs)).2))) fun _ _ _ => sq_nonneg _
  refine le_trans ?_ hfin
  have hLQ : 0 ≤ L * nsq D v := by positivity
  have f1 := mul_le_mul_of_nonneg_right k1 hLQ
  have f2 := mul_le_mul_of_nonneg_right k2 hLQ
  have f3 := mul_le_mul_of_nonneg_right k5 hLQ
  have f4 := mul_le_mul_of_nonneg_right k7 hLQ
  have f5 : (S : ℝ) * ((Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v) ≤ 2 * θ / η₀ * L * ((Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v) := mul_le_mul_of_nonneg_right hSL (by positivity)
  have f6 := mul_le_mul_of_nonneg_left f5 hG.le
  set X := ∑ s ∈ range S, ‖Tr D L v s‖ ^ 2
  have f7 : c₁ ^ 2 / 32 / 2 * (L * nsq D v) ≤ G * X := by
    have g5 : c₁ ^ 2 / 32 * (L * nsq D v) ≤ G * X + G * (S * ((Cm * (l + 32) * ε + 2 * C₂ ^ 2 * Cw * μ) * nsq D v)) + (12 * Cw * (Real.exp (Real.pi * θ) - 1) ^ 2 * (L * nsq D v) + 3 * (Cw * ε₁) * (L * nsq D v)) := by
      have := mul_le_mul_of_nonneg_left wave (show (0 : ℝ) ≤ 3 by norm_num)
      rw [dG]
      linarith
    linarith
  rw [show c₁ ^ 2 / 32 / (2 * G) * L * nsq D v = c₁ ^ 2 / 32 / 2 * (L * nsq D v) / G by field_simp, div_le_iff₀ hG]
  linarith

end PairingMeasurements.Frame
