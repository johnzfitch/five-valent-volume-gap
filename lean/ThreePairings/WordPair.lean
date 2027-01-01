/-
"The Three Pairings on One State", Section 3: `1_{X₃₄ ≤ c} ψ = (1 - 1_{X₂₃ ≤ 1 - c}) ψ + o(1)` (`complement`), and with it the theorem for the
half lines of the side pairs; a complementary pair inherits the theorem (`Base.transfer`).
-/
import ThreePairings.WordBase
import ThreePairings.WordOver

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

lemma base_zero : Base V 0 := fun s c => by
  refine small_zero.mono (Eventually.of_forall fun b ψ _ => le_of_eq ?_)
  change ‖G S d b 0 (le s) (G S d b 0 (le c) ψ) - _‖ = 0
  rw [G_mul, sub_eq_zero.2, norm_zero]; rfl

lemma G_herm (b : ℕ) (k : Fin 6) (c : ℝ) (v w : Sp (spins S d b)) : inner ℂ (G S d b k (le c) v) w = inner ℂ v (G S d b k (le c) w) := by
  rw [G, inner_act]
  refine congrArg (fun B => inner ℂ v (toEuclideanLin B w)) ?_
  unfold F
  rw [pairFun_conjTranspose]
  refine congrArg _ (funext fun l => ?_)
  rcases le_or_gt (observable (spins S d b) (bigM d b) k l) c with h | h
  · rw [le_of_le h]; simp
  · rw [le_of_lt h]; simp

/-- The band argument. -/
theorem complement (h : UniformOn S d V) (c : ℝ) : Small V fun b ψ => ‖ψ - G S d b 0 (le (1 - c)) ψ - G S d b 1 (le c) ψ‖ := by
  intro ε hε
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  set r := η ^ 2 / 8 with hr
  have hr0 : 0 < r := by positivity
  filter_upwards [short h (k := 0) (by simp) (u := 1 - c - r) (v := 1 - c) (by linarith) hη0 (by nlinarith),
    mass h (k := 0) (by simp) (1 - c - r) hr0, mass h (k := 1) (by simp) c hr0,
    over_side (S := S) (d := d) (u := 1 - c - r) (v := c) (by linarith) hr0] with b h1 h2 h3 h4 ψ hψ
  have hn := (h.inv b ψ hψ).2
  set p := G S d b 0 (le (1 - c - r)) ψ with hp
  set q := G S d b 1 (le c) ψ with hq
  have e1 : ‖ψ - p - q‖ ^ 2 = 1 - ‖p‖ ^ 2 - ‖q‖ ^ 2 + 2 * (inner ℂ p q).re := by
    have i1 : (inner ℂ ψ p).re = ‖p‖ ^ 2 := by rw [hp, G_sq_le, Complex.ofReal_re]
    have i2 : (inner ℂ ψ q).re = ‖q‖ ^ 2 := by rw [hq, G_sq_le, Complex.ofReal_re]
    have i3 : (inner ℂ (ψ - p) q).re = (inner ℂ ψ q).re - (inner ℂ p q).re := by rw [inner_sub_left, Complex.sub_re]
    have i4 := @norm_sub_sq ℂ _ _ _ _ (ψ - p) q
    have i5 := @norm_sub_sq ℂ _ _ _ _ ψ p
    simp only [RCLike.re_to_complex] at i4 i5
    rw [i4, i5, i3, i1, i2, hn]; ring
  have e2 : (inner ℂ p q).re ≤ r := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hq, ← G_herm, ← inner_conj_symm, RCLike.norm_conj]
    have h5 := h4 ψ
    rw [hn, mul_one] at h5
    exact (norm_inner_le_norm _ _).trans (by rw [hn, one_mul]; exact h5)
  have h5 := (abs_le.1 (h2 ψ hψ)).1
  have h6 := (abs_le.1 (h3 ψ hψ)).1
  have h7 := clip_sub_le (show 1 - c - r ≤ 1 - c by linarith)
  rw [clip_one_sub] at h7
  have h8 : ‖ψ - p - q‖ ≤ η := by
    refine le_of_sq_le_sq ?_ hη0.le
    rw [e1]
    nlinarith
  have h9 := h1 ψ hψ
  rw [G_sub] at h9
  have : ψ - G S d b 0 (le (1 - c)) ψ - q = (ψ - p - q) - (G S d b 0 (le (1 - c)) ψ - p) := by abel
  rw [this]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The theorem for the pair 34. -/
theorem base_one (h : UniformOn S d V) : Base V 1 := by
  intro s x
  have h1 := complement h (1 - x)
  have h2 := complement h s
  have h3 := complement h (min s (1 - x))
  -- the exact function and the one from the three complements differ at one point
  have h4 := small_point h (k := 0) (by simp) (f := fun t => (le (1 - min s (1 - x)) t - le (1 - s) t) - le s (1 - t) * le x t) (C := 3) (c := 1 - s)
    (by norm_num) (fun t _ => by
      refine (norm_sub_le _ _).trans ?_
      have e1 := (norm_sub_le (le (1 - min s (1 - x)) t) (le (1 - s) t))
      have e2 : ‖le s (1 - t) * le x t‖ ≤ 1 := by
        rw [norm_mul]; exact (mul_le_mul (norm_le_le _ _) (norm_le_le _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
      linarith [norm_le_le (1 - min s (1 - x)) t, norm_le_le (1 - s) t]) (fun t _ hne => by
      rcases lt_or_gt_of_ne hne with h5 | h5
      · rw [le_of_le h5.le, le_of_le (show t ≤ 1 - min s (1 - x) by linarith [min_le_left s (1 - x)]), le_of_lt (show s < 1 - t by linarith)]; simp
      · rw [le_of_lt h5, le_of_le (show 1 - t ≤ s by linarith)]
        rcases le_or_gt t x with h6 | h6
        · rw [le_of_le h6, le_of_le (by linarith [min_le_right s (1 - x)])]; simp
        · rw [le_of_lt h6, le_of_lt]; · simp
          rcases min_cases s (1 - x) with h7 | h7 <;> linarith)
  refine (((h1.add h2).add h3).add h4).mono ?_
  filter_upwards [fine_ev S d] with b hb ψ hψ
  rw [show 1 - (1 - x) = x by ring]
  change ‖G S d b 1 (le s) (G S d b 0 (le x) ψ) - G S d b 0 (fun t => le s (1 - t) * le x t) ψ‖ ≤ _
  have e4 : G S d b 0 (fun t => (le (1 - min s (1 - x)) t - le (1 - s) t) - le s (1 - t) * le x t) ψ =
      G S d b 0 (le (1 - min s (1 - x))) ψ - G S d b 0 (le (1 - s)) ψ - G S d b 0 (fun t => le s (1 - t) * le x t) ψ := by
    rw [← G_sub, ← G_sub]; rfl
  have e5 : G S d b 1 (le s) (G S d b 1 (le (1 - x)) ψ) = G S d b 1 (le (min s (1 - x))) ψ := by rw [G_mul, le_mul]
  have e6 := hb.le_const (k := 1) zero_le_one (fun t _ => norm_le_le s t) (ψ - G S d b 0 (le x) ψ - G S d b 1 (le (1 - x)) ψ)
  rw [one_mul, map_sub, map_sub, e5] at e6
  rw [e4]
  set a1 := G S d b 1 (le s) ψ
  set a2 := G S d b 1 (le s) (G S d b 0 (le x) ψ)
  set a3 := G S d b 1 (le (min s (1 - x))) ψ
  set a4 := G S d b 0 (fun t => le s (1 - t) * le x t) ψ
  set a5 := G S d b 0 (le (1 - min s (1 - x))) ψ
  set a6 := G S d b 0 (le (1 - s)) ψ
  have : a2 - a4 = -(a1 - a2 - a3) - (ψ - a6 - a1) + (ψ - a5 - a3) + (a5 - a6 - a4) := by abel
  rw [this]
  have f1 := norm_add_le (-(a1 - a2 - a3) - (ψ - a6 - a1) + (ψ - a5 - a3)) (a5 - a6 - a4)
  have f2 := norm_add_le (-(a1 - a2 - a3) - (ψ - a6 - a1)) (ψ - a5 - a3)
  have f3 := norm_sub_le (-(a1 - a2 - a3)) (ψ - a6 - a1)
  rw [norm_neg] at f3
  linarith

/-- The complementary pair of outer spins inherits the theorem, since its spin differs by at most a constant. -/
theorem Base.transfer (h : UniformOn S d V) {k k' : Fin 6} (hc : Compl k k') (hl : law k' = law k) (hk : Base V k) : Base V k' := by
  intro s x
  rw [hl]
  refine Small.approx fun ε hε => ⟨_, hk s x, ?_⟩
  obtain ⟨δ, hδ, h1, -⟩ := thin h hk s x (half_pos hε)
  filter_upwards [h1, fine_ev S d, sep (S := S) (d := d) hc (show s < s + δ by linarith), sep (S := S) (d := d) hc.symm (show s - δ < s by linarith)]
    with b h2 hb h3 h4 ψ hψ
  set φ := G S d b 0 (le x) ψ with hφ
  have hφi : φ ∈ invariantSpace (spins S d b) := G_mem b 0 _ (h.inv b ψ hψ).1
  set m := G S d b k (le (s + δ) - le (s - δ)) φ with hm
  have h5 := h2 ψ hψ
  -- `φ` is the sum of the parts below, near and above `s`
  have e0 : φ = G S d b k (le (s - δ)) φ + m + G S d b k (gt (s + δ)) φ := by
    rw [hm, ← G_add, ← G_add]
    conv_lhs => rw [← G_one b k φ]
    congr 2; unfold gt; abel
  have e1 : G S d b k' (le s) φ = G S d b k (le (s - δ)) φ + G S d b k' (le s) m := by
    have e2 := h4 φ hφi
    rw [G_comm hc] at e2
    unfold gt at e2
    rw [G_sub, G_one, sub_eq_zero] at e2
    conv_lhs => rw [e0]
    rw [map_add, map_add, h3 φ hφi, add_zero, ← e2]
  have e3 : G S d b k (le s) φ = G S d b k (le (s - δ)) φ + G S d b k (le s) m := by
    rw [hm, G_mul, ← G_add]
    refine hb.congr (fun t _ => ?_) φ
    rw [Pi.add_apply, Pi.sub_apply]
    rcases le_or_gt t (s - δ) with h6 | h6
    · rw [le_of_le h6, le_of_le (show t ≤ s by linarith), le_of_le (show t ≤ s + δ by linarith)]; simp
    rcases le_or_gt t s with h7 | h7
    · rw [le_of_lt h6, le_of_le h7, le_of_le (show t ≤ s + δ by linarith)]; simp
    · rw [le_of_lt h6, le_of_lt h7]; simp
  have f1 := hb.le_const (k := k') zero_le_one (fun t _ => norm_le_le s t) m
  have f2 := hb.le_const (k := k) zero_le_one (fun t _ => norm_le_le s t) m
  change ‖G S d b k' (le s) φ - _‖ ≤ ‖G S d b k (le s) φ - _‖ + ε
  set y := G S d b 0 (fun t => le s (law k t) * le x t) ψ
  have : G S d b k' (le s) φ - y = (G S d b k (le s) φ - y) + (G S d b k' (le s) m - G S d b k (le s) m) := by rw [e1, e3]; abel
  rw [this]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sub_le _ _).trans ?_
  linarith

end ThreePairings.Word
