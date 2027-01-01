/-
"Two Reflections at Fixed Common Spin", the low levels, part 2: the size of the links next to a source.
-/
import TwoReflections.LowSet
import TwoReflections.ModeTotal

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

lemma lk_nonneg (S x y : ℕ) (L u : ℝ) : 0 ≤ lk S x y L u := mul_nonneg (sd_nonneg _ _) (om_nonneg _ _ _ _)

lemma uk_facts (S k : ℕ) : (S : ℝ) / 2 + 2 ≤ uk S k ∧ uk S k = 2 * rk S k ∧ 0 < uk S k := by
  have h1 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold uk rk
  exact ⟨by linarith, by ring, by linarith⟩

/-- A link is at most `4 M`. -/
lemma lk_le (hx : ((x : ℝ) + y) / 2 + 1 ≤ 2 * M) {L u : ℝ} (hL : 1 ≤ L) (hm : (((x : ℝ) - y) / 2) ^ 2 ≤ L ^ 2) (hu : (S : ℝ) / 2 ≤ u) (hu0 : 0 < u) :
    lk S x y L u ≤ 4 * M := by
  have h0 : 0 ≤ ((x : ℝ) + y) / 2 + 1 := by positivity
  have h1 := sd_le (L := L) h0 hx
  have h2 := om_le (J := S / 2) (.inr (.inr hL)) hm (by positivity) hu hu0
  have h3 := mul_le_mul h1 h2 (om_nonneg _ _ _ _) (by linarith)
  unfold lk; linarith

/-- The four products of a link and an amplitude. -/
lemma lk_amp (hS : 0 < S) (P : Pat S lam x y z w M D) (hDM : D ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) (n k : ℕ) (hn : n ≤ S) :
    (∀ u, u = uk S k ∨ u = uk S k + 1 → |lk S x y (pl n k) u * amp S F n k| ≤ 4 * M * |amp S F n k|) ∧
    (∀ u, u = uk S k ∨ u = uk S k + 1 → |lk S x y (pl n k) u * amp S F n (k + 1)| ≤ 4 * M * |amp S F n (k + 1)|) ∧
    (∀ u, u = uk S k ∨ u = uk S k + 1 → |lk S z w (ql S n k) u * amp S F n k| ≤ 4 * M * |amp S F n k|) ∧
    (∀ u, u = uk S k ∨ u = uk S k + 1 → |lk S z w (ql S n k) u * amp S F n (k + 1)| ≤ 4 * M * |amp S F n (k + 1)|) := by
  obtain ⟨u1, -, u0⟩ := uk_facts S k
  have hD := P.one
  have b1 : ((x : ℝ) + y) / 2 + 1 ≤ 2 * M := by linarith [(abs_le.1 P.left).2]
  have b2 : ((z : ℝ) + w) / 2 + 1 ≤ 2 * M := by linarith [(abs_le.1 P.right).2]
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have c1 : 1 ≤ pl n k := by unfold pl; linarith
  have c2 : 1 ≤ ql S n k := by unfold ql; linarith
  have sq : ∀ {a b : ℕ} {L : ℝ} {e : ℤ}, (a : ℤ) - b ≤ e → (b : ℤ) - a ≤ e → (e : ℝ) / 2 ≤ L → (((a : ℝ) - b) / 2) ^ 2 ≤ L ^ 2 := fun {a b L e} h1 h2 h3 => by
    have h1' : (a : ℝ) - b ≤ e := by exact_mod_cast h1
    have h2' : (b : ℝ) - a ≤ e := by exact_mod_cast h2
    exact sq_le_sq' (by linarith) (by linarith)
  have gen : ∀ (a b : ℕ) (L u A : ℝ), ((a : ℝ) + b) / 2 + 1 ≤ 2 * M → 1 ≤ L → (A ≠ 0 → (((a : ℝ) - b) / 2) ^ 2 ≤ L ^ 2) → (u = uk S k ∨ u = uk S k + 1) →
      |lk S a b L u * A| ≤ 4 * M * |A| := fun a b L u A h1 h2 h3 h4 => by
    by_cases hA : A = 0
    · rw [hA]; simp
    · rw [abs_mul, abs_of_nonneg (lk_nonneg _ _ _ _ _)]
      refine mul_le_mul_of_nonneg_right (lk_le h1 h2 (h3 hA) ?_ ?_) (abs_nonneg _) <;> rcases h4 with h | h <;> rw [h] <;> linarith
  have site : ∀ {j : ℕ}, amp S F n j ≠ 0 → srcSite S n j ∈ gridSite S x y z w := fun {j} h => by
    by_contra h'; exact h (amp_zero_of F hF h')
  refine ⟨fun u hu => gen _ _ _ _ _ b1 c1 (fun h => ?_) hu, fun u hu => gen _ _ _ _ _ b1 c1 (fun h => ?_) hu, fun u hu => gen _ _ _ _ _ b2 c2 (fun h => ?_) hu,
    fun u hu => gen _ _ _ _ _ b2 c2 (fun h => ?_) hu⟩ <;> have hs := mem_gridSite.1 (site h) <;> unfold srcSite at hs <;> dsimp only at hs
  · exact sq hs.1.1 hs.1.2.1 (by unfold pl; push_cast; linarith)
  · exact sq hs.1.1 hs.1.2.1 (by unfold pl; push_cast; linarith)
  · exact sq hs.2.1.1 hs.2.1.2.1 (by unfold ql; push_cast; linarith)
  · exact sq hs.2.1.1 hs.2.1.2.1 (by unfold ql; push_cast; linarith)

/-- A correction factor from below. -/
lemma om_lower {t c J u : ℝ} (hD : 1 ≤ D) (htD : |t| ≤ D) (hct : |t| + 1 ≤ c) (hJ0 : 0 ≤ J) (hJ : J + 1 ≤ D) (hu : J + 2 ≤ u) : 1 / (2 * D) ≤ om t c J u := by
  have ht0 := abs_nonneg t
  have hc1 : 1 ≤ c := by linarith
  refine le_sqrt_of_sq_le ?_
  have g1 : 1 / (2 * D) ≤ 4 * ((c ^ 2 - t ^ 2) / (4 * c ^ 2 - 1)) := by
    rw [← mul_div_assoc, ← sq_abs t]
    generalize |t| = r at *
    have k1 : c ≤ (c - r) * (2 * D) := by nlinarith
    have k2 : 0 ≤ c - r := by linarith
    have k3 := mul_le_mul k1 (show c ≤ c + r by linarith) (by linarith) (by positivity)
    have k4 : 0 < 4 * c ^ 2 - 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) k4]
    nlinarith
  have g2 : 1 / (2 * D) ≤ (u + J + 1) * (u - J) / (u * (u + 1)) := by
    have hu0 : 0 < u := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : u ≤ (u - J) * (2 * D) := by nlinarith
    have k2 := mul_le_mul k1 (show u + 1 ≤ u + J + 1 by linarith) (by linarith) (by linarith)
    linarith
  calc _ = 1 / (2 * D) * (1 / (2 * D)) := by ring
    _ ≤ _ := mul_le_mul g1 g2 (by positivity) (le_trans (by positivity) g1)

lemma sd_lower {A c θ : ℝ} (hM : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (h1 : θ / 2 * M ≤ A - c) (h2 : M / 2 ≤ A + c) : θ / 4 * M ≤ sd A c := by
  refine le_sqrt_of_sq_le ?_
  have h3 := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have h5 : 0 ≤ (θ - θ ^ 2) * M ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have h6 : 0 ≤ θ * M ^ 2 := by positivity
  nlinarith

/-- The link from a source to the next output of the diagonal below is not small. -/
lemma lk_lower (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hM : 8 * D ≤ θ * M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n k : ℕ}
    (hn : n ≤ S) (h : amp S F n k ≠ 0) (hk : rk S k ≤ (1 - θ) * M) : θ / (8 * D) * M ≤ lk S z w (ql S n k) (uk S k) := by
  have hD := P.one
  have hM0 : 0 < M := by by_contra! h; nlinarith
  obtain ⟨u1, u2, u0⟩ := uk_facts S k
  have hs := mem_gridSite.1 (show srcSite S n k ∈ gridSite S x y z w by by_contra h'; exact h (amp_zero_of F hF h'))
  unfold srcSite at hs
  dsimp only at hs
  have d1 : ((z : ℝ) - w) ≤ S - n + 1 + 2 * k := by exact_mod_cast hs.2.1.1
  have d2 : ((w : ℝ) - z) ≤ S - n + 1 + 2 * k := by exact_mod_cast hs.2.1.2.1
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have sp := P.spin
  have r2 := abs_le.1 P.right
  have hθM : θ * M ≤ M := mul_le_of_le_one_left hM0.le hθ1
  have h1 : |((z : ℝ) - w) / 2| ≤ (S - n + 1 + 2 * k) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : ql S n k = (S - n + 1 + 2 * k) / 2 + 1 := by unfold ql; ring
  have h3 : ql S n k ≤ rk S k + D := by unfold ql rk; linarith
  have h4 : 0 ≤ ql S n k := by rw [h2]; linarith [abs_nonneg (((z : ℝ) - w) / 2)]
  have s1 : θ / 4 * M ≤ sd (((z : ℝ) + w) / 2 + 1) (ql S n k) := sd_lower hM0 hθ hθ1 (by linarith) (by linarith)
  have e2 : 1 / (2 * D) ≤ om (((z : ℝ) - w) / 2) (ql S n k) (S / 2) (uk S k) := om_lower hD P.pair' (by linarith) (by positivity) (by linarith) (by linarith)
  have h9 := mul_le_mul s1 e2 (by positivity) (sd_nonneg _ _)
  unfold lk
  refine le_trans (le_of_eq ?_) h9
  field_simp; norm_num

/-- One link in the middle, in real variables. -/
lemma mid_link {A L N W θ q o : ℝ} (hD : 1 ≤ D) (hM0 : 0 < M) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hM : 8 * D ≤ θ * M) (hN8 : 8 * D ≤ N) (hNθ : N ≤ (1 - θ) * M)
    (hW0 : 0 < W) (hWM : W ≤ M) (hW1 : √θ / 2 * M ≤ W) (hW2 : W ^ 2 = M ^ 2 - N ^ 2) (h1 : |A - M| ≤ D) (h3 : |L - N| ≤ D)
    (hq : q = 12 * D ^ 2 / N ^ 2) (b2 : |o - 1| ≤ q) (o0 : 0 ≤ o) :
    |sd A L * o - W| ≤ 40 * D ^ 2 / √θ * (1 + M / N ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hsθ : 0 < √θ := sqrt_pos.2 hθ
  have hsθ1 : √θ ≤ 1 := sqrt_le_one.2 hθ1
  have a1 := abs_le.1 h1
  have a3 := abs_le.1 h3
  have hNM : N ≤ M - 8 * D := by linarith
  have b1 : |sd A L - W| ≤ 8 * D / √θ := by
    have h4 : 0 ≤ A ^ 2 - L ^ 2 := by
      rw [show A ^ 2 - L ^ 2 = (A - L) * (A + L) by ring]
      exact mul_nonneg (by linarith) (by linarith)
    have h5 : |sd A L ^ 2 - W ^ 2| ≤ 4 * D * M := by
      rw [sd, sq_sqrt h4, hW2, show A ^ 2 - L ^ 2 - (M ^ 2 - N ^ 2) = (A - M) * (A + M) - (L - N) * (L + N) by ring]
      have k1 : |(A - M) * (A + M)| ≤ D * (2 * M + D) := by
        rw [abs_mul]; exact mul_le_mul h1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
      have k2 : |(L - N) * (L + N)| ≤ D * (2 * N + D) := by
        rw [abs_mul]; exact mul_le_mul h3 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
      refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
      have k3 : D * (2 * N + D) ≤ D * (2 * M - 15 * D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have k4 : 0 ≤ D * D := by positivity
      linarith
    refine (near_sqrt (sd_nonneg _ _) hW0 h5).trans ?_
    rw [div_le_div_iff₀ hW0 hsθ]
    linarith [mul_le_mul_of_nonneg_left hW1 (show 0 ≤ 8 * D by positivity)]
  have b3 : o ≤ 2 := by
    have k1 : q ≤ 1 := by
      rw [hq, div_le_one (by positivity)]
      have := pow_le_pow_left₀ (by linarith) hN8 2
      nlinarith [sq_nonneg D]
    linarith [(abs_le.1 b2).2]
  have e : sd A L * o - W = (sd A L - W) * o + W * (o - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg o0, abs_of_pos hW0]
  have t1 := mul_le_mul b1 b3 o0 (by positivity)
  have t2 := mul_le_mul hWM b2 (abs_nonneg _) hM0.le
  have t3 : 8 * D / √θ * 2 ≤ 40 * D ^ 2 / √θ := by rw [div_mul_eq_mul_div]; exact (div_le_div_iff_of_pos_right hsθ).2 (by nlinarith)
  have t4 : M * q ≤ 40 * D ^ 2 / √θ * (M / N ^ 2) := by
    rw [hq, show M * (12 * D ^ 2 / N ^ 2) = 12 * D ^ 2 * (M / N ^ 2) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hsθ]; nlinarith [sq_nonneg D]
  rw [mul_add, mul_one]
  linarith

/-- In the middle all links are equal up to `O(1 + M / N²)`. -/
lemma lk_mid (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hM : 8 * D ≤ θ * M) {n k : ℕ} (hn : n ≤ S) (hk0 : 8 * D ≤ rk S k)
    (hk : rk S k ≤ (1 - θ) * M) : √θ / 2 * M ≤ √(M ^ 2 - rk S k ^ 2) ∧ √(M ^ 2 - rk S k ^ 2) ≤ M ∧ ∀ u, u = uk S k ∨ u = uk S k + 1 →
      |lk S x y (pl n k) u - √(M ^ 2 - rk S k ^ 2)| ≤ 40 * D ^ 2 / √θ * (1 + M / rk S k ^ 2) ∧
        |lk S z w (ql S n k) u - √(M ^ 2 - rk S k ^ 2)| ≤ 40 * D ^ 2 / √θ * (1 + M / rk S k ^ 2) := by
  have hD := P.one
  have hM0 : 0 < M := by by_contra! h; nlinarith
  obtain ⟨u1, u2, u0⟩ := uk_facts S k
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sp := P.spin
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have l1 : |pl n k - rk S k| ≤ D := abs_le.2 ⟨by unfold pl rk; linarith, by unfold pl rk; linarith⟩
  have l2 : |ql S n k - rk S k| ≤ D := abs_le.2 ⟨by unfold ql rk; linarith, by unfold ql rk; linarith⟩
  generalize rk S k = N at *
  have hN0 : 0 < N := by linarith
  have hsθ2 : √θ ^ 2 = θ := sq_sqrt hθ.le
  have hθM : 0 < θ * M := by positivity
  have hNM : N ≤ M := by linarith
  have hsq : 0 ≤ M ^ 2 - N ^ 2 := by
    rw [show M ^ 2 - N ^ 2 = (M - N) * (M + N) by ring]; exact mul_nonneg (by linarith) (by linarith)
  have hWM : √(M ^ 2 - N ^ 2) ≤ M := sqrt_le_iff.2 ⟨hM0.le, by linarith [sq_nonneg N]⟩
  have hW1 : √θ / 2 * M ≤ √(M ^ 2 - N ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, div_pow, hsθ2]
    have : θ * M * M ≤ (M - N) * (M + N) := mul_le_mul (by linarith) (by linarith) hM0.le (by linarith)
    linarith [mul_pos hθM hM0]
  have hW0 : 0 < √(M ^ 2 - N ^ 2) := lt_of_lt_of_le (by have := sqrt_pos.2 hθ; positivity) hW1
  refine ⟨hW1, hWM, fun u hu => ?_⟩
  have hNu : N ≤ u := by rcases hu with h | h <;> rw [h] <;> linarith
  unfold lk
  exact ⟨mid_link hD hM0 hθ hθ1 hM hk0 hk hW0 hWM hW1 (sq_sqrt hsq) P.left l1 rfl
      (om_near hD P.pair (by positivity) (by linarith) (by linarith) (by linarith [(abs_le.1 l1).1]) hNu) (om_nonneg _ _ _ _),
    mid_link hD hM0 hθ hθ1 hM hk0 hk hW0 hWM hW1 (sq_sqrt hsq) P.right l2 rfl
      (om_near hD P.pair' (by positivity) (by linarith) (by linarith) (by linarith [(abs_le.1 l2).1]) hNu) (om_nonneg _ _ _ _)⟩

end TwoReflections.Low
