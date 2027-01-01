/-
"Two Reflections at Fixed Common Spin", the wave with its cluster: the levels that may come close to a level belong to other leg spins, all other eigenvalues are at a
distance of order `M / log M`, and up to `O(M^{-1/4} (log M)³)` the wave lies in the span of the eigenvectors of the cluster.
-/
import TwoReflections.CountFlip

namespace TwoReflections.Count

open Filter Topology Finset HalfStrip PhaseRule PhaseRule.Rule VolumeGap

variable {S m dn : ℕ} {lam : ℤ}

/-- The eigenvalues of the grid. -/
noncomputable abbrev eigv (S : ℕ) (o : Quad) : gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2 → ℝ :=
  (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := o.1) (a₃ := o.2.1) (a₄ := o.2.2.1) (a₅ := o.2.2.2)).eigenvalues

/-- Only the record `e i` predicts the level `i` at arbitrarily large `M`. -/
lemma Good.record {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (i : ℕ) (r : ℕ × ℕ) (hr : IsFixedRecord S r)
    (h : ∃ᶠ M in atTop, IsPrediction S m dn lam M r (predictedLevel S m dn lam M i)) : r = (e i).1 := by
  obtain ⟨he, hm, hsep, -⟩ := H
  obtain ⟨k, hk⟩ := he.2 ⟨r, hr⟩
  have hkr : (e k).1 = r := by rw [hk]
  by_contra hne
  have hki : k ≠ i := by rintro rfl; exact hne hkr.symm
  have h1 : ∀ᶠ L in atTop, pred S m dn lam L r ≠ pred S m dn lam L (e i) := by
    rw [← hkr]
    rcases lt_or_gt_of_ne hki with h2 | h2
    · exact (hsep k i h2).lt.mono fun L h => h.ne
    · exact (hsep i k h2).lt.mono fun L h => h.ne'
  have h3 : ∀ᶠ M : ℝ in atTop, ¬IsPrediction S m dn lam M r (predictedLevel S m dn lam M i) := by
    filter_upwards [Real.tendsto_log_atTop.eventually h1, Real.tendsto_log_atTop.eventually (predictedLevel_eq he hm hsep i),
      Real.tendsto_log_atTop.eventually (pred_spec (S := S) (m := m) (dn := dn) (lam := lam) r), eventually_gt_atTop 0] with M a1 a2 a3 a4 a5
    rw [Real.exp_log a4] at a2 a3
    exact a1 ((a3.2 _ a5).symm.trans a2)
  exact h h3

/-- Two records with one leg spin and one leading term are equal. -/
lemma lead_inj {q q' : ℕ × ℕ} (hq : 0 < q.1) (h1 : q.1 = q'.1) (h2 : lead m dn lam q = lead m dn lam q') : q = q' := by
  obtain ⟨R, j⟩ := q
  obtain ⟨R', j'⟩ := q'
  obtain rfl : R = R' := h1
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold lead target at h2
  have h3 := mul_left_cancel₀ hR h2
  have h4 := mul_left_cancel₀ Real.pi_ne_zero h3
  have h5 : (j : ℝ) = j' := by dsimp only at h4; linarith
  rw [Nat.cast_injective h5]

/-- The level `k` in units of `2M / log M` is near its leading term. -/
lemma Good.near {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ o in patt m dn lam, |Real.log (size o) * lev S o k - lead m dn lam (e k)| < δ := by
  obtain ⟨η, hη, C, h⟩ := (H.2.2.2 k).1
  have h2 := (tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) (e k)).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
  filter_upwards [h, tendsto_len.eventually h2, tendsto_len.eventually (eventually_small C 1 hη (half_pos hδ)), tendsto_len.eventually_gt_atTop 0] with o c1 c2 c3 c4
  rw [Real.dist_eq] at c2
  rw [pow_one, lt_div_iff₀ c4] at c3
  have c5 : |Real.log (size o) * lev S o k - Real.log (size o) * pred S m dn lam (Real.log (size o)) (e k)| < δ / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos c4, mul_comm]
    exact (mul_le_mul_of_nonneg_right c1 c4.le).trans_lt c3
  have := abs_sub_le (Real.log (size o) * lev S o k) (Real.log (size o) * pred S m dn lam (Real.log (size o)) (e k)) (lead m dn lam (e k))
  linarith

/-- The level `k` is one eigenvalue. -/
lemma Good.unique {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (k : ℕ) :
    ∀ᶠ o in patt m dn lam, ∃ j₀, eigv S o j₀ = level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k ∧
      ∀ j ≠ j₀, eigv S o j ≠ level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k := by
  obtain ⟨n, a, ha, h⟩ := H.gap k
  filter_upwards [h] with o c
  obtain ⟨-, -, -, c1, j₀, c2, c3⟩ := c
  refine ⟨j₀, c2, fun j hj h5 => ?_⟩
  have h6 := c3 j hj
  rw [← h5] at c1
  exact absurd c1 (not_lt.2 h6)

/-- A gap `δ` between the leading term of the level `i` and the other leading terms, and a bound `K` for the levels that matter. -/
lemma Good.constants {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (i : ℕ) : ∃ (K : ℕ) (δ : ℝ), i < K ∧ 0 < δ ∧ δ < lead m dn lam (e i) ∧
    lead m dn lam (e i) + δ < lead m dn lam (e K) ∧ ∀ k ∈ range K, lead m dn lam (e k) ≠ lead m dn lam (e i) → δ < |lead m dn lam (e k) - lead m dn lam (e i)| := by
  obtain ⟨K, hK, hKi⟩ := (((tendsto_lead H.1 H.2.1).eventually_ge_atTop (lead m dn lam (e i) + 1)).and (eventually_gt_atTop i)).exists
  have h0 : ∀ x : ℝ, 0 < x → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < x := fun x hx => (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (gt_mem_nhds hx)
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k ∈ range K, lead m dn lam (e k) ≠ lead m dn lam (e i) → δ < |lead m dn lam (e k) - lead m dn lam (e i)| := by
    rw [eventually_all_finset]
    exact fun k _ => eventually_imp_distrib_left.2 fun hk => h0 _ (abs_pos.2 (sub_ne_zero.2 hk))
  have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((h1.and (h0 _ (lead_pos (m := m) (dn := dn) (lam := lam) (e i).2))).and (h0 1 one_pos)).and h2).exists
  exact ⟨K, δ, hKi, h6, h4, by linarith, h3⟩

lemma level_lev (S : ℕ) (o : Quad) (k : ℕ) : level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k = 2 * size o * lev S o k := by
  have := size_pos o; unfold lev; field_simp

/-- An eigenvalue that is not a level with the leading term of `i` is far away. -/
lemma far_eigenvalue {o : Quad} {b : ℕ → ℝ} {K i : ℕ} {δ P : ℝ} (hL : 0 < Real.log (size o)) (h1 : δ < b i) (h2 : b i + δ < b K)
    (h3 : ∀ k ∈ range K, b k ≠ b i → δ < |b k - b i|) (hδ : 0 < δ) (c1 : ∀ k ∈ range (K + 1), |Real.log (size o) * lev S o k - b k| < δ / 4)
    (c2 : |Real.log (size o) * P - b i| < δ / 4) {j : gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2}
    (hj : ∀ k ∈ range K, b k = b i → eigv S o j ≠ level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k) :
    2 * size o * (δ / 4 / Real.log (size o)) ≤ |eigv S o j - 2 * size o * P| := by
  have hs := size_pos o
  have hs2 : 0 < 2 * size o := by linarith
  have hlev : 0 < eigv S o j → ∃ k, level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k = eigv S o j := fun h => Mode.exists_level _ j h
  generalize eigv S o j = y at *
  generalize Real.log (size o) = L at *
  have key : ∀ x, y = 2 * size o * x → δ / 4 ≤ |L * x - L * P| → 2 * size o * (δ / 4 / L) ≤ |y - 2 * size o * P| := fun x h5 h6 => by
    rw [h5, ← mul_sub, abs_mul, abs_of_pos hs2]
    refine mul_le_mul_of_nonneg_left ?_ hs2.le
    rw [← mul_sub, abs_mul, abs_of_pos hL] at h6
    rwa [div_le_iff₀ hL, mul_comm]
  have b1 := abs_lt.1 c2
  rcases le_or_gt y 0 with h5 | h5
  · refine key (y / (2 * size o)) (by field_simp) ?_
    have h6 : L * (y / (2 * size o)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le (div_nonpos_of_nonpos_of_nonneg h5 hs2.le)
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨k, hk⟩ := hlev h5
    have hk' : y = 2 * size o * lev S o k := by rw [← level_lev]; exact hk.symm
    refine key _ hk' ?_
    have hpos : 0 < lev S o k := by rw [hk'] at h5; exact (mul_pos_iff_of_pos_left hs2).1 h5
    rcases le_or_gt K k with h6 | h6
    · have a1 := mul_le_mul_of_nonneg_left (lev_mono S o K k h6 hpos) hL.le
      have a2 := abs_lt.1 (c1 K (mem_range.2 (by omega)))
      exact le_trans (by linarith) (le_abs_self _)
    · have a2 := abs_lt.1 (c1 k (mem_range.2 (by omega)))
      have a3 := h3 k (mem_range.2 h6) fun h7 => hj k (mem_range.2 h6) h7 hk.symm
      rcases lt_abs.1 a3 with a4 | a4
      · exact le_trans (by linarith) (le_abs_self _)
      · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- The levels with the leading term of the level `i`, without `i`. -/
noncomputable def cl (b : ℕ → ℝ) (K i : ℕ) : Finset ℕ := by classical exact (range K).filter fun k => k ≠ i ∧ b k = b i

lemma mem_cl {b : ℕ → ℝ} {K i k : ℕ} : k ∈ cl b K i ↔ k ∈ range K ∧ k ≠ i ∧ b k = b i := by unfold cl; rw [mem_filter]

lemma mem_insert_cl {b : ℕ → ℝ} {K i k : ℕ} (hK : i < K) : k ∈ insert i (cl b K i) ↔ k ∈ range K ∧ b k = b i := by
  rw [mem_insert, mem_cl]
  constructor
  · rintro (rfl | h)
    · exact ⟨mem_range.2 hK, rfl⟩
    · exact ⟨h.1, h.2.2⟩
  · intro h
    by_cases hk : k = i
    · exact Or.inl hk
    · exact Or.inr ⟨h.1, hk, h.2⟩

/-- The eigenvalues of the first levels are at different places. -/
lemma places {o : Quad} {K : ℕ} (c3 : ∀ k ∈ range K, lev S o k < lev S o (k + 1))
    (c4 : ∀ k ∈ range K, ∃ j₀, eigv S o j₀ = level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k ∧
      ∀ j ≠ j₀, eigv S o j ≠ level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k) (hK : 0 < K) :
    ∃ j₀ : ℕ → gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2, Set.InjOn j₀ (range K : Finset ℕ) ∧
      ∀ k ∈ range K, ∀ j ≠ j₀ k, eigv S o j ≠ level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k := by
  have hs2 : 0 < 2 * size o := by linarith [size_pos o]
  have mono : ∀ k k', k < k' → k' ≤ K → lev S o k < lev S o k' := fun k k' hk hk' => by
    induction k', hk using Nat.le_induction with
    | base => exact c3 k (mem_range.2 (by omega))
    | succ l hl ih => exact (ih (by omega)).trans (c3 l (mem_range.2 (by omega)))
  simp only [level_lev] at c4 ⊢
  generalize eigv S o = y at *
  have hne : Nonempty (gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2) := ⟨(c4 0 (mem_range.2 hK)).choose⟩
  generalize gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2 = G at *
  choose! j₀ e1 e2 using c4
  refine ⟨j₀, fun k hk k' hk' h => ?_, fun k hk j hj => e2 k hk j hj⟩
  have a1 : k ∈ range K := hk
  have a2 : k' ∈ range K := hk'
  have a3 := e1 k a1
  rw [h, e1 k' a2] at a3
  have a4 := mul_left_cancel₀ hs2.ne' a3
  rcases lt_trichotomy k k' with a5 | a5 | a5
  · exact absurd a4 (mono k k' a5 (mem_range.1 a2).le).ne'
  · exact a5
  · exact absurd a4 (mono k' k a5 (mem_range.1 a1).le).ne

/-- What holds eventually for the cluster `T`: the places of its eigenvalues, and the distance of all others. -/
def Clustered (S m dn : ℕ) (lam : ℤ) (e : ℕ → {q // IsFixedRecord S q}) (i : ℕ) (T : Finset ℕ) (a : ℝ) (o : Quad) : Prop :=
  ∃ j₀ : ℕ → gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2, Set.InjOn j₀ T ∧
    (∀ k ∈ T, ∀ j ≠ j₀ k, eigv S o j ≠ level (gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2) k) ∧
    ∀ j, (∀ k ∈ T, j ≠ j₀ k) → 2 * size o * (a / Real.log (size o)) ≤ |eigv S o j - 2 * size o * pred S m dn lam (Real.log (size o)) (e i)|

/-- **The cluster of a level.** -/
theorem Good.cluster {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (i : ℕ) :
    ∃ J : Finset ℕ, (∀ j ∈ J, (e j).1.1 ≠ (e i).1.1) ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ o in patt m dn lam, Clustered S m dn lam e i (insert i J) a o := by
  obtain ⟨K, δ, hKi, hδ, d1, d2, d3⟩ := H.constants i
  have hd4 : 0 < δ / 4 := by positivity
  refine ⟨cl (fun k => lead m dn lam (e k)) K i, fun j hj h => ?_, δ / 4, hd4, ?_⟩
  · obtain ⟨-, h1, h2⟩ := mem_cl.1 hj
    exact h1 (H.1.1 (Subtype.val_injective (lead_inj (e j).2.1 h h2)))
  have h1 := (eventually_all_finset (range (K + 1))).2 fun k _ => H.near k hd4
  have h2 := tendsto_len (m := m) (dn := dn) (lam := lam) |>.eventually ((tendsto_pred (S := S) (m := m) (dn := dn) (lam := lam) (e i)).eventually
    (Metric.ball_mem_nhds _ hd4))
  have h3 := (eventually_all_finset (range K)).2 fun k _ => (H.2.2.2 k).2
  have h4 := (eventually_all_finset (range K)).2 fun k _ => H.unique k
  refine ((h1.and h2).and ((h3.and h4).and (tendsto_len.eventually_gt_atTop 0))).mono fun o c => ?_
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, hL⟩ := c
  rw [Real.dist_eq] at c2
  obtain ⟨j₀, e1, e2⟩ := places c3 c4 (by omega)
  have hT : ∀ k ∈ insert i (cl (fun k => lead m dn lam (e k)) K i), k ∈ range K := fun k hk => ((mem_insert_cl hKi).1 hk).1
  refine ⟨j₀, fun k hk k' hk' h => e1 (hT k hk) (hT k' hk') h, fun k hk => e2 k (hT k hk), fun j hj => ?_⟩
  exact far_eigenvalue (b := fun k => lead m dn lam (e k)) (i := i) (K := K) hL d1 d2 d3 hδ c1 c2 fun k hk h => e2 k hk j (hj k ((mem_insert_cl hKi).2 ⟨hk, h⟩))

/-- **The wave and its cluster.** `J` contains the finitely many other levels which may come close to the level `i`; they have another leg spin `R`. Up to `O(M^{-1/4} (log M)³)`
the wave `W` lies in the span of the eigenvectors at the levels `i` and `J`. -/
theorem cluster_wave (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧
      (∀ (i : ℕ) (r : ℕ × ℕ), IsFixedRecord S r → (∃ᶠ M in atTop, IsPrediction S m dn lam M r (predictedLevel S m dn lam M i)) → r = (e i).1) ∧
      ∀ i, ∃ J : Finset ℕ, (∀ j ∈ J, (e j).1.1 ≠ (e i).1.1) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
        B₀ ≤ secondSmallest x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → 1 ≤ Real.log M ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
          p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) ((e i).1.1 / 2) p = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
          |level (gridMatrix 2 2 S x y z w) i / (2 * M) - (e i).1.1 * p| ≤ C * M ^ (-(1 / 4) : ℝ) ∧
          ∃ W : ℤ × ℤ → ℂ, (∀ s ∈ gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C * (Mode.row s ^ (-(5 / 2) : ℝ) + 1 / M)) ∧
            ∑ s : gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C ∧
            0 < ∑ s : gridSite S x y z w, ‖W s‖ ^ 2 ∧
            |∑ s : gridSite S x y z w, ‖W s‖ ^ 2 - 2 * Mode.kappa S (e i).1.1 * Real.log M| ≤ C ∧
            (∀ u : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) i * u s) → ∑ s, ‖u s‖ ^ 2 = 1 →
              ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∑ s, ‖u s - ζ * (((√(∑ s : gridSite S x y z w, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)‖ ^ 2 ≤ C * M ^ (-(1 / 4) : ℝ)) ∧
            ∀ u : ℕ → gridSite S x y z w → ℂ, (∀ j ∈ insert i J, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u j s' = level (gridMatrix 2 2 S x y z w) j * u j s) ∧ ∑ s, ‖u j s‖ ^ 2 = 1) →
              ∑ s : gridSite S x y z w, ‖W s - ∑ j ∈ insert i J, (∑ s' : gridSite S x y z w, (starRingEnd ℂ) (u j s') * W s') * u j s‖ ^ 2 ≤ C * M ^ (-(1 / 2) : ℝ) * Real.log M ^ 6 := by
  obtain ⟨e, H⟩ := exists_gap (m := m) (lam := lam) hS hn hpar hmn
  refine ⟨e, H.1, H.record, fun i => ?_⟩
  obtain ⟨J, hJ, a, ha, hcl⟩ := H.cluster i
  obtain ⟨C, hC, B₁, h⟩ := H.wave hS hn hpar hmn i
  obtain ⟨B₂, h'⟩ := eventually_patt.1 hcl
  have hCC : C ≤ C + C / a ^ 2 := le_add_of_nonneg_right (by positivity)
  refine ⟨J, hJ, C + C / a ^ 2, by positivity, max B₁ B₂, fun x y z w hp hB M hM => ?_⟩
  obtain ⟨hL, p, hp0, heq, -, hy, w0, W, -, w1, wr, w2, w3, w4, w5⟩ := h x y z w hp ((le_max_left _ _).trans hB) M hM
  obtain ⟨j₀, k1, k2, k3⟩ := h' x y z w hp ((le_max_right _ _).trans hB)
  have hsz : size (x, y, z, w) = M := hM.symm
  simp only [hsz, hy] at k3
  have hM0 : 0 < M := by rw [hM]; positivity
  have hL0 : 0 < Real.log M := by linarith
  refine ⟨hL, p, hp0, heq, w0.trans (mul_le_mul_of_nonneg_right hCC (by positivity)), W, fun s hs => ?_, w2.trans hCC, w3, w4.trans hCC, fun u hu hu1 => ?_, fun u hu => ?_⟩
  · have hN0 : 0 < Mode.row s := by obtain ⟨-, -, -, -, -, -, -, hr⟩ := Mode.site_facts hS hs; linarith
    exact (w1 s hs).trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  · obtain ⟨ζ, z1, z2⟩ := w5 u hu hu1
    exact ⟨ζ, z1, z2.trans (mul_le_mul_of_nonneg_right hCC (by positivity))⟩
  · refine (Mode.span_rest (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)) (W := fun s => W s)
      (g := 2 * M * (a / Real.log M)) (by positivity) wr k1 k3 (u := u) fun k hk => Mode.unit_line _ (k2 k hk) (hu k hk).1 (hu k hk).2).trans ?_
    have e1 : (2 * M) ^ 2 * (C * M ^ (-(1 / 2) : ℝ)) / (2 * M * (a / Real.log M)) ^ 2 = C / a ^ 2 * M ^ (-(1 / 2) : ℝ) * Real.log M ^ 2 := by field_simp
    rw [e1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_le_pow_right₀ hL (by norm_num)) (by positivity) (by positivity)

end TwoReflections.Count
