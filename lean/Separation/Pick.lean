/-
The forward half of "Completeness of Separation": for graphs that converge compactly, some singular vectors of the finite graphs converge to a singular vector of the limit that is not
orthogonal to a given one. The finite singular vectors are given, so they can be chosen as eigenvectors of a second operator.
-/
import HalfStrip.AbstractConvergence

namespace Separation.Pick

open Filter Topology HalfStrip Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A complete orthonormal family of singular vectors of a graph. -/
structure Sys {ι : Type*} (G : Submodule ℝ (E × F)) (e : ι → E) (a : ι → F) (s : ι → ℝ) : Prop where
  on : Orthonormal ℝ e
  mem : ∀ j, (e j, a j) ∈ G
  adj : ∀ j, ∀ p ∈ G, inner ℝ p.2 (a j) = s j * inner ℝ p.1 (e j)
  span : ∀ p ∈ G, p.1 ∈ Submodule.span ℝ (Set.range e)

variable {ι : Type*} [Fintype ι] {G : Submodule ℝ (E × F)} {e : ι → E} {a : ι → F} {s : ι → ℝ}

omit [Fintype ι] in
lemma Sys.norm_a (h : Sys G e a s) (j : ι) : ‖a j‖ ^ 2 = s j := by
  have h1 := h.adj j _ (h.mem j)
  dsimp only at h1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.on.1 j] at h1
  linarith

omit [Fintype ι] in
lemma Sys.s_nonneg (h : Sys G e a s) (j : ι) : 0 ≤ s j := by rw [← h.norm_a j]; positivity

omit [Fintype ι] in
lemma Sys.coeff (h : Sys G e a s) {R : E →L[ℝ] E} (hR : IsResolvent G R) (u : E) (j : ι) :
    inner ℝ (e j) (R u) = (1 + s j)⁻¹ * inner ℝ (e j) u := by
  obtain ⟨g, h1, h2⟩ := hR u
  have h3 := h2 _ (h.mem j)
  have h4 := h.adj j _ h1
  dsimp only at h3 h4
  rw [real_inner_comm] at h4
  rw [h4, real_inner_comm (R u)] at h3
  have := h.s_nonneg j
  rw [real_inner_comm] at h3
  field_simp
  rw [real_inner_comm (R u) (e j)] at h3 ⊢
  linarith

lemma Sys.expand (h : Sys G e a s) {x : E} (hx : x ∈ Submodule.span ℝ (Set.range e)) : x = ∑ j, (inner ℝ (e j) x : ℝ) • e j := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  refine sum_congr rfl fun j _ => ?_
  rw [h.on.inner_right_fintype]

lemma Sys.normSq (h : Sys G e a s) {x : E} (hx : x ∈ Submodule.span ℝ (Set.range e)) : ‖x‖ ^ 2 = ∑ j, (inner ℝ (e j) x : ℝ) ^ 2 := by
  conv_lhs => rw [← real_inner_self_eq_norm_sq, h.expand hx]
  rw [h.on.inner_sum]
  exact sum_congr rfl fun j _ => by simp [pow_two]

lemma Sys.res (h : Sys G e a s) {R : E →L[ℝ] E} (hR : IsResolvent G R) (j : ι) : R (e j) = (1 + s j)⁻¹ • e j := by
  classical
  obtain ⟨g, h1, -⟩ := hR (e j)
  have h2 : R (e j) ∈ Submodule.span ℝ (Set.range e) := h.span _ h1
  rw [h.expand h2, sum_eq_single j]
  · rw [h.coeff hR, real_inner_self_eq_norm_sq, h.on.1 j]; simp
  · intro i _ hij
    rw [h.coeff hR, h.on.2 hij]; simp
  · exact fun h' => absurd (mem_univ _) h'

/-- The number of low levels is bounded along the sequence. -/
theorem card_le [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : CompactDomain G) {R : E →L[ℝ] E} (hR : IsResolvent G R) {τ : ℝ} (hτ : 0 < τ) :
    ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] {G' : Submodule ℝ (E × F)} {e : ι → E} {a : ι → F} {s : ι → ℝ} (_ : Sys G' e a s) {R' : E →L[ℝ] E} (_ : IsResolvent G' R')
      (_ : ‖R' - R‖ ≤ τ / 4) (J : Finset ι) (_ : ∀ j ∈ J, τ ≤ (1 + s j)⁻¹), J.card ≤ M := by
  obtain ⟨t, -, ht, hcov⟩ := (⟨_, trivial, (Metric.totallyBounded_iff.1 hG.totallyBounded (τ / 4) (by positivity)).choose_spec⟩ : ∃ t : Set E, True ∧ t.Finite ∧ _ ⊆ ⋃ y ∈ t, Metric.ball y (τ / 4))
  refine ⟨ht.toFinset.card, fun {ι} _ {G' e a s} h {R'} hR' hd J hJ => ?_⟩
  have h1 : ∀ j, ∃ y ∈ t, dist (R (e j)) y < τ / 4 := fun j => by
    obtain ⟨g, h2, -, h3, h4⟩ := hR.bound (e j)
    rw [h.on.1 j] at h3 h4
    have := hcov (subset_closure ⟨g, h2, h3, h4⟩)
    simpa using this
  choose y hy hy' using h1
  refine card_le_card_of_injOn y (fun j _ => by simpa using hy j) fun i hi j hj hij => ?_
  by_contra hne
  have h2 : ∀ j, ‖(1 + s j)⁻¹ • e j - y j‖ < τ / 2 := fun j => by
    rw [← h.res hR']
    have h3 : ‖(R' - R) (e j)‖ ≤ τ / 4 := ((R' - R).le_opNorm _).trans (by rw [h.on.1 j, mul_one]; exact hd)
    have h4 := hy' j
    rw [dist_eq_norm] at h4
    calc _ = ‖(R' - R) (e j) + (R (e j) - y j)‖ := by simp
      _ ≤ _ := norm_add_le _ _
      _ < _ := by linarith
  have h3 : ‖(1 + s i)⁻¹ • e i - (1 + s j)⁻¹ • e j‖ < τ := by
    calc _ = ‖((1 + s i)⁻¹ • e i - y i) - ((1 + s j)⁻¹ • e j - y j)‖ := by rw [show y i = y j from hij]; congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ < _ := by linarith [h2 i, h2 j]
  have h4 : ‖(1 + s i)⁻¹ • e i - (1 + s j)⁻¹ • e j‖ ^ 2 = (1 + s i)⁻¹ ^ 2 + (1 + s j)⁻¹ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, h.on.2 hne, norm_smul, norm_smul, h.on.1, h.on.1]; simp
  have h5 := hJ i hi
  have h6 := hJ j hj
  nlinarith [norm_nonneg ((1 + s i)⁻¹ • e i - (1 + s j)⁻¹ • e j)]

/-- In each finite system one vector near the level has a definite product with `u`. -/
theorem exists_index (h : Sys G e a s) {R : E →L[ℝ] E} (hR : IsResolvent G R) {u : E} {θ δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : (univ.filter fun j => |(1 + s j)⁻¹ - θ| ≤ δ).card ≤ M) (hu : 0 < θ ^ 2 * ‖u‖ ^ 2)
    (h1 : θ ^ 2 * ‖u‖ ^ 2 * (7 / 8) ≤ ‖R u‖ ^ 2) (h2 : ‖R u - θ • u‖ ^ 2 ≤ δ ^ 2 * (θ ^ 2 * ‖u‖ ^ 2 / 4)) :
    ∃ j, |(1 + s j)⁻¹ - θ| ≤ δ ∧ θ ^ 2 * ‖u‖ ^ 2 / (2 * (M + 1)) ≤ (inner ℝ (e j) u : ℝ) ^ 2 := by
  classical
  set A := θ ^ 2 * ‖u‖ ^ 2 with hA
  by_contra hcon
  push Not at hcon
  have hθ : ∀ j, 0 < (1 + s j)⁻¹ ∧ (1 + s j)⁻¹ ≤ 1 := fun j => by
    have := h.s_nonneg j
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  obtain ⟨g, hg, -⟩ := hR u
  have h3 : ‖R u‖ ^ 2 = ∑ j, ((1 + s j)⁻¹ * inner ℝ (e j) u : ℝ) ^ 2 := by
    rw [h.normSq (h.span _ hg)]
    exact sum_congr rfl fun j _ => by rw [h.coeff hR]
  have h4 : ∑ j, (((1 + s j)⁻¹ - θ) * inner ℝ (e j) u : ℝ) ^ 2 ≤ ‖R u - θ • u‖ ^ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (h.on.sum_inner_products_le (s := univ) (R u - θ • u))
    rw [inner_sub_right, inner_smul_right, h.coeff hR, Real.norm_eq_abs, sq_abs]; ring
  rw [← sum_filter_add_sum_filter_not univ fun j => |(1 + s j)⁻¹ - θ| ≤ δ] at h3
  have h5 : ∑ j with |(1 + s j)⁻¹ - θ| ≤ δ, ((1 + s j)⁻¹ * inner ℝ (e j) u : ℝ) ^ 2 ≤ A / 2 := by
    calc _ ≤ ∑ j with |(1 + s j)⁻¹ - θ| ≤ δ, A / (2 * (M + 1)) := by
          refine sum_le_sum fun j hj => ?_
          have h6 := (hcon j (mem_filter.1 hj).2).le
          rw [mul_pow]
          exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hθ j).1.le (hθ j).2)).trans h6
      _ = (univ.filter fun j => |(1 + s j)⁻¹ - θ| ≤ δ).card * (A / (2 * (M + 1))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M + 1) * (A / (2 * (M + 1))) := by
          gcongr
          exact (by exact_mod_cast hM : ((univ.filter fun j => |(1 + s j)⁻¹ - θ| ≤ δ).card : ℝ) ≤ M).trans (by linarith)
      _ = A / 2 := by field_simp
  have h6 : δ ^ 2 * ∑ j with ¬|(1 + s j)⁻¹ - θ| ≤ δ, ((1 + s j)⁻¹ * inner ℝ (e j) u : ℝ) ^ 2 ≤ δ ^ 2 * (A / 4) := by
    refine le_trans ?_ h2
    refine le_trans ?_ h4
    rw [mul_sum]
    refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => sq_nonneg _)
    have h7 := (not_le.1 (mem_filter.1 hj).2).le
    rw [mul_pow, mul_pow]
    calc _ ≤ |(1 + s j)⁻¹ - θ| ^ 2 * (1 * (inner ℝ (e j) u : ℝ) ^ 2) := by
          gcongr
          exact pow_le_one₀ (hθ j).1.le (hθ j).2
      _ = _ := by rw [sq_abs, one_mul]
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  linarith

/-- **The choice.** -/
theorem exists_limit [CompleteSpace E] [CompleteSpace F] {Gn : ℕ → Submodule ℝ (E × F)} {G : Submodule ℝ (E × F)} (hc : GraphConverges Gn G)
    (hcl : ∀ n, IsClosed (Gn n : Set (E × F))) (hG : IsClosed (G : Set (E × F))) {ι : ℕ → Type} [∀ n, Fintype (ι n)] {e : ∀ n, ι n → E} {a : ∀ n, ι n → F}
    {s : ∀ n, ι n → ℝ} (h : ∀ n, Sys (Gn n) (e n) (a n) (s n)) {u : E} {v : F} {σ : ℝ} (hu : u ≠ 0) (h1 : (u, σ • v) ∈ G)
    (h2 : ∀ p ∈ G, inner ℝ p.2 v = σ * inner ℝ p.1 u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j : ∀ k, ι (φ k), ∃ x : E, ∃ y : F, (x, y) ∈ G ∧ (∀ p ∈ G, inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x) ∧ ‖x‖ = 1 ∧
      inner ℝ x u ≠ 0 ∧ Tendsto (fun k => e (φ k) (j k)) atTop (𝓝 x) ∧ Tendsto (fun k => a (φ k) (j k)) atTop (𝓝 y) := by
  choose Rn hRn using fun n => exists_resolvent_aux (hcl n)
  obtain ⟨R, hR⟩ := exists_resolvent_aux hG
  have hlim := hc.tendsto_resolvent hRn hR
  set θ : ℝ := (1 + σ ^ 2)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hRu : R u = θ • u := by
    obtain ⟨g, hg, hg'⟩ := hR u
    have h3 : (R u - θ • u, g - θ • σ • v) ∈ G := by
      have := G.sub_mem hg (G.smul_mem θ h1)
      simpa using this
    have h4 := hg' _ h3
    have h5 := h2 _ h3
    dsimp only at h4 h5
    have h6 : ‖g - θ • σ • v‖ ^ 2 + ‖R u - θ • u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_right (g - θ • σ • v), inner_sub_right (R u - θ • u), inner_smul_right, inner_smul_right, inner_smul_right, h5]
      have h7 : θ * (1 + σ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
      linear_combination h4 - inner ℝ (R u - θ • u) u * h7
    have h7 : ‖R u - θ • u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g - θ • σ • v‖, sq_nonneg ‖R u - θ • u‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))
  obtain ⟨M, hM⟩ := card_le hc.compactDomain hR (half_pos hθ0)
  have hA : 0 < θ ^ 2 * ‖u‖ ^ 2 := by have := norm_pos_iff.2 hu; positivity
  have hRnu : Tendsto (fun n => Rn n u) atTop (𝓝 (θ • u)) := by
    rw [← hRu]; exact ((ContinuousLinearMap.apply ℝ E u).continuous.tendsto R).comp hlim
  have h3 : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ j, |(1 + s n j)⁻¹ - θ| ≤ min (θ / 2) (1 / (k + 1)) ∧
      θ ^ 2 * ‖u‖ ^ 2 / (2 * (M + 1)) ≤ (inner ℝ (e n j) u : ℝ) ^ 2 := fun k => by
    have hδ : 0 < min (θ / 2) (1 / ((k : ℝ) + 1)) := lt_min (half_pos hθ0) (by positivity)
    have e1 : ∀ᶠ n in atTop, ‖Rn n - R‖ ≤ θ / 2 / 4 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_le_const (by positivity)
    have e2 : ∀ᶠ n in atTop, θ ^ 2 * ‖u‖ ^ 2 * (7 / 8) ≤ ‖Rn n u‖ ^ 2 := by
      refine (hRnu.norm.pow 2).eventually_const_le ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; linarith
    have e3 : ∀ᶠ n in atTop, ‖Rn n u - θ • u‖ ^ 2 ≤ (min (θ / 2) (1 / ((k : ℝ) + 1))) ^ 2 * (θ ^ 2 * ‖u‖ ^ 2 / 4) := by
      refine Tendsto.eventually_le_const (v := 0) (mul_pos (pow_pos hδ 2) (by positivity)) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hRnu).pow 2
    filter_upwards [e1, e2, e3] with n h4 h5 h6
    refine exists_index (h n) (hRn n) hδ (hM (h n) (hRn n) h4 _ fun j hj => ?_) hA h5 h6
    have h7 := (abs_le.1 ((mem_filter.1 hj).2.trans (min_le_left _ _))).1
    linarith
  obtain ⟨φ, hφ, hj⟩ := extraction_forall_of_eventually h3
  choose j hj1 hj2 using hj
  have hθs : Tendsto (fun k => (1 + s (φ k) (j k))⁻¹) atTop (𝓝 θ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hj1 k).trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun k => s (φ k) (j k)) atTop (𝓝 (σ ^ 2)) := by
    have h4 := (hθs.inv₀ hθ0.ne').sub_const 1
    simp only [inv_inv, add_sub_cancel_left, hθ] at h4
    exact h4
  obtain ⟨C, hC⟩ := hs.bddAbove_range
  have hsC : ∀ k, s (φ k) (j k) ≤ C := fun k => hC ⟨k, rfl⟩
  obtain ⟨ψ, hψ, p, hp, h4, h5⟩ := hc.2 φ (fun k => (e (φ k) (j k), a (φ k) (j k))) hφ (fun k => (h (φ k)).mem (j k)) ⟨1 + C, fun k => by
    have h6 := (h (φ k)).norm_a (j k)
    have h7 := hsC k
    have h8 := (h (φ k)).s_nonneg (j k)
    refine max_le ?_ ?_
    · dsimp only; rw [(h (φ k)).on.1]; linarith
    · dsimp only; nlinarith [norm_nonneg (a (φ k) (j k))]⟩
  dsimp only at h4 h5
  have hs' := hs.comp hψ.tendsto_atTop
  have hp1 : ‖p.1‖ = 1 := tendsto_nhds_unique h4.norm (tendsto_const_nhds.congr fun k => ((h _).on.1 _).symm)
  have hadj : ∀ q ∈ G, inner ℝ q.2 p.2 = σ ^ 2 * inner ℝ q.1 p.1 := fun q hq => by
    obtain ⟨χ, hχ, hq'⟩ := extraction_forall_of_eventually fun k : ℕ => (hφ.comp hψ).tendsto_atTop.eventually (hc.approx hq (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
    choose y hy1 hy2 using hq'
    have hy : Tendsto y atTop (𝓝 q) := tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hy2 tendsto_one_div_add_atTop_nhds_zero_nat)
    have l1 : Tendsto (fun k => inner ℝ (y k).1 (e (φ (ψ (χ k))) (j (ψ (χ k))))) atTop (𝓝 (inner ℝ q.1 p.1)) :=
      ((continuous_fst.tendsto q).comp hy).inner (h4.comp hχ.tendsto_atTop)
    have l2 : Tendsto (fun k => inner ℝ (y k).2 (a (φ (ψ (χ k))) (j (ψ (χ k))))) atTop (𝓝 (inner ℝ q.2 p.2)) := by
      have m1 := (h5 q.2).comp hχ.tendsto_atTop
      have m2 : Tendsto (fun k => inner ℝ ((y k).2 - q.2) (a (φ (ψ (χ k))) (j (ψ (χ k))))) atTop (𝓝 0) := by
        have m3 : Tendsto (fun k => ‖(y k).2 - q.2‖ * (1 + C)) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_snd.tendsto q).comp hy)).mul_const (1 + C)
        refine squeeze_zero_norm (fun k => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) m3
        have h6 := (h (φ (ψ (χ k)))).norm_a (j (ψ (χ k)))
        have h7 := hsC (ψ (χ k))
        have h8 := (h (φ (ψ (χ k)))).s_nonneg (j (ψ (χ k)))
        nlinarith [norm_nonneg (a (φ (ψ (χ k))) (j (ψ (χ k))))]
      have m4 := m1.add m2
      rw [add_zero, real_inner_comm] at m4
      refine m4.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [inner_sub_left, real_inner_comm q.2]; ring
    refine tendsto_nhds_unique l2 (((hs'.comp hχ.tendsto_atTop).mul l1).congr fun k => ?_)
    exact ((h _).adj _ _ (hy1 k)).symm
  have hn2 : ‖p.2‖ ^ 2 = σ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hadj p hp, real_inner_self_eq_norm_sq, hp1]; ring
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun k => j (ψ k), p.1, p.2, hp, hadj, hp1, fun h0 => ?_, h4, ?_⟩
  · have h6 : Tendsto (fun k => (inner ℝ (e (φ (ψ k)) (j (ψ k))) u : ℝ) ^ 2) atTop (𝓝 0) := by
      have := (Filter.Tendsto.inner (𝕜 := ℝ) h4 (tendsto_const_nhds (x := u))).pow 2
      rwa [h0, zero_pow two_ne_zero] at this
    have h7 := ge_of_tendsto' h6 fun k => hj2 (ψ k)
    have h8 : 0 < θ ^ 2 * ‖u‖ ^ 2 / (2 * (M + 1)) := by positivity
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h6 : Tendsto (fun k => ‖a (φ (ψ k)) (j (ψ k)) - p.2‖ ^ 2) atTop (𝓝 0) := by
      have h7 := (hs'.sub ((h5 p.2).const_mul 2)).add_const (σ ^ 2)
      rw [real_inner_self_eq_norm_sq, hn2] at h7
      refine (h7.congr fun k => ?_).trans (le_of_eq (by ring_nf))
      rw [norm_sub_sq_real, hn2, (h _).norm_a]; rfl
    have h7 := h6.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h7

end Separation.Pick
