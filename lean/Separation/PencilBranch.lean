/-
Analytic perturbation theory: near an isolated value of finite multiplicity the values of an analytic symmetric pencil are analytic functions, with the exact multiplicities (Rellich).
Induction on the multiplicity: subtract a scalar function that makes the pencil vanish on a fixed vector, divide by the first power, and split.
-/
import Separation.PencilFin

namespace Separation.Pencil

open Filter Topology Set ContinuousLinearMap Module
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The dimensions for one pencil have the full sum. -/
theorem sum_ker {A B : V →L[ℝ] V} (hA : Sy A) (hB : Sy B) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    ∃ Z : Finset ℝ, (∀ κ, κ ∈ Z ↔ ker A B κ ≠ ⊥) ∧ ∑ κ ∈ Z, finrank ℝ (ker A B κ) = finrank ℝ V := by
  have inj : Function.Injective (A : V →ₗ[ℝ] V) := (injective_iff_map_eq_zero _).2 fun x hx => by
    by_contra h
    have := hp x h
    rw [show A x = 0 from hx, inner_zero_left] at this
    exact lt_irrefl _ this
  let A' : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℝ] V) inj
  let T : V →ₗ[ℝ] V := (A'.symm : V →ₗ[ℝ] V).comp (B : V →ₗ[ℝ] V)
  have hT : ∀ x, A (T x) = B x := fun x => A'.apply_symm_apply (B x)
  let p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => inner ℝ (A x) y) (fun x y z => by rw [map_add, inner_add_left]) (fun c x y => by rw [map_smul, inner_smul_left]; rfl)
    (fun x y z => inner_add_right _ _ _) (fun c x y => inner_smul_right _ _ _)
  obtain ⟨Z, h1, h2⟩ := sum_finrank p (fun x y => by show inner ℝ (A x) y = inner ℝ (A y) x; rw [hA, real_inner_comm]) hp T fun x y => by
    show inner ℝ (A (T x)) y = inner ℝ (A x) (T y)
    rw [hT, hB, hA, hT]
  have e : ∀ κ, End.eigenspace T κ = ker A B κ := fun κ => by
    ext x
    rw [End.mem_eigenspace_iff, mem_ker, ← hT]
    exact ⟨fun h => by rw [h, map_smul], fun h => inj (by show A (T x) = A (κ • x); rw [h, map_smul])⟩
  exact ⟨Z, fun κ => by rw [h1, e], by rw [← h2]; exact Finset.sum_congr rfl fun κ _ => by rw [e]⟩

/-- A function with values `≥` a count and the same total is the count. -/
lemma count_eq {ι : Type*} [Fintype ι] [DecidableEq ℝ] (v : ι → ℝ) (d : ℝ → ℕ) (Z : Finset ℝ) (hZ : ∀ κ, κ ∈ Z ↔ d κ ≠ 0) (hs : ∑ κ ∈ Z, d κ = Fintype.card ι)
    (h : ∀ i, d (v i) = (Finset.univ.filter fun j => v j = v i).card) (κ : ℝ) : d κ = (Finset.univ.filter fun j => v j = κ).card := by
  by_cases hκ : ∃ i, v i = κ
  · obtain ⟨i, rfl⟩ := hκ; exact h i
  · push Not at hκ
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => hκ j)]
    by_contra hne
    set S := Finset.univ.image v with hS
    have hsub : insert κ S ⊆ Z := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (hZ _).2 hne
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hZ _).2 (by rw [h i]; exact (Finset.card_pos.2 ⟨i, by simp⟩).ne')
    have hnot : κ ∉ S := fun hx => by obtain ⟨i, -, e⟩ := Finset.mem_image.1 hx; exact hκ i e
    have h1 := Finset.sum_le_sum_of_subset (f := d) hsub
    rw [Finset.sum_insert hnot, hs] at h1
    have h2 : ∑ κ ∈ S, d κ = Fintype.card ι := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_image v Finset.univ]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h i
    omega

omit [FiniteDimensional ℝ V] in
lemma ker_scalar {A B : V →L[ℝ] V} (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) {τ : ℝ} (h : B = τ • A) (θ : ℝ) : finrank ℝ (ker A B θ) = if θ = τ then finrank ℝ V else 0 := by
  subst h
  split_ifs with h
  · subst h
    have : ker A (θ • A) θ = ⊤ := by ext x; simp [mem_ker]
    rw [this, finrank_top]
  · have : ker A (τ • A) θ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      by_contra hne
      have h1 : (τ - θ) • A x = 0 := by rw [sub_smul, sub_eq_zero]; exact mem_ker.1 hx
      have h2 := (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm h))
      have := hp x hne
      rw [h2, inner_zero_left] at this
      exact lt_irrefl _ this
    rw [this, finrank_bot]

/-- A radius that separates the points of a finite set. -/
lemma exists_radius (Z : Finset ℝ) (r : ℝ → ℝ) (hr : ∀ κ ∈ Z, 0 < r κ) : ∃ ρ > 0, (∀ κ ∈ Z, ρ ≤ r κ) ∧ ∀ κ ∈ Z, ∀ κ' ∈ Z, κ ≠ κ' → 2 * ρ ≤ |κ - κ'| := by
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ κ ∈ Z, ρ ≤ r κ := (Finset.eventually_all Z).2 fun κ hκ => by
    filter_upwards [Ioo_mem_nhdsGT (hr κ hκ)] with ρ h using h.2.le
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ κ ∈ Z, ∀ κ' ∈ Z, κ ≠ κ' → 2 * ρ ≤ |κ - κ'| := (Finset.eventually_all Z).2 fun κ _ => (Finset.eventually_all Z).2 fun κ' _ => by
    by_cases h : κ = κ'
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · have : 0 < |κ - κ'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 h); positivity
      filter_upwards [Ioo_mem_nhdsGT this] with ρ hρ _
      linarith [hρ.2]
  obtain ⟨ρ, a, b, c⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (h1.and h2)).exists
  exact ⟨ρ, a, b, c⟩

/-- Division by the first power. -/
theorem lift {n : ℕ} (hn : finrank ℝ V = n) {A B C : ℝ → V →L[ℝ] V} {τ : ℝ → ℝ} {r : ℕ} (hr : r ≠ 0) (hA : ContinuousAt A 0) (hp : ∀ x, x ≠ 0 → 0 < inner ℝ (A 0 x) x)
    (sA : ∀ᶠ t in 𝓝 0, Sy (A t)) (sC : ∀ᶠ t in 𝓝 0, Sy (C t)) (hτ : AnalyticAt ℝ τ 0) {θ₀ : ℝ} (h0 : τ 0 = θ₀) (hB0 : B 0 = θ₀ • A 0) (hC : ∀ᶠ t in 𝓝 0, B t - τ t • A t = t ^ r • C t)
    (H : ∀ κ, Br A C κ (finrank ℝ (ker (A 0) (C 0) κ))) : Br A B θ₀ n := by
  classical
  obtain ⟨Z, hZ, hsum⟩ := sum_ker sA.self_of_nhds sC.self_of_nhds hp
  choose e e1 ε e2 e3 using H
  obtain ⟨ρ, hρ, r1, r2⟩ := exists_radius Z ε fun κ _ => e2 κ
  let ι := Σ κ : Z, Fin (finrank ℝ (ker (A 0) (C 0) κ))
  have cι : Fintype.card ι = n := by
    rw [Fintype.card_sigma, ← hn, ← hsum, ← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun κ _ => Fintype.card_fin _
  let q : Fin n ≃ ι := (Fintype.equivFinOfCardEq cι).symm
  let v : ι → ℝ → ℝ := fun i t => e i.1 i.2 t
  refine ⟨fun i t => τ t + t ^ r * v (q i) t, fun i => ⟨hτ.add ((analyticAt_id.pow r).mul (e1 _ _).1), by simp [hr, h0]⟩, 1, one_pos, ?_⟩
  have c1 : ∀ᶠ t in 𝓝 0, ∀ i : ι, |v i t - i.1| < ρ := eventually_all.2 fun i => by
    have := Metric.continuousAt_iff'.1 (e1 i.1 i.2).1.continuousAt ρ hρ
    simpa only [Real.dist_eq, (e1 i.1 i.2).2] using this
  have c2 : ∀ᶠ t in 𝓝 0, ∀ κ ∈ Z, ∀ θ, |θ - κ| < ε κ → finrank ℝ (ker (A t) (C t) θ) = (Finset.univ.filter fun i => e κ i t = θ).card := (Finset.eventually_all Z).2 fun κ _ => by
    filter_upwards [e3 κ] with t ht θ hθ
    rw [ht θ hθ]
  filter_upwards [c1, c2, pos_near hA hp, sA, sC, hC] with t t1 t2 t3 t4 t5 t6 θ _
  by_cases ht : t = 0
  · subst ht
    rw [ker_scalar hp hB0]
    by_cases hθ : θ = θ₀
    · subst hθ
      rw [ite_eq_left rfl, hn, Finset.filter_true_of_mem fun i _ => by simp [hr, h0], Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right hθ, Finset.filter_false_of_mem fun i _ h => hθ (by rw [← h]; simp [hr, h0]), Finset.card_empty]
  · have hT : t ^ r ≠ 0 := pow_ne_zero _ ht
    set κ := (θ - τ t) / t ^ r with hκ
    have ek : ker (A t) (B t) θ = ker (A t) (C t) κ := by
      ext x
      rw [mem_ker, mem_ker]
      have h1 : B t x - τ t • A t x = t ^ r • C t x := DFunLike.congr_fun t6 x
      have h2 : θ • A t x = τ t • A t x + t ^ r • κ • A t x := by rw [smul_smul, ← add_smul]; congr 1; rw [hκ]; field_simp; ring
      rw [h2, ← sub_eq_iff_eq_add', h1]
      exact (smul_right_injective V hT).eq_iff
    -- the count for the reduced pencil
    obtain ⟨Z', hZ', hs'⟩ := sum_ker t4 t5 t3
    have key := count_eq (fun i : ι => v i t) (fun κ => finrank ℝ (ker (A t) (C t) κ)) Z' (fun κ => by rw [hZ', Ne, Ne, Submodule.finrank_eq_zero]) (by rw [hs', hn, cι]) (fun i => by
      have h1 := t2 i.1 i.1.2 (v i t) ((t1 i).trans_le (r1 _ i.1.2))
      rw [h1]
      refine Finset.card_bij (fun j _ => (⟨i.1, j⟩ : ι)) (fun j hj => ?_) (fun j _ j' _ h => ?_) fun j hj => ?_
      · simpa [v] using hj
      · exact eq_of_heq (Sigma.mk.inj h).2
      · have h3 : v j t = v i t := by simpa using hj
        have h4 : j.1 = i.1 := by
          by_contra hne
          have h5 := r2 _ j.1.2 _ i.1.2 fun h => hne (Subtype.ext h)
          have h6 := t1 j
          rw [h3] at h6
          have h7 : |(j.1 : ℝ) - i.1| ≤ |v i t - j.1| + |v i t - i.1| := by
            rw [abs_sub_comm (v i t) (j.1 : ℝ)]; exact abs_sub_le _ _ _
          linarith [t1 i]
        obtain ⟨j1, j2⟩ := j
        dsimp only at h4
        subst h4
        exact ⟨j2, by simpa [v] using h3, rfl⟩) κ
    rw [ek, key]
    refine (Finset.card_bij (fun i _ => q i) (fun i hi => ?_) (fun i _ j _ h => q.injective h) fun j hj => ⟨q.symm j, ?_, q.apply_symm_apply j⟩).symm
    · have : τ t + t ^ r * v (q i) t = θ := by simpa using hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hκ, eq_div_iff hT]; linarith
    · have : v j t = κ := by simpa using hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, q.apply_symm_apply]
      rw [this, hκ]; field_simp; ring

end Separation.Pencil
