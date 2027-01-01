/-
"The Three Pairings on One State" (`pairings.tex`), Lemma "The wave": in the good order the exponent of the pair 23 is uniform on every eigenvector at a fixed level
(`good_law`), and the eigenvectors with suitable phases have the scalar products of the waves (`good_off`).
-/
import ThreePairings.WaveGood
import ThreePairings.WaveMean

namespace ThreePairings.Wave

open Matrix VolumeGap HalfStrip ConservedQuantity Filter Topology MeasureTheory ThreePairings.Word

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ}

/-- The scalar products of near vectors. -/
lemma inner_near {b : ℕ} (hb : Fine S d b) (k : Fin 6) (c : ℝ) {v v' w w' : Sp (spins S d b)} (h1 : ‖v‖ ≤ 1) (h2 : ‖w'‖ ≤ 2) :
    ‖inner ℂ v (G S d b k (le c) v') - inner ℂ w (G S d b k (le c) w')‖ ≤ ‖v' - w'‖ + 2 * ‖v - w‖ := by
  have e : inner ℂ v (G S d b k (le c) v') - inner ℂ w (G S d b k (le c) w') = inner ℂ v (G S d b k (le c) (v' - w')) + inner ℂ (v - w) (G S d b k (le c) w') := by
    rw [map_sub, inner_sub_right, inner_sub_left]; ring
  have n : ∀ x, ‖G S d b k (le c) x‖ ≤ ‖x‖ := fun x => by
    have := hb.le_const (k := k) (f := le c) zero_le_one (fun t _ => norm_le_le c t) x
    rwa [one_mul] at this
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · calc _ ≤ 1 * ‖v' - w'‖ := mul_le_mul h1 (n _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((n _).trans h2) (norm_nonneg _)

lemma lim_self (r : ℕ × ℕ) (k : ℕ) (c : ℝ) : lim m dn lam r r k k c = c := by
  unfold lim; rw [ite_eq_left rfl]; simp

/-- **The law of the pair 23 in the good order.** -/
theorem good_law {e : ℕ → ℕ × ℕ} {W : ℕ → ℕ → (b : ℕ) → Sp (spins S d b)} (hW : Waves S m dn lam d e W) (i : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Small (levelSet S d i) fun b ψ => |dist S d b 0 ψ c - c| := by
  have one : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ k, ∀ ε > 0, ∀ᶠ b in atTop, ∀ ψ, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) ψ → |dist S d b 0 ψ c - c| ≤ ε := fun c hc k ε hε => by
    obtain ⟨η, h1, h2⟩ := hW.near i k
    have h3 := hW.inner i i k k c hc
    rw [lim_self] at h3
    have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 h3).eventually_le_const (half_pos hε)
    filter_upwards [fine_ev S d, h2, h1.eventually_le_const (show 0 < min 1 (ε / 6) by positivity), h4] with b hb h5 h6 h7 ψ hψ
    obtain ⟨ζ, z1, z2⟩ := h5 ψ hψ
    have hψ1 := hψ.2.1
    have h8 := z2.trans h6
    have h9 := h8.trans (min_le_left _ _)
    have h10 := h8.trans (min_le_right _ _)
    have nw : ‖ζ • W i k b‖ ≤ 2 := by
      have := norm_sub_norm_le (ζ • W i k b) ψ
      rw [norm_sub_rev] at this; linarith
    have q1 := inner_near hb 0 c (v := ψ) (v' := ψ) (w := ζ • W i k b) hψ1.le nw
    have e1 : inner ℂ (ζ • W i k b) (G S d b 0 (le c) (ζ • W i k b)) = inner ℂ (W i k b) (G S d b 0 (le c) (W i k b)) := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', z1]; simp
    rw [e1, G_sq_le] at q1
    have q2 : |dist S d b 0 ψ c - c| = ‖((‖G S d b 0 (le c) ψ‖ ^ 2 : ℝ) : ℂ) - (c : ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; rfl
    rw [q2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (W i k b) (G S d b 0 (le c) (W i k b))) _).trans ?_
    linarith
  have both : ∀ c ∈ Set.Ico (0 : ℝ) 1, Small (levelSet S d i) fun b ψ => |dist S d b 0 ψ c - c| := fun c hc ε hε => by
    filter_upwards [one c hc 0 ε hε, one c hc 1 ε hε] with b h1 h2 ψ hψ
    obtain ⟨s, hs, h3⟩ := hψ
    rcases hs with rfl | hs
    · exact h1 ψ (by rwa [pow_zero])
    · rw [Set.mem_singleton_iff.1 hs] at h3; exact h2 ψ (by rwa [pow_one])
  rcases lt_or_eq_of_le hc.2 with h | rfl
  · exact both c ⟨hc.1, h⟩
  intro ε hε
  set c := max 0 (1 - ε / 2) with hcd
  have c1 : c < 1 := max_lt one_pos (by linarith)
  filter_upwards [fine_ev S d, both c ⟨le_max_left _ _, c1⟩ (ε / 2) (half_pos hε)] with b hb h1 ψ hψ
  have h2 := (abs_le.1 (h1 ψ hψ)).1
  have h3 := dist_mono b 0 ψ c1.le
  have h4 : dist S d b 0 ψ 1 ≤ 1 := by
    have := hb.le_const (k := 0) (f := le 1) zero_le_one (fun t _ => norm_le_le 1 t) ψ
    obtain ⟨s, -, h5⟩ := hψ
    rw [h5.2.1, mul_one] at this
    exact pow_le_one₀ (norm_nonneg _) this
  have h5 : 1 - ε / 2 ≤ c := le_max_right _ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The eigenvectors with the scalar products of the waves, for the cuts of the exponent of the pair 23. -/
def Off (S m dn : ℕ) (lam : ℤ) (d : Fin 4 → ℕ) : Prop :=
  ∃ Ψ : ℕ → ℕ → (b : ℕ) → Sp (spins S d b), (∀ i k, ∀ᶠ b in atTop, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) (Ψ i k b)) ∧
    ∀ i i' k k' r r', IsRecordOf S d m dn lam i r → IsRecordOf S d m dn lam i' r' → ∀ c ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun b => inner ℂ (Ψ i k b) (G S d b 0 (le c) (Ψ i' k' b))) atTop (𝓝 (lim m dn lam r r' k k' c : ℂ))

/-- There are eigenvectors at all fixed levels. -/
lemma exists_state (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i k : ℕ) : ∀ᶠ b in atTop, ∃ ψ, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) ψ := by
  have h := (Finset.eventually_all (Finset.range (i + 1))).2 fun j _ => simple_levels hS d hd j
  filter_upwards [h] with b hb
  obtain ⟨u, h1, h2⟩ := exists_unit_vector (M := gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) gridMatrix_isHermitian (i := i)
    fun j hj => (hb j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).2
  obtain ⟨u', h3, h4⟩ : ∃ u' : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3) → ℂ,
      (∀ s, ∑ s', (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3) s s' : ℂ) * u' s' = (((-1) ^ k * q S d b i : ℝ) : ℂ) * u' s) ∧ ∑ s, ‖u' s‖ ^ 2 = 1 := by
    rcases Nat.even_or_odd k with hk | hk
    · exact ⟨u, fun s => by rw [hk.neg_one_pow, one_mul]; exact h1 s, h2⟩
    · refine ⟨fun s => (-1) ^ TwoReflections.Mode.dia S s * u s, fun s => ?_, ?_⟩
      · refine (TwoReflections.Count.flip_eigen hS (μ := (((-1) ^ k * q S d b i : ℝ) : ℂ)) (fun s => ?_) s)
        rw [hk.neg_one_pow, h1 s]; push_cast; unfold q; ring
      · rw [← h2]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  obtain ⟨U, hU⟩ := grid_iso (spins S d b)
  refine ⟨U (ung (spins S d b) u'), hU.mem _, ?_, (hU.eigen _ u').1 h3⟩
  rw [U.norm_map]
  have := (ung_norm (spins S d b) u').trans h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem good_off (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0)
    {e : ℕ → ℕ × ℕ} {W : ℕ → ℕ → (b : ℕ) → Sp (spins S d b)} (hW : Waves S m dn lam d e W) : Off S m dn lam d := by
  have ex : ∀ i k, ∃ Ψ : (b : ℕ) → Sp (spins S d b), (∀ᶠ b in atTop, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) (Ψ b)) ∧ Tendsto (fun b => ‖Ψ b - W i k b‖) atTop (𝓝 0) := fun i k => by
    obtain ⟨η, h1, h2⟩ := hW.near i k
    have h3 : ∀ᶠ b in atTop, ∃ φ, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) φ ∧ ‖φ - W i k b‖ ≤ η b := by
      filter_upwards [exists_state hS hd i k, h2] with b ⟨ψ, h4⟩ h5
      obtain ⟨ζ, z1, z2⟩ := h5 ψ h4
      have z3 : (starRingEnd ℂ) ζ * ζ = 1 := by rw [Complex.conj_mul', z1]; simp
      have z4 : ‖(starRingEnd ℂ) ζ‖ = 1 := by rw [RCLike.norm_conj, z1]
      refine ⟨(starRingEnd ℂ) ζ • ψ, ⟨Submodule.smul_mem _ _ h4.1, by rw [norm_smul, z4, h4.2.1, one_mul], ?_⟩, ?_⟩
      · rw [map_smul, smul_comm, h4.2.2, smul_comm]
      · have e1 : (starRingEnd ℂ) ζ • ψ - W i k b = (starRingEnd ℂ) ζ • (ψ - ζ • W i k b) := by rw [smul_sub, smul_smul, z3, one_smul]
        rw [e1, norm_smul, z4, one_mul]; exact z2
    obtain ⟨N, h4⟩ := eventually_atTop.1 h3
    choose! Ψ h5 h6 using h4
    exact ⟨Ψ, eventually_atTop.2 ⟨N, h5⟩, squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_atTop.2 ⟨N, h6⟩) h1⟩
  choose Ψ h1 h2 using ex
  refine ⟨Ψ, h1, fun i i' k k' r r' hr hr' c hc => ?_⟩
  rw [record_unique hn hpar hr (hW.fixed i), record_unique hn hpar hr' (hW.fixed i')]
  have h3 := hW.inner i i' k k' c hc
  have h4 : Tendsto (fun b => ‖Ψ i' k' b - W i' k' b‖ + 2 * ‖Ψ i k b - W i k b‖) atTop (𝓝 0) := by simpa using (h2 i' k').add ((h2 i k).const_mul 2)
  have h5 : Tendsto (fun b => inner ℂ (Ψ i k b) (G S d b 0 (le c) (Ψ i' k' b)) - inner ℂ (W i k b) (G S d b 0 (le c) (W i' k' b))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [fine_ev S d, h1 i k, h1 i' k', (h2 i' k').eventually_le_const one_pos] with b hb h6 h7 h8
    refine inner_near hb 0 c h6.2.1.le ?_
    have := norm_sub_norm_le (W i' k' b) (Ψ i' k' b)
    rw [norm_sub_rev, h7.2.1] at this; linarith
  have := h5.add h3
  rw [zero_add] at this
  exact this.congr fun b => by ring

end ThreePairings.Wave
