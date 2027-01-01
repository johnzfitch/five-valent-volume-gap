/-
"The Three Pairings on One State" (`pairings.tex`), Lemma "The wave", in the good order of the outer spins: explicit vectors near all eigenvectors at the fixed levels, and the
limits of their scalar products with a cut in the spin `l₂₃` (`good_wave`).
-/
import ThreePairings.WaveBase

namespace ThreePairings.Wave

open Matrix HalfStrip ConservedQuantity ConservedQuantity.Middle TwoReflections TwoReflections.Mode Filter Topology MeasureTheory PhaseRule ThreePairings.Word
open VolumeGap hiding ph ph_mul

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ}

/-- The number `g = j + 1 - δ_r / 2` of a record. -/
noncomputable def gg (m dn : ℕ) (lam : ℤ) (r : ℕ × ℕ) : ℝ := r.2 + 1 - delta m dn lam r.1 / 2

/-- The limit of the scalar products. -/
noncomputable def lim (m dn : ℕ) (lam : ℤ) (r r' : ℕ × ℕ) (k k' : ℕ) (c : ℝ) : ℝ :=
  if r.1 = r'.1 then ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * ((-1) ^ k * gg m dn lam r - (-1) ^ k' * gg m dn lam r') * t) else 0

/-- Vectors `W i k b` near all unit eigenvectors at the levels `(-1)^k q_i`, with the scalar products of the waves. -/
structure Waves (S m dn : ℕ) (lam : ℤ) (d : Fin 4 → ℕ) (e : ℕ → ℕ × ℕ) (W : ℕ → ℕ → (b : ℕ) → Sp (spins S d b)) : Prop where
  fixed : ∀ i, IsRecordOf S d m dn lam i (e i)
  near : ∀ i k, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ b in atTop, ∀ ψ, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) ψ → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖ψ - ζ • W i k b‖ ≤ η b
  inner : ∀ i i' k k', ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (fun b => inner ℂ (W i k b) (G S d b 0 (le c) (W i' k' b))) atTop (𝓝 (lim m dn lam (e i) (e i') k k' c : ℂ))

theorem good_wave (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    (hp : HasPattern m dn lam (d 0) (d 1) (d 2) (d 3)) : ∃ e W, Waves S m dn lam d e W := by
  obtain ⟨e, -, h⟩ := Count.fixed_wave_signs hS hn hpar hmn
  choose C B₀ h using h
  choose U hU using fun b => grid_iso (spins S d b)
  have hL := Real.tendsto_log_atTop.comp (bigM_tendsto d)
  -- the frequencies
  have hf : ∀ i, ∃ p : ℕ → ℝ, ∀ᶠ b in atTop, p b ∈ Set.Ioo (0 : ℝ) 1 ∧
      p b * Real.log (bigM d b) - 2 * gammaPhase (S / 2) (p b) + phase (triple m dn lam) ((e i).1.1 / 2) (p b) = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
        predictedLevel S m dn lam (bigM d b) i = (e i).1.1 * p b ∧
          ∀ k : ℕ, ∀ u : Gs (spins S d b) → ℂ,
            (∀ s, ∑ s', (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3) s s' : ℂ) * u s' = (-1) ^ k * q S d b i * u s) → ∑ s, ‖u s‖ ^ 2 = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
              ∑ s, ‖u s - ζ * wv S lam (e i).1.1 k (p b) (bigM d b) s‖ ^ 2 ≤ C i / Real.log (bigM d b) := fun i => by
    have ex : ∀ b, B₀ i ≤ b → _ := fun b hb => h i (b + d 0) (b + d 1) (b + d 2) (b + d 3) (pattern_shift hp b) (hb.trans le_secondSmallest) (bigM d b) rfl
    choose! p h1 h2 using ex
    refine ⟨p, ?_⟩
    filter_upwards [eventually_ge_atTop (B₀ i)] with b hb
    exact ⟨h1 b hb, h2 b hb⟩
  choose p hf using hf
  -- the reflection coefficients
  have ha : ∀ R : ℕ, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ (0 < R → Tendsto (Right.reflRight S lam R) (𝓝[>] 0) (𝓝 (a : ℂ))) := fun R => by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · exact ⟨1, Or.inl rfl, fun h1 => absurd h0 h1.ne'⟩
    · obtain ⟨a, h1, h2⟩ := refl_limit S lam h0
      exact ⟨a, h1, fun _ => h2⟩
  choose a ha1 ha using ha
  let σ : ℕ → ℕ → ℝ := fun i k => sgn (a (e i).1.1) (delta m dn lam (e i).1.1) (e i).1.2 k
  have hσ : ∀ i k, σ i k = 1 ∨ σ i k = -1 := fun i k => sgn_sq (ha1 _) _ _ _
  refine ⟨fun i => (e i).1, fun i k b => (σ i k : ℂ) • U b (ung (spins S d b) fun s => wv S lam (e i).1.1 k (p i b) (bigM d b) s), fun i => ⟨(e i).2, ?_⟩, fun i k => ⟨fun b => √|C i / Real.log (bigM d b)|, ?_, ?_⟩,
    fun i i' k k' c hc => ?_⟩
  · filter_upwards [hf i] with b h0
    obtain ⟨h1, h2, h3, _⟩ := h0
    exact ⟨p i b, h1, h3, h2⟩
  · have h1 := (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := C i)).div_atTop hL).abs
    simpa [Function.comp_def] using h1
  · filter_upwards [hf i] with b h0 ψ hψ
    obtain ⟨_, _, _, h4⟩ := h0
    obtain ⟨u, rfl⟩ := (hU b).exists_fun hψ.1
    have h6 := hψ.2.2
    have h7 := ((hU b).eigen _ u).2 h6
    have hu : ∑ s, ‖u s‖ ^ 2 = 1 := by rw [← ung_norm, ← (U b).norm_map, hψ.2.1, one_pow]
    obtain ⟨ζ, z1, z2⟩ := h4 k u (fun s => (h7 s).trans (by push_cast; rfl)) hu
    have hsq : (σ i k : ℂ) * σ i k = 1 := by rcases hσ i k with h | h <;> rw [h] <;> norm_num
    refine ⟨ζ * σ i k, ?_, ?_⟩
    · rw [norm_mul, z1, one_mul, Complex.norm_real]
      rcases hσ i k with h | h <;> rw [h] <;> norm_num
    · have e1 : U b (ung (spins S d b) u) - (ζ * σ i k) • ((σ i k : ℂ) • U b (ung (spins S d b) fun s => wv S lam (e i).1.1 k (p i b) (bigM d b) s)) =
          U b (ung (spins S d b) fun s => u s - ζ * wv S lam (e i).1.1 k (p i b) (bigM d b) s) := by
        rw [smul_smul, mul_assoc, hsq, mul_one]
        have e2 : ung (spins S d b) (fun s => u s - ζ * wv S lam (e i).1.1 k (p i b) (bigM d b) s) = ung (spins S d b) u - ζ • ung (spins S d b) fun s => wv S lam (e i).1.1 k (p i b) (bigM d b) s := by
          ext s
          change Star.star _ * (u s - ζ * _) = Star.star _ * u s - ζ * (Star.star _ * _)
          ring
        rw [e2, map_sub, map_smul]
      rw [e1, (U b).norm_map]
      refine Real.le_sqrt_of_sq_le ?_
      rw [ung_norm]
      exact z2.trans (le_abs_self _)
  · have i1 := wave_inner hS hn hp (e i).1.1 (e i').1.1 k k' hc hU ((hf i).mono fun b h => h.1) ((hf i').mono fun b h => h.1)
    have i2 := wave_limit (e i).2 (e i').2 ha1 ha (bigM_tendsto d) ((hf i).mono fun b h => h.1.1) ((hf i').mono fun b h => h.1.1) (delta m dn lam) (e i).1.2 (e i').1.2
      (freq_limit (S := S) (bigM_tendsto d) ((hf i).mono fun b h => ⟨h.1, h.2.1⟩)) (freq_limit (S := S) (bigM_tendsto d) ((hf i').mono fun b h => ⟨h.1, h.2.1⟩)) k k' c
    have i3 := (i1.const_mul ((σ i k * σ i' k' : ℝ) : ℂ)).add i2
    rw [mul_zero, zero_add] at i3
    refine i3.congr fun b => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [σ]
    push_cast; ring

end ThreePairings.Wave
