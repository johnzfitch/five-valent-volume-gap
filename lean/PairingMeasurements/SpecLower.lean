/-
The number of levels below an energy, from below.
-/
import PairingMeasurements.SpecOverlap
import PairingMeasurements.SpecNear
import PairingMeasurements.SpecUpper

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

lemma norm_wav (s : ℕ) : ‖wav D L s‖ ^ 2 = gr D L s s := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans (inner_wavs s s)

/-- For large `n` the length is large. -/
lemma large_L (al be Δ C₀ Ct : ℝ) (hC₀ : 0 ≤ C₀) (X : ℝ) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → X ≤ L ∧ |L - Real.log D.n| ≤ 1 := by
  obtain ⟨n₀, h⟩ := exists_nat_ge (Real.exp C₀ + Real.exp (X + 1))
  refine ⟨n₀, fun D D' P P' L hs hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs.L_near hC₀ hn (by linarith [Real.exp_pos (X + 1)])
  have := (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n₀)).2 (by linarith [Real.exp_pos C₀] : Real.exp (X + 1) ≤ n₀)
  exact ⟨by linarith, h1⟩

/-- **The number of levels from below.** -/
theorem lower_count (al be Δ C₀ Ct E p δ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hp : 0 ≤ p) (hδ : 0 < δ) (hE : ∀ p', 0 ≤ p' → p' ≤ p → mm ((al - be + 1) / 2) p' ≤ E - δ) :
    ∃ (K : ℝ) (n₀ : ℕ), ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e →
      p * L / Real.pi - K ≤ ((univ.filter fun j => e j ≤ E).card : ℝ) := by
  have hY : 0 ≤ p / 2 := by linarith
  obtain ⟨c, C, n₁, hc, hC, hov⟩ := overlap al be Δ C₀ Ct (p / 2) hbe hY hC₀
  obtain ⟨C', n₂, hC', hres⟩ := wav_norm al be Δ C₀ Ct (p / 2) hbe hΔ hY hC₀
  obtain ⟨n₃, hn₃⟩ := large_L al be Δ C₀ Ct hC₀ (1 + 2 * C / c)
  have hπ := Real.pi_pos
  refine ⟨1 + (p / Real.pi) ^ 2 * (4 * C ^ 2 / c ^ 2) + 4 * (p / Real.pi) * (C' ^ 2 / (c * δ ^ 2)), max n₁ (max n₂ n₃), fun D D' P P' L h hn w e hd => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hL, -⟩ := hn₃ D D' P P' L h hn3
  have hCc : 0 ≤ 2 * C / c := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set S := ⌊p * L / Real.pi⌋₊ with hS
  have hS1 : (S : ℝ) ≤ p / Real.pi * L := (Nat.floor_le (by positivity)).trans (le_of_eq (by ring))
  have hS2 : p * L / Real.pi < S + 1 := Nat.lt_floor_add_one _
  have hy : ∀ s : Fin S, 0 ≤ ys L (s + 1) ∧ ys L (s + 1) ≤ p / 2 := fun s => by
    have h1 : ((s : ℕ) : ℝ) + 1 ≤ S := by exact_mod_cast s.2
    unfold ys
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by linarith)]; push_cast
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hS1) hπ.le
    have h3 : Real.pi * (p / Real.pi * L) = p * L := by field_simp
    linarith
  have hy' : ∀ s : Fin S, |ys L (s + 1)| ≤ p / 2 := fun s => by rw [abs_of_nonneg (hy s).1]; exact (hy s).2
  have hG : ∀ s : Fin S, c * L / 2 ≤ ‖wav D L (s + 1)‖ ^ 2 := fun s => by
    rw [norm_wav]
    have := (hov D D' P P' L h hn1 hL1 _ _ (Nat.le_add_left 1 s) (Nat.le_add_left 1 s) (hy' s) (hy' s)).2.1
    have h2 : 2 * C / c * c = 2 * C := by field_simp
    nlinarith
  set B := √(c * L / 2) with hB
  have hBp : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hB2 : B ^ 2 = c * L / 2 := Real.sq_sqrt (by positivity)
  have hN : ∀ s : Fin S, B ≤ ‖wav D L (s + 1)‖ := fun s => (sq_le_sq₀ hBp.le (norm_nonneg _)).1 (by rw [hB2]; exact hG s)
  let u : Fin S → EuclideanSpace ℂ (Fin D.n) := fun s => ((‖wav D L (s + 1)‖⁻¹ : ℝ) : ℂ) • wav D L (s + 1)
  have hinv : ∀ s : Fin S, 0 ≤ ‖wav D L (s + 1)‖⁻¹ ∧ ‖wav D L (s + 1)‖⁻¹ ≤ B⁻¹ := fun s => ⟨by positivity, inv_anti₀ hBp (hN s)⟩
  have nn : ∀ s : Fin S, ‖((‖wav D L (s + 1)‖⁻¹ : ℝ) : ℂ)‖ = ‖wav D L (s + 1)‖⁻¹ := fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hinv s).1]
  have key := hd.lower' (E := E) hδ (u := u) (m := fun s => lev ((al - be + 1) / 2) L (s + 1)) (g := B⁻¹ * B⁻¹ * C) (C := B⁻¹ * C')
    (fun s => by rw [norm_smul, nn]; exact inv_mul_cancel₀ (hBp.trans_le (hN s)).ne') (fun s s' hne => ?_) (fun s => ?_) (fun s => hE _ (by positivity) ?_)
  · have e1 : (S : ℝ) * (S * (B⁻¹ * B⁻¹ * C) ^ 2) ≤ (p / Real.pi) ^ 2 * (4 * C ^ 2 / c ^ 2) := by
      have : (S : ℝ) * (S * (B⁻¹ * B⁻¹ * C) ^ 2) = (S : ℝ) ^ 2 * (4 * C ^ 2 / (c ^ 2 * L ^ 2)) := by
        rw [show B⁻¹ * B⁻¹ = (B ^ 2)⁻¹ by field_simp, hB2]; field_simp; ring
      rw [this]
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg S) hS1 2
      refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have e2 : 2 * ((S : ℝ) * ((B⁻¹ * C') ^ 2 / δ ^ 2)) ≤ 4 * (p / Real.pi) * (C' ^ 2 / (c * δ ^ 2)) := by
      have : 2 * ((S : ℝ) * ((B⁻¹ * C') ^ 2 / δ ^ 2)) = S * (4 * C' ^ 2 / (c * L * δ ^ 2)) := by
        rw [mul_pow, inv_pow, hB2]; field_simp; ring
      rw [this]
      refine (mul_le_mul_of_nonneg_right hS1 (by positivity)).trans (le_of_eq ?_)
      field_simp
    linarith
  · simp only [u]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, nn, nn, inner_wavs, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    have h2 := (hov D D' P P' L h hn1 hL1 _ _ (Nat.le_add_left 1 s) (Nat.le_add_left 1 s') (hy' s) (hy' s')).1 (fun h => hne (Fin.ext (by omega)))
    exact mul_le_mul (mul_le_mul (hinv s).2 (hinv s').2 (hinv s').1 (by positivity)) h2 (abs_nonneg _) (by positivity)
  · simp only [u]
    rw [map_smul, smul_comm, ← smul_sub, norm_smul, nn]
    exact mul_le_mul (hinv s).2 (hres D D' P P' L h hn2 _ (hy' s)) (norm_nonneg _) (by positivity)
  · have := (hy s).2
    unfold ys at this
    rw [div_le_iff₀ (by linarith)] at this
    rw [div_le_iff₀ hL0]; linarith

end PairingMeasurements.Spec
