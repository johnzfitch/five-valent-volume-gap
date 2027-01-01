/-
The transform, part 27: the last statements of Theorem 1.1.
-/
import WaveTransform.TransformFar

namespace WaveTransform.Op

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Nice WaveTransform.Mover WaveTransform.Syn Omega

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

theorem ker_modes (hE : E.Adm) (hU : IsWaveFamily E U θ) (h : P2 E) : T hE hU h = 0 ↔ h.fst = 0 ∧ h.snd ∈ zeroModes E.graph := by
  rw [ker_iff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨inj h1, (Submodule.mem_orthogonal _ _).2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (h2 x hx).trans (inner_zero_right _)
  · intro ⟨h1, h2⟩
    refine ⟨?_, fun x hx => ?_⟩
    · rw [h1]; exact E.graph.zero_mem
    · exact ((Submodule.mem_orthogonal _ _).1 h2 x.2 ⟨x, hx, rfl⟩).trans (inner_zero_right _).symm

theorem recon (hE : E.Adm) (hU : IsWaveFamily E U θ) {h : P2 E} (hh : ∀ z, T hE hU z = 0 → inner ℝ h z = 0) : W hE hU (T hE hU h) = h := by
  have h1 : T hE hU (h - W hE hU (T hE hU h)) = 0 := by rw [map_sub, T_W, sub_self]
  have h2 : ‖h - W hE hU (T hE hU h)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hh _ h1, real_inner_comm, ← inner_T, h1, inner_zero_left, sub_zero]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))).symm

theorem diag (hE : E.Adm) (hU : IsWaveFamily E U θ) (h k : P2 E) (hh : ∀ z, T hE hU z = 0 → inner ℝ h z = 0) :
    Om E.graph h k ↔ (∀ z, T hE hU z = 0 → inner ℝ k z = 0) ∧ ∀ R, T hE hU k R =ᵐ[volume] fun σ => σ * T hE hU h R σ := by
  constructor
  · intro hk
    refine ⟨fun z hz => ?_, fun R => inter hE hU R.2 hk⟩
    rw [hk.symm ((ker_iff hE hU z).1 hz), inner_zero_right]
  · intro ⟨h1, h2⟩
    refine Om.of_adj (Close.graph_closed E) fun p q hpq => ?_
    rw [← recon hE hU hh, ← recon hE hU h1, ← inner_T, ← inner_T, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun R => ?_
    rw [inner_ms (wt_pos R.2), inner_ms (wt_pos R.2)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [inter hE hU R.2 hpq, h2 R] with σ a b
    simp only [a, b]; ring

end WaveTransform.Op
