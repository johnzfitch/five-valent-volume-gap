/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy bound of the states (`energy_state`). The reading theorem gives the value of `Q` up to `M²`, the
quadratic identity bounds the energy of `V ψ` by the masses of the bands, and `loc_energy` puts this bound into one band of one sector.
-/
import PairingMeasurements.StateLocB
import PairingMeasurements.StateCaccC
import ConservedQuantity.ReadMain
import ConservedQuantity.ShareMain
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form

/-- Functions of two disjoint pairs commute. -/
lemma op_far {a : Fin 5 → ℕ} {I K J L : Fin 5} (hIK : I ≠ K) (hJL : J ≠ L) (h1 : I ≠ J) (h2 : I ≠ L) (h3 : K ≠ J) (h4 : K ≠ L) (f g : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    op a I K f (op a J L g v) = op a J L g (op a I K f v) := by
  have e : pairCas a I K * pairCas a J L = pairCas a J L * pairCas a I K := by
    rw [pairCas_eq a hIK, pairCas_eq a hJL]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, StateQuad.dot_dot_comm (spinComm a h1) (spinComm a h2) (spinComm a h3) (spinComm a h4)]
    module
  have e2 := pairFun_commute a I K e fun l => (f l : ℂ)
  have e3 := pairFun_commute a J L e2.symm fun l => (g l : ℂ)
  unfold op fn
  rw [← act_mul, ← act_mul, e3]

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- From the normalised operator to `Q`. -/
lemma value_lin {a : Fin 5 → ℕ} (hA0 : 0 < scaleA a) {ψ : EuclideanSpace ℂ (SpinIndex a)} {x : ℝ} (h1 : toEuclideanLin (calQ a) ψ = (x : ℂ) • ψ) :
    toEuclideanLin (opQ a) ψ = (((casR (a 1) + casR (a 2)) * (casR (a 3) + casR (a 4)) / 4 + scaleA a ^ 2 / 8 * (x - (casR (a 0) + (((a 1 : ℝ) - a 2) / 2) ^ 2 + (((a 3 : ℝ) - a 4) / 2) ^ 2 - 1)) : ℝ) : ℂ) • ψ := by
  unfold calQ at h1
  rw [Form.act_add, StateQuad.act_smul, StateQuad.act_sub, StateQuad.act_smul, StateQuad.act_smul, Form.act_one] at h1
  generalize scaleA a = A at *
  generalize (casR (a 1) + casR (a 2)) * (casR (a 3) + casR (a 4)) / 4 = P at *
  generalize casR (a 0) + (((a 1 : ℝ) - a 2) / 2) ^ 2 + (((a 3 : ℝ) - a 4) / 2) ^ 2 - 1 = c at *
  have h7 : ((A ^ 2 / 8 : ℝ) : ℂ) * ((8 / A ^ 2 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul]; exact_mod_cast (by field_simp : A ^ 2 / 8 * (8 / A ^ 2) = 1)
  have h8 := congrArg (fun z => ((A ^ 2 / 8 : ℝ) : ℂ) • z) h1
  simp only [smul_add, smul_smul, h7, one_smul] at h8
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
  linear_combination (norm := module) h8

/-- The value of `Q` on the states. -/
theorem value_Q (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∃ q : ℝ, toEuclideanLin (opQ (spins S d b)) ψ = (q : ℂ) • ψ ∧
    |q - (casR (b + d 0) + casR (b + d 1)) * (casR (b + d 2) + casR (b + d 3)) / 4| ≤ G * (b + 1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) ^ 2 := by
  obtain ⟨m, dn, lam, hp⟩ := exists_isPattern hS d hev
  obtain ⟨r, hr⟩ := Share.exists_record_of d hS hp.2.2.1 hp.parity hp.2.2.2.1 i
  obtain ⟨C, hC⟩ := Read.reading_of_cluster hp hr
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = d 0 + d 1 + d 2 + d 3 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (r.1 / 2 + 1 : ℝ) ^ 2 + 1 + (casR S + T ^ 2 + T ^ 2 + 1) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; unfold casR; positivity
  have hrest : ∀ᶠ b in atTop, C * bigM d b ^ (-(1 / 4) : ℝ) * Real.log (bigM d b) ^ 4 ≤ 1 := by
    have h1 : Tendsto (fun x : ℝ => C * (Real.log x ^ (4 : ℝ) / x ^ (1 / 4 : ℝ))) atTop (𝓝 (C * 0)) := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).const_mul _
    rw [mul_zero] at h1
    filter_upwards [(h1.comp (ThreePairings.Word.bigM_tendsto d)).eventually_le_const one_pos, (ThreePairings.Word.bigM_tendsto d).eventually_gt_atTop 0] with b h2 h3
    refine le_trans (le_of_eq ?_) h2
    simp only [Function.comp_apply]
    rw [Real.rpow_neg h3.le, div_eq_inv_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  refine ⟨Z, hZ0, ?_⟩
  filter_upwards [hC, hrest] with b hb hb1 ψ hψ
  obtain ⟨p, hpf, hb⟩ := hb
  have hψ' : ∃ s ∈ ({1, -1} : Set ℝ), IsUnitEigen (spins S d b) (s * q S d b i) ψ := by
    rcases hψ with h | h
    · exact ⟨1, by simp, by rw [one_mul]; exact h⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul]; exact h⟩
  obtain ⟨s, hs, hψ'⟩ := hψ'
  obtain ⟨x, y, h1, -, h3⟩ := hb s hs ψ hψ'
  have h3 := (Complex.abs_re_le_norm _).trans (h3.trans hb1)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | hs; · norm_num
                             · rw [Set.mem_singleton_iff.1 hs]; norm_num
  have h4 : ((x + Complex.I * y : ℂ) - ((r.1 / 2 : ℝ) + Complex.I * (s * p : ℝ)) ^ 2).re = x - ((r.1 / 2 : ℝ) ^ 2 - p ^ 2) := by
    rw [mul_comm Complex.I (y : ℂ), mul_comm Complex.I ((s * p : ℝ) : ℂ), Complex.sub_re, pow_two, Complex.mul_re, Complex.add_re, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination p ^ 2 * hs2
  rw [h4] at h3
  have hp0 := hpf.1.1; have hp1 := hpf.1.2
  have hr0 : (0 : ℝ) ≤ r.1 := r.1.cast_nonneg
  have hx : |x| ≤ (r.1 / 2 + 1 : ℝ) ^ 2 + 1 := by
    have h5 := abs_le.1 h3
    have h6 : p ^ 2 ≤ 1 := by nlinarith
    have h7 : 0 ≤ p ^ 2 := sq_nonneg p
    have h8 : (r.1 / 2 + 1 : ℝ) ^ 2 = (r.1 / 2 : ℝ) ^ 2 + r.1 + 1 := by ring
    have h9 : 0 ≤ (r.1 / 2 : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le, h8]; constructor <;> linarith [h5.1, h5.2]
  -- from the normalised operator to `Q`
  obtain ⟨A, hA⟩ : ∃ A, A = scaleA (spins S d b) := ⟨_, rfl⟩
  have e1 : (spins S d b 1 : ℝ) = b + d 0 := by change (((b + d 0 : ℕ)) : ℝ) = _; push_cast; ring
  have e2 : (spins S d b 2 : ℝ) = b + d 1 := by change (((b + d 1 : ℕ)) : ℝ) = _; push_cast; ring
  have e3 : (spins S d b 3 : ℝ) = b + d 2 := by change (((b + d 2 : ℕ)) : ℝ) = _; push_cast; ring
  have e4 : (spins S d b 4 : ℝ) = b + d 3 := by change (((b + d 3 : ℕ)) : ℝ) = _; push_cast; ring
  have g0 := (d 0).cast_nonneg (α := ℝ); have g1 := (d 1).cast_nonneg (α := ℝ); have g2 := (d 2).cast_nonneg (α := ℝ); have g3 := (d 3).cast_nonneg (α := ℝ)
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have hTr : (T : ℝ) = d 0 + d 1 + d 2 + d 3 := by rw [hT]; push_cast; ring
  have hA1 : A = b + T / 4 + 1 := by rw [hA]; unfold scaleA; rw [e1, e2, e3, e4, hTr]; ring
  have hA0 : 0 < A := by rw [hA1]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = casR (spins S d b 0) + (((spins S d b 1 : ℝ) - spins S d b 2) / 2) ^ 2 + (((spins S d b 3 : ℝ) - spins S d b 4) / 2) ^ 2 - 1 := ⟨_, rfl⟩
  have hc1 : |c| ≤ casR S + T ^ 2 + T ^ 2 + 1 := by
    have q0 : 0 ≤ casR (spins S d b 0) := by unfold casR; positivity
    have q1 : (((spins S d b 1 : ℝ) - spins S d b 2) / 2) ^ 2 ≤ (T : ℝ) ^ 2 := by rw [e1, e2]; exact sq_le_sq' (by linarith) (by linarith)
    have q2 : (((spins S d b 3 : ℝ) - spins S d b 4) / 2) ^ 2 ≤ (T : ℝ) ^ 2 := by rw [e3, e4]; exact sq_le_sq' (by linarith) (by linarith)
    have q3 : casR (spins S d b 0) = casR S := rfl
    rw [hc, abs_le]; constructor <;> linarith [sq_nonneg (((spins S d b 1 : ℝ) - spins S d b 2) / 2), sq_nonneg (((spins S d b 3 : ℝ) - spins S d b 4) / 2)]
  refine ⟨_, value_lin (hA ▸ hA0) h1, ?_⟩
  · rw [← hA, ← hc]
    change |(casR (spins S d b 1) + casR (spins S d b 2)) * (casR (spins S d b 3) + casR (spins S d b 4)) / 4 + A ^ 2 / 8 * (x - c) -
      (casR (spins S d b 1) + casR (spins S d b 2)) * (casR (spins S d b 3) + casR (spins S d b 4)) / 4| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 / 8), ← hT, mul_comm]
    have h9 : |x - c| ≤ Z := by rw [hZ]; exact (abs_sub _ _).trans (add_le_add hx hc1)
    refine mul_le_mul h9 ?_ (by positivity) hZ0
    have h10 : A ≤ b + 1 + T := by rw [hA1]; linarith [T.cast_nonneg (α := ℝ)]
    have := pow_le_pow_left₀ hA0.le h10 2
    linarith [sq_nonneg A]

end PairingMeasurements.StateSite
