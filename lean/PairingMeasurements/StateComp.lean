/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the middle rows a column of the wave lies in one sector, up to a small error (`col_sector`).
-/
import PairingMeasurements.StateRowSum
import PairingMeasurements.StateBand
import PairingMeasurements.SectorForms

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ConservedQuantity.Middle ThreePairings.Wave PairingMeasurements.State Form SectorRow

/-- The projection onto the sector `y`. -/
noncomputable def pr (a : Fin 5 → ℕ) (y : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : EuclideanSpace ℂ (SpinIndex a) := op a 0 4 (fun l => if 2 * l = y then 1 else 0) v

lemma pr_mem {a : Fin 5 → ℕ} {y : ℝ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : pr a y v ∈ secSp a y := by
  have hf : (fun l : ℝ => (((if 2 * l = y then 1 else 0 : ℝ)) : ℂ)) = fun l => if 2 * l = y then 1 else 0 := by funext l; split_ifs <;> simp
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [mem_invariantSpace] at hv ⊢
    intro k
    unfold pr op fn
    rw [← Form.act_mul]
    change toEuclideanLin (tot a k * pairFun a 0 4 _) v = 0
    rw [isScalar_pairFun 0 4 _ k, Form.act_mul]
    exact (congrArg _ (hv k)).trans (map_zero _)
  · rw [LinearMap.mem_ker]
    unfold pr op fn
    rw [hf, ← Form.act_mul, Matrix.sub_mul, pairFun_mul, Matrix.one_mul]
    have : (fun l : ℝ => ((if 2 * l = y then 1 else 0 : ℂ)) * (if 2 * l = y then 1 else 0)) = fun l => if 2 * l = y then 1 else 0 := by funext l; split_ifs <;> simp
    rw [this, sub_self]; simp

/-- **A spectral gap puts an approximate eigenvector into one sector.** -/
lemma near_sector {a : Fin 5 → ℕ} {y lam γ ρ : ℝ} (hγ : 0 < γ) (hgap : ∀ x : ℕ, |(a 0 : ℤ) - a 4| ≤ x → x ≤ a 0 + a 4 → (x + a 0 + a 4) % 2 = 0 → (x : ℝ) ≠ y → γ ≤ |(x : ℝ) / 2 * (x / 2 + 1) - lam|)
    {v : EuclideanSpace ℂ (SpinIndex a)} (hv : ‖toEuclideanLin (pairCas a 0 4) v - (lam : ℂ) • v‖ ≤ ρ) : ‖v - pr a y v‖ ≤ ρ / γ := by
  have h04 : (0 : Fin 5) ≠ 4 := by decide
  have e1 : toEuclideanLin (pairCas a 0 4) v - (lam : ℂ) • v = op a 0 4 (fun l => l * (l + 1) - lam) v := by
    rw [show (fun l : ℝ => l * (l + 1) - lam) = fun l => l * (l + 1) + (-lam) by funext l; ring, op_add, op_const]
    unfold op fn
    rw [show (fun l : ℝ => ((l * (l + 1) : ℝ) : ℂ)) = fun l : ℝ => (l : ℂ) * (l + 1) by funext l; push_cast; ring]
    rw [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
    congr 2
    exact congrArg toEuclideanLin (pairFun_cas a h04).symm
  have e2 : v - pr a y v = op a 0 4 (fun l => if 2 * l = y then 0 else 1) v := by
    have h := op_add a 0 4 (fun l => if 2 * l = y then (0 : ℝ) else 1) (fun l => if 2 * l = y then (1 : ℝ) else 0) v
    rw [show (fun l : ℝ => (if 2 * l = y then (0 : ℝ) else 1) + if 2 * l = y then (1 : ℝ) else 0) = fun _ => 1 by funext l; split_ifs <;> simp, op_const, Complex.ofReal_one, one_smul] at h
    unfold pr; rw [eq_comm, eq_sub_iff_add_eq]; exact h.symm
  have e3 : v - pr a y v = op a 0 4 (fun l => if γ ≤ |l * (l + 1) - lam| then (if 2 * l = y then 0 else (l * (l + 1) - lam)⁻¹) else 0) (op a 0 4 (fun l => l * (l + 1) - lam) v) := by
    rw [e2, op_mul]
    unfold op
    rw [fn_congr h04 fun x h1 h2 h3 => ?_]
    by_cases hy : 2 * ((x : ℝ) / 2) = y
    · rw [ite_eq_left hy, ite_eq_left hy]; simp
    · have h4 := hgap x h1 h2 h3 (fun h => hy (by rw [← h]; ring))
      have h5 : (x : ℝ) / 2 * (x / 2 + 1) - lam ≠ 0 := abs_pos.1 (hγ.trans_le h4)
      rw [ite_eq_right hy, ite_eq_left h4, ite_eq_right hy, inv_mul_cancel₀ h5]
  rw [e3, ← e1, div_eq_inv_mul]
  refine (op_le_const h04 (inv_nonneg.2 hγ.le) (fun l _ => ?_) _).trans (mul_le_mul_of_nonneg_left hv (inv_nonneg.2 hγ.le))
  split_ifs with h1 h2
  · rw [abs_zero]; exact inv_nonneg.2 hγ.le
  · rw [abs_inv]; exact inv_anti₀ hγ h1
  · rw [abs_zero]; exact inv_nonneg.2 hγ.le

/-- **A column lies in one sector.** -/
theorem col_sector (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → Even (a 0 + a 1 + a 2 + a 3 + a 4) → ∀ U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a),
    (∀ v, toEuclideanLin (pairCas a 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) v)) → ∀ R : ℕ, R ≤ S → R % 2 = S % 2 → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ x : ℤ, K ≤ x → x + K ≤ M / 2 → ‖U (rowF a R s x) - pr a (a 4 - s * R) (U (rowF a R s x))‖ ≤ C * (1 / x + x / M) := by
  obtain ⟨C₁, hC₁, h1⟩ := col_eigen S E hE
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  refine ⟨4 * C₁, 4 * (E + S + 3) + S + 2 + S * (2 * E + S + 2), by positivity, by nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 2 * E + S + 2)], fun a M hF hev U hX R hR hR2 s hs x hx hxM => ?_⟩
  have hKn : 0 ≤ (S : ℝ) * (2 * E + S + 2) := by positivity
  have hx0 : (0 : ℝ) < x := by linarith
  have hM0 : 0 < M := by linarith
  have h2 := h1 a M hF hev R hR hR2 s hs x (by linarith) (by linarith)
  have h3 : ‖toEuclideanLin (pairCas a 0 4) (U (rowF a R s x)) - ((casR (a 4) - M / 2 * (s * R) : ℝ) : ℂ) • U (rowF a R s x)‖ ≤ C₁ * (M / x + x) := by
    rw [hX, ← map_smul, ← map_sub, U.norm_map]; exact h2
  have h4 := near_sector (a := a) (y := a 4 - s * R) (γ := M / 4) (by positivity) (fun z z1 z2 z3 z4 => ?_) h3
  · refine h4.trans (le_of_eq ?_)
    field_simp
  · have hz := hF.zero
    have n4 := abs_le.1 (hF.near 4 (by decide))
    obtain ⟨σ, hσ1, hσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ s = σ := by rcases hs with rfl | rfl; exacts [⟨1, Or.inl rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩]
    obtain ⟨h, hh⟩ : ∃ h : ℤ, h = z - a 4 := ⟨_, rfl⟩
    have b1 : |h| ≤ S := by have := abs_le.1 z1; rw [abs_le]; omega
    have b2 : h + σ * R ≠ 0 := fun h0 => z4 (by
      have : (z : ℤ) = a 4 - σ * R := by linarith
      rw [hσ]; exact_mod_cast this)
    have b3 : (1 : ℝ) ≤ |(h : ℝ) + s * R| := by rw [hσ]; exact_mod_cast Int.one_le_abs b2
    have b1' : |(h : ℝ)| ≤ S := by exact_mod_cast b1
    obtain ⟨b4, b5⟩ := abs_le.1 b1'
    have e : (z : ℝ) / 2 * (z / 2 + 1) - (casR (a 4) - M / 2 * (s * R)) = M / 2 * (h + s * R) + h * ((2 * (a 4 - M) + h + 2) / 4) := by
      have : (z : ℝ) = a 4 + h := by rw [hh]; push_cast; ring
      rw [this]; unfold casR; ring
    have b6 : |(h : ℝ) * ((2 * (a 4 - M) + h + 2) / 4)| ≤ S * (2 * E + S + 2) := by
      rw [abs_mul]; exact mul_le_mul b1' (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hs0
    have b7 : M / 2 ≤ |M / 2 * ((h : ℝ) + s * R)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < M / 2)]; nlinarith
    rw [e]
    have := abs_sub_abs_le_abs_sub (M / 2 * ((h : ℝ) + s * R)) (-((h : ℝ) * ((2 * (a 4 - M) + h + 2) / 4)))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith

end PairingMeasurements.StateSite
