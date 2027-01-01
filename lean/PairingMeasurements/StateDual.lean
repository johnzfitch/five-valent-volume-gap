/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the second basis of a sector is a frame for the two pairs in the other order (`Pair.dual`), and an exact
wave in the first basis is an exact wave in the second one (`dual_wave`).
-/
import PairingMeasurements.StateSector

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow

variable {a : Fin 5 → ℕ} {y : ℕ} {I K K' L' : Fin 5} {D D' : Dat} {e : ℕ → SpinIndex a → ℂ} {P P' : ℕ → ℕ → ℝ}

/-- The second basis. -/
noncomputable def dualF (D : Dat) (P : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ) (κ : ℕ) : SpinIndex a → ℂ := WithLp.ofLp (SectorRow.vec D e fun i => (om D P i κ : ℂ))

/-- The three-term relation of the overlaps. -/
lemma tri_om (hs : D.Sys (wgt D) P) {i κ : ℕ} (hi : i < D.n) (hκ : κ < D.n) : ∑ j ∈ range D.n, (tri D i j : ℂ) * (om D P j κ : ℂ) = ((D.kay κ * (D.kay κ + 1) : ℝ) : ℂ) * (om D P i κ : ℂ) := by
  have h1 : ∀ j ∈ range D.n, (tri D i j : ℂ) * (om D P j κ : ℂ) = (tri D i j : ℂ) * ((√(wgt D j) : ℂ) * (P κ j : ℂ)) := fun j _ => by unfold om; push_cast; ring
  rw [sum_congr rfl h1, tri_weight (fun j => (P κ j : ℂ)) hi]
  have h2 := (hs.eig κ hκ).eq i hi
  unfold Dat.opV at h2
  have h3 := congrArg (fun t : ℝ => (t : ℂ)) h2
  push_cast at h3
  rw [h3]; unfold om; push_cast; ring

lemma om_dual (h : Two D D' P P') {i κ : ℕ} (hi : i < D.n) (hκ : κ < D.n) : om D' P' κ i = om D P i κ := by unfold om; rw [h.eq i hi κ hκ]

/-- The coordinates in the second basis. -/
lemma co_dual (hP : Pair a y I K K' L' D D' P P' e) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ secSp a y) (κ : ℕ) : co (dualF D P e) v κ = tv D P (co e v) κ := by
  have h1 : v = SectorRow.vec D e (co e v) := (vec_co hP.frame hv).symm
  unfold co dualF tv
  change star (∑ i ∈ range D.n, (om D P i κ : ℂ) • e i) ⬝ᵥ WithLp.ofLp v = _
  rw [star_sum, sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]

/-- A combination of the second basis. -/
lemma vec_dual (hP : Pair a y I K K' L' D D' P P' e) (u : ℕ → ℂ) : SectorRow.vec D' (dualF D P e) u = SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * u κ := by
  have h1 : SectorRow.vec D' (dualF D P e) u = ∑ κ ∈ range D.n, u κ • SectorRow.vec D e fun i => (om D P i κ : ℂ) := by
    refine (WithLp.ofLp_injective 2) ?_
    rw [WithLp.ofLp_sum]
    change ∑ κ ∈ range D'.n, u κ • dualF D P e κ = _
    rw [hP.two.hn]; rfl
  rw [h1]
  simp only [← vec_smul]
  rw [← vec_sum]
  exact vec_congr fun i _ => sum_congr rfl fun κ _ => mul_comm _ _

lemma vec_tv (hP : Pair a y I K K' L' D D' P P' e) (u : ℕ → ℂ) : SectorRow.vec D' (dualF D P e) (tv D P u) = SectorRow.vec D e u := by rw [vec_dual hP, back_tv hP]

/-- **The two pairs in the other order.** -/
theorem Pair.dual (hP : Pair a y I K K' L' D D' P P' e) : Pair a y K' L' I K D' D P' P (dualF D P e) := by
  have hF := hP.frame
  have hn := hP.two.hn
  have hs := hP.two.sys
  have mem : ∀ κ, SectorRow.vec D e (fun i => (om D P i κ : ℂ)) ∈ secSp a y := fun κ => vec_mem hF _
  have hpres : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a I K) v ∈ secSp a y := fun v hv => by
    rw [← vec_co hF hv, act_vec (pairCas a I K) (co e v) (fun i => ((D.ell i * (D.ell i + 1) : ℝ) : ℂ)) fun i hi => hF.diag i hi]
    exact vec_mem hF _
  refine ⟨⟨fun κ hκ κ' hκ' => ?_, fun κ hκ => ((mem_secSp.1 (mem κ)).1), fun κ hκ => (mem_secSp.1 (mem κ)).2, fun φ h1 h2 => ?_, fun κ hκ => ?_, fun κ hκ v => ?_⟩, hP.two.symm, hpres, hP.ne', hP.ne⟩
  · rw [hn] at hκ hκ'
    have h1 := co_dual hP (mem κ') κ
    change co (dualF D P e) _ κ = _
    rw [h1]
    unfold tv
    rw [sum_congr rfl fun i hi => by rw [co_vec hF _ (mem_range.1 hi)]]
    have h2 := congrArg (fun t : ℝ => (t : ℂ)) (om_col hs hκ hκ')
    push_cast at h2
    rw [h2]; split_ifs <;> simp
  · have hv : WithLp.toLp 2 φ ∈ secSp a y := mem_secSp.2 ⟨h1, h2⟩
    have h3 : SectorRow.vec D' (dualF D P e) (co (dualF D P e) (WithLp.toLp 2 φ)) = WithLp.toLp 2 φ := by
      rw [show co (dualF D P e) (WithLp.toLp 2 φ) = tv D P (co e (WithLp.toLp 2 φ)) from funext fun κ => co_dual hP hv κ, vec_tv hP, vec_co hF hv]
    exact (congrArg WithLp.ofLp h3).symm
  · rw [hn] at hκ
    rw [hP.two.ell_eq κ]
    exact congrArg WithLp.ofLp (second_eig hF hP.pres hs hκ)
  · rw [hn] at hκ ⊢
    -- both sides in the first basis
    have h1 : star (dualF D P e κ) ⬝ᵥ (pairCas a I K *ᵥ v) = ∑ i ∈ range D.n, (om D P i κ : ℂ) * (((D.ell i * (D.ell i + 1) : ℝ) : ℂ) * (star (e i) ⬝ᵥ v)) := by
      change star (∑ i ∈ range D.n, (om D P i κ : ℂ) • e i) ⬝ᵥ _ = _
      rw [star_sum, sum_dotProduct]
      refine sum_congr rfl fun i hi => ?_
      rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, dotProduct_mulVec, ← (pairCas_isHermitian a I K).eq, ← star_mulVec,
        hF.diag i (mem_range.1 hi), star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have h2 : ∀ κ', star (dualF D P e κ') ⬝ᵥ v = ∑ i ∈ range D.n, (om D P i κ' : ℂ) * (star (e i) ⬝ᵥ v) := fun κ' => by
      change star (∑ i ∈ range D.n, (om D P i κ' : ℂ) • e i) ⬝ᵥ _ = _
      rw [star_sum, sum_dotProduct]
      exact sum_congr rfl fun i _ => by rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    rw [h1]
    simp only [h2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have h3 := tri_om hP.two.sys' (hn.symm ▸ hκ : κ < D'.n) (hn.symm ▸ hi' : i < D'.n)
    rw [hn, om_dual hP.two hi' hκ, show D'.kay i = D.ell i from (hP.two.symm.ell_eq i).symm] at h3
    have h4 : ∑ j ∈ range D.n, (tri D' κ j : ℂ) * (om D' P' j i : ℂ) = ∑ j ∈ range D.n, (tri D' κ j : ℂ) * (om D P i j : ℂ) :=
      sum_congr rfl fun j hj => by rw [om_dual hP.two hi' (mem_range.1 hj)]
    rw [h4] at h3
    calc _ = (((D.ell i * (D.ell i + 1) : ℝ) : ℂ) * (om D P i κ : ℂ)) * (star (e i) ⬝ᵥ v) := by ring
      _ = _ := by rw [← h3, sum_mul]; exact sum_congr rfl fun j _ => by ring

/-- **An exact wave in the other basis.** -/
theorem dual_wave (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K K' L' : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ)
    (e : ℕ → SpinIndex a → ℂ), Pair a y I K K' L' D D' P P' e → Par al be Δ D → n₀ ≤ D.n → ∀ t, |t| ≤ Y → ∃ χ : ℂ, ‖χ‖ ≤ C ∧
      SectorRow.vec D e (ew D t) = χ • SectorRow.vec D' (dualF D P e) (ew D' (-t)) := by
  obtain ⟨C, n₀, hC, h⟩ := chi_two al be Δ Y hbe hΔ
  refine ⟨C, n₀, hC, fun a y I K K' L' D D' P P' e hP hD hn t ht => ?_⟩
  obtain ⟨K₀, hK⟩ := transform_signed hP.two
  obtain ⟨u, -, hX⟩ := hK t
  refine ⟨_, (h D D' P P' hD hP.two hn t ht _ hX).1, ?_⟩
  rw [← vec_tv hP, ← vec_smul]
  refine vec_congr fun κ hκ => ?_
  rw [hP.two.hn] at hκ
  rw [ew_neg]
  exact hX κ hκ

end PairingMeasurements.State
