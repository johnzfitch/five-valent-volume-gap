/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the finite
operator with the diagonal factors of the limit.

* `genMatrix y b c a M`: `L (X ⊗ 1 + 1 ⊗ Y) L` on the sites of the limit grid, with the diagonal factors
  `L² = raySq` of the limit and the second chain `y`; `genModel`: it is a `GridModel`;
* `siteRatio S p`: the finite squared diagonal factor over the one of the limit;
* `finite_scale`: a gap `g` of `genMatrix` for the finite second chain is a gap `K g` of `4T`, if the
  ratio is at least `K`; `siteRatio_ge`: the ratio is at least `998/1000 S` for `S ≥ 1000 C`.
-/
import ThreeSpin.Main

namespace SharpSlope

open Matrix Finset Module.End VolumeGap UniformGap ThreeSpin UniformGap.FreeRowAux

/-- The link of the second chain with the index of the upper end; none enters the first site. -/
noncomputable def genLinkY (y : ℕ → ℝ) (a : ℕ) (M : ℤ) (p : ℤ × ℤ) : ℝ :=
  if p.2 = -(a : ℤ) - M then 0 else y ((p.2 + a + M) / 2).toNat

/-- `L (X ⊗ 1 + 1 ⊗ Y) L` with the diagonal factors of the limit. -/
noncomputable def genMatrix (y : ℕ → ℝ) (b c a : ℕ) (M : ℤ) :
    Matrix (raySite b c a M) (raySite b c a M) ℝ := fun p q =>
  √(raySq p) * linkKernel (rayLinkX b c) (genLinkY y a M) p q * √(raySq q)

lemma genMatrix_isHermitian (y : ℕ → ℝ) (b c a : ℕ) (M : ℤ) : (genMatrix y b c a M).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [genMatrix, star_trivial]
    rw [linkKernel_symm]; ring

lemma genMatrix_eq_zero_of_col {y : ℕ → ℝ} {b c a : ℕ} {M : ℤ} (p q : raySite b c a M)
    (h : rayCol p = rayCol q) : genMatrix y b c a M p q = 0 := by
  simp only [rayCol, decide_eq_decide] at h
  unfold genMatrix
  rw [linkKernel_eq_zero_of_colour 0 (by omega)]; ring

lemma gen_op (y : ℕ → ℝ) (b c a : ℕ) (M : ℤ) (v : ℤ × ℤ → ℝ) (i j : ℕ) :
    linkOp (rayLinkX b c) (genLinkY y a M) v (rayPt b c a M i j) =
      idxOp (idxN b c) (idxM b c) y (fun i j => v (rayPt b c a M i j)) i j := by
  have hL : ∀ i, idxL b c i + 2 = idxL b c (i + 1) := fun i => by unfold idxL; push_cast; ring
  have hG : ∀ j, idxG a M j + 2 = idxG a M (j + 1) := fun j => by unfold idxG; push_cast; ring
  have hx : rayLinkX b c (idxL b c i, idxG a M j) * v (idxL b c i - 2, idxG a M j) =
      if i = 0 then 0 else starkLink (idxN b c) (idxM b c) i * v (rayPt b c a M (i - 1) j) := by
    rw [rayLinkX_pt b c a]
    rcases i with _ | i
    · rw [Spins.row_starkLink_zero]; simp
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel, ← hL, add_sub_cancel_right]; rfl
  have hY : ∀ j l, genLinkY y a M (l, idxG a M (j + 1)) = y (j + 1) := fun j l => by
    unfold genLinkY idxG
    dsimp only
    rw [ite_eq_right (by push_cast; omega)]
    congr 1; omega
  have hy : genLinkY y a M (idxL b c i, idxG a M j) * v (idxL b c i, idxG a M j - 2) =
      if j = 0 then 0 else y j * v (rayPt b c a M i (j - 1)) := by
    rcases j with _ | j
    · rw [ite_eq_left rfl]; unfold genLinkY idxG; simp
    · rw [hY, ite_eq_right (by omega), Nat.add_sub_cancel, ← hG, add_sub_cancel_right]; rfl
  unfold linkOp idxOp chainOp rayPt
  dsimp only
  rw [hx, hy, hL, hG, rayLinkX_pt b c a, hY]
  unfold rayPt
  ring

theorem genModel (y : ℕ → ℝ) {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0)
    (hM : (a + b + c + M) % 2 = 0) : GridModel b c a M y (raySite b c a M) (genMatrix y b c a M)
      (rayPt b c a M) fun p => √(raySq p) :=
  .of_DZD (rayModel hbc hM).inj (rayPt_mem hbc hM) (fun _ hp => rayPt_surj hp)
    (fun _ hp => Real.sqrt_pos.2 (raySq_pos hp)) (genMatrix_isHermitian y b c a M) (fun _ _ => rfl)
    (gen_op y b c a M)

/-- With the limit chain this is the matrix of `2 U_z`. -/
lemma genMatrix_congr {y y' : ℕ → ℝ} {b c a : ℕ} {M : ℤ} (h : ∀ j, 1 ≤ j → j < a + 1 → y j = y' j) :
    genMatrix y b c a M = genMatrix y' b c a M := by
  have e : ∀ p ∈ raySite b c a M, genLinkY y a M p = genLinkY y' a M p := fun p hp => by
    have := mem_raySite.1 hp
    unfold genLinkY
    split_ifs with h0
    · rfl
    · exact h _ (by omega) (by omega)
  ext p q
  unfold genMatrix linkKernel
  rw [e p p.2, e q q.2]

lemma genMatrix_spin (b c a : ℕ) (M : ℤ) : genMatrix (spinLink a) b c a M = rayMatrix b c a M := by
  have e : ∀ p ∈ raySite b c a M, genLinkY (spinLink a) a M p = rayLinkY a M p := fun p hp => by
    obtain ⟨i, j, rfl⟩ := rayPt_surj hp
    unfold rayPt
    rw [rayLinkY_pt]
    unfold genLinkY idxG
    dsimp only
    split_ifs with h0
    · obtain rfl : j = 0 := by omega
      simp [spinLink]
    · congr 1; omega
  ext p q
  rw [rayMatrix_eq_DZD]
  unfold genMatrix linkKernel
  rw [e p p.2, e q q.2]

/-! ### The finite operator -/

/-- The finite squared diagonal factor over the one of the limit. -/
noncomputable def siteRatio (S b c a d : ℕ) (p : ℤ × ℤ) : ℝ :=
  Spins.Dsq ⟨S, b, c, a, d⟩ (p.1, p.2 + S) / raySq p

section Scale

variable {S b c a d : ℕ} {M : ℤ}

lemma siteRatio_pos (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (d : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ d) {p : ℤ × ℤ}
    (hp : p ∈ raySite b c a M) : 0 < siteRatio S b c a d p :=
  div_pos (Dsq_pos (c := ⟨S, b, c, a, d⟩) (shiftEquiv hbc hM h5 h1 h2 ⟨p, hp⟩).2) (raySq_pos hp)

/-- **Separating the diagonal factors.** -/
theorem finite_scale (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (d : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ d) {K g : ℝ} (hK : 0 < K)
    (hr : ∀ p ∈ raySite b c a M, K ≤ siteRatio S b c a d p)
    (h : GapAtLeast (genMatrix (starkLink (a + 1) (((d : ℝ) - a) / 2)) b c a M) g) :
    GapAtLeast (gridMatrix 1 1 S b c a d) (K * g) := by
  set y := starkLink (a + 1) (((d : ℝ) - a) / 2) with hy
  set e := shiftEquiv hbc hM h5 h1 h2 with he
  set θ : raySite b c a M → ℝ := fun p => √(siteRatio S b c a d p) with hθ
  have hθ2 : ∀ p, θ p ^ 2 = siteRatio S b c a d p := fun p =>
    Real.sq_sqrt (siteRatio_pos hbc hM h5 h1 h2 p.2).le
  have G := genModel y hbc hM
  have F := gridModel hbc hM h5 h1 h2
  rw [← hy] at F
  have hpt : ∀ i j, finPt S b c a M i j = ((rayPt b c a M i j).1, (rayPt b c a M i j).2 + S) :=
    fun i j => by unfold finPt rayPt; rw [add_comm (S : ℤ)]
  have hD : ∀ p ∈ raySite b c a M, √(siteRatio S b c a d p) * √(raySq p) =
      √(Spins.Dsq ⟨S, b, c, a, d⟩ (p.1, p.2 + S)) := fun p hp => by
    rw [← Real.sqrt_mul (siteRatio_pos hbc hM h5 h1 h2 hp).le]
    unfold siteRatio
    rw [div_mul_cancel₀ _ (raySq_pos hp).ne']
  have key : ∀ (x : gridSite S b c a d → ℝ) (p : raySite b c a M),
      (gridMatrix 1 1 S b c a d *ᵥ x) (e p) =
        ((diagonal θ * genMatrix y b c a M * diagonal θ) *ᵥ fun q => x (e q)) p := fun x p => by
    obtain ⟨p, hp⟩ := p
    obtain ⟨i, j, rfl⟩ := rayPt_surj hp
    have hep : e ⟨_, hp⟩ = ⟨finPt S b c a M i j, by rw [hpt]; exact (e ⟨_, hp⟩).2⟩ :=
      Subtype.ext (hpt i j).symm
    have e1 : ((diagonal θ * genMatrix y b c a M * diagonal θ) *ᵥ fun q => x (e q)) ⟨_, hp⟩ =
        θ ⟨_, hp⟩ * (genMatrix y b c a M *ᵥ fun q => θ q * x (e q)) ⟨_, hp⟩ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
      congr 2
      funext q; rw [mulVec_diagonal]
    rw [e1, G.op _ i j hp, hep, F.op _ i j _, ← mul_assoc, hθ]
    dsimp only
    rw [hD _ hp, hpt]
    congr 2
    funext i' j'
    by_cases h' : rayPt b c a M i' j' ∈ raySite b c a M
    · have h'' : finPt S b c a M i' j' ∈ gridSite S b c a d := by
        rw [hpt]; exact (e ⟨_, h'⟩).2
      rw [dite_eq_left h', dite_eq_left h'', ← mul_assoc, mul_comm (√(raySq _)), hD _ h', ← hpt]
      congr 2
      exact Subtype.ext (hpt i' j')
    · have h'' : finPt S b c a M i' j' ∉ gridSite S b c a d := fun h'' => h' ((G.mem _ _).2 ((F.mem _ _).1 h''))
      rw [dite_eq_right h', dite_eq_right h'']
  have hs := GapAtLeast.scale (genMatrix_isHermitian y b c a M) (col := rayCol)
    genMatrix_eq_zero_of_col (θ := θ) (A := K) (B := K) hK hK (fun p _ => by rw [hθ2]; exact hr p p.2)
    (fun p _ => by rw [hθ2]; exact hr p p.2) h
  rw [Real.sqrt_mul_self hK.le] at hs
  intro μ hμ h0
  refine hs μ ?_ h0
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  refine hasEigenvalue_iff_mulVec.2 ⟨fun q => x (e q), fun h => hx0 (funext fun q => ?_), funext fun p => ?_⟩
  · have := congrFun h (e.symm q)
    simpa using this
  · rw [← key, hx]; rfl

lemma siteRatio_sq_ge {p : ℤ × ℤ} (hp : p ∈ raySite b c a M) (hbS : b + c ≤ S) :
    ((S : ℝ) + ((p.1 : ℝ) + p.2) / 2 + 3 / 2) * (S - ((p.1 : ℝ) - p.2) / 2 + 1 / 2) ≤
      siteRatio S b c a d p ^ 2 ∧ 0 ≤ siteRatio S b c a d p := by
  obtain ⟨r, s, e1, e2⟩ := ray_coords hp
  have hm := mem_raySite.1 hp
  obtain ⟨t, ht⟩ : ∃ t, s + t = S := ⟨S - s, by omega⟩
  have h1 : Spins.Dsq ⟨S, b, c, a, d⟩ (p.1, p.2 + S) = dd r s t :=
    Dsq_of_coords (c := ⟨S, b, c, a, d⟩) ht (by dsimp only; omega) (by dsimp only; omega)
  have g1 := gam_half_nat_pos r
  have g2 := gam_half_nat_pos (r + s + t + 1)
  have g3 := gam_half_nat_pos s
  have g4 := gam_half_nat_pos t
  have e3 : siteRatio S b c a d p = 2 * gam ((r + s + t + 1 : ℕ) / 2) * gam ((t : ℝ) / 2) := by
    unfold siteRatio
    rw [h1, raySq_of_coords e1 e2]
    unfold dd
    field_simp; ring
  rw [e3]
  refine ⟨?_, by positivity⟩
  have q1 := le_gam_sq (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by positivity)
  have q2 := le_gam_sq (t := (t : ℝ) / 2) (by positivity)
  have ht' : (S : ℝ) = s + t := by exact_mod_cast ht.symm
  have e1' : (p.1 : ℝ) = r + s := by exact_mod_cast e1
  have e2' : (p.2 : ℝ) = r - s := by exact_mod_cast e2
  have q3 := mul_le_mul q1 q2 (by positivity) (by positivity)
  rw [ht', e1', e2']
  push_cast at q3 ⊢
  nlinarith

theorem siteRatio_ge {p : ℤ × ℤ} (hp : p ∈ raySite b c a M) (hbS : 500 * (b + c) ≤ S) :
    998 / 1000 * (S : ℝ) ≤ siteRatio S b c a d p := by
  obtain ⟨h1, h2⟩ := siteRatio_sq_ge (S := S) (d := d) hp (by omega)
  have hm := mem_raySite.1 hp
  have b1 : (0 : ℝ) ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast (by omega : 0 ≤ p.1 + p.2)
  have b2 : 500 * (((p.1 : ℝ) - p.2) / 2) ≤ S := by
    have : 500 * (p.1 - p.2) ≤ 2 * (S : ℤ) := by omega
    have : 500 * ((p.1 : ℝ) - p.2) ≤ 2 * S := by exact_mod_cast this
    linarith
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  refine le_of_sq_le_sq (le_trans ?_ h1) h2
  calc (998 / 1000 * (S : ℝ)) ^ 2 ≤ S * (998 / 1000 * S) := by nlinarith
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

end Scale

end SharpSlope
