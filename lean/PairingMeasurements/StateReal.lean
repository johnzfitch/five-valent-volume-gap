/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the basis of the grid the pair `(0, 4)` has real links along the columns, and the links of the pair
`(2, 3)` between neighbouring rows are real (`exists_real`).
-/
import PairingMeasurements.StateSite
import PairingMeasurements.SectorRow

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap Racah ConservedQuantity

/-- The matrix of the pair `(0, 4)` in the basis of the grid. -/
noncomputable def xm (a : Fin 5 → ℕ) (p r : ℤ × ℤ) : ℝ :=
  if p = r then casR (a 0) + casR (a 3) - (p.2 : ℝ) / 2 * (p.2 / 2 + 1) - (casR (a 0) - (p.1 : ℝ) / 2 * (p.1 / 2 + 1) - (p.2 : ℝ) / 2 * (p.2 / 2 + 1)) / 2 +
    (casR (a 3) - casR (a 4)) * ((casR (a 0) - (p.1 : ℝ) / 2 * (p.1 / 2 + 1) - (p.2 : ℝ) / 2 * (p.2 / 2 + 1)) / 2) / ((p.2 : ℝ) / 2 * (p.2 / 2 + 1))
  else if p.1 = r.1 ∧ r.2 = p.2 + 2 then -(gridD (a 0) (a 3) (a 4) r / r.2) else if p.1 = r.1 ∧ p.2 = r.2 + 2 then -(gridD (a 0) (a 3) (a 4) p / p.2) else 0

/-- The links of the pair `(2, 3)` from the row of `p` to the row of `r`, `r.1 = p.1 + 2`. -/
noncomputable def wm (a : Fin 5 → ℕ) (p r : ℤ × ℤ) : ℝ :=
  if r.2 = p.2 + 2 then -(8 * linkSame (a 0) (a 1) (a 2) (a 3) (a 4) r / (r.1 * r.2)) else
    if r.2 = p.2 then (1 + (casR (a 3) - casR (a 4)) / ((p.2 : ℝ) / 2 * (p.2 / 2 + 1))) * gridX (a 0) (a 1) (a 2) r / r.1 / 2 else
      if p.2 = r.2 + 2 then 8 * linkOpp (a 0) (a 1) (a 2) (a 3) (a 4) r / (r.1 * p.2) else 0

/-- The diagonal of a link matrix in the second direction. -/
lemma diag_entry' {S a₂ a₃ a₄ a₅ : ℕ} {n : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ}
    (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n) (p : gridSite S a₂ a₃ a₄ a₅) :
    n p p = (((casR a₄ - casR a₅) * ((casR S - (p.1.1 : ℝ) / 2 * (p.1.1 / 2 + 1) - (p.1.2 : ℝ) / 2 * (p.1.2 / 2 + 1)) / 2) / ((p.1.2 : ℝ) / 2 * (p.1.2 / 2 + 1)) : ℝ) : ℂ) := by
  have h := SectorRow.diag_entry hn.swap ((siteSwap S a₂ a₃ a₄ a₅).symm p)
  refine h.trans ?_
  congr 1
  change (rcas a₄ - rcas a₅) * ((rcas S - rcas p.1.2 - rcas p.1.1) / 2) / rcas p.1.2 = _
  unfold rcas casR
  push_cast; ring

theorem exists_real (a : Fin 5 → ℕ) (hS : 0 < a 0) :
    ∃ (V : Matrix (SpinIndex a) (Site a) ℂ) (w : Matrix (Site a) (Site a) ℂ), Vᴴ * V = 1 ∧ (∀ k, tot a k * V = 0) ∧
      (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = V *ᵥ (Vᴴ *ᵥ φ)) ∧ pairCas a 1 2 * V = V * siteK a ∧ pairCas a 3 4 * V = V * siteL a ∧
      opT a * V = V * (skewK (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => Complex.I * (x : ℂ)) ∧
      pairCas a 0 4 * V = V * of (fun p r : Site a => (xm a p.1 r.1 : ℂ)) ∧ pairCas a 2 3 * V = V * w ∧ ∀ p r : Site a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ) := by
  obtain ⟨E, m, n, ε, q, h1, h2, h3, h4, hm, hn, s1, s2, hK, hL, hQ, hq, D1, D2, hherm, hW, hX⟩ := exists_small_W a hS
  obtain ⟨θ, hθ, g1, g2⟩ := exists_phases_Q (e := 0) hq hm hn s1 s2 D1 D2 hherm (fun h => absurd h hS.ne')
  have hu : (diagonal θ)ᴴ * diagonal θ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hθ)
  have hu' : diagonal θ * (diagonal θ)ᴴ = 1 := mul_eq_one_comm.1 hu
  have hmove : ∀ {B : Op a} {M : Matrix (Site a) (Site a) ℂ}, B * E = E * M → B * (E * diagonal θ) = E * diagonal θ * ((diagonal θ)ᴴ * M * diagonal θ) := by
    intro B M h5
    rw [← Matrix.mul_assoc, h5, Matrix.mul_assoc E (diagonal θ), ← Matrix.mul_assoc (diagonal θ),
      ← Matrix.mul_assoc (diagonal θ), hu', Matrix.one_mul, Matrix.mul_assoc]
  have hent : ∀ (M : Matrix (Site a) (Site a) ℂ) p r, ((diagonal θ)ᴴ * M * diagonal θ) p r = star (θ p) * M p r * θ r := fun M p r => by
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  have hdiag : ∀ d : Site a → ℂ, (diagonal θ)ᴴ * diagonal d * diagonal θ = diagonal d := by
    intro d
    rw [Matrix.mul_assoc, (commute_diagonal d θ).eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h4' : opT a * E = E * ((1 / 4 : ℂ) • smallOp 1 1 m n) := by
    have h5 : (Complex.I • normalForm 1 1 a) * E = E * smallOp 1 1 m n := h4 1 1
    have h6 : Complex.I • normalForm 1 1 a = (4 : ℂ) • opT a := by
      rw [normalForm_eq]; simp only [Complex.ofReal_one, one_smul]; rfl
    rw [Matrix.mul_smul, ← h5, h6, Matrix.smul_mul, smul_smul]
    norm_num
  -- the links of `n` and `m`
  have num1 : ∀ p r : Site a, r.1.1 + r.1.2 = p.1.1 + p.1.2 + 2 → skewK (a 0) (a 1) (a 2) (a 3) (a 4) p r = gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) p r / 4 ∧
      skewK (a 0) (a 1) (a 2) (a 3) (a 4) r p = -(gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) r p / 4) := fun p r h => by
    have := mem_gridSite.1 p.2
    constructor <;> unfold skewK num
    · rw [ite_eq_left (by omega), one_mul]
    · rw [ite_eq_right (by omega), neg_one_mul]
  have nup : ∀ p r : Site a, r.1.1 = p.1.1 → r.1.2 = p.1.2 + 2 → star (θ p) * n p r * θ r = ((-(gridD (a 0) (a 3) (a 4) r.1 / r.1.2) : ℝ) : ℂ) ∧
      star (θ r) * n r p * θ p = ((-(gridD (a 0) (a 3) (a 4) r.1 / r.1.2) : ℝ) : ℂ) := fun p r e1 e2 => by
    have hp0 := (site_nonneg p).2
    have hx : ((p.1.2 : ℂ) + 2) ≠ 0 := by exact_mod_cast (show p.1.2 + 2 ≠ 0 by omega)
    obtain ⟨k1, k2⟩ := num1 p r (by omega)
    have f1 : gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) p r = gridD (a 0) (a 3) (a 4) r.1 := by
      change gridEntry 1 1 _ _ _ _ _ p.1 r.1 = _
      rw [gridEntry, linkKernel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨e1, e2⟩]; simp
    have f2 : gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) r p = gridD (a 0) (a 3) (a 4) r.1 := by
      change gridEntry 1 1 _ _ _ _ _ r.1 p.1 = _
      rw [gridEntry, linkKernel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨e1, e2⟩]; simp
    have t1 := g2 p r
    have t2 := g2 r p
    rw [smallOp_apply, k1, f1, e1, e2] at t1
    rw [smallOp_apply, k2, f2, e1, e2] at t2
    unfold casZ at t1 t2
    rw [e2]
    push_cast at t1 t2 ⊢
    constructor
    · rw [← neg_div, eq_div_iff hx]
      linear_combination Complex.I * t1 + (star (θ p) * n p r * θ r * (p.1.2 + 2) + gridD (a 0) (a 3) (a 4) r.1) * Complex.I_mul_I
    · rw [← neg_div, eq_div_iff hx]
      linear_combination -Complex.I * t2 + (star (θ r) * n r p * θ p * (p.1.2 + 2) + gridD (a 0) (a 3) (a 4) r.1) * Complex.I_mul_I
  have mright : ∀ p r : Site a, r.1.1 = p.1.1 + 2 → r.1.2 = p.1.2 → star (θ p) * m p r * θ r = ((-(gridX (a 0) (a 1) (a 2) r.1 / r.1.1) : ℝ) : ℂ) := fun p r e1 e2 => by
    have hp0 := (site_nonneg p).1
    have hx : ((p.1.1 : ℂ) + 2) ≠ 0 := by exact_mod_cast (show p.1.1 + 2 ≠ 0 by omega)
    obtain ⟨k1, -⟩ := num1 p r (by omega)
    have f1 : gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) p r = gridX (a 0) (a 1) (a 2) r.1 := by
      change gridEntry 1 1 _ _ _ _ _ p.1 r.1 = _
      rw [gridEntry, linkKernel, ite_eq_left ⟨e1, e2⟩]; simp
    have t1 := g2 p r
    rw [smallOp_apply, k1, f1, e1, e2] at t1
    unfold casZ at t1
    rw [e1]
    push_cast at t1 ⊢
    rw [← neg_div, eq_div_iff hx]
    linear_combination Complex.I * t1 + (star (θ p) * m p r * θ r * (p.1.1 + 2) + gridX (a 0) (a 1) (a 2) r.1) * Complex.I_mul_I
  have hcr : ∀ x : ℤ, casZ x = (((x : ℝ) / 2 * (x / 2 + 1) : ℝ) : ℂ) := fun x => by unfold casZ; push_cast; ring
  refine ⟨E * diagonal θ, (diagonal θ)ᴴ * ((cas (a 2) + cas (a 3)) • 1 + (1 / 2 : ℂ) • (siteG a + n - m - ε)) * diagonal θ, ?_, fun k => ?_, fun φ hφ => ?_, (hmove hK).trans (congrArg _ (hdiag _)),
    (hmove hL).trans (congrArg _ (hdiag _)), (hmove h4').trans (congrArg _ ?_), (hmove hX).trans (congrArg _ ?_), hmove hW, fun p r e1 => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, h1, Matrix.one_mul, hu]
  · rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
  · rw [mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal θ), hu', Matrix.one_mul, ← mulVec_mulVec]; exact h3 φ hφ
  · ext p r
    rw [hent, Matrix.smul_apply, smul_eq_mul]
    have h5 := g2 p r
    change star (θ p) * (1 / 4 * smallOp 1 1 m n p r) * θ r = Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) p r : ℂ)
    linear_combination 1 / 4 * h5
  · ext p r
    rw [hent, of_apply]
    unfold xm
    by_cases c0 : p = r
    · subst c0
      have hd := diag_entry' hn p
      rw [ite_eq_left rfl]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, siteL, siteG, diagonal_apply_eq, hd, mul_one, cas_real, hcr]
      rw [show ∀ x : ℂ, star (θ p) * x * θ p = star (θ p) * θ p * x from fun x => by ring, hθ, one_mul]
      push_cast; ring
    · rw [ite_eq_right fun h => c0 (Subtype.ext h)]
      have e0 : ((cas (a 0) + cas (a 3)) • (1 : Matrix (Site a) (Site a) ℂ) - siteL a - siteG a + n) p r = n p r := by
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne c0, smul_eq_mul, siteL, siteG, diagonal_apply_ne _ c0]; ring
      rw [e0]
      split_ifs with c1 c2
      · exact (nup p r c1.1.symm c1.2).1
      · exact (nup r p c2.1 c2.2).2
      · have : n p r = 0 := by
          by_contra h
          obtain ⟨k1, k2 | k2 | k2⟩ := link_support' hn h
          · exact c0 (Subtype.ext (Prod.ext k1 k2))
          · exact c2 ⟨k1, k2⟩
          · exact c1 ⟨k1, k2.symm⟩
        rw [this]; simp
  · have hne : p ≠ r := fun h => by rw [h] at e1; omega
    rw [hent]
    have hn0 : n p r = 0 := by by_contra h; have := (link_support' hn h).1; omega
    have e0 : ((cas (a 2) + cas (a 3)) • (1 : Matrix (Site a) (Site a) ℂ) + (1 / 2 : ℂ) • (siteG a + n - m - ε)) p r = -(1 / 2) * (m p r + ε p r) := by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hne, smul_eq_mul, siteG, diagonal_apply_ne _ hne, hn0]; ring
    rw [e0]
    have hp := mem_gridSite.1 p.2
    have hr := mem_gridSite.1 r.2
    have hx : ((p.1.1 : ℂ) + 2) ≠ 0 := by exact_mod_cast (show p.1.1 + 2 ≠ 0 by omega)
    have k2 := congrFun (congrFun D2 p) r
    simp only [siteL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at k2
    have qa := q_apply hq p r
    rw [ite_eq_right hne, zero_add] at qa
    have qg := g1 p r
    unfold wm
    split_ifs with c1 c2 c3
    · have hm0 : m p r = 0 := by by_contra h; have := (link_support hm h).1; omega
      have hy : ((p.1.2 : ℂ) + 2) ≠ 0 := by exact_mod_cast (show p.1.2 + 2 ≠ 0 by omega)
      have hl : linksQ (a 0) (a 1) (a 2) (a 3) (a 4) p r = linkSame (a 0) (a 1) (a 2) (a 3) (a 4) r.1 := by
        unfold linksQ
        rw [ite_eq_right hne, ite_eq_right (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), ite_eq_left (Prod.ext (by dsimp only; omega) (by dsimp only; omega))]
      rw [hl, qa, e1, c1] at qg
      unfold casZ at qg
      rw [hm0, e1, c1]
      push_cast at qg ⊢
      field_simp
      linear_combination (-16 : ℂ) * qg
    · have hy : 0 < p.1.2 := by omega
      have hy' : (p.1.2 : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      have hy2 : ((p.1.2 : ℂ) + 2) ≠ 0 := by exact_mod_cast (show p.1.2 + 2 ≠ 0 by omega)
      have k3 : ε p r = (cas (a 3) - cas (a 4)) / casZ p.1.2 * m p r := by
        have hz : casZ p.1.2 ≠ 0 := by
          have : casZ p.1.2 = (p.1.2 : ℂ) * (p.1.2 + 2) / 4 := by unfold casZ; ring
          rw [this]; exact div_ne_zero (mul_ne_zero hy' hy2) (by norm_num)
        rw [c2] at k2
        rw [div_mul_eq_mul_div, eq_div_iff hz]
        linear_combination (-1 / 4 : ℂ) * k2
      rw [k3, show star (θ p) * (-(1 / 2) * (m p r + (cas (a 3) - cas (a 4)) / casZ p.1.2 * m p r)) * θ r =
        -(1 / 2) * (1 + (cas (a 3) - cas (a 4)) / casZ p.1.2) * (star (θ p) * m p r * θ r) by ring, mright p r e1 c2, hcr, cas_real, cas_real]
      push_cast; ring
    · have hm0 : m p r = 0 := by by_contra h; have := (link_support hm h).1; omega
      have hy' : (p.1.2 : ℂ) ≠ 0 := by exact_mod_cast (show p.1.2 ≠ 0 by omega)
      have hl : linksQ (a 0) (a 1) (a 2) (a 3) (a 4) p r = linkOpp (a 0) (a 1) (a 2) (a 3) (a 4) r.1 := by
        unfold linksQ
        rw [ite_eq_right hne, ite_eq_right (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), ite_eq_right (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega),
          ite_eq_right (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), ite_eq_left (Prod.ext (by dsimp only; omega) (by dsimp only; omega))]
      have c3' : (r.1.2 : ℂ) = p.1.2 - 2 := by rw [show r.1.2 = p.1.2 - 2 by omega]; push_cast; ring
      rw [hl, qa, e1] at qg
      unfold casZ at qg
      rw [c3'] at qg
      rw [hm0, e1]
      push_cast at qg ⊢
      field_simp
      linear_combination (16 : ℂ) * qg
    · have hm0 : m p r = 0 := by by_contra h; have := (link_support hm h).1; omega
      have he0 : ε p r = 0 := by
        by_contra h
        have := step_two (site_nonneg p).2 (site_nonneg r).2 (fun h' => c2 h'.symm) h (by rw [hm0] at k2; linear_combination k2)
        omega
      rw [hm0, he0]; simp

end PairingMeasurements.StateSite
