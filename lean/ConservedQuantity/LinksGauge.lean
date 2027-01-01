/-
The phases of the basis in which `Q` has the matrix `linksQ` and `T` is `i` times a real skew matrix
(`exists_phases_Q`): for `J > 0` the phases of the grid times `i^(v - J)`, for `J = 0`, where `T = 0`, phases along
the one row of sites. Proposition 4.1 of "The Other Conserved Quantity".
-/
import ConservedQuantity.LinksQ

namespace ConservedQuantity

open Matrix Finset VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ} {m n ε q : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ}

lemma cas_real (s : ℕ) : cas s = (casR s : ℂ) := by unfold cas casR; push_cast; ring

/-- The matrix `linksQ` from its links in one direction. -/
lemma eq_linksQ (hherm : q.IsHermitian) {θ : gridSite S a₂ a₃ a₄ a₅ → ℂ} (hθ : ∀ p, star (θ p) * θ p = 1)
    (hd : ∀ p, q p p = 1 / 4 * (casZ p.1.1 - (cas a₂ + cas a₃)) * (casZ p.1.2 - (cas a₄ + cas a₅)))
    (hs : ∀ p r, p ≠ r → q p r ≠ 0 →
      (p.1.1 = r.1.1 + 2 ∨ r.1.1 = p.1.1 + 2) ∧ (p.1.2 = r.1.2 + 2 ∨ r.1.2 = p.1.2 + 2))
    (h1 : ∀ p r, r.1.1 = p.1.1 + 2 → r.1.2 = p.1.2 + 2 → star (θ p) * q p r * θ r = (linkSame S a₂ a₃ a₄ a₅ r.1 : ℂ))
    (h2 : ∀ p r, r.1.1 = p.1.1 + 2 → p.1.2 = r.1.2 + 2 → star (θ p) * q p r * θ r = (linkOpp S a₂ a₃ a₄ a₅ r.1 : ℂ))
    (p r : gridSite S a₂ a₃ a₄ a₅) : star (θ p) * q p r * θ r = (linksQ S a₂ a₃ a₄ a₅ p r : ℂ) := by
  have hconj : star (θ p) * q p r * θ r = star (star (θ r) * q r p * θ p) := by
    rw [← hherm.apply p r]
    simp only [star_mul, star_star]
    ring
  unfold linksQ
  split_ifs with c0 c1 c2 c3 c4
  · subst c0
    rw [hd, show star (θ p) * _ * θ p = star (θ p) * θ p * (1 / 4 * (casZ p.1.1 - (cas a₂ + cas a₃)) *
      (casZ p.1.2 - (cas a₄ + cas a₅))) by ring, hθ, cas_real, cas_real, cas_real, cas_real]
    unfold casZ; push_cast; ring
  · have e1 := congrArg Prod.fst c1; have e2 := congrArg Prod.snd c1
    dsimp only at e1 e2
    rw [hconj, h1 r p (by omega) (by omega), Complex.star_def, Complex.conj_ofReal]
  · have e1 := congrArg Prod.fst c2; have e2 := congrArg Prod.snd c2
    dsimp only at e1 e2
    exact h1 p r (by omega) (by omega)
  · have e1 := congrArg Prod.fst c3; have e2 := congrArg Prod.snd c3
    dsimp only at e1 e2
    rw [hconj, h2 r p (by omega) (by omega), Complex.star_def, Complex.conj_ofReal]
  · have e1 := congrArg Prod.fst c4; have e2 := congrArg Prod.snd c4
    dsimp only at e1 e2
    exact h2 p r (by omega) (by omega)
  · have : q p r = 0 := by
      by_contra h
      obtain ⟨h3, h4⟩ := hs p r c0 h
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · exact c1 (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · exact c3 (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · exact c4 (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · exact c2 (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    rw [this]; simp

/-! ### The common spin zero -/

/-- The sites for `J = 0` as those of a grid with one row. -/
def rowEquiv (a₂ a₃ a₄ a₅ : ℕ) : gridSite a₅ a₂ a₃ a₄ 0 ≃ gridSite 0 a₂ a₃ a₄ a₅ where
  toFun p := ⟨(p.1.1, p.1.1), by have := mem_gridSite.1 p.2; rw [mem_gridSite]; dsimp only; push_cast at *; omega⟩
  invFun p := ⟨(p.1.1, a₄), by have := mem_gridSite.1 p.2; rw [mem_gridSite]; dsimp only; push_cast at *; omega⟩
  left_inv p := by
    have := mem_gridSite.1 p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only; push_cast at *; omega
  right_inv p := by
    have := mem_gridSite.1 p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    dsimp only; push_cast at *; omega

/-- The phases for `J = 0`. -/
theorem zero_phases {ε q m' : Matrix (gridSite 0 a₂ a₃ a₄ a₅) (gridSite 0 a₂ a₃ a₄ a₅) ℂ} {c d e : ℂ}
    (hq : QRel c d (gK 0 a₂ a₃ a₄ a₅) (gL 0 a₂ a₃ a₄ a₅) ε q)
    (hm' : LinkRel (cas a₂) (cas a₃) (gK 0 a₂ a₃ a₄ a₅) (cas a₄ • 1)
      ((1 / 2 : ℂ) • ((cas a₅ - cas a₄) • 1 - gK 0 a₂ a₃ a₄ a₅)) m')
    (hε : ε = (2 : ℂ) • m' + e • 1) :
    ∃ θ : gridSite 0 a₂ a₃ a₄ a₅ → ℂ, (∀ p, star (θ p) * θ p = 1) ∧ ∀ p r, r.1.1 = p.1.1 + 2 → r.1.2 = p.1.2 + 2 →
      star (θ p) * q p r * θ r = (linkSame 0 a₂ a₃ a₄ a₅ r.1 : ℂ) := by
  set E := rowEquiv a₂ a₃ a₄ a₅
  have hrow : ∀ p : gridSite a₅ a₂ a₃ a₄ 0, p.1.2 = a₄ := fun p => by
    have := mem_gridSite.1 p.2; push_cast at this; omega
  have hL := hm'.submatrix E
  have e1 : (gK 0 a₂ a₃ a₄ a₅).submatrix E E = gK a₅ a₂ a₃ a₄ 0 := submatrix_diagonal_equiv _ _
  have hcz : casZ (a₄ : ℤ) = cas a₄ := by unfold casZ cas; push_cast; ring
  have e2 : (cas a₄ • (1 : Matrix (gridSite 0 a₂ a₃ a₄ a₅) (gridSite 0 a₂ a₃ a₄ a₅) ℂ)).submatrix E E =
      gL a₅ a₂ a₃ a₄ 0 := by
    rw [smul_one_eq_diagonal, submatrix_diagonal_equiv, gL]
    congr 1; ext p
    rw [hrow, hcz]; rfl
  have e3 : ((1 / 2 : ℂ) • ((cas a₅ - cas a₄) • (1 : Matrix (gridSite 0 a₂ a₃ a₄ a₅) (gridSite 0 a₂ a₃ a₄ a₅) ℂ) -
      gK 0 a₂ a₃ a₄ a₅)).submatrix E E = gG a₅ a₂ a₃ a₄ 0 := by
    rw [gK, smul_one_eq_diagonal, diagonal_sub, ← diagonal_smul, submatrix_diagonal_equiv, gG]
    congr 1; ext p
    rw [hrow, hcz]
    change (1 / 2 : ℂ) * (cas a₅ - cas a₄ - casZ p.1.1) = _
    ring
  rw [e1, e2, e3] at hL
  have hnorm : ∀ p r : gridSite a₅ a₂ a₃ a₄ 0, r.1.1 = p.1.1 + 2 →
      ‖q (E p) (E r)‖ = linkSame 0 a₂ a₃ a₄ a₅ (r.1.1, r.1.1) ∧ 0 < linkSame 0 a₂ a₃ a₄ a₅ (r.1.1, r.1.1) := by
    intro p r h
    have hp := mem_gridSite.1 p.2
    have hr := mem_gridSite.1 r.2
    have hr2 := hrow r
    have hp2 := hrow p
    push_cast at hp hr
    have h1 := link_modulus hL h (hr2.trans hp2.symm)
    have hz : 1 < r.1.1 := by omega
    have h2 := zero_real a₂ a₃ a₄ a₅ hz (by omega) (by omega) (by omega)
    have h3 : 0 < gridX a₅ a₂ a₃ r.1 := gridX_pos_of_mem r.2 (by
      rw [show (r.1.1 - 2, r.1.2) = p.1 from Prod.ext (by dsimp only; omega) (by dsimp only; omega)]; exact p.2)
    rw [show ((r.1.1, (a₄ : ℤ)) : ℤ × ℤ) = r.1 from Prod.ext rfl hr2.symm] at h2
    have hz' : (1 : ℝ) < r.1.1 := by exact_mod_cast hz
    refine ⟨?_, by rw [h2]; positivity⟩
    have hne : E p ≠ E r := fun h' => by
      have := congrArg (fun z => z.1.1) h'
      change p.1.1 = r.1.1 at this
      omega
    have h4 : q (E p) (E r) = 1 / 8 * r.1.1 * (r.1.1 * m' (E p) (E r)) := by
      rw [q_apply hq, ite_eq_right hne, zero_add, hε, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        one_apply_ne hne]
      change 1 / 16 * ((casZ p.1.1 - casZ r.1.1) * (casZ p.1.1 - casZ r.1.1)) * _ = _
      rw [h]; unfold casZ; simp only [smul_eq_mul]; push_cast; ring
    have h5 : ‖(r.1.1 : ℂ) * m' (E p) (E r)‖ = gridX a₅ a₂ a₃ r.1 := h1
    rw [h4, norm_mul, h5, h2, norm_mul, Complex.norm_intCast, abs_of_pos (by linarith)]
    norm_num
    ring
  let q' := q.submatrix E E
  obtain ⟨t, ht, htx, -⟩ := exists_gauge (gridSite a₅ a₂ a₃ a₄ 0) (fun P => ext0 q' (P.1 - 2, P.2) P) (fun _ => 1)
    (fun P hP hQ => by
      have h1 := hnorm ⟨P, hP⟩ ⟨_, hQ⟩ rfl
      have h2 := ext0_coe (m := q') ⟨P, hP⟩ ⟨_, hQ⟩
      dsimp only at h2 ⊢
      rw [add_sub_cancel_right, h2, ← norm_pos_iff]
      exact lt_of_lt_of_eq h1.2 h1.1.symm)
    (fun P hP hQ => one_ne_zero)
    (fun P hP _ hQ => by
      have h1 := hrow ⟨P, hP⟩; have h2 := hrow ⟨_, hQ⟩; dsimp only at h1 h2; omega)
    (fun P hP _ hQ => by
      have h1 := hrow ⟨P, hP⟩; have h2 := hrow ⟨_, hQ⟩; dsimp only at h1 h2; omega)
  refine ⟨fun p => t (E.symm p).1, fun p => ?_, fun p r h1 h2 => ?_⟩
  · rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht _ (E.symm p).2]; simp
  · have hr' : ((E.symm r).1 : ℤ × ℤ) = ((E.symm p).1.1 + 2, (E.symm p).1.2) := Prod.ext h1 rfl
    have h3 := htx (E.symm p).1 (E.symm p).2 (by rw [← hr']; exact (E.symm r).2)
    have h4 := ext0_coe (m := q') (E.symm p) (E.symm r)
    have h5 := hnorm (E.symm p) (E.symm r) h1
    rw [add_sub_cancel_right, ← hr', show ((E.symm p).1.1, (E.symm r).1.2) = (E.symm p).1 from rfl, h4] at h3
    have h6 : q' (E.symm p) (E.symm r) = q p r := by
      simp only [q', submatrix_apply, Equiv.apply_symm_apply]
    simp only [Equiv.apply_symm_apply] at h5
    rw [h6, h5.1] at h3
    refine h3.trans ?_
    have hr := mem_gridSite.1 r.2
    push_cast at hr
    congr 2
    exact Prod.ext rfl (by change r.1.1 = r.1.2; omega)

/-! ### The phases -/

/-- The phase `i^(v - J)`. -/
noncomputable def chi (S : ℕ) (P : ℤ × ℤ) : ℂ := Complex.I ^ ((P.1 + P.2 - S) / 2).toNat

lemma I_unit (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I]; simp

lemma chi_unit (P : ℤ × ℤ) : star (chi S P) * chi S P = 1 := I_unit _

/-- The colour of a site as a number. -/
def num (S : ℕ) (P : ℤ × ℤ) : ℕ := ((P.1 + P.2 - S) / 2).toNat

lemma grid_num {p r : gridSite S a₂ a₃ a₄ a₅} (h : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r ≠ 0) :
    num S r.1 = num S p.1 + 1 ∨ num S p.1 = num S r.1 + 1 := by
  have hp := mem_gridSite.1 p.2
  have hr := mem_gridSite.1 r.2
  change gridEntry 1 1 S a₂ a₃ a₄ a₅ p.1 r.1 ≠ 0 at h
  unfold gridEntry linkKernel at h
  unfold num
  split_ifs at h with c1 c2 c3 c4
  · left; omega
  · right; omega
  · left; omega
  · right; omega
  · exact absurd rfl h

/-- The skew matrix of `T / i`. -/
noncomputable def skewK (S a₂ a₃ a₄ a₅ : ℕ) : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ := fun p r =>
  (if num S p.1 < num S r.1 then 1 else -1) * (gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r / 4)

lemma skewK_transpose : (skewK S a₂ a₃ a₄ a₅)ᵀ = -skewK S a₂ a₃ a₄ a₅ := by
  ext p r
  have hsym : gridMatrix 1 1 S a₂ a₃ a₄ a₅ r p = gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r := by
    change gridEntry 1 1 S a₂ a₃ a₄ a₅ r.1 p.1 = gridEntry 1 1 S a₂ a₃ a₄ a₅ p.1 r.1
    unfold gridEntry; exact linkKernel_symm _ _
  rw [transpose_apply, Matrix.neg_apply, skewK, skewK, hsym]
  by_cases h : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r = 0
  · rw [h]; simp
  · rcases grid_num h with h1 | h1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring

lemma skewK_abs (p r : gridSite S a₂ a₃ a₄ a₅) :
    4 * |skewK S a₂ a₃ a₄ a₅ p r| = gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r := by
  have h := gridMatrix_nonneg (α := 1) (β := 1) p r
  rw [skewK, abs_mul, abs_of_nonneg (div_nonneg h (by norm_num))]
  split_ifs <;> simp <;> ring

lemma chi_skew (p r : gridSite S a₂ a₃ a₄ a₅) :
    star (chi S p.1) * (gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r : ℂ) * chi S r.1 = 4 * (Complex.I * (skewK S a₂ a₃ a₄ a₅ p r : ℂ)) := by
  by_cases h : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r = 0
  · rw [skewK, h]; simp
  · rcases grid_num h with h1 | h1
    · have e : chi S r.1 = chi S p.1 * Complex.I := by
        change Complex.I ^ num S r.1 = Complex.I ^ num S p.1 * _
        rw [h1, pow_succ]
      rw [skewK, ite_eq_left (by omega), e]; push_cast
      linear_combination (gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r : ℂ) * Complex.I * chi_unit (S := S) p.1
    · have e : chi S p.1 = chi S r.1 * Complex.I := by
        change Complex.I ^ num S p.1 = Complex.I ^ num S r.1 * _
        rw [h1, pow_succ]
      rw [skewK, ite_eq_right (by omega), e, star_mul, show star Complex.I = -Complex.I from Complex.conj_I]; push_cast
      linear_combination -(gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r : ℂ) * Complex.I * chi_unit (S := S) r.1

/-- **The phases of the basis.** -/
theorem exists_phases_Q {c' d' e : ℂ}
    (hq : QRel (cas a₂ + cas a₃) (cas a₄ + cas a₅) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) ε q)
    (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
    (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
    (s1 : SquareRel (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m n ε)
    (s2 : SquareRel (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n m ε)
    (D1 : DoubleRel c' (gK S a₂ a₃ a₄ a₅) n ε) (D2 : DoubleRel d' (gL S a₂ a₃ a₄ a₅) m ε) (hherm : q.IsHermitian)
    (h0 : S = 0 → ∃ m' : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ,
      LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (cas a₄ • 1)
        ((1 / 2 : ℂ) • ((cas a₅ - cas a₄) • 1 - gK S a₂ a₃ a₄ a₅)) m' ∧ ε = (2 : ℂ) • m' + e • 1) :
    ∃ θ : gridSite S a₂ a₃ a₄ a₅ → ℂ, (∀ p, star (θ p) * θ p = 1) ∧
      (∀ p r, star (θ p) * q p r * θ r = (linksQ S a₂ a₃ a₄ a₅ p r : ℂ)) ∧
      ∀ p r, star (θ p) * smallOp 1 1 m n p r * θ r = 4 * (Complex.I * (skewK S a₂ a₃ a₄ a₅ p r : ℂ)) := by
  obtain ⟨φ, hφ, hG⟩ := exists_phases hm hn s1 s2 1 1
  have hsup := fun p r => q_support (p := p) (r := r) hq hm hn D1 D2
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS
    obtain ⟨m', hm', hε⟩ := h0 rfl
    obtain ⟨θ, hθ, h1⟩ := zero_phases hq hm' hε
    have hsite : ∀ p : gridSite 0 a₂ a₃ a₄ a₅, p.1.1 = p.1.2 := fun p => by
      have := mem_gridSite.1 p.2; push_cast at this; omega
    refine ⟨θ, hθ, eq_linksQ hherm hθ (q_diag hq) hsup h1 fun p r h2 h3 => ?_, fun p r => ?_⟩
    · have := hsite p; have := hsite r; omega
    · have hg : gridMatrix 1 1 0 a₂ a₃ a₄ a₅ p r = 0 := by
        have := hsite p; have := hsite r
        change gridEntry 1 1 0 a₂ a₃ a₄ a₅ p.1 r.1 = 0
        unfold gridEntry linkKernel
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have h2 := hG p r
      have hne : ∀ p, φ p ≠ 0 := fun p h => by have := hφ p; rw [h] at this; simp at this
      rw [hg, Complex.ofReal_zero, mul_eq_zero, mul_eq_zero, star_eq_zero] at h2
      have h3 : smallOp 1 1 m n p r = 0 := by
        rcases h2 with (h2 | h2) | h2
        · exact absurd h2 (hne p)
        · exact h2
        · exact absurd h2 (hne r)
      rw [h3, skewK, hg]; simp
  · have hun : ∀ p : gridSite S a₂ a₃ a₄ a₅, star (φ p * chi S p.1) * (φ p * chi S p.1) = 1 := fun p => by
      rw [star_mul]
      linear_combination star (chi S p.1) * chi S p.1 * hφ p + chi_unit (S := S) p.1
    have hmove : ∀ (B : ℂ) (p r : gridSite S a₂ a₃ a₄ a₅), star (φ p * chi S p.1) * B * (φ r * chi S r.1) =
        star (chi S p.1) * (star (φ p) * B * φ r) * chi S r.1 := fun B p r => by rw [star_mul]; ring
    refine ⟨fun p => φ p * chi S p.1, hun, eq_linksQ hherm hun (q_diag hq) hsup (fun p r h1 h2 => ?_)
      fun p r h1 h2 => ?_, fun p r => ?_⟩
    · have hp := mem_gridSite.1 p.2
      have e : chi S r.1 = chi S p.1 * Complex.I ^ 2 := by
        change Complex.I ^ num S r.1 = Complex.I ^ num S p.1 * _
        rw [← pow_add]; congr 1; unfold num; omega
      rw [hmove, q_same hq hm hn s1 s2 hφ hG hS h1 h2, e, Complex.I_sq]
      linear_combination (linkSame S a₂ a₃ a₄ a₅ r.1 : ℂ) * chi_unit (S := S) p.1
    · have e : chi S r.1 = chi S p.1 := by
        change Complex.I ^ num S r.1 = Complex.I ^ num S p.1
        congr 1; unfold num; omega
      rw [hmove, q_opp hq hm hn s1 s2 hφ hG h1 h2, e]
      linear_combination (linkOpp S a₂ a₃ a₄ a₅ r.1 : ℂ) * chi_unit (S := S) p.1
    · rw [hmove, hG, chi_skew]

end ConservedQuantity
