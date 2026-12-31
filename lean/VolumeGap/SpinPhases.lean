/-
The matrix of `i A_{α,β}` in the recoupling basis is unitarily equivalent, by a diagonal matrix of
phases, to the matrix `gridMatrix` (`exists_phases`). "The Volume Gap at Five-Valent Vertices",
Proposition 4.4.
-/
import VolumeGap.SpinGauge

namespace VolumeGap

open Matrix Finset

lemma LinkRel.submatrix {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {cj ck : ℂ} {κ lam g m : Matrix σ σ ℂ} (h : LinkRel cj ck κ lam g m) (e : τ ≃ σ) :
    LinkRel cj ck (κ.submatrix e e) (lam.submatrix e e) (g.submatrix e e) (m.submatrix e e) := by
  have hm : ∀ M N : Matrix σ σ ℂ, M.submatrix e e * N.submatrix e e = (M * N).submatrix e e :=
    fun M N => submatrix_mul_equiv M N e e e
  have hs : ∀ M N : Matrix σ σ ℂ, M.submatrix e e - N.submatrix e e = (M - N).submatrix e e :=
    fun M N => rfl
  have ha : ∀ M N : Matrix σ σ ℂ, M.submatrix e e + N.submatrix e e = (M + N).submatrix e e :=
    fun M N => rfl
  have hc : ∀ (c : ℂ) (M : Matrix σ σ ℂ), c • M.submatrix e e = (c • M).submatrix e e :=
    fun c M => rfl
  have hn : ∀ M : Matrix σ σ ℂ, -M.submatrix e e = (-M).submatrix e e := fun M => rfl
  refine ⟨h.herm.submatrix e, ?_, ?_, ?_⟩
  · rw [hm, hm, h.comm]
  · simp only [hm, hs, ha, hc]; rw [h.double]
  · simp only [hm, hs, ha, hc, hn]; rw [h.link]

section Phases

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- Exchanging the two pairs. -/
def siteSwap (S a₂ a₃ a₄ a₅ : ℕ) : gridSite S a₄ a₅ a₂ a₃ ≃ gridSite S a₂ a₃ a₄ a₅ where
  toFun p := ⟨p.1.swap, swap_mem_gridSite.2 p.2⟩
  invFun p := ⟨p.1.swap, swap_mem_gridSite.2 p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {m n ε : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ}

lemma LinkRel.swap (h : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) n) : LinkRel (cas a₄) (cas a₅) (gK S a₄ a₅ a₂ a₃) (gL S a₄ a₅ a₂ a₃)
      (gG S a₄ a₅ a₂ a₃) (n.submatrix (siteSwap S a₂ a₃ a₄ a₅) (siteSwap S a₂ a₃ a₄ a₅)) := by
  have h1 := h.submatrix (siteSwap S a₂ a₃ a₄ a₅)
  have e1 : (gL S a₂ a₃ a₄ a₅).submatrix (siteSwap S a₂ a₃ a₄ a₅) (siteSwap S a₂ a₃ a₄ a₅) =
      gK S a₄ a₅ a₂ a₃ := submatrix_diagonal_equiv _ _
  have e2 : (gK S a₂ a₃ a₄ a₅).submatrix (siteSwap S a₂ a₃ a₄ a₅) (siteSwap S a₂ a₃ a₄ a₅) =
      gL S a₄ a₅ a₂ a₃ := submatrix_diagonal_equiv _ _
  have e3 : (gG S a₂ a₃ a₄ a₅).submatrix (siteSwap S a₂ a₃ a₄ a₅) (siteSwap S a₂ a₃ a₄ a₅) =
      gG S a₄ a₅ a₂ a₃ := by
    refine (submatrix_diagonal_equiv _ _).trans ?_
    rw [gG]
    congr 1
    ext p
    change (cas S - casZ p.1.2 - casZ p.1.1) / 2 = (cas S - casZ p.1.1 - casZ p.1.2) / 2
    ring
  rwa [e1, e2, e3] at h1

/-- The selection rule in the second direction. -/
lemma link_support' (h : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) n) {p q : gridSite S a₂ a₃ a₄ a₅} (hpq : n p q ≠ 0) :
    p.1.1 = q.1.1 ∧ (p.1.2 = q.1.2 ∨ p.1.2 = q.1.2 + 2 ∨ p.1.2 + 2 = q.1.2) :=
  link_support h.swap (p := (siteSwap S a₂ a₃ a₄ a₅).symm p) (q := (siteSwap S a₂ a₃ a₄ a₅).symm q) hpq

/-- The moduli in the second direction. -/
lemma link_modulus' (h : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) n) {p q : gridSite S a₂ a₃ a₄ a₅} (h1 : q.1.2 = p.1.2 + 2)
    (h2 : q.1.1 = p.1.1) : ‖(q.1.2 : ℂ) * n p q‖ = gridD S a₄ a₅ q.1 := by
  rw [gridD_eq_gridX_swap]
  exact link_modulus h.swap (p := (siteSwap S a₂ a₃ a₄ a₅).symm p)
    (q := (siteSwap S a₂ a₃ a₄ a₅).symm q) h1 h2

/-- The two products of entries around a unit square have a positive ratio. -/
lemma square_ratio
    (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
    (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
    (h1 : SquareRel (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m n ε)
    (h2 : SquareRel (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n m ε)
    {x y : ℤ} (hp : (x, y) ∈ gridSite S a₂ a₃ a₄ a₅) (hr1 : (x + 2, y) ∈ gridSite S a₂ a₃ a₄ a₅)
    (hr2 : (x, y + 2) ∈ gridSite S a₂ a₃ a₄ a₅) (hq : (x + 2, y + 2) ∈ gridSite S a₂ a₃ a₄ a₅) :
    ∃ c : ℝ, 0 < c ∧ m ⟨_, hp⟩ ⟨_, hr1⟩ * n ⟨_, hr1⟩ ⟨_, hq⟩ =
      c * (n ⟨_, hp⟩ ⟨_, hr2⟩ * m ⟨_, hr2⟩ ⟨_, hq⟩) := by
  have e1 : (m * n) ⟨_, hp⟩ ⟨_, hq⟩ = m ⟨_, hp⟩ ⟨_, hr1⟩ * n ⟨_, hr1⟩ ⟨_, hq⟩ := by
    rw [mul_apply]
    refine Finset.sum_eq_single _ (fun r _ hr => ?_) (by simp)
    by_contra h
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h
    have h5 := (link_support hm h3).1
    have h6 := (link_support' hn h4).1
    exact hr (Subtype.ext (Prod.ext h6 h5.symm))
  have e2 : (n * m) ⟨_, hp⟩ ⟨_, hq⟩ = n ⟨_, hp⟩ ⟨_, hr2⟩ * m ⟨_, hr2⟩ ⟨_, hq⟩ := by
    rw [mul_apply]
    refine Finset.sum_eq_single _ (fun r _ hr => ?_) (by simp)
    by_contra h
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h
    have h5 := (link_support' hn h3).1
    have h6 := (link_support hm h4).1
    exact hr (Subtype.ext (Prod.ext h5.symm h6))
  have k1 := congrFun (congrFun h1 ⟨_, hp⟩) ⟨_, hq⟩
  have k2 := congrFun (congrFun h2 ⟨_, hp⟩) ⟨_, hq⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gK, gL, gG,
    diagonal_mul, mul_diagonal, e1, e2, casZ, cas] at k1 k2
  rw [mem_gridSite] at hr1 hr2 hp
  dsimp only at hr1 hr2 hp
  let A : ℝ := (S + 1) ^ 2 - (x - y + 1) ^ 2
  let B : ℝ := (S + 1) ^ 2 - (x - y - 1) ^ 2
  have h3 : (x : ℝ) + 2 - y ≤ S := by exact_mod_cast hr1.2.2.1
  have h4 : (y : ℝ) + 2 - x ≤ S := by exact_mod_cast hr2.2.2.2.1
  have hA : 0 < A := by
    have : A = (S - (x - y)) * (S + 2 + (x - y)) := by simp only [A]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hB : 0 < B := by
    have : B = (S + (x - y)) * (S + 2 - (x - y)) := by simp only [B]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  refine ⟨A / B, div_pos hA hB, ?_⟩
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hB']
  simp only [A, B]
  push_cast at k1 k2 ⊢
  linear_combination (((S : ℂ) + 1) ^ 2 - ((x : ℂ) - y - 1) ^ 2) / 4 * k1 -
    (((S : ℂ) + 1) ^ 2 - ((x : ℂ) - y + 1) ^ 2) / 4 * k2

/-- A sign that alternates when `α` is negative. -/
noncomputable def sg (α : ℝ) (k : ℤ) : ℝ := if α < 0 ∧ k % 2 = 0 then -1 else 1

lemma sg_mul_self (α : ℝ) (k : ℤ) : sg α k * sg α k = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sg_mul_succ (α : ℝ) (k : ℤ) : sg α k * sg α (k + 1) * α = |α| := by
  unfold sg
  by_cases hα : α < 0
  · rw [abs_of_neg hα]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [ite_eq_left ⟨hα, h⟩, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_left ⟨hα, by omega⟩]; ring
  · rw [ite_eq_right fun h => hα h.1, ite_eq_right fun h => hα h.1, abs_of_nonneg (not_lt.1 hα)]
    ring

/-- The matrix of `i A_{α,β}` on the sites. -/
noncomputable def smallOp (α β : ℝ) (m n : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ :=
  Complex.I • ((α : ℂ) • (gK S a₂ a₃ a₄ a₅ * m - m * gK S a₂ a₃ a₄ a₅) +
    (β : ℂ) • (gL S a₂ a₃ a₄ a₅ * n - n * gL S a₂ a₃ a₄ a₅))

lemma smallOp_apply (α β : ℝ) (p q : gridSite S a₂ a₃ a₄ a₅) : smallOp α β m n p q =
    Complex.I * (α * ((casZ p.1.1 - casZ q.1.1) * m p q) +
      β * ((casZ p.1.2 - casZ q.1.2) * n p q)) := by
  simp only [smallOp, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, gK, gL, diagonal_mul,
    mul_diagonal, smul_eq_mul]
  ring

lemma smallOp_symm (hm : m.IsHermitian) (hn : n.IsHermitian) (α β : ℝ)
    (p q : gridSite S a₂ a₃ a₄ a₅) : star (smallOp α β m n p q) = smallOp α β m n q p := by
  rw [smallOp_apply, smallOp_apply, ← hm.apply q p, ← hn.apply q p]
  have h : ∀ z : ℤ, (starRingEnd ℂ) (casZ z) = casZ z := by
    intro z
    have : casZ z = ((rcas z : ℝ) : ℂ) := by unfold casZ rcas; push_cast; ring
    rw [this, Complex.conj_ofReal]
  simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_I, Complex.conj_ofReal, h]
  ring

/-- **The phases of the basis.** -/
theorem exists_phases
    (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
    (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
    (h1 : SquareRel (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m n ε)
    (h2 : SquareRel (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n m ε) (α β : ℝ) :
    ∃ φ : gridSite S a₂ a₃ a₄ a₅ → ℂ, (∀ p, star (φ p) * φ p = 1) ∧
      ∀ p q, star (φ p) * smallOp α β m n p q * φ q =
        ((gridMatrix α β S a₂ a₃ a₄ a₅ p q : ℝ) : ℂ) := by
  let zx : ℤ × ℤ → ℂ := fun P => -Complex.I * (P.1 * ext0 m (P.1 - 2, P.2) P)
  let zy : ℤ × ℤ → ℂ := fun P => -Complex.I * (P.2 * ext0 n (P.1, P.2 - 2) P)
  have zx' : ∀ p q : gridSite S a₂ a₃ a₄ a₅, q.1 = (p.1.1 + 2, p.1.2) →
      zx (p.1.1 + 2, p.1.2) = -Complex.I * (q.1.1 * m p q) := by
    intro p q hq
    have e := ext0_coe (m := m) p q
    rw [← hq]
    simp only [zx]
    rw [show (q.1.1 - 2, q.1.2) = p.1 by rw [hq, add_sub_cancel_right], e]
  have zy' : ∀ p q : gridSite S a₂ a₃ a₄ a₅, q.1 = (p.1.1, p.1.2 + 2) →
      zy (p.1.1, p.1.2 + 2) = -Complex.I * (q.1.2 * n p q) := by
    intro p q hq
    have e := ext0_coe (m := n) p q
    rw [← hq]
    simp only [zy]
    rw [show (q.1.1, q.1.2 - 2) = p.1 by rw [hq, add_sub_cancel_right], e]
  have nx : ∀ P ∈ gridSite S a₂ a₃ a₄ a₅, (P.1 + 2, P.2) ∈ gridSite S a₂ a₃ a₄ a₅ →
      ‖zx (P.1 + 2, P.2)‖ = gridX S a₂ a₃ (P.1 + 2, P.2) := by
    intro P hP hQ
    rw [zx' ⟨P, hP⟩ ⟨_, hQ⟩ rfl, norm_mul,
      link_modulus hm (p := ⟨P, hP⟩) (q := ⟨_, hQ⟩) rfl rfl]
    simp
  have ny : ∀ P ∈ gridSite S a₂ a₃ a₄ a₅, (P.1, P.2 + 2) ∈ gridSite S a₂ a₃ a₄ a₅ →
      ‖zy (P.1, P.2 + 2)‖ = gridD S a₄ a₅ (P.1, P.2 + 2) := by
    intro P hP hQ
    rw [zy' ⟨P, hP⟩ ⟨_, hQ⟩ rfl, norm_mul,
      link_modulus' hn (p := ⟨P, hP⟩) (q := ⟨_, hQ⟩) rfl rfl]
    simp
  obtain ⟨θ, hθ, hθx, hθy⟩ := exists_gauge (gridSite S a₂ a₃ a₄ a₅) zx zy
    (fun P hP hQ => by
      rw [← norm_pos_iff, nx P hP hQ]
      exact gridX_pos_of_mem hQ (by dsimp only; rwa [add_sub_cancel_right]))
    (fun P hP hQ => by
      rw [← norm_pos_iff, ny P hP hQ]
      exact gridD_pos_of_mem hQ (by dsimp only; rwa [add_sub_cancel_right]))
    (fun P hP hQ hQ' => by
      rw [mem_gridSite] at hP hQ hQ' ⊢; dsimp only at *; omega)
    (fun P hP hr1 hr2 => by
      have hq : (P.1 + 2, P.2 + 2) ∈ gridSite S a₂ a₃ a₄ a₅ := by
        rw [mem_gridSite] at hP hr1 hr2 ⊢; dsimp only at *; omega
      obtain ⟨c, hc, h⟩ := square_ratio hm hn h1 h2 hP hr1 hr2 hq
      refine ⟨c, hc, ?_⟩
      rw [zx' ⟨P, hP⟩ ⟨_, hr1⟩ rfl, zy' ⟨P, hP⟩ ⟨_, hr2⟩ rfl]
      have e1 := zx' ⟨_, hr2⟩ ⟨_, hq⟩ rfl
      have e2 := zy' ⟨_, hr1⟩ ⟨_, hq⟩ rfl
      dsimp only at e1 e2 ⊢
      rw [e1, e2]
      linear_combination ((P.1 + 2 : ℤ) : ℂ) * ((P.2 + 2 : ℤ) : ℂ) * (Complex.I * Complex.I) * h)
  let s : ℤ × ℤ → ℝ := fun P => sg α (P.1 / 2) * sg β (P.2 / 2)
  have hs : ∀ P, s P * s P = 1 := fun P => by
    simp only [s]
    linear_combination sg β (P.2 / 2) * sg β (P.2 / 2) * sg_mul_self α (P.1 / 2) +
      sg_mul_self β (P.2 / 2)
  let φ : gridSite S a₂ a₃ a₄ a₅ → ℂ := fun p => θ p.1 * s p.1
  have hφ : ∀ p, star (φ p) * φ p = 1 := by
    intro p
    have h3 : star (θ p.1) * θ p.1 = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ _ p.2]; simp
    have h4 : (s p.1 : ℂ) * s p.1 = 1 := by exact_mod_cast hs p.1
    simp only [φ, star_mul, Complex.star_def, Complex.conj_ofReal] at h3 ⊢
    linear_combination (s p.1 : ℂ) * s p.1 * h3 + h4
  have hnx : ∀ p q, ¬(p.1.2 = q.1.2 ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.1 + 2 ∨ p.1.1 + 2 = q.1.1)) →
      m p q = 0 := fun p q h => by
    by_contra h'; exact h (link_support hm h')
  have hny : ∀ p q, ¬(p.1.1 = q.1.1 ∧ (p.1.2 = q.1.2 ∨ p.1.2 = q.1.2 + 2 ∨ p.1.2 + 2 = q.1.2)) →
      n p q = 0 := fun p q h => by
    by_contra h'; exact h (link_support' hn h')
  -- the links upwards
  have up1 : ∀ p q : gridSite S a₂ a₃ a₄ a₅, q.1 = (p.1.1 + 2, p.1.2) →
      star (φ p) * smallOp α β m n p q * φ q = ((|α| * gridX S a₂ a₃ q.1 : ℝ) : ℂ) := by
    intro p q hq
    have hq1 : q.1.1 = p.1.1 + 2 := by rw [hq]
    have hq2 : q.1.2 = p.1.2 := by rw [hq]
    have h3 := hθx p.1 p.2 (by rw [← hq]; exact q.2)
    rw [nx p.1 p.2 (by rw [← hq]; exact q.2), zx' p q hq, ← hq] at h3
    have h4 : smallOp α β m n p q = α * (-Complex.I * (q.1.1 * m p q)) := by
      rw [smallOp_apply, hny p q (by omega), hq1]
      unfold casZ; push_cast; ring
    have h5 : s p.1 * s q.1 * α = |α| := by
      simp only [s]
      rw [hq1, hq2, show (p.1.1 + 2) / 2 = p.1.1 / 2 + 1 by omega, ← sg_mul_succ α (p.1.1 / 2)]
      linear_combination sg α (p.1.1 / 2) * sg α (p.1.1 / 2 + 1) * α * sg_mul_self β (p.1.2 / 2)
    have h6 : (s p.1 : ℂ) * s q.1 * α = (|α| : ℝ) := by exact_mod_cast h5
    rw [h4]
    simp only [φ, star_mul, Complex.star_def, Complex.conj_ofReal] at h3 ⊢
    push_cast
    rw [← h3, ← h6]
    ring
  have up2 : ∀ p q : gridSite S a₂ a₃ a₄ a₅, q.1 = (p.1.1, p.1.2 + 2) →
      star (φ p) * smallOp α β m n p q * φ q = ((|β| * gridD S a₄ a₅ q.1 : ℝ) : ℂ) := by
    intro p q hq
    have hq1 : q.1.1 = p.1.1 := by rw [hq]
    have hq2 : q.1.2 = p.1.2 + 2 := by rw [hq]
    have h3 := hθy p.1 p.2 (by rw [← hq]; exact q.2)
    rw [ny p.1 p.2 (by rw [← hq]; exact q.2), zy' p q hq, ← hq] at h3
    have h4 : smallOp α β m n p q = β * (-Complex.I * (q.1.2 * n p q)) := by
      rw [smallOp_apply, hnx p q (by omega), hq2]
      unfold casZ; push_cast; ring
    have h5 : s p.1 * s q.1 * β = |β| := by
      simp only [s]
      rw [hq1, hq2, show (p.1.2 + 2) / 2 = p.1.2 / 2 + 1 by omega, ← sg_mul_succ β (p.1.2 / 2)]
      linear_combination sg β (p.1.2 / 2) * sg β (p.1.2 / 2 + 1) * β * sg_mul_self α (p.1.1 / 2)
    have h6 : (s p.1 : ℂ) * s q.1 * β = (|β| : ℝ) := by exact_mod_cast h5
    rw [h4]
    simp only [φ, star_mul, Complex.star_def, Complex.conj_ofReal] at h3 ⊢
    push_cast
    rw [← h3, ← h6]
    ring
  have hconj : ∀ p q, star (φ p) * smallOp α β m n p q * φ q =
      star (star (φ q) * smallOp α β m n q p * φ p) := by
    intro p q
    rw [← smallOp_symm hm.herm hn.herm α β q p]
    generalize φ p = u
    generalize φ q = w
    simp only [star_mul, star_star]
    ring
  refine ⟨φ, hφ, fun p q => ?_⟩
  change _ = ((gridEntry α β S a₂ a₃ a₄ a₅ p.1 q.1 : ℝ) : ℂ)
  unfold gridEntry linkKernel
  dsimp only
  split_ifs with c1 c2 c3 c4
  · exact up1 p q (Prod.ext c1.1 c1.2)
  · rw [hconj, up1 q p (Prod.ext c2.1 c2.2), Complex.star_def, Complex.conj_ofReal]
  · exact up2 p q (Prod.ext c3.1 c3.2)
  · rw [hconj, up2 q p (Prod.ext c4.1 c4.2), Complex.star_def, Complex.conj_ofReal]
  · rw [smallOp_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun h => hpq (Subtype.ext (Prod.ext h.1 h.2))
      rw [hnx p q (by omega), hny p q (by omega)]
      simp

end Phases

end VolumeGap
