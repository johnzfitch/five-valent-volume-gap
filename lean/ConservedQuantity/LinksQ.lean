/-
The matrix of `Q` on the sites of the grid for `J > 0`, in the basis in which `i A_{1,1}` is `gridMatrix`, times the
phase `i^n` with `n = v - J` (`q_entry`). Proposition 4.1 of "The Other Conserved Quantity".
-/
import ConservedQuantity.LinkReal
import VolumeGap.SpinPhases

namespace ConservedQuantity

open Matrix Finset VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

local notation "Mt" => Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ

/-- The double commutator that restricts the matrix of `(J₂ - J₃)·(J₄ - J₅)`. -/
def DoubleRel (c : ℂ) (κ n ε : Mt) : Prop :=
  κ * (κ * ε - ε * κ) - (κ * ε - ε * κ) * κ = (2 : ℂ) • (κ * ε + ε * κ) - c • n

/-- The matrix of `Q`. -/
def QRel (c d : ℂ) (κ lam ε q : Mt) : Prop :=
  (16 : ℂ) • q = (4 : ℂ) • ((κ - c • 1) * (lam - d • 1)) + (κ * (lam * ε - ε * lam) - (lam * ε - ε * lam) * κ)

variable {m n ε q : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ}

/-- The step of two in a coordinate from the double commutator. -/
lemma step_two {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) {e : ℂ} (he : e ≠ 0)
    (h : (casZ x - casZ y) ^ 2 * e = 2 * (casZ x + casZ y) * e) : x = y + 2 ∨ y = x + 2 := by
  have h1 : ((((x : ℂ) - y) ^ 2 - 4) * (((x : ℂ) + y + 2) ^ 2 - 4)) * e = 0 := by
    unfold casZ at h; linear_combination 16 * h
  have h2 := (mul_eq_zero.1 h1).resolve_right he
  have h3 : ((x - y) ^ 2 - 4) * ((x + y + 2) ^ 2 - 4) = 0 := by exact_mod_cast h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : (x - y - 2) * (x - y + 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h5 | h5 <;> omega
  · have : (x + y) * (x + y + 4) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 this with h5 | h5 <;> omega

lemma q_apply {c d : ℂ} (h : QRel c d (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) ε q) (p r : gridSite S a₂ a₃ a₄ a₅) :
    q p r = (if p = r then 1 / 4 * (casZ p.1.1 - c) * (casZ p.1.2 - d) else 0) +
      1 / 16 * ((casZ p.1.1 - casZ r.1.1) * (casZ p.1.2 - casZ r.1.2)) * ε p r := by
  have h1 := congrFun (congrFun h p) r
  have e1 : gK S a₂ a₃ a₄ a₅ - c • 1 = diagonal fun p => casZ p.1.1 - c := by
    rw [gK, smul_one_eq_diagonal, diagonal_sub]
  have e2 : gL S a₂ a₃ a₄ a₅ - d • 1 = diagonal fun p => casZ p.1.2 - d := by
    rw [gL, smul_one_eq_diagonal, diagonal_sub]
  rw [e1, e2, diagonal_mul_diagonal] at h1
  simp only [gK, gL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, diagonal_apply,
    smul_eq_mul] at h1
  split_ifs at h1 ⊢ with hpr
  · linear_combination 1 / 16 * h1
  · linear_combination 1 / 16 * h1

/-- The diagonal of `Q`. -/
lemma q_diag {c d : ℂ} (h : QRel c d (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) ε q) (p : gridSite S a₂ a₃ a₄ a₅) :
    q p p = 1 / 4 * (casZ p.1.1 - c) * (casZ p.1.2 - d) := by
  rw [q_apply h, ite_eq_left rfl]; ring

/-- The selection rule of `Q`. -/
lemma q_support {c d c' d' : ℂ} (h : QRel c d (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) ε q)
    (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
    (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
    (h1 : DoubleRel c' (gK S a₂ a₃ a₄ a₅) n ε) (h2 : DoubleRel d' (gL S a₂ a₃ a₄ a₅) m ε)
    {p r : gridSite S a₂ a₃ a₄ a₅} (hpr : p ≠ r) (h0 : q p r ≠ 0) :
    (p.1.1 = r.1.1 + 2 ∨ r.1.1 = p.1.1 + 2) ∧ (p.1.2 = r.1.2 + 2 ∨ r.1.2 = p.1.2 + 2) := by
  rw [q_apply h, ite_eq_right hpr, zero_add] at h0
  have he : ε p r ≠ 0 := right_ne_zero_of_mul h0
  have hκ : casZ p.1.1 - casZ r.1.1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hl : casZ p.1.2 - casZ r.1.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hx : p.1.1 ≠ r.1.1 := fun h => hκ (by rw [h, sub_self])
  have hy : p.1.2 ≠ r.1.2 := fun h => hl (by rw [h, sub_self])
  have hm0 : m p r = 0 := by by_contra h'; exact hy (link_support hm h').1
  have hn0 : n p r = 0 := by by_contra h'; exact hx (link_support' hn h').1
  have hp := site_nonneg p
  have hr := site_nonneg r
  have k1 := congrFun (congrFun h1 p) r
  have k2 := congrFun (congrFun h2 p) r
  simp only [gK, gL, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
    smul_eq_mul, hm0, hn0, mul_zero, sub_zero] at k1 k2
  exact ⟨step_two hp.1 hr.1 hx he (by linear_combination k1), step_two hp.2 hr.2 hy he (by linear_combination k2)⟩

section Products

variable (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
  (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
include hm hn

lemma mul_mn {p r s : gridSite S a₂ a₃ a₄ a₅} (h1 : s.1.1 = r.1.1) (h2 : s.1.2 = p.1.2) :
    (m * n) p r = m p s * n s r := by
  rw [mul_apply]
  refine Finset.sum_eq_single _ (fun t _ ht => ?_) (by simp)
  by_contra h
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h
  have h5 := (link_support hm h3).1
  have h6 := (link_support' hn h4).1
  exact ht (Subtype.ext (Prod.ext (h6.trans h1.symm) (h5.symm.trans h2.symm)))

lemma mul_nm {p r s : gridSite S a₂ a₃ a₄ a₅} (h1 : s.1.1 = p.1.1) (h2 : s.1.2 = r.1.2) :
    (n * m) p r = n p s * m s r := by
  rw [mul_apply]
  refine Finset.sum_eq_single _ (fun t _ ht => ?_) (by simp)
  by_contra h
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h
  have h5 := (link_support' hn h3).1
  have h6 := (link_support hm h4).1
  exact ht (Subtype.ext (Prod.ext (h5.symm.trans h1.symm) (h6.trans h2.symm)))

variable {φ : gridSite S a₂ a₃ a₄ a₅ → ℂ}
  (hG : ∀ p q, star (φ p) * smallOp 1 1 m n p q * φ q = ((gridMatrix 1 1 S a₂ a₃ a₄ a₅ p q : ℝ) : ℂ))
include hG

/-- The entry of `m` to the right, in the basis of the grid. -/
lemma mt_right {p r : gridSite S a₂ a₃ a₄ a₅} (h1 : r.1.1 = p.1.1 + 2) (h2 : r.1.2 = p.1.2) :
    star (φ p) * m p r * φ r = Complex.I * gridX S a₂ a₃ r.1 / (p.1.1 + 2) := by
  have h := hG p r
  have e1 : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r = gridX S a₂ a₃ r.1 := by
    change gridEntry 1 1 S a₂ a₃ a₄ a₅ p.1 r.1 = _
    rw [gridEntry, linkKernel, ite_eq_left ⟨h1, h2⟩]; simp
  have hx : ((p.1.1 : ℂ) + 2) ≠ 0 := by
    have := (site_nonneg p).1
    exact_mod_cast (show p.1.1 + 2 ≠ 0 by omega)
  rw [e1, smallOp_apply, h1, h2] at h
  rw [eq_div_iff hx, ← h]
  unfold casZ
  push_cast
  linear_combination (star (φ p) * m p r * φ r * (p.1.1 + 2)) * Complex.I_mul_I

/-- The entry of `n` upwards. -/
lemma nt_up {p r : gridSite S a₂ a₃ a₄ a₅} (h1 : r.1.1 = p.1.1) (h2 : r.1.2 = p.1.2 + 2) :
    star (φ p) * n p r * φ r = Complex.I * gridD S a₄ a₅ r.1 / (p.1.2 + 2) := by
  have h := hG p r
  have e1 : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r = gridD S a₄ a₅ r.1 := by
    change gridEntry 1 1 S a₂ a₃ a₄ a₅ p.1 r.1 = _
    rw [gridEntry, linkKernel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]; simp
  have hx : ((p.1.2 : ℂ) + 2) ≠ 0 := by
    have := (site_nonneg p).2
    exact_mod_cast (show p.1.2 + 2 ≠ 0 by omega)
  rw [e1, smallOp_apply, h1, h2] at h
  rw [eq_div_iff hx, ← h]
  unfold casZ
  push_cast
  linear_combination (star (φ p) * n p r * φ r * (p.1.2 + 2)) * Complex.I_mul_I

/-- The entry of `n` downwards. -/
lemma nt_down {p r : gridSite S a₂ a₃ a₄ a₅} (h1 : r.1.1 = p.1.1) (h2 : p.1.2 = r.1.2 + 2) :
    star (φ p) * n p r * φ r = -(Complex.I * gridD S a₄ a₅ p.1 / p.1.2) := by
  have h := hG p r
  have e1 : gridMatrix 1 1 S a₂ a₃ a₄ a₅ p r = gridD S a₄ a₅ p.1 := by
    change gridEntry 1 1 S a₂ a₃ a₄ a₅ p.1 r.1 = _
    rw [gridEntry, linkKernel, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left ⟨h1.symm, h2⟩]; simp
  have hx : (p.1.2 : ℂ) ≠ 0 := by
    have := (site_nonneg r).2
    exact_mod_cast (show p.1.2 ≠ 0 by omega)
  have h3 : (r.1.2 : ℂ) = p.1.2 - 2 := by rw [h2]; push_cast; ring
  rw [e1, smallOp_apply, h1] at h
  rw [← neg_div, eq_div_iff hx, ← h]
  unfold casZ
  rw [h3]
  push_cast
  linear_combination (star (φ p) * n p r * φ r * p.1.2) * Complex.I_mul_I

end Products

section Entries

variable {c d : ℂ} (hq : QRel c d (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) ε q)
  (hm : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m)
  (hn : LinkRel (cas a₄) (cas a₅) (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n)
  (s1 : SquareRel (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m n ε)
  (s2 : SquareRel (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n m ε)
  {φ : gridSite S a₂ a₃ a₄ a₅ → ℂ} (hφ : ∀ p, star (φ p) * φ p = 1)
  (hG : ∀ p q, star (φ p) * smallOp 1 1 m n p q * φ q = ((gridMatrix 1 1 S a₂ a₃ a₄ a₅ p q : ℝ) : ℂ))

lemma eps1 (s1 : SquareRel (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) m n ε) (p r : gridSite S a₂ a₃ a₄ a₅) :
    4 * (m * n) p r = (2 * (cas S - casZ p.1.1 - casZ p.1.2) + 2 * (casZ p.1.1 - casZ r.1.1) +
      (casZ p.1.1 - casZ r.1.1) * (casZ p.1.2 - casZ r.1.2)) * ε p r := by
  have k := congrFun (congrFun s1 p) r
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gK, gL, gG, diagonal_mul,
    mul_diagonal] at k
  linear_combination k

lemma eps2 (s2 : SquareRel (gL S a₂ a₃ a₄ a₅) (gK S a₂ a₃ a₄ a₅) (gG S a₂ a₃ a₄ a₅) n m ε) (p r : gridSite S a₂ a₃ a₄ a₅) :
    4 * (n * m) p r = (2 * (cas S - casZ p.1.1 - casZ p.1.2) + 2 * (casZ p.1.2 - casZ r.1.2) +
      (casZ p.1.1 - casZ r.1.1) * (casZ p.1.2 - casZ r.1.2)) * ε p r := by
  have k := congrFun (congrFun s2 p) r
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gK, gL, gG, diagonal_mul,
    mul_diagonal] at k
  linear_combination k

include hq hm hn s1 s2 hφ hG

/-- The link of `Q` to `(x + 2, y + 2)`. -/
lemma q_same (hS : 0 < S) {p r : gridSite S a₂ a₃ a₄ a₅} (h1 : r.1.1 = p.1.1 + 2) (h2 : r.1.2 = p.1.2 + 2) :
    star (φ p) * q p r * φ r = -((linkSame S a₂ a₃ a₄ a₅ r.1 : ℝ) : ℂ) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨x', y'⟩, hr⟩ := r
  dsimp only at h1 h2
  subst h1 h2
  have hp' := mem_gridSite.1 hp
  have hr' := mem_gridSite.1 hr
  dsimp only at hp' hr'
  have hx : ((x : ℂ) + 2) ≠ 0 := by exact_mod_cast (show x + 2 ≠ 0 by omega)
  have hy : ((y : ℂ) + 2) ≠ 0 := by exact_mod_cast (show y + 2 ≠ 0 by omega)
  have hSc : cas S = (casR S : ℂ) := by unfold cas casR; push_cast; ring
  rw [q_apply hq, ite_eq_right (fun h => by have := congrArg (fun z => z.1.1) h; dsimp only at this; omega), zero_add]
  by_cases hd : x + 2 - y ≤ S
  · -- over `(x + 2, y)`
    have hs : (x + 2, y) ∈ gridSite S a₂ a₃ a₄ a₅ := by rw [mem_gridSite]; dsimp only; omega
    have k := eps1 s1 ⟨(x, y), hp⟩ ⟨(x + 2, y + 2), hr⟩
    rw [mul_mn hm hn (p := ⟨(x, y), hp⟩) (r := ⟨(x + 2, y + 2), hr⟩) (s := ⟨(x + 2, y), hs⟩) rfl rfl] at k
    have t1 := mt_right hm hn hG (p := ⟨(x, y), hp⟩) (r := ⟨(x + 2, y), hs⟩) rfl rfl
    have t2 := nt_up hm hn hG (p := ⟨(x + 2, y), hs⟩) (r := ⟨(x + 2, y + 2), hr⟩) rfl rfl
    have hd' : (x : ℝ) + 2 - y ≤ S := by exact_mod_cast hd
    have hd2 : -(S : ℝ) ≤ x - y := by exact_mod_cast (show -(S : ℤ) ≤ x - y by omega)
    have hB : 0 < casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1) := by unfold casR; nlinarith
    have hreal := same_real S a₂ a₃ a₄ a₅ x y hB.le (by omega)
    have hreal' : (gridX S a₂ a₃ (x + 2, y) : ℂ) * gridD S a₄ a₅ (x + 2, y + 2) =
      8 * (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 + 1)) * linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) := by
      exact_mod_cast hreal
    have hBc : (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 + 1)) ≠ 0 := by exact_mod_cast hB.ne'
    have h3 := hφ ⟨(x + 2, y), hs⟩
    dsimp only at *
    rw [eq_div_iff hx] at t1
    rw [eq_div_iff hy] at t2
    generalize φ ⟨(x, y), hp⟩ = f at *
    generalize φ ⟨(x + 2, y), hs⟩ = g at *
    generalize φ ⟨(x + 2, y + 2), hr⟩ = w at *
    generalize m ⟨(x, y), hp⟩ ⟨(x + 2, y), hs⟩ = M at *
    generalize n ⟨(x + 2, y), hs⟩ ⟨(x + 2, y + 2), hr⟩ = N at *
    generalize ε ⟨(x, y), hp⟩ ⟨(x + 2, y + 2), hr⟩ = e at *
    generalize (gridX S a₂ a₃ (x + 2, y) : ℂ) = X at *
    generalize (gridD S a₄ a₅ (x + 2, y + 2) : ℂ) = D at *
    generalize (linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) : ℂ) = L at *
    have t3 : (star f * (M * N) * w) * ((x + 2) * (y + 2)) = -(X * D) := by
      linear_combination (star g * N * w * (y + 2)) * t1 + Complex.I * X * t2 -
        (star f * M * N * w * ((x + 2) * (y + 2))) * h3 + X * D * Complex.I_mul_I
    have k' : 4 * (M * N) = 2 * (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 + 1)) * e := by
      rw [k, hSc]; unfold casZ; push_cast; ring
    refine mul_left_cancel₀ hBc ?_
    unfold casZ
    push_cast
    linear_combination (-(1 / 32) * star f * w * ((x + 2) * (y + 2))) * k' + 1 / 8 * t3 - 1 / 8 * hreal'
  · -- over `(x, y + 2)`
    have hs : (x, y + 2) ∈ gridSite S a₂ a₃ a₄ a₅ := by rw [mem_gridSite]; dsimp only; omega
    have k := eps2 s2 ⟨(x, y), hp⟩ ⟨(x + 2, y + 2), hr⟩
    rw [mul_nm hm hn (p := ⟨(x, y), hp⟩) (r := ⟨(x + 2, y + 2), hr⟩) (s := ⟨(x, y + 2), hs⟩) rfl rfl] at k
    have t1 := nt_up hm hn hG (p := ⟨(x, y), hp⟩) (r := ⟨(x, y + 2), hs⟩) rfl rfl
    have t2 := mt_right hm hn hG (p := ⟨(x, y + 2), hs⟩) (r := ⟨(x + 2, y + 2), hr⟩) rfl rfl
    have hd' : (x : ℝ) - y = S := by exact_mod_cast (show x - y = S by omega)
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS
    have hB : 0 < casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 - 1) := by rw [hd']; unfold casR; nlinarith
    have hreal := same_real' S a₂ a₃ a₄ a₅ x y hB.le (by omega)
    have hreal' : (gridD S a₄ a₅ (x, y + 2) : ℂ) * gridX S a₂ a₃ (x + 2, y + 2) =
      8 * (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 - 1)) * linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) := by
      exact_mod_cast hreal
    have hBc : (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 - 1)) ≠ 0 := by exact_mod_cast hB.ne'
    have h3 := hφ ⟨(x, y + 2), hs⟩
    dsimp only at *
    rw [eq_div_iff hy] at t1
    rw [eq_div_iff hx] at t2
    generalize φ ⟨(x, y), hp⟩ = f at *
    generalize φ ⟨(x, y + 2), hs⟩ = g at *
    generalize φ ⟨(x + 2, y + 2), hr⟩ = w at *
    generalize n ⟨(x, y), hp⟩ ⟨(x, y + 2), hs⟩ = N at *
    generalize m ⟨(x, y + 2), hs⟩ ⟨(x + 2, y + 2), hr⟩ = M at *
    generalize ε ⟨(x, y), hp⟩ ⟨(x + 2, y + 2), hr⟩ = e at *
    generalize (gridX S a₂ a₃ (x + 2, y + 2) : ℂ) = X at *
    generalize (gridD S a₄ a₅ (x, y + 2) : ℂ) = D at *
    generalize (linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) : ℂ) = L at *
    have t3 : (star f * (N * M) * w) * ((x + 2) * (y + 2)) = -(D * X) := by
      linear_combination (star g * M * w * (x + 2)) * t1 + Complex.I * D * t2 -
        (star f * M * N * w * ((x + 2) * (y + 2))) * h3 + X * D * Complex.I_mul_I
    have k' : 4 * (N * M) = 2 * (casR S - ((x : ℂ) - y) / 2 * (((x : ℂ) - y) / 2 - 1)) * e := by
      rw [k, hSc]; unfold casZ; push_cast; ring
    refine mul_left_cancel₀ hBc ?_
    unfold casZ
    push_cast
    linear_combination (-(1 / 32) * star f * w * ((x + 2) * (y + 2))) * k' + 1 / 8 * t3 - 1 / 8 * hreal'

/-- The link of `Q` to `(x + 2, y - 2)`. -/
lemma q_opp {p r : gridSite S a₂ a₃ a₄ a₅} (h1 : r.1.1 = p.1.1 + 2) (h2 : p.1.2 = r.1.2 + 2) :
    star (φ p) * q p r * φ r = ((linkOpp S a₂ a₃ a₄ a₅ r.1 : ℝ) : ℂ) := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨x', y'⟩, hr⟩ := r
  dsimp only at h1 h2
  obtain rfl : y' = y - 2 := by omega
  subst h1
  have hp' := mem_gridSite.1 hp
  have hr' := mem_gridSite.1 hr
  dsimp only at hp' hr'
  have hx : ((x : ℂ) + 2) ≠ 0 := by exact_mod_cast (show x + 2 ≠ 0 by omega)
  have hy : (y : ℂ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hSc : cas S = (casR S : ℂ) := by unfold cas casR; push_cast; ring
  rw [q_apply hq, ite_eq_right (fun h => by have := congrArg (fun z => z.1.1) h; dsimp only at this; omega), zero_add]
  have hs : (x + 2, y) ∈ gridSite S a₂ a₃ a₄ a₅ := by rw [mem_gridSite]; dsimp only; omega
  have k := eps1 s1 ⟨(x, y), hp⟩ ⟨(x + 2, y - 2), hr⟩
  rw [mul_mn hm hn (p := ⟨(x, y), hp⟩) (r := ⟨(x + 2, y - 2), hr⟩) (s := ⟨(x + 2, y), hs⟩) rfl rfl] at k
  have t1 := mt_right hm hn hG (p := ⟨(x, y), hp⟩) (r := ⟨(x + 2, y), hs⟩) rfl rfl
  have t2 := nt_down hm hn hG (p := ⟨(x + 2, y), hs⟩) (r := ⟨(x + 2, y - 2), hr⟩) rfl (by dsimp only; ring)
  have hd' : (x : ℝ) + 2 - y ≤ S := by exact_mod_cast (show x + 2 - y ≤ S by omega)
  have hd2 : -(S : ℝ) ≤ x - y := by exact_mod_cast (show -(S : ℤ) ≤ x - y by omega)
  have hv : (S : ℝ) ≤ x + y := by exact_mod_cast (show (S : ℤ) ≤ x + y by omega)
  have hB : 0 ≤ casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1) := by unfold casR; nlinarith
  have hF := F_pos S (v := ((x : ℝ) + y) / 2 + 1) (by linarith)
  have hreal := opp_real S a₂ a₃ a₄ a₅ x y hB (by omega)
  have hreal' : (gridX S a₂ a₃ (x + 2, y) : ℂ) * gridD S a₄ a₅ (x + 2, y) =
      8 * ((((x : ℂ) + y) / 2 + 1) * (((x : ℂ) + y) / 2 + 1 + 1) - casR S) * linkOpp S a₂ a₃ a₄ a₅ (x + 2, y - 2) := by
    exact_mod_cast hreal
  have hFc : ((((x : ℂ) + y) / 2 + 1) * (((x : ℂ) + y) / 2 + 1 + 1) - casR S) ≠ 0 := by exact_mod_cast hF.ne'
  have h3 := hφ ⟨(x + 2, y), hs⟩
  dsimp only at *
  rw [eq_div_iff hx] at t1
  rw [← neg_div, eq_div_iff hy] at t2
  generalize φ ⟨(x, y), hp⟩ = f at *
  generalize φ ⟨(x + 2, y), hs⟩ = g at *
  generalize φ ⟨(x + 2, y - 2), hr⟩ = w at *
  generalize m ⟨(x, y), hp⟩ ⟨(x + 2, y), hs⟩ = M at *
  generalize n ⟨(x + 2, y), hs⟩ ⟨(x + 2, y - 2), hr⟩ = N at *
  generalize ε ⟨(x, y), hp⟩ ⟨(x + 2, y - 2), hr⟩ = e at *
  generalize (gridX S a₂ a₃ (x + 2, y) : ℂ) = X at *
  generalize (gridD S a₄ a₅ (x + 2, y) : ℂ) = D at *
  generalize (linkOpp S a₂ a₃ a₄ a₅ (x + 2, y - 2) : ℂ) = L at *
  have t3 : (star f * (M * N) * w) * ((x + 2) * y) = X * D := by
    linear_combination (star g * N * w * y) * t1 + Complex.I * X * t2 -
      (star f * M * N * w * ((x + 2) * y)) * h3 - X * D * Complex.I_mul_I
  have k' : 4 * (M * N) = -2 * ((((x : ℂ) + y) / 2 + 1) * (((x : ℂ) + y) / 2 + 1 + 1) - casR S) * e := by
    rw [k, hSc]; unfold casZ; push_cast; ring
  refine mul_left_cancel₀ hFc ?_
  unfold casZ
  push_cast
  linear_combination (-(1 / 32) * star f * w * ((x + 2) * y)) * k' + 1 / 8 * t3 + 1 / 8 * hreal'

end Entries

end ConservedQuantity
