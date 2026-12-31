/-
The moduli of the links: a matrix on the sites that satisfies `LinkRel` joins only neighbours in the
first direction, and its entries have the moduli of the `X`-links of the grid (`link_modulus`). The
commutator in `LinkRel.link` gives a recursion that starts above the last site of a row.
"The Volume Gap at Five-Valent Vertices", Proposition 4.4.
-/
import VolumeGap.SpinSmall

namespace VolumeGap

open Matrix Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The diagonal matrix of `b (b + 1)` on the sites. -/
noncomputable def gK (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ := diagonal fun p => casZ p.1.1
/-- The diagonal matrix of `c (c + 1)` on the sites. -/
noncomputable def gL (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ := diagonal fun p => casZ p.1.2
/-- The diagonal matrix of `K·L` on the sites. -/
noncomputable def gG (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ :=
  diagonal fun p => (cas S - casZ p.1.1 - casZ p.1.2) / 2

lemma casZ_inj {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : casZ x = casZ y) : x = y := by
  have h1 : ((x : ℂ) - y) * ((x : ℂ) + y + 2) = 0 := by
    unfold casZ at h; linear_combination 4 * h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact_mod_cast sub_eq_zero.1 h2
  · have : x + y + 2 = 0 := by exact_mod_cast h2
    omega

variable {m : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ}

lemma site_nonneg (p : gridSite S a₂ a₃ a₄ a₅) : 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 := by
  have := mem_gridSite.1 p.2; omega

/-- The selection rule. -/
lemma link_support (h : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) m) {p q : gridSite S a₂ a₃ a₄ a₅} (hpq : m p q ≠ 0) :
    p.1.2 = q.1.2 ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.1 + 2 ∨ p.1.1 + 2 = q.1.1) := by
  have hp := site_nonneg p
  have hq := site_nonneg q
  constructor
  · have := congrFun (congrFun h.comm p) q
    rw [gL, diagonal_mul, mul_diagonal, mul_comm] at this
    exact casZ_inj hp.2 hq.2 (mul_left_cancel₀ hpq this)
  · by_cases hne : p = q
    · exact Or.inl (by rw [hne])
    have := congrFun (congrFun h.double p) q
    simp only [gK, gG, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_mul,
      mul_diagonal, diagonal_apply_ne _ hne, smul_eq_mul, mul_zero, sub_zero] at this
    have h1 : ((((p.1.1 : ℂ) - q.1.1) ^ 2 - 4) * (((p.1.1 : ℂ) + q.1.1 + 2) ^ 2 - 4)) * m p q = 0 := by
      unfold casZ at this; linear_combination 16 * this
    have h2 := (mul_eq_zero.1 h1).resolve_right hpq
    have h3 : ((p.1.1 - q.1.1) ^ 2 - 4) * ((p.1.1 + q.1.1 + 2) ^ 2 - 4) = 0 := by exact_mod_cast h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · have : (p.1.1 - q.1.1 - 2) * (p.1.1 - q.1.1 + 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 this with h5 | h5 <;> omega
    · have : (p.1.1 + q.1.1) * (p.1.1 + q.1.1 + 4) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 this with h5 | h5 <;> omega

/-- The matrix extended by zero to the lattice. -/
noncomputable def ext0 (m : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ)
    (P Q : ℤ × ℤ) : ℂ :=
  if h : P ∈ gridSite S a₂ a₃ a₄ a₅ ∧ Q ∈ gridSite S a₂ a₃ a₄ a₅ then m ⟨P, h.1⟩ ⟨Q, h.2⟩ else 0

lemma ext0_coe (p q : gridSite S a₂ a₃ a₄ a₅) : ext0 m p.1 q.1 = m p q := by
  rw [ext0, dite_eq_left ⟨p.2, q.2⟩]

lemma ext0_right {P Q : ℤ × ℤ} (h : Q ∉ gridSite S a₂ a₃ a₄ a₅) : ext0 m P Q = 0 :=
  dite_eq_right fun h' => h h'.2

lemma ext0_left {P Q : ℤ × ℤ} (h : P ∉ gridSite S a₂ a₃ a₄ a₅) : ext0 m P Q = 0 :=
  dite_eq_right fun h' => h h'.1

lemma sum_three {F : ℤ × ℤ → ℂ} {x y : ℤ} (h1 : ∀ Q ∉ gridSite S a₂ a₃ a₄ a₅, F Q = 0)
    (h2 : ∀ Q ∈ gridSite S a₂ a₃ a₄ a₅, F Q ≠ 0 → Q = (x - 2, y) ∨ Q = (x, y) ∨ Q = (x + 2, y)) :
    ∑ q : gridSite S a₂ a₃ a₄ a₅, F q.1 = F (x - 2, y) + F (x, y) + F (x + 2, y) := by
  rw [Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) F]
  have e : ∑ Q ∈ ({(x - 2, y), (x, y), (x + 2, y)} : Finset (ℤ × ℤ)), F Q =
      F (x - 2, y) + F (x, y) + F (x + 2, y) := by
    rw [sum_insert (by simp; omega), sum_insert (by simp), sum_singleton, add_assoc]
  rw [← e]
  have hT : ∀ Q, F Q ≠ 0 → Q ∈ gridSite S a₂ a₃ a₄ a₅ ∧
      Q ∈ ({(x - 2, y), (x, y), (x + 2, y)} : Finset (ℤ × ℤ)) := by
    intro Q hQ
    have : Q ∈ gridSite S a₂ a₃ a₄ a₅ := by
      by_contra h; exact hQ (h1 Q h)
    exact ⟨this, by simpa using h2 Q this hQ⟩
  rw [← sum_filter_ne_zero, ← sum_filter_ne_zero (s := {(x - 2, y), (x, y), (x + 2, y)})]
  refine sum_congr ?_ fun _ _ => rfl
  ext Q
  simp only [mem_filter]
  exact ⟨fun h => ⟨(hT Q h.2).2, h.2⟩, fun h => ⟨(hT Q h.2).1, h.2⟩⟩

/-- The square of the modulus of the entry between `(x - 2, y)` and `(x, y)`. -/
noncomputable def lw (m : Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℂ) (x y : ℤ) : ℝ :=
  Complex.normSq (ext0 m (x - 2, y) (x, y))

lemma ext0_mul_symm (hm : m.IsHermitian) (P Q : ℤ × ℤ) :
    ext0 m P Q * ext0 m Q P = (Complex.normSq (ext0 m P Q) : ℂ) ∧
      Complex.normSq (ext0 m Q P) = Complex.normSq (ext0 m P Q) := by
  have : ext0 m Q P = star (ext0 m P Q) := by
    unfold ext0
    by_cases h : P ∈ gridSite S a₂ a₃ a₄ a₅ ∧ Q ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [dite_eq_left h, dite_eq_left h.symm, hm.apply]
    · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm, star_zero]
  rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_conj]
  exact ⟨rfl, rfl⟩

/-- The value of `(j/2)(j/2 + 1)` as a real number. -/
noncomputable def rcas (x : ℝ) : ℝ := x / 2 * (x / 2 + 1)

/-- The recursion of the links along a row. -/
lemma link_recursion (h : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) m) {x y : ℤ} (hp : (x, y) ∈ gridSite S a₂ a₃ a₄ a₅) (hx : 0 < x)
    {δ τ g μ : ℝ} (hδ : δ = rcas a₂ - rcas a₃) (hτ : τ = rcas a₂ + rcas a₃)
    (hg : g = (rcas S - rcas x - rcas y) / 2) (hμ : μ = δ * g / rcas x) :
    (2 * (x : ℝ) + 6) * lw m (x + 2) y - (2 * x - 2) * lw m x y =
      -2 * μ ^ 2 - 2 * δ * μ + 2 * g ^ 2 - 2 * g * rcas x + 4 * τ * g - 4 * rcas y * rcas x
        + 4 * τ * rcas y := by
  set p : gridSite S a₂ a₃ a₄ a₅ := ⟨(x, y), hp⟩ with hpdef
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hκ : rcas x ≠ 0 := by unfold rcas; positivity
  have cK : casZ x = (rcas x : ℂ) := by unfold casZ rcas; push_cast; ring
  have cL : casZ y = (rcas y : ℂ) := by unfold casZ rcas; push_cast; ring
  have cS : ∀ n : ℕ, cas n = (rcas n : ℂ) := by intro n; unfold cas rcas; push_cast; ring
  have hgp : (cas S - casZ x - casZ y) / 2 = (g : ℂ) := by rw [cS, cK, cL, hg]; push_cast; ring
  have hκ' : (rcas x : ℂ) ≠ 0 := by exact_mod_cast hκ
  -- the diagonal entry
  have hd : m p p = (μ : ℂ) := by
    have := congrFun (congrFun h.double p) p
    simp only [gK, gG, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_mul,
      mul_diagonal, diagonal_apply_eq, smul_eq_mul, hpdef] at this
    rw [hgp, cK, cS, cS] at this
    rw [hμ, hδ]
    push_cast
    rw [eq_div_iff hκ']
    linear_combination (-1 / 4 : ℂ) * this
  have hsupp : ∀ Q ∈ gridSite S a₂ a₃ a₄ a₅, ext0 m (x, y) Q ≠ 0 →
      Q = (x - 2, y) ∨ Q = (x, y) ∨ Q = (x + 2, y) := by
    intro Q hQ hne
    have h1 := link_support h (p := p) (q := ⟨Q, hQ⟩) (by
      intro h0; exact hne ((ext0_coe p ⟨Q, hQ⟩).trans h0))
    obtain ⟨Q1, Q2⟩ := Q
    simp only [hpdef] at h1
    simp only [Prod.mk.injEq]
    omega
  -- sums over the row
  have hsum : ∀ c : ℤ → ℂ, ∑ q : gridSite S a₂ a₃ a₄ a₅, c q.1.1 * (m p q * m q p) =
      c (x - 2) * lw m x y + c x * (μ : ℂ) ^ 2 + c (x + 2) * lw m (x + 2) y := by
    intro c
    have h1 := sum_three (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) (x := x) (y := y)
      (F := fun Q => c Q.1 * (ext0 m (x, y) Q * ext0 m Q (x, y)))
      (fun Q hQ => by rw [ext0_right hQ, zero_mul, mul_zero])
      (fun Q hQ hne => hsupp Q hQ fun h0 => hne (by rw [h0, zero_mul, mul_zero]))
    refine (sum_congr rfl fun q _ => ?_).trans (h1.trans ?_)
    · exact congrArg₂ (fun u v => c q.1.1 * (u * v)) (ext0_coe p q).symm (ext0_coe q p).symm
    · dsimp only
      rw [(ext0_mul_symm h.herm (x, y) (x - 2, y)).1, (ext0_mul_symm h.herm (x, y) (x + 2, y)).1,
        ← (ext0_mul_symm h.herm (x, y) (x - 2, y)).2,
        show ext0 m (x, y) (x, y) = (μ : ℂ) by rw [← hd]; exact ext0_coe p p, lw, lw,
        add_sub_cancel_right]
      ring
  have hL := congrFun (congrFun h.link p) p
  have e1 : (m * m) p p = lw m x y + (μ : ℂ) ^ 2 + lw m (x + 2) y := by
    have := hsum fun _ => 1
    simp only [one_mul] at this
    rw [mul_apply, this]
  have e2 : (m * (gK S a₂ a₃ a₄ a₅ * m - m * gK S a₂ a₃ a₄ a₅) -
      (gK S a₂ a₃ a₄ a₅ * m - m * gK S a₂ a₃ a₄ a₅) * m) p p =
      2 * ((x : ℂ) + 2) * lw m (x + 2) y - 2 * x * lw m x y := by
    have := hsum fun z => 2 * (casZ z - casZ x)
    rw [Matrix.sub_apply, mul_apply, mul_apply, ← sum_sub_distrib]
    refine (sum_congr rfl fun q _ => ?_).trans (this.trans ?_)
    · simp only [gK, Matrix.sub_apply, diagonal_mul, mul_diagonal, hpdef]; ring
    · unfold casZ; push_cast; ring
  rw [e2] at hL
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, e1,
    hd, gK, gL, gG, diagonal_mul_diagonal, diagonal_apply_eq] at hL
  simp only [hpdef] at hL
  rw [hgp, cK, cL, cS, cS] at hL
  have hR : 2 * ((x : ℝ) + 2) * lw m (x + 2) y - 2 * x * lw m x y =
      -(2 * (lw m x y + μ ^ 2 + lw m (x + 2) y)) - 2 * (rcas a₂ - rcas a₃) * μ + 2 * (g * g)
        - 2 * (g * rcas x) + 4 * (rcas a₂ + rcas a₃) * g - 4 * (rcas y * rcas x)
        + 4 * (rcas a₂ + rcas a₃) * rcas y := by
    exact_mod_cast hL
  rw [hδ, hτ]
  rw [hδ] at hμ
  linear_combination hR

/-- The closed form of the squared entry. -/
noncomputable def lf (S a₂ a₃ : ℕ) (x y : ℤ) : ℝ :=
  pairLinkSq a₂ a₃ (x / 2) * (gridF (S / 2) (((x : ℝ) - y) / 2 - 1 / 2) *
    gridG (S / 2) (((x : ℝ) + y) / 2)) / (x : ℝ) ^ 2

lemma lf_recursion {x y : ℤ} (hx : 1 < x) {δ τ g μ : ℝ} (hδ : δ = rcas a₂ - rcas a₃)
    (hτ : τ = rcas a₂ + rcas a₃) (hg : g = (rcas S - rcas x - rcas y) / 2) (hμ : μ = δ * g / rcas x) :
    (2 * (x : ℝ) + 6) * lf S a₂ a₃ (x + 2) y - (2 * x - 2) * lf S a₂ a₃ x y =
      -2 * μ ^ 2 - 2 * δ * μ + 2 * g ^ 2 - 2 * g * rcas x + 4 * τ * g - 4 * rcas y * rcas x
        + 4 * τ * rcas y := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have h0 : (x : ℝ) ≠ 0 := by positivity
  have h1 : (x : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (x : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (x : ℝ) + 2 ≠ 0 := by positivity
  have h4 : (x : ℝ) + 3 ≠ 0 := by positivity
  have k1 : 4 * ((x : ℝ) / 2) ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  have k2 : 4 * (((x : ℝ) + 2) / 2) ^ 2 - 1 = (x + 1) * (x + 3) := by ring
  rw [hμ, hg, hδ, hτ]
  unfold lf pairLinkSq gridF gridG rcas
  push_cast
  rw [k1, k2]
  have k3 : (x : ℝ) / 2 + 1 = (x + 2) / 2 := by ring
  rw [k3]
  field_simp
  ring

/-- **The moduli of the links.** -/
theorem lw_eq_lf (h : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) m) (N : ℕ) : ∀ x y : ℤ, 0 < x → (a₂ : ℤ) + a₃ + 2 < x + N →
      ((x, y) ∈ gridSite S a₂ a₃ a₄ a₅ ∨ (x - 2, y) ∈ gridSite S a₂ a₃ a₄ a₅) →
      lw m x y = lf S a₂ a₃ x y := by
  induction N with
  | zero =>
    intro x y hx hN hm
    rw [mem_gridSite, mem_gridSite] at hm
    dsimp only at hm
    omega
  | succ N ih =>
    intro x y hx hN hm
    by_cases h1 : (x, y) ∈ gridSite S a₂ a₃ a₄ a₅ ∧ (x - 2, y) ∈ gridSite S a₂ a₃ a₄ a₅
    · have hx1 : 1 < x := by
        have := (mem_gridSite.1 h1.1); have := (mem_gridSite.1 h1.2)
        dsimp only at *; omega
      have h2 := ih (x + 2) y (by omega) (by push_cast at hN; omega)
        (Or.inr (by rw [add_sub_cancel_right]; exact h1.1))
      have r1 := link_recursion h h1.1 hx rfl rfl rfl rfl
      have r2 := lf_recursion (S := S) (a₂ := a₂) (a₃ := a₃) (y := y) hx1 rfl rfl rfl rfl
      rw [← r2, h2] at r1
      have hx' : (1 : ℝ) < x := by exact_mod_cast hx1
      have : (2 * (x : ℝ) - 2) * lw m x y = (2 * x - 2) * lf S a₂ a₃ x y := by linarith
      exact mul_left_cancel₀ (by linarith) this
    · have h2 : lw m x y = 0 := by
        rw [lw, ext0, dite_eq_right fun h' => h1 h'.symm, map_zero]
      have h3 : gridX S a₂ a₃ (x, y) = 0 := by
        refine gridX_eq_zero_of_mem_xor (a₄ := a₄) (a₅ := a₅) fun h' => ?_
        dsimp only at h'
        tauto
      rw [h2, lf]
      unfold gridX at h3
      dsimp only at h3
      have hf : 0 ≤ pairLinkSq a₂ a₃ (x / 2) ∧ 0 ≤ gridF (S / 2) (((x : ℝ) - y) / 2 - 1 / 2) ∧
          0 ≤ gridG (S / 2) (((x : ℝ) + y) / 2) := by
        rw [mem_gridSite, mem_gridSite] at hm
        dsimp only at hm
        exact gridX_factors_nonneg (p := (x, y)) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [(Real.sqrt_eq_zero hf.1).1 h4]; simp
      · rw [(Real.sqrt_eq_zero (mul_nonneg hf.2.1 hf.2.2)).1 h4]; simp

/-- The entry of `m` between two neighbours, times the label, has the modulus of the `X`-link. -/
theorem link_modulus (h : LinkRel (cas a₂) (cas a₃) (gK S a₂ a₃ a₄ a₅) (gL S a₂ a₃ a₄ a₅)
    (gG S a₂ a₃ a₄ a₅) m) {p q : gridSite S a₂ a₃ a₄ a₅} (h1 : q.1.1 = p.1.1 + 2)
    (h2 : q.1.2 = p.1.2) : ‖(q.1.1 : ℂ) * m p q‖ = gridX S a₂ a₃ q.1 := by
  obtain ⟨⟨x, y⟩, hq⟩ := q
  obtain ⟨⟨x', y'⟩, hp⟩ := p
  dsimp only at h1 h2
  obtain rfl : x' = x - 2 := by omega
  subst h2
  have hx : 0 < x := by
    have := mem_gridSite.1 hp; have := mem_gridSite.1 hq; dsimp only at *; omega
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h3 := lw_eq_lf h (a₂ + a₃ + 3) x y hx (by push_cast; omega) (Or.inl hq)
  have h4 : lw m x y = ‖m ⟨(x - 2, y), hp⟩ ⟨(x, y), hq⟩‖ ^ 2 := by
    rw [lw, Complex.normSq_eq_norm_sq]
    exact congrArg (fun u : ℂ => ‖u‖ ^ 2) (ext0_coe ⟨(x - 2, y), hp⟩ ⟨(x, y), hq⟩)
  have hf := gridX_factors_nonneg (S := S) (a₂ := a₂) (a₃ := a₃) (p := (x, y)) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega) (by
    have := mem_gridSite.1 hq; dsimp only at *; omega)
  dsimp only at hf ⊢
  refine (sq_eq_sq₀ (norm_nonneg _) (gridX_nonneg _ _ _ _)).1 ?_
  rw [norm_mul, mul_pow, ← h4, h3, lf, gridX, mul_pow, Real.sq_sqrt hf.1,
    Real.sq_sqrt (mul_nonneg hf.2.1 hf.2.2), Complex.norm_intCast, sq_abs]
  field_simp

end VolumeGap
