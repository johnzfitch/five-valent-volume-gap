/-
"The Volume Gap at Five-Valent Vertices", Lemma 6.4, Theorem 6.5, the last sentence of Theorem 6.1(e) and the
middle bound of Corollary 6.8, with the paper's constant `μ`.

`HeronStark.lean` has these bounds with `μ` replaced by its lower bound `(2s + 2) Φ_s`. Here `heronMu` is the
paper's `μ = min ϑ² · min ϑ²`, one minimum for each colour of the region, and the gap is `2 √μ λ(W₀)`.
-/
import VolumeGap.StarkWindowsLadder
import VolumeGap.Permute

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The constant `μ` -/

/-- The minimum of `ϑ²` over the sites of the colour `κ`. -/
noncomputable def heronMin (φ ω : ℤ → ℝ) (S a₂ a₃ a₄ a₅ : ℕ) (κ : Bool) : ℝ :=
  ⨅ p : {p : gridSite S a₂ a₃ a₄ a₅ // gridColour S p = κ}, heronSq φ ω p.1

/-- `μ = min_{one colour} ϑ² · min_{other colour} ϑ²` of Lemma 6.4. If the region has sites of both colours,
then it does not depend on the choice of the factors `φ`, `ω` (`heronMu_unique`). -/
noncomputable def heronMu (φ ω : ℤ → ℝ) (S a₂ a₃ a₄ a₅ : ℕ) : ℝ :=
  heronMin φ ω S a₂ a₃ a₄ a₅ true * heronMin φ ω S a₂ a₃ a₄ a₅ false

/-- The region has sites of both colours. Otherwise it has no link and the operator is zero. -/
def BothColours (S a₂ a₃ a₄ a₅ : ℕ) : Prop :=
  ∀ κ : Bool, ∃ p ∈ gridSite S a₂ a₃ a₄ a₅, gridColour S p = κ

variable {S a₂ a₃ a₄ a₅ : ℕ} {φ ω : ℤ → ℝ}

lemma heronMin_le {κ : Bool} (p : gridSite S a₂ a₃ a₄ a₅) (hp : gridColour S p = κ) :
    heronMin φ ω S a₂ a₃ a₄ a₅ κ ≤ heronSq φ ω p :=
  ciInf_le (Set.finite_range fun p : {p : gridSite S a₂ a₃ a₄ a₅ // gridColour S p = κ} =>
    heronSq φ ω p.1).bddBelow ⟨p, hp⟩

/-- The minimum is attained. -/
lemma exists_heronMin {κ : Bool} (h : ∃ p ∈ gridSite S a₂ a₃ a₄ a₅, gridColour S p = κ) :
    ∃ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p = κ ∧ heronSq φ ω p = heronMin φ ω S a₂ a₃ a₄ a₅ κ := by
  obtain ⟨p₀, hp₀, hc₀⟩ := h
  have : Nonempty {p : gridSite S a₂ a₃ a₄ a₅ // gridColour S p = κ} := ⟨⟨⟨p₀, hp₀⟩, hc₀⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite
    (f := fun p : {p : gridSite S a₂ a₃ a₄ a₅ // gridColour S p = κ} => heronSq φ ω p.1)
  exact ⟨p.1, p.2, hp⟩

/-- Without sites of one colour the operator is zero. -/
lemma gridMatrix_eq_zero_of_not_both (h : ¬BothColours S a₂ a₃ a₄ a₅) (α β : ℝ) :
    gridMatrix α β S a₂ a₃ a₄ a₅ = 0 := by
  unfold BothColours at h
  push Not at h
  obtain ⟨κ, h⟩ := h
  ext p q
  refine gridMatrix_eq_zero_of_colour p q ?_
  have hp := h p p.2
  have hq := h q q.2
  revert hp hq
  cases gridColour S p <;> cases gridColour S q <;> cases κ <;> decide

/-! ### The free constants cancel -/

/-- If two positive sequences have the same products of neighbours, then they have the same products of any two
terms at an odd distance. -/
lemma mul_eq_of_neighbours {f f' : ℕ → ℝ} {N : ℕ} (hf : ∀ n ≤ N, 0 < f n)
    (hm : ∀ n < N, f n * f (n + 1) = f' n * f' (n + 1)) :
    ∀ m n, n + 2 * m + 1 ≤ N → f n * f (n + 2 * m + 1) = f' n * f' (n + 2 * m + 1) := by
  intro m n
  induction m with
  | zero => exact fun h => hm n h
  | succ m ih =>
    intro h
    have e1 := ih (by omega)
    have e2 := hm (n + 2 * m + 1) (by omega)
    have e3 := hm (n + 2 * m + 1 + 1) (by omega)
    have hpos := mul_pos (hf (n + 2 * m + 1) (by omega)) (hf (n + 2 * m + 1 + 1) (by omega))
    rw [show n + 2 * (m + 1) + 1 = n + 2 * m + 1 + 1 + 1 by ring]
    refine mul_right_cancel₀ hpos.ne' ?_
    calc _ = (f n * f (n + 2 * m + 1)) * (f (n + 2 * m + 1 + 1) * f (n + 2 * m + 1 + 1 + 1)) := by ring
      _ = (f' n * f' (n + 2 * m + 1 + 1 + 1)) * (f' (n + 2 * m + 1) * f' (n + 2 * m + 1 + 1)) := by
        rw [e1, e3]; ring
      _ = _ := by rw [← e2]

lemma mul_eq_of_odd {f f' : ℕ → ℝ} {N : ℕ} (hf : ∀ n ≤ N, 0 < f n)
    (hm : ∀ n < N, f n * f (n + 1) = f' n * f' (n + 1)) {n k : ℕ} (hn : n ≤ N) (hk : k ≤ N)
    (h : n % 2 ≠ k % 2) : f n * f k = f' n * f' k := by
  rcases lt_or_ge n k with hlt | hle
  · have := mul_eq_of_neighbours hf hm ((k - n - 1) / 2) n (by omega)
    rwa [show n + 2 * ((k - n - 1) / 2) + 1 = k by omega] at this
  · have := mul_eq_of_neighbours hf hm ((n - k - 1) / 2) k (by omega)
    rw [show k + 2 * ((n - k - 1) / 2) + 1 = n by omega] at this
    rw [mul_comm, this, mul_comm]

/-- `ϑ² ϑ'²` for two sites of different colours does not depend on the choice of the factors. -/
lemma heronSq_mul_unique {φ' ω' : ℤ → ℝ} (h : HeronFactors S φ ω) (h' : HeronFactors S φ' ω') {p q : ℤ × ℤ}
    (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅)
    (hpq : gridColour S p ≠ gridColour S q) :
    heronSq φ ω p * heronSq φ ω q = heronSq φ' ω' p * heronSq φ' ω' q := by
  obtain ⟨p1, p2, p3, p4⟩ := site_bounds hp
  obtain ⟨q1, q2, q3, q4⟩ := site_bounds hq
  have mp := mem_gridSite.1 hp
  have mq := mem_gridSite.1 hq
  have hcol : (p.1 + p.2 - S) / 2 % 2 ≠ (q.1 + q.2 - S) / 2 % 2 := fun e => hpq (by
    simp only [gridColour, e])
  have e1 := mul_eq_of_odd (N := S) (f := fun n => φ (-(S : ℤ) + 2 * n)) (f' := fun n => φ' (-(S : ℤ) + 2 * n))
    (fun n hn => h.phi_pos _ (by omega) (by omega)) (fun n hn => by
      have e := h.phi_mul (-(S : ℤ) + 2 * n) (by omega) (by omega)
      have e' := h'.phi_mul (-(S : ℤ) + 2 * n) (by omega) (by omega)
      rw [show -(S : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = -(S : ℤ) + 2 * n + 2 by push_cast; ring, e, e'])
    (n := ((p.1 - p.2 + S) / 2).toNat) (k := ((q.1 - q.2 + S) / 2).toNat) (by omega) (by omega) (by omega)
  rw [show -(S : ℤ) + 2 * (((p.1 - p.2 + S) / 2).toNat : ℤ) = p.1 - p.2 by omega,
    show -(S : ℤ) + 2 * (((q.1 - q.2 + S) / 2).toNat : ℤ) = q.1 - q.2 by omega] at e1
  have e2 := mul_eq_of_odd (N := ((p.1 + p.2 - S) / 2).toNat + ((q.1 + q.2 - S) / 2).toNat)
    (f := fun n => ω ((S : ℤ) + 2 * n)) (f' := fun n => ω' ((S : ℤ) + 2 * n))
    (fun n _ => h.omega_pos _ (by omega)) (fun n _ => by
      have e := h.omega_mul ((S : ℤ) + 2 * n + 2) (by omega)
      have e' := h'.omega_mul ((S : ℤ) + 2 * n + 2) (by omega)
      rw [show (S : ℤ) + 2 * n + 2 - 2 = (S : ℤ) + 2 * n by ring] at e e'
      rw [show (S : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = (S : ℤ) + 2 * n + 2 by push_cast; ring, e, e'])
    (n := ((p.1 + p.2 - S) / 2).toNat) (k := ((q.1 + q.2 - S) / 2).toNat) (by omega) (by omega) (by omega)
  rw [show (S : ℤ) + 2 * (((p.1 + p.2 - S) / 2).toNat : ℤ) = p.1 + p.2 by omega,
    show (S : ℤ) + 2 * (((q.1 + q.2 - S) / 2).toNat : ℤ) = q.1 + q.2 by omega] at e2
  unfold heronSq
  calc _ = (φ (p.1 - p.2) * φ (q.1 - q.2)) * (ω (p.1 + p.2) * ω (q.1 + q.2)) := by ring
    _ = _ := by rw [e1, e2]; ring

/-- `μ` does not depend on the choice of the factors: "the free constants of `φ` and `ω` cancel in `μ`". -/
theorem heronMu_unique {φ' ω' : ℤ → ℝ} (h : HeronFactors S φ ω) (h' : HeronFactors S φ' ω')
    (hb : BothColours S a₂ a₃ a₄ a₅) : heronMu φ ω S a₂ a₃ a₄ a₅ = heronMu φ' ω' S a₂ a₃ a₄ a₅ := by
  have key : ∀ {φ ω φ' ω' : ℤ → ℝ}, HeronFactors S φ ω → HeronFactors S φ' ω' →
      heronMu φ ω S a₂ a₃ a₄ a₅ ≤ heronMu φ' ω' S a₂ a₃ a₄ a₅ := by
    intro φ ω φ' ω' h h'
    obtain ⟨p, hp, ep⟩ := exists_heronMin (φ := φ') (ω := ω') (hb true)
    obtain ⟨q, hq, eq⟩ := exists_heronMin (φ := φ') (ω := ω') (hb false)
    obtain ⟨r, hr, er⟩ := exists_heronMin (φ := φ) (ω := ω) (hb false)
    rw [heronMu, heronMu, ← ep, ← eq, ← heronSq_mul_unique h h' p.2 q.2 (by rw [hp, hq]; decide)]
    refine mul_le_mul (heronMin_le p hp) (heronMin_le q hq) ?_ (heronSq_pos h p.2).le
    rw [← er]
    exact (heronSq_pos h r.2).le
  exact le_antisymm (key h h') (key h' h)

/-! ### Lemma 6.4 -/

/-- **Lemma 6.4**, the bounds of `μ`: `μ ≥ (2s + 2) Φ_s ≥ 8 s (s + 1) / π`. -/
theorem heronMu_lower (h : HeronFactors S φ ω) (hb : BothColours S a₂ a₃ a₄ a₅) :
    ((S : ℝ) + 2) * heronPhi S ≤ heronMu φ ω S a₂ a₃ a₄ a₅ ∧
      8 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi ≤ ((S : ℝ) + 2) * heronPhi S := by
  refine ⟨?_, heronPhi_lower S⟩
  obtain ⟨p, hp, ep⟩ := exists_heronMin (φ := φ) (ω := ω) (hb true)
  obtain ⟨q, hq, eq⟩ := exists_heronMin (φ := φ) (ω := ω) (hb false)
  rw [heronMu, ← ep, ← eq]
  exact heron_mu h p.2 q.2 (by rw [hp, hq]; decide)

/-- **Lemma 6.4**, conclusion for any lower bound `g` of the nonzero eigenvalue moduli of `W₀`:
`q ≥ 2 √μ g`. -/
theorem gap_of_starkGrid_mu (h : HeronFactors S φ ω) {g : ℝ} (hg : GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) g) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (2 * √(heronMu φ ω S a₂ a₃ a₄ a₅) * g) := by
  by_cases hb : BothColours S a₂ a₃ a₄ a₅
  swap
  · exact gapAtLeast_of_eq_zero (fun p q => by rw [gridMatrix_eq_zero_of_not_both hb]; rfl) _
  have hpos : ∀ κ, 0 < heronMin φ ω S a₂ a₃ a₄ a₅ κ := fun κ => by
    obtain ⟨p, -, ep⟩ := exists_heronMin (φ := φ) (ω := ω) (hb κ)
    rw [← ep]; exact heronSq_pos h p.2
  have hs := (GapAtLeast.scale starkGrid_isHermitian (col := fun p => gridColour S p)
    starkGrid_eq_zero_of_colour (θ := fun p => √(heronSq φ ω p)) (hpos true) (hpos false)
    (fun i hi => by rw [Real.sq_sqrt (heronSq_pos h i.2).le]; exact heronMin_le i hi)
    (fun i hi => by rw [Real.sq_sqrt (heronSq_pos h i.2).le]; exact heronMin_le i hi) hg).smul 2
  have e : (2 : ℝ) • (diagonal (fun p : gridSite S a₂ a₃ a₄ a₅ => √(heronSq φ ω p)) *
      starkGrid S a₂ a₃ a₄ a₅ * diagonal fun p : gridSite S a₂ a₃ a₄ a₅ => √(heronSq φ ω p)) =
      gridMatrix 2 2 S a₂ a₃ a₄ a₅ := by
    ext i j
    rw [Matrix.smul_apply, scale_apply, gridMatrix_eq_scale h, abs_two, smul_eq_mul]
  rwa [e, abs_two, ← mul_assoc] at hs

/-- **Lemma 6.4**, conclusion as in the paper: `q ≥ 2 √μ λ(W₀)`, where `λ(W₀)` is the smallest nonzero modulus of
an eigenvalue of `W₀`, that is the smallest nonzero singular value of its bipartite block. -/
theorem gap_two_sqrt_mu (h : HeronFactors S φ ω) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅)
      (2 * √(heronMu φ ω S a₂ a₃ a₄ a₅) * qmin (starkGrid S a₂ a₃ a₄ a₅)) :=
  gap_of_starkGrid_mu h fun _ hμ h0 => qmin_le_abs hμ h0

/-! ### Theorem 6.5 -/

/-- `4 √(2 s (s + 1) / π) ≤ 2 √μ`. -/
lemma four_sqrt_le_two_sqrt_mu (h : HeronFactors S φ ω) (hb : BothColours S a₂ a₃ a₄ a₅) :
    4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) ≤ 2 * √(heronMu φ ω S a₂ a₃ a₄ a₅) := by
  have hl := heronMu_lower h hb
  rw [show (4 : ℝ) = 2 * √4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num, mul_assoc,
    ← Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
  refine le_trans (le_of_eq ?_) (hl.2.trans hl.1)
  ring

/-- **Theorem 6.5 (closed regions)**, with the paper's constant. If a colour class is closed, and the pair
dimensions `N₁ = min(a₂, a₃) + 1`, `N₂ = min(a₄, a₅) + 1` have an odd sum or one of the pairs contains a spin
`1/2`, then the nonzero eigenvalues of `W₀` have modulus at least `1`, those of `8T` have modulus at least
`2 √μ`, and `2 √μ ≥ 4 √(2 s (s + 1) / π)` (if the region has sites of both colours; otherwise `8T = 0`). -/
theorem closed_region_mu (h : HeronFactors S φ ω) {κ : Bool} (hκ : ColourClosed S a₂ a₃ a₄ a₅ κ)
    (hN : (min a₂ a₃ + min a₄ a₅) % 2 = 1 ∨ min a₂ a₃ = 1 ∨ min a₄ a₅ = 1) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) 1 ∧
      GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (2 * √(heronMu φ ω S a₂ a₃ a₄ a₅)) ∧
      (BothColours S a₂ a₃ a₄ a₅ →
        4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) ≤ 2 * √(heronMu φ ω S a₂ a₃ a₄ a₅)) := by
  have h1 := (closed_region hκ hN).1
  refine ⟨h1, ?_, four_sqrt_le_two_sqrt_mu h⟩
  have := gap_of_starkGrid_mu h h1
  rwa [mul_one] at this

/-! ### Theorem 6.1(e) -/

/-- The hypothesis of Theorem 6.1(e) for the pairing `(23|45)`. -/
def ClosedCase (S a₂ a₃ a₄ a₅ : ℕ) : Prop :=
  (∃ κ, ColourClosed S a₂ a₃ a₄ a₅ κ) ∧
    ((min a₂ a₃ + min a₄ a₅) % 2 = 1 ∨ min a₂ a₃ = 1 ∨ min a₄ a₅ = 1)

/-- **Theorem 6.1(e)**, the bound: if the hypothesis holds for some pairing `π` of the legs `2` to `5`, then the
nonzero eigenvalues of `8T` (legs in the given order) have modulus at least `2 √μ`, `μ` the constant of the
region of that pairing. -/
theorem tone_closed (h : HeronFactors S φ ω) (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (hc : ClosedCase S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
        (2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) ∧
      (BothColours S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)) →
        4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) ≤
          2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) := by
  obtain ⟨⟨κ, hκ⟩, hN⟩ := hc
  obtain ⟨-, h2, h3⟩ := closed_region_mu h hκ hN
  exact ⟨(gap_perm S a π _).1 h2, h3⟩

lemma sum_perm_four (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) :
    a (π 0) + a (π 1) + a (π 2) + a (π 3) = a 0 + a 1 + a 2 + a 3 := by
  rw [← Fin.sum_univ_four, ← Fin.sum_univ_four (f := fun j => a (π j))]
  exact Equiv.sum_comp π a

/-- **Theorem 6.1(e)**, the last sentence: for integral `j₁` some pairing satisfies the hypothesis, except exactly
when the legs `2` to `5` are all integers or all half-integers at least `3/2`. The sum of the spins is integral;
otherwise the invariant space is zero. -/
theorem closedCase_iff (hE : Even S) {a : Fin 4 → ℕ} (hs : Even (a 0 + a 1 + a 2 + a 3)) :
    (∃ π : Equiv.Perm (Fin 4), ClosedCase S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) ↔
      ¬((∀ i, Even (a i)) ∨ ∀ i, Odd (a i) ∧ 3 ≤ a i) := by
  rw [Nat.even_iff] at hs
  constructor
  · rintro ⟨π, -, hN⟩ (h | h)
    · have h0 := Nat.even_iff.1 (h (π 0))
      have h1 := Nat.even_iff.1 (h (π 1))
      have h2 := Nat.even_iff.1 (h (π 2))
      have h3 := Nat.even_iff.1 (h (π 3))
      omega
    · have h0 := h (π 0)
      have h1 := h (π 1)
      have h2 := h (π 2)
      have h3 := h (π 3)
      simp only [Nat.odd_iff] at h0 h1 h2 h3
      omega
  · intro h
    push Not at h
    obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := h
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at hi
    have hex : ∀ i k : Fin 4, i ≠ k → ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = k := by decide
    -- a second leg with a half-integral spin
    by_cases hall : ∀ j, a j % 2 = 1
    · -- all legs are half-integral, and `k` is a spin `1/2`
      have hk1 : a k = 1 := by
        have := hk (Nat.odd_iff.2 (hall k)); have := hall k; omega
      obtain ⟨l, hl⟩ : ∃ l : Fin 4, k ≠ l := by clear hk hk1; revert k; decide
      obtain ⟨π, h0, -⟩ := hex k l hl
      have b0 := hall (π 0)
      have b1 := hall (π 1)
      have b2 := hall (π 2)
      have b3 := hall (π 3)
      refine ⟨π, ⟨false, even_closed hE (Or.inl ⟨by omega, by omega⟩)⟩, Or.inr (Or.inl ?_)⟩
      rw [h0, hk1] at b0 ⊢
      omega
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      obtain ⟨j, hij, hj⟩ : ∃ j, i ≠ j ∧ a j % 2 = 1 := by
        by_contra hcon
        push Not at hcon
        have h0 := hcon 0
        have h1 := hcon 1
        have h2 := hcon 2
        have h3 := hcon 3
        fin_cases i <;> simp at hi h0 h1 h2 h3 <;> omega
      obtain ⟨π, h0, h1⟩ := hex i j hij
      have hsum := sum_perm_four a π
      have e0 : a (π 0) % 2 = 1 := by rw [h0]; exact hi
      have e1 : a (π 1) % 2 = 1 := by rw [h1]; exact hj
      have em : a (π 2) % 2 = 0 ∨ a (π 3) % 2 = 0 := by
        obtain ⟨n, rfl⟩ := π.surjective m
        fin_cases n <;> simp at hm <;> omega
      exact ⟨π, ⟨false, even_closed hE (Or.inl ⟨by omega, by omega⟩)⟩, Or.inl (by omega)⟩

/-- **Theorem 6.1(e)** for integral `j₁`: every tuple with integral sum whose legs `2` to `5` are neither all
integers nor all half-integers at least `3/2` has `q ≥ 2 √μ` for some pairing. -/
theorem tone_closed_integral (hE : Even S) (h : HeronFactors S φ ω) {a : Fin 4 → ℕ}
    (hs : Even (a 0 + a 1 + a 2 + a 3)) (hx : ¬((∀ i, Even (a i)) ∨ ∀ i, Odd (a i) ∧ 3 ≤ a i)) :
    ∃ π : Equiv.Perm (Fin 4), ClosedCase S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)) ∧
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
        (2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) := by
  obtain ⟨π, hπ⟩ := (closedCase_iff hE hs).2 hx
  exact ⟨π, hπ, (tone_closed h a π hπ).1⟩

/-! ### Corollary 6.8, the middle bound -/

/-- **Corollary 6.8**, the middle bound `q ≥ 2 √μ c_*` with `c_* = √((15 - √97) / 6)`, for every `j₁ ≥ 1/2` and
every pairing `π` whose first pair contains a spin `1/2`; for half-integral `j₁ ≥ 3/2` also `2 √μ c_* ≥ 6.215`
(if the region has sites of both colours; otherwise `8T = 0`). -/
theorem ladder_gap_mu (hS : 1 ≤ S) (h : HeronFactors S φ ω) (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (h1 : min (a (π 0)) (a (π 1)) = 1) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
        (2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) * √((15 - √97) / 6)) ∧
      (Odd S → 3 ≤ S → BothColours S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)) →
        6.215 ≤ 2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) * √((15 - √97) / 6)) := by
  refine ⟨(gap_perm S a π _).1 (gap_of_starkGrid_mu h (ladder_stark hS h1)), fun hO hS3 hb => ?_⟩
  refine (ladder_const_odd (by omega) (Nat.not_even_iff_odd.2 hO)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (heronMu_lower h hb).1)
    zero_le_two) (Real.sqrt_nonneg _)

end VolumeGap
