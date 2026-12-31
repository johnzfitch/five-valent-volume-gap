/-
"The Volume Gap at Five-Valent Vertices", Sections 6.1 and 6.2: Theorem 6.2 (Heron-Stark congruence),
Lemma 6.4 (the cost of the rescaling), Lemma 6.6 (one-sided Stark bound) and Theorem 6.5 (closed
regions), for the grid matrix.
-/
import VolumeGap.Grid
import VolumeGap.StarkSpectrum
import VolumeGap.HeronStarkFactors
import VolumeGap.HeronStarkEnds
import VolumeGap.HeronStarkKron
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds

namespace VolumeGap

open Matrix Finset Module.End

/-! ### FROZEN definitions -/

/-- The factors `φ(d)`, `ω(u)` of Theorem 6.2 for the spin `s = S/2`, as functions of the doubled
labels `2d`, `2u`: they are positive in the region, `φ(d) φ(d + 1) = F(d + 1/2)` and
`ω(u - 1) ω(u) = G(u)`. -/
structure HeronFactors (S : ℕ) (φ ω : ℤ → ℝ) : Prop where
  phi_pos : ∀ δ : ℤ, -(S : ℤ) ≤ δ → δ ≤ S → 0 < φ δ
  phi_mul : ∀ δ : ℤ, -(S : ℤ) ≤ δ → δ + 2 ≤ S →
    φ δ * φ (δ + 2) = gridF (S / 2) ((δ : ℝ) / 2 + 1 / 2)
  omega_pos : ∀ υ : ℤ, (S : ℤ) ≤ υ → 0 < ω υ
  omega_mul : ∀ υ : ℤ, (S : ℤ) + 2 ≤ υ → ω (υ - 2) * ω υ = gridG (S / 2) ((υ : ℝ) / 2)

/-- `ϑ(b, c)² = φ(d) ω(u)`. -/
def heronSq (φ ω : ℤ → ℝ) (p : ℤ × ℤ) : ℝ := φ (p.1 - p.2) * ω (p.1 + p.2)

/-- `W₀ = P_R K P_R`: the Kronecker sum `K` of the two Stark matrices, compressed to the region. The
entry between two sites is the Stark link of the pair that changes. -/
noncomputable def starkGrid (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ := fun p q =>
  linkKernel (fun r => √(pairLinkSq a₂ a₃ ((r.1 : ℝ) / 2)))
    (fun r => √(pairLinkSq a₄ a₅ ((r.2 : ℝ) / 2))) p q

/-- Wallis's product `𝒲_K = ∏_{l ≤ K} 4l² / (4l² - 1)`. -/
noncomputable def wallis (K : ℕ) : ℝ :=
  ∏ l ∈ range K, 4 * ((l : ℝ) + 1) ^ 2 / (4 * ((l : ℝ) + 1) ^ 2 - 1)

/-- `Φ_s = 2s` for integral `s = S/2` and `2s / 𝒲_{s - 1/2}` for half-integral `s`. -/
noncomputable def heronPhi (S : ℕ) : ℝ := if Even S then (S : ℝ) else S / wallis ((S - 1) / 2)

/-- The rectangle of the two pair spins, in doubled labels. -/
def pairRect (a₂ a₃ a₄ a₅ : ℕ) : Set (ℤ × ℤ) :=
  {p | |(a₂ : ℤ) - a₃| ≤ p.1 ∧ p.1 ≤ a₂ + a₃ ∧ (p.1 - a₂ - a₃) % 2 = 0 ∧
    |(a₄ : ℤ) - a₅| ≤ p.2 ∧ p.2 ≤ a₄ + a₅ ∧ (p.2 - a₄ - a₅) % 2 = 0}

/-- The colour class `κ` is closed: every neighbour in the rectangle of every site of this colour is
in the region. -/
def ColourClosed (S a₂ a₃ a₄ a₅ : ℕ) (κ : Bool) : Prop :=
  ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, gridColour S p = κ →
    ∀ q ∈ pairRect a₂ a₃ a₄ a₅,
      (q = (p.1 + 2, p.2) ∨ q = (p.1 - 2, p.2) ∨ q = (p.1, p.2 + 2) ∨ q = (p.1, p.2 - 2)) →
        q ∈ gridSite S a₂ a₃ a₄ a₅

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-! ### FROZEN statements -/

/-- The factors exist for every spin. -/
theorem exists_heronFactors (S : ℕ) : ∃ φ ω : ℤ → ℝ, HeronFactors S φ ω := by
  set c₁ : ℕ → ℝ := fun n => if 0 < gridF (S / 2) ((((n : ℤ) - S : ℤ) : ℝ) / 2 + 1 / 2) then
    gridF (S / 2) ((((n : ℤ) - S : ℤ) : ℝ) / 2 + 1 / 2) else 1 with hc₁
  set c₂ : ℕ → ℝ := fun n => gridG (S / 2) ((((n : ℤ) + 2 + S : ℤ) : ℝ) / 2) with hc₂
  have h₁ : ∀ n, 0 < c₁ n := fun n => by
    simp only [hc₁]; split_ifs with h
    · exact h
    · exact one_pos
  have h₂ : ∀ n, 0 < c₂ n := fun n => by
    simp only [hc₂, gridG]; push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    exact mul_pos (by linarith) (by linarith)
  refine ⟨fun δ => stepTwo c₁ (δ + S).toNat, fun υ => stepTwo c₂ (υ - S).toNat,
    fun _ _ _ => stepTwo_pos h₁ _, fun δ h1 h2 => ?_, fun _ _ => stepTwo_pos h₂ _, fun υ h1 => ?_⟩
  · rw [show (δ + 2 + S).toNat = (δ + S).toNat + 2 by omega, stepTwo_mul h₁]
    simp only [hc₁]
    rw [show (((δ + S).toNat : ℤ) - S : ℤ) = δ by omega]
    refine ite_eq_left ?_
    have h1' : -(S : ℝ) ≤ δ := by exact_mod_cast h1
    have h2' : (δ : ℝ) + 2 ≤ S := by exact_mod_cast h2
    unfold gridF; nlinarith
  · rw [show (υ - S).toNat = (υ - 2 - S).toNat + 2 by omega, stepTwo_mul h₂]
    simp only [hc₂]
    rw [show (((υ - 2 - S).toNat : ℤ) + 2 + S : ℤ) = υ by omega]

/-- The bounds of the region in the diagonal labels. -/
lemma site_bounds {p : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) :
    -(S : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ S ∧ (S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - S) % 2 = 0 := by
  rw [mem_gridSite] at hp; omega

lemma heronSq_pos {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω) {p : ℤ × ℤ}
    (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) : 0 < heronSq φ ω p := by
  obtain ⟨h1, h2, h3, -⟩ := site_bounds hp
  exact mul_pos (h.phi_pos _ h1 h2) (h.omega_pos _ h3)

/-- The factors of the two ends of an `X`-link. -/
lemma heronSq_mul_X {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω) {p q : ℤ × ℤ}
    (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅) (h1 : q.1 = p.1 + 2)
    (h2 : q.2 = p.2) : heronSq φ ω p * heronSq φ ω q =
      gridF (S / 2) ((q.1 - q.2) / 2 - 1 / 2) * gridG (S / 2) ((q.1 + q.2) / 2) := by
  have bp := site_bounds hp
  have bq := site_bounds hq
  have e1 := h.phi_mul (p.1 - p.2) (by omega) (by omega)
  have e2 := h.omega_mul (q.1 + q.2) (by omega)
  rw [show p.1 - p.2 + 2 = q.1 - q.2 by omega] at e1
  rw [show q.1 + q.2 - 2 = p.1 + p.2 by omega] at e2
  have c1 : (q.1 : ℝ) = p.1 + 2 := by exact_mod_cast h1
  have c2 : (q.2 : ℝ) = p.2 := by exact_mod_cast h2
  push_cast at e1 e2
  rw [heronSq, heronSq, ← e2, show ((q.1 : ℝ) - q.2) / 2 - 1 / 2 = (p.1 - p.2) / 2 + 1 / 2 by
    rw [c1, c2]; ring, ← e1]
  ring

/-- The factors of the two ends of a `D`-link. -/
lemma heronSq_mul_D {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω) {p q : ℤ × ℤ}
    (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅) (h1 : q.1 = p.1)
    (h2 : q.2 = p.2 + 2) : heronSq φ ω p * heronSq φ ω q =
      gridF (S / 2) ((q.1 - q.2) / 2 + 1 / 2) * gridG (S / 2) ((q.1 + q.2) / 2) := by
  have bp := site_bounds hp
  have bq := site_bounds hq
  have e1 := h.phi_mul (q.1 - q.2) (by omega) (by omega)
  have e2 := h.omega_mul (q.1 + q.2) (by omega)
  rw [show q.1 - q.2 + 2 = p.1 - p.2 by omega] at e1
  rw [show q.1 + q.2 - 2 = p.1 + p.2 by omega] at e2
  push_cast at e1 e2
  rw [heronSq, heronSq, ← e2, ← e1]
  ring

/-- `W = |t| S W₀ S` for the weights `(t, t)`. -/
lemma gridMatrix_eq_scale {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω) (t : ℝ)
    (p q : gridSite S a₂ a₃ a₄ a₅) :
    gridMatrix t t S a₂ a₃ a₄ a₅ p q =
      |t| * (√(heronSq φ ω p) * starkGrid S a₂ a₃ a₄ a₅ p q * √(heronSq φ ω q)) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  have np := (heronSq_pos h hp).le
  have nq := (heronSq_pos h hq).le
  simp only [gridMatrix, gridEntry, starkGrid, linkKernel, gridX, gridD]
  split_ifs with h1 h2 h3 h4
  · rw [← heronSq_mul_X h hp hq h1.1 h1.2, Real.sqrt_mul np]; ring
  · rw [← heronSq_mul_X h hq hp h2.1 h2.2, Real.sqrt_mul nq]; ring
  · rw [← heronSq_mul_D h hp hq h3.1 h3.2, Real.sqrt_mul np]; ring
  · rw [← heronSq_mul_D h hq hp h4.1 h4.2, Real.sqrt_mul nq]; ring
  · ring

/-- **Theorem 6.2 (Heron-Stark congruence).** `W = (1/4) S W₀ S` with `S = diag ϑ`; the matrix `W` of
`T` is `gridMatrix (1/4) (1/4)`. -/
theorem heron_stark {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω)
    (p q : gridSite S a₂ a₃ a₄ a₅) :
    gridMatrix (1 / 4) (1 / 4) S a₂ a₃ a₄ a₅ p q =
      1 / 4 * (√(heronSq φ ω p) * starkGrid S a₂ a₃ a₄ a₅ p q * √(heronSq φ ω q)) := by
  rw [gridMatrix_eq_scale h, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

lemma heronPhi_eq (S : ℕ) :
    heronPhi S = if Even S then (S : ℝ) else S / Real.Wallis.W ((S - 1) / 2) := by
  rw [heronPhi, wallis, wallis_prod_eq]

/-- **Lemma 6.4**, first bound: `μ ≥ (2s + 2) Φ_s`, that is `ϑ² ϑ'² ≥ (2s + 2) Φ_s` for any two sites of
different colours. -/
theorem heron_mu {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω) {p q : ℤ × ℤ}
    (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅)
    (hpq : gridColour S p ≠ gridColour S q) :
    ((S : ℝ) + 2) * heronPhi S ≤ heronSq φ ω p * heronSq φ ω q := by
  obtain ⟨p1, p2, p3, p4⟩ := site_bounds hp
  obtain ⟨q1, q2, q3, q4⟩ := site_bounds hq
  have mp := mem_gridSite.1 hp
  have mq := mem_gridSite.1 hq
  have hcol : (p.1 + p.2 - S) / 2 % 2 ≠ (q.1 + q.2 - S) / 2 % 2 := fun e => hpq (by
    simp only [gridColour, e])
  -- the factor `φ`
  have hφ := phi_mul_ge (S := S) (f := fun n => φ (-(S : ℤ) + 2 * n))
    (fun n hn => h.phi_pos _ (by omega) (by omega)) (fun n hn => by
      have e := h.phi_mul (-(S : ℤ) + 2 * n) (by omega) (by omega)
      rw [show -(S : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = -(S : ℤ) + 2 * n + 2 by push_cast; ring, e, gridF]
      push_cast; ring)
    (n := ((p.1 - p.2 + S) / 2).toNat) (k := ((q.1 - q.2 + S) / 2).toNat) (by omega) (by omega)
    (by omega)
  rw [← heronPhi_eq, show -(S : ℤ) + 2 * (((p.1 - p.2 + S) / 2).toNat : ℤ) = p.1 - p.2 by omega,
    show -(S : ℤ) + 2 * (((q.1 - q.2 + S) / 2).toNat : ℤ) = q.1 - q.2 by omega] at hφ
  -- the factor `ω`
  have hω := omega_mul_ge (S := S) (w := fun n => ω ((S : ℤ) + 2 * n))
    (fun n => h.omega_pos _ (by omega)) (fun n => by
      have e := h.omega_mul ((S : ℤ) + 2 * n + 2) (by omega)
      rw [show (S : ℤ) + 2 * n + 2 - 2 = (S : ℤ) + 2 * n by ring] at e
      rw [show (S : ℤ) + 2 * ((n + 1 : ℕ) : ℤ) = (S : ℤ) + 2 * n + 2 by push_cast; ring, e, gridG]
      push_cast; ring)
    (n := ((p.1 + p.2 - S) / 2).toNat) (k := ((q.1 + q.2 - S) / 2).toNat) (by omega)
  rw [show (S : ℤ) + 2 * (((p.1 + p.2 - S) / 2).toNat : ℤ) = p.1 + p.2 by omega,
    show (S : ℤ) + 2 * (((q.1 + q.2 - S) / 2).toNat : ℤ) = q.1 + q.2 by omega] at hω
  calc _ = heronPhi S * ((S : ℝ) + 2) := mul_comm _ _
    _ ≤ (φ (p.1 - p.2) * φ (q.1 - q.2)) * (ω (p.1 + p.2) * ω (q.1 + q.2)) :=
      mul_le_mul hφ hω (by positivity) (mul_pos (h.phi_pos _ p1 p2) (h.phi_pos _ q1 q2)).le
    _ = _ := by rw [heronSq, heronSq]; ring

/-- **Lemma 6.4**, second bound: `(2s + 2) Φ_s ≥ 8 s (s + 1) / π`. -/
theorem heronPhi_lower (S : ℕ) :
    8 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi ≤ ((S : ℝ) + 2) * heronPhi S := by
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hπ := Real.pi_gt_three
  have key : (S : ℝ) * (2 / Real.pi) ≤ heronPhi S := by
    rw [heronPhi_eq]
    split_ifs
    · refine mul_le_of_le_one_right hS ?_
      rw [div_le_one (by linarith)]; linarith
    · rw [div_eq_mul_inv (S : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hS
      rw [show 2 / Real.pi = (Real.pi / 2)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (Real.Wallis.W_pos _) (Real.Wallis.W_le _)
  calc _ = ((S : ℝ) + 2) * (S * (2 / Real.pi)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by linarith)

lemma starkGrid_isHermitian : (starkGrid S a₂ a₃ a₄ a₅).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [starkGrid, star_trivial]
    exact linkKernel_symm _ _

lemma starkGrid_eq_zero_of_colour (p q : gridSite S a₂ a₃ a₄ a₅)
    (h : gridColour S p = gridColour S q) : starkGrid S a₂ a₃ a₄ a₅ p q = 0 := by
  simp only [gridColour, decide_eq_decide] at h
  unfold starkGrid
  exact linkKernel_eq_zero_of_colour (S : ℤ) (by omega)

/-- A matrix without links has no nonzero eigenvalue. -/
lemma gapAtLeast_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : ∀ i j, M i j = 0) (g : ℝ) : GapAtLeast M g := fun μ hμ h0 => by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  have hM : M = 0 := by ext i j; exact h i j
  rw [hM, zero_mulVec] at hx
  exact absurd ((smul_eq_zero.1 hx.symm).resolve_right hx0) h0

/-- **Lemma 6.4**, conclusion: `q ≥ 2 √μ λ(W₀)`. -/
theorem gap_of_starkGrid {g : ℝ} (hg : 0 ≤ g) (h : GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) g) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (2 * √(((S : ℝ) + 2) * heronPhi S) * g) := by
  obtain ⟨φ, ω, hf⟩ := exists_heronFactors S
  by_cases hT : ∃ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p = true
  swap
  · refine gapAtLeast_of_eq_zero (fun p q => gridMatrix_eq_zero_of_colour p q ?_) _
    push Not at hT
    rw [Bool.eq_false_of_not_eq_true (hT p), Bool.eq_false_of_not_eq_true (hT q)]
  by_cases hF : ∃ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p = false
  swap
  · refine gapAtLeast_of_eq_zero (fun p q => gridMatrix_eq_zero_of_colour p q ?_) _
    push Not at hF
    rw [Bool.eq_true_of_not_eq_false (hF p), Bool.eq_true_of_not_eq_false (hF q)]
  obtain ⟨p₀, hp₀⟩ := hT
  obtain ⟨q₀, hq₀⟩ := hF
  obtain ⟨p, hp, hpmin⟩ := exists_min_image
    (univ.filter fun p : gridSite S a₂ a₃ a₄ a₅ => gridColour S p = true)
    (fun p => heronSq φ ω p) ⟨p₀, by simp [hp₀]⟩
  obtain ⟨q, hq, hqmin⟩ := exists_min_image
    (univ.filter fun p : gridSite S a₂ a₃ a₄ a₅ => gridColour S p = false)
    (fun p => heronSq φ ω p) ⟨q₀, by simp [hq₀]⟩
  rw [mem_filter] at hp hq
  have hmu := heron_mu hf p.2 q.2 (by rw [hp.2, hq.2]; decide)
  have hs := GapAtLeast.scale starkGrid_isHermitian (col := fun p => gridColour S p)
    starkGrid_eq_zero_of_colour (θ := fun p => √(heronSq φ ω p)) (heronSq_pos hf p.2)
    (heronSq_pos hf q.2)
    (fun i hi => by
      rw [Real.sq_sqrt (heronSq_pos hf i.2).le]; exact hpmin i (by simp [hi]))
    (fun i hi => by
      rw [Real.sq_sqrt (heronSq_pos hf i.2).le]; exact hqmin i (by simp [hi])) h
  have hs2 := hs.smul 2
  have e : (2 : ℝ) • (diagonal (fun p : gridSite S a₂ a₃ a₄ a₅ => √(heronSq φ ω p)) *
      starkGrid S a₂ a₃ a₄ a₅ * diagonal fun p : gridSite S a₂ a₃ a₄ a₅ => √(heronSq φ ω p)) =
      gridMatrix 2 2 S a₂ a₃ a₄ a₅ := by
    ext i j
    rw [Matrix.smul_apply, scale_apply, gridMatrix_eq_scale hf, abs_two, smul_eq_mul]
  rw [e, abs_two] at hs2
  intro μ hμ h0
  refine le_trans ?_ (hs2 μ hμ h0)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmu) hg)
    zero_le_two

/-- **Lemma 6.6 (one-sided Stark bound).** -/
theorem one_sided_stark {N : ℕ} (hN : 0 < N) (hE : Even N) {m : ℝ} (hm : 0 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {ψ : Fin N → ℝ}
    (h0 : ψ ⟨0, hN⟩ = 0 ∨ ψ ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ = 0) :
    ψ ⬝ᵥ ψ ≤ (stark N m *ᵥ ψ + σ • ψ) ⬝ᵥ (stark N m *ᵥ ψ + σ • ψ) :=
  one_sided_aux hN hE hm hσ h0

/-! ### Closed regions -/

/-- The extension of a vector on the sites by zero. -/
def siteExt (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if h : p ∈ gridSite S a₂ a₃ a₄ a₅ then x ⟨p, h⟩ else 0

lemma siteExt_coe (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) (p : gridSite S a₂ a₃ a₄ a₅) :
    siteExt x p = x p := by simp [siteExt]

lemma siteExt_of_notMem (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) {p : ℤ × ℤ}
    (hp : p ∉ gridSite S a₂ a₃ a₄ a₅) : siteExt x p = 0 := by simp [siteExt, hp]

/-- The operator of the Kronecker sum on functions on the lattice. -/
noncomputable def kOp (a₂ a₃ a₄ a₅ : ℕ) : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ :=
  linkOp (fun r => √(pairLinkSq a₂ a₃ ((r.1 : ℝ) / 2))) (fun r => √(pairLinkSq a₄ a₅ ((r.2 : ℝ) / 2)))

lemma starkGrid_mulVec (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) (p : gridSite S a₂ a₃ a₄ a₅) :
    (starkGrid S a₂ a₃ a₄ a₅ *ᵥ x) p = kOp a₂ a₃ a₄ a₅ (siteExt x) p := by
  rw [kOp, ← sum_linkKernel_mul' (A := gridSite S a₂ a₃ a₄ a₅) (fun q hq => siteExt_of_notMem x hq),
    ← Finset.sum_coe_sort]
  exact sum_congr rfl fun r _ => by rw [siteExt_coe]; rfl

lemma siteExt_beyond (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) (p : ℤ × ℤ)
    (h : (a₂ : ℤ) + a₃ < p.1 ∨ (a₄ : ℤ) + a₅ < p.2) : siteExt x p = 0 :=
  siteExt_of_notMem x fun hp => by rw [mem_gridSite] at hp; omega

lemma rectPt_mem_pairRect (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)) :
    rectPt a₂ a₃ a₄ a₅ i j ∈ pairRect a₂ a₃ a₄ a₅ := by
  have hi := i.2
  have hj := j.2
  simp only [pairRect, rectPt, Set.mem_ofPred_eq]
  rcases abs_cases ((a₂ : ℤ) - a₃) with h1 | h1 <;>
    rcases abs_cases ((a₄ : ℤ) - a₅) with h2 | h2 <;> omega

/-- For a vector on a closed colour class nothing is cut. -/
lemma sum_sq_closed {κ : Bool} (hκ : ColourClosed S a₂ a₃ a₄ a₅ κ)
    {x : gridSite S a₂ a₃ a₄ a₅ → ℝ} (hx : ∀ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p ≠ κ → x p = 0) :
    ∑ p, (starkGrid S a₂ a₃ a₄ a₅ *ᵥ x) p ^ 2 =
      ∑ i, ∑ j, kronOp (stark (min a₂ a₃ + 1) (|(a₂ : ℝ) - a₃| / 2))
        (stark (min a₄ a₅ + 1) (|(a₄ : ℝ) - a₅| / 2))
        (fun i j => siteExt x (rectPt a₂ a₃ a₄ a₅ i j)) i j ^ 2 := by
  simp only [starkGrid_mulVec]
  rw [sum_site S (g := fun p => kOp a₂ a₃ a₄ a₅ (siteExt x) p ^ 2)]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [kOp, linkOp_rect (siteExt_beyond x)]
  · intro i j hij
    have hr := rectPt_mem_pairRect i j
    generalize rectPt a₂ a₃ a₄ a₅ i j = p at *
    have hv : ∀ q : ℤ × ℤ, (p = (q.1 + 2, q.2) ∨ p = (q.1 - 2, q.2) ∨ p = (q.1, q.2 + 2) ∨
        p = (q.1, q.2 - 2)) → siteExt x q = 0 := fun q hq => by
      by_cases hqs : q ∈ gridSite S a₂ a₃ a₄ a₅
      · by_cases hc : gridColour S q = κ
        · exact absurd (hκ q hqs hc p hr hq) hij
        · exact (siteExt_coe x ⟨q, hqs⟩).trans (hx ⟨q, hqs⟩ hc)
      · exact siteExt_of_notMem x hqs
    rw [kOp, linkOp, hv (p.1 + 2, p.2) (by simp), hv (p.1 - 2, p.2) (by simp),
      hv (p.1, p.2 + 2) (by simp), hv (p.1, p.2 - 2) (by simp)]
    ring

lemma sum_sq_siteExt (x : gridSite S a₂ a₃ a₄ a₅ → ℝ) :
    ∑ p, x p ^ 2 = ∑ i : Fin (min a₂ a₃ + 1), ∑ j : Fin (min a₄ a₅ + 1),
      siteExt x (rectPt a₂ a₃ a₄ a₅ i j) ^ 2 := by
  rw [← sum_site S (g := fun p => siteExt x p ^ 2) fun i j h => by rw [siteExt_of_notMem x h]; ring]
  exact sum_congr rfl fun p _ => by rw [siteExt_coe]

/-- The vector of a nonzero eigenvalue on a chosen colour. -/
lemma exists_colour_vector {μ : ℝ} (hμ : HasEigenvalue (toLin' (starkGrid S a₂ a₃ a₄ a₅)) μ)
    (h0 : μ ≠ 0) (κ : Bool) : ∃ x : gridSite S a₂ a₃ a₄ a₅ → ℝ, x ≠ 0 ∧
      (∀ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p ≠ κ → x p = 0) ∧
      ∑ p, (starkGrid S a₂ a₃ a₄ a₅ *ᵥ x) p ^ 2 = μ ^ 2 * ∑ p, x p ^ 2 := by
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (M := starkGrid S a₂ a₃ a₄ a₅)
    (col := fun p => gridColour S p != κ) (fun p q h => starkGrid_eq_zero_of_colour p q (by
      revert h
      cases gridColour S p <;> cases gridColour S q <;> cases κ <;> decide)) hμ h0
  refine ⟨x, hx0, fun p hp => hx p (by simpa using hp), ?_⟩
  rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, ← dotProduct_mulVec_symm starkGrid_isHermitian, hxx,
    dotProduct_smul, smul_eq_mul]

/-- A class bound on one colour gives the gap of `W₀`. -/
lemma gap_of_colour (κ : Bool) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ x : gridSite S a₂ a₃ a₄ a₅ → ℝ, (∀ p : gridSite S a₂ a₃ a₄ a₅, gridColour S p ≠ κ → x p = 0) →
      g ^ 2 * ∑ p, x p ^ 2 ≤ ∑ p, (starkGrid S a₂ a₃ a₄ a₅ *ᵥ x) p ^ 2) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) g := fun μ hμ h0 => by
  obtain ⟨x, hx0, hx, hxx⟩ := exists_colour_vector hμ h0 κ
  have h1 := h x hx
  rw [hxx] at h1
  have h2 := le_of_mul_le_mul_right h1 (by rw [sum_sq_eq_dotProduct]; exact dotProduct_self_pos hx0)
  exact (abs_of_nonneg hg).symm.le.trans (sq_le_sq.1 h2)

/-- Theorem 6.5 for `W₀`, with the spin `1/2` in the first pair. -/
lemma closed_stark_aux {κ : Bool} (hκ : ColourClosed S a₂ a₃ a₄ a₅ κ)
    (h : (min a₂ a₃ + min a₄ a₅) % 2 = 1 ∨ min a₂ a₃ = 1) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) 1 := by
  have hm1 : (0 : ℝ) ≤ |(a₂ : ℝ) - a₃| / 2 := by positivity
  have hm2 : (0 : ℝ) ≤ |(a₄ : ℝ) - a₅| / 2 := by positivity
  by_cases hodd : (min a₂ a₃ + min a₄ a₅) % 2 = 1
  · refine gap_of_colour κ zero_le_one fun x hx => ?_
    rw [one_pow, one_mul, sum_sq_closed hκ hx, sum_sq_siteExt]
    exact kron_stark_ge hm1 hm2 (by omega) _
  have h1 : min a₂ a₃ = 1 := h.resolve_left hodd
  -- the first and the last position
  by_cases hfull : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅
  · -- nothing is cut at all
    intro μ hμ h0
    obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
    obtain ⟨z, hz⟩ := kron_stark_eigenvalue hm1 hm2 (μ := μ)
      (V := fun i j => siteExt x (rectPt a₂ a₃ a₄ a₅ i j)) (by
        obtain ⟨p, hp⟩ := Function.ne_iff.1 hx0
        obtain ⟨i, j, hij⟩ := exists_rectPt p.2
        exact ⟨i, j, by rw [← hij, siteExt_coe]; exact hp⟩) fun i j => by
        rw [← linkOp_rect (siteExt_beyond x)]
        have := congrFun hx ⟨_, hfull i j⟩
        rw [starkGrid_mulVec, Pi.smul_apply, smul_eq_mul, ← siteExt_coe x] at this
        exact this
    rw [hz] at h0 ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
  refine gap_of_colour κ zero_le_one fun x hx => ?_
  by_cases hpar : (|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) % 2 = 0
  swap
  · have hempty : ∀ p : gridSite S a₂ a₃ a₄ a₅, False := fun p => by
      have hp := mem_gridSite.1 p.2
      rcases abs_cases ((a₂ : ℤ) - a₃) with e1 | e1 <;>
        rcases abs_cases ((a₄ : ℤ) - a₅) with e2 | e2 <;> omega
    have : IsEmpty (gridSite S a₂ a₃ a₄ a₅) := ⟨hempty⟩
    simp
  obtain ⟨ε, hε⟩ := exists_colour_parity hpar κ
  have hN2 : 0 < min a₄ a₅ + 1 := by omega
  rw [one_pow, one_mul, sum_sq_closed hκ hx, sum_sq_siteExt]
  have hV : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)), ((i : ℕ) + j) % 2 ≠ ε % 2 →
      siteExt x (rectPt a₂ a₃ a₄ a₅ i j) = 0 := fun i j hij => by
    by_cases hs : rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅
    · exact (siteExt_coe x ⟨_, hs⟩).trans (hx ⟨_, hs⟩ fun hc => hij ((hε i j).1 hc))
    · exact siteExt_of_notMem x hs
  have h0 : (∀ i : Fin (min a₂ a₃ + 1), siteExt x (rectPt a₂ a₃ a₄ a₅ i 0) = 0) ∨
      ∀ i : Fin (min a₂ a₃ + 1), siteExt x (rectPt a₂ a₃ a₄ a₅ i (min a₄ a₅)) = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hcon
    refine hfull fun k j => ?_
    have mem : ∀ {p}, siteExt x p ≠ 0 → p ∈ gridSite S a₂ a₃ a₄ a₅ := fun hp => by
      by_contra hs; exact hp (siteExt_of_notMem x hs)
    have c1 : ((i : ℕ) + 0) % 2 = ε % 2 := by
      by_contra hc; exact hi (hV i ⟨0, hN2⟩ hc)
    have c2 : ((i' : ℕ) + min a₄ a₅) % 2 = ε % 2 := by
      by_contra hc; exact hi' (hV i' ⟨min a₄ a₅, by omega⟩ hc)
    have b1 := i.2
    have b2 := i'.2
    have b3 := k.2
    have b4 := j.2
    have m1 := (rectPt_mem_iff (i := i) (j := 0) (by omega) (by omega)).1 (mem hi)
    have m2 := (rectPt_mem_iff (i := i') (j := min a₄ a₅) (by omega) le_rfl).1 (mem hi')
    have inner : ∀ k j : ℕ, k ≤ 1 → j ≤ min a₄ a₅ → (k + j) % 2 = ε % 2 →
        rectPt a₂ a₃ a₄ a₅ k j ∈ gridSite S a₂ a₃ a₄ a₅ := fun k j hk hj hkj => by
      obtain ⟨r1, r2, r3⟩ := rails_fill (i := i) (i' := i') (by omega) (by omega) hk hj
        (c1.trans hkj.symm) (c2.trans hkj.symm) ⟨m1.1, m1.2.1, m1.2.2.1⟩ ⟨m2.1, m2.2.1, m2.2.2.1⟩
      exact (rectPt_mem_iff (by omega) hj).2 ⟨r1, r2, r3, hpar⟩
    by_cases hkj : ((k : ℕ) + j) % 2 = ε % 2
    · exact inner k j (by omega) (by omega) hkj
    · have hin := inner (1 - k) j (by omega) (by omega) (by omega)
      refine hκ _ hin ((hε _ _).2 (by omega)) _ (rectPt_mem_pairRect k j) ?_
      simp only [rectPt, Prod.mk.injEq]
      rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with e | e
      · right; left; rw [e]; exact ⟨by norm_num, trivial⟩
      · left; rw [e]; exact ⟨by norm_num, trivial⟩
  clear hfull hε hκ
  generalize |(a₂ : ℝ) - a₃| / 2 = m₁ at *
  generalize hVdef : (fun (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)) =>
    siteExt x (rectPt a₂ a₃ a₄ a₅ i j)) = V at *
  have hV' : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      siteExt x (rectPt a₂ a₃ a₄ a₅ i j) = V i j := fun i j => by rw [← hVdef]
  simp only [hV'] at hV ⊢
  have h0' : (∀ i, V i ⟨0, hN2⟩ = 0) ∨ ∀ i, V i ⟨min a₄ a₅ + 1 - 1, by omega⟩ = 0 := by
    rcases h0 with h | h
    · left; intro i; rw [← hV']; exact h i
    · right; intro i; rw [← hV']; exact h i
  clear hVdef hV' h0
  generalize min a₂ a₃ = n at *
  subst h1
  exact rails_ge hm1 hm2 hN2 (by rw [Nat.even_iff]; omega) hV h0'

/-- Exchanging the pairs. -/
lemma starkGrid_swap_gap {g : ℝ} (h : GapAtLeast (starkGrid S a₄ a₅ a₂ a₃) g) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) g := fun μ hμ h0 => by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  refine h μ (hasEigenvalue_iff_mulVec.2 ?_) h0
  let e : gridSite S a₄ a₅ a₂ a₃ ≃ gridSite S a₂ a₃ a₄ a₅ :=
    { toFun := fun p => ⟨p.1.swap, swap_mem_gridSite.2 p.2⟩
      invFun := fun p => ⟨p.1.swap, swap_mem_gridSite.2 p.2⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : ∀ p q, starkGrid S a₄ a₅ a₂ a₃ p q = starkGrid S a₂ a₃ a₄ a₅ (e p) (e q) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    change linkKernel _ _ p q = linkKernel _ _ p.swap q.swap
    unfold linkKernel
    simp only [Prod.fst_swap, Prod.snd_swap]
    split_ifs <;> first | rfl | omega
  refine ⟨x ∘ e, fun h => hx0 ?_, ?_⟩
  · funext p
    have := congrFun h (e.symm p)
    simpa using this
  · funext p
    have := congrFun hx (e p)
    rw [mulVec, dotProduct] at this ⊢
    simp only [he, Function.comp_apply]
    rw [Equiv.sum_comp e fun q => starkGrid S a₂ a₃ a₄ a₅ (e p) q * x q, this]
    rfl

lemma ColourClosed.swap {κ : Bool} (h : ColourClosed S a₂ a₃ a₄ a₅ κ) :
    ColourClosed S a₄ a₅ a₂ a₃ κ := fun p hp hc q hq hpq => by
  refine swap_mem_gridSite.1 (h p.swap (swap_mem_gridSite.2 hp) ?_ q.swap ?_ ?_)
  · rw [← hc]; simp only [gridColour, Prod.fst_swap, Prod.snd_swap, add_comm p.2]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    exact ⟨h4, h5, h6, h1, h2, h3⟩
  · simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hpq ⊢
    tauto

/-- **Theorem 6.5 (closed regions).** If a colour class is closed, and the two pair dimensions have an
odd sum or one of the pairs contains a spin `1/2`, then the nonzero eigenvalues of `W₀` have
modulus at least `1` and those of `8T` have modulus at least `4 √(2 s (s + 1) / π)`. -/
theorem closed_region {κ : Bool} (hκ : ColourClosed S a₂ a₃ a₄ a₅ κ)
    (h : (min a₂ a₃ + min a₄ a₅) % 2 = 1 ∨ min a₂ a₃ = 1 ∨ min a₄ a₅ = 1) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) 1 ∧
      GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅)
        (4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi)) := by
  have h1 : GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) 1 := by
    rcases h with h | h | h
    · exact closed_stark_aux hκ (Or.inl h)
    · exact closed_stark_aux hκ (Or.inr h)
    · exact starkGrid_swap_gap (closed_stark_aux hκ.swap (Or.inr h))
  refine ⟨h1, fun μ hμ h0 => le_trans ?_ (gap_of_starkGrid zero_le_one h1 μ hμ h0)⟩
  rw [mul_one, show (4 : ℝ) = 2 * √4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num, mul_assoc,
    ← Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
  refine le_trans (le_of_eq ?_) (heronPhi_lower S)
  ring

end VolumeGap
