/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.2 (the sharp slope), for the grid matrix: at the
spins `(s; 1/2, 1, 1, s - 1/2)`, `S = 2s ≥ 3`, the nonzero spectrum of `T` is `±x₋, ±x₊` with
`x_±² = (5/2)s² + (3/2)s - 9/4 ± (1/4)(3s + 4)√(8s² - 12s + 5)`.
The three-spin operator `U_z` of the same theorem is not treated here.
-/
import VolumeGap.Grid

namespace VolumeGap

open Matrix Finset Module.End

/-- `x_±²` of Theorem 7.2, `σ = ±1`. -/
noncomputable def slopeRoot (σ s : ℝ) : ℝ :=
  5 / 2 * s ^ 2 + 3 / 2 * s - 9 / 4 + σ * (1 / 4 * (3 * s + 4) * √(8 * s ^ 2 - 12 * s + 5))

/-- `ν₀ = √((5 - 3√2)/2)`. -/
noncomputable def slopeNu : ℝ := √((5 - 3 * √2) / 2)

lemma slopeRoot_eq_iff {s : ℝ} (ξ : ℝ) :
    ξ ^ 2 - (5 * s ^ 2 + 3 * s - 9 / 2) * ξ +
        (28 * s ^ 4 + 36 * s ^ 3 - 29 * s ^ 2 - 36 * s + 1) / 16 = 0 ↔
      ξ = slopeRoot 1 s ∨ ξ = slopeRoot (-1) s := by
  have hr : √(8 * s ^ 2 - 12 * s + 5) ^ 2 = 8 * s ^ 2 - 12 * s + 5 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (4 * s - 3)])
  have key : ξ ^ 2 - (5 * s ^ 2 + 3 * s - 9 / 2) * ξ +
      (28 * s ^ 4 + 36 * s ^ 3 - 29 * s ^ 2 - 36 * s + 1) / 16 =
      (ξ - slopeRoot 1 s) * (ξ - slopeRoot (-1) s) := by
    unfold slopeRoot
    linear_combination (1 / 16 * (3 * s + 4) ^ 2) * hr
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- A five-site plaquette with a tail: the spectrum in terms of the two Gram entries. -/
lemma five_site {μ e c f x y : ℝ} (he : 0 < e) (hf : 0 < f) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) :
    (∃ A B C D E : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) ∧ x * D + f * B = μ * A ∧
      f * A + y * C = μ * B ∧ c * D + y * B = μ * C ∧ e * E + x * A + c * C = μ * D ∧
      e * D = μ * E) ↔
    μ = 0 ∨ (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) - (f * x + y * c) ^ 2 = 0 := by
  constructor
  · rintro ⟨A, B, C, D, E, hne, h1, h2, h3, h4, h5⟩
    by_cases hμ : μ = 0
    · exact Or.inl hμ
    right
    have hB : (μ ^ 2 - (f ^ 2 + y ^ 2)) * B = (f * x + y * c) * D := by
      linear_combination -μ * h2 - f * h1 - y * h3
    have hD : (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * D = (f * x + y * c) * B := by
      linear_combination -μ * h4 - e * h5 - x * h1 - c * h3
    by_contra hdet
    have hB0 : B = 0 := by
      refine (mul_eq_zero.1 (?_ : ((μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) -
        (f * x + y * c) ^ 2) * B = 0)).resolve_left hdet
      linear_combination (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * hB + (f * x + y * c) * hD
    have hD0 : D = 0 := by
      refine (mul_eq_zero.1 (?_ : ((μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) -
        (f * x + y * c) ^ 2) * D = 0)).resolve_left hdet
      linear_combination (μ ^ 2 - (f ^ 2 + y ^ 2)) * hD + (f * x + y * c) * hB
    subst hB0 hD0
    have hA0 : A = 0 := by simpa [hμ] using h1.symm
    have hC0 : C = 0 := by simpa [hμ] using h3.symm
    have hE0 : E = 0 := by simpa [hμ] using h5.symm
    simp [hA0, hC0, hE0] at hne
  · rintro (rfl | hdet)
    · refine ⟨y, 0, -f, 0, (c * f - x * y) / e, Or.inl hy.ne', ?_, ?_, ?_, ?_, ?_⟩
      all_goals field_simp
      all_goals ring
    · by_cases hμ : μ = 0
      · subst hμ
        refine ⟨y, 0, -f, 0, (c * f - x * y) / e, Or.inl hy.ne', ?_, ?_, ?_, ?_, ?_⟩
        all_goals field_simp
        all_goals ring
      have hg : 0 < f * x + y * c := by positivity
      refine ⟨(x * (μ ^ 2 - (f ^ 2 + y ^ 2)) + f * (f * x + y * c)) / μ, f * x + y * c,
        (c * (μ ^ 2 - (f ^ 2 + y ^ 2)) + y * (f * x + y * c)) / μ, μ ^ 2 - (f ^ 2 + y ^ 2),
        e * (μ ^ 2 - (f ^ 2 + y ^ 2)) / μ, Or.inr (Or.inl hg.ne'), ?_, ?_, ?_, ?_, ?_⟩
      · field_simp
      · field_simp
        ring
      · field_simp
      · field_simp
        linear_combination -hdet
      · field_simp

section Links

variable (r : ℕ)

/-- The square of an `X`-link of `8T` at the spins `(S; 1, 2, 2, S - 1)`, `S = r + 3`. -/
lemma slope_gridX_sq (q : ℤ) (h : q = r + 2 ∨ q = r + 4) :
    0 < 2 * gridX (r + 3) 1 2 (3, q) ∧ (2 * gridX (r + 3) 1 2 (3, q)) ^ 2 =
      4 * (pairLinkSq 1 2 (3 / 2) * (gridF (((r : ℝ) + 3) / 2) ((3 - q) / 2 - 1 / 2) *
        gridG (((r : ℝ) + 3) / 2) ((3 + q) / 2))) := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : 0 < pairLinkSq 1 2 (3 / 2) := by norm_num [pairLinkSq]
  have h2 : 0 < gridF (((r : ℝ) + 3) / 2) ((3 - q) / 2 - 1 / 2) *
      gridG (((r : ℝ) + 3) / 2) ((3 + q) / 2) := by
    unfold gridF gridG
    rcases h with rfl | rfl <;> push_cast <;> apply mul_pos <;> nlinarith
  unfold gridX
  push_cast
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  norm_num

/-- The square of a `D`-link of `8T` at the same spins. -/
lemma slope_gridD_sq (p q : ℤ) (h : (p = 3 ∧ q = r + 2) ∨ (p = 3 ∧ q = r + 4) ∨ (p = 1 ∧ q = r + 4)) :
    0 < 2 * gridD (r + 3) 2 (r + 2) (p, q) ∧ (2 * gridD (r + 3) 2 (r + 2) (p, q)) ^ 2 =
      4 * (pairLinkSq 2 (r + 2) (q / 2) * (gridF (((r : ℝ) + 3) / 2) ((p - q) / 2 + 1 / 2) *
        gridG (((r : ℝ) + 3) / 2) ((p + q) / 2))) := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : 0 < pairLinkSq 2 (r + 2) (q / 2) := by
    unfold pairLinkSq
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> push_cast <;>
      refine div_pos (mul_pos ?_ ?_) ?_ <;> nlinarith
  have h2 : 0 < gridF (((r : ℝ) + 3) / 2) ((p - q) / 2 + 1 / 2) *
      gridG (((r : ℝ) + 3) / 2) ((p + q) / 2) := by
    unfold gridF gridG
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> apply mul_pos <;> nlinarith
  unfold gridD
  push_cast
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  norm_num

lemma slope_sites {p : ℤ × ℤ} : p ∈ gridSite (r + 3) 1 2 2 (r + 2) ↔
    p = (1, (r : ℤ) + 2) ∨ p = (1, (r : ℤ) + 4) ∨ p = (3, (r : ℤ) + 4) ∨ p = (3, (r : ℤ) + 2) ∨
      p = (3, (r : ℤ)) := by
  obtain ⟨b, c⟩ := p
  rw [mem_gridSite]
  simp only [Prod.mk.injEq]
  push_cast
  omega

end Links

/-- **Theorem 7.2 (the sharp slope)**: the spectrum of `8T` at `(s; 1/2, 1, 1, s - 1/2)`, `S = 2s ≥ 3`,
is `0, ±8x₋, ±8x₊`. -/
theorem slope_family {S : ℕ} (hS : 3 ≤ S) {μ : ℝ} :
    HasEigenvalue (toLin' (gridMatrix 2 2 S 1 2 2 (S - 1))) μ ↔
      μ = 0 ∨ (μ / 8) ^ 2 = slopeRoot 1 (S / 2) ∨ (μ / 8) ^ 2 = slopeRoot (-1) (S / 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, S = r + 3 := ⟨S - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega, hasEigenvalue_gridMatrix_iff, ← slopeRoot_eq_iff]
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨hx, hx2⟩ := slope_gridX_sq r (r + 2) (Or.inl rfl)
  obtain ⟨hy, hy2⟩ := slope_gridX_sq r (r + 4) (Or.inr rfl)
  obtain ⟨he, he2⟩ := slope_gridD_sq r 3 (r + 2) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hc, hc2⟩ := slope_gridD_sq r 3 (r + 4) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨hf, hf2⟩ := slope_gridD_sq r 1 (r + 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  set x := 2 * gridX (r + 3) 1 2 (3, (r : ℤ) + 2) with hxd
  set y := 2 * gridX (r + 3) 1 2 (3, (r : ℤ) + 4) with hyd
  set e := 2 * gridD (r + 3) 2 (r + 2) (3, (r : ℤ) + 2) with hed
  set c := 2 * gridD (r + 3) 2 (r + 2) (3, (r : ℤ) + 4) with hcd
  set f := 2 * gridD (r + 3) 2 (r + 2) (1, (r : ℤ) + 4) with hfd
  have hr3 : (r : ℝ) + 3 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have hr4 : (r : ℝ) + 4 ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr5 : (r : ℝ) + 5 ≠ 0 := by positivity
  have d1 : 4 * (((r : ℝ) + 2) / 2) ^ 2 - 1 = (r + 1) * (r + 3) := by ring
  have d2 : 4 * (((r : ℝ) + 4) / 2) ^ 2 - 1 = (r + 3) * (r + 5) := by ring
  unfold pairLinkSq gridF gridG at hx2 hy2 he2 hc2 hf2
  push_cast at hx2 hy2 he2 hc2 hf2
  have hx3 : x ^ 2 = 8 * (r + 5) * (r + 2) := by rw [hx2]; ring
  have hy3 : y ^ 2 = 8 * (r + 3) * (r + 6) := by rw [hy2]; ring
  have he3 : e ^ 2 * (r + 3) = 24 * ((r + 1) * (r + 5) * (r + 4)) := by
    rw [he2, d1]; field_simp; ring
  have hc3 : c ^ 2 * (r + 3) = 32 * ((r + 2) ^ 2 * (r + 6)) := by
    rw [hc2, d2]; field_simp; ring
  have hf3 : f ^ 2 = 8 * (r + 5) * (r + 2) := by rw [hf2, d2]; field_simp; ring
  have hfx : f * x = 8 * (r + 5) * (r + 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hf3, hx3]; ring
  have hyc : y * c = 16 * (r + 2) * (r + 6) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    refine mul_right_cancel₀ hr3 ?_
    rw [mul_pow, hy3, mul_assoc, hc3]; ring
  have hec : e ^ 2 + x ^ 2 + c ^ 2 = 16 * (4 * (r + 3) ^ 2 + 4 * (r + 3) - 17) := by
    refine mul_right_cancel₀ hr3 ?_
    rw [add_mul, add_mul, he3, hc3, hx3]; ring
  have hfin : (μ = 0 ∨ (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) -
      (f * x + y * c) ^ 2 = 0) ↔ (μ = 0 ∨ ((μ / 8) ^ 2) ^ 2 -
        (5 * (((r + 3 : ℕ) : ℝ) / 2) ^ 2 + 3 * (((r + 3 : ℕ) : ℝ) / 2) - 9 / 2) * (μ / 8) ^ 2 +
        (28 * (((r + 3 : ℕ) : ℝ) / 2) ^ 4 + 36 * (((r + 3 : ℕ) : ℝ) / 2) ^ 3 -
          29 * (((r + 3 : ℕ) : ℝ) / 2) ^ 2 - 36 * (((r + 3 : ℕ) : ℝ) / 2) + 1) / 16 = 0) := by
    refine or_congr_right ?_
    rw [hec, hf3, hy3, hfx, hyc]
    push_cast
    constructor
    · intro h
      linear_combination (1 / 4096) * h
    · intro h
      linear_combination 4096 * h
  rw [← hfin, ← five_site he hf hx hy hc]
  have op : ∀ (v : ℤ × ℤ → ℝ) (b q : ℤ), gridOp 2 2 (r + 3) 1 2 2 (r + 2) v (b, q) =
      2 * gridX (r + 3) 1 2 (b + 2, q) * v (b + 2, q) + 2 * gridX (r + 3) 1 2 (b, q) * v (b - 2, q) +
        2 * gridD (r + 3) 2 (r + 2) (b, q + 2) * v (b, q + 2) +
        2 * gridD (r + 3) 2 (r + 2) (b, q) * v (b, q - 2) := fun v b q => by
    rw [gridOp_apply]; norm_num
  constructor
  · rintro ⟨v, hv0, ⟨p, hp⟩, hv⟩
    have hz : ∀ b q : ℤ, ¬((b = 1 ∧ q = r + 2) ∨ (b = 1 ∧ q = r + 4) ∨ (b = 3 ∧ q = r + 4) ∨
        (b = 3 ∧ q = r + 2) ∨ (b = 3 ∧ q = r)) → v (b, q) = 0 := fun b q h =>
      hv0 _ (by rw [slope_sites]; simpa only [Prod.mk.injEq] using h)
    refine ⟨v (1, r + 2), v (1, r + 4), v (3, r + 4), v (3, r + 2), v (3, r), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
      by_cases hm : p ∈ gridSite (r + 3) 1 2 2 (r + 2)
      · rcases (slope_sites r).1 hm with rfl | rfl | rfl | rfl | rfl <;> contradiction
      · exact hp (hv0 p hm)
    · have h := hv (1, r + 2) ((slope_sites r).2 (by simp))
      rw [op, hz (1 - 2) _ (by omega), hz 1 (r + 2 - 2) (by omega)] at h
      norm_num [add_assoc] at h
      rw [← h]
    · have h := hv (1, r + 4) ((slope_sites r).2 (by simp))
      rw [op, hz (1 - 2) _ (by omega), hz 1 (r + 4 + 2) (by omega),
        show (r : ℤ) + 4 - 2 = r + 2 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (3, r + 4) ((slope_sites r).2 (by simp))
      rw [op, hz (3 + 2) _ (by omega), hz 3 (r + 4 + 2) (by omega),
        show (r : ℤ) + 4 - 2 = r + 2 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (3, r + 2) ((slope_sites r).2 (by simp))
      rw [op, hz (3 + 2) _ (by omega), show (r : ℤ) + 2 - 2 = r by ring,
        show (r : ℤ) + 2 + 2 = r + 4 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (3, r) ((slope_sites r).2 (by simp))
      rw [op, hz (3 + 2) _ (by omega), hz (3 - 2) _ (by omega), hz 3 (r - 2) (by omega)] at h
      norm_num at h
      rw [← h]
  · rintro ⟨A, B, C, D, E, hne, h1, h2, h3, h4, h5⟩
    obtain ⟨v, hvd⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun p => if p = (1, (r : ℤ) + 2) then A else
      if p = (1, (r : ℤ) + 4) then B else if p = (3, (r : ℤ) + 4) then C else
      if p = (3, (r : ℤ) + 2) then D else if p = (3, (r : ℤ)) then E else 0 := ⟨_, rfl⟩
    have vA : v (1, (r : ℤ) + 2) = A := by simp [hvd]
    have vB : v (1, (r : ℤ) + 4) = B := by simp [hvd]
    have vC : v (3, (r : ℤ) + 4) = C := by simp [hvd]
    have vD : v (3, (r : ℤ) + 2) = D := by simp [hvd]
    have vE : v (3, (r : ℤ)) = E := by simp [hvd]
    have hz : ∀ b q : ℤ, ¬((b = 1 ∧ q = r + 2) ∨ (b = 1 ∧ q = r + 4) ∨ (b = 3 ∧ q = r + 4) ∨
        (b = 3 ∧ q = r + 2) ∨ (b = 3 ∧ q = r)) → v (b, q) = 0 := fun b q h => by
      rw [hvd]
      simp only [Prod.mk.injEq]
      split_ifs <;> first | rfl | omega
    refine ⟨v, fun p hp => hz p.1 p.2 fun h => hp ((slope_sites r).2 ?_), ?_, ?_⟩
    · rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Prod.ext_iff, a, b]
    · rcases hne with h | h | h | h | h
      exacts [⟨_, vA.trans_ne h⟩, ⟨_, vB.trans_ne h⟩, ⟨_, vC.trans_ne h⟩, ⟨_, vD.trans_ne h⟩,
        ⟨_, vE.trans_ne h⟩]
    · intro p hp
      rcases (slope_sites r).1 hp with rfl | rfl | rfl | rfl | rfl
      · rw [op, hz (1 - 2) _ (by omega), hz 1 (r + 2 - 2) (by omega),
          show (r : ℤ) + 2 + 2 = r + 4 by ring, show (1 : ℤ) + 2 = 3 by norm_num, vA, vB, vD, ← h1]
        ring
      · rw [op, hz (1 - 2) _ (by omega), hz 1 (r + 4 + 2) (by omega),
          show (r : ℤ) + 4 - 2 = r + 2 by ring, show (1 : ℤ) + 2 = 3 by norm_num, vA, vB, vC, ← h2]
        ring
      · rw [op, hz (3 + 2) _ (by omega), hz 3 (r + 4 + 2) (by omega),
          show (r : ℤ) + 4 - 2 = r + 2 by ring, show (3 : ℤ) - 2 = 1 by norm_num, vB, vC, vD, ← h3]
        ring
      · rw [op, hz (3 + 2) _ (by omega), show (r : ℤ) + 2 - 2 = r by ring,
          show (r : ℤ) + 2 + 2 = r + 4 by ring, show (3 : ℤ) - 2 = 1 by norm_num, vA, vC, vD, vE, ← h4]
        ring
      · rw [op, hz (3 + 2) _ (by omega), hz (3 - 2) _ (by omega), hz 3 (r - 2) (by omega), vD, vE,
          ← h5]
        ring

/-- `8ν₀ = 4√(10 - 6√2)`. -/
lemma eight_slopeNu : 8 * slopeNu = 4 * √(10 - 6 * √2) := by
  unfold slopeNu
  rw [show 10 - 6 * √2 = 2 ^ 2 * ((5 - 3 * √2) / 2) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

lemma slopeNu_facts : 0 < slopeNu ∧ slopeNu ^ 2 = (5 - 3 * √2) / 2 := by
  have h2 : √2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩

/-- `ν₀ s ≤ x₋ ≤ ν₀ s + 1/4` for `s ≥ 3/2`, for the squares. -/
lemma slopeRoot_bounds {s : ℝ} (hs : 3 / 2 ≤ s) :
    (slopeNu * s) ^ 2 ≤ slopeRoot (-1) s ∧ slopeRoot (-1) s ≤ (slopeNu * s + 1 / 4) ^ 2 := by
  obtain ⟨hν, hν2⟩ := slopeNu_facts
  have h2 : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2' : 1.4142 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hν3 : 0.6 < slopeNu := by nlinarith
  unfold slopeRoot
  constructor
  · have h : 1 / 4 * (3 * s + 4) * √(8 * s ^ 2 - 12 * s + 5) ≤
        3 * √2 / 2 * s ^ 2 + 3 / 2 * s - 9 / 4 := by
      have hp : 0 ≤ 3 * √2 / 2 * s ^ 2 + 3 / 2 * s - 9 / 4 := by nlinarith
      refine abs_le_of_sq_le_sq' ?_ hp |>.2
      rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg (4 * s - 3)])]
      have e : (3 * √2 / 2 * s ^ 2 + 3 / 2 * s - 9 / 4) ^ 2 =
          9 / 2 * s ^ 4 + 9 * √2 / 2 * s ^ 3 + (9 / 4 - 27 * √2 / 4) * s ^ 2 - 27 / 4 * s + 81 / 16 := by
        linear_combination (9 / 4 * s ^ 4) * h22
      rw [e]
      have k1 : 0 ≤ (√2 - 1.4142) * s ^ 3 := mul_nonneg (by linarith) (by positivity)
      have k2 : 0 ≤ (1.41422 - √2) * s ^ 2 := mul_nonneg (by linarith) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.2 hs) (sq_nonneg s), mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]
    rw [mul_pow, hν2]
    linarith
  · have h : √2 * (2 * s - 3 / 2) ≤ √(8 * s ^ 2 - 12 * s + 5) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, h22]
      nlinarith
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / 4 * (3 * s + 4) by linarith)
    have k : 0 ≤ (slopeNu - 0.6) * s := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (√2 - 1.4142) * s := mul_nonneg (by linarith) (by linarith)
    rw [add_sq, mul_pow, hν2]
    nlinarith

/-- **Theorem 7.2**: `q_min = 8 x₋` at `(s; 1/2, 1, 1, s - 1/2)`, `s ≥ 3/2`. -/
theorem qmin_slope_family {S : ℕ} (hS : 3 ≤ S) :
    qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) = 8 * √(slopeRoot (-1) (S / 2)) := by
  have hs : (3 : ℝ) / 2 ≤ (S : ℝ) / 2 := by
    have : (3 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  have hpos : 0 < slopeRoot (-1) (S / 2) :=
    lt_of_lt_of_le (by have := slopeNu_facts.1; positivity) (slopeRoot_bounds hs).1
  have hle : slopeRoot (-1) (S / 2) ≤ slopeRoot 1 (S / 2) := by
    unfold slopeRoot
    have : 0 ≤ 1 / 4 * (3 * ((S : ℝ) / 2) + 4) * √(8 * ((S : ℝ) / 2) ^ 2 - 12 * ((S : ℝ) / 2) + 5) := by
      positivity
    linarith
  refine IsLeast.csInf_eq ⟨⟨8 * √(slopeRoot (-1) (S / 2)), ?_, by positivity,
    (abs_of_nonneg (by positivity)).symm⟩, ?_⟩
  · rw [slope_family hS]
    right; right
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sq_sqrt hpos.le]
  · rintro _ ⟨μ, hμ, h0, rfl⟩
    have h : slopeRoot (-1) (S / 2) ≤ (μ / 8) ^ 2 := by
      rcases (slope_family hS).1 hμ with h | h | h
      · exact absurd h h0
      · exact hle.trans h.ge
      · exact h.ge
    have := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)] at this
    linarith

/-- **Theorem 7.2**: `q_min = 8ν₀ s + O(1)`, with `0 ≤ q_min - 8ν₀ s ≤ 2`. -/
theorem qmin_slope_family_bounds {S : ℕ} (hS : 3 ≤ S) :
    8 * slopeNu * (S / 2) ≤ qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) ∧
      qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) ≤ 8 * slopeNu * (S / 2) + 2 := by
  have hs : (3 : ℝ) / 2 ≤ (S : ℝ) / 2 := by
    have : (3 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  obtain ⟨h1, h2⟩ := slopeRoot_bounds hs
  have hν := slopeNu_facts.1
  rw [qmin_slope_family hS]
  have k1 := Real.le_sqrt_of_sq_le h1
  have k2 := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  constructor <;> linarith

/-- **Theorem 7.2 (the slope is sharp)**: a bound `q ≥ c j₁ - C` for all positive spins has `c ≤ 8ν₀`. -/
theorem slope_le {c C : ℝ} (h : ∀ S a₂ a₃ a₄ a₅ : ℕ, 1 ≤ S → 1 ≤ a₂ → 1 ≤ a₃ → 1 ≤ a₄ → 1 ≤ a₅ →
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (c * (S / 2) - C)) :
    c ≤ 4 * √(10 - 6 * √2) := by
  rw [← eight_slopeNu]
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (C + 2) / (c - 8 * slopeNu))
  rw [div_lt_iff₀ (by linarith)] at hn
  have hS : 3 ≤ n + 3 := by omega
  have hs : (3 : ℝ) / 2 ≤ ((n + 3 : ℕ) : ℝ) / 2 := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have hpos : 0 < slopeRoot (-1) (((n + 3 : ℕ) : ℝ) / 2) :=
    lt_of_lt_of_le (by have := slopeNu_facts.1; positivity) (slopeRoot_bounds hs).1
  have he : HasEigenvalue (toLin' (gridMatrix 2 2 (n + 3) 1 2 2 (n + 3 - 1)))
      (8 * √(slopeRoot (-1) (((n + 3 : ℕ) : ℝ) / 2))) := by
    rw [slope_family hS]
    right; right
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sq_sqrt hpos.le]
  have h1 := h (n + 3) 1 2 2 (n + 3 - 1) (by omega) le_rfl (by norm_num) (by norm_num) (by omega) _ he
    (by positivity)
  rw [abs_of_nonneg (by positivity), ← qmin_slope_family hS] at h1
  have h2 := (qmin_slope_family_bounds hS).2
  push_cast at h1 h2
  nlinarith

end VolumeGap
