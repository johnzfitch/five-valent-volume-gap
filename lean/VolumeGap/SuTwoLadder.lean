/-
"The Volume Gap at Five-Valent Vertices", Section 11 and Appendix I: `T` as a `J_x(s)` ladder with a
diagonal defect, and the ladder without defect.
-/
import VolumeGap.HeronStark
import Mathlib.Analysis.Matrix.PosDef

namespace VolumeGap

open Matrix Finset

/-! ### FROZEN definitions and statements -/

/-- The link `ℓ_s(d) = √((s - d)(s + d + 1)) / 2` of `J_x` in spin `s`, between `d` and `d + 1`. -/
noncomputable def jxLink (s d : ℝ) : ℝ := √((s - d) * (s + d + 1)) / 2

/-- The `ν`-link that arrives at the upper end `p = (2b, 2c)`: `(1/2) h(b) √(G(u))` for an `X`-link and
`(1/2) h(c) √(G(u))` for a `D`-link. -/
noncomputable def nuLink (S a b : ℕ) (L u : ℝ) : ℝ := √(pairLinkSq a b L) * √(gridG (S / 2) u) / 2

/-! ### Helpers -/

lemma gridG_nonneg' {s u : ℝ} (hs : 0 ≤ s) (h : s ≤ u) : 0 ≤ gridG s u :=
  mul_nonneg (by linarith) (by linarith)

lemma nuLink_sq {S a b : ℕ} {B : ℤ} {u : ℝ} (h1 : (a : ℤ) - b ≤ B) (h2 : (b : ℤ) - a ≤ B)
    (h3 : B ≤ a + b + 2) (hu : (S : ℝ) / 2 ≤ u) :
    nuLink S a b (B / 2) u ^ 2 = 1 / 4 * (pairLinkSq a b (B / 2) * gridG (S / 2) u) := by
  unfold nuLink
  rw [div_pow, mul_pow, Real.sq_sqrt (pairLinkSq_nonneg h1 h2 h3),
    Real.sq_sqrt (gridG_nonneg' (by positivity) hu)]
  ring

/-- The `ν`-links that leave the grid from an interior diagonal vanish. -/
lemma nu_support {S a₂ a₃ a₄ a₅ : ℕ} {p r : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅)
    (hd : |p.1 - p.2| < S) (hr : r ∉ gridSite S a₂ a₃ a₄ a₅) :
    linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
      (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) p r = 0 := by
  have hP : ∀ {a b : ℕ} {B : ℤ}, ((B = (a : ℤ) - b ∨ B = (b : ℤ) - a) ∨ B = a + b + 2) →
      pairLinkSq a b (B / 2) = 0 := by
    rintro a b B ((h | h) | h) <;> subst h <;> unfold pairLinkSq <;> push_cast <;> ring
  have hG : ∀ {U : ℤ}, U = S → gridG (S / 2) ((U : ℝ) / 2) = 0 := by
    rintro U rfl; unfold gridG; push_cast; ring
  have key : ∀ {a b : ℕ} {B U : ℤ}, (((B = (a : ℤ) - b ∨ B = (b : ℤ) - a) ∨ B = a + b + 2) ∨ U = S) →
      nuLink S a b (B / 2) ((U : ℝ) / 2) = 0 := by
    rintro a b B U (h | h)
    · rw [nuLink, hP h, Real.sqrt_zero, zero_mul, zero_div]
    · rw [nuLink, hG h, Real.sqrt_zero, mul_zero, zero_div]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  rw [mem_gridSite] at hp hr
  rw [abs_lt] at hd
  dsimp only at hp hr hd
  unfold linkKernel
  dsimp only
  split_ifs with h1 h2 h3 h4
  · obtain ⟨rfl, rfl⟩ := h1
    have := @key a₂ a₃ (p1 + 2) (p1 + 2 + r2) (by omega)
    push_cast at this ⊢; exact this
  · obtain ⟨rfl, rfl⟩ := h2
    have := @key a₂ a₃ (r1 + 2) (r1 + 2 + p2) (by omega)
    push_cast at this ⊢; exact this
  · obtain ⟨rfl, rfl⟩ := h3
    have := @key a₄ a₅ (p2 + 2) (r1 + (p2 + 2)) (by omega)
    push_cast at this ⊢; exact this
  · obtain ⟨rfl, rfl⟩ := h4
    have := @key a₄ a₅ (r2 + 2) (p1 + (r2 + 2)) (by omega)
    push_cast at this ⊢; exact this
  · rfl

/-- **Proposition 11.1**, first part: every link of `T` between the diagonals `d` and `d + 1` is
`ℓ_s(d) ν`. An `X`-link arrives at the diagonal `d + 1`, a `D`-link leaves it. -/
theorem link_eq_ladder {S a₂ a₃ a₄ a₅ : ℕ} {p : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) :
    (((p.1 - 2, p.2) ∈ gridSite S a₂ a₃ a₄ a₅) → 1 / 4 * gridX S a₂ a₃ p =
      jxLink (S / 2) (((p.1 : ℝ) - p.2) / 2 - 1) * nuLink S a₂ a₃ (p.1 / 2) ((p.1 + p.2) / 2)) ∧
    (((p.1, p.2 - 2) ∈ gridSite S a₂ a₃ a₄ a₅) → 1 / 4 * gridD S a₄ a₅ p =
      jxLink (S / 2) (((p.1 : ℝ) - p.2) / 2) * nuLink S a₄ a₅ (p.2 / 2) ((p.1 + p.2) / 2)) := by
  rw [mem_gridSite] at hp
  have hr : ((p.1 - p.2 : ℤ) : ℝ) ≤ S ∧ ((p.2 - p.1 : ℤ) : ℝ) ≤ S := by
    constructor <;> exact_mod_cast (by omega : _ ≤ (S : ℤ))
  push_cast at hr
  constructor
  · intro h
    rw [mem_gridSite] at h
    have h2 : ((p.2 - (p.1 - 2) : ℤ) : ℝ) ≤ S := by exact_mod_cast h.2.2.2.1
    push_cast at h2
    have hF : 0 ≤ gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 - 1 / 2) := by unfold gridF; nlinarith
    have e : ((S : ℝ) / 2 - (((p.1 : ℝ) - p.2) / 2 - 1)) * (S / 2 + (((p.1 : ℝ) - p.2) / 2 - 1) + 1) =
        gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 - 1 / 2) := by unfold gridF; ring
    unfold gridX jxLink nuLink
    rw [e, Real.sqrt_mul hF]
    ring
  · intro _
    have hF : 0 ≤ gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 + 1 / 2) := by unfold gridF; nlinarith
    have e : ((S : ℝ) / 2 - ((p.1 : ℝ) - p.2) / 2) * (S / 2 + ((p.1 : ℝ) - p.2) / 2 + 1) =
        gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 + 1 / 2) := by unfold gridF; ring
    unfold gridD jxLink nuLink
    rw [e, Real.sqrt_mul hF]
    ring

/-- The matrix of the `ν`-links on the grid. -/
noncomputable def nuMatrix (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ := fun p q =>
  linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
    (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) p q

/-- **Proposition 11.1**, second part: on an interior diagonal `|d| < s` the matrix
`N_dᵀ N_d - N_{d-1} N_{d-1}ᵀ` is diagonal, with the entry
`(1/4)[G(u + 1) P(b + 1, c + 1) - G(u) P(b, c)]`, `P(b, c) = h₁(b)² - h₂(c)²`. -/
theorem ladder_defect {S a₂ a₃ a₄ a₅ : ℕ} {p q : gridSite S a₂ a₃ a₄ a₅}
    (hpq : (p : ℤ × ℤ).1 - (p : ℤ × ℤ).2 = (q : ℤ × ℤ).1 - (q : ℤ × ℤ).2)
    (hd : |(p : ℤ × ℤ).1 - (p : ℤ × ℤ).2| < S) :
    (∑ r : gridSite S a₂ a₃ a₄ a₅, if (r : ℤ × ℤ).1 - (r : ℤ × ℤ).2 = (p : ℤ × ℤ).1 - (p : ℤ × ℤ).2 + 2
        then nuMatrix S a₂ a₃ a₄ a₅ r p * nuMatrix S a₂ a₃ a₄ a₅ r q else 0) -
      (∑ r : gridSite S a₂ a₃ a₄ a₅, if (r : ℤ × ℤ).1 - (r : ℤ × ℤ).2 = (p : ℤ × ℤ).1 - (p : ℤ × ℤ).2 - 2
        then nuMatrix S a₂ a₃ a₄ a₅ r p * nuMatrix S a₂ a₃ a₄ a₅ r q else 0) =
    if p = q then
      let b : ℝ := (p : ℤ × ℤ).1 / 2
      let c : ℝ := (p : ℤ × ℤ).2 / 2
      1 / 4 * (gridG (S / 2) (b + c + 1) * (pairLinkSq a₂ a₃ (b + 1) - pairLinkSq a₄ a₅ (c + 1)) -
        gridG (S / 2) (b + c) * (pairLinkSq a₂ a₃ b - pairLinkSq a₄ a₅ c))
    else 0 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  dsimp only at hpq hd ⊢
  have key := gram_sub_gram (A := gridSite S a₂ a₃ a₄ a₅)
    (x := fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
    (y := fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) (p := p) (q := q)
    (fun r hr => nu_support hp hd hr) hpq.symm 1 (fun t _ => by
      dsimp only
      push_cast
      have e : ((t.1 : ℝ) + (t.2 + 2)) / 2 = (t.1 + 2 + t.2) / 2 := by ring
      unfold nuLink
      rw [e]
      ring)
  have conv : ∀ D : ℤ, (∑ r : gridSite S a₂ a₃ a₄ a₅, if (r : ℤ × ℤ).1 - (r : ℤ × ℤ).2 = D
      then nuMatrix S a₂ a₃ a₄ a₅ r ⟨p, hp⟩ * nuMatrix S a₂ a₃ a₄ a₅ r ⟨q, hq⟩ else 0) =
      ∑ r ∈ gridSite S a₂ a₃ a₄ a₅ with r.1 - r.2 = D,
        linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
          (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) r p *
        linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
          (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) r q := by
    intro D
    rw [sum_filter]
    exact Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) (fun r => if r.1 - r.2 = D then
        linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
          (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) r p *
        linkKernel (fun r => nuLink S a₂ a₃ (r.1 / 2) ((r.1 + r.2) / 2))
          (fun r => nuLink S a₄ a₅ (r.2 / 2) ((r.1 + r.2) / 2)) r q else 0)
  rw [conv, conv]
  rw [one_mul] at key
  rw [key]
  by_cases h : p = q
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [mem_gridSite] at hp
    have hu : (S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast hp.2.2.2.2.1
    have x1 := nuLink_sq (S := S) (a := a₂) (b := a₃) (B := p.1 + 2) (u := ((p.1 : ℝ) + 2 + p.2) / 2)
      (by omega) (by omega) (by omega) (by linarith)
    have x2 := nuLink_sq (S := S) (a := a₂) (b := a₃) (B := p.1) (u := ((p.1 : ℝ) + p.2) / 2)
      (by omega) (by omega) (by omega) (by linarith)
    have y1 := nuLink_sq (S := S) (a := a₄) (b := a₅) (B := p.2 + 2) (u := ((p.1 : ℝ) + (p.2 + 2)) / 2)
      (by omega) (by omega) (by omega) (by linarith)
    have y2 := nuLink_sq (S := S) (a := a₄) (b := a₅) (B := p.2) (u := ((p.1 : ℝ) + p.2) / 2)
      (by omega) (by omega) (by omega) (by linarith)
    push_cast at x1 x2 y1 y2 ⊢
    rw [x1, x2, y1, y2]
    have e1 : ((p.1 : ℝ) + 2) / 2 = p.1 / 2 + 1 := by ring
    have e2 : ((p.2 : ℝ) + 2) / 2 = p.2 / 2 + 1 := by ring
    have e3 : ((p.1 : ℝ) + 2 + p.2) / 2 = p.1 / 2 + p.2 / 2 + 1 := by ring
    have e4 : ((p.1 : ℝ) + (p.2 + 2)) / 2 = p.1 / 2 + p.2 / 2 + 1 := by ring
    have e5 : ((p.1 : ℝ) + p.2) / 2 = p.1 / 2 + p.2 / 2 := by ring
    rw [e1, e2, e3, e4, e5]
    ring
  · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right (fun h' => h (congrArg Subtype.val h'))]

/-! ### The chain of a run

On a run of the ladder `W` acts as the chain with the squared links `δ + (i + 1)(L - i)/4`, `δ ≥ 0`. A
square completed on every site of one colour class gives the bound for all `δ` at once. -/

lemma sq_add_ge {c c' P Q z z' : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : c ^ 2 * c' ^ 2 ≤ P * Q) :
    (c ^ 2 - P) * z ^ 2 + (c' ^ 2 - Q) * z' ^ 2 ≤ (c * z + c' * z') ^ 2 := by
  have h1 : |c * c' * (z * z')| ≤ √P * √Q * (|z| * |z'|) := by
    rw [abs_mul, abs_mul z]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.sqrt_mul hP]
    exact Real.abs_le_sqrt (by rw [mul_pow]; exact h)
  have h2 : 2 * (√P * √Q * (|z| * |z'|)) ≤ P * z ^ 2 + Q * z' ^ 2 := by
    have := sq_nonneg (√P * |z| - √Q * |z'|)
    have e : (√P * |z| - √Q * |z'|) ^ 2 =
        √P ^ 2 * |z| ^ 2 + √Q ^ 2 * |z'| ^ 2 - 2 * (√P * √Q * (|z| * |z'|)) := by ring
    rw [e, Real.sq_sqrt hP, Real.sq_sqrt hQ, sq_abs, sq_abs] at this
    linarith
  have h3 := neg_abs_le (c * c' * (z * z'))
  nlinarith

lemma run_sum_odd (Z : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((i : ℝ) / 4 * Z (i - 1) - ((i : ℝ) + 1) / 4 * Z (i + 1)) =
      1 / 4 * ∑ i ∈ range n, Z i - n / 4 * Z n - ((n : ℝ) + 1) / 4 * Z (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ n, Nat.add_sub_cancel]
    push_cast
    ring

lemma run_sum_even (Z : ℕ → ℝ) (L : ℝ) (h0 : Z 0 = 0) (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 * (i : ℝ) - L) / 4 * (Z (i - 1) - Z (i + 1)) =
      ∑ i ∈ range n, Z i - (2 * ((n : ℝ) - 1) - L) / 4 * Z n - (2 * (n : ℝ) - L) / 4 * Z (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ n, Nat.add_sub_cancel]
    push_cast
    ring

/-- The lower bound on the colour class that does not contain the last site. -/
lemma run_class_bound {L : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {c z : ℕ → ℝ} (hc0 : c 0 = 0) (hcL : c (L + 1) = 0)
    (hc : ∀ i < L, c (i + 1) ^ 2 = δ + ((i : ℝ) + 1) * (L - i) / 4) (hz : ∀ i, Even (i + L) → z i = 0) :
    (if Even L then 1 else 1 / 4) * ∑ i ∈ range L, z i ^ 2 ≤
      ∑ i ∈ range (L + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2 := by
  have hzL : z L = 0 := hz L ⟨L, rfl⟩
  have hsq : ∀ i, 1 ≤ i → i ≤ L → c i ^ 2 = δ + (i : ℝ) * (L - i + 1) / 4 := by
    intro i h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [hc k (by omega)]; push_cast; ring
  have hcL' : ∀ {a : ℝ}, 0 ≤ a → 0 ≤ a * z (L + 1) ^ 2 := fun h => mul_nonneg h (sq_nonneg _)
  by_cases hL : Even L
  · rw [ite_eq_left hL, one_mul]
    have hz0 : z 0 = 0 := hz 0 (by simpa using hL)
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · subst h0; simp only [range_zero, sum_empty]; exact sum_nonneg fun _ _ => sq_nonneg _
    have h := run_sum_even (fun i => z i ^ 2) L (by simp [hz0]) L
    have e : ∑ i ∈ range L, z i ^ 2 = ∑ i ∈ range (L + 1),
        ((2 * (i : ℝ) - L) / 4 * (z (i - 1) ^ 2 - z (i + 1) ^ 2) + if i = L then (L : ℝ) / 4 * z (L + 1) ^ 2 else 0) := by
      rw [sum_add_distrib, h, Finset.sum_ite_eq' , ite_eq_left (mem_range.2 (Nat.lt_succ_self L)), hzL]
      ring
    rw [e]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rcases eq_or_ne i L with rfl | hiL
    · rw [ite_eq_left rfl, hcL, zero_mul, add_zero, mul_pow, hsq i hpos le_rfl]
      nlinarith [sq_nonneg (z (i - 1)), mul_nonneg hδ (sq_nonneg (z (i - 1)))]
    rw [ite_eq_right hiL, add_zero]
    have hi' : i < L := by omega
    have hiR : (i : ℝ) + 1 ≤ L := by exact_mod_cast hi'
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0
      simp only [Nat.zero_sub, hz0, hc0, zero_mul, zero_add, mul_pow]
      rw [show c 1 ^ 2 = c (0 + 1) ^ 2 from rfl, hc 0 hpos]
      push_cast
      nlinarith [mul_nonneg hδ (sq_nonneg (z 1))]
    · have k1 := hsq i h1 hi'.le
      have k2 := hc i hi'
      have := sq_add_ge (z := z (i - 1)) (z' := z (i + 1)) (sq_nonneg (c (i + 1))) (sq_nonneg (c i))
        (mul_comm (c i ^ 2) (c (i + 1) ^ 2)).le
      refine le_trans (le_of_eq ?_) this
      rw [k1, k2]
      ring
  · rw [ite_eq_right hL]
    have hpos : 0 < L := Nat.pos_of_ne_zero fun h => hL (h ▸ Even.zero)
    have h := run_sum_odd (fun i => z i ^ 2) L
    have e : 1 / 4 * ∑ i ∈ range L, z i ^ 2 = ∑ i ∈ range (L + 1),
        ((i : ℝ) / 4 * z (i - 1) ^ 2 - ((i : ℝ) + 1) / 4 * z (i + 1) ^ 2 +
          if i = L then ((L : ℝ) + 1) / 4 * z (L + 1) ^ 2 else 0) := by
      rw [sum_add_distrib, h, Finset.sum_ite_eq', ite_eq_left (mem_range.2 (Nat.lt_succ_self L)), hzL]
      ring
    rw [e]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rcases eq_or_ne i L with rfl | hiL
    · rw [ite_eq_left rfl, hcL, zero_mul, add_zero, mul_pow, hsq i hpos le_rfl]
      nlinarith [sq_nonneg (z (i - 1)), mul_nonneg hδ (sq_nonneg (z (i - 1)))]
    rw [ite_eq_right hiL, add_zero]
    have hi' : i < L := by omega
    have hiR : (i : ℝ) + 1 ≤ L := by exact_mod_cast hi'
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0
      rw [hc0]
      push_cast
      nlinarith [sq_nonneg (z (0 + 1)), sq_nonneg (0 * z (0 - 1) + c (0 + 1) * z (0 + 1))]
    · have k1 := hsq i h1 hi'.le
      have k2 := hc i hi'
      have p1 : 0 ≤ (i : ℝ) * (L - i) / 4 := by have : (0 : ℝ) ≤ L - i := by linarith
                                                positivity
      have p2 : 0 ≤ ((L : ℝ) - i + 1) * (i + 1) / 4 := by
        have : (0 : ℝ) ≤ L - i := by linarith
        positivity
      have := sq_add_ge (c := c i) (c' := c (i + 1)) (z := z (i - 1)) (z' := z (i + 1))
        (P := δ + (i : ℝ) * (L - i) / 4) (Q := δ + ((L : ℝ) - i + 1) * (i + 1) / 4)
        (by linarith) (by linarith) (by rw [k1, k2]; nlinarith)
      refine le_trans (le_of_eq ?_) this
      rw [k1, k2]
      ring

lemma run_alternating {c v : ℕ → ℝ} {μ : ℝ} (hc0 : c 0 = 0) {L : ℕ}
    (h : ∀ i ≤ L, c i * v (i - 1) + c (i + 1) * v (i + 1) = μ * v i) :
    ∀ n ≤ L, μ * ∑ i ∈ range (n + 1), (-1) ^ i * v i ^ 2 = (-1) ^ n * (c (n + 1) * v n * v (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    have := h 0 (Nat.zero_le _)
    rw [hc0] at this
    simp only [range_one, sum_singleton, pow_zero, one_mul, zero_add] at this ⊢
    linear_combination -v 0 * this
  | succ n ih =>
    intro hn
    have h1 := h (n + 1) hn
    rw [Nat.add_sub_cancel] at h1
    rw [sum_range_succ, mul_add, ih (by omega), pow_succ]
    linear_combination (-1) ^ n * v (n + 1) * h1

theorem run_bound {L : ℕ} {δ μ : ℝ} (hδ : 0 ≤ δ) {c v : ℕ → ℝ} (hc0 : c 0 = 0) (hcL : c (L + 1) = 0)
    (hc : ∀ i < L, c (i + 1) ^ 2 = δ + ((i : ℝ) + 1) * (L - i) / 4)
    (h : ∀ i ≤ L, c i * v (i - 1) + c (i + 1) * v (i + 1) = μ * v i) (hv : v 0 ≠ 0) :
    (Odd L → 1 / 2 ≤ |μ|) ∧ (Even L → μ = 0 ∨ 1 ≤ |μ|) := by
  rcases eq_or_ne μ 0 with h0 | h0
  · refine ⟨fun hL => ?_, fun _ => Or.inl h0⟩
    exfalso
    -- the even sites carry a kernel vector that vanishes at the last site
    set z : ℕ → ℝ := fun i => if Even i then v i else 0 with hz
    have b := run_class_bound hδ hc0 hcL hc (z := z) (fun i hi => by
      have : ¬Even i := fun h' => (Nat.not_even_iff_odd.2 hL) ((Nat.even_add.1 hi).1 h')
      simp [hz, this])
    have e : ∀ i ∈ range (L + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2 = 0 := by
      intro i hi
      have h1 := h i (by have := mem_range.1 hi; omega)
      rw [h0, zero_mul] at h1
      rcases Nat.eq_zero_or_pos i with h2 | h2
      · subst h2; simp [hz, hc0]
      rcases Nat.even_or_odd i with h3 | h3
      · have a1 : ¬Even (i - 1) := by rw [Nat.even_sub h2]; simp [h3]
        have a2 : ¬Even (i + 1) := by rw [Nat.even_add_one]; simp [h3]
        simp [hz, a1, a2]
      · have a1 : Even (i - 1) := by rw [Nat.even_sub h2]; simp [Nat.not_even_iff_odd.2 h3]
        have a2 : Even (i + 1) := h3.add_one
        simp only [hz, ite_eq_left a1, ite_eq_left a2, h1]
        norm_num
    rw [sum_eq_zero e, ite_eq_right (Nat.not_even_iff_odd.2 hL)] at b
    have hLpos : 0 < L := hL.pos
    have : z 0 ^ 2 ≤ ∑ i ∈ range L, z i ^ 2 :=
      single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (mem_range.2 hLpos)
    have h4 : 0 < z 0 ^ 2 := by simp only [hz, Even.zero, ite_true]; positivity
    linarith
  · set z : ℕ → ℝ := fun i => if Even (i + L) then 0 else v i with hz
    have b := run_class_bound hδ hc0 hcL hc (z := z) (fun i hi => by simp [hz, hi])
    have alt := run_alternating hc0 h L le_rfl
    rw [hcL, zero_mul, zero_mul, mul_zero] at alt
    have alt' := (mul_eq_zero.1 alt).resolve_left h0
    have e : ∀ i ∈ range (L + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2 =
        μ ^ 2 * (if Even (i + L) then v i ^ 2 else 0) := by
      intro i hi
      have h1 := h i (by have := mem_range.1 hi; omega)
      by_cases h3 : Even (i + L)
      · have a2 : ¬Even (i + 1 + L) := by rw [show i + 1 + L = i + L + 1 by ring, Nat.even_add_one]; simp [h3]
        rw [ite_eq_left h3, ← mul_pow, ← h1]
        rcases Nat.eq_zero_or_pos i with h2 | h2
        · subst h2; simp only [hc0, hz, ite_eq_right a2, zero_mul]
        · have a1 : ¬Even (i - 1 + L) := by
            intro h'
            have := h'.add_one
            rw [show i - 1 + L + 1 = i + L by omega] at this
            exact Nat.not_even_iff_odd.2 this h3
          simp only [hz, ite_eq_right a1, ite_eq_right a2]
      · have a2 : Even (i + 1 + L) := by rw [show i + 1 + L = i + L + 1 by ring, Nat.even_add_one]; exact h3
        rw [ite_eq_right h3, mul_zero]
        rcases Nat.eq_zero_or_pos i with h2 | h2
        · subst h2; simp only [hc0, hz, ite_eq_left a2]; ring
        · have a1 : Even (i - 1 + L) := by
            by_contra h'
            have := (Nat.not_even_iff_odd.1 h').add_one
            rw [show i - 1 + L + 1 = i + L by omega] at this
            exact h3 this
          simp only [hz, ite_eq_left a1, ite_eq_left a2]; ring
    rw [sum_congr rfl e, ← mul_sum] at b
    -- the two colour classes have the same norm
    have split : ∀ i, (-1 : ℝ) ^ i * v i ^ 2 =
        (-1) ^ L * ((if Even (i + L) then v i ^ 2 else 0) - z i ^ 2) := by
      intro i
      have hs : (-1 : ℝ) ^ i = (-1) ^ L * (-1) ^ (i + L) := by
        rw [pow_add, mul_comm ((-1 : ℝ) ^ i), ← mul_assoc, ← mul_pow]; norm_num
      by_cases h3 : Even (i + L)
      · rw [hs, h3.neg_one_pow]; simp [hz, h3]
      · rw [hs, (Nat.not_even_iff_odd.1 h3).neg_one_pow]; simp [hz, h3]
    rw [sum_congr rfl fun i _ => split i, ← mul_sum, sum_sub_distrib] at alt'
    have hpm : ((-1 : ℝ) ^ L) ≠ 0 := pow_ne_zero _ (by norm_num)
    have eq := sub_eq_zero.1 ((mul_eq_zero.1 alt').resolve_left hpm)
    have hzL : z L = 0 := by simp [hz]
    have eq2 : ∑ i ∈ range (L + 1), z i ^ 2 = ∑ i ∈ range L, z i ^ 2 := by
      rw [sum_range_succ, hzL]; ring
    have pos : 0 < ∑ i ∈ range L, z i ^ 2 := by
      rw [← eq2]
      have h5 : ∑ i ∈ range (L + 1), v i ^ 2 = 2 * ∑ i ∈ range (L + 1), z i ^ 2 := by
        rw [two_mul]
        nth_rewrite 1 [← eq]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases h3 : Even (i + L) <;> simp [hz, h3]
      have h6 : v 0 ^ 2 ≤ ∑ i ∈ range (L + 1), v i ^ 2 :=
        single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (mem_range.2 (Nat.succ_pos L))
      have h7 : 0 < v 0 ^ 2 := by positivity
      linarith
    rw [eq, eq2] at b
    have b' := le_of_mul_le_mul_right b pos
    constructor
    · intro hL
      rw [ite_eq_right (Nat.not_even_iff_odd.2 hL)] at b'
      have := Real.sqrt_le_sqrt b'
      rw [Real.sqrt_sq_eq_abs] at this
      refine le_trans (le_of_eq ?_) this
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · intro hL
      rw [ite_eq_left hL] at b'
      right
      have := Real.sqrt_le_sqrt b'
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this

/-! ### The runs of the ladder -/

/-- A nonzero vector has a nonzero component along an eigenvector of a symmetric matrix. -/
lemma exists_eigenvector_not_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.IsHermitian) {x : ι → ℝ} (hx : x ≠ 0) : ∃ (e : ι → ℝ) (κ : ℝ), G *ᵥ e = κ • e ∧ x ⬝ᵥ e ≠ 0 := by
  obtain ⟨v, ev, -, hv, hP, -⟩ := exists_eigenbasis hG
  by_contra hcon
  push Not at hcon
  have h0 : x ⬝ᵥ x = 0 := by
    rw [hP x x]
    refine sum_eq_zero fun k _ => ?_
    have := hcon (v k) (ev k) (hv k)
    simp [dotProduct_comm, this]
  exact (dotProduct_self_pos hx).ne' h0

section Run

variable {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ) (A : ℕ → ℝ)

/-- The transported unit vector of a run. -/
noncomputable def runVec (e : Fin (n 0) → ℝ) : ∀ i, Fin (n i) → ℝ
  | 0 => e
  | i + 1 => (√(A i))⁻¹ • (M i *ᵥ runVec e i)

lemma dot_transpose {k l : ℕ} (B : Matrix (Fin k) (Fin l) ℝ) (x : Fin l → ℝ) (y : Fin k → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- One run of the ladder: `L = m + 1` links with the squares `A i = δ + (i + 1)(L - i)/4`. -/
theorem ladder_run {m : ℕ} {δ μ : ℝ} (hδ : 0 ≤ δ) (x : ∀ k, Fin (n k) → ℝ)
    (hA : ∀ i, A i = δ + ((i : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) - i) / 4)
    (hM : ∀ i < m, (M (i + 1))ᵀ * M (i + 1) - M i * (M i)ᵀ = (A (i + 1) - A i) • 1)
    (e : Fin (n 0) → ℝ) (he : ((M 0)ᵀ * M 0) *ᵥ e = A 0 • e) (hxe : x 0 ⬝ᵥ e ≠ 0)
    (e0 : (M 0)ᵀ *ᵥ x 1 = μ • x 0)
    (e1 : ∀ i < m, M i *ᵥ x i + (M (i + 1))ᵀ *ᵥ x (i + 2) = μ • x (i + 1))
    (e2 : ∀ w, (M m * (M m)ᵀ) *ᵥ w = A m • w → (M m *ᵥ x m) ⬝ᵥ w = μ * (x (m + 1) ⬝ᵥ w)) :
    (Odd (m + 1) → 1 / 2 ≤ |μ|) ∧ (Even (m + 1) → μ = 0 ∨ 1 ≤ |μ|) := by
  have hpos : ∀ i ≤ m, 0 < A i := by
    intro i hi
    have : (i : ℝ) ≤ m := by exact_mod_cast hi
    rw [hA]; push_cast
    have : 0 < ((i : ℝ) + 1) * ((m : ℝ) + 1 - i) := mul_pos (by positivity) (by linarith)
    linarith
  have hsq : ∀ i ≤ m, √(A i) * √(A i) = A i := fun i hi => Real.mul_self_sqrt (hpos i hi).le
  have hne : ∀ i ≤ m, √(A i) ≠ 0 := fun i hi => (Real.sqrt_pos.2 (hpos i hi)).ne'
  set E := runVec M A e with hE
  have hE1 : ∀ i, E (i + 1) = (√(A i))⁻¹ • (M i *ᵥ E i) := fun i => rfl
  have down : ∀ i ≤ m, ((M i)ᵀ * M i) *ᵥ E i = A i • E i → (M i)ᵀ *ᵥ E (i + 1) = √(A i) • E i := by
    intro i hi h
    rw [hE1, mulVec_smul, mulVec_mulVec, h, smul_smul]
    congr 1
    field_simp [hne i hi]
    rw [sq, hsq i hi]
  have gram : ∀ i ≤ m, ((M i)ᵀ * M i) *ᵥ E i = A i • E i → (M i * (M i)ᵀ) *ᵥ E (i + 1) = A i • E (i + 1) := by
    intro i hi h
    rw [← mulVec_mulVec, down i hi h, mulVec_smul, hE1, smul_smul]
    congr 1
    field_simp [hne i hi]
    rw [sq, hsq i hi]
  have up : ∀ i ≤ m, ((M i)ᵀ * M i) *ᵥ E i = A i • E i := by
    intro i
    induction i with
    | zero => intro _; exact he
    | succ i ih =>
      intro hi
      have h1 := gram i (by omega) (ih (by omega))
      have h2 := congrArg (· *ᵥ E (i + 1)) (hM i (by omega))
      simp only [sub_mulVec, smul_mulVec, one_mulVec, h1] at h2
      rw [sub_eq_iff_eq_add.1 h2, ← add_smul, sub_add_cancel]
  set c : ℕ → ℝ := fun i => if i = 0 ∨ m + 1 < i then 0 else √(A (i - 1)) with hc
  have c1 : ∀ i ≤ m, c (i + 1) = √(A i) := by
    intro i hi
    simp only [hc]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have t1 : ∀ i ≤ m, ((M i)ᵀ *ᵥ x (i + 1)) ⬝ᵥ E i = √(A i) * (x (i + 1) ⬝ᵥ E (i + 1)) := by
    intro i hi
    rw [dot_transpose, transpose_transpose, hE1, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (hne i hi), one_mul]
  have t2 : ∀ i ≤ m, (M i *ᵥ x i) ⬝ᵥ E (i + 1) = √(A i) * (x i ⬝ᵥ E i) := by
    intro i hi
    rw [dot_transpose, down i hi (up i hi), dotProduct_smul, smul_eq_mul]
  refine run_bound (L := m + 1) hδ (c := c) (v := fun i => x i ⬝ᵥ E i) (by simp [hc]) (by simp [hc])
    (fun i hi => ?_) (fun i hi => ?_) hxe
  · rw [c1 i (by omega), Real.sq_sqrt (hpos i (by omega)).le, hA]
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [c1 0 (Nat.zero_le _), ← t1 0 (Nat.zero_le _), e0, smul_dotProduct, smul_eq_mul]
      simp [hc]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel, c1 j (by omega), ← t2 j (by omega)]
    rcases Nat.lt_or_ge j m with hj | hj
    · rw [c1 (j + 1) (by omega), ← t1 (j + 1) (by omega), ← add_dotProduct, e1 j hj, smul_dotProduct,
        smul_eq_mul]
    · obtain rfl : j = m := by omega
      rw [e2 _ (gram j le_rfl (up j le_rfl))]
      simp [hc]

end Run

/-- **Theorem 11.2 (the su(2) ladder without defect)**, the bounds. The spaces `V_{-s}, …, V_s` are
`ℝ^{n 0}, …, ℝ^{n (t+1)}`, `2s = t + 1`, and `M k : V_k → V_{k+1}`. If `μ` is an eigenvalue of
`W = ∑ (M_k + M_kᵀ)`, then `|μ| ≥ 1/2` for a half-integral `s`, and `μ = 0` or `|μ| ≥ 1` for an
integral `s`. -/
theorem su_two_ladder {t : ℕ} {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ)
    (hM : ∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
      (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin (n (k + 1))) (Fin (n (k + 1))) ℝ))
    (h0 : Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)))
    (h1 : Matrix.PosSemidef (M t * (M t)ᵀ -
      (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n (t + 1))) (Fin (n (t + 1))) ℝ)))
    {μ : ℝ} {x : ∀ k, Fin (n k) → ℝ} (hx : ∃ k ≤ t + 1, x k ≠ 0)
    (e0 : (M 0)ᵀ *ᵥ x 1 = μ • x 0)
    (e1 : ∀ k < t, M k *ᵥ x k + (M (k + 1))ᵀ *ᵥ x (k + 2) = μ • x (k + 1))
    (e2 : M t *ᵥ x t = μ • x (t + 1)) :
    (Even t → 1 / 2 ≤ |μ|) ∧ (Odd t → μ = 0 ∨ 1 ≤ |μ|) := by
  classical
  have hx' : ∃ k, k ≤ t + 1 ∧ x k ≠ 0 := by obtain ⟨k, h1, h2⟩ := hx; exact ⟨k, h1, h2⟩
  obtain ⟨hk, hxk⟩ := Nat.find_spec hx'
  have hmin : ∀ k < Nat.find hx', x k = 0 := by
    intro k hk'
    have := Nat.find_min hx' hk'
    by_contra h
    exact this ⟨by omega, h⟩
  generalize Nat.find hx' = k₁ at hk hxk hmin
  have par : ∀ {L : ℕ}, (Even L ↔ Even (t + 1)) →
      ((Odd L → 1 / 2 ≤ |μ|) ∧ (Even L → μ = 0 ∨ 1 ≤ |μ|)) →
      (Even t → 1 / 2 ≤ |μ|) ∧ (Odd t → μ = 0 ∨ 1 ≤ |μ|) := by
    intro L hL h
    refine ⟨fun ht => h.1 ?_, fun ht => h.2 (hL.2 ht.add_one)⟩
    rw [← Nat.not_even_iff_odd, hL, Nat.not_even_iff_odd]
    exact ht.add_one
  rcases Nat.eq_zero_or_pos k₁ with h0' | hpos
  · -- the run starts at the lower wall
    subst h0'
    obtain ⟨e, κ, he, hxe⟩ := exists_eigenvector_not_orthogonal
      (isHermitian_conjTranspose_mul_self (M 0)) hxk
    rw [conjTranspose_eq_transpose_of_trivial] at he
    have he0 : e ≠ 0 := by rintro rfl; exact hxe (dotProduct_zero _)
    have hκ : ((t : ℝ) + 1) / 4 ≤ κ := by
      have := h0.dotProduct_mulVec_nonneg e
      rw [star_trivial, sub_mulVec, he, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sub_mul] at this
      have h2 := dotProduct_self_pos he0
      by_contra hlt
      push Not at hlt
      nlinarith
    refine par Iff.rfl (ladder_run M (fun i => κ - (t + 1) / 4 + ((i : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) - i) / 4)
      (sub_nonneg.2 hκ) x (fun i => rfl) (fun i hi => ?_) e ?_ hxe e0 e1 (fun w _ => ?_))
    · rw [hM i hi]; congr 1; push_cast; ring
    · rw [he]; congr 1; push_cast; ring
    · rw [e2, smul_dotProduct, smul_eq_mul]
  obtain ⟨j, rfl⟩ : ∃ j, k₁ = j + 1 := ⟨k₁ - 1, by omega⟩
  -- the component below the run vanishes
  have hdown : (M j)ᵀ *ᵥ x (j + 1) = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [e0, hmin 0 (by omega), smul_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := e1 i (by omega)
      rwa [hmin i (by omega), hmin (i + 1) (by omega), mulVec_zero, zero_add, smul_zero] at this
  rcases Nat.lt_or_ge j t with hj | hj
  swap
  · obtain rfl : j = t := by omega
    exfalso
    have := h1.dotProduct_mulVec_nonneg (x (j + 1))
    rw [star_trivial, sub_mulVec, ← mulVec_mulVec, hdown, mulVec_zero, smul_mulVec, one_mulVec, zero_sub,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    have h2 := dotProduct_self_pos hxk
    have h3 : 0 < ((j : ℝ) + 1) / 4 := by positivity
    nlinarith
  obtain ⟨e, κ, he, hxe⟩ := exists_eigenvector_not_orthogonal
    (isHermitian_conjTranspose_mul_self (M (j + 1))) hxk
  rw [conjTranspose_eq_transpose_of_trivial] at he
  have he0 : e ≠ 0 := by rintro rfl; exact hxe (dotProduct_zero _)
  have hκ : κ = -(((j : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2) := by
    have h2 := congrArg (fun B => x (j + 1) ⬝ᵥ (B *ᵥ e)) (hM j hj)
    simp only [sub_mulVec, smul_mulVec, one_mulVec, he, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
    rw [← mulVec_mulVec, ← transpose_transpose (M j), ← dot_transpose, transpose_transpose, hdown,
      zero_dotProduct, sub_zero] at h2
    exact mul_right_cancel₀ hxe h2
  have hκ0 : 0 ≤ κ := by
    have h2 : e ⬝ᵥ (((M (j + 1))ᵀ * M (j + 1)) *ᵥ e) = (M (j + 1) *ᵥ e) ⬝ᵥ (M (j + 1) *ᵥ e) := by
      rw [dot_transpose, mulVec_mulVec]
    rw [he, dotProduct_smul, smul_eq_mul] at h2
    have h3 : 0 ≤ (M (j + 1) *ᵥ e) ⬝ᵥ (M (j + 1) *ᵥ e) := by
      rw [← sum_sq_eq_dotProduct]; exact sum_nonneg fun _ _ => sq_nonneg _
    have h4 := dotProduct_self_pos he0
    by_contra hlt
    push Not at hlt
    nlinarith
  have hL : 2 * (j + 1) ≤ t + 1 := by
    have : 2 * ((j : ℝ) + 1) ≤ t + 1 := by rw [hκ] at hκ0; linarith
    exact_mod_cast this
  obtain ⟨L, hL'⟩ : ∃ L, t + 1 = 2 * (j + 1) + L := ⟨t + 1 - 2 * (j + 1), by omega⟩
  have hparL : Even L ↔ Even (t + 1) := by rw [hL', Nat.even_add]; simp
  have hκL : κ = (L : ℝ) / 4 := by
    have : (t : ℝ) + 1 = 2 * (j + 1) + L := by exact_mod_cast hL'
    rw [hκ, this]; ring
  have hker : ∀ {k : ℕ} {w : Fin (n k) → ℝ}, ((M k)ᵀ * M k) *ᵥ w = 0 → M k *ᵥ w = 0 := by
    intro k w hw
    by_contra hne
    have := dotProduct_self_pos hne
    rw [dot_transpose, mulVec_mulVec, hw, dotProduct_zero] at this
    exact lt_irrefl _ this
  refine par hparL ?_
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · -- a run of one site
    subst hL0
    refine ⟨fun h => absurd h (by decide), fun _ => Or.inl ?_⟩
    have h2 := e1 j hj
    rw [hmin j (by omega), mulVec_zero, zero_add] at h2
    have h3 := congrArg (· ⬝ᵥ e) h2
    simp only [smul_dotProduct, smul_eq_mul] at h3
    rw [dot_transpose, transpose_transpose, hker (by rw [he, hκL]; simp), dotProduct_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_right hxe
  · obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    refine ladder_run (n := fun i => n (j + 1 + i)) (fun i => M (j + 1 + i))
      (fun i => 0 + ((i : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) - i) / 4) le_rfl (fun i => x (j + 1 + i))
      (fun i => rfl) (fun i hi => ?_) e ?_ hxe ?_ (fun i hi => ?_) (fun w hw => ?_)
    · refine (hM (j + 1 + i) (by omega)).trans ?_
      congr 1
      have : (t : ℝ) + 1 = 2 * (j + 1) + (m + 1) := by exact_mod_cast hL'
      push_cast
      rw [this]; ring
    · refine he.trans ?_
      rw [hκL]; congr 1; push_cast; ring
    · have h2 := e1 j hj
      rwa [hmin j (by omega), mulVec_zero, zero_add] at h2
    · exact e1 (j + 1 + i) (by omega)
    · have h2 := congrArg (· ⬝ᵥ w) (e1 (j + 1 + m) (by omega))
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
      have h4 : ((M (j + 1 + m + 1))ᵀ * M (j + 1 + m + 1)) *ᵥ w = 0 := by
        have h5 := congrArg (· *ᵥ w) (hM (j + 1 + m) (by omega))
        simp only [sub_mulVec, smul_mulVec, one_mulVec] at h5
        rw [sub_eq_iff_eq_add.1 h5]
        refine (congrArg _ hw).trans ?_
        rw [← add_smul]
        have : (t : ℝ) + 1 = 2 * (j + 1) + (m + 1) := by exact_mod_cast hL'
        push_cast
        rw [this]
        convert zero_smul ℝ w using 2
        ring
      rw [dot_transpose (M (j + 1 + m + 1))ᵀ, transpose_transpose, hker h4, dotProduct_zero, add_zero] at h2
      exact h2

end VolumeGap
