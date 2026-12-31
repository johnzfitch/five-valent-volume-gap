/-
Helper for Proposition 3.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": two equal spins
`B = C ≤ 1`, by the explicit entries of `2U_z`.
-/
import ThreeSpin.FlatWide
import VolumeGap.HeronStarkKron
import VolumeGap.SharpSlopeFamily

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

section Ext

variable {b c a : ℕ} {M : ℤ}

/-- The extension of a vector on the sites by zero. -/
def rayExt (x : raySite b c a M → ℝ) (p : ℤ × ℤ) : ℝ := if h : p ∈ raySite b c a M then x ⟨p, h⟩ else 0

lemma rayExt_of_mem (x : raySite b c a M → ℝ) {p : ℤ × ℤ} (h : p ∈ raySite b c a M) :
    rayExt x p = x ⟨p, h⟩ := dite_eq_left h

lemma rayExt_of_notMem (x : raySite b c a M → ℝ) {p : ℤ × ℤ} (h : p ∉ raySite b c a M) :
    rayExt x p = 0 := dite_eq_right h

lemma pairLinkSq_end (b c : ℕ) {l : ℤ} (h : l = |(b : ℤ) - c| ∨ l = b + c + 2) :
    pairLinkSq b c ((l : ℝ) / 2) = 0 := by
  unfold pairLinkSq
  rcases h with h | h
  · have : (l : ℝ) ^ 2 = ((b : ℝ) - c) ^ 2 := by rw [h]; push_cast; exact sq_abs _
    rw [show ((l : ℝ) / 2) ^ 2 - (((b : ℝ) - c) / 2) ^ 2 = 0 by rw [div_pow, div_pow, this, sub_self]]
    simp
  · rw [h]; push_cast
    rw [show (((b : ℝ) + c) / 2 + 1) ^ 2 - (((b : ℝ) + c + 2) / 2) ^ 2 = 0 by ring]
    simp

/-- No link leaves the set of the sites. -/
lemma linkOp_eq_zero {W : ℤ × ℤ → ℝ} (hbc : (b + c) % 2 = 0)
    (hW : ∀ p, p ∉ raySite b c a M → W p = 0) {p : ℤ × ℤ} (hp : p ∉ raySite b c a M) :
    linkOp (rayX b c) (rayY a M) W p = 0 := by
  rw [mem_raySite] at hp
  have h1 : rayX b c (p.1 + 2, p.2) * W (p.1 + 2, p.2) = 0 := by
    by_cases h : (p.1 + 2, p.2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold rayX
      by_cases h2 : p.1 + 2 = |(b : ℤ) - c|
      · rw [pairLinkSq_end b c (Or.inl h2)]; simp
      · have h3 : p.1 + 2 = p.2 ∨ p.1 + 2 = -p.2 := by
          rcases abs_cases ((b : ℤ) - c) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h2 <;> omega
        have h4 : (((p.1 + 2 : ℤ) : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2 = 0 := by
          rcases h3 with h3 | h3 <;> rw [h3] <;> push_cast <;> ring
        dsimp only
        rw [h4]; simp
    · rw [hW _ h, mul_zero]
  have h2 : rayX b c p * W (p.1 - 2, p.2) = 0 := by
    by_cases h : (p.1 - 2, p.2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold rayX
      rw [pairLinkSq_end b c (Or.inr (by omega))]; simp
    · rw [hW _ h, mul_zero]
  have h3 : rayY a M (p.1, p.2 + 2) * W (p.1, p.2 + 2) = 0 := by
    by_cases h : (p.1, p.2 + 2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold rayY
      dsimp only
      have h2 : p.2 + 2 = -a - M ∨ p.1 = -(p.2 + 2) := by omega
      rcases h2 with h2 | h2
      · rw [h2]; push_cast
        rw [show (a : ℝ) / 2 + M / 2 + (-a - M) / 2 = 0 by ring]; simp
      · rw [h2]; push_cast
        rw [show (-((p.2 : ℝ) + 2) + (p.2 + 2)) / 2 = 0 by ring]; simp
    · rw [hW _ h, mul_zero]
  have h4 : rayY a M p * W (p.1, p.2 - 2) = 0 := by
    by_cases h : (p.1, p.2 - 2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold rayY
      have h2 : p.2 = a - M + 2 ∨ p.1 = p.2 - 2 := by omega
      rcases h2 with h2 | h2
      · rw [h2]; push_cast
        rw [show (a : ℝ) / 2 + 1 - M / 2 - (a - M + 2) / 2 = 0 by ring]; simp
      · rw [h2]; push_cast
        rw [show ((p.2 : ℝ) - 2 - p.2) / 2 + 1 = 0 by ring]; simp
    · rw [hW _ h, mul_zero]
  unfold linkOp
  rw [h1, h2, h3, h4]; norm_num

lemma rayMatrix_mulVec (x : raySite b c a M → ℝ) (p : raySite b c a M) :
    (rayMatrix b c a M *ᵥ x) p = linkOp (rayX b c) (rayY a M) (rayExt x) p := by
  rw [← sum_linkKernel_mul' fun q hq => rayExt_of_notMem x hq, ← sum_coe_sort (raySite b c a M)]
  exact sum_congr rfl fun q _ => by rw [rayExt_of_mem x q.2]; rfl

/-- The extension carries `2U_z` to the operator on the lattice. -/
lemma rayExt_mulVec (hbc : (b + c) % 2 = 0) (x : raySite b c a M → ℝ) :
    rayExt (rayMatrix b c a M *ᵥ x) = linkOp (rayX b c) (rayY a M) (rayExt x) := by
  funext p
  by_cases h : p ∈ raySite b c a M
  · rw [rayExt_of_mem _ h, rayMatrix_mulVec]
  · rw [rayExt_of_notMem _ h, linkOp_eq_zero hbc (fun q hq => rayExt_of_notMem x hq) h]

lemma sum_rayExt_sq (x : raySite b c a M → ℝ) :
    ∑ p, x p ^ 2 = ∑ p ∈ raySite b c a M, rayExt x p ^ 2 := by
  rw [← sum_coe_sort (raySite b c a M)]
  exact sum_congr rfl fun q _ => by rw [rayExt_of_mem x q.2]

/-- The norm over any set that carries the vector. -/
lemma sum_sq_le_of_support (x : raySite b c a M → ℝ) {T : Finset (ℤ × ℤ)}
    (hT : ∀ p, p ∉ T → rayExt x p = 0) : ∑ p, x p ^ 2 ≤ ∑ p ∈ T, rayExt x p ^ 2 := by
  classical
  rw [sum_rayExt_sq, sum_subset (subset_union_left : T ⊆ T ∪ raySite b c a M) fun p _ hp => by
    rw [hT p hp]; norm_num]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => sq_nonneg _

/-- Any set of points bounds the norm from below. -/
lemma sum_le_sum_sq (x : raySite b c a M → ℝ) (T : Finset (ℤ × ℤ)) :
    ∑ p ∈ T, rayExt x p ^ 2 ≤ ∑ p, x p ^ 2 := by
  classical
  rw [sum_rayExt_sq, sum_subset (subset_union_right : raySite b c a M ⊆ T ∪ raySite b c a M)
    fun p _ hp => by rw [rayExt_of_notMem x hp]; norm_num]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _

lemma rayExt_source {x : raySite b c a M → ℝ} (hx : ∀ p, rayCol p = true → x p = 0) {p : ℤ × ℤ}
    (h : rayExt x p ≠ 0) : p ∈ raySource b c a M := by
  by_cases hp : p ∈ raySite b c a M
  · rw [rayExt_of_mem x hp] at h
    exact mem_source (p := ⟨p, hp⟩) (Bool.eq_false_iff.2 fun h' => h (hx _ h'))
  · exact absurd (rayExt_of_notMem x hp) h

end Ext

lemma sq_rayY (a : ℕ) (M : ℤ) {p : ℤ × ℤ} (h1 : 0 ≤ (a : ℤ) + 2 - M - p.2) (h2 : 0 ≤ (a : ℤ) + M + p.2)
    (h3 : 0 ≤ p.1 + p.2) (h4 : 0 ≤ p.1 - p.2 + 2) :
    rayY a M p ^ 2 = ((a : ℝ) + 2 - M - p.2) * (a + M + p.2) / 4 * (((p.1 : ℝ) + p.2) * (p.1 - p.2 + 2) / 4) := by
  have h1 : (0 : ℝ) ≤ (a : ℝ) + 2 - M - p.2 := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ (a : ℝ) + M + p.2 := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast h3
  have h4 : (0 : ℝ) ≤ (p.1 : ℝ) - p.2 + 2 := by exact_mod_cast h4
  have e1 : ((a : ℝ) / 2 + 1 - M / 2 - p.2 / 2) * (a / 2 + M / 2 + p.2 / 2) =
      ((a : ℝ) + 2 - M - p.2) * (a + M + p.2) / 4 := by ring
  have e2 : (((p.1 : ℝ) + p.2) / 2) * ((p.1 - p.2) / 2 + 1) = ((p.1 : ℝ) + p.2) * (p.1 - p.2 + 2) / 4 := by
    ring
  unfold rayY
  rw [e1, e2, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-! ### `B = 1/2` -/

/-- One source: `‖2U_z x‖² ≥ 3 ‖x‖²`. -/
theorem small_one {a : ℕ} (ha : 1 ≤ a) {M : ℤ} {x : raySite 1 1 a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) :
    3 * ∑ p, x p ^ 2 ≤ ∑ p, (rayMatrix 1 1 a M *ᵥ x) p ^ 2 := by
  have hs : ∀ p, rayExt x p ≠ 0 → p = (2, 0) ∧ -(a : ℤ) ≤ M ∧ M ≤ a := fun p h => by
    have h1 := mem_filter.1 (rayExt_source hx h)
    rw [mem_raySite] at h1
    obtain ⟨p1, p2⟩ := p
    simp only [Prod.mk.injEq] at h1 ⊢
    push_cast at h1
    omega
  have h1 := sum_sq_le_of_support x (T := {(2, 0)}) fun p hp => by
    by_contra h; exact hp (mem_singleton.2 (hs p h).1)
  rw [sum_singleton] at h1
  have h2 := sum_le_sum_sq (rayMatrix 1 1 a M *ᵥ x) {(0, 0), (2, 2), (2, -2)}
  rw [rayExt_mulVec (by norm_num)] at h2
  have z : ∀ p, p ≠ (2, 0) → rayExt x p = 0 := fun p hp => by
    by_contra h; exact hp (hs p h).1
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  have hN0 : 0 ≤ ∑ p, (rayMatrix 1 1 a M *ᵥ x) p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ p, (rayMatrix 1 1 a M *ᵥ x) p ^ 2 = N at h2 hN0 ⊢
  simp only [linkOp] at h2
  norm_num at h2
  rw [z (-2, 0) (by decide), z (0, 2) (by decide), z (0, -2) (by decide), z (4, 2) (by decide),
    z (2, 4) (by decide), z (4, -2) (by decide), z (2, -4) (by decide)] at h2
  by_cases h0 : rayExt x (2, 0) = 0
  · rw [h0] at h1
    linarith
  · obtain ⟨-, k1, k2⟩ := hs _ h0
    have hpar : ((a : ℤ) + M) % 2 = 0 := by
      have h1 := (mem_filter.1 (rayExt_source hx h0)).1
      rw [mem_raySite] at h1
      dsimp only at h1; omega
    have e1 : rayX 1 1 (2, 0) ^ 2 = 1 := by
      unfold rayX pairLinkSq; norm_num
    have g : 0 ≤ (a : ℤ) - M ∧ 0 ≤ (a : ℤ) + M := by omega
    have e2 := sq_rayY a M (p := (2, 2)) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
    have e3 := sq_rayY a M (p := (2, 0)) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hM2 : (M : ℝ) ^ 2 ≤ a ^ 2 := by
      have : M ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
      exact_mod_cast this
    dsimp only at e2 e3
    push_cast at e2 e3
    have e4 : rayX 1 1 (2, 0) ^ 2 + rayY a M (2, 2) ^ 2 + rayY a M (2, 0) ^ 2 =
        1 + (a ^ 2 + 2 * a - (M : ℝ) ^ 2) := by rw [e1, e2, e3]; ring
    have h3 : 3 * rayExt x (2, 0) ^ 2 ≤ (rayX 1 1 (2, 0) ^ 2 + rayY a M (2, 2) ^ 2 + rayY a M (2, 0) ^ 2) *
        rayExt x (2, 0) ^ 2 := mul_le_mul_of_nonneg_right (by rw [e4]; linarith) (sq_nonneg _)
    nlinarith

/-! ### `B = 1` -/

/-- The links on the sites with `B = C = 1`. -/
lemma links_two : rayX 2 2 (2, 0) ^ 2 = 8 / 3 ∧ rayX 2 2 (4, 0) * √3 = 4 ∧ rayX 2 2 (4, 2) = 2 ∧
    rayX 2 2 (4, -2) = 2 := by
  have h3 : (0 : ℝ) ≤ 4 / 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rayX pairLinkSq
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  · unfold rayX pairLinkSq
    norm_num
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    norm_num
  all_goals
    unfold rayX pairLinkSq
    norm_num

lemma links_rayY {a : ℕ} {M : ℤ} : rayY a M (4, 2) = √3 * rayY a M (2, 2) ∧
    rayY a M (4, 0) = √3 * rayY a M (2, 0) := by
  constructor
  · unfold rayY
    dsimp only
    rw [show (((4 : ℤ) : ℝ) + (2 : ℤ)) / 2 * (((4 : ℤ) - (2 : ℤ)) / 2 + 1) =
      3 * ((((2 : ℤ) : ℝ) + (2 : ℤ)) / 2 * (((2 : ℤ) - (2 : ℤ)) / 2 + 1)) by push_cast; norm_num,
      Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
    ring
  · unfold rayY
    dsimp only
    rw [show (((4 : ℤ) : ℝ) + (0 : ℤ)) / 2 * (((4 : ℤ) - (0 : ℤ)) / 2 + 1) =
      3 * ((((2 : ℤ) : ℝ) + (0 : ℤ)) / 2 * (((2 : ℤ) - (0 : ℤ)) / 2 + 1)) by push_cast; norm_num,
      Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
    ring

/-- The sites that carry a vector on the sources. -/
lemma support_two {a : ℕ} {M : ℤ} {x : raySite 2 2 a M → ℝ} (hx : ∀ p, rayCol p = true → x p = 0)
    {p : ℤ × ℤ} (h : rayExt x p ≠ 0) : p = (2, 0) ∨ p = (4, 2) ∨ p = (4, -2) := by
  have h1 := mem_filter.1 (rayExt_source hx h)
  rw [mem_raySite] at h1
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.mk.injEq] at h1 ⊢
  push_cast at h1
  omega

/-- The quadratic form for `H ≥ 2`. -/
lemma form_two {u v w A B : ℝ} (hH : 4 ≤ A ^ 2 + B ^ 2) (h0 : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    153 / 100 * (u ^ 2 + (v ^ 2 + w ^ 2)) <
      (8 + (A ^ 2 + B ^ 2)) * u ^ 2 + 4 * (v ^ 2 + w ^ 2) + 3 * (A * v + B * w) ^ 2 +
        12 * u * (A * v + B * w) := by
  set z := A * v + B * w with hz
  set K := A ^ 2 + B ^ 2 with hK
  have hcs : z ^ 2 ≤ K * (v ^ 2 + w ^ 2) := by rw [hz, hK]; nlinarith [sq_nonneg (A * w - B * v)]
  have hK0 : 0 < K := by linarith
  by_cases hvw : v ^ 2 + w ^ 2 = 0
  · have hv : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    have hw : w = 0 := by nlinarith [sq_nonneg v, sq_nonneg w]
    have hu : u ≠ 0 := by
      rcases h0 with h | h | h
      · exact h
      · exact absurd hv h
      · exact absurd hw h
    have := sq_pos_of_ne_zero hu
    rw [hz, hv, hw]
    nlinarith
  · have hr : 0 < v ^ 2 + w ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hvw)
    -- complete the square in `u`
    set p := K + 647 / 100 with hp
    have hp0 : 0 < p := by rw [hp]; linarith
    have h1 : 0 < p * (p * u ^ 2 + 247 / 100 * (v ^ 2 + w ^ 2) + 3 * z ^ 2 + 12 * u * z) := by
      have h2 : p * (p * u ^ 2 + 247 / 100 * (v ^ 2 + w ^ 2) + 3 * z ^ 2 + 12 * u * z) =
          (p * u + 6 * z) ^ 2 + 247 / 100 * p * (v ^ 2 + w ^ 2) + (3 * p - 36) * z ^ 2 := by ring
      rw [h2]
      by_cases h3 : 0 ≤ 3 * p - 36
      · have := mul_nonneg h3 (sq_nonneg z)
        have : 0 < 247 / 100 * p * (v ^ 2 + w ^ 2) := by positivity
        nlinarith [sq_nonneg (p * u + 6 * z)]
      · push Not at h3
        have h4 : (3 * p - 36) * (K * (v ^ 2 + w ^ 2)) ≤ (3 * p - 36) * z ^ 2 :=
          mul_le_mul_of_nonpos_left hcs h3.le
        have h5 : 0 < (247 / 100 * p + (3 * p - 36) * K) * (v ^ 2 + w ^ 2) :=
          mul_pos (by rw [hp]; nlinarith) hr
        nlinarith [sq_nonneg (p * u + 6 * z)]
    have h6 := pos_of_mul_pos_right h1 hp0.le
    rw [hp] at h6
    linarith

/-- Two equal spins `1`, except `A = 1/2`, `|M| = 1/2`. -/
theorem small_two {a : ℕ} (ha : 1 ≤ a) {M : ℤ} (hne : ¬(a = 1 ∧ |M| = 1)) {x : raySite 2 2 a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) (hx0 : x ≠ 0) :
    153 / 100 * ∑ p, x p ^ 2 < ∑ p, (rayMatrix 2 2 a M *ᵥ x) p ^ 2 := by
  have z : ∀ p, p ≠ (2, 0) → p ≠ (4, 2) → p ≠ (4, -2) → rayExt x p = 0 := fun p h1 h2 h3 => by
    by_contra h; have := support_two hx h; tauto
  have h1 := sum_sq_le_of_support x (T := {(2, 0), (4, 2), (4, -2)}) fun p hp => by
    simp only [mem_insert, mem_singleton, not_or] at hp
    exact z p hp.1 hp.2.1 hp.2.2
  have h2 := sum_le_sum_sq (rayMatrix 2 2 a M *ᵥ x) {(0, 0), (2, 2), (2, -2), (4, 0)}
  rw [rayExt_mulVec (by norm_num)] at h2
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h1
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  simp only [linkOp] at h2
  norm_num at h2
  rw [z (-2, 0) (by decide) (by decide) (by decide), z (0, 2) (by decide) (by decide) (by decide),
    z (0, -2) (by decide) (by decide) (by decide), z (2, 4) (by decide) (by decide) (by decide),
    z (2, -4) (by decide) (by decide) (by decide), z (6, 0) (by decide) (by decide) (by decide)] at h2
  obtain ⟨l1, l2, l3, l4⟩ := links_two
  obtain ⟨l5, l6⟩ := links_rayY (a := a) (M := M)
  rw [l3, l4, l5, l6] at h2
  have hne0 : rayExt x (2, 0) ≠ 0 ∨ rayExt x (4, 2) ≠ 0 ∨ rayExt x (4, -2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hx0
    have h := support_two hx (p := p.1) (by rw [rayExt_of_mem x p.2]; exact hp)
    rw [Pi.zero_apply] at hp
    rw [← rayExt_of_mem x p.2] at hp
    rcases h with h | h | h <;> rw [h] at hp <;> tauto
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have l2' : rayX 2 2 (4, 0) ^ 2 = 16 / 3 := by
    have : (rayX 2 2 (4, 0) * √3) ^ 2 = 16 := by rw [l2]; norm_num
    rw [mul_pow, s3] at this; linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by norm_num)) (lt_of_lt_of_le ?_ h2)
  by_cases hu : rayExt x (2, 0) = 0
  · rw [hu]
    have hvw : 0 < rayExt x (4, 2) ^ 2 + rayExt x (4, -2) ^ 2 := by
      rcases hne0 with h | h | h
      · exact absurd hu h
      · have := sq_pos_of_ne_zero h; positivity
      · have := sq_pos_of_ne_zero h; positivity
    nlinarith [sq_nonneg (√3 * rayY a M (2, 2) * rayExt x (4, 2) + √3 * rayY a M (2, 0) * rayExt x (4, -2))]
  · have hs := (mem_filter.1 (rayExt_source hx hu)).1
    rw [mem_raySite] at hs
    dsimp only at hs
    have e2 := sq_rayY a M (p := (2, 2)) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
    have e3 := sq_rayY a M (p := (2, 0)) (by dsimp only; omega) (by dsimp only; omega) (by norm_num) (by norm_num)
    dsimp only at e2 e3
    push_cast at e2 e3
    have hH : 4 ≤ rayY a M (2, 2) ^ 2 + rayY a M (2, 0) ^ 2 := by
      have h5 : 4 ≤ (a : ℤ) ^ 2 + 2 * a - M ^ 2 := by
        have h6 : 2 ≤ a := by
          by_contra h
          exact hne ⟨by omega, by rcases abs_cases M with ⟨e, _⟩ | ⟨e, _⟩ <;> omega⟩
        have h7 : (2 : ℤ) ≤ a := by exact_mod_cast h6
        nlinarith
      have h6 : (4 : ℝ) ≤ (a : ℝ) ^ 2 + 2 * a - (M : ℝ) ^ 2 := by exact_mod_cast h5
      rw [e2, e3]; linarith
    refine lt_of_lt_of_eq (form_two hH hne0) ?_
    linear_combination (-(rayExt x (2, 0) ^ 2)) * l1 - rayExt x (2, 0) ^ 2 * l2' -
      2 * rayExt x (2, 0) * (rayY a M (2, 2) * rayExt x (4, 2) + rayY a M (2, 0) * rayExt x (4, -2)) * l2 -
      (rayY a M (2, 2) * rayExt x (4, 2) + rayY a M (2, 0) * rayExt x (4, -2)) ^ 2 * s3

end ThreeSpin
