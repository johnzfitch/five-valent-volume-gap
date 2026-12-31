/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): two equal
spins `B = C ≤ 1` for a finite second chain whose squared links are at least `0.99` of those of the
limit. The proofs follow `ThreeSpin/FlatSmall.lean`.
-/
import SharpSlope.FiniteFlat

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- The vertical link of `genMatrix` at its upper end. -/
noncomputable def genV (y : ℕ → ℝ) (a : ℕ) (M : ℤ) (p : ℤ × ℤ) : ℝ :=
  genLinkY y a M p * √((((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1))

section Ext

variable {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ}

lemma genV_eq {p q : ℤ × ℤ} (hp : p ∈ raySite b c a M) (hq : q ∈ raySite b c a M) (h1 : p.1 = q.1)
    (h2 : p.2 = q.2 + 2) : genV y a M p = √(raySq p) * genLinkY y a M p * √(raySq q) := by
  have key : (((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1) = raySq p * raySq q := by
    obtain ⟨f, e, e1, e2⟩ := ray_coords hq
    obtain ⟨f', e', f1, f2⟩ := ray_coords hp
    obtain rfl : f' = f + 1 := by omega
    obtain rfl : e = e' + 1 := by omega
    rw [raySq_of_coords e1 e2, raySq_of_coords f1 f2]
    have h3 := gam_nat_mul f
    have h4 := gam_nat_mul e'
    rw [f1, f2]
    push_cast at h3 h4 ⊢
    linear_combination (-4 * (gam ((e' : ℝ) / 2) * gam (((e' : ℝ) + 1) / 2))) * h3 -
      2 * ((f : ℝ) + 1) * h4
  unfold genV
  rw [key, Real.sqrt_mul (raySq_pos hp).le]; ring

lemma genMatrix_eq_kernel (p q : raySite b c a M) :
    genMatrix y b c a M p q = linkKernel (rayX b c) (genV y a M) p q := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  unfold genMatrix linkKernel
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [rayX_eq_DZD hq hp h1.1 h1.2]; ring
  · rw [rayX_eq_DZD hp hq h2.1 h2.2]
  · rw [genV_eq hq hp h3.1 h3.2]; ring
  · rw [genV_eq hp hq h4.1 h4.2]
  · ring

/-- No link leaves the set of the sites. -/
lemma gen_linkOp_eq_zero {W : ℤ × ℤ → ℝ} (hy1 : y (a + 1) = 0) (hbc : (b + c) % 2 = 0)
    (hW : ∀ p, p ∉ raySite b c a M → W p = 0) {p : ℤ × ℤ} (hp : p ∉ raySite b c a M) :
    linkOp (rayX b c) (genV y a M) W p = 0 := by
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
  have h3 : genV y a M (p.1, p.2 + 2) * W (p.1, p.2 + 2) = 0 := by
    by_cases h : (p.1, p.2 + 2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold genV genLinkY
      dsimp only
      have h2 : p.2 + 2 = -a - M ∨ p.1 = -(p.2 + 2) := by omega
      rcases h2 with h2 | h2
      · rw [ite_eq_left h2]; simp
      · rw [h2]; push_cast
        rw [show (-((p.2 : ℝ) + 2) + (p.2 + 2)) / 2 = 0 by ring]; simp
    · rw [hW _ h, mul_zero]
  have h4 : genV y a M p * W (p.1, p.2 - 2) = 0 := by
    by_cases h : (p.1, p.2 - 2) ∈ raySite b c a M
    · rw [mem_raySite] at h
      dsimp only at h
      refine mul_eq_zero_of_left ?_ _
      unfold genV genLinkY
      have h2 : p.2 = a - M + 2 ∨ p.1 = p.2 - 2 := by omega
      rcases h2 with h2 | h2
      · rw [show ((p.2 + a + M) / 2).toNat = a + 1 by omega, hy1]; simp
      · rw [h2]; push_cast
        rw [show ((p.2 : ℝ) - 2 - p.2) / 2 + 1 = 0 by ring]; simp
    · rw [hW _ h, mul_zero]
  unfold linkOp
  rw [h1, h2, h3, h4]; norm_num

lemma genMatrix_mulVec (x : raySite b c a M → ℝ) (p : raySite b c a M) :
    (genMatrix y b c a M *ᵥ x) p = linkOp (rayX b c) (genV y a M) (rayExt x) p := by
  rw [← sum_linkKernel_mul' fun q hq => rayExt_of_notMem x hq, ← sum_coe_sort (raySite b c a M)]
  exact sum_congr rfl fun q _ => by beta_reduce; rw [rayExt_of_mem x q.2, genMatrix_eq_kernel]

/-- The extension carries `2U_z` to the operator on the lattice. -/
lemma rayExt_genMulVec (hy1 : y (a + 1) = 0) (hbc : (b + c) % 2 = 0) (x : raySite b c a M → ℝ) :
    rayExt (genMatrix y b c a M *ᵥ x) = linkOp (rayX b c) (genV y a M) (rayExt x) := by
  funext p
  by_cases h : p ∈ raySite b c a M
  · rw [rayExt_of_mem _ h, genMatrix_mulVec]
  · rw [rayExt_of_notMem _ h, gen_linkOp_eq_zero hy1 hbc (fun q hq => rayExt_of_notMem x hq) h]

end Ext

/-- The two links at `g = 0, 1`. -/
lemma genV_sum_ge {a : ℕ} {M : ℤ} {y : ℕ → ℝ} (hy1 : y (a + 1) = 0)
    (hy2 : ∀ j ≤ a, 99 / 100 * ((j : ℝ) * (a + 1 - j)) ≤ y j ^ 2) (hpar : ((a : ℤ) + M) % 2 = 0)
    (k1 : -(a : ℤ) ≤ M) (k2 : M ≤ a) :
    99 / 100 * ((a : ℝ) ^ 2 + 2 * a - (M : ℝ) ^ 2) ≤ genV y a M (2, 2) ^ 2 + genV y a M (2, 0) ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (a : ℤ) + M = 2 * j := ⟨((a + M) / 2).toNat, by omega⟩
  have hM : (M : ℝ) = 2 * j - a := by
    have : ((a : ℝ) + M) = 2 * j := by exact_mod_cast hj
    linarith
  have hall : ∀ i ≤ a + 1, 99 / 100 * ((i : ℝ) * (a + 1 - i)) ≤ y i ^ 2 := fun i hi => by
    rcases Nat.lt_or_ge a i with h | h
    · obtain rfl : i = a + 1 := by omega
      rw [hy1]; push_cast; simp
    · exact hy2 i h
  have e1 : genV y a M (2, 2) ^ 2 = 2 * y (j + 1) ^ 2 := by
    unfold genV genLinkY
    dsimp only
    rw [ite_eq_right (by omega), show ((2 + (a : ℤ) + M) / 2).toNat = j + 1 by omega, mul_pow]
    norm_num; ring
  have e2 : 2 * (99 / 100 * ((j : ℝ) * (a + 1 - j))) ≤ genV y a M (2, 0) ^ 2 := by
    unfold genV genLinkY
    dsimp only
    split_ifs with h0
    · obtain rfl : j = 0 := by omega
      simp
    · rw [show ((0 + (a : ℤ) + M) / 2).toNat = j by omega, mul_pow]
      have := hall j (by omega)
      norm_num; linarith
  have e3 := hall (j + 1) (by omega)
  rw [e1, hM]
  push_cast at e3
  nlinarith

/-- One source: `‖2U_z x‖² ≥ 2.98 ‖x‖²`. -/
theorem gen_small_one {a : ℕ} {y : ℕ → ℝ} (hy1 : y (a + 1) = 0)
    (hy2 : ∀ j ≤ a, 99 / 100 * ((j : ℝ) * (a + 1 - j)) ≤ y j ^ 2) (ha : 1 ≤ a) {M : ℤ} {x : raySite 1 1 a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) :
    298 / 100 * ∑ p, x p ^ 2 ≤ ∑ p, (genMatrix y 1 1 a M *ᵥ x) p ^ 2 := by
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
  have h2 := sum_le_sum_sq (genMatrix y 1 1 a M *ᵥ x) {(0, 0), (2, 2), (2, -2)}
  rw [rayExt_genMulVec hy1 (by norm_num)] at h2
  have z : ∀ p, p ≠ (2, 0) → rayExt x p = 0 := fun p hp => by
    by_contra h; exact hp (hs p h).1
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  have hN0 : 0 ≤ ∑ p, (genMatrix y 1 1 a M *ᵥ x) p ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ p, (genMatrix y 1 1 a M *ᵥ x) p ^ 2 = N at h2 hN0 ⊢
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
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hM2 : (M : ℝ) ^ 2 ≤ a ^ 2 := by
      have : M ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
      exact_mod_cast this
    have hK := genV_sum_ge hy1 hy2 hpar k1 k2
    have h3 : 298 / 100 * rayExt x (2, 0) ^ 2 ≤ (rayX 1 1 (2, 0) ^ 2 + genV y a M (2, 2) ^ 2 +
        genV y a M (2, 0) ^ 2) * rayExt x (2, 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [e1]; linarith) (sq_nonneg _)
    nlinarith

lemma links_genV {y : ℕ → ℝ} {a : ℕ} {M : ℤ} : genV y a M (4, 2) = √3 * genV y a M (2, 2) ∧
    genV y a M (4, 0) = √3 * genV y a M (2, 0) := by
  constructor
  · unfold genV genLinkY
    dsimp only
    rw [show (((4 : ℤ) : ℝ) + (2 : ℤ)) / 2 * (((4 : ℤ) - (2 : ℤ)) / 2 + 1) =
      3 * ((((2 : ℤ) : ℝ) + (2 : ℤ)) / 2 * (((2 : ℤ) - (2 : ℤ)) / 2 + 1)) by push_cast; norm_num,
      Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
    ring
  · unfold genV genLinkY
    dsimp only
    rw [show (((4 : ℤ) : ℝ) + (0 : ℤ)) / 2 * (((4 : ℤ) - (0 : ℤ)) / 2 + 1) =
      3 * ((((2 : ℤ) : ℝ) + (0 : ℤ)) / 2 * (((2 : ℤ) - (0 : ℤ)) / 2 + 1)) by push_cast; norm_num,
      Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
    ring

/-- The quadratic form for `2H ≥ 3.96`. -/
lemma gen_form_two {u v w A B : ℝ} (hH : 396 / 100 ≤ A ^ 2 + B ^ 2) (h0 : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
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
theorem gen_small_two {a : ℕ} {y : ℕ → ℝ} (hy1 : y (a + 1) = 0)
    (hy2 : ∀ j ≤ a, 99 / 100 * ((j : ℝ) * (a + 1 - j)) ≤ y j ^ 2) (ha : 1 ≤ a) {M : ℤ} (hne : ¬(a = 1 ∧ |M| = 1)) {x : raySite 2 2 a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) (hx0 : x ≠ 0) :
    153 / 100 * ∑ p, x p ^ 2 < ∑ p, (genMatrix y 2 2 a M *ᵥ x) p ^ 2 := by
  have z : ∀ p, p ≠ (2, 0) → p ≠ (4, 2) → p ≠ (4, -2) → rayExt x p = 0 := fun p h1 h2 h3 => by
    by_contra h; have := support_two hx h; tauto
  have h1 := sum_sq_le_of_support x (T := {(2, 0), (4, 2), (4, -2)}) fun p hp => by
    simp only [mem_insert, mem_singleton, not_or] at hp
    exact z p hp.1 hp.2.1 hp.2.2
  have h2 := sum_le_sum_sq (genMatrix y 2 2 a M *ᵥ x) {(0, 0), (2, 2), (2, -2), (4, 0)}
  rw [rayExt_genMulVec hy1 (by norm_num)] at h2
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at h1
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  simp only [linkOp] at h2
  norm_num at h2
  rw [z (-2, 0) (by decide) (by decide) (by decide), z (0, 2) (by decide) (by decide) (by decide),
    z (0, -2) (by decide) (by decide) (by decide), z (2, 4) (by decide) (by decide) (by decide),
    z (2, -4) (by decide) (by decide) (by decide), z (6, 0) (by decide) (by decide) (by decide)] at h2
  obtain ⟨l1, l2, l3, l4⟩ := links_two
  obtain ⟨l5, l6⟩ := links_genV (y := y) (a := a) (M := M)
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
    nlinarith [sq_nonneg (√3 * genV y a M (2, 2) * rayExt x (4, 2) + √3 * genV y a M (2, 0) * rayExt x (4, -2))]
  · have hs := (mem_filter.1 (rayExt_source hx hu)).1
    rw [mem_raySite] at hs
    dsimp only at hs
    have hH : 396 / 100 ≤ genV y a M (2, 2) ^ 2 + genV y a M (2, 0) ^ 2 := by
      have h5 : 4 ≤ (a : ℤ) ^ 2 + 2 * a - M ^ 2 := by
        have h6 : 2 ≤ a := by
          by_contra h
          exact hne ⟨by omega, by rcases abs_cases M with ⟨e, _⟩ | ⟨e, _⟩ <;> omega⟩
        have h7 : (2 : ℤ) ≤ a := by exact_mod_cast h6
        nlinarith
      have h6 : (4 : ℝ) ≤ (a : ℝ) ^ 2 + 2 * a - (M : ℝ) ^ 2 := by exact_mod_cast h5
      have hK := genV_sum_ge (M := M) hy1 hy2 (by omega) (by omega) (by omega)
      linarith
    refine lt_of_lt_of_eq (gen_form_two hH hne0) ?_
    linear_combination (-(rayExt x (2, 0) ^ 2)) * l1 - rayExt x (2, 0) ^ 2 * l2' -
      2 * rayExt x (2, 0) * (genV y a M (2, 2) * rayExt x (4, 2) + genV y a M (2, 0) * rayExt x (4, -2)) * l2 -
      (genV y a M (2, 2) * rayExt x (4, 2) + genV y a M (2, 0) * rayExt x (4, -2)) ^ 2 * s3

end SharpSlope
