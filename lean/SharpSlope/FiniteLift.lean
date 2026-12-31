/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the lift to
exterior sites for a finite second chain `starkLink (a + 1) n` with `n ≥ 24 a²`, `m ≥ 2`.

* `finV`: the span of the restrictions of the exterior sites of the first row;
* `fin_lift_exists`: every vector of `finV` lifts to the exterior, with the factor `1.05`;
* `fin_lift_sq`: `ShellTestFull` for all degrees gives `1.53 < μ²`.
-/
import SharpSlope.FiniteEnds

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

section Lift

variable {a b m : ℕ} {M : ℤ} {n : ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ χ₀ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {s : ℕ → ℝ}

/-- The combination of the polynomials of the test with the coefficients `α`. -/
noncomputable def polF (a : ℕ) (s α : ℕ → ℝ) (l : Fin (a + 1)) : ℝ :=
  ∑ r ∈ range (a + 1), α r * pv s r (nd a l)

/-- The space of the two ends. -/
noncomputable def finV (hab : a < b) (m : ℕ) (M : ℤ) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (s : ℕ → ℝ) : Submodule ℝ (Fin (a + 1) → ℝ) where
  carrier := {h | ∃ α β : ℕ → ℝ, (∀ r, ¬Lo m a M r → α r = 0) ∧ (∀ r, ¬Hi m a M r → β r = 0) ∧
    ∀ l, h l = ξ (matchIx hab l) 0 * χ l 0 * polF a s α l +
      ξ (matchIx hab l) 0 * χ l (Fin.last a) * polF a s β l}
  add_mem' := by
    rintro h h' ⟨α, β, h1, h2, h3⟩ ⟨α', β', h1', h2', h3'⟩
    refine ⟨α + α', β + β', fun r hr => ?_, fun r hr => ?_, fun l => ?_⟩
    · rw [Pi.add_apply, h1 r hr, h1' r hr, add_zero]
    · rw [Pi.add_apply, h2 r hr, h2' r hr, add_zero]
    · unfold polF at *
      simp only [Pi.add_apply, add_mul, sum_add_distrib, h3, h3']; ring
  zero_mem' := ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl, fun l => by simp [polF]⟩
  smul_mem' := by
    rintro c h ⟨α, β, h1, h2, h3⟩
    refine ⟨c • α, c • β, fun r hr => ?_, fun r hr => ?_, fun l => ?_⟩
    · rw [Pi.smul_apply, h1 r hr, smul_zero]
    · rw [Pi.smul_apply, h2 r hr, smul_zero]
    · unfold polF at *
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h3]; ring

/-- A polynomial of the class of the degree `R` as a combination of those of the test. -/
lemma polF_of_opU {R : ℕ} (hR : R ≤ a) {g : Fin (a + 1) → ℝ} (hg : g ∈ opU a s R) :
    ∃ α : ℕ → ℝ, (∀ r, ¬(r ≤ R ∧ r % 2 = R % 2) → α r = 0) ∧ ∀ l, g l = polF a s α l := by
  refine Submodule.span_induction (p := fun g _ => ∃ α : ℕ → ℝ,
    (∀ r, ¬(r ≤ R ∧ r % 2 = R % 2) → α r = 0) ∧ ∀ l, g l = polF a s α l) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨r, h1, h2, rfl⟩
    refine ⟨Pi.single r 1, fun r' hr' => Pi.single_eq_of_ne (fun h => hr' (by rw [h]; exact ⟨h1, h2⟩)) _,
      fun l => ?_⟩
    simp [polF, Pi.single_apply, ite_mul, show r < a + 1 by omega]
  · exact ⟨0, fun _ _ => rfl, fun l => by simp [polF]⟩
  · rintro g g' _ _ ⟨α, h1, h2⟩ ⟨α', h1', h2'⟩
    exact ⟨α + α', fun r hr => by rw [Pi.add_apply, h1 r hr, h1' r hr, add_zero], fun l => by
      rw [Pi.add_apply, h2, h2']; simp only [polF, Pi.add_apply, add_mul, sum_add_distrib]⟩
  · rintro c g _ ⟨α, h1, h2⟩
    exact ⟨c • α, fun r hr => by rw [Pi.smul_apply, h1 r hr, smul_zero], fun l => by
      rw [Pi.smul_apply, h2]
      simp only [polF, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]⟩

/-- The restrictions of the exterior sites of the first row are in the space. -/
lemma row_mem_finV (hab : a < b) (hM : (a + M) % 2 = 0) (hn : 1 ≤ n) (hs : s 0 = 0)
    (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ)
    (j : Fin (a + 1)) (j1 : odd' m a M 0 j) (j2 : ¬Src m a M 0 j) :
    (fun l => ξ (matchIx hab l) 0 * χ l j) ∈ finV hab m M ξ χ s := by
  have hj := j.2
  have hc : (2 * (j : ℤ) + 2 * m + 2 ≤ a + M) ∨ (2 * ((a : ℤ) - j) + 2 * m + 2 ≤ a - M) := by
    unfold Src at j2; unfold odd' at j1; unfold rL idxG at j1 j2; push_cast at j1 j2; omega
  unfold odd' rL idxG at j1
  push_cast at j1
  rcases hc with hc | hc
  · obtain ⟨α, h1, h2⟩ := polF_of_opU (a := a) (s := s) (R := j) (by omega)
      (op_span (s := starkS (n + (a + 1 : ℕ)) n)
        (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _) hs j)
    refine ⟨(1 / linkProd (starkLink (a + 1) n) j) • α, 0, fun r hr => ?_, fun _ _ => rfl, fun l => ?_⟩
    · have h5 := h1 r (by intro h; apply hr; unfold Lo; omega)
      rw [Pi.smul_apply, h5, smul_zero]
    · have e := fin_entry hn hχ l j
      have h3 := h2 l
      have hL := fin_link_ne hn j
      have e0 : polF a s 0 l = 0 := by simp [polF]
      have e4 : polF a s ((1 / linkProd (starkLink (a + 1) n) j) • α) l =
          1 / linkProd (starkLink (a + 1) n) j * polF a s α l := by
        simp only [polF, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      dsimp only at h3 ⊢
      rw [e0, e4, ← h3]
      field_simp
      linear_combination ξ (matchIx hab l) 0 * e
  · have hr : ((j.rev : ℕ) : ℤ) = a - j := by rw [Fin.val_rev]; omega
    have hr2 := j.rev.2
    obtain ⟨α, h1, h2⟩ := polF_of_opU (a := a) (s := s) (R := j.rev) (by omega)
      (op_span (s := revS a n) (revS_zero a n) hs j.rev)
    refine ⟨0, (1 / linkProd (revLink a n) j.rev) • α, fun _ _ => rfl, fun r hr => ?_, fun l => ?_⟩
    · have h5 := h1 r (by intro h; apply hr; unfold Hi; omega)
      rw [Pi.smul_apply, h5, smul_zero]
    · have e := fin_entry_rev hχ l j.rev
      rw [Fin.rev_rev] at e
      have h3 := h2 l
      have hL := revLink_ne hn j.rev
      have e0 : polF a s 0 l = 0 := by simp [polF]
      have e4 : polF a s ((1 / linkProd (revLink a n) j.rev) • α) l =
          1 / linkProd (revLink a n) j.rev * polF a s α l := by
        simp only [polF, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      dsimp only at h3 ⊢
      rw [e0, e4, ← h3]
      generalize linkProd (revLink a n) j.rev = L at *
      field_simp
      linear_combination ξ (matchIx hab l) 0 * e

lemma polF_pair (w : Fin (a + 1) → ℝ) (α β : ℕ → ℝ) : ∑ l, w l * (polF a s α l * polF a s β l) =
    ∑ r ∈ range (a + 1), ∑ r' ∈ range (a + 1),
      α r * β r' * ∑ l, w l * (pv s r (nd a l) * pv s r' (nd a l)) := by
  unfold polF
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r' _ => sum_congr rfl fun l _ => by ring

/-- **The lift.** The weights of the two ends are within the factor `Θ` of multiples of the one of the
spin, and their product is a multiple of `ρ` times it. -/
theorem fin_lift_exists (hab : a < b) (hpar : a % 2 = b % 2) (hM : (a + M) % 2 = 0) (hn : 1 ≤ n)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ)
    (hχ₀ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ₀)
    {C₁ C₂ Θ κ : ℝ} {ρ : Fin (a + 1) → ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (f1 : ∀ l, C₁ * χ₀ l 0 ^ 2 ≤ χ l 0 ^ 2) (f2 : ∀ l, χ l 0 ^ 2 ≤ Θ * C₁ * χ₀ l 0 ^ 2)
    (g1 : ∀ l, C₂ * χ₀ l 0 ^ 2 ≤ χ l (Fin.last a) ^ 2)
    (g2 : ∀ l, χ l (Fin.last a) ^ 2 ≤ Θ * C₂ * χ₀ l 0 ^ 2) (hΘ : 0 ≤ Θ)
    (hκ : ∀ l, χ l 0 * χ l (Fin.last a) = κ * (ρ l * χ₀ l 0 ^ 2))
    (horth : ∀ r ≤ a, ∀ r' ≤ a, r ≠ r' → opB (fun l => sg hab ξ χ₀ l ^ 2) s r r' = 0)
    (hcr : ∀ r r', 2 * m + r + r' < a → ∑ l, sg hab ξ χ₀ l ^ 2 * ρ l *
      (pv s r (nd a l) * pv s r' (nd a l)) = 0) {W : ℝ} (hW : 0 ≤ W) {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ₀ s W r (t r)) (h : Fin (a + 1) → ℝ)
    (hh : h ∈ finV hab m M ξ χ s) : ∃ e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ,
      (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), Src m a M i j → e i j = 0) ∧
      (∀ l, ∑ i, ∑ j, e i j * (ξ (matchIx hab l) i * χ l j) = h l) ∧
      ∑ i : Fin (b + 1), ∑ j, cas m i * e i j ^ 2 ≤ Θ * W * ∑ l, h l ^ 2 := by
  obtain ⟨α, β, h1, h2, h3⟩ := hh
  set η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ := Matrix.of fun l j => χ l j.rev with hη
  have r1 := eig_orth hχ
  have c1 := eig_col_orth hχ
  have r2 : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0 := fun l l' => by
    rw [← r1 l l']
    exact Equiv.sum_comp Fin.revPerm fun j => χ l j * χ l' j
  have c2 : ∀ i j, ∑ l, η l i * η l j = if i = j then 1 else 0 := fun i j => by
    have := c1 i.rev j.rev
    simp only [Fin.rev_inj] at this
    exact this
  have hrv : ∀ j : Fin (a + 1), ((j.rev : ℕ) : ℤ) = a - j := fun j => by
    have := j.2; rw [Fin.val_rev]; omega
  have z1 : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), Src m a M i j ∨ ¬(2 * (i : ℤ) + 2 * j + 2 * m + 2 ≤ a + M) →
      endF m χ (fun l => χ l 0) t α i j = 0 := fun i j hs => by
    refine endF_off (Λ := linkProd (starkLink (a + 1) n)) (s' := starkS (n + (a + 1 : ℕ)) n) c1
      (fun l j => fin_entry hn hχ l j)
      (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _) fun r hr h4 h5 => h1 r ?_
    unfold Lo; unfold Src rL idxG at hs; omega
  have z2 : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)),
      Src m a M i j ∨ ¬(2 * (i : ℤ) + 2 * ((a : ℤ) - j) + 2 * m + 2 ≤ a - M) →
      endF m η (fun l => χ l (Fin.last a)) t β i j.rev = 0 := fun i j hs => by
    refine endF_off (Λ := linkProd (revLink a n)) (s' := revS a n) c2
      (fun l j => fin_entry_rev hχ l j) (revS_zero a n) fun r hr h4 h5 => h2 r ?_
    have := hrv j
    unfold Hi; unfold Src rL idxG at hs; omega
  refine ⟨Matrix.of fun i j => endF m χ (fun l => χ l 0) t α i j +
    endF m η (fun l => χ l (Fin.last a)) t β i j.rev, fun i j hs => ?_, fun l => ?_, ?_⟩
  · rw [of_apply, z1 i j (Or.inl hs), z2 i j (Or.inl hs), add_zero]
  · have e2 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), endF m η (fun l => χ l (Fin.last a)) t β i j.rev *
        (ξ (matchIx hab l) i * χ l j) = ∑ i : Fin (b + 1), ∑ j : Fin (a + 1),
          endF m η (fun l => χ l (Fin.last a)) t β i j * (ξ (matchIx hab l) i * η l j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, hη, of_apply]
    simp only [of_apply, add_mul, sum_add_distrib]
    rw [e2, endF_img hab hpar hξ r1 ht, endF_img hab hpar hξ r2 ht, h3]; rfl
  · have e1 : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), cas m i *
        (endF m χ (fun l => χ l 0) t α i j + endF m η (fun l => χ l (Fin.last a)) t β i j.rev) ^ 2 =
        cas m i * endF m χ (fun l => χ l 0) t α i j ^ 2 +
          cas m i * endF m η (fun l => χ l (Fin.last a)) t β i j.rev ^ 2 := fun i j => by
      have : endF m χ (fun l => χ l 0) t α i j *
          endF m η (fun l => χ l (Fin.last a)) t β i j.rev = 0 := by
        by_cases hl : 2 * (i : ℤ) + 2 * j + 2 * m + 2 ≤ a + M
        · rw [z2 i j (Or.inr (by omega)), mul_zero]
        · rw [z1 i j (Or.inr hl), zero_mul]
      linear_combination (2 * cas m i) * this
    have e2 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), cas m i *
        endF m η (fun l => χ l (Fin.last a)) t β i j.rev ^ 2 =
        ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), cas m i *
          endF m η (fun l => χ l (Fin.last a)) t β i j ^ 2 :=
      sum_congr rfl fun i _ => Equiv.sum_comp Fin.revPerm fun j : Fin (a + 1) =>
        cas m i * endF m η (fun l => χ l (Fin.last a)) t β i j ^ 2
    simp only [of_apply, e1, sum_add_distrib]
    rw [e2]
    refine (add_le_add (endF_cost hab r1 hχ₀ (mul_nonneg hΘ hC₁) f2 ht α)
      (endF_cost hab r2 hχ₀ (mul_nonneg hΘ hC₂) g2 ht β)).trans ?_
    set w : Fin (a + 1) → ℝ := fun l => sg hab ξ χ₀ l ^ 2 with hw
    have diag : ∀ γ : ℕ → ℝ, ∑ l, w l * (polF a s γ l * polF a s γ l) =
        ∑ r ∈ range (a + 1), γ r ^ 2 * opB w s r r := fun γ => by
      rw [polF_pair]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_eq_single r]
      · rw [sq]; rfl
      · intro r' hr' hne
        have := horth r (by have := mem_range.1 hr; omega) r' (by have := mem_range.1 hr'; omega)
          hne.symm
        change γ r * γ r' * opB w s r r' = 0
        rw [this, mul_zero]
      · intro h; exact absurd hr h
    have cross : ∑ l, w l * ρ l * (polF a s α l * polF a s β l) = 0 := by
      rw [polF_pair]
      refine sum_eq_zero fun r _ => sum_eq_zero fun r' _ => ?_
      by_cases hl : Lo m a M r
      · by_cases hu : Hi m a M r'
        · rw [hcr r r' (by unfold Lo at hl; unfold Hi at hu; omega), mul_zero]
        · rw [h2 _ hu]; ring
      · rw [h1 _ hl]; ring
    rw [← diag α, ← diag β]
    have low : C₁ * ∑ l, w l * (polF a s α l * polF a s α l) +
        C₂ * ∑ l, w l * (polF a s β l * polF a s β l) ≤ ∑ l, h l ^ 2 := by
      have : ∑ l, h l ^ 2 = ∑ l, ((ξ (matchIx hab l) 0 * χ l 0 * polF a s α l) ^ 2 +
          (ξ (matchIx hab l) 0 * χ l (Fin.last a) * polF a s β l) ^ 2) +
          2 * κ * ∑ l, w l * ρ l * (polF a s α l * polF a s β l) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [h3 l, hw]
        unfold sg
        linear_combination (2 * ξ (matchIx hab l) 0 ^ 2 * polF a s α l * polF a s β l) * hκ l
      rw [this, cross, mul_zero, add_zero, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      have k1 := mul_le_mul_of_nonneg_right (f1 l) (sq_nonneg (ξ (matchIx hab l) 0 * polF a s α l))
      have k2 := mul_le_mul_of_nonneg_right (g1 l) (sq_nonneg (ξ (matchIx hab l) 0 * polF a s β l))
      simp only [hw]
      unfold sg
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low (mul_nonneg hΘ hW))
    ring

/-- The basis of the finite chain, with its two ends compared with the spin `a/2`. -/
theorem fin_ends (hn : 1 ≤ n) (ha : 1 ≤ a) (hna : 24 * (a : ℝ) ^ 2 ≤ n)
    (hχ₀ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ₀)
    (hχ0 : ∀ k, 0 < χ₀ k 0 ∧ χ₀ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) {ρ : Fin (a + 1) → ℝ}
    (r2 : ∀ l j, χ₀ l j.rev = ρ l * χ₀ l j) :
    ∃ (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (C₁ C₂ κ : ℝ),
      EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ l, C₁ * χ₀ l 0 ^ 2 ≤ χ l 0 ^ 2) ∧ (∀ l, χ l 0 ^ 2 ≤ 105 / 100 * C₁ * χ₀ l 0 ^ 2) ∧
      (∀ l, C₂ * χ₀ l 0 ^ 2 ≤ χ l (Fin.last a) ^ 2) ∧
      (∀ l, χ l (Fin.last a) ^ 2 ≤ 105 / 100 * C₂ * χ₀ l 0 ^ 2) ∧
      ∀ l, χ l 0 * χ l (Fin.last a) = κ * (ρ l * χ₀ l 0 ^ 2) := by
  obtain ⟨χ, hχ, ⟨C, hC, f0⟩, C', hC', g0⟩ := fin_basis a hn
  -- the weights of the two ends
  obtain ⟨l₀, -, hl₀⟩ := exists_min_image (univ : Finset (Fin (a + 1)))
    (fun l => starkDt (a + 1) n l) univ_nonempty
  set D := starkDt (a + 1) n l₀ with hD
  have hDp : 0 < D := dt_pos hn (Nat.lt_succ_iff.1 l₀.2)
  have d1 : ∀ l : Fin (a + 1), D ≤ starkDt (a + 1) n l := fun l => hl₀ l (mem_univ l)
  have d2 : ∀ l : Fin (a + 1), starkDt (a + 1) n l ≤ 105 / 100 * D := fun l =>
    dt_ratio hn ha hna (Nat.lt_succ_iff.1 l.2) (Nat.lt_succ_iff.1 l₀.2)
  set q : ℝ := 2 ^ a / (a.factorial : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hw0 : ∀ l : Fin (a + 1), q * χ₀ l 0 ^ 2 = 1 / starkDq (a + 1) l := fun l => by
    have e : (Nat.choose a l : ℝ) * starkDq (a + 1) l = a.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 l.2)
      unfold starkDq
      rw [show a + 1 - 1 - (l : ℕ) = a - l by omega, ← mul_assoc]
      exact_mod_cast this
    have := dq_pos (a + 1) l
    rw [(hχ0 l).2, hq, ← e]
    have : (Nat.choose a l : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 l.2)).ne'
    field_simp
  have f1 : ∀ l, C * q * D * χ₀ l 0 ^ 2 ≤ χ l 0 ^ 2 := fun l => by
    have := dq_pos (a + 1) l
    calc _ = C * (D * (q * χ₀ l 0 ^ 2)) := by ring
      _ = C * (D / starkDq (a + 1) l) := by rw [hw0]; ring
      _ ≤ _ := by rw [f0]; have := d1 l; gcongr
  have f2 : ∀ l, χ l 0 ^ 2 ≤ 105 / 100 * (C * q * D) * χ₀ l 0 ^ 2 := fun l => by
    have := dq_pos (a + 1) l
    calc _ ≤ C * (105 / 100 * D / starkDq (a + 1) l) := by rw [f0]; have := d2 l; gcongr
      _ = C * (105 / 100 * D * (q * χ₀ l 0 ^ 2)) := by rw [hw0]; ring
      _ = _ := by ring
  have g1 : ∀ l, C' * q / (105 / 100 * D) * χ₀ l 0 ^ 2 ≤ χ l (Fin.last a) ^ 2 := fun l => by
    have h1 := dq_pos (a + 1) l
    have h2 := dt_pos hn (Nat.lt_succ_iff.1 l.2)
    calc _ = C' / (105 / 100 * D) * (q * χ₀ l 0 ^ 2) := by ring
      _ = C' * (1 / (starkDq (a + 1) l * (105 / 100 * D))) := by rw [hw0]; field_simp
      _ ≤ _ := by rw [g0]; have := d2 l; gcongr
  have g2 : ∀ l, χ l (Fin.last a) ^ 2 ≤ 105 / 100 * (C' * q / (105 / 100 * D)) * χ₀ l 0 ^ 2 := fun l => by
    have h1 := dq_pos (a + 1) l
    calc _ ≤ C' * (1 / (starkDq (a + 1) l * D)) := by rw [g0]; have := d1 l; gcongr
      _ = C' / D * (q * χ₀ l 0 ^ 2) := by rw [hw0]; field_simp
      _ = _ := by field_simp
  obtain ⟨κ, hκ⟩ := fin_end_product hχ hχ₀ fun i h1 h2 => (spinLink_pos h1 h2).ne'
  have hκ' : ∀ l, χ l 0 * χ l (Fin.last a) = κ * (ρ l * χ₀ l 0 ^ 2) := fun l => by
    have := r2 l 0
    rw [Fin.rev_zero] at this
    rw [hκ, this]; ring
  exact ⟨χ, C * q * D, C' * q / (105 / 100 * D), κ, hχ, by positivity, by positivity, f1, f2, g1, g2, hκ'⟩

/-- The arithmetic of the interpolation bound; `v⁸ = Δ m²`. -/
theorem fin_lift_arith (hm : 2 ≤ m) {v μ : ℝ} (hv8 : v ^ 8 = Dlt b m * m ^ 2) (hv1 : 1.92 ≤ v)
    (key : sizeP m ^ 4 * bSq m * Dlt b m ≤ ((1025 / 1000 * cp * v) ^ 2 + 1 / 4) ^ 3 *
      (1025 / 1000 * cp * v + cp) ^ 2 * μ ^ 8) : 153 / 100 < μ ^ 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : 0 < Dlt b m := by unfold Dlt; positivity
  have hcp := cp_pos
  have hcp1 := cp_lt
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hP : 1.62 * ((m : ℝ) + 1 / 4) ^ 2 ≤ sizeP m ^ 4 := by
    have h1 : 4 / Real.pi * ((m : ℝ) + 1 / 4) ≤ sizeP m ^ 2 := by
      have h2 := le_gam_sq (t := (m : ℝ)) (by positivity)
      have h3 := gam_zero_sq
      unfold sizeP
      rw [mul_pow, mul_pow, h3]
      calc 4 / Real.pi * ((m : ℝ) + 1 / 4) ≤ 4 / Real.pi * gam m ^ 2 := by gcongr
        _ = _ := by ring
    have h4 : 1.2732 ≤ 4 / Real.pi := by rw [le_div_iff₀ hpi0]; linarith
    calc 1.62 * ((m : ℝ) + 1 / 4) ^ 2 ≤ (1.2732 * (m + 1 / 4)) ^ 2 := by nlinarith
      _ ≤ (sizeP m ^ 2) ^ 2 := by
        gcongr; exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans h1
      _ = _ := by ring
  have hPB : 9.3 * (m : ℝ) ^ 2 ≤ sizeP m ^ 4 * bSq m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (by unfold bSq; positivity))
    unfold bSq
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have e : 1.62 * ((m : ℝ) + 1 / 4) ^ 2 * (3 * m - 3 / 4) ^ 2 = 14.58 * (m ^ 2 - 1 / 16) ^ 2 := by ring
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m))
      (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2), mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m)
      (by linarith : (0 : ℝ) ≤ m)) (by linarith : (0 : ℝ) ≤ (m : ℝ))) (by linarith : (0 : ℝ) ≤ (m : ℝ) - 2)]
  have lo : 9.3 * v ^ 8 ≤ sizeP m ^ 4 * bSq m * Dlt b m := by
    rw [hv8]
    have := mul_le_mul_of_nonneg_right hPB hD0.le
    linarith
  have hcps : cp ^ 2 ≤ 0.8225 := by rw [cp_sq]; have h1 := Real.pi_lt_d6; have h2 := Real.pi_pos; nlinarith
  have up : ((1025 / 1000 * cp * v) ^ 2 + 1 / 4) ^ 3 * (1025 / 1000 * cp * v + cp) ^ 2 ≤
      1.62 * v ^ 8 := by
    have u0 : 3.68 ≤ v ^ 2 := by nlinarith
    have u1 : (1025 / 1000 * cp * v) ^ 2 + 1 / 4 ≤ 0.933 * v ^ 2 := by
      have : (1025 / 1000 * cp * v) ^ 2 = 1.050625 * cp ^ 2 * v ^ 2 := by ring
      rw [this]; nlinarith
    have u2 : (1025 / 1000 * cp * v + cp) ^ 2 ≤ 1.97 * v ^ 2 := by
      have : (1025 / 1000 * cp * v + cp) ^ 2 = cp ^ 2 * (1025 / 1000 * v + 1) ^ 2 := by ring
      have h3 : 1025 / 1000 * v + 1 ≤ 1.546 * v := by linarith
      rw [this]
      calc _ ≤ 0.8225 * (1.546 * v) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith
    calc _ ≤ (0.933 * v ^ 2) ^ 3 * (1.97 * v ^ 2) := by gcongr
      _ = (0.933 ^ 3 * 1.97) * v ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  have h8 : μ ^ 8 ≤ (153 / 100) ^ 4 := by
    rw [show μ ^ 8 = (μ ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (not_lt.1 hcon) 4
  have : 9.3 * v ^ 8 ≤ 1.62 * v ^ 8 * (153 / 100) ^ 4 :=
    lo.trans (key.trans (mul_le_mul up h8 (by positivity) (by positivity)))
  nlinarith [pow_pos (by linarith : 0 < v) 8]

/-- **The test for the finite chain.** -/
theorem fin_lift_sq (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) (hm : 2 ≤ m)
    (hmb : 189 ≤ Dlt b m * (m : ℝ) ^ 2) (hna : 24 * (a : ℝ) ^ 2 ≤ n)
    (h : ∀ r ≤ a, ∃ t : ℕ → ℝ, ShellTestFull b m a r t) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix (starkLink (a + 1) n) b (b + 2 * m) a M)) μ) (hμ0 : μ ≠ 0) :
    153 / 100 < μ ^ 2 := by
  have hM := gen_parity hμ
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn : 1 ≤ n := by nlinarith
  have hD0 : 0 < Dlt b m := by unfold Dlt; positivity
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b m
  obtain ⟨χ₀, hχ₀, hχ0⟩ := inv_spin_basis a
  obtain ⟨ρ, -, r2, r3⟩ := spin_rev hχ₀ (fun k => (hχ0 k).1) ha
  obtain ⟨χ, C₁, C₂, κ, hχ, hC₁, hC₂, f1, f2, g1, g2, hκ'⟩ := fin_ends hn ha hna hχ₀ hχ0 r2
  -- `v⁸ = Δ m²`
  set v : ℝ := √√√(Dlt b m * m ^ 2) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv8 : v ^ 8 = Dlt b m * m ^ 2 := by
    rw [show v ^ 8 = ((v ^ 2) ^ 2) ^ 2 by ring, hv, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hv1 : 1.92 ≤ v := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hv0 ?_
    rw [hv8]
    exact le_trans (by norm_num) hmb
  choose! t ht using h
  set w : Fin (a + 1) → ℝ := fun l => sg hab ξ χ₀ l ^ 2 with hw
  have hwp : ∀ l, 0 < w l := fun l => pow_pos (mul_pos (hξ0 _).1 (hχ0 l).1) 2
  have hwr : ∀ l : Fin (a + 1), w l.rev = w l := fun l => by
    simp only [hw]
    rw [sg_sq hab hpar hξ0 hχ0, sg_sq hab hpar hξ0 hχ0, nd_rev, wR_neg, Fin.val_rev,
      show a + 1 - ((l : ℕ) + 1) = a - l by omega, Nat.choose_symm (by omega)]
  have hs0 : sF a b m 0 = 0 := by simp [sF, opS]
  have hnorm := norm_product (m := m) hab hpar hc hξ0 hχ0
  have hs : ∀ i, i < a → sF a b m (i + 1) * opB w (sF a b m) i i =
      opB w (sF a b m) (i + 1) (i + 1) := fun i hi => by
    have hp := op_pos (s := sF a b m) hwp (n := i) (by omega)
    have e : sF a b m (i + 1) = opB w (sF a b m) (i + 1) (i + 1) / opB w (sF a b m) i i := by
      conv_lhs => rw [sF, opS]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hnorm, hnorm]
      exact mul_div_mul_left _ _ (by positivity)
    rw [e]; field_simp
  have horth : ∀ r ≤ a, ∀ r' ≤ a, r ≠ r' → opB w (sF a b m) r r' = 0 := fun r hr r' hr' hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact op_orth hwr hs0 hs r' hr' r hlt
    · rw [opB_comm]; exact op_orth hwr hs0 hs r hr r' hlt
  have hcr : ∀ r r', 2 * m + r + r' < a → ∑ l, w l * ρ l *
      (pv (sF a b m) r (nd a l) * pv (sF a b m) r' (nd a l)) = 0 := fun r r' hrr => by
    have := op_cross (b := b) (sF a b m) (sF a b m) hrr
    rw [← mul_zero (c / 2 ^ a * ρ 0), ← this, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [hw]
    rw [sg_sq hab hpar hξ0 hχ0, r3 l]; ring
  have hcp := cp_pos
  have hcp1 := cp_lt
  have hlift : ∀ r ≤ a, LiftData hab m ξ χ₀ (sF a b m) (Dlt b m * v ^ 2) r (t r) := fun r hr =>
    lift_of_test hab hpar hξ hc hξ0 hχ₀ hχ0 (by positivity) hD0.le
      (by rw [← hv8]; ring) hr (ht r hr)
  have key := gen_interp (M := M) hab hpar (by omega) hξ (fun k => (hξ0 k).1.ne') hχ
    (L := 1025 / 1000 * cp * v) (by positivity) (fun ψ₀ hψ₀ => by
      obtain ⟨h, h1, h2⟩ := gen_lift_data hab hpar (by omega) hξ (fun k => (hξ0 k).1.ne') hχ
        (finV hab m M ξ χ (sF a b m)) (row_mem_finV hab hM hn hs0 hχ)
        (W := 105 / 100 * (Dlt b m * v ^ 2)) (by positivity)
        (fin_lift_exists hab hpar hM hn hξ hχ hχ₀ hC₁ hC₂ f1 f2 g1 g2
          (by norm_num) hκ' horth hcr (by positivity) hlift) ψ₀ hψ₀
      refine ⟨h, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _))⟩
      have e : cp ^ 2 * (105 / 100 * (Dlt b m * v ^ 2)) / Dlt b m = 105 / 100 * (cp * v) ^ 2 := by
        field_simp
      rw [e]
      nlinarith [sq_nonneg (cp * v)]) hμ hμ0
  exact fin_lift_arith hm hv8 hv1 key

end Lift

end SharpSlope
