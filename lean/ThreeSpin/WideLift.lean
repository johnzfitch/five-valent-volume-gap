/-
Helper for Lemma 6.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": the lift of the
polynomials of the test to exterior sites.

* `tri_sum`: a sum over the rectangle by the degrees `i + j`;
* `LiftData`: the test at one degree in the normalisation of the two chains;
* `lift_exists`: every vector of the span of the two ends lifts to the exterior.
-/
import ThreeSpin.WideShell
import ThreeSpin.InverseDual

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

lemma tri_sum {a b : ℕ} (hab : a < b) (G : ℕ → ℕ → ℝ) (h0 : ∀ i j, a < i + j → G i j = 0) :
    ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), G i j =
      ∑ r ∈ range (a + 1), ∑ i ∈ range (r + 1), G i (r - i) := by
  rw [sum_congr rfl fun (i : Fin (b + 1)) _ => Fin.sum_univ_eq_sum_range (fun j => G i j) (a + 1),
    Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (a + 1), G i j) (b + 1), ← sum_product',
    sum_sigma', ← sum_filter_of_ne (p := fun q : ℕ × ℕ => q.1 + q.2 ≤ a) fun q _ hq => by
      by_contra h; exact hq (h0 _ _ (not_le.1 h))]
  refine sum_nbij' (fun q => ⟨q.1 + q.2, q.1⟩) (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_product, mem_range, mem_sigma] at hq ⊢; omega
  · intro q hq; simp only [mem_filter, mem_product, mem_range, mem_sigma] at hq ⊢; omega
  · intro q _; simp
  · rintro ⟨r, i⟩ hq
    simp only [mem_range, mem_sigma] at hq
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · intro q _; simp

/-- The degrees of the lower end. -/
def Lo (m a : ℕ) (M : ℤ) (r : ℕ) : Prop :=
  r ≤ a ∧ 2 * (r : ℤ) + 2 * m + 2 ≤ a + M ∧ ((m : ℤ) + r - (a + M) / 2) % 2 = 1

/-- The degrees of the upper end. -/
def Hi (m a : ℕ) (M : ℤ) (r : ℕ) : Prop :=
  r ≤ a ∧ 2 * (r : ℤ) + 2 * m + 2 ≤ a - M ∧ ((m : ℤ) + a - r - (a + M) / 2) % 2 = 1

section Lift

variable {a b m : ℕ} {M : ℤ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

/-- The squared links of the first chain. -/
noncomputable abbrev sX (b m : ℕ) : ℕ → ℝ := starkS ((m : ℝ) + (b + 1 : ℕ)) m

/-- The product of the links of the first chain. -/
noncomputable abbrev LX (b m i : ℕ) : ℝ := linkProd (starkLink (b + 1) m) i

/-- The product of the links of the second chain. -/
noncomputable abbrev LY (a j : ℕ) : ℝ := linkProd (spinLink a) j

/-- The first entries of the kernel vectors. -/
noncomputable def sg (hab : a < b) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (l : Fin (a + 1)) : ℝ :=
  ξ (matchIx hab l) 0 * χ l 0

/-- The space of the two ends. -/
noncomputable def endV (hab : a < b) (m : ℕ) (M : ℤ) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (ρ : Fin (a + 1) → ℝ) (s : ℕ → ℝ) :
    Submodule ℝ (Fin (a + 1) → ℝ) where
  carrier := {h | ∃ α β : ℕ → ℝ, (∀ r, ¬Lo m a M r → α r = 0) ∧ (∀ r, ¬Hi m a M r → β r = 0) ∧
    ∀ l, h l = sg hab ξ χ l * (∑ r ∈ range (a + 1), α r * pv s r (nd a l) +
      ρ l * ∑ r ∈ range (a + 1), β r * pv s r (nd a l))}
  add_mem' := by
    rintro h h' ⟨α, β, h1, h2, h3⟩ ⟨α', β', h1', h2', h3'⟩
    refine ⟨α + α', β + β', fun r hr => ?_, fun r hr => ?_, fun l => ?_⟩
    · rw [Pi.add_apply, h1 r hr, h1' r hr, add_zero]
    · rw [Pi.add_apply, h2 r hr, h2' r hr, add_zero]
    · simp only [Pi.add_apply, add_mul, sum_add_distrib, h3, h3']; ring
  zero_mem' := ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl, fun l => by simp⟩
  smul_mem' := by
    rintro c h ⟨α, β, h1, h2, h3⟩
    refine ⟨c • α, c • β, fun r hr => ?_, fun r hr => ?_, fun l => ?_⟩
    · rw [Pi.smul_apply, h1 r hr, smul_zero]
    · rw [Pi.smul_apply, h2 r hr, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h3]; ring

variable {ρ : Fin (a + 1) → ℝ} {s : ℕ → ℝ}

/-- The restrictions of the exterior sites of the first row are in the space. -/
lemma row_mem_endV (hab : a < b) (hM : (a + M) % 2 = 0) (hs : s 0 = 0)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (hρ : ∀ l j, χ l j.rev = ρ l * χ l j) (j : Fin (a + 1)) (j1 : odd' m a M 0 j)
    (j2 : ¬Src m a M 0 j) : (fun l => ξ (matchIx hab l) 0 * χ l j) ∈ endV hab m M ξ χ ρ s := by
  have hj := j.2
  have hc : (2 * (j : ℤ) + 2 * m + 2 ≤ a + M) ∨ (2 * ((a : ℤ) - j) + 2 * m + 2 ≤ a - M) := by
    unfold Src at j2; unfold odd' at j1; unfold rL idxG at j1 j2; push_cast at j1 j2; omega
  unfold odd' rL idxG at j1
  push_cast at j1
  have entry : ∀ (j : Fin (a + 1)) l, χ l j = χ l 0 * pv (spinS a) j (nd a l) / LY a j :=
    fun j l => by rw [eq_div_iff (spin_link_ne j)]; exact spin_entry hχ l j
  rcases hc with hc | hc
  · have key : ∀ f ∈ opU a s j, (fun l => sg hab ξ χ l * f l) ∈ endV hab m M ξ χ ρ s := by
      intro f hf
      refine Submodule.span_induction
        (p := fun f _ => (fun l => sg hab ξ χ l * f l) ∈ endV hab m M ξ χ ρ s) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨r, h1, h2, rfl⟩
        refine ⟨Pi.single r 1, 0, fun r' hr' => ?_, fun _ _ => rfl, fun l => ?_⟩
        · refine Pi.single_eq_of_ne (fun h => hr' ?_) _
          rw [h]; unfold Lo; omega
        · simp [Pi.single_apply, ite_mul, show r < a + 1 by omega]
      · convert Submodule.zero_mem (endV hab m M ξ χ ρ s) using 1; funext l; simp
      · intro f g _ _ hf hg
        convert Submodule.add_mem _ hf hg using 1; funext l; simp [mul_add]
      · intro c f _ hf
        convert Submodule.smul_mem _ c hf using 1; funext l; simp [mul_left_comm]
    have := Submodule.smul_mem _ (1 / LY a j) (key _ (op_span (s := spinS a) spinS_zero hs j))
    convert this using 1
    funext l
    rw [entry j l, Pi.smul_apply, smul_eq_mul]; unfold sg; ring
  · have hr : ((j.rev : ℕ) : ℤ) = a - j := by rw [Fin.val_rev]; omega
    have key : ∀ f ∈ opU a s j.rev, (fun l => sg hab ξ χ l * (ρ l * f l)) ∈ endV hab m M ξ χ ρ s := by
      intro f hf
      refine Submodule.span_induction
        (p := fun f _ => (fun l => sg hab ξ χ l * (ρ l * f l)) ∈ endV hab m M ξ χ ρ s)
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨r, h1, h2, rfl⟩
        have hr2 := j.rev.2
        refine ⟨0, Pi.single r 1, fun _ _ => rfl, fun r' hr' => ?_, fun l => ?_⟩
        · refine Pi.single_eq_of_ne (fun h => hr' ?_) _
          rw [h]; unfold Hi; omega
        · simp [Pi.single_apply, ite_mul, show r < a + 1 by omega]
      · convert Submodule.zero_mem (endV hab m M ξ χ ρ s) using 1; funext l; simp
      · intro f g _ _ hf hg
        convert Submodule.add_mem _ hf hg using 1; funext l; simp [mul_add]
      · intro c f _ hf
        convert Submodule.smul_mem _ c hf using 1; funext l; simp [mul_left_comm]
    have := Submodule.smul_mem _ (1 / LY a j.rev)
      (key _ (op_span (s := spinS a) spinS_zero hs j.rev))
    convert this using 1
    funext l
    have e := hρ l j.rev
    rw [Fin.rev_rev] at e
    rw [e, entry j.rev l, Pi.smul_apply, smul_eq_mul]; unfold sg; ring

/-- The test at the degree `r` in the normalisation of the chains. -/
def LiftData (hab : a < b) (m : ℕ) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (s : ℕ → ℝ) (W : ℝ) (r : ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ l : Fin (a + 1), pv s r (nd a l) = ∑ i ∈ range (r + 1), t i *
    (pv (sX b m) i (nd a l) * pv (spinS a) (r - i) (nd a l))) ∧
  ∑ i ∈ range (r + 1), cas m i * t i ^ 2 * (LX b m i ^ 2 * LY a (r - i) ^ 2) ≤
    W * opB (fun l => sg hab ξ χ l ^ 2) s r r

/-- One end of the lift. -/
noncomputable def endE (b m a : ℕ) (t : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + j ≤ a then α (i + j) * (-1) ^ i * t (i + j) i * (LX b m i * LY a j) else 0

lemma endE_img (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ) {W : ℝ} {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ s W r (t r)) (α : ℕ → ℝ) (l : Fin (a + 1)) :
    ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), endE b m a t α i j * (ξ (matchIx hab l) i * χ l j) =
      sg hab ξ χ l * ∑ r ∈ range (a + 1), α r * pv s r (nd a l) := by
  set P : ℕ → ℝ := fun i => pv (sX b m) i (nd a l)
  set Q : ℕ → ℝ := fun j => pv (spinS a) j (nd a l)
  have e : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), endE b m a t α i j *
      (ξ (matchIx hab l) i * χ l j) = (fun i j : ℕ => if i + j ≤ a then
        sg hab ξ χ l * (α (i + j) * (t (i + j) i * (P i * Q j))) else 0) i j := fun i j => by
    have h1 := stark_entry hξ (matchIx hab l) i
    rw [nd_matchIx hab hpar, pv_neg] at h1
    have h2 := spin_entry hχ l j
    unfold endE sg
    dsimp only
    split_ifs
    · have : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
      calc _ = α (i + j) * (-1) ^ (i : ℕ) * t (i + j) i *
            ((ξ (matchIx hab l) i * LX b m i) * (χ l j * LY a j)) := by ring
        _ = _ := by
          rw [h1, h2]
          linear_combination (α (i + j) * t (i + j) i * ξ (matchIx hab l) 0 * χ l 0 * P i * Q j) * this
    · ring
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  refine (tri_sum hab (fun i j : ℕ => if i + j ≤ a then
    sg hab ξ χ l * (α (i + j) * (t (i + j) i * (P i * Q j))) else 0) fun i j h => by
      rw [ite_eq_right (by omega)]).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [(ht r (by have := mem_range.1 hr; omega)).1 l, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h1 := mem_range.1 hr; have h2 := mem_range.1 hi
  rw [ite_eq_left (by omega), Nat.add_sub_cancel' (by omega)]

lemma endE_cost (hab : a < b) {W : ℝ} {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ s W r (t r)) (α : ℕ → ℝ) :
    ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), cas m i * endE b m a t α i j ^ 2 ≤
      W * ∑ r ∈ range (a + 1), α r ^ 2 * opB (fun l => sg hab ξ χ l ^ 2) s r r := by
  rw [tri_sum hab (fun i j => cas m i * endE b m a t α i j ^ 2) fun i j h => by
    unfold endE; rw [ite_eq_right (by omega)]; ring, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have h1 := mem_range.1 hr
  have := mul_le_mul_of_nonneg_left (ht r (by omega)).2 (sq_nonneg (α r))
  rw [mul_sum] at this
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (this.trans (le_of_eq (by ring)))
  have h2 := mem_range.1 hi
  unfold endE
  rw [ite_eq_left (by omega), Nat.add_sub_cancel' (by omega)]
  have : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination (cas m i * α r ^ 2 * t r i ^ 2 * (LX b m i * LY a (r - i)) ^ 2) * this

/-- **The lift.** -/
theorem lift_exists (hab : a < b) (hpar : a % 2 = b % 2) (hM : (a + M) % 2 = 0)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (hρ2 : ∀ l, ρ l ^ 2 = 1) (hρ : ∀ l j, χ l j.rev = ρ l * χ l j)
    (horth : ∀ r ≤ a, ∀ r' ≤ a, r ≠ r' → opB (fun l => sg hab ξ χ l ^ 2) s r r' = 0)
    (hcr : ∀ r r', 2 * m + r + r' < a → ∑ l, sg hab ξ χ l ^ 2 * ρ l *
      (pv s r (nd a l) * pv s r' (nd a l)) = 0) {W : ℝ} {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ s W r (t r)) (h : Fin (a + 1) → ℝ)
    (hh : h ∈ endV hab m M ξ χ ρ s) : ∃ e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ,
      (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), Src m a M i j → e i j = 0) ∧
      (∀ l, ∑ i, ∑ j, e i j * (ξ (matchIx hab l) i * χ l j) = h l) ∧
      ∑ i : Fin (b + 1), ∑ j, cas m i * e i j ^ 2 ≤ W * ∑ l, h l ^ 2 := by
  obtain ⟨α, β, h1, h2, h3⟩ := hh
  have z1 : ∀ i j : ℕ, ¬Lo m a M (i + j) → endE b m a t α i j = 0 := fun i j hn => by
    unfold endE; rw [h1 _ hn]; simp
  have z2 : ∀ i j : ℕ, ¬Hi m a M (i + j) → endE b m a t β i j = 0 := fun i j hn => by
    unfold endE; rw [h2 _ hn]; simp
  have hrv : ∀ j : Fin (a + 1), ((j.rev : ℕ) : ℤ) = a - j := fun j => by
    have := j.2; rw [Fin.val_rev]; omega
  refine ⟨Matrix.of fun i j => endE b m a t α i j + endE b m a t β i j.rev, fun i j hs => ?_,
    fun l => ?_, ?_⟩
  · have := hrv j
    rw [of_apply, z1, z2, add_zero]
    · intro hh; unfold Hi at hh; unfold Src rL idxG at hs; push_cast at hh; omega
    · intro hh; unfold Lo at hh; unfold Src rL idxG at hs; push_cast at hh; omega
  · have e2 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), endE b m a t β i j.rev *
        (ξ (matchIx hab l) i * χ l j) = ρ l * ∑ i : Fin (b + 1), ∑ j : Fin (a + 1),
          endE b m a t β i j * (ξ (matchIx hab l) i * χ l j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp Fin.revPerm, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, hρ]; ring
    simp only [of_apply, add_mul, sum_add_distrib]
    rw [e2, endE_img hab hpar hξ hχ ht, endE_img hab hpar hξ hχ ht, h3]; ring
  · have e1 : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), cas m i *
        (endE b m a t α i j + endE b m a t β i j.rev) ^ 2 =
        cas m i * endE b m a t α i j ^ 2 + cas m i * endE b m a t β i j.rev ^ 2 := fun i j => by
      have : endE b m a t α i j * endE b m a t β i j.rev = 0 := by
        have := hrv j
        by_cases hl : Lo m a M (i + j)
        · rw [z2, mul_zero]
          intro hh; unfold Hi at hh; unfold Lo at hl; push_cast at hh hl; omega
        · rw [z1 _ _ hl, zero_mul]
      linear_combination (2 * cas m i) * this
    have e2 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), cas m i * endE b m a t β i j.rev ^ 2 =
        ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), cas m i * endE b m a t β i j ^ 2 :=
      sum_congr rfl fun i _ => Equiv.sum_comp Fin.revPerm fun j : Fin (a + 1) =>
        cas m i * endE b m a t β i j ^ 2
    simp only [of_apply, e1, sum_add_distrib]
    rw [e2]
    refine (add_le_add (endE_cost hab ht α) (endE_cost hab ht β)).trans (le_of_eq ?_)
    rw [← mul_add]
    congr 1
    set w : Fin (a + 1) → ℝ := fun l => sg hab ξ χ l ^ 2 with hw
    set F : ℕ → Fin (a + 1) → ℝ := fun r l => pv s r (nd a l)
    have sq2 : ∀ (w' : Fin (a + 1) → ℝ) (γ δ : ℕ → ℝ), ∑ l, w' l *
        ((∑ r ∈ range (a + 1), γ r * F r l) * ∑ r ∈ range (a + 1), δ r * F r l) =
        ∑ r ∈ range (a + 1), ∑ r' ∈ range (a + 1), γ r * δ r' * ∑ l, w' l * (F r l * F r' l) :=
      fun w' γ δ => by
      simp_rw [sum_mul_sum, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun r' _ => sum_congr rfl fun l _ => by ring
    have diag : ∀ γ : ℕ → ℝ, ∑ l, w l * ((∑ r ∈ range (a + 1), γ r * F r l) *
        ∑ r ∈ range (a + 1), γ r * F r l) = ∑ r ∈ range (a + 1), γ r ^ 2 * opB w s r r := fun γ => by
      rw [sq2]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_eq_single r]
      · rw [sq]; rfl
      · intro r' hr' hne
        have := horth r (by have := mem_range.1 hr; omega) r' (by have := mem_range.1 hr'; omega)
          hne.symm
        change γ r * γ r' * opB w s r r' = 0
        rw [this, mul_zero]
      · intro h; exact absurd hr h
    have cross : ∑ l, w l * ρ l * ((∑ r ∈ range (a + 1), α r * F r l) *
        ∑ r ∈ range (a + 1), β r * F r l) = 0 := by
      rw [sq2]
      refine sum_eq_zero fun r _ => sum_eq_zero fun r' _ => ?_
      by_cases hl : Lo m a M r
      · by_cases hu : Hi m a M r'
        · rw [hcr r r' (by unfold Lo at hl; unfold Hi at hu; omega), mul_zero]
        · rw [h2 _ hu]; ring
      · rw [h1 _ hl]; ring
    rw [← diag α, ← diag β]
    have : ∑ l, h l ^ 2 = ∑ l, (w l * ((∑ r ∈ range (a + 1), α r * F r l) *
        ∑ r ∈ range (a + 1), α r * F r l) + w l * ((∑ r ∈ range (a + 1), β r * F r l) *
        ∑ r ∈ range (a + 1), β r * F r l) + 2 * (w l * ρ l * ((∑ r ∈ range (a + 1), α r * F r l) *
        ∑ r ∈ range (a + 1), β r * F r l))) := by
      refine sum_congr rfl fun l _ => ?_
      rw [h3 l, hw]
      change (sg hab ξ χ l * (∑ r ∈ range (a + 1), α r * F r l +
        ρ l * ∑ r ∈ range (a + 1), β r * F r l)) ^ 2 = _
      linear_combination (sg hab ξ χ l ^ 2 * (∑ r ∈ range (a + 1), β r * F r l) ^ 2) * hρ2 l
    rw [this, sum_add_distrib, sum_add_distrib, ← mul_sum, cross]; ring

end Lift

end ThreeSpin
