/-
Appendix H: Proposition H.1 with all its clauses: in every real basis `𝔅₂` the matrices of `X` and `Y` are
`i X_r` and `i Y_r` with the printed `X_r`, `Y_r`, for some choice of the signs.
-/
import VolumeGap.AppHReal
import VolumeGap.AppHRows

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ}

lemma sign_of {a α : ℝ} (h : |a| = α) : ∃ u : ℤˣ, a = ((u : ℤ) : ℝ) * α := by
  rcases abs_choice a with h' | h'
  · exact ⟨1, by rw [← h, h']; simp⟩
  · exact ⟨-1, by rw [← h, h']; simp⟩

/-- An imaginary rank-one matrix has real factors. -/
lemma real_factors {x : ℝ} (hx : 0 < x) {r : Bool → Bool → ℝ} {u v : Bool → ℂ}
    (hB : ∀ a b, Complex.I * (r a b : ℂ) = x * u a * star (v b)) (hu : u false ≠ 0) (hv : ∃ b, v b ≠ 0) :
    ∃ u' v' : Bool → ℝ, (∀ a, |u' a| = ‖u a‖) ∧ (∀ b, |v' b| = ‖v b‖) ∧ ∀ a b, r a b = x * u' a * v' b := by
  obtain ⟨t, ht⟩ := hv
  have ht' : 0 < ‖v t‖ := norm_pos_iff.2 ht
  have hu' : 0 < ‖u false‖ := norm_pos_iff.2 hu
  have hab : ∀ a b, |r a b| = x * ‖u a‖ * ‖v b‖ := fun a b => by
    have := congrArg norm (hB a b)
    simpa [abs_of_pos hx] using this
  have hrk : ∀ a b, r a t * r false b = r a b * r false t := by
    intro a b
    have h1 : (Complex.I * (r a t : ℂ)) * (Complex.I * (r false b : ℂ)) =
        (Complex.I * (r a b : ℂ)) * (Complex.I * (r false t : ℂ)) := by
      rw [hB, hB, hB, hB]; ring
    have h2 : ((r a t * r false b : ℝ) : ℂ) = ((r a b * r false t : ℝ) : ℂ) := by
      push_cast
      have hI := Complex.I_mul_I
      linear_combination -h1 + ((r a t : ℂ) * r false b - r a b * r false t) * hI
    exact_mod_cast h2
  have hft : r false t ≠ 0 := by rw [← abs_pos, hab]; positivity
  refine ⟨fun a => r a t / (x * ‖v t‖), fun b => r false b * ‖v t‖ / r false t, fun a => ?_, fun b => ?_, fun a b => ?_⟩
  · rw [abs_div, hab, abs_of_pos (by positivity : 0 < x * ‖v t‖)]; field_simp
  · rw [abs_div, abs_mul, hab, hab, abs_of_pos ht']; field_simp
  · have := hrk a b
    field_simp
    linarith

/-- The entries of `X_r`. -/
lemma ladX_apply (s : Signs) (p q : Site n) : ladX n s p q =
    if p.1.2.1 = q.1.2.1 then
      xh n * (uVec n s true p.1.2.1 p * uVec n s false p.1.2.1 q - uVec n s false p.1.2.1 p * uVec n s true p.1.2.1 q)
    else 0 := by
  have h0 : ∀ ρ i (r : Site n), r.1.2.1 ≠ i → uVec n s ρ i r = 0 := fun ρ i r h => ite_eq_right fun h' => h h'.2
  rw [ladX, Matrix.sum_apply, sum_eq_single p.1.2.1]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · rw [h0 _ _ q (Ne.symm h), h0 _ _ q (Ne.symm h)]; ring
  · intro i _ hi
    simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
    rw [h0 _ _ p hi.symm, h0 _ _ p hi.symm]; ring
  · intro h; have := p.2.1; exact absurd (mem_range.2 (by omega)) h

/-- **Proposition H.1.** In every real basis `𝔅₂` there are signs with `X = i X_r` and `Y = i Y_r`. -/
theorem ladder_real (hn : 1 ≤ n) {e : SixSite → SpinIndex (sixSp n) → ℂ} (he : IsRealSixBasis n e) :
    ∃ s : Signs, (∀ p q : Site n, sixBr e (opX n) p.1 q.1 = Complex.I * (ladX n s p q : ℂ)) ∧
      ∀ p q : Site n, sixBr e (opY n) p.1 q.1 = Complex.I * (ladY n s p q : ℂ) := by
  have h := he.1
  have hx := xh_pos hn
  set X : SixSite → SixSite → ℝ := fun p q => (sixBr e (opX n) p q).im with hXdef
  set Y : SixSite → SixSite → ℝ := fun p q => (sixBr e (opY n) p q).im with hYdef
  have hX : ∀ p q, sixBr e (opX n) p q = Complex.I * (X p q : ℂ) := br_imag he (cj_triple _ _ _ _)
  have hY : ∀ p q, sixBr e (opY n) p q = Complex.I * (Y p q : ℂ) := br_imag he (cj_triple _ _ _ _)
  have anti : ∀ p q, X q p = -X p q := fun p q => by
    have := IsSixBasis.X_symm (e := e) p q
    simp only [hXdef]; rw [this]; simp
  have antiY : ∀ p q, Y q p = -Y p q := fun p q => by
    have := IsSixBasis.Y_symm (e := e) p q
    simp only [hYdef]; rw [this]; simp
  -- the signs of a rung
  have hrung : ∀ i, i ≤ n → ∃ ap bp am bm : ℤˣ, ∀ σ τ : Bool, X (true, i, σ) (false, i, τ) =
      xh n * (if σ then ((bp : ℤ) : ℝ) * beta n true i else ((ap : ℤ) : ℝ) * alpha n true i) *
        (if τ then ((bm : ℤ) : ℝ) * beta n false i else ((am : ℤ) : ℝ) * alpha n false i) := by
    intro i hi
    obtain ⟨u, v, u0, u1, v0, v1, hB⟩ := h.rung hn i hi
    have hsq : ∀ {z : ℂ} {a : ℝ}, 0 ≤ a → ‖z‖ ^ 2 = a ^ 2 → ‖z‖ = a := fun ha h =>
      (sq_eq_sq₀ (norm_nonneg _) ha).1 h
    have n1 := hsq (alpha_nonneg true i) (u0.trans (alpha_true_sq (by omega)).symm)
    have n2 := hsq (beta_nonneg true i) (u1.trans (beta_true_sq i).symm)
    have n3 := hsq (alpha_nonneg false i) (v0.trans (alpha_false_sq i).symm)
    have n4 := hsq (beta_nonneg false i) (v1.trans (beta_false_sq hi).symm)
    have hv : ∃ b, v b ≠ 0 := by
      by_contra hc
      push Not at hc
      have := unit_sq hn false hi
      rw [← n3, ← n4, hc, hc] at this
      simp at this
    have hu : u false ≠ 0 := by
      rw [← norm_pos_iff, n1]; exact alpha_true_pos hi
    obtain ⟨u', v', k1, k2, k3⟩ := real_factors hx (r := fun σ τ => X (true, i, σ) (false, i, τ)) (u := u) (v := v)
      (fun σ τ => by rw [← hX, hB, xh_eq]) hu hv
    obtain ⟨ap, e1⟩ := sign_of ((k1 false).trans n1)
    obtain ⟨bp, e2⟩ := sign_of ((k1 true).trans n2)
    obtain ⟨am, e3⟩ := sign_of ((k2 false).trans n3)
    obtain ⟨bm, e4⟩ := sign_of ((k2 true).trans n4)
    refine ⟨ap, bp, am, bm, fun σ τ => ?_⟩
    rw [k3]
    cases σ <;> cases τ <;> simp only [e1, e2, e3, e4, ite_true, Bool.false_eq_true, ite_false]
  have hdim : ∀ (ρ : Bool) (i : ℕ), 1 ≤ i ∧ i ≤ n → ∃ y : ℤˣ,
      Y (ρ, i - 1, true) (ρ, i, false) = ((y : ℤ) : ℝ) * yh n i := by
    intro ρ i hi
    refine sign_of ?_
    rw [antiY (ρ, i, false), abs_neg, ← sq_eq_sq₀ (abs_nonneg _) (yh_nonneg _), yh_sq (by omega),
      ← h.dimer hn ρ i hi.1 hi.2, hY]
    simp
  choose! aP bP aM bM hr using hrung
  choose! y hy using hdim
  refine ⟨⟨fun ρ i => if ρ then aP i else aM i, fun ρ i => if ρ then bP i else bM i, y⟩, fun p q => ?_, fun p q => ?_⟩
  · rw [hX]
    congr 2
    rw [ladX_apply]
    obtain ⟨⟨ρ, i, σ⟩, hp⟩ := p
    obtain ⟨⟨ρ', j, τ⟩, hq⟩ := q
    dsimp only
    have h0 : ¬ (ρ = (!ρ') ∧ i = j) → X (ρ, i, σ) (ρ', j, τ) = 0 := fun hc => by
      by_contra hne
      refine hc (h.X_rule hn (p := (ρ, i, σ)) (q := (ρ', j, τ)) fun h0 => hne ?_)
      simp only [hXdef]; rw [h0]; simp
    by_cases hij : i = j
    · subst hij
      have k := hr i hp.1
      rw [ite_eq_left rfl]
      cases ρ <;> cases ρ'
      · rw [h0 (by simp)]; simp [uVec]
      · rw [anti (true, i, τ), k]; cases σ <;> cases τ <;> simp [uVec, uA, uB] <;> ring
      · rw [k]; simp [uVec, uA, uB, mul_assoc]
      · rw [h0 (by simp)]; simp [uVec]
    · rw [h0 fun hc => hij hc.2, ite_eq_right hij]
  · rw [hY]
    congr 2
    obtain ⟨⟨ρ, i, σ⟩, hp⟩ := p
    obtain ⟨⟨ρ', j, τ⟩, hq⟩ := q
    unfold ladY
    dsimp only
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      have := hy ρ (i + 1) ⟨by omega, hq.1⟩
      rw [Nat.add_sub_cancel] at this
      rw [this]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      have := hy ρ (j + 1) ⟨by omega, hp.1⟩
      rw [Nat.add_sub_cancel] at this
      rw [antiY (ρ, j, true), this]; rfl
    · by_contra hne
      have hne' : sixBr e (opY n) (ρ, i, σ) (ρ', j, τ) ≠ 0 := fun h0 => hne (by
        simp only [hYdef]; rw [h0]; simp)
      obtain ⟨c1, c2⟩ := h.Y_rule hn hne'
      dsimp only at c1 c2
      rcases c2 with ⟨c2, c3, c4⟩ | ⟨c2, c3, c4⟩
      · exact h2 ⟨c1, c2, c3, c4⟩
      · exact h1 ⟨c1, c2, c3, c4⟩

/-! ### The clauses of the proposition for `X_r`, `Y_r` -/

theorem ladX_anti (s : Signs) : (ladX n s)ᵀ = -ladX n s := by
  ext p q
  rw [transpose_apply, Matrix.neg_apply, ladX_apply, ladX_apply]
  by_cases h : p.1.2.1 = q.1.2.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

theorem ladY_anti (s : Signs) : (ladY n s)ᵀ = -ladY n s := by
  ext p q
  rw [transpose_apply, Matrix.neg_apply]
  unfold ladY
  by_cases h1 : p.1.1 = q.1.1 ∧ p.1.2.2 = true ∧ q.1.2.2 = false ∧ q.1.2.1 = p.1.2.1 + 1
  · have h2 : ¬ (q.1.1 = p.1.1 ∧ q.1.2.2 = true ∧ p.1.2.2 = false ∧ p.1.2.1 = q.1.2.1 + 1) := by
      rintro ⟨-, h, -, -⟩; simp [h1.2.2.1] at h
    rw [ite_eq_right h2, ite_eq_left ⟨h1.1.symm, h1.2.2.1, h1.2.1, h1.2.2.2⟩, ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : p.1.1 = q.1.1 ∧ p.1.2.2 = false ∧ q.1.2.2 = true ∧ p.1.2.1 = q.1.2.1 + 1
    · rw [ite_eq_left ⟨h2.1.symm, h2.2.2.1, h2.2.1, h2.2.2.2⟩, ite_eq_left h2, neg_neg]
    · rw [ite_eq_right fun h => h2 ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2⟩,
        ite_eq_right fun h => h1 ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2⟩, ite_eq_right h2, neg_zero]

/-- **The links of `Y`**: the entry between two sites is nonzero exactly for the pairs `R_ρ(h-1)`, `L_ρ(h)` with
`1 ≤ h ≤ n`, and there it has the modulus `y_h`. -/
theorem ladY_links (s : Signs) (p q : Site n) :
    (ladY n s p q ≠ 0 ↔ ∃ ρ h, 1 ≤ h ∧ h ≤ n ∧ ((p.1 = (ρ, h - 1, true) ∧ q.1 = (ρ, h, false)) ∨
      (q.1 = (ρ, h - 1, true) ∧ p.1 = (ρ, h, false)))) ∧
    ∀ ρ h, 1 ≤ h → p.1 = (ρ, h - 1, true) → q.1 = (ρ, h, false) → |ladY n s p q| = yh n h := by
  obtain ⟨⟨ρ, i, σ⟩, hp⟩ := p
  obtain ⟨⟨ρ', j, τ⟩, hq⟩ := q
  have hp1 : i ≤ n := hp.1
  have hq1 : j ≤ n := hq.1
  unfold ladY
  dsimp only
  constructor
  · constructor
    · intro hne
      split_ifs at hne with h1 h2
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        exact ⟨ρ, i + 1, by omega, hq1, Or.inl ⟨by simp, rfl⟩⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        exact ⟨ρ, j + 1, by omega, hp1, Or.inr ⟨by simp, rfl⟩⟩
      · exact absurd rfl hne
    · rintro ⟨ρ₀, h, h1, h2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> simp only [Prod.mk.injEq] at e1 e2 <;>
        obtain ⟨rfl, rfl, rfl⟩ := e1 <;> obtain ⟨rfl, rfl, rfl⟩ := e2
      · rw [ite_eq_left ⟨rfl, rfl, rfl, by omega⟩]
        exact dY_ne h1 h2
      · rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl, rfl, by omega⟩]
        exact neg_ne_zero.2 (dY_ne h1 h2)
  · intro ρ₀ h h1 e1 e2
    simp only [Prod.mk.injEq] at e1 e2
    obtain ⟨rfl, rfl, rfl⟩ := e1
    obtain ⟨rfl, rfl, rfl⟩ := e2
    rw [ite_eq_left ⟨rfl, rfl, rfl, by omega⟩]
    exact abs_dY _ _

/-- **The zero rows of `Y`** are `L₊(0)` and `R₊(n)`. -/
theorem ladY_zero_rows (s : Signs) (p : Site n) :
    (∀ q, ladY n s p q = 0) ↔ p.1 = (true, 0, false) ∨ p.1 = (true, n, true) := by
  constructor
  · intro h
    obtain ⟨⟨ρ, i, σ⟩, hp⟩ := p
    have hp1 : i ≤ n := hp.1
    by_contra hc
    push Not at hc
    cases σ
    · -- the site `L_ρ(i)`, linked to `R_ρ(i-1)`
      have hi : 1 ≤ i := by
        cases ρ
        · exact (hp.2 rfl).1 rfl
        · by_contra h0
          exact hc.1 (Prod.ext rfl (Prod.ext (by change i = 0; omega) rfl))
      have hv : SixValid n (ρ, i - 1, true) := ⟨by change i - 1 ≤ n; omega, fun _ => ⟨by simp, fun _ => by
        change i - 1 < n; omega⟩⟩
      exact ((ladY_links s _ ⟨(ρ, i - 1, true), hv⟩).1.2 ⟨ρ, i, hi, hp1, Or.inr ⟨rfl, rfl⟩⟩) (h _)
    · have hi : i < n := by
        cases ρ
        · exact (hp.2 rfl).2 rfl
        · exact lt_of_le_of_ne hp1 fun h0 => hc.2 (Prod.ext rfl (Prod.ext h0 rfl))
      have hv : SixValid n (ρ, i + 1, false) := ⟨hi, fun _ => ⟨fun _ => by change 1 ≤ i + 1; omega, by simp⟩⟩
      exact ((ladY_links s _ ⟨(ρ, i + 1, false), hv⟩).1.2 ⟨ρ, i + 1, by omega, hi, Or.inl ⟨by simp, rfl⟩⟩) (h _)
  · intro h q
    by_contra hne
    obtain ⟨ρ, k, k1, k2, ⟨e, -⟩ | ⟨-, e⟩⟩ := (ladY_links s p q).1.1 hne <;> rcases h with h | h <;>
      have e' := h.symm.trans e <;> simp only [Prod.mk.injEq] at e' <;> obtain ⟨-, t1, t2⟩ := e' <;>
      first | omega | simp at t2

end VolumeGap.AppH
