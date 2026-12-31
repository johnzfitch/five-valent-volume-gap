/-
Appendix H: the equations of `𝖪 ψ = 0` in components, and the steps `W_i ↦ U_{i+1}`, `U_i ↦ W_{i+1}` that they give.
-/
import VolumeGap.AppHSing

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ} {s : Signs}

/-! ### Sums over the sites -/

lemma comp_of_valid {ψ : Site n → ℝ} {p : SixSite} (h : SixValid n p) : comp ψ p = ψ ⟨p, h⟩ := by simp [comp, h]
lemma comp_of_not {ψ : Site n → ℝ} {p : SixSite} (h : ¬ SixValid n p) : comp ψ p = 0 := by simp [comp, h]

lemma site_sum {g : SixSite → ℝ} (A : Finset SixSite) (hg : ∀ p, p ∉ A → g p = 0) (ψ : Site n → ℝ) :
    ∑ p : Site n, g p.1 * ψ p = ∑ p ∈ A, g p * comp ψ p := by
  set V := (sixBox n).filter (SixValid n) with hV
  have hmem : ∀ p, p ∈ V ↔ SixValid n p := fun _ =>
    ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨IsSixBasis.mem_box h, h⟩⟩
  have h1 : ∑ p ∈ V, g p * comp ψ p = ∑ p : Site n, g p.1 * ψ p := by
    rw [Finset.sum_subtype V hmem]
    exact sum_congr rfl fun p _ => by rw [comp_of_valid p.2]
  rw [← h1]
  refine (sum_subset (subset_union_left (s₁ := V) (s₂ := A)) fun p _ hp => ?_).trans
    (sum_subset (subset_union_right (s₁ := V) (s₂ := A)) fun p _ hp => ?_).symm
  · rw [comp_of_not fun h => hp ((hmem p).2 h), mul_zero]
  · rw [hg p hp, zero_mul]

/-- The scalar product with `u_ρ(i)`. -/
lemma uVec_dot (ρ : Bool) (i : ℕ) (ψ : Site n → ℝ) :
    uVec n s ρ i ⬝ᵥ ψ = uA n s ρ i * comp ψ (ρ, i, false) + uB n s ρ i * comp ψ (ρ, i, true) := by
  have h := site_sum (n := n) (g := fun p : SixSite => if p.1 = ρ ∧ p.2.1 = i then
    (if p.2.2 then uB n s ρ i else uA n s ρ i) else 0) {(ρ, i, false), (ρ, i, true)} (fun p hp => ?_) ψ
  · rw [dotProduct]
    refine h.trans ?_
    rw [sum_pair (by simp)]; simp
  · obtain ⟨a, b, c⟩ := p
    refine ite_eq_right fun hc => ?_
    obtain ⟨rfl, rfl⟩ := hc
    cases c <;> simp at hp

lemma mC_eq (ψ : Site n → ℝ) (i : ℕ) : mC s ψ i = uA n s false i * aC ψ i + uB n s false i * bC ψ i := uVec_dot _ _ _
lemma PC_eq (ψ : Site n → ℝ) (i : ℕ) : PC s ψ i = uA n s true i * pC ψ i + uB n s true i * rC ψ i := uVec_dot _ _ _

lemma ladX_mulVec (ψ : Site n → ℝ) (p : Site n) : (ladX n s *ᵥ ψ) p =
    xh n * (uVec n s true p.1.2.1 p * mC s ψ p.1.2.1 - uVec n s false p.1.2.1 p * PC s ψ p.1.2.1) := by
  rw [ladX, sum_mulVec, Finset.sum_apply, sum_eq_single p.1.2.1]
  · rw [smul_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mC, PC]
  · intro i _ hi
    have h0 : ∀ ρ, uVec n s ρ i p = 0 := fun ρ => by
      refine ite_eq_right fun h => hi h.2.symm
    rw [smul_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
    simp [h0]
  · intro h; have := p.2.1; exact absurd (mem_range.2 (by omega)) h

lemma ladY_mulVec_R (ψ : Site n → ℝ) {ρ : Bool} {i : ℕ} (h : SixValid n (ρ, i, true)) :
    (ladY n s *ᵥ ψ) ⟨(ρ, i, true), h⟩ = dY n s ρ (i + 1) * comp ψ (ρ, i + 1, false) := by
  have h1 := site_sum (n := n) (g := fun q : SixSite => if ρ = q.1 ∧ q.2.2 = false ∧ q.2.1 = i + 1 then
    dY n s q.1 q.2.1 else 0) {(ρ, i + 1, false)} (fun q hq => ?_) ψ
  · rw [mulVec, dotProduct]
    refine Eq.trans (sum_congr rfl fun q _ => ?_) (h1.trans (by simp))
    simp [ladY]
  · obtain ⟨a, b, c⟩ := q
    refine ite_eq_right fun hc => hq ?_
    obtain ⟨rfl, h2, h3⟩ := hc
    simp only at h2 h3
    simp [h2, h3]

lemma ladY_mulVec_L (ψ : Site n → ℝ) {ρ : Bool} {i : ℕ} (h : SixValid n (ρ, i, false)) :
    (ladY n s *ᵥ ψ) ⟨(ρ, i, false), h⟩ = -(dY n s ρ i * comp ψ (ρ, i - 1, true)) := by
  have h1 := site_sum (n := n) (g := fun q : SixSite => if ρ = q.1 ∧ q.2.2 = true ∧ i = q.2.1 + 1 then
    -dY n s ρ i else 0) {(ρ, i - 1, true)} (fun q hq => ?_) ψ
  · rw [mulVec, dotProduct]
    refine Eq.trans (sum_congr rfl fun q _ => ?_) (h1.trans ?_)
    · simp [ladY]
    · rw [sum_singleton]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [dY_zero]
      · have : i = i - 1 + 1 := by omega
        simp only [true_and, ← this, ite_true]; ring
  · obtain ⟨a, b, c⟩ := q
    refine ite_eq_right fun hc => hq ?_
    obtain ⟨rfl, h2, h3⟩ := hc
    simp only at h2 h3
    subst h3
    simp [h2]

/-! ### The four equations of the paper -/

/-- **The equations of `𝖪 ψ = 0`**, as coefficients of `𝖪 ψ` at the four kinds of sites. The terms with `y_0` and
`y_{n+1}` vanish. -/
theorem ladK_rows (ψ : Site n → ℝ) (i : ℕ) :
    (∀ h : SixValid n (true, i, false), (ladK n s *ᵥ ψ) ⟨(true, i, false), h⟩ =
      xh n * uA n s true i * mC s ψ i + dY n s true i * rC ψ (i - 1)) ∧
    (∀ h : SixValid n (true, i, true), (ladK n s *ᵥ ψ) ⟨(true, i, true), h⟩ =
      xh n * uB n s true i * mC s ψ i - dY n s true (i + 1) * pC ψ (i + 1)) ∧
    (∀ h : SixValid n (false, i, false), (ladK n s *ᵥ ψ) ⟨(false, i, false), h⟩ =
      -(xh n * uA n s false i * PC s ψ i) + dY n s false i * bC ψ (i - 1)) ∧
    (∀ h : SixValid n (false, i, true), (ladK n s *ᵥ ψ) ⟨(false, i, true), h⟩ =
      -(xh n * uB n s false i * PC s ψ i) - dY n s false (i + 1) * aC ψ (i + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [ladK, sub_mulVec, Pi.sub_apply, ladX_mulVec] <;>
    first
      | rw [ladY_mulVec_L]; simp [uVec, rC, bC]; ring
      | rw [ladY_mulVec_R]; simp [uVec, pC, aC]; ring

/-- `(𝖪 ψ)(p) = 0`, with the paper's name `R_±(i)`, `L_±(i)` for the site; void if the site does not exist. -/
def EqAt (s : Signs) (ψ : Site n → ℝ) (p : SixSite) : Prop := ∀ h : SixValid n p, (ladK n s *ᵥ ψ) ⟨p, h⟩ = 0

/-- **The step `W_i ↦ U_{i+1}`** for `i + 1 < n`, from the equations at `L₊(i+1)` and `R₋(i)`. -/
theorem step_W {ψ : Site n → ℝ} {i : ℕ} (hi : i + 1 < n) (e1 : EqAt s ψ (true, i + 1, false))
    (e2 : EqAt s ψ (false, i, true)) : UC s ψ (i + 1) = M1 n s i *ᵥ WC s ψ i := by
  have hn : 1 ≤ n := by omega
  have v1 : SixValid n (true, i + 1, false) := ⟨by change i + 1 ≤ n; omega, by simp⟩
  have v2 : SixValid n (false, i, true) := ⟨by change i ≤ n; omega, fun _ => ⟨by simp, fun _ => by change i < n; omega⟩⟩
  have f1 := e1 v1
  have f2 := e2 v2
  rw [(ladK_rows ψ _).1] at f1
  rw [(ladK_rows ψ _).2.2.2] at f2
  rw [Nat.add_sub_cancel] at f1
  have hx := (xh_pos hn).ne'
  have k1 : uA n s true (i + 1) ≠ 0 := uA_ne hn (by omega) (Or.inl rfl)
  have k2 : dY n s false (i + 1) ≠ 0 := dY_ne (by omega) (by omega)
  have k3 : uB n s false (i + 1) ≠ 0 := uB_ne (Or.inr hi)
  have m : mC s ψ (i + 1) = a1 n s i * rC ψ i := by
    rw [a1]; field_simp; linear_combination f1
  have a : aC ψ (i + 1) = -(xh n * uB n s false i * PC s ψ i / dY n s false (i + 1)) := by
    field_simp; linear_combination -f2
  have b : bC ψ (i + 1) = b1 n s i * PC s ψ i + c1 n s i * rC ψ i := by
    have h := mC_eq (s := s) ψ (i + 1)
    have : bC ψ (i + 1) = (mC s ψ (i + 1) - uA n s false (i + 1) * aC ψ (i + 1)) / uB n s false (i + 1) := by
      rw [h]; field_simp; ring
    rw [this, m, a, b1, c1]; field_simp; ring
  ext j; fin_cases j
  · simpa [UC, WC, M1, mulVec, dotProduct, Fin.sum_univ_two] using m
  · simpa [UC, WC, M1, mulVec, dotProduct, Fin.sum_univ_two] using b

/-- **The step `U_i ↦ W_{i+1}`**, from the equations at `L₋(i+1)` and `R₊(i)`. It also holds for `i + 1 = n`. -/
theorem step_U {ψ : Site n → ℝ} {i : ℕ} (hi : i + 1 ≤ n) (e1 : EqAt s ψ (false, i + 1, false))
    (e2 : EqAt s ψ (true, i, true)) : WC s ψ (i + 1) = M2 n s i *ᵥ UC s ψ i := by
  have hn : 1 ≤ n := by omega
  have v1 : SixValid n (false, i + 1, false) := ⟨hi, fun _ => ⟨fun _ => by change 1 ≤ i + 1; omega, by simp⟩⟩
  have v2 : SixValid n (true, i, true) := ⟨by change i ≤ n; omega, by simp⟩
  have f1 := e1 v1
  have f2 := e2 v2
  rw [(ladK_rows ψ _).2.2.1] at f1
  rw [(ladK_rows ψ _).2.1] at f2
  rw [Nat.add_sub_cancel] at f1
  have hx := (xh_pos hn).ne'
  have k1 : uA n s false (i + 1) ≠ 0 := uA_ne hn hi (Or.inr (by omega))
  have k2 : dY n s true (i + 1) ≠ 0 := dY_ne (by omega) hi
  have k3 : uB n s true (i + 1) ≠ 0 := uB_ne (Or.inl rfl)
  have m : PC s ψ (i + 1) = a2 n s i * bC ψ i := by
    rw [a2]; field_simp; linear_combination -f1
  have a : pC ψ (i + 1) = xh n * uB n s true i * mC s ψ i / dY n s true (i + 1) := by
    field_simp; linear_combination -f2
  have b : rC ψ (i + 1) = b2 n s i * mC s ψ i + c2 n s i * bC ψ i := by
    have h := PC_eq (s := s) ψ (i + 1)
    have : rC ψ (i + 1) = (PC s ψ (i + 1) - uA n s true (i + 1) * pC ψ (i + 1)) / uB n s true (i + 1) := by
      rw [h]; field_simp; ring
    rw [this, m, a, b2, c2]; field_simp; ring
  ext j; fin_cases j
  · simpa [UC, WC, M2, mulVec, dotProduct, Fin.sum_univ_two] using m
  · simpa [UC, WC, M2, mulVec, dotProduct, Fin.sum_univ_two] using b

/-- Along the second chain a solution is `steps k *ᵥ W_0` in the block `k < n`. -/
theorem chain_steps {ψ : Site n → ℝ} (h : ladK n s *ᵥ ψ = 0) {k : ℕ} (hk : k < n) :
    (if Even k then WC s ψ k else UC s ψ k) = steps n s k *ᵥ WC s ψ 0 := by
  have he : ∀ p, EqAt s ψ p := fun p hp => congrFun h _
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    have ih := ih (by omega)
    rw [steps, ← mulVec_mulVec, ← ih]
    by_cases hev : Even k
    · have : ¬ Even (k + 1) := by rw [Nat.not_even_iff_odd]; exact hev.add_one
      simp only [hev, this, ite_true, ite_false]
      exact step_W hk (he _) (he _)
    · have : Even (k + 1) := (Nat.not_even_iff_odd.1 hev).add_one
      simp only [hev, this, ite_true, ite_false]
      exact step_U hk.le (he _) (he _)

/-- **`W_{n-1} = 𝖳 W_0`** for odd `n` and `𝖪 ψ = 0`. -/
theorem transfer {ψ : Site n → ℝ} (ho : Odd n) (h : ladK n s *ᵥ ψ = 0) : WC s ψ (n - 1) = TT n s *ᵥ WC s ψ 0 := by
  have hpos := ho.pos
  have := chain_steps h (k := n - 1) (by omega)
  rwa [ite_eq_left (Nat.Odd.sub_odd ho odd_one)] at this

end VolumeGap.AppH
