/-
Proposition H.1: the moduli of the matrix elements of `X` and `Y` in the basis `𝔅₂`, and the rank-two form of the
rungs. No `6j` symbol is used: the matrix of `K` has trace zero and a scalar square in each block, and its diagonal
follows from the anticommutator of `K` and `H`.
-/
import VolumeGap.SixEntries
import VolumeGap.SixLadder

namespace VolumeGap

open Matrix Finset Racah

/-- A complex 2x2 matrix of determinant zero with given row and column norms is `x u v*`. -/
lemma six_rank_one {x : ℝ} (hx : 0 < x) {B : Bool → Bool → ℂ} {a b : Bool → ℝ} (ha : a false + a true = 1)
    (hb : b false + b true = 1) (hrow : ∀ s, ‖B s false‖ ^ 2 + ‖B s true‖ ^ 2 = x ^ 2 * a s)
    (hcol : ∀ s, ‖B false s‖ ^ 2 + ‖B true s‖ ^ 2 = x ^ 2 * b s)
    (hdet : B false false * B true true = B false true * B true false) :
    ∃ u v : Bool → ℂ, (∀ s, ‖u s‖ ^ 2 = a s) ∧ (∀ s, ‖v s‖ ^ 2 = b s) ∧
      ∀ s t, B s t = x * u s * star (v t) := by
  have D : ∀ s t k l, B s k * B t l = B s l * B t k := by
    intro s t k l
    cases s <;> cases t <;> cases k <;> cases l <;> first
      | ring1 | linear_combination hdet | linear_combination -hdet
  have hb0 : ∀ s, 0 ≤ b s := fun s => by
    have h1 : 0 ≤ x ^ 2 * b s := by rw [← hcol]; positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  obtain ⟨k, hk⟩ : ∃ k, 0 < b k := by
    by_contra hcon
    push Not at hcon
    linarith [hcon false, hcon true]
  have hN : ∀ s, ‖B s k‖ ^ 2 = x ^ 2 * a s * b k := by
    intro s
    have d := congrArg norm hdet
    rw [norm_mul, norm_mul] at d
    have d2 : ‖B false false‖ ^ 2 * ‖B true true‖ ^ 2 = ‖B false true‖ ^ 2 * ‖B true false‖ ^ 2 := by
      rw [← mul_pow, d, mul_pow]
    have r0 := hrow false
    have r1 := hrow true
    have c0 := hcol false
    have c1 := hcol true
    have hx2 : x ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ hx2 ?_
    have tot : ‖B false false‖ ^ 2 + ‖B false true‖ ^ 2 + (‖B true false‖ ^ 2 + ‖B true true‖ ^ 2) = x ^ 2 := by
      rw [r0, r1, ← mul_add, ha, mul_one]
    have e : x ^ 2 * (x ^ 2 * a s * b k) = (x ^ 2 * a s) * (x ^ 2 * b k) := by ring
    rw [e, ← hrow, ← hcol, ← tot]
    cases s <;> cases k <;> first | linear_combination d2 | linear_combination -d2
  set β : ℝ := √(b k) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 hk
  have hβ2 : β ^ 2 = b k := Real.sq_sqrt hk.le
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
  let u : Bool → ℂ := fun s => B s k / (x * β)
  let v : Bool → ℂ := fun t => star ((star (u false) * B false t + star (u true) * B true t) / x)
  have hu : ∀ s, ‖u s‖ ^ 2 = a s := by
    intro s
    simp only [u, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hβ0.le,
      div_pow, mul_pow, hN, hβ2]
    field_simp
  have huu : u false * star (u false) + u true * star (u true) = 1 := by
    have : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, this, hu, hu, ← Complex.ofReal_add, ha, Complex.ofReal_one]
  have hB : ∀ s t, B s t = x * u s * star (v t) := by
    intro s t
    have h1 : ∀ r, u s * B r t = B s t * u r := by
      intro r
      simp only [u]
      rw [div_mul_eq_mul_div, D s r k t, mul_div_assoc]
    simp only [v, star_star]
    calc B s t = B s t * (u false * star (u false) + u true * star (u true)) := by rw [huu, mul_one]
      _ = star (u false) * (B s t * u false) + star (u true) * (B s t * u true) := by ring
      _ = star (u false) * (u s * B false t) + star (u true) * (u s * B true t) := by rw [h1, h1]
      _ = _ := by field_simp
  refine ⟨u, v, hu, fun t => ?_, hB⟩
  have h1 := hcol t
  rw [hB, hB, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hx.le,
    mul_pow, mul_pow, mul_pow, mul_pow, hu, hu] at h1
  have hx2 : x ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hx2 ?_
  calc _ = x ^ 2 * (a false + a true) * ‖v t‖ ^ 2 := by rw [ha]; ring
    _ = _ := by rw [← h1]; ring

namespace IsSixBasis

variable {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e)
include h

lemma actC (hn : 1 ≤ n) (p : SixSite) : opC n *ᵥ e p = valC n p.1 • e p := by
  rw [opC_eq, sub_mulVec, h.cas13, smul_mulVec, one_mulVec, ← sub_smul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ρ, i, s⟩ := p
  cases ρ
  · simp only [sixC, valC, cas, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]; push_cast; ring
  · simp only [sixC, valC, cas, ite_true]; push_cast; ring

lemma actH (p : SixSite) : opHH n *ᵥ e p = valH p • e p := by
  have h3 := h.cas245 p
  have h4 := h.cas45 p
  rw [add_assoc] at h3
  rw [opHH, halfOp_eq_dot pauli1 (six_add_right (six_Comm (by decide)) (six_Comm (by decide))), sub_mulVec,
    sub_mulVec]
  change casimir _ *ᵥ _ - casimir _ *ᵥ _ - _ = _
  rw [h3, h4, smul_mulVec, one_mulVec, ← sub_smul, ← sub_smul]
  congr 1
  obtain ⟨ρ, i, s⟩ := p
  cases s
  · simp only [sixH, valH, cas, Bool.false_eq_true, ite_false]; push_cast; ring
  · simp only [sixH, valH, cas, ite_true]; push_cast; ring

/-! ### Selection rules -/

lemma X_rule (hn : 1 ≤ n) {p q : SixSite} (hne : sixBr e (opX n) p q ≠ 0) : p.1 = !q.1 ∧ p.2.1 = q.2.1 := by
  have h1 := h.anti_rule scalarX (h.actC hn) X_anti_C hne
  have h2 := h.comm_rule scalarX h.cas45 X_comm_45 hne
  refine ⟨?_, by have := cas_inj h2; omega⟩
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  cases hp : p.1 <;> cases hq : q.1 <;> simp only [hp, hq, valC, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false] at h1 ⊢
  · exact absurd (by linear_combination -h1 : (n : ℂ) + 1 = 0) hn1
  · exact absurd (by linear_combination h1 : (n : ℂ) + 1 = 0) hn1

lemma K_rule (hn : 1 ≤ n) {p q : SixSite} (hne : sixBr e (opKK n) p q ≠ 0) : p.1 = q.1 ∧ p.2.1 = q.2.1 := by
  have h1 := h.comm_rule scalarK (h.actC hn) K_comm_C hne
  have h2 := h.comm_rule scalarK h.cas45 K_comm_45 hne
  refine ⟨?_, by have := cas_inj h2; omega⟩
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  cases hp : p.1 <;> cases hq : q.1 <;> simp only [hp, hq, valC, ite_true, Bool.false_eq_true, ite_false] at h1 ⊢
  · exact absurd (by linear_combination -h1 : (n : ℂ) + 1 = 0) hn1
  · exact absurd (by linear_combination h1 : (n : ℂ) + 1 = 0) hn1

lemma Y_rule (hn : 1 ≤ n) {p q : SixSite} (hne : sixBr e (opY n) p q ≠ 0) :
    p.1 = q.1 ∧ ((p.2.2 = false ∧ q.2.2 = true ∧ p.2.1 = q.2.1 + 1) ∨
      (p.2.2 = true ∧ q.2.2 = false ∧ q.2.1 = p.2.1 + 1)) := by
  have h1 := h.comm_rule scalarY (h.actC hn) Y_comm_C hne
  have h2 := cas_inj (h.comm_rule scalarY h.cas245 Y_comm_245 hne)
  have h3 := h.anti_rule (A := opHH n + (1 / 2 : ℂ) • 1) (v := fun p => valH p + 1 / 2) scalarY (fun p => by
    rw [add_mulVec, h.actH, smul_mulVec, one_mulVec, ← add_smul]) Y_anti_H hne
  constructor
  · have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    cases hp : p.1 <;> cases hq : q.1 <;> simp only [hp, hq, valC, ite_true, Bool.false_eq_true, ite_false] at h1 ⊢
    · exact absurd (by linear_combination -h1 : (n : ℂ) + 1 = 0) hn1
    · exact absurd (by linear_combination h1 : (n : ℂ) + 1 = 0) hn1
  · cases hp : p.2.2 <;> cases hq : q.2.2 <;> simp only [hp, hq, valH, sixH, ite_true, Bool.false_eq_true,
      ite_false] at h2 h3
    · have h4 : p.2.1 = q.2.1 := by omega
      rw [h4] at h3
      have : ((2 * q.2.1 + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination -h3
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    · exact Or.inl ⟨rfl, rfl, by omega⟩
    · exact Or.inr ⟨rfl, rfl, by omega⟩
    · have h4 : p.2.1 = q.2.1 := by omega
      rw [h4] at h3
      have : ((2 * q.2.1 + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h3
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)

omit h in
lemma br_symm {M : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ} (hM : Mᴴ = M) (p q : SixSite) :
    sixBr e M q p = star (sixBr e M p q) := by
  have h1 : star (e p) ⬝ᵥ (M *ᵥ e q) = star (M *ᵥ e p) ⬝ᵥ e q := by
    rw [star_mulVec, hM, ← dotProduct_mulVec]
  rw [sixBr, sixBr, h1, star_dotProduct]

omit h in
lemma X_symm (p q : SixSite) : sixBr e (opX n) q p = star (sixBr e (opX n) p q) :=
  br_symm (tripleProduct_isHermitian _ (by decide) (by decide) (by decide)) p q

omit h in
lemma Y_symm (p q : SixSite) : sixBr e (opY n) q p = star (sixBr e (opY n) p q) :=
  br_symm (tripleProduct_isHermitian _ (by decide) (by decide) (by decide)) p q

/-! ### The matrix of `K` -/

omit h in
lemma six_casimir_eq {S L : Fin 3 → Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ}
    (hc : ∀ k, S k * L k = L k * S k) {φ : SpinIndex (sixSp n) → ℂ}
    (h : ∀ k, (S k + L k) *ᵥ φ = 0) : casimir S *ᵥ φ = casimir L *ᵥ φ := by
  have h1 : ∀ k, S k *ᵥ φ = -(L k *ᵥ φ) := fun k => by
    have := h k; rw [add_mulVec] at this; exact eq_neg_of_add_eq_zero_left this
  have h2 : ∀ k, L k *ᵥ φ = -(S k *ᵥ φ) := fun k => by rw [h1 k, neg_neg]
  unfold casimir
  rw [sum_mulVec, sum_mulVec]
  refine sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, h1 k, mulVec_neg, mulVec_mulVec, hc k, ← mulVec_mulVec, ← mulVec_neg, ← h2 k,
    mulVec_mulVec]

lemma six_closure (p : SixSite) : casimir (spinOn (sixSp n) 1 + (spinOn (sixSp n) 0 + spinOn (sixSp n) 2) +
    (spinOn (sixSp n) 3 + spinOn (sixSp n) 4)) *ᵥ e p = cas (n + 1) • e p := by
  have c : ∀ I : Fin 6, I ≠ 5 → Comm (spinOn (sixSp n) I) (spinOn (sixSp n) 5) := fun I hI => six_Comm hI
  have h5 : casimir (spinOn (sixSp n) 5) = cas (n + 1) • 1 := spinOn_casimir (sixSp n) 5
  rw [six_casimir_eq (L := spinOn (sixSp n) 5) (fun k => ?_) (fun k => ?_), h5, smul_mulVec, one_mulVec]
  · exact six_add_left (six_add_left (c 1 (by decide)) (six_add_left (c 0 (by decide)) (c 2 (by decide))))
      (six_add_left (c 3 (by decide)) (c 4 (by decide))) k k
  · have := h.inv p k
    rw [Fin.sum_univ_six] at this
    convert this using 2
    simp only [Pi.add_apply]
    abel

lemma K_diag {p : SixSite} (hp : SixValid n p) : 2 * valH p * sixBr e (opKK n) p p =
    cas (n + 1) - cas (sixC n p.1) - cas (2 * p.2.1 + 1) - 1 / 4 := by
  have key := halfOp_anti (pauli1 (n := n)) (x := spinOn (sixSp n) 0 + spinOn (sixSp n) 2)
    (y := spinOn (sixSp n) 3 + spinOn (sixSp n) 4)
    (six_add_right (six_Comm (by decide)) (six_Comm (by decide)))
    (six_add_right (six_Comm (by decide)) (six_Comm (by decide)))
    (six_add_left (six_add_right (six_Comm (by decide)) (six_Comm (by decide)))
      (six_add_right (six_Comm (by decide)) (six_Comm (by decide))))
  have k1 : sixBr e (opKK n * opHH n) p p + sixBr e (opHH n * opKK n) p p =
      (cas (n + 1) - cas (sixC n p.1) - cas (2 * p.2.1 + 1) - 1 / 4) * sixBr e 1 p p := by
    rw [sixBr, sixBr, ← dotProduct_add, ← add_mulVec]
    have : opKK n * opHH n + opHH n * opKK n = casimir _ - casimir _ - casimir _ - _ := key
    rw [this, sub_mulVec, sub_mulVec, sub_mulVec, h.six_closure, h.cas13, h.cas45, smul_mulVec, one_mulVec,
      ← sub_smul, ← sub_smul, ← sub_smul, dotProduct_smul, smul_eq_mul, sixBr, one_mulVec]
  rw [br_right _ h.actH, h.br_left scalarK h.actH, h.br_one] at k1
  simp only [hp, and_self, ite_true, mul_one] at k1
  rw [← k1]; ring

lemma K_two (hn : 1 ≤ n) {p : SixSite} (hp : SixValid n p) :
    sixBr e (opKK n) p (p.1, p.2.1, false) * sixBr e (opKK n) (p.1, p.2.1, false) p +
      sixBr e (opKK n) p (p.1, p.2.1, true) * sixBr e (opKK n) (p.1, p.2.1, true) p =
      valC n p.1 + (cas n + 1 / 2) := by
  have h1 := h.br_mul (opKK n) scalarK p p
  rw [sum_block hp.1 (ρ := p.1) (i := p.2.1) (fun r hr => ?_)] at h1
  · rw [← h1, K_sq, sixBr, add_mulVec, h.actC hn, smul_mulVec, one_mulVec, ← add_smul, dotProduct_smul, h.orth]
    simp [hp]
  · by_contra hne
    have := h.K_rule hn (right_ne_zero_of_mul hne)
    exact hr this

lemma XX (hn : 1 ≤ n) (p q : SixSite) : 16 * sixBr e (opX n * opX n) p q =
    ((n : ℂ) ^ 2 / 2 + n) * (if p = q ∧ SixValid n p then 1 else 0) -
      (2 * valC n q.1 - 1) * sixBr e (opKK n) p q := by
  have e0 : (16 : ℂ) • (opX n * opX n) = (((n : ℂ) + 1) ^ 2 - cas n - 3 / 4) • 1 - (2 : ℂ) • (opKK n * opC n) +
      opKK n - opC n * opC n := by
    rw [X_sq]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, K_sq,
      ← K_comm_C]
    module
  have e1 : 16 * sixBr e (opX n * opX n) p q = sixBr e ((16 : ℂ) • (opX n * opX n)) p q := by
    rw [sixBr, sixBr, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have cc : valC n q.1 * valC n q.1 = ((n : ℂ) + 1) ^ 2 / 4 := by cases q.1 <;> simp [valC] <;> ring
  rw [e1, e0, ← h.br_one]
  simp only [sixBr, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, h.actC hn, mulVec_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, one_mulVec, smul_smul, cc]
  simp only [cas]
  ring

end IsSixBasis

end VolumeGap
