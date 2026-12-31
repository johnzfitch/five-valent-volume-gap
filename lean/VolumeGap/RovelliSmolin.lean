/-
"The Volume Gap at Five-Valent Vertices", Theorem 9.1: the Rovelli-Smolin operator has a uniform gap at
a five-valent vertex with an edge of spin `1/2`.

The matrix `q̂_T = -4i J·(J × J)` is anti-Hermitian. Its absolute value `|q̂_T|` is described by two
properties: it is positive semidefinite and its square is `q̂_Tᴴ q̂_T`.
-/
import VolumeGap.SpinHalf
import Mathlib.Analysis.Matrix.PosDef

namespace VolumeGap

open Matrix Finset Module
open scoped ComplexOrder

/-! ### FROZEN definitions and statements -/

/-- `q̂_{IKL} = -4i J_I·(J_K × J_L)`. -/
noncomputable def qHat {n : ℕ} (a : Fin n → ℕ) (I K L : Fin n) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := (-4 * Complex.I) • tripleProduct a I K L

/-- The sum over the triples `I < K < L`. -/
def tripleSum {n : ℕ} {β : Type*} [AddCommMonoid β] (R : Fin n → Fin n → Fin n → β) : β :=
  ∑ I, ∑ K, ∑ L, if I < K ∧ K < L then R I K L else 0

/-! ### Helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

lemma psd_re_nonneg {R : Matrix ι ι ℂ} (hR : R.PosSemidef) (φ : ι → ℂ) : 0 ≤ (star φ ⬝ᵥ (R *ᵥ φ)).re :=
  (Complex.le_def.1 (hR.dotProduct_mulVec_nonneg φ)).1

lemma star_dot_self_re (φ : ι → ℂ) : (star φ ⬝ᵥ φ).re = ∑ i, ‖φ i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- A positive semidefinite root on an eigenvector. -/
lemma psd_root {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {φ : ι → ℂ} {v : ℝ} (hv : 0 ≤ v)
    (h : (R * R) *ᵥ φ = (v : ℂ) • φ) : R *ᵥ φ = ((√v : ℝ) : ℂ) • φ := by
  have hzero : ∀ θ : ι → ℂ, (star θ ⬝ᵥ θ).re ≤ 0 → θ = 0 := by
    intro θ hθ
    rw [star_dot_self_re] at hθ
    funext i
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖θ i‖).1
      (le_antisymm hθ (sum_nonneg fun i _ => sq_nonneg _)) i (mem_univ i)
    simpa using h1
  set r : ℝ := √v with hr
  have hrr : ((r : ℝ) : ℂ) * r = v := by rw [← Complex.ofReal_mul, hr, Real.mul_self_sqrt hv]
  set θ := R *ᵥ φ - (r : ℂ) • φ with hθ
  have h1 : R *ᵥ θ = (-(r : ℂ)) • θ := by
    rw [hθ, mulVec_sub, mulVec_mulVec, h, mulVec_smul, ← hrr]
    module
  rcases (Real.sqrt_nonneg v).eq_or_lt with h0 | h0
  · have hr0 : r = 0 := h0.symm
    have e : θ = R *ᵥ φ := by rw [hθ, hr0]; simp
    have h2 : star (R *ᵥ φ) ⬝ᵥ (R *ᵥ φ) = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, hR.1.eq, ← e, h1, hr0]; simp
    rw [hr0, hzero (R *ᵥ φ) (by rw [h2]; simp)]; simp
  · have h2 := psd_re_nonneg hR θ
    rw [h1, dotProduct_smul, smul_eq_mul, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at h2
    have h3 : θ = 0 := hzero θ (by nlinarith)
    exact sub_eq_zero.1 h3

/-- What the lower bound needs to know of `R`: it acts on the eigenvectors of `|q|²` by nonnegative numbers,
at least `κ` where `|q|² ≥ 3`. -/
def HalfGap (κ : ℝ) (q R : Matrix ι ι ℂ) : Prop :=
  ∀ (φ : ι → ℂ) (v : ℝ), 0 ≤ v → (qᴴ * q) *ᵥ φ = (v : ℂ) • φ →
    ∃ r : ℝ, 0 ≤ r ∧ R *ᵥ φ = (r : ℂ) • φ ∧ (3 ≤ v → κ ≤ r)

lemma HalfGap.neg {κ : ℝ} {q R : Matrix ι ι ℂ} (h : HalfGap κ q R) : HalfGap κ (-q) R := by
  intro φ v hv h'
  rw [conjTranspose_neg, neg_mul_neg] at h'
  exact h φ v hv h'

/-- Two commuting vector operators with sum zero on `φ` have the same Casimir there. -/
lemma casimir_eq_of_add {S L : Fin 3 → Matrix ι ι ℂ} (hc : ∀ k, S k * L k = L k * S k) {φ : ι → ℂ}
    (h : ∀ k, (S k + L k) *ᵥ φ = 0) : casimir S *ᵥ φ = casimir L *ᵥ φ := by
  have h1 : ∀ k, S k *ᵥ φ = -(L k *ᵥ φ) := fun k => by
    have := h k; rw [add_mulVec] at this; exact eq_neg_of_add_eq_zero_left this
  have h2 : ∀ k, L k *ᵥ φ = -(S k *ᵥ φ) := fun k => by rw [h1 k, neg_neg]
  unfold casimir
  rw [sum_mulVec, sum_mulVec]
  refine sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, h1 k, mulVec_neg, mulVec_mulVec, hc k, ← mulVec_mulVec, ← mulVec_neg, ← h2 k,
    mulVec_mulVec]

end Helpers

/-- At a site one of the two complementary triangles is not degenerate, if there is a second site. -/
lemma site_good {b₁ b₂ b₃ b₄ : ℕ} {p q : ℤ × ℤ}
    (hp : p ∈ gridSite 1 b₁ b₂ b₃ b₄) (hq : q ∈ gridSite 1 b₁ b₂ b₃ b₄) (hpq : p ≠ q) :
    (p.2 + 1 ≤ b₁ + b₂ ∧ (b₁ : ℤ) - b₂ + 2 ≤ p.2 + 1 ∧ (b₂ : ℤ) - b₁ + 2 ≤ p.2 + 1) ∨
      (p.1 + 1 ≤ b₃ + b₄ ∧ (b₃ : ℤ) - b₄ + 2 ≤ p.1 + 1 ∧ (b₄ : ℤ) - b₃ + 2 ≤ p.1 + 1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  rw [mem_gridSite] at hp hq
  have hne : p1 ≠ q1 ∨ p2 ≠ q2 := by
    by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
  dsimp only at hp hq ⊢
  push_cast at hp hq
  have hp' : p2 = p1 + 1 ∨ p2 = p1 - 1 := by omega
  have hq' : q2 = q1 + 1 ∨ q2 = q1 - 1 := by omega
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;> omega

theorem pair_bound_std {b : Fin 5 → ℕ} (hb : ∀ i, 1 ≤ b i) (h0 : b 0 = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace b)) {κ : ℝ} {R R' : Matrix (SpinIndex b) (SpinIndex b) ℂ}
    (hR : HalfGap κ (qHat b 0 1 2) R) (hR' : HalfGap κ (qHat b 0 3 4) R') {φ : SpinIndex b → ℂ}
    (hφ : ∀ k, (∑ I, spinOn b I k) *ᵥ φ = 0) :
    κ * (star φ ⬝ᵥ φ).re ≤ (star φ ⬝ᵥ ((R + R') *ᵥ φ)).re := by
  obtain ⟨e, e1, -, -, e4, e5, e6⟩ := exists_site_basis b
  -- two sites
  have hcard : 1 < Fintype.card (gridSite (b 0) (b 1) (b 2) (b 3) (b 4)) := by
    have hle : invariantSpace b ≤ Submodule.span ℂ (Set.range fun p => WithLp.toLp 2 (e p)) := by
      intro ψ hψ
      have h := e4 ψ.ofLp fun k => by
        have := (mem_invariantSpace.1 hψ) k
        exact congrArg WithLp.ofLp this
      have h' : ψ = ∑ p, (star (e p) ⬝ᵥ ψ.ofLp) • WithLp.toLp 2 (e p) := by
        apply (WithLp.ofLp_injective 2)
        rw [WithLp.ofLp_sum]
        exact h
      rw [h']
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    exact lt_of_lt_of_le hdim ((Submodule.finrank_mono hle).trans (finrank_range_le_card _))
  -- the two operators at a site
  have site : ∀ p, ∃ d : ℝ, κ ≤ d ∧ (R + R') *ᵥ e p = (d : ℂ) • e p := by
    intro p
    obtain ⟨q, hq⟩ := Fintype.exists_ne_of_one_lt_card hcard p
    have conv : ∀ x, x ∈ gridSite (b 0) (b 1) (b 2) (b 3) (b 4) → x ∈ gridSite 1 (b 1) (b 2) (b 3) (b 4) :=
      fun x hx => by rwa [h0] at hx
    have hg := site_good (p := p.1) (q := q.1) (conv _ p.2) (conv _ q.2) (fun h => hq (Subtype.ext h.symm))
    have hp' := conv _ p.2
    rw [mem_gridSite] at hp'
    have htot : ∀ k, (spinOn b 0 k + spinOn b 1 k + spinOn b 2 k + spinOn b 3 k + spinOn b 4 k) *ᵥ e p = 0 := by
      intro k
      have := e1 p k
      rwa [Fin.sum_univ_five] at this
    have cm := fun {I K : Fin 5} (h : I ≠ K) k => spinOn_commute b h k k
    have c1 : casimir (spinOn b 0 + spinOn b 1 + spinOn b 2) *ᵥ e p = casZ p.1.2 • e p := by
      rw [← e6 p]
      refine casimir_eq_of_add (fun k => ?_) (fun k => ?_)
      · simp only [Pi.add_apply, opL, add_mul, mul_add, cm (show (0 : Fin 5) ≠ 3 by decide),
          cm (show (0 : Fin 5) ≠ 4 by decide), cm (show (1 : Fin 5) ≠ 3 by decide),
          cm (show (1 : Fin 5) ≠ 4 by decide), cm (show (2 : Fin 5) ≠ 3 by decide),
          cm (show (2 : Fin 5) ≠ 4 by decide)]
        abel
      · rw [← htot k]; simp only [Pi.add_apply, opL, add_assoc]
    have c2 : casimir (spinOn b 0 + spinOn b 3 + spinOn b 4) *ᵥ e p = casZ p.1.1 • e p := by
      rw [← e5 p]
      refine casimir_eq_of_add (fun k => ?_) (fun k => ?_)
      · simp only [Pi.add_apply, opK, add_mul, mul_add, cm (show (0 : Fin 5) ≠ 1 by decide),
          cm (show (0 : Fin 5) ≠ 2 by decide), cm (show (3 : Fin 5) ≠ 1 by decide),
          cm (show (3 : Fin 5) ≠ 2 by decide), cm (show (4 : Fin 5) ≠ 1 by decide),
          cm (show (4 : Fin 5) ≠ 2 by decide)]
        abel
      · rw [← htot k]; congr 1; simp only [Pi.add_apply, opK]; abel
    have t1 := triple_sq_mulVec b (show (0 : Fin 5) ≠ 1 by decide) (show (0 : Fin 5) ≠ 2 by decide)
      (show (1 : Fin 5) ≠ 2 by decide) h0 c1
    have t2 := triple_sq_mulVec b (show (0 : Fin 5) ≠ 3 by decide) (show (0 : Fin 5) ≠ 4 by decide)
      (show (3 : Fin 5) ≠ 4 by decide) h0 c2
    rw [heron_value] at t1 t2
    push_cast at hp'
    obtain ⟨r, hr0, hr, hr3⟩ := hR _ _ (heron_nonneg (by omega) (by omega) (by omega) (by omega)) t1
    obtain ⟨r', hr0', hr', hr3'⟩ := hR' _ _ (heron_nonneg (by omega) (by omega) (by omega) (by omega)) t2
    refine ⟨r + r', ?_, by rw [add_mulVec, hr, hr', ← add_smul, Complex.ofReal_add]⟩
    rcases hg with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · have := hr3 (heron_ge (hb 1) (hb 2) g1 g2 g3); linarith
    · have := hr3' (heron_ge (hb 3) (hb 4) g1 g2 g3); linarith
  choose d hd hde using site
  have hexp := e4 φ hφ
  have conj : ∀ p, star φ ⬝ᵥ e p = star (star (e p) ⬝ᵥ φ) := fun p => by
    rw [star_dotProduct]
  have v1 : star φ ⬝ᵥ φ = ∑ p, ((‖star (e p) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    nth_rewrite 2 [hexp]
    rw [dotProduct_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [dotProduct_smul, conj, smul_eq_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have v2 : star φ ⬝ᵥ ((R + R') *ᵥ φ) = ∑ p, ((d p * ‖star (e p) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    nth_rewrite 2 [hexp]
    rw [mulVec_sum, dotProduct_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mulVec_smul, hde, dotProduct_smul, dotProduct_smul, conj, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    ring
  rw [v1, v2, ← Complex.ofReal_sum, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_re, mul_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hd p) (sq_nonneg _)

/-- The same for any numbering of the edges. -/
theorem pair_bound {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (π : Equiv.Perm (Fin 5)) (h0 : a (π 0) = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a)) {κ : ℝ} {R R' : Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hR : HalfGap κ (qHat a (π 0) (π 1) (π 2)) R) (hR' : HalfGap κ (qHat a (π 0) (π 3) (π 4)) R')
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    κ * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin R ψ)).re + (inner ℂ ψ (toEuclideanLin R' ψ)).re := by
  have mv : ∀ {M : Matrix (SpinIndex a) (SpinIndex a) ℂ} (φ : SpinIndex (a ∘ π) → ℂ),
      moveMatrix a π M *ᵥ φ = (M *ᵥ (φ ∘ stateEquiv a π)) ∘ (stateEquiv a π).symm :=
    fun {M} φ => submatrix_mulVec_equiv M φ (stateEquiv a π).symm (stateEquiv a π).symm
  have tr : ∀ {I K L : Fin 5} {M : Matrix (SpinIndex a) (SpinIndex a) ℂ},
      HalfGap κ (qHat a (π I) (π K) (π L)) M → HalfGap κ (qHat (a ∘ π) I K L) (moveMatrix a π M) := by
    intro I K L M hM φ v hv h
    have e : (qHat (a ∘ π) I K L)ᴴ * qHat (a ∘ π) I K L =
        moveMatrix a π ((qHat a (π I) (π K) (π L))ᴴ * qHat a (π I) (π K) (π L)) := by
      rw [map_mul]
      have e1 : qHat (a ∘ π) I K L = moveMatrix a π (qHat a (π I) (π K) (π L)) := by
        unfold qHat; rw [map_smul, moveMatrix_tripleProduct]
      rw [e1]; rfl
    rw [e, mv] at h
    obtain ⟨r, r1, r2, r3⟩ := hM (φ ∘ stateEquiv a π) v hv (by
      funext x
      have := congrFun h (stateEquiv a π x)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply] using this)
    refine ⟨r, r1, ?_, r3⟩
    rw [mv, r2]
    funext x
    simp
  have hdim' : 2 ≤ finrank ℂ (invariantSpace (a ∘ π)) := by
    rw [← stateUnitary_map]
    exact hdim.trans_eq (LinearEquiv.finrank_map_eq (stateUnitary a π).toLinearEquiv _).symm
  have hφ : ∀ k, (∑ I, spinOn (a ∘ π) I k) *ᵥ (stateUnitary a π ψ).ofLp = 0 := fun k =>
    congrArg WithLp.ofLp ((mem_invariantSpace.1 ((stateUnitary_mem a π).2 hψ)) k)
  have key := pair_bound_std (b := a ∘ π) (fun i => ha _) h0 hdim' (tr hR) (tr hR') hφ
  have q : ∀ M : Matrix (SpinIndex a) (SpinIndex a) ℂ, inner ℂ ψ (toEuclideanLin M ψ) =
      star (stateUnitary a π ψ).ofLp ⬝ᵥ (moveMatrix a π M *ᵥ (stateUnitary a π ψ).ofLp) := by
    intro M
    rw [← (stateUnitary a π).inner_map_map, stateUnitary_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    rfl
  have n : ‖ψ‖ ^ 2 = (star (stateUnitary a π ψ).ofLp ⬝ᵥ (stateUnitary a π ψ).ofLp).re := by
    rw [star_dot_self_re, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
  rw [q, q, n, ← Complex.add_re, ← dotProduct_add, ← add_mulVec]
  exact key

lemma qHat_swap {n : ℕ} (a : Fin n → ℕ) (I : Fin n) {K L : Fin n} (h : K ≠ L) :
    qHat a I K L = -qHat a I L K := by unfold qHat; rw [tripleProduct_swap a h, smul_neg]

lemma qHat_cycle {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n} (h1 : I ≠ K) (h2 : I ≠ L) :
    qHat a I K L = qHat a K L I := by unfold qHat; rw [tripleProduct_cycle a h1 h2]

/-- `R` at the triple `{I, K, L}`, whatever the order. -/
def srt {β : Type*} (R : Fin 5 → Fin 5 → Fin 5 → β) (I K L : Fin 5) : β :=
  if I < K ∧ K < L then R I K L else if K < I ∧ I < L then R K I L else R K L I

theorem rs_core {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a)) {κ : ℝ}
    {R : Fin 5 → Fin 5 → Fin 5 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hP : ∀ I K L, I < K → K < L → (R I K L).PosSemidef)
    (hR : ∀ I K L, I < K → K < L → HalfGap κ (qHat a I K L) (R I K L))
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    3 * κ * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin (tripleSum R) ψ)).re := by
  set f : Matrix (SpinIndex a) (SpinIndex a) ℂ → ℝ := fun M => (inner ℂ ψ (toEuclideanLin M ψ)).re with hf
  have f0 : ∀ I K L, I < K → K < L → 0 ≤ f (R I K L) := by
    intro I K L h h'
    have := psd_re_nonneg (hP I K L h h') ψ.ofLp
    rw [hf]
    dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact this
  -- the bound of a pair of complementary triples
  have pr : ∀ I J K L M : Fin 5, ([I, J, K, L, M].Nodup ∧ J < K ∧ L < M) → a I = 1 →
      κ * ‖ψ‖ ^ 2 ≤ f (srt R I J K) + f (srt R I L M) := by
    intro I J K L M ⟨hnd, hJK, hLM⟩ hI
    have hbij : Function.Bijective ![I, J, K, L, M] := by
      refine (Finite.injective_iff_bijective).1 ?_
      have := List.nodup_ofFn.1 (show (List.ofFn ![I, J, K, L, M]).Nodup by simpa [List.ofFn_succ] using hnd)
      exact this
    have gen : ∀ {J K : Fin 5}, I ≠ J → I ≠ K → J < K → HalfGap κ (qHat a I J K) (srt R I J K) := by
      intro J K h1 h2 h3
      unfold srt
      split_ifs with c1 c2
      · exact hR I J K c1.1 c1.2
      · rw [qHat_cycle a h1 h2, qHat_swap a J h2.symm]
        exact (hR J I K c2.1 c2.2).neg
      · rw [qHat_cycle a h1 h2]
        exact hR J K I h3 (by omega)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact pair_bound ha (Equiv.ofBijective _ hbij) hI hdim (gen hnd.1.1 hnd.1.2.1 hJK)
      (gen hnd.1.2.2.1 hnd.1.2.2.2.1 hLM) hψ
  have tot : f (tripleSum R) = f (R 0 1 2) + f (R 0 1 3) + f (R 0 1 4) + f (R 0 2 3) + f (R 0 2 4) +
      f (R 0 3 4) + f (R 1 2 3) + f (R 1 2 4) + f (R 1 3 4) + f (R 2 3 4) := by
    have e : tripleSum R = R 0 1 2 + R 0 1 3 + R 0 1 4 + R 0 2 3 + R 0 2 4 + R 0 3 4 + R 1 2 3 + R 1 2 4 +
        R 1 3 4 + R 2 3 4 := by
      simp only [tripleSum, Fin.sum_univ_five, Fin.isValue, Fin.reduceLT, and_true, and_false,
        false_and, and_self, ite_true, ite_false, add_zero, zero_add]
      abel
    rw [hf]
    dsimp only
    rw [e]
    simp only [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re]
  change _ ≤ f (tripleSum R)
  rw [tot]
  have p012 := f0 0 1 2 (by decide) (by decide)
  have p013 := f0 0 1 3 (by decide) (by decide)
  have p014 := f0 0 1 4 (by decide) (by decide)
  have p023 := f0 0 2 3 (by decide) (by decide)
  have p024 := f0 0 2 4 (by decide) (by decide)
  have p034 := f0 0 3 4 (by decide) (by decide)
  have p123 := f0 1 2 3 (by decide) (by decide)
  have p124 := f0 1 2 4 (by decide) (by decide)
  have p134 := f0 1 3 4 (by decide) (by decide)
  have p234 := f0 2 3 4 (by decide) (by decide)
  obtain ⟨i, hi⟩ := h1
  fin_cases i
  · have x1 := pr 0 1 2 3 4 (by decide) hi
    have x2 := pr 0 1 3 2 4 (by decide) hi
    have x3 := pr 0 1 4 2 3 (by decide) hi
    simp only [srt, Fin.isValue, Fin.reduceLT, and_self, and_true, and_false, ite_true, ite_false] at x1 x2 x3
    linarith
  · have x1 := pr 1 0 2 3 4 (by decide) hi
    have x2 := pr 1 0 3 2 4 (by decide) hi
    have x3 := pr 1 0 4 2 3 (by decide) hi
    simp only [srt, Fin.isValue, Fin.reduceLT, and_self, and_true, and_false, false_and, ite_true,
      ite_false] at x1 x2 x3
    linarith
  · have x1 := pr 2 0 1 3 4 (by decide) hi
    have x2 := pr 2 0 3 1 4 (by decide) hi
    have x3 := pr 2 0 4 1 3 (by decide) hi
    simp only [srt, Fin.isValue, Fin.reduceLT, and_self, and_true, and_false, false_and, ite_true,
      ite_false] at x1 x2 x3
    linarith
  · have x1 := pr 3 0 1 2 4 (by decide) hi
    have x2 := pr 3 0 2 1 4 (by decide) hi
    have x3 := pr 3 0 4 1 2 (by decide) hi
    simp only [srt, Fin.isValue, Fin.reduceLT, and_self, and_true, and_false, false_and, ite_true,
      ite_false] at x1 x2 x3
    linarith
  · have x1 := pr 4 0 1 2 3 (by decide) hi
    have x2 := pr 4 0 2 1 3 (by decide) hi
    have x3 := pr 4 0 3 1 2 (by decide) hi
    simp only [srt, Fin.isValue, Fin.reduceLT, and_self, and_true, and_false, false_and, ite_true,
      ite_false] at x1 x2 x3
    linarith

/-- **Theorem 9.1.** Five positive spins, one of them `1/2`, with `dim Inv ≥ 2`; `R` is the family of the
absolute values `|q̂_T|`. Then `Q_RS = ∑ |q̂_T| ≥ 3√3` on the invariant space. -/
theorem rovelli_smolin_gap {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a))
    {R : Fin 5 → Fin 5 → Fin 5 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hR : ∀ I K L, I < K → K < L → (R I K L).PosSemidef ∧ R I K L * R I K L = (qHat a I K L)ᴴ * qHat a I K L)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    3 * √3 * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin (tripleSum R) ψ)).re := by
  refine rs_core ha h1 hdim (fun I K L h h' => (hR I K L h h').1) (fun I K L h h' φ v hv hφ => ?_) hψ
  refine ⟨√v, Real.sqrt_nonneg v, psd_root (hR I K L h h').1 hv (by rw [(hR I K L h h').2, hφ]),
    fun h3 => Real.sqrt_le_sqrt h3⟩

/-- **Theorem 9.1**, the variant `∑ √|q̂_T|` of Giesel and Thiemann: it is at least `3·3^{1/4}`. Here
`S` is the family of the square roots `√|q̂_T|`. -/
theorem giesel_thiemann_gap {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a))
    {S : Fin 5 → Fin 5 → Fin 5 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hS : ∀ I K L, I < K → K < L → (S I K L).PosSemidef ∧ S I K L ^ 4 = (qHat a I K L)ᴴ * qHat a I K L)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    3 * (3 : ℝ) ^ ((1 : ℝ) / 4) * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin (tripleSum S) ψ)).re := by
  refine rs_core ha h1 hdim (fun I K L h h' => (hS I K L h h').1) (fun I K L h h' φ v hv hφ => ?_) hψ
  obtain ⟨p1, p2⟩ := hS I K L h h'
  have p3 : (S I K L * S I K L).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (S I K L)
    rwa [p1.1.eq] at this
  have h4 := psd_root p3 hv (by
    rw [show S I K L * S I K L * (S I K L * S I K L) = S I K L ^ 4 by noncomm_ring, p2, hφ])
  refine ⟨√(√v), Real.sqrt_nonneg _, psd_root p1 (Real.sqrt_nonneg v) h4, fun h3 => ?_⟩
  have e : (3 : ℝ) ^ ((1 : ℝ) / 4) = √(√3) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [e]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h3)

end VolumeGap
