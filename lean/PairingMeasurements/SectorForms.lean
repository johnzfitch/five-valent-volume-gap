/-
The quadratic forms of functions of the two pair spins on one sector, in coordinates.
-/
import PairingMeasurements.SectorMain

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat ConservedQuantity

variable {a : Fin 5 → ℕ} {y : ℕ} {X Y : Op a} {D D' : Dat} {e f : ℕ → SpinIndex a → ℂ}

/-- The sector with the doubled spin `y` of the pair `(0, 4)`. -/
noncomputable def secSp (a : Fin 5 → ℕ) (y : ℝ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  invariantSpace a ⊓ LinearMap.ker (toEuclideanLin (1 - pairFun a 0 4 fun l => if 2 * l = y then 1 else 0))

lemma mem_secSp {v : EuclideanSpace ℂ (SpinIndex a)} : v ∈ secSp a y ↔ (∀ k, tot a k *ᵥ WithLp.ofLp v = 0) ∧ pairCas a 0 4 *ᵥ WithLp.ofLp v = ((rcas y : ℝ) : ℂ) • WithLp.ofLp v := by
  unfold secSp
  rw [Submodule.mem_inf, mem_invariantSpace, LinearMap.mem_ker]
  refine and_congr ⟨fun h k => congrArg WithLp.ofLp (h k), fun h k => (WithLp.ofLp_injective 2) (h k)⟩ ?_
  have h1 : toEuclideanLin (1 - pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) v = 0 ↔ (pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) *ᵥ WithLp.ofLp v = WithLp.ofLp v := by
    constructor
    · intro h
      have h2 : (1 - pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) *ᵥ WithLp.ofLp v = 0 := congrArg WithLp.ofLp h
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at h2
      exact h2.symm
    · intro h
      refine (WithLp.ofLp_injective 2) ?_
      change (1 - pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) *ᵥ WithLp.ofLp v = 0
      rw [sub_mulVec, one_mulVec, h, sub_self]
  rw [h1]
  have hy : (rcas y : ℝ) = (y : ℝ) / 2 * ((y : ℝ) / 2 + 1) := rfl
  constructor
  · intro h
    have h2 : pairCas a 0 4 * (pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) = ((rcas y : ℝ) : ℂ) • pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0 := by
      have h3 : ((rcas y : ℝ) : ℂ) • (pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0) = pairFun a 0 4 (fun _ => ((rcas y : ℝ) : ℂ)) * pairFun a 0 4 fun l => if 2 * l = (y : ℝ) then 1 else 0 := by
        rw [pairFun_const, Matrix.smul_mul, Matrix.one_mul]
      rw [h3, ← pairFun_cas (a := a) (I := 0) (K := 4) (by decide), pairFun_mul, pairFun_mul]
      congr 1; funext l
      split_ifs with h4
      · have : l = (y : ℝ) / 2 := by linarith
        rw [this, hy]; push_cast; ring
      · simp
    have h3 := congrArg (pairCas a 0 4 *ᵥ ·) h
    dsimp only at h3
    rw [← h3, mulVec_mulVec, h2, smul_mulVec, h]
  · intro h
    rw [pairFun_mulVec_of_spin a 0 4 (l := (y : ℝ) / 2) (by positivity) (by rw [h, hy]), ite_eq_left (by ring), one_smul]

/-- The vector with the coordinates `u`. -/
noncomputable def vec (D : Dat) (e : ℕ → SpinIndex a → ℂ) (u : ℕ → ℂ) : EuclideanSpace ℂ (SpinIndex a) := WithLp.toLp 2 (∑ i ∈ range D.n, u i • e i)

/-- The coordinates of a vector. -/
noncomputable def co (e : ℕ → SpinIndex a → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) (i : ℕ) : ℂ := star (e i) ⬝ᵥ WithLp.ofLp v

lemma vec_mem (h : Frame a y X Y D e) (u : ℕ → ℂ) : vec D e u ∈ secSp a y := by
  rw [mem_secSp]
  change (∀ k, tot a k *ᵥ (∑ i ∈ range D.n, u i • e i) = 0) ∧ pairCas a 0 4 *ᵥ (∑ i ∈ range D.n, u i • e i) = _ • ∑ i ∈ range D.n, u i • e i
  constructor
  · intro k
    rw [mulVec_sum]
    exact sum_eq_zero fun i hi => by rw [mulVec_smul, h.inv i (mem_range.1 hi), smul_zero]
  · rw [mulVec_sum, smul_sum]
    exact sum_congr rfl fun i hi => by rw [mulVec_smul, h.sec i (mem_range.1 hi), smul_comm]

lemma vec_co (h : Frame a y X Y D e) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ secSp a y) : vec D e (co e v) = v := by
  rw [mem_secSp] at hv
  exact (WithLp.ofLp_injective 2) (h.span _ hv.1 hv.2).symm

lemma co_vec (h : Frame a y X Y D e) (u : ℕ → ℂ) {i : ℕ} (hi : i < D.n) : co e (vec D e u) i = u i := by
  change star (e i) ⬝ᵥ (∑ j ∈ range D.n, u j • e j) = _
  rw [dotProduct_sum, sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hne => ?_]
  · rw [dotProduct_smul, h.orth i hi i hi, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [dotProduct_smul, h.orth i hi j (mem_range.1 hj), ite_eq_right (Ne.symm hne), smul_zero]

lemma inner_co (h : Frame a y X Y D e) {v w : EuclideanSpace ℂ (SpinIndex a)} (hw : w ∈ secSp a y) :
    inner ℂ v w = ∑ i ∈ range D.n, star (co e v i) * co e w i := by
  rw [mem_secSp] at hw
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact parseval h hw.1 hw.2

/-- A function of the diagonal pair in the coordinates. -/
lemma form_diag {I K : Fin 5} (h : Frame a y (pairCas a I K) Y D e) (g : ℝ → ℝ) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ secSp a y) :
    Form.form a I K g v = ∑ i ∈ range D.n, g (D.ell i) * ‖co e v i‖ ^ 2 := by
  have h1 : toEuclideanLin (Form.fn a I K g) v = vec D e fun i => (g (D.ell i) : ℂ) * co e v i := by
    conv_lhs => rw [← vec_co h hv]
    refine (WithLp.ofLp_injective 2) ?_
    change Form.fn a I K g *ᵥ (∑ i ∈ range D.n, co e v i • e i) = ∑ i ∈ range D.n, ((g (D.ell i) : ℂ) * co e v i) • e i
    rw [mulVec_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mulVec_smul, Form.fn, pairFun_mulVec_of_spin a I K (D.ell_nonneg i) (h.diag i (mem_range.1 hi)), smul_smul, mul_comm]
  unfold Form.form
  rw [h1, inner_co h (vec_mem h _), Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [co_vec h _ (mem_range.1 hi)]
  have h2 : star (co e v i) * ((g (D.ell i) : ℂ) * co e v i) = ((g (D.ell i) * ‖co e v i‖ ^ 2 : ℝ) : ℂ) := by
    have : star (co e v i) * co e v i = ((‖co e v i‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, ← this]; ring
  rw [h2, Complex.ofReal_re]

lemma norm_co (h : Frame a y X Y D e) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ secSp a y) : ‖v‖ ^ 2 = ∑ i ∈ range D.n, ‖co e v i‖ ^ 2 := by
  have h1 := inner_co h (v := v) hv
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ i, star (co e v i) * co e v i = ((‖co e v i‖ ^ 2 : ℝ) : ℂ) := fun i => by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h1
  refine Complex.ofReal_injective ?_
  push_cast at h1 ⊢
  exact h1

/-- The transform to the second basis. -/
noncomputable def tr (D : Dat) (P : ℕ → ℕ → ℝ) (u : ℕ → ℂ) (κ : ℕ) : ℂ := ∑ i ∈ range D.n, ((√(wgt D i) * P κ i : ℝ) : ℂ) * u i

/-- **One sector in coordinates**: `(J₂ + J₃)²` is diagonal, and a function of `(J₃ + J₄)²` is given by the orthonormal polynomials `P`. -/
theorem reduction {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ} (m : Model S d b H) :
    ∃ P : ℕ → ℕ → ℝ, (dat _ _ _ _ m.F).Sys (wgt (dat _ _ _ _ m.F)) P ∧
      ∀ v ∈ secSp (ThreePairings.spins S d b) (yy d b H), ∀ g : ℝ → ℝ,
        Form.form (ThreePairings.spins S d b) 1 2 g v = ∑ i ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).ell i) * ‖co m.e v i‖ ^ 2 ∧
        Form.form (ThreePairings.spins S d b) 2 3 g v = ∑ κ ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).kay κ) * ‖tr (dat _ _ _ _ m.F) P (co m.e v) κ‖ ^ 2 := by
  have hn := num_dual m.F m.F'
  have hk := ell_dual m.F m.F'
  obtain ⟨P, θ, hθ, hP, hef⟩ := join m.he m.hf hn hk
  refine ⟨P, hP, fun v hv g => ⟨form_diag m.he g hv, ?_⟩⟩
  rw [form_diag m.hf g hv, hn]
  refine sum_congr rfl fun κ hκ => ?_
  have hκ' := mem_range.1 hκ
  rw [hk]
  have hv' := mem_secSp.1 hv
  have h1 : star (θ κ • m.f κ) ⬝ᵥ WithLp.ofLp v = tr (dat _ _ _ _ m.F) P (co m.e v) κ := by
    rw [parseval m.he hv'.1 hv'.2]
    refine sum_congr rfl fun i hi => ?_
    rw [hef i (mem_range.1 hi) κ hκ', Complex.star_def, Complex.conj_ofReal]; rfl
  have h2 : ‖θ κ‖ = 1 := by
    have h3 := congrArg norm (hθ κ)
    rw [norm_mul, norm_star, norm_one] at h3
    nlinarith [norm_nonneg (θ κ)]
  rw [← h1, star_smul, smul_dotProduct, norm_smul, norm_star, h2, one_mul]; rfl

end PairingMeasurements.SectorRow
