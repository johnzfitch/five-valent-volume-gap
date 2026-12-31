/-
"The Volume Gap at Five-Valent Vertices", Theorem 11.2 (the su(2) ladder without defect): the splitting,
in coordinates on one index set.

The spaces `V_{-s}, …, V_s` are the coordinate spaces of the levels `deg = 0, …, t + 1`, `2s = t + 1`, and
`M` is one matrix that raises the level by one. A run starts at a vector that `Mᵀ` kills. The vectors of
all runs form an orthonormal basis (`ladder_core`). The final statements are in `LadderSplit.lean`.
-/
import VolumeGap.SuTwoLadder

namespace VolumeGap

open Matrix Finset

/-- A symmetric matrix that maps a subspace into itself has an orthonormal basis of eigenvectors there. -/
lemma exists_eigenbasis_submodule {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.IsHermitian) (P : Submodule ℝ (ι → ℝ)) (hP : ∀ x ∈ P, G *ᵥ x ∈ P) :
    ∃ (m : ℕ) (e : Fin m → ι → ℝ) (a : Fin m → ℝ), (∀ i, e i ∈ P) ∧
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧ (∀ i, G *ᵥ e i = a i • e i) ∧
      ∀ x ∈ P, (∀ i, e i ⬝ᵥ x = 0) → x = 0 := by
  set Q : Submodule ℝ (EuclideanSpace ℝ ι) := P.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap with hQ
  have hs : (toEuclideanLin G).IsSymmetric := isSymmetric_toEuclideanLin_iff.2 hG
  have hinv : ∀ x ∈ Q, toEuclideanLin G x ∈ Q := fun x hx => hP _ hx
  have hs' := hs.restrict_invariant hinv
  let b := hs'.eigenvectorBasis rfl
  have inner_eq : ∀ x y : EuclideanSpace ℝ ι, inner ℝ x y = (x.ofLp) ⬝ᵥ (y.ofLp) := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine ⟨_, fun i => (b i : EuclideanSpace ℝ ι).ofLp, hs'.eigenvalues rfl, fun i => (b i).2, fun i j => ?_,
    fun i => ?_, fun x hx h => ?_⟩
  · rw [← inner_eq]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  · have h := congrArg (fun z : Q => (z : EuclideanSpace ℝ ι).ofLp) (hs'.apply_eigenvectorBasis rfl i)
    exact h
  · have h0 : (⟨WithLp.toLp 2 x, hx⟩ : Q) = 0 := by
      refine b.repr.injective (PiLp.ext fun i => ?_)
      rw [map_zero, b.repr_apply_apply]
      exact (inner_eq _ _).trans (h i)
    exact congrArg (fun z : Q => (z : EuclideanSpace ℝ ι).ofLp) h0

section Core

variable {ι : Type*} [Fintype ι]

/-- The vector `v` is supported on the level `k`. -/
def OnLevel (deg : ι → ℕ) (k : ℕ) (v : ι → ℝ) : Prop := ∀ i, deg i ≠ k → v i = 0

omit [Fintype ι] in
lemma OnLevel.smul {deg : ι → ℕ} {k : ℕ} {v : ι → ℝ} (h : OnLevel deg k v) (a : ℝ) : OnLevel deg k (a • v) :=
  fun i hi => by rw [Pi.smul_apply, h i hi, smul_zero]

lemma dot_mulVec_transpose (M : Matrix ι ι ℝ) (x y : ι → ℝ) : (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

variable {deg : ι → ℕ} {M : Matrix ι ι ℝ} (hgr : ∀ i j, M i j ≠ 0 → deg i = deg j + 1)

include hgr

lemma OnLevel.up {k : ℕ} {v : ι → ℝ} (h : OnLevel deg k v) : OnLevel deg (k + 1) (M *ᵥ v) := by
  intro i hi
  refine sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have h3 := hgr i j h1
  exact h2 (h j (by omega))

lemma OnLevel.down {k : ℕ} {v : ι → ℝ} (h : OnLevel deg (k + 1) v) : OnLevel deg k (Mᵀ *ᵥ v) := by
  intro i hi
  refine sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have h3 := hgr j i h1
  exact h2 (h j (by omega))

lemma OnLevel.down_zero {v : ι → ℝ} (h : OnLevel deg 0 v) : Mᵀ *ᵥ v = 0 := by
  funext i
  refine sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have h3 := hgr j i h1
  exact h2 (h j (by omega))

lemma OnLevel.up_top {T : ℕ} (hdeg : ∀ i, deg i ≤ T) {v : ι → ℝ} (h : OnLevel deg T v) : M *ᵥ v = 0 := by
  funext i
  refine sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have h3 := hgr i j h1
  have h4 := hdeg i
  exact h2 (h j (by omega))

omit hgr in
/-- The transported vector of a run. -/
noncomputable def climb (M : Matrix ι ι ℝ) (A : ℕ → ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | j + 1 => (√(A j))⁻¹ • (M *ᵥ climb M A v j)

lemma climb_level {A : ℕ → ℝ} {v : ι → ℝ} {k : ℕ} (hv : OnLevel deg k v) (j : ℕ) :
    OnLevel deg (k + j) (climb M A v j) := by
  induction j with
  | zero => exact hv
  | succ j ih => exact (ih.up hgr).smul _

/-- One run: `M` and `Mᵀ` move along the transported vectors with the factors `√(A j)`. -/
lemma climb_run {t : ℕ} {γ : ℕ → ℝ}
    (hc : ∀ k, 0 < k → k < t + 1 → ∀ w, OnLevel deg k w → Mᵀ *ᵥ (M *ᵥ w) = M *ᵥ (Mᵀ *ᵥ w) + γ k • w)
    {A : ℕ → ℝ} {v : ι → ℝ} {k L : ℕ} (hv : OnLevel deg k v) (hkL : k + L ≤ t + 1)
    (hpos : ∀ j < L, 0 < A j) (hA : ∀ j, A (j + 1) = A j + γ (k + j + 1))
    (h0 : Mᵀ *ᵥ (M *ᵥ v) = A 0 • v) :
    (∀ j < L, M *ᵥ climb M A v j = √(A j) • climb M A v (j + 1)) ∧
    (∀ j < L, Mᵀ *ᵥ climb M A v (j + 1) = √(A j) • climb M A v j) ∧
    (k + L < t + 1 → Mᵀ *ᵥ (M *ᵥ climb M A v L) = A L • climb M A v L) := by
  have hne : ∀ j < L, √(A j) ≠ 0 := fun j hj => (Real.sqrt_pos.2 (hpos j hj)).ne'
  have h1 : ∀ j < L, M *ᵥ climb M A v j = √(A j) • climb M A v (j + 1) := fun j hj => by
    rw [climb, smul_smul, mul_inv_cancel₀ (hne j hj), one_smul]
  have h2 : ∀ j < L, Mᵀ *ᵥ (M *ᵥ climb M A v j) = A j • climb M A v j →
      Mᵀ *ᵥ climb M A v (j + 1) = √(A j) • climb M A v j := fun j hj h => by
    rw [climb, mulVec_smul, h, smul_smul]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (hne j hj), Real.mul_self_sqrt (hpos j hj).le]
  have h3 : ∀ j ≤ L, (k + j < t + 1 ∨ j = 0) → Mᵀ *ᵥ (M *ᵥ climb M A v j) = A j • climb M A v j := by
    intro j
    induction j with
    | zero => intro _ _; exact h0
    | succ j ih =>
      intro hj hj'
      have h4 := h2 j (by omega) (ih (by omega) (by omega))
      rw [hc (k + j + 1) (by omega) (by omega) _ (climb_level hgr hv (j + 1)), h4, mulVec_smul,
        h1 j (by omega), smul_smul, Real.mul_self_sqrt (hpos j (by omega)).le, ← add_smul, hA]
  exact ⟨h1, fun j hj => h2 j hj (h3 j hj.le (by omega)), fun h => h3 L le_rfl (Or.inl h)⟩

omit hgr in
/-- The transported vectors of an orthonormal family of starts are orthonormal. -/
lemma runs_orthonormal {P : Type*} [DecidableEq P] {L : P → ℕ} {A : P → ℕ → ℝ} {E : P → ℕ → ι → ℝ}
    (hpos : ∀ p, ∀ j < L p, 0 < A p j)
    (up : ∀ p, ∀ j < L p, M *ᵥ E p j = √(A p j) • E p (j + 1))
    (down : ∀ p, ∀ j < L p, Mᵀ *ᵥ E p (j + 1) = √(A p j) • E p j)
    (h0 : ∀ p, Mᵀ *ᵥ E p 0 = 0) (hst : ∀ p q, E p 0 ⬝ᵥ E q 0 = if p = q then 1 else 0) :
    ∀ i j p q, i ≤ L p → j ≤ L q → E p i ⬝ᵥ E q j = if p = q ∧ i = j then 1 else 0 := by
  have hne : ∀ p, ∀ j < L p, √(A p j) ≠ 0 := fun p j hj => (Real.sqrt_pos.2 (hpos p j hj)).ne'
  have start : ∀ p q j, j < L q → E p 0 ⬝ᵥ E q (j + 1) = 0 := fun p q j hj => by
    have h : (M *ᵥ E q j) ⬝ᵥ E p 0 = 0 := by rw [dot_mulVec_transpose, h0, dotProduct_zero]
    rw [up q j hj, smul_dotProduct, smul_eq_mul] at h
    rw [dotProduct_comm]
    exact (mul_eq_zero.1 h).resolve_left (hne q j hj)
  intro i
  induction i with
  | zero =>
    rintro (_ | j) p q hi hj
    · rw [hst]; simp
    · rw [start p q j (by omega), ite_eq_right (by omega)]
  | succ i ih =>
    rintro (_ | j) p q hi hj
    · rw [dotProduct_comm, start q p i (by omega), ite_eq_right (by omega)]
    · have h : (M *ᵥ E p i) ⬝ᵥ E q (j + 1) = √(A q j) * (E p i ⬝ᵥ E q j) := by
        rw [dot_mulVec_transpose, down q j (by omega), dotProduct_smul, smul_eq_mul]
      rw [up p i (by omega), smul_dotProduct, smul_eq_mul, ih j p q (by omega) (by omega)] at h
      refine mul_left_cancel₀ (hne p i (by omega)) (h.trans ?_)
      by_cases hpq : p = q ∧ i = j
      · obtain ⟨rfl, rfl⟩ := hpq
        simp
      · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq ⟨h.1, Nat.succ.inj h.2⟩), mul_zero, mul_zero]

/-- The transported vectors span: the first level of a vector orthogonal to them is a start. -/
lemma runs_complete {P : Type*} {k L : P → ℕ} {A : P → ℕ → ℝ} {E : P → ℕ → ι → ℝ}
    (lev : ∀ p j, OnLevel deg (k p + j) (E p j))
    (up : ∀ p, ∀ j < L p, M *ᵥ E p j = √(A p j) • E p (j + 1)) (top : ∀ p, M *ᵥ E p (L p) = 0)
    (hst : ∀ l x, OnLevel deg l x → Mᵀ *ᵥ x = 0 → (∀ p, k p = l → E p 0 ⬝ᵥ x = 0) → x = 0)
    {x : ι → ℝ} (hx : ∀ p, ∀ j ≤ L p, E p j ⬝ᵥ x = 0) : x = 0 := by
  classical
  suffices h : ∀ l, ∀ x : ι → ℝ, (∀ p, ∀ j ≤ L p, E p j ⬝ᵥ x = 0) → ∀ i, deg i = l → x i = 0 from
    funext fun i => h _ x hx i rfl
  intro l
  induction l with
  | zero =>
    intro x hx i hi
    set y : ι → ℝ := fun i => if deg i = 0 then x i else 0 with hy
    have hyl : OnLevel deg 0 y := fun i hi => by simp [hy, hi]
    have := hst 0 y hyl (hyl.down_zero hgr) fun p hp => by
      rw [← hx p 0 (Nat.zero_le _)]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : deg i = 0
      · simp [hy, h]
      · rw [lev p 0 i (by omega), zero_mul, zero_mul]
    simpa [hy, hi] using congrFun this i
  | succ l ih =>
    intro x hx i hi
    set y : ι → ℝ := fun i => if deg i = l + 1 then x i else 0 with hy
    have hyl : OnLevel deg (l + 1) y := fun i hi => by simp [hy, hi]
    have hyo : ∀ p, ∀ j ≤ L p, E p j ⬝ᵥ y = 0 := by
      intro p j hj
      by_cases h : k p + j = l + 1
      · rw [← hx p j hj]
        refine sum_congr rfl fun i _ => ?_
        by_cases h' : deg i = l + 1
        · simp [hy, h']
        · rw [lev p j i (by omega), zero_mul, zero_mul]
      · refine sum_eq_zero fun i _ => ?_
        by_cases h' : deg i = l + 1
        · rw [lev p j i (by omega), zero_mul]
        · rw [hyl i h', mul_zero]
    have hd : Mᵀ *ᵥ y = 0 := by
      have h1 := ih (Mᵀ *ᵥ y) fun p j hj => by
        rw [← dot_mulVec_transpose]
        rcases Nat.lt_or_ge j (L p) with h | h
        · rw [up p j h, smul_dotProduct, hyo p (j + 1) h, smul_zero]
        · rw [show j = L p by omega, top, zero_dotProduct]
      funext i
      by_cases h : deg i = l
      · exact h1 i h
      · exact hyl.down hgr i h
    have := hst (l + 1) y hyl hd fun p _ => hyo p 0 (Nat.zero_le _)
    simpa [hy, hi] using congrFun this i

/-- **Theorem 11.2, the splitting on one index set.** The run `p` starts on the level `k p` and has
`L p` links with the squares `A p j`. Either it is centred, `2 k + L = t + 1`, `k > 0`, and `A j` is
`(j + 1)(L - j)/4`; or it is the full range, and `A j` is that value for `L = t + 1` plus some `δ ≥ 0`. -/
theorem ladder_core {t : ℕ} (hdeg : ∀ i, deg i ≤ t + 1)
    (hc : ∀ k, 0 < k → k < t + 1 → ∀ w, OnLevel deg k w →
      Mᵀ *ᵥ (M *ᵥ w) = M *ᵥ (Mᵀ *ᵥ w) + (-(((k : ℝ) - ((t : ℝ) + 1) / 2) / 2)) • w)
    (h0 : ∀ w, OnLevel deg 0 w → ((t : ℝ) + 1) / 4 * (w ⬝ᵥ w) ≤ (M *ᵥ w) ⬝ᵥ (M *ᵥ w))
    (h1 : ∀ w, OnLevel deg (t + 1) w → ((t : ℝ) + 1) / 4 * (w ⬝ᵥ w) ≤ (Mᵀ *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ w)) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (k L : P → ℕ) (A : P → ℕ → ℝ) (E : P → ℕ → ι → ℝ),
      (∀ p, (0 < k p ∧ 2 * k p + L p = t + 1 ∧ ∀ j : ℕ, A p j = ((j : ℝ) + 1) * (L p - j) / 4) ∨
        (k p = 0 ∧ L p = t + 1 ∧ ∃ δ, 0 ≤ δ ∧ ∀ j : ℕ, A p j = δ + ((j : ℝ) + 1) * ((t : ℝ) + 1 - j) / 4)) ∧
      (∀ p j, OnLevel deg (k p + j) (E p j)) ∧
      (∀ i j p q, i ≤ L p → j ≤ L q → E p i ⬝ᵥ E q j = if p = q ∧ i = j then 1 else 0) ∧
      (∀ p, ∀ j < L p, M *ᵥ E p j = √(A p j) • E p (j + 1)) ∧
      (∀ p, ∀ j < L p, Mᵀ *ᵥ E p (j + 1) = √(A p j) • E p j) ∧
      (∀ p, Mᵀ *ᵥ E p 0 = 0) ∧ (∀ p, M *ᵥ E p (L p) = 0) ∧
      ∀ x, (∀ p, ∀ j ≤ L p, E p j ⬝ᵥ x = 0) → x = 0 := by
  classical
  -- the starts
  let K : ℕ → Submodule ℝ (ι → ℝ) := fun k =>
    { carrier := {v | OnLevel deg k v ∧ Mᵀ *ᵥ v = 0}
      add_mem' := fun {a b} ha hb => ⟨fun i hi => by rw [Pi.add_apply, ha.1 i hi, hb.1 i hi, add_zero],
        by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ => rfl, mulVec_zero _⟩
      smul_mem' := fun a v hv => ⟨hv.1.smul a, by rw [mulVec_smul, hv.2, smul_zero]⟩ }
  have hdot : ∀ w : ι → ℝ, (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ w)) := fun w => dot_mulVec_transpose _ _ _
  have hK1 : ∀ k, 0 < k → ∀ v, v ∈ K k → v = 0 ∨ (k < t + 1 ∧
      Mᵀ *ᵥ (M *ᵥ v) = (-(((k : ℝ) - ((t : ℝ) + 1) / 2) / 2)) • v) := by
    rintro k hk v ⟨hv1, hv2⟩
    rcases lt_trichotomy k (t + 1) with h | h | h
    · right; refine ⟨h, ?_⟩; rw [hc k hk h v hv1, hv2, mulVec_zero, zero_add]
    · left
      by_contra hne
      have h2 := h1 v (h ▸ hv1)
      rw [hv2, dotProduct_zero] at h2
      have h3 := dotProduct_self_pos hne
      have : 0 < ((t : ℝ) + 1) / 4 * (v ⬝ᵥ v) := by positivity
      linarith
    · left; funext i; exact hv1 i (by have := hdeg i; omega)
  have hG : (Mᵀ * M).IsHermitian := by
    have := isHermitian_conjTranspose_mul_self M
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hinv : ∀ k, ∀ x ∈ K k, (Mᵀ * M) *ᵥ x ∈ K k := by
    intro k x hx
    rw [← mulVec_mulVec]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h2 : OnLevel deg 0 (Mᵀ *ᵥ (M *ᵥ x)) := (hx.1.up hgr).down hgr
      exact ⟨h2, h2.down_zero hgr⟩
    · rcases hK1 k hk x hx with rfl | ⟨-, h⟩
      · rw [mulVec_zero, mulVec_zero]; exact (K k).zero_mem
      · rw [h]; exact (K k).smul_mem _ hx
  choose m e a he1 he2 he3 he4 using fun k => exists_eigenbasis_submodule hG (K k) (hinv k)
  have hne : ∀ k i, 0 < e k i ⬝ᵥ e k i := fun k i => by rw [he2, ite_eq_left rfl]; exact one_pos
  have hne' : ∀ k i, e k i ≠ 0 := fun k i h => by have := hne k i; rw [h, dotProduct_zero] at this; exact lt_irrefl _ this
  have ha0 : ∀ k i, 0 ≤ a k i := by
    intro k i
    have h2 := hdot (e k i)
    rw [mulVec_mulVec, he3, dotProduct_smul, smul_eq_mul, he2, ite_eq_left rfl, mul_one] at h2
    rw [← h2, ← sum_sq_eq_dotProduct]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have ha1 : ∀ k, 0 < k → ∀ i, k < t + 1 ∧ a k i = -(((k : ℝ) - ((t : ℝ) + 1) / 2) / 2) := by
    intro k hk i
    rcases hK1 k hk _ (he1 k i) with h | ⟨h, h'⟩
    · exact absurd h (hne' k i)
    · refine ⟨h, ?_⟩
      rw [mulVec_mulVec, he3] at h'
      have := congrArg (e k i ⬝ᵥ ·) h'
      simpa [dotProduct_smul, he2] using this
  have ha2 : ∀ i, ((t : ℝ) + 1) / 4 ≤ a 0 i := by
    intro i
    have h2 := h0 _ (he1 0 i).1
    rwa [hdot, mulVec_mulVec, he3, dotProduct_smul, smul_eq_mul, he2, ite_eq_left rfl, mul_one, mul_one] at h2
  -- the runs
  let k : (Σ k : Fin (t + 2), Fin (m k)) → ℕ := fun p => p.1
  let L : (Σ k : Fin (t + 2), Fin (m k)) → ℕ := fun p => t + 1 - 2 * k p
  let A : (Σ k : Fin (t + 2), Fin (m k)) → ℕ → ℝ := fun p j =>
    if k p = 0 then a p.1 p.2 - ((t : ℝ) + 1) / 4 + ((j : ℝ) + 1) * ((t : ℝ) + 1 - j) / 4
    else ((j : ℝ) + 1) * (L p - j) / 4
  let v : (Σ k : Fin (t + 2), Fin (m k)) → ι → ℝ := fun p => e p.1 p.2
  have hkL : ∀ p, 2 * k p ≤ t + 1 := by
    intro p
    rcases Nat.eq_zero_or_pos (k p) with h | h
    · omega
    · have h2 := (ha1 (k p) h p.2).2
      have h3 := ha0 (k p) p.2
      rw [h2] at h3
      have : 2 * (k p : ℝ) ≤ t + 1 := by linarith
      exact_mod_cast this
  have hLk : ∀ p, 2 * k p + L p = t + 1 := fun p => by have := hkL p; simp only [L]; omega
  have hpos : ∀ p, ∀ j < L p, 0 < A p j := by
    intro p j hj
    simp only [A]
    split_ifs with h
    · have h2 := ha2 (i := (cast (by simp only [k] at h; rw [h]) p.2))
      have h3 : ((t : ℝ) + 1) / 4 ≤ a p.1 p.2 := by
        obtain ⟨⟨q, hq⟩, i⟩ := p
        simp only [k] at h
        subst h
        exact ha2 i
      have h4 : (j : ℝ) + 1 ≤ t + 1 := by exact_mod_cast (by have := hLk p; omega)
      have : 0 < ((j : ℝ) + 1) * ((t : ℝ) + 1 - j) := mul_pos (by positivity) (by linarith)
      linarith
    · have h4 : (j : ℝ) + 1 ≤ L p := by exact_mod_cast hj
      have : 0 < ((j : ℝ) + 1) * ((L p : ℝ) - j) := mul_pos (by positivity) (by linarith)
      linarith
  have hstep : ∀ p, ∀ j : ℕ, A p (j + 1) = A p j + -((((k p + j + 1 : ℕ) : ℝ) - ((t : ℝ) + 1) / 2) / 2) := by
    intro p j
    have h2 : 2 * (k p : ℝ) + L p = t + 1 := by exact_mod_cast hLk p
    simp only [A]
    split_ifs with h
    · rw [h]; push_cast; ring
    · push_cast; linear_combination (1 / 4 : ℝ) * h2
  have hstart : ∀ p, Mᵀ *ᵥ (M *ᵥ v p) = A p 0 • v p := by
    intro p
    simp only [v]
    rw [mulVec_mulVec, he3]
    congr 1
    simp only [A]
    split_ifs with h
    · push_cast; ring
    · have h2 : 2 * (k p : ℝ) + L p = t + 1 := by exact_mod_cast hLk p
      rw [(ha1 _ (Nat.pos_of_ne_zero h) p.2).2]
      push_cast
      change -(((k p : ℝ) - _) / 2) = _
      linear_combination (-1 / 4 : ℝ) * h2
  have run := fun p => climb_run hgr (t := t) (γ := fun k => -(((k : ℝ) - ((t : ℝ) + 1) / 2) / 2)) hc
    (A := A p) (v := v p) (k := k p) (L := L p) (he1 _ _).1 (by have := hLk p; omega) (hpos p)
    (hstep p) (hstart p)
  have lev : ∀ p j, OnLevel deg (k p + j) (climb M (A p) (v p) j) := fun p j => climb_level hgr (he1 _ _).1 j
  have top : ∀ p, M *ᵥ climb M (A p) (v p) (L p) = 0 := by
    intro p
    rcases Nat.eq_zero_or_pos (k p) with h | h
    · refine OnLevel.up_top hgr hdeg ?_
      have h2 := lev p (L p)
      rwa [show k p + L p = t + 1 by have := hLk p; omega] at h2
    · have h2 := (run p).2.2 (by have := hLk p; omega)
      have h3 : A p (L p) = 0 := by simp only [A]; rw [ite_eq_right h.ne']; ring
      by_contra hne2
      have h4 := dotProduct_self_pos hne2
      rw [hdot, h2, h3, zero_smul, dotProduct_zero] at h4
      exact lt_irrefl _ h4
  refine ⟨_, inferInstance, inferInstance, k, L, A, fun p => climb M (A p) (v p), fun p => ?_, lev, ?_,
    fun p => (run p).1, fun p => (run p).2.1, fun p => (he1 _ _).2, top, fun x hx => ?_⟩
  · rcases Nat.eq_zero_or_pos (k p) with h | h
    · refine Or.inr ⟨h, by have := hLk p; omega, a p.1 p.2 - ((t : ℝ) + 1) / 4, ?_, fun j => ?_⟩
      · obtain ⟨⟨q, hq⟩, i⟩ := p
        simp only [k] at h
        subst h
        exact sub_nonneg.2 (ha2 i)
      · simp only [A]; rw [ite_eq_left h]
    · exact Or.inl ⟨h, hLk p, fun j => by simp only [A]; rw [ite_eq_right h.ne']⟩
  · refine runs_orthonormal hpos (fun p => (run p).1) (fun p => (run p).2.1) (fun p => (he1 _ _).2) ?_
    rintro ⟨p, i⟩ ⟨q, j⟩
    change e p i ⬝ᵥ e q j = _
    by_cases hpq : p = q
    · subst hpq
      rw [he2]; simp
    · rw [ite_eq_right (fun h => hpq (congrArg Sigma.fst h))]
      refine sum_eq_zero fun l _ => ?_
      by_cases h : deg l = p
      · rw [(he1 q j).1 l (fun h' => hpq (Fin.ext (h.symm.trans h'))), mul_zero]
      · rw [(he1 p i).1 l h, zero_mul]
  · refine runs_complete hgr (k := k) (L := L) (A := A) lev (fun p => (run p).1) top ?_ hx
    intro l x hl hx0 hor
    by_cases h : l < t + 2
    · exact he4 l x ⟨hl, hx0⟩ fun i => hor ⟨⟨l, h⟩, i⟩ rfl
    · funext i; exact hl i (by have := hdeg i; omega)

end Core

end VolumeGap
