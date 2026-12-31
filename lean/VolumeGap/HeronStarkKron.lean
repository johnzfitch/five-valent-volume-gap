/-
"The Volume Gap at Five-Valent Vertices", Section 6.2: the Kronecker sum `K = H₁ ⊗ 1 + 1 ⊗ H₂` of two
Stark matrices on the rectangle of the two pair spins. Its spectrum consists of integers, odd ones if
the two dimensions have odd sum; and with one pair `(1/2, j)` it acts on one colour as `H' + 1`
("rails").
-/
import VolumeGap.Grid
import VolumeGap.HeronStarkEnds

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Kronecker sums -/

section Kron

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `(M₁ ⊗ 1 + 1 ⊗ M₂) V`. -/
def kronOp (M₁ : Matrix ι ι ℝ) (M₂ : Matrix κ κ ℝ) (V : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  (M₁ *ᵥ fun i' => V i' j) i + (M₂ *ᵥ V i) j

variable {M₁ : Matrix ι ι ℝ} {M₂ : Matrix κ κ ℝ} {μ₁ : ι → ℝ} {μ₂ : κ → ℝ} {ψ₁ : ι → ι → ℝ}
  {ψ₂ : κ → κ → ℝ}

/-- The coefficient of `V` at the product eigenvector `(k, l)`. -/
def kronCoeff (ψ₁ : ι → ι → ℝ) (ψ₂ : κ → κ → ℝ) (V : ι → κ → ℝ) (k : ι) (l : κ) : ℝ :=
  ψ₁ k ⬝ᵥ fun i => ψ₂ l ⬝ᵥ V i

lemma kron_parseval (h1 : ∀ i j, ∑ k, ψ₁ k i * ψ₁ k j = if i = j then 1 else 0)
    (h2 : ∀ i j, ∑ k, ψ₂ k i * ψ₂ k j = if i = j then 1 else 0) (V : ι → κ → ℝ) :
    ∑ i, ∑ j, V i j ^ 2 = ∑ l, ∑ k, kronCoeff ψ₁ ψ₂ V k l ^ 2 := by
  have e1 : ∀ i, ∑ j, V i j ^ 2 = ∑ l, (ψ₂ l ⬝ᵥ V i) ^ 2 := fun i => by
    rw [sum_sq_eq_dotProduct, parseval_of_complete h2]
  rw [sum_congr rfl fun i _ => e1 i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_sq_eq_dotProduct (fun i => ψ₂ l ⬝ᵥ V i), parseval_of_complete h1]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma kronCoeff_kronOp (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (h1 : ∀ k, M₁ *ᵥ ψ₁ k = μ₁ k • ψ₁ k) (h2 : ∀ k, M₂ *ᵥ ψ₂ k = μ₂ k • ψ₂ k) (V : ι → κ → ℝ)
    (k : ι) (l : κ) : kronCoeff ψ₁ ψ₂ (kronOp M₁ M₂ V) k l =
      (μ₁ k + μ₂ l) * kronCoeff ψ₁ ψ₂ V k l := by
  have e : ∀ i, ψ₂ l ⬝ᵥ kronOp M₁ M₂ V i =
      (M₁ *ᵥ fun i' => ψ₂ l ⬝ᵥ V i') i + μ₂ l * (ψ₂ l ⬝ᵥ V i) := fun i => by
    have e1 : ψ₂ l ⬝ᵥ (fun j => (M₁ *ᵥ fun i' => V i' j) i) =
        (M₁ *ᵥ fun i' => ψ₂ l ⬝ᵥ V i') i := by
      simp only [dotProduct, mulVec, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e2 : kronOp M₁ M₂ V i = (fun j => (M₁ *ᵥ fun i' => V i' j) i) + M₂ *ᵥ V i := rfl
    rw [e2, dotProduct_add, e1, coeff_mulVec hM₂ h2]
  have e3 : (fun i => ψ₂ l ⬝ᵥ kronOp M₁ M₂ V i) =
      (M₁ *ᵥ fun i' => ψ₂ l ⬝ᵥ V i') + μ₂ l • fun i => ψ₂ l ⬝ᵥ V i := funext e
  rw [kronCoeff, e3, dotProduct_add, coeff_mulVec hM₁ h1, dotProduct_smul, smul_eq_mul, kronCoeff]
  ring

end Kron

variable {N₁ N₂ : ℕ} {m₁ m₂ : ℝ}

lemma stark_isHermitian (N : ℕ) (m : ℝ) : (stark N m).IsHermitian := jacobi_isHermitian _ _

/-- If the dimensions have odd sum, `K` has only odd eigenvalues. -/
theorem kron_stark_ge (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hN : (N₁ + N₂) % 2 = 1)
    (V : Fin N₁ → Fin N₂ → ℝ) :
    ∑ i, ∑ j, V i j ^ 2 ≤ ∑ i, ∑ j, kronOp (stark N₁ m₁) (stark N₂ m₂) V i j ^ 2 := by
  obtain ⟨ψ₁, a1, -, a3⟩ := stark_exists_orthonormal N₁ h₁
  obtain ⟨ψ₂, b1, -, b3⟩ := stark_exists_orthonormal N₂ h₂
  rw [kron_parseval a3 b3, kron_parseval a3 b3]
  refine sum_le_sum fun l _ => sum_le_sum fun k _ => ?_
  rw [kronCoeff_kronOp (stark_isHermitian _ _) (stark_isHermitian _ _) a1 b1, mul_pow]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  have e : starkNode N₁ k + starkNode N₂ l = ((2 * (k : ℤ) + 2 * l - (N₁ + N₂) + 2 : ℤ) : ℝ) := by
    rw [starkNode, starkNode]; push_cast; ring
  rw [e]
  have h0 : (2 * (k : ℤ) + 2 * l - (N₁ + N₂) + 2 : ℤ) ≠ 0 := by omega
  have : (1 : ℤ) ≤ (2 * (k : ℤ) + 2 * l - (N₁ + N₂) + 2 : ℤ) ^ 2 := by
    have : 0 < (2 * (k : ℤ) + 2 * l - (N₁ + N₂) + 2 : ℤ) ^ 2 := by positivity
    omega
  exact_mod_cast this

/-- The eigenvalues of `K` are integers. -/
theorem kron_stark_eigenvalue (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) {V : Fin N₁ → Fin N₂ → ℝ} {μ : ℝ}
    (hV : ∃ i j, V i j ≠ 0) (h : ∀ i j, kronOp (stark N₁ m₁) (stark N₂ m₂) V i j = μ * V i j) :
    ∃ z : ℤ, μ = z := by
  obtain ⟨ψ₁, a1, -, a3⟩ := stark_exists_orthonormal N₁ h₁
  obtain ⟨ψ₂, b1, -, b3⟩ := stark_exists_orthonormal N₂ h₂
  by_contra hne
  push Not at hne
  have h0 : ∀ k l, kronCoeff ψ₁ ψ₂ V k l = 0 := fun k l => by
    have e := kronCoeff_kronOp (stark_isHermitian _ _) (stark_isHermitian _ _) a1 b1 V k l
    have e2 : kronCoeff ψ₁ ψ₂ (kronOp (stark N₁ m₁) (stark N₂ m₂) V) k l =
        μ * kronCoeff ψ₁ ψ₂ V k l := by
      have : kronOp (stark N₁ m₁) (stark N₂ m₂) V = fun i => μ • V i := by
        funext i j; exact h i j
      rw [this, kronCoeff, kronCoeff, ← smul_eq_mul, ← dotProduct_smul]
      congr 1; funext i
      rw [dotProduct_smul]; rfl
    have e3 : (starkNode N₁ k + starkNode N₂ l - μ) * kronCoeff ψ₁ ψ₂ V k l = 0 := by
      have := e.symm.trans e2
      linear_combination this
    refine (mul_eq_zero.1 e3).resolve_left fun h => hne (2 * (k : ℤ) + 2 * l - (N₁ + N₂) + 2) ?_
    rw [starkNode, starkNode] at h; push_cast; linarith
  have hs := kron_parseval a3 b3 V
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at hs
  obtain ⟨i, j, hij⟩ := hV
  have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (V i j)).1 hs i
    (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (V i j)).1 h1 j (mem_univ j)
  exact hij (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-! ### Rails: one pair contains a spin `1/2` -/

/-- The rung of a pair `(1/2, j)` has weight one. -/
lemma stark_two_mulVec (h₁ : 0 ≤ m₁) (y : Fin 2 → ℝ) (i : Fin 2) :
    (stark 2 m₁ *ᵥ y) i = y (i + 1) := by
  have h : starkLink 2 m₁ 1 = 1 := by
    rw [starkLink]
    have := starkSq_two h₁
    push_cast
    rw [this, Real.sqrt_one]
  rw [stark_eq_jacobi, mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [jacobi, h]

section Rails

variable {N : ℕ} {m : ℝ} {ε : ℕ} {V : Fin 2 → Fin N → ℝ}

/-- For a vector on the points of the parity `ε`, `K` acts at the points of the other parity as
`H + 1` acts on the vector of the positions. -/
lemma rails_other (h₁ : 0 ≤ m₁) (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0) (i : Fin 2)
    (j : Fin N) (hij : ((i : ℕ) + j) % 2 ≠ ε % 2) :
    kronOp (stark 2 m₁) (stark N m) V i j =
      (stark N m *ᵥ fun j => V 0 j + V 1 j) j + (V 0 j + V 1 j) := by
  have hrow : (stark N m *ᵥ V i) j = (stark N m *ᵥ fun j => V 0 j + V 1 j) j := by
    change ∑ j', stark N m j j' * V i j' = ∑ j', stark N m j j' * (V 0 j' + V 1 j')
    refine sum_congr rfl fun j' _ => ?_
    by_cases hc : (j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1
    · have : V (i + 1) j' = 0 := hV _ _ (by fin_cases i <;> simp at hij ⊢ <;> omega)
      fin_cases i <;> simp at this ⊢ <;> simp [this]
    · have : stark N m j j' = 0 := by
        rw [stark_eq_jacobi, jacobi, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, zero_mul, zero_mul]
  rw [kronOp, stark_two_mulVec h₁, hrow, add_comm]
  congr 1
  have : V i j = 0 := hV i j hij
  fin_cases i <;> simp at this ⊢ <;> simp [this]

/-- At the points of the parity `ε` itself the result vanishes. -/
lemma rails_same (h₁ : 0 ≤ m₁) (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0) (i : Fin 2)
    (j : Fin N) (hij : ((i : ℕ) + j) % 2 = ε % 2) : kronOp (stark 2 m₁) (stark N m) V i j = 0 := by
  have hrow : (stark N m *ᵥ V i) j = 0 := by
    change ∑ j', stark N m j j' * V i j' = 0
    refine sum_eq_zero fun j' _ => ?_
    by_cases hc : (j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1
    · rw [hV i j' (by omega), mul_zero]
    · have : stark N m j j' = 0 := by
        rw [stark_eq_jacobi, jacobi, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, zero_mul]
  rw [kronOp, stark_two_mulVec h₁, hrow, add_zero]
  exact hV _ _ (by fin_cases i <;> simp at hij ⊢ <;> omega)

lemma rails_norm (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0) :
    ∑ i, ∑ j, V i j ^ 2 = ∑ j, (V 0 j + V 1 j) ^ 2 := by
  rw [Fin.sum_univ_two, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (j + ε) with h | h
  · rw [hV 1 j (by simp; omega)]; ring
  · rw [hV 0 j (by simp; omega)]; ring

lemma rails_norm_op (h₁ : 0 ≤ m₁) (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0) :
    ∑ i, ∑ j, kronOp (stark 2 m₁) (stark N m) V i j ^ 2 =
      ∑ j, ((stark N m *ᵥ fun j => V 0 j + V 1 j) j + (V 0 j + V 1 j)) ^ 2 := by
  rw [Fin.sum_univ_two, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (j + ε) with h | h
  · rw [rails_same h₁ hV 0 j (by simp; omega), rails_other h₁ hV 1 j (by simp; omega)]; ring
  · rw [rails_same h₁ hV 1 j (by simp; omega), rails_other h₁ hV 0 j (by simp; omega)]; ring

/-- Rails of even length, with an end position that is not occupied. -/
theorem rails_ge (h₁ : 0 ≤ m₁) (hm : 0 ≤ m) (hN : 0 < N) (hE : Even N)
    (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0)
    (h0 : (∀ i, V i ⟨0, hN⟩ = 0) ∨ ∀ i, V i ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ = 0) :
    ∑ i, ∑ j, V i j ^ 2 ≤ ∑ i, ∑ j, kronOp (stark 2 m₁) (stark N m) V i j ^ 2 := by
  rw [rails_norm hV, rails_norm_op h₁ hV]
  have := one_sided_aux hN hE hm (σ := 1) (Or.inl rfl) (x := fun j => V 0 j + V 1 j) (by
    rcases h0 with h | h
    · left; rw [h, h, add_zero]
    · right; rw [h, h, add_zero])
  rw [one_smul, ← sum_sq_eq_dotProduct, ← sum_sq_eq_dotProduct] at this
  exact this

end Rails

/-! ### The rectangle in the lattice -/

/-- The links of a pair are the links of its Stark matrix. -/
lemma pairLink_eq (a b i : ℕ) : √(pairLinkSq a b (((|(a : ℤ) - b| + 2 * i : ℤ) : ℝ) / 2)) =
    starkLink (min a b + 1) (|(a : ℝ) - b| / 2) i := by
  rw [starkLink]
  congr 1
  push_cast
  rw [pairLinkSq, starkSq]
  rcases le_total a b with h | h
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [min_eq_left h', abs_of_nonpos (by linarith)]
    congr 1 <;> ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [min_eq_right h', abs_of_nonneg (by linarith)]
    congr 1 <;> ring

/-- The point `(i, j)` of the rectangle. -/
def rectPt (a₂ a₃ a₄ a₅ : ℕ) (i j : ℕ) : ℤ × ℤ :=
  (|(a₂ : ℤ) - a₃| + 2 * i, |(a₄ : ℤ) - a₅| + 2 * j)

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- On functions that vanish beyond the upper sides of the rectangle, the lattice operator with the
Stark links is `K`. -/
lemma linkOp_rect {v : ℤ × ℤ → ℝ} (hv : ∀ p : ℤ × ℤ, (a₂ : ℤ) + a₃ < p.1 ∨ (a₄ : ℤ) + a₅ < p.2 → v p = 0)
    (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)) :
    linkOp (fun r => √(pairLinkSq a₂ a₃ ((r.1 : ℝ) / 2))) (fun r => √(pairLinkSq a₄ a₅ ((r.2 : ℝ) / 2)))
      v (rectPt a₂ a₃ a₄ a₅ i j) =
    kronOp (stark (min a₂ a₃ + 1) (|(a₂ : ℝ) - a₃| / 2)) (stark (min a₄ a₅ + 1) (|(a₄ : ℝ) - a₅| / 2))
      (fun i j => v (rectPt a₂ a₃ a₄ a₅ i j)) i j := by
  have h1 := jacobi_mulVec_apply (n := min a₂ a₃ + 1) (starkLink (min a₂ a₃ + 1) (|(a₂ : ℝ) - a₃| / 2))
    (X := fun i => v (rectPt a₂ a₃ a₄ a₅ i j)) (fun k hk => hv _ (Or.inl (by
      simp only [rectPt]; rcases abs_cases ((a₂ : ℤ) - a₃) with h | h <;> omega))) i
  have h2 := jacobi_mulVec_apply (n := min a₄ a₅ + 1) (starkLink (min a₄ a₅ + 1) (|(a₄ : ℝ) - a₅| / 2))
    (X := fun j => v (rectPt a₂ a₃ a₄ a₅ i j)) (fun k hk => hv _ (Or.inr (by
      simp only [rectPt]; rcases abs_cases ((a₄ : ℤ) - a₅) with h | h <;> omega))) j
  rw [kronOp, stark_eq_jacobi, stark_eq_jacobi, h1, h2, linkOp]
  have key : ∀ (a b k : ℕ) (f : ℤ → ℝ), √(pairLinkSq a b (((|(a : ℤ) - b| + 2 * k : ℤ) : ℝ) / 2)) *
      f (|(a : ℤ) - b| + 2 * k - 2) = if k = 0 then 0 else
        starkLink (min a b + 1) (|(a : ℝ) - b| / 2) k * f (|(a : ℤ) - b| + 2 * ((k - 1 : ℕ) : ℤ)) := by
    intro a b k f
    split_ifs with hk
    · subst hk
      rw [pairLinkSq_eq_zero (by rcases abs_cases ((a : ℤ) - b) with h | h <;> omega),
        Real.sqrt_zero, zero_mul]
    · rw [pairLink_eq]; congr 2; omega
  have k1 := key a₂ a₃ i fun z => v (z, |(a₄ : ℤ) - a₅| + 2 * j)
  have k2 := key a₄ a₅ j fun z => v (|(a₂ : ℤ) - a₃| + 2 * i, z)
  have e : ∀ (a b k : ℕ), |(a : ℤ) - b| + 2 * (k : ℤ) + 2 = |(a : ℤ) - b| + 2 * ((k + 1 : ℕ) : ℤ) :=
    fun a b k => by push_cast; ring
  simp only [rectPt] at k1 k2 ⊢
  rw [k1, k2, e, e, pairLink_eq, pairLink_eq]
  ring

/-- `linkKernel` against a function that vanishes outside `A`. -/
lemma sum_linkKernel_mul' {x y : ℤ × ℤ → ℝ} {A : Finset (ℤ × ℤ)} {v : ℤ × ℤ → ℝ}
    (hv : ∀ q, q ∉ A → v q = 0) (p : ℤ × ℤ) :
    ∑ r ∈ A, linkKernel x y p r * v r = linkOp x y v p := by
  classical
  rw [← sum_linkKernel_mul (A := A ∪ {(p.1 + 2, p.2), (p.1 - 2, p.2), (p.1, p.2 + 2), (p.1, p.2 - 2)})]
  · exact sum_subset subset_union_left fun r _ hr => by rw [hv r hr, mul_zero]
  · intro q hq
    simp only [mem_union, mem_insert, mem_singleton, Prod.ext_iff, not_or] at hq
    unfold linkKernel
    split_ifs <;> first | rfl | omega

/-! ### Sites as points of the rectangle -/

lemma rectPt_injective : Function.Injective
    fun q : Fin (min a₂ a₃ + 1) × Fin (min a₄ a₅ + 1) => rectPt a₂ a₃ a₄ a₅ q.1 q.2 := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [rectPt, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

lemma exists_rectPt {S : ℕ} {p : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) :
    ∃ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)), p = rectPt a₂ a₃ a₄ a₅ i j := by
  rw [mem_gridSite] at hp
  refine ⟨⟨((p.1 - |(a₂ : ℤ) - a₃|) / 2).toNat, ?_⟩, ⟨((p.2 - |(a₄ : ℤ) - a₅|) / 2).toNat, ?_⟩,
    Prod.ext ?_ ?_⟩ <;> (try simp only [rectPt]) <;>
    rcases abs_cases ((a₂ : ℤ) - a₃) with h1 | h1 <;>
    rcases abs_cases ((a₄ : ℤ) - a₅) with h2 | h2 <;> omega

/-- Of the conditions on a site only the triangle remains for a point of the rectangle. -/
lemma rectPt_mem_iff {S i j : ℕ} (hi : i ≤ min a₂ a₃) (hj : j ≤ min a₄ a₅) :
    rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅ ↔
      (|(a₂ : ℤ) - a₃| + 2 * i) - (|(a₄ : ℤ) - a₅| + 2 * j) ≤ S ∧
      (|(a₄ : ℤ) - a₅| + 2 * j) - (|(a₂ : ℤ) - a₃| + 2 * i) ≤ S ∧
      (S : ℤ) ≤ (|(a₂ : ℤ) - a₃| + 2 * i) + (|(a₄ : ℤ) - a₅| + 2 * j) ∧
      (|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) % 2 = 0 := by
  rw [mem_gridSite]
  simp only [rectPt]
  have h1 : (a₂ : ℤ) - a₃ ≤ |(a₂ : ℤ) - a₃| ∧ (a₃ : ℤ) - a₂ ≤ |(a₂ : ℤ) - a₃| ∧
      |(a₂ : ℤ) - a₃| + 2 * i ≤ a₂ + a₃ ∧ (|(a₂ : ℤ) - a₃| - a₂ - a₃) % 2 = 0 := by
    rcases abs_cases ((a₂ : ℤ) - a₃) with e | e <;> omega
  have h2 : (a₄ : ℤ) - a₅ ≤ |(a₄ : ℤ) - a₅| ∧ (a₅ : ℤ) - a₄ ≤ |(a₄ : ℤ) - a₅| ∧
      |(a₄ : ℤ) - a₅| + 2 * j ≤ a₄ + a₅ ∧ (|(a₄ : ℤ) - a₅| - a₄ - a₅) % 2 = 0 := by
    rcases abs_cases ((a₄ : ℤ) - a₅) with e | e <;> omega
  generalize |(a₂ : ℤ) - a₃| = m₁ at *
  generalize |(a₄ : ℤ) - a₅| = m₂ at *
  constructor
  · rintro ⟨-, -, h3, h4, h5, h6⟩; exact ⟨h3, h4, h5, by omega⟩
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
      h3, h4, h5, by omega⟩

/-- On two rails the points of one parity between two sites at the ends are sites. -/
lemma rails_fill {m₁ m₂ S : ℤ} {i i' k j n : ℕ} (hi : i ≤ 1) (hi' : i' ≤ 1) (hk : k ≤ 1) (hj : j ≤ n)
    (c1 : (i + 0) % 2 = (k + j) % 2) (c2 : (i' + n) % 2 = (k + j) % 2)
    (h1 : (m₁ + 2 * i) - (m₂ + 2 * (0 : ℕ)) ≤ S ∧ (m₂ + 2 * (0 : ℕ)) - (m₁ + 2 * i) ≤ S ∧
      S ≤ (m₁ + 2 * i) + (m₂ + 2 * (0 : ℕ)))
    (h2 : (m₁ + 2 * i') - (m₂ + 2 * n) ≤ S ∧ (m₂ + 2 * n) - (m₁ + 2 * i') ≤ S ∧
      S ≤ (m₁ + 2 * i') + (m₂ + 2 * n)) :
    (m₁ + 2 * k) - (m₂ + 2 * j) ≤ S ∧ (m₂ + 2 * j) - (m₁ + 2 * k) ≤ S ∧
      S ≤ (m₁ + 2 * k) + (m₂ + 2 * j) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A sum over the sites of a function that vanishes at the other points of the rectangle. -/
lemma sum_site (S : ℕ) {g : ℤ × ℤ → ℝ} (hg : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      rectPt a₂ a₃ a₄ a₅ i j ∉ gridSite S a₂ a₃ a₄ a₅ → g (rectPt a₂ a₃ a₄ a₅ i j) = 0) :
    ∑ p : gridSite S a₂ a₃ a₄ a₅, g p =
      ∑ i : Fin (min a₂ a₃ + 1), ∑ j : Fin (min a₄ a₅ + 1), g (rectPt a₂ a₃ a₄ a₅ i j) := by
  classical
  rw [Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) g, ← Fintype.sum_prod_type'
    (f := fun (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)) => g (rectPt a₂ a₃ a₄ a₅ i j)),
    ← sum_image (s := univ) (g := fun q : Fin (min a₂ a₃ + 1) × Fin (min a₄ a₅ + 1) =>
      rectPt a₂ a₃ a₄ a₅ q.1 q.2) (f := g) rectPt_injective.injOn]
  refine sum_subset (fun p hp => ?_) fun p hp hp' => ?_
  · obtain ⟨i, j, rfl⟩ := exists_rectPt hp
    exact mem_image.2 ⟨(i, j), mem_univ _, rfl⟩
  · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.1 hp
    exact hg i j hp'

/-- On the points of the rectangle the colour is the parity of `i + j`, up to a shift. -/
lemma exists_colour_parity {S : ℕ} (h : (|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) % 2 = 0) (κ : Bool) :
    ∃ ε : ℕ, ∀ i j : ℕ, gridColour S (rectPt a₂ a₃ a₄ a₅ i j) = κ ↔ (i + j) % 2 = ε % 2 := by
  refine ⟨((|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) / 2 % 2).toNat + (if κ then 0 else 1),
    fun i j => ?_⟩
  cases κ <;> simp [gridColour, rectPt] <;> omega

end VolumeGap
