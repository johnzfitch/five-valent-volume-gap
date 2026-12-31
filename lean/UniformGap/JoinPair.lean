/-
Helper for `Join`: `Z` as a symmetric kernel on finite sets of sites, the unit singular pair of an
eigenvector of the grid matrix, and the extension of a solution below the cut.
-/
import UniformGap.Diagonal
import UniformGap.FreeRow

namespace UniformGap.JoinAux

open FreeRowAux VolumeGap Finset Matrix Module.End

variable {c : Spins}

/-- `Z` as a sum over a finite set that carries the function. -/
lemma Z_eq_sum {A : Finset (ℤ × ℤ)} {v : ℤ × ℤ → ℝ} (hv : ∀ p ∉ A, v p = 0) (p : ℤ × ℤ) :
    c.Z v p = ∑ r ∈ A, linkKernel c.linkX c.linkY p r * v r := by
  classical
  set A' : Finset (ℤ × ℤ) :=
    A ∪ {(p.1 + 2, p.2), (p.1 - 2, p.2), (p.1, p.2 + 2), (p.1, p.2 - 2)} with hA'
  have h : ∀ q, q ∉ A' → linkKernel c.linkX c.linkY p q = 0 := fun q hq => by
    simp only [hA', mem_union, mem_insert, mem_singleton, not_or, Prod.ext_iff] at hq
    unfold linkKernel
    split_ifs <;> first | rfl | omega
  rw [Spins.Z, ← sum_linkKernel_mul h]
  exact (sum_subset subset_union_left fun r _ hr => by rw [hv r hr, mul_zero]).symm

lemma Z_add (v w : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : c.Z (fun p => v p + w p) p = c.Z v p + c.Z w p := by
  unfold Spins.Z linkOp; ring

lemma Z_sub (v w : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : c.Z (fun p => v p - w p) p = c.Z v p - c.Z w p := by
  unfold Spins.Z linkOp; ring

lemma Z_smul (t : ℝ) (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : c.Z (fun p => t * v p) p = t * c.Z v p := by
  unfold Spins.Z linkOp; ring

/-- `Z` is symmetric. -/
lemma Z_symm {A B : Finset (ℤ × ℤ)} {f g : ℤ × ℤ → ℝ} (hf : ∀ p ∉ A, f p = 0)
    (hg : ∀ p ∉ B, g p = 0) : ∑ p ∈ A, f p * c.Z g p = ∑ p ∈ B, c.Z f p * g p := by
  simp_rw [Z_eq_sum hf, Z_eq_sum hg, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [linkKernel_symm q p]; ring

lemma src_sub : c.src ⊆ c.sites := filter_subset _ _
lemma tgt_sub : c.tgt ⊆ c.sites := filter_subset _ _

lemma Z_tgt_eq_zero {w : ℤ × ℤ → ℝ} (hw : ∀ p ∉ c.tgt, w p = 0) {p : ℤ × ℤ} (hp : p ∈ c.tgt) :
    c.Z w p = 0 := by
  rw [Z_eq_sum hw]
  refine sum_eq_zero fun r hr => ?_
  rw [linkKernel_eq_zero_of_colour c.S ((c.row_mem_tgt.1 hp).2.trans (c.row_mem_tgt.1 hr).2.symm), zero_mul]

lemma Z_src_eq_zero {w : ℤ × ℤ → ℝ} (hw : ∀ p ∉ c.src, w p = 0) {p : ℤ × ℤ} (hp : p ∈ c.src) :
    c.Z w p = 0 := by
  rw [Z_eq_sum hw]
  refine sum_eq_zero fun r hr => ?_
  rw [linkKernel_eq_zero_of_colour c.S ((c.row_mem_src.1 hp).2.trans (c.row_mem_src.1 hr).2.symm), zero_mul]

lemma mem_src_or_tgt {p : ℤ × ℤ} (hp : p ∈ c.sites) : p ∈ c.src ∨ p ∈ c.tgt := by
  rw [c.row_mem_src, c.row_mem_tgt]
  rcases Int.emod_two_eq_zero_or_one ((p.1 + p.2 - c.S) / 2) with h | h
  · exact Or.inr ⟨hp, h⟩
  · exact Or.inl ⟨hp, h⟩

lemma not_mem_tgt {p : ℤ × ℤ} (hp : p ∈ c.src) : p ∉ c.tgt := fun h => by
  have h1 := (c.row_mem_src.1 hp).2; have h2 := (c.row_mem_tgt.1 h).2; omega

/-- An eigenvector on the lattice. -/
lemma eigen_lattice {μ : ℝ}
    (h : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ) :
    ∃ x : ℤ × ℤ → ℝ, (∀ p ∉ c.sites, x p = 0) ∧ (∃ p ∈ c.sites, x p ≠ 0) ∧
      ∀ p ∈ c.sites, √(c.Dsq p) * c.Z (fun p => √(c.Dsq p) * x p) p = μ * x p := by
  classical
  change ∃ x : ℤ × ℤ → ℝ, (∀ p ∉ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, x p = 0) ∧
    (∃ p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, x p ≠ 0) ∧ ∀ p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅,
      √(c.Dsq p) * c.Z (fun p => √(c.Dsq p) * x p) p = μ * x p
  obtain ⟨y, hy0, hy⟩ := hasEigenvalue_iff_mulVec.1 h
  set x : ℤ × ℤ → ℝ := fun p => if hp : p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ then y ⟨p, hp⟩ else 0 with hx
  have hxy : ∀ q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, x q = y q := fun q => by simp [hx]
  have hx0 : ∀ p ∉ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, x p = 0 := fun p hp => dite_eq_right hp
  refine ⟨x, hx0, ?_, fun p hp => ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hy0 (funext fun q => (hxy q).symm.trans (hcon q q.2))
  · have e := congrFun hy ⟨p, hp⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hxy ⟨p, hp⟩] at e
    rw [← e, Z_eq_sum (A := gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) (fun p hp => by rw [hx0 p hp, mul_zero]), mul_sum,
      ← sum_coe_sort (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅)]
    refine sum_congr rfl fun q _ => ?_
    change _ = gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅ ⟨p, hp⟩ q * y q
    rw [gridMatrix_eq_DZD, hxy]
    simp only [abs_one, one_mul]
    ring

/-- The unit singular pair of a nonzero eigenvalue. -/
theorem exists_singular_pair {μ : ℝ} (hμ : μ ≠ 0)
    (h : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ) :
    ∃ v e : ℤ × ℤ → ℝ, (∀ p ∉ c.src, v p = 0) ∧ (∀ p ∉ c.tgt, e p = 0) ∧
      ∑ p ∈ c.src, v p ^ 2 = 1 ∧ ∑ p ∈ c.tgt, e p ^ 2 = 1 ∧
      (∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = |μ| * e q) ∧
      (∀ p ∈ c.src, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = |μ| * v p) := by
  classical
  obtain ⟨x, hx0, ⟨p₀, hp₀, hne⟩, hx⟩ := eigen_lattice h
  set s : ℤ × ℤ → ℝ := fun p => if p ∈ c.src then x p else 0 with hs
  set t : ℤ × ℤ → ℝ := fun p => if p ∈ c.tgt then x p else 0 with ht
  have hs0 : ∀ p ∉ c.src, s p = 0 := fun p hp => ite_eq_right hp
  have ht0 : ∀ p ∉ c.tgt, t p = 0 := fun p hp => ite_eq_right hp
  have hst : (fun p => √(c.Dsq p) * x p) =
      fun p => √(c.Dsq p) * s p + √(c.Dsq p) * t p := funext fun p => by
    by_cases hp : p ∈ c.sites
    · rcases mem_src_or_tgt hp with h | h
      · rw [ht0 p (not_mem_tgt h), hs]; simp only; rw [ite_eq_left h]; ring
      · rw [hs0 p (fun h' => not_mem_tgt h' h), ht]; simp only; rw [ite_eq_left h]; ring
    · rw [hx0 p hp, hs0 p fun h => hp (src_sub h), ht0 p fun h => hp (tgt_sub h)]; ring
  have h1 : ∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * s p) q = μ * t q := fun q hq => by
    have e := hx q (tgt_sub hq)
    rw [hst, Z_add, Z_tgt_eq_zero (w := fun p => √(c.Dsq p) * t p) (fun p hp => by rw [ht0 p hp, mul_zero]) hq, add_zero] at e
    rw [e, ht]; simp only; rw [ite_eq_left hq]
  have h2 : ∀ q ∈ c.src, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * t p) q = μ * s q := fun q hq => by
    have e := hx q (src_sub hq)
    rw [hst, Z_add, Z_src_eq_zero (w := fun p => √(c.Dsq p) * s p) (fun p hp => by rw [hs0 p hp, mul_zero]) hq, zero_add] at e
    rw [e, hs]; simp only; rw [ite_eq_left hq]
  have hnorm : ∑ p ∈ c.tgt, t p ^ 2 = ∑ p ∈ c.src, s p ^ 2 := by
    have e := Z_symm (c := c) (A := c.tgt) (B := c.src) (f := fun p => √(c.Dsq p) * t p) (g := fun p => √(c.Dsq p) * s p)
      (fun p hp => by simp only [ht0 p hp, mul_zero]) (fun p hp => by simp only [hs0 p hp, mul_zero])
    have e1 : ∑ p ∈ c.tgt, √(c.Dsq p) * t p * c.Z (fun p => √(c.Dsq p) * s p) p =
        μ * ∑ p ∈ c.tgt, t p ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by linear_combination t p * h1 p hp
    have e2 : ∑ p ∈ c.src, c.Z (fun p => √(c.Dsq p) * t p) p * (√(c.Dsq p) * s p) =
        μ * ∑ p ∈ c.src, s p ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => by linear_combination s p * h2 p hp
    exact mul_left_cancel₀ hμ (e1.symm.trans (e.trans e2))
  set n := ∑ p ∈ c.src, s p ^ 2 with hn
  have hpos : 0 < n := by
    have hx2 : 0 < x p₀ ^ 2 := by positivity
    rcases mem_src_or_tgt hp₀ with h | h
    · refine hx2.trans_le ?_
      have := single_le_sum (f := fun p => s p ^ 2) (fun p _ => sq_nonneg _) h
      rwa [show s p₀ = x p₀ from ite_eq_left h] at this
    · refine hx2.trans_le ?_
      rw [← hnorm]
      have := single_le_sum (f := fun p => t p ^ 2) (fun p _ => sq_nonneg _) h
      rwa [show t p₀ = x p₀ from ite_eq_left h] at this
  have hsq : (1 / √n) ^ 2 * n = 1 := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp
  have hμ2 : |μ| * |μ| = μ * μ := abs_mul_abs_self μ
  refine ⟨fun p => 1 / √n * s p, fun p => |μ| / μ * (1 / √n) * t p,
    fun p hp => by simp only [hs0 p hp, mul_zero], fun p hp => by simp only [ht0 p hp, mul_zero],
    ?_, ?_, fun q hq => ?_, fun p hp => ?_⟩
  · simp_rw [mul_pow (1 / √n)]; rw [← mul_sum]; exact hsq
  · simp_rw [mul_pow (|μ| / μ * (1 / √n))]
    rw [← mul_sum, hnorm, mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hμ), one_mul]
    exact hsq
  · have e : (fun p => √(c.Dsq p) * (1 / √n * s p)) = fun p => 1 / √n * (√(c.Dsq p) * s p) :=
      funext fun p => by ring
    rw [e, Z_smul, mul_left_comm, h1 q hq]
    have : |μ| * (|μ| / μ * (1 / √n) * t q) = (|μ| * |μ|) / μ * (1 / √n) * t q := by ring
    rw [this, hμ2, mul_div_assoc, div_self hμ]; ring
  · have e : (fun p => √(c.Dsq p) * (|μ| / μ * (1 / √n) * t p)) =
        fun p => |μ| / μ * (1 / √n) * (√(c.Dsq p) * t p) := funext fun p => by ring
    rw [e, Z_smul, mul_left_comm, h2 p hp]
    field_simp

/-- **The matching (18).** A solution of the equations at the lower inputs `𝒯` agrees with a global
solution on all sources with `z ≤ P + 1`. -/
theorem extend_below_cut (hc : c.Pairing) {ψ₀ w : ℤ × ℤ → ℝ} (hψ₀ : ∀ p ∉ c.src, ψ₀ p = 0)
    (hw : ∀ p ∉ c.src, w p = 0) (h : ∀ i ∈ c.low, c.Z ψ₀ i = c.Z w i) :
    ∃ ψ : ℤ × ℤ → ℝ, (∀ p ∉ c.src, ψ p = 0) ∧ (∀ q ∈ c.tgt, c.Z ψ q = c.Z w q) ∧
      ∀ p, ez p ≤ c.P + 1 → ψ p = ψ₀ p := by
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ := free_row_exists hc fun p => ψ₀ p - w p
  refine ⟨fun p => w p + κ p, fun p hp => by simp only [hw p hp, hκ0 p hp, add_zero],
    fun q hq => by rw [Z_add, hκ1 q hq, add_zero], fun p hp => ?_⟩
  have := march_unique (c := c) (by have := hc.mod₂; omega) (ψ := fun p => κ p - (ψ₀ p - w p))
    (fun p hp => by simp only [hψ₀ p hp, hw p hp, hκ0 p hp, sub_self]) c.P
    (fun q hq hz hd => by
      rw [Z_sub, Z_sub, hκ1 q hq, h q (by unfold Spins.low; exact mem_filter.2 ⟨hq, hz, hd⟩)]
      ring)
    (fun p hp hm => by simp only [hκ2 p hp hm, sub_self]) p hp
  beta_reduce at this ⊢
  linarith

end UniformGap.JoinAux
