/-
"A Uniform Volume Gap at Equal Weights", Section 2.3: multipliers on the two colours, equations (6) and (7), and
Lemma 2.2 (removal of the growing coefficient).
-/
import UniformGap.MultiplierCore

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

/-- The multiplier matrix `U = α(u)(R_d* - R_d) + β(d)(R_u* - R_u)`, the coefficients evaluated at the
output, applied to a function on the lattice. -/
noncomputable def Spins.mulU (α β : ℝ → ℝ) (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  α (eu p) * ((c.linkX (p.1 + 2, p.2) * v (p.1 + 2, p.2) + c.linkY p * v (p.1, p.2 - 2)) -
      (c.linkX p * v (p.1 - 2, p.2) + c.linkY (p.1, p.2 + 2) * v (p.1, p.2 + 2))) +
    β (ed p) * ((c.linkX (p.1 + 2, p.2) * v (p.1 + 2, p.2) +
        c.linkY (p.1, p.2 + 2) * v (p.1, p.2 + 2)) -
      (c.linkX p * v (p.1 - 2, p.2) + c.linkY p * v (p.1, p.2 - 2)))

/-- **Equation (7)** for inputs on the sources. The first pair has an integral sum. -/
theorem multiplier_src (hS : 1 ≤ c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ}
    (hs : c.SrcSigns α β) {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ c.src, ψ p = 0) :
    ∑ p ∈ c.src, c.W α β p * ψ p ^ 2 ≤ ∑ q ∈ c.tgt, c.Z ψ q * c.mulU α β ψ q :=
  multiplier_of_exterior src_subset hψ (exterior_src h2 hs hψ)

/-- **Equation (7)** for inputs on `𝒫` with `d ≤ J - 1`. -/
theorem multiplier_tgt (hS : 1 ≤ c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ}
    (hs : c.TgtSigns α β) {ψ : ℤ × ℤ → ℝ}
    (hψ : ∀ p, ¬ (p ∈ c.tgt ∧ ed p ≤ c.J - 1) → ψ p = 0) :
    ∑ p ∈ c.tgt, c.W α β p * ψ p ^ 2 ≤ ∑ q ∈ c.src, c.Z ψ q * c.mulU α β ψ q :=
  multiplier_of_exterior tgt_subset (fun p hp => hψ p fun h => hp h.1)
    (exterior_tgt h2 hs fun p hp => hψ p fun ⟨h, h'⟩ => hp (mem_filter.2 ⟨h, by
      have h3 : (p.1 : ℝ) - p.2 ≤ c.S - 2 := by
        unfold ed el ek Spins.J at h'; linarith
      exact_mod_cast h3⟩))

/-- **Lemma 2.2** for inputs on the sources. `v`, `e` is a unit singular pair of `𝒜 = D_𝒫 Z D_S` with
the singular value `lam`, `Λ` bounds the norm of `Z` on the retained sites, and `ζ - v ∈ ker 𝒜`. -/
theorem comm_src (hS : 1 ≤ c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.SrcSigns α β)
    {τ L Λ lam : ℝ} (hL : ∀ q ∈ c.tgt, |α (eu q) - τ * c.fU (eu q)| + |β (ed q)| ≤ L)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ φ : ℤ × ℤ → ℝ, (∀ p ∉ c.sites, φ p = 0) →
      ∑ q ∈ c.sites, c.Z φ q ^ 2 ≤ Λ ^ 2 * ∑ p ∈ c.sites, φ p ^ 2)
    (hlam : 0 < lam) {v e ζ : ℤ × ℤ → ℝ} (hv : ∀ p ∉ c.src, v p = 0) (he : ∀ p ∉ c.tgt, e p = 0)
    (hζ : ∀ p ∉ c.src, ζ p = 0) (hv1 : ∑ p ∈ c.src, v p ^ 2 = 1) (he1 : ∑ p ∈ c.tgt, e p ^ 2 = 1)
    (hve : ∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = lam * e q)
    (hev : ∀ p ∈ c.src, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = lam * v p)
    (hker : ∀ q ∈ c.tgt, c.Z (fun p => √(c.Dsq p) * (ζ p - v p)) q = 0) :
    ∑ p ∈ c.src, c.W α β p * (c.Dsq p * ζ p ^ 2) ≤
      (2 * L * Λ * lam + 2 * Real.pi * |τ| * lam ^ 2) * √(∑ p ∈ c.src, ζ p ^ 2) := by
  have hψ : ∀ p ∉ c.src, √(c.Dsq p) * ζ p = 0 := fun p hp => by rw [hζ p hp, mul_zero]
  obtain ⟨g, hg, hup, hdn⟩ := exists_site_potential h2 0 tgt_subset fun q hq => by
    have := (tgt_iff.1 hq).2; omega
  exact comm_core hS src_subset tgt_subset hg (fun q hq r _ => hup q hq r)
    (fun q hq r hr => hdn q hq r (src_subset hr)) hL hΛ0 hΛ hlam hv he hζ hv1 he1 hve hev hker
    (multiplier_of_exterior src_subset hψ (exterior_src h2 hs hψ))

/-- **Lemma 2.2** for inputs on `𝒫`, half-odd `J` (then `d ≤ J - 1` on `𝒫`). -/
theorem comm_tgt (hS : Odd c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.TgtSigns α β)
    {τ L Λ lam : ℝ} (hL : ∀ q ∈ c.src, |α (eu q) - τ * c.fU (eu q)| + |β (ed q)| ≤ L)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ φ : ℤ × ℤ → ℝ, (∀ p ∉ c.sites, φ p = 0) →
      ∑ q ∈ c.sites, c.Z φ q ^ 2 ≤ Λ ^ 2 * ∑ p ∈ c.sites, φ p ^ 2)
    (hlam : 0 < lam) {v e ζ : ℤ × ℤ → ℝ} (hv : ∀ p ∉ c.tgt, v p = 0) (he : ∀ p ∉ c.src, e p = 0)
    (hζ : ∀ p ∉ c.tgt, ζ p = 0) (hv1 : ∑ p ∈ c.tgt, v p ^ 2 = 1) (he1 : ∑ p ∈ c.src, e p ^ 2 = 1)
    (hve : ∀ q ∈ c.src, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = lam * e q)
    (hev : ∀ p ∈ c.tgt, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = lam * v p)
    (hker : ∀ q ∈ c.src, c.Z (fun p => √(c.Dsq p) * (ζ p - v p)) q = 0) :
    ∑ p ∈ c.tgt, c.W α β p * (c.Dsq p * ζ p ^ 2) ≤
      (2 * L * Λ * lam + 2 * Real.pi * |τ| * lam ^ 2) * √(∑ p ∈ c.tgt, ζ p ^ 2) := by
  have hψ : ∀ p ∉ c.tgt, √(c.Dsq p) * ζ p = 0 := fun p hp => by rw [hζ p hp, mul_zero]
  have hψ' : ∀ p ∉ c.tgt.filter (fun p : ℤ × ℤ => p.1 - p.2 ≤ (c.S : ℤ) - 2),
      √(c.Dsq p) * ζ p = 0 := fun p hp => hψ p fun h => hp (mem_filter.2 ⟨h, by
    -- for half-odd `J` no site of `𝒫` has `d = J`
    obtain ⟨h1, h3⟩ := tgt_iff.1 h
    have h1 := sites_iff.1 h1
    rw [Nat.odd_iff] at hS
    rw [Nat.even_iff] at h2
    omega⟩)
  obtain ⟨g, hg, hup, hdn⟩ := exists_site_potential h2 1 src_subset fun q hq => by
    have := (src_iff.1 hq).2; omega
  exact comm_core hS.pos tgt_subset src_subset hg (fun q hq r _ => hup q hq r)
    (fun q hq r hr => hdn q hq r (tgt_subset hr)) hL hΛ0 hΛ hlam hv he hζ hv1 he1 hve hev hker
    (multiplier_of_exterior tgt_subset hψ (exterior_tgt h2 hs hψ'))

end UniformGap
