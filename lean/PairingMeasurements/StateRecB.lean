/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: `start_grid` and `start_swap` with the common spin of the record (`rec_grid`, `rec_swap`).
-/
import PairingMeasurements.StateRec
import PairingMeasurements.StateGrid
import ThreePairings.WaveOrder

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip TwoReflections TwoReflections.Mode PhaseRule
open ConservedQuantity.Middle (nu site_pos)

/-- `WaveOnGrid` with a given common spin `R` and the limit `ϑ` of `|p| L`. -/
def WaveRec (S : ℕ) (d : Fin 4 → ℕ) (i R : ℕ) (ϑ : ℝ) : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ U : EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b)), IsIso (spins S d b) U →
      ∃ (σ p : ℝ) (α β g : ℂ) (F : EuclideanSpace ℂ (Gs (spins S d b))), (σ = 1 ∨ σ = -1) ∧ |p| ≤ 1 ∧ (|p| * bigL d b ≤ A ∧ |(|p| * bigL d b) - ϑ| ≤ A / bigL d b) ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖g‖ ≤ 1 / √(bigL d b) ∧
        (∀ q : Gs (spins S d b), ‖F q - (α * wf p (nu q.1) * Middle.col S R σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S R (-σ) (q.1.1 - q.1.2))‖ ≤ C * (1 / nu q.1 + 1 / √(bigM d b))) ∧
        ‖ψ - g • U F‖ ^ 2 ≤ C * bigM d b ^ (-(1 / 4) : ℝ)

/-- **The wave in a good order.** -/
theorem rec_grid {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hp : HasPattern m dn lam (d 0) (d 1) (d 2) (d 3)) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) :
    WaveRec S d i r.1 (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) := by
  obtain ⟨C, A, h4, h5, h⟩ := core_rec hS hn hpar hmn hp hr
  refine ⟨C, A, h4, h5, ?_⟩
  filter_upwards [h] with b hb ψ hψ U hU
  obtain ⟨k, u, rfl, hu2, hu3⟩ := state_fun hS hψ hU
  obtain ⟨σ, p, α, β, g, F, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hb k u hu2 hu3
  exact ⟨σ, p, α, β, g, ung (spins S d b) fun s => F s, k1, k2, k3, k4, k5, k6, fun q => k7 q.1 q.2, (rest_ung U u _ g).le.trans k8⟩

/-- **The good order with the two pairs exchanged.** -/
theorem rec_swap {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hp : HasPattern m dn lam (d 2) (d 3) (d 0) (d 1)) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) :
    WaveRec S d i r.1 (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) := by
  let π : Equiv.Perm (Fin 4) := Equiv.addRight 2
  obtain ⟨C, A, h4, h5, h⟩ := core_rec (d := d ∘ π) hS hn hpar hmn hp ((record_comp π).2 hr)
  obtain ⟨ε, hε, hcol⟩ := col_rev hr.1.2.1 hr.1.2.2
  refine ⟨C, A, h4, h5, ?_⟩
  filter_upwards [h] with b hb ψ hψ U hU
  obtain ⟨k, u, rfl, hu2, hu3⟩ := state_fun hS hψ hU
  have eM : bigM (d ∘ π) b = bigM d b := bigM_comp d π b
  have eL : bigL (d ∘ π) b = bigL d b := by unfold bigL; rw [eM]
  rw [eL, eM] at hb
  let E : gridSite S (b + d 2) (b + d 3) (b + d 0) (b + d 1) ≃ gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3) := swp S (b + d 0) (b + d 1) (b + d 2) (b + d 3)
  have hE : ∀ q, (E q).1 = q.1.swap := fun _ => rfl
  have hdia : ∀ q : gridSite S (b + d 2) (b + d 3) (b + d 0) (b + d 1), ((-1 : ℂ)) ^ (k * dia S q) = (-1) ^ (k * S) * (-1) ^ (k * dia S (E q)) := fun q => by
    have hm := mem_gridSite.1 q.2
    have h7 : dia S (E q) + dia S q = S := by rw [hE]; unfold dia; simp only [Prod.fst_swap, Prod.snd_swap]; omega
    rw [← pow_add, ← mul_add, show S + dia S (E q) = dia S q + 2 * dia S (E q) by omega, mul_add, pow_add, mul_left_comm k 2, pow_mul (-1 : ℂ) 2, neg_one_sq, one_pow, mul_one]
  have hlev : level (gridMatrix 2 2 S (b + d 2) (b + d 3) (b + d 0) (b + d 1)) i = level (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) i := level_perm S (fun k => b + d k) π i
  obtain ⟨σ, p, α, β, g, F, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hb k (fun q => u (E q)) ((Equiv.sum_comp E fun s => ‖u s‖ ^ 2).trans hu2) (fun s => by
    have h7 := hu3 (E s)
    rw [← Equiv.sum_comp E] at h7
    change ∑ s' : gridSite S (b + d 2) (b + d 3) (b + d 0) (b + d 1), (gridMatrix 2 2 S (b + d 2) (b + d 3) (b + d 0) (b + d 1) s s' : ℂ) * ((-1) ^ (k * dia S s') * u (E s')) =
      level (gridMatrix 2 2 S (b + d 2) (b + d 3) (b + d 0) (b + d 1)) i * ((-1) ^ (k * dia S s) * u (E s))
    rw [hlev, hdia s, mul_assoc ((-1 : ℂ) ^ (k * S)), mul_left_comm _ ((-1 : ℂ) ^ (k * S)), ← h7, mul_sum]
    refine sum_congr rfl fun s' _ => ?_
    have h9 : gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3) (E s) (E s') = gridMatrix 2 2 S (b + d 2) (b + d 3) (b + d 0) (b + d 1) s s' := gridMatrix_swp s s'
    rw [hdia s', h9]; ring)
  have hσ : σ ^ 2 = 1 := by rcases k1 with rfl | rfl <;> norm_num
  have hun : ∀ s : ℝ, s ^ 2 = 1 → ‖((ε * s ^ S : ℝ) : ℂ)‖ = 1 := fun s hs => by
    rw [Complex.norm_real, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Real.norm_eq_abs, sq_abs, mul_pow, hε, ← pow_mul, mul_comm S, pow_mul, hs, one_pow]; norm_num
  refine ⟨σ, p, α * ((ε * σ ^ S : ℝ) : ℂ), β * ((ε * (-σ) ^ S : ℝ) : ℂ), g, ung (spins S d b) fun s => F s.1.swap, k1, k2, k3, by rw [norm_mul, k4, hun σ hσ, one_mul], by rw [norm_mul, k5, hun (-σ) (by rw [neg_sq]; exact hσ), one_mul], k6,
    fun q => ?_, (rest_ung U u _ g).le.trans (le_trans (le_of_eq ?_) k8)⟩
  · have h7 := k7 q.1.swap (swap_mem_gridSite.2 q.2)
    unfold IsWaveF at h7
    have n1 : nu q.1.swap = nu q.1 := by unfold Middle.nu; simp only [Prod.fst_swap, Prod.snd_swap]; ring
    have n2 : chi S q.1.swap = chi S q.1 := by unfold ConservedQuantity.chi; simp only [Prod.fst_swap, Prod.snd_swap]; rw [add_comm q.1.2]
    have n3 : q.1.swap.1 - q.1.swap.2 = -(q.1.1 - q.1.2) := by simp only [Prod.fst_swap, Prod.snd_swap]; ring
    rw [n1, n2, n3, hcol σ hσ, hcol (-σ) (by rw [neg_sq]; exact hσ)] at h7
    refine le_trans (le_of_eq ?_) h7
    change ‖star (chi S q.1) * F q.1.swap - _‖ = _
    congr 1; ring
  · exact (Equiv.sum_comp E fun s => ‖u s - g * F s.1.swap‖ ^ 2).symm

end PairingMeasurements.StateSite
