/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: a state in a good order of the outer spins is a wave with two columns on the grid (`start_grid`). The same holds if the
two pairs of the good order are exchanged (`start_swap`).
-/
import PairingMeasurements.StateStart
import ThreePairings.WaveOrder

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip TwoReflections TwoReflections.Mode PhaseRule
open ConservedQuantity.Middle (nu site_pos)

/-- The states at the level `i` are waves with two columns on the grid. -/
def WaveOnGrid (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) : Prop :=
  ∃ (R : ℕ) (C A : ℝ), 0 < R ∧ R ≤ S ∧ R % 2 = S % 2 ∧ 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ U : EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b)), IsIso (spins S d b) U →
      ∃ (σ p : ℝ) (α β g : ℂ) (F : EuclideanSpace ℂ (Gs (spins S d b))), (σ = 1 ∨ σ = -1) ∧ |p| ≤ 1 ∧ |p| * bigL d b ≤ A ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖g‖ ≤ 1 / √(bigL d b) ∧
        (∀ q : Gs (spins S d b), ‖F q - (α * wf p (nu q.1) * Middle.col S R σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S R (-σ) (q.1.1 - q.1.2))‖ ≤ C * (1 / nu q.1 + 1 / √(bigM d b))) ∧
        ‖ψ - g • U F‖ ^ 2 ≤ C * bigM d b ^ (-(1 / 4) : ℝ)

/-- The function of a state on the grid, with the sign of the level. -/
lemma state_fun {S : ℕ} {d : Fin 4 → ℕ} {b i : ℕ} (hS : 0 < S) {ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hψ : IsState S d b i ψ)
    {U : EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b))} (hU : IsIso (spins S d b) U) :
    ∃ (k : ℕ) (u : Gs (spins S d b) → ℂ), U (ung (spins S d b) u) = ψ ∧ ∑ s, ‖u s‖ ^ 2 = 1 ∧
      ∀ s : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), ∑ s' : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3) s s' : ℂ) * ((-1) ^ (k * dia S s') * u s') =
        level (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) i * ((-1) ^ (k * dia S s) * u s) := by
  rcases hψ with hψ | hψ
  · obtain ⟨u, rfl⟩ := hU.exists_fun hψ.1
    have h6 := (hU.eigen _ u).2 hψ.2.2
    refine ⟨0, u, rfl, by rw [← ung_norm, ← U.norm_map, hψ.2.1, one_pow], fun s => ?_⟩
    simp only [zero_mul, pow_zero, one_mul]
    exact h6 s
  · obtain ⟨u, rfl⟩ := hU.exists_fun hψ.1
    have h6 := (hU.eigen _ u).2 hψ.2.2
    refine ⟨1, u, rfl, by rw [← ung_norm, ← U.norm_map, hψ.2.1, one_pow], fun s => ?_⟩
    simp only [one_mul]
    exact Count.flip_eigen hS (fun s => (h6 s).trans (by push_cast; rfl)) s

/-- The rest of a state in the space of the grid. -/
lemma rest_ung {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} (U : EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b))) (u F : Gs (spins S d b) → ℂ) (g : ℂ) :
    ‖U (ung (spins S d b) u) - g • U (ung (spins S d b) F)‖ ^ 2 = ∑ s, ‖u s - g * F s‖ ^ 2 := by
  have e2 : U (ung (spins S d b) u) - g • U (ung (spins S d b) F) = U (ung (spins S d b) fun s => u s - g * F s) := by
    rw [← map_smul, ← map_sub]
    congr 1
    ext s
    change star (chi S s.1) * u s - g * (star (chi S s.1) * _) = star (chi S s.1) * (u s - _)
    ring
  rw [e2, U.norm_map, ung_norm]

theorem start_grid {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hp : HasPattern m dn lam (d 0) (d 1) (d 2) (d 3)) (i : ℕ) :
    WaveOnGrid S d i := by
  obtain ⟨R, C, A, h1, h2, h3, h4, h5, h⟩ := start_core hS hn hpar hmn hp i
  refine ⟨R, C, A, h1, h2, h3, h4, h5, ?_⟩
  filter_upwards [h] with b hb ψ hψ U hU
  obtain ⟨k, u, rfl, hu2, hu3⟩ := state_fun hS hψ hU
  obtain ⟨σ, p, α, β, g, F, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hb k u hu2 hu3
  exact ⟨σ, p, α, β, g, ung (spins S d b) fun s => F s, k1, k2, k3, k4, k5, k6, fun q => k7 q.1 q.2, (rest_ung U u _ g).le.trans k8⟩

/-- The profile read from the other end. -/
lemma profile_rev {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ n ≤ S, (Left.profile S R (S - n) : ℝ) = ε * Left.profile S R n := by
  have key : ∀ n ≤ S, (Left.profile S R (S - n) : ℝ) = Left.profile S R S * Left.profile S R n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | n
      · rw [Nat.sub_zero, profile_zero]; push_cast; ring
      · have a1 := profile_eigen hRS hR (S - n)
        have a2 := profile_eigen hRS hR n
        have b1 := ih n (Nat.lt_succ_self n) (by omega)
        rw [ite_eq_right (by omega), show S - n - 1 = S - (n + 1) by omega, b1, Nat.cast_sub (by omega)] at a1
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        apply mul_left_cancel₀ hne
        rcases n with _ | n
        · rw [ite_eq_left rfl] at a2
          have b2 : (Left.profile S R (S - 0 + 1) : ℝ) = 0 := by exact_mod_cast Middle.profile_top hRS hR (by omega)
          rw [b2] at a1
          push_cast at a1 a2 ⊢
          linear_combination a1 - (Left.profile S R S : ℝ) * a2
        · rw [ite_eq_right (by omega), show n + 1 - 1 = n by omega] at a2
          have b2 := ih n (by omega) (by omega)
          rw [show S - (n + 1) + 1 = S - n by omega, b2] at a1
          push_cast at a1 a2 ⊢
          linear_combination a1 - (Left.profile S R S : ℝ) * a2
  refine ⟨Left.profile S R S, ?_, key⟩
  have := key S le_rfl
  rw [Nat.sub_self, profile_zero] at this
  push_cast at this
  rw [pow_two, ← this]

/-- The columns read from the other end. -/
lemma col_rev {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ s : ℝ, s ^ 2 = 1 → ∀ D : ℤ, Middle.col S R s (-D) = ((ε * s ^ S : ℝ) : ℂ) * Middle.col S R s D := by
  obtain ⟨ε, hε, h⟩ := profile_rev hRS hR
  refine ⟨ε, hε, fun s hs D => ?_⟩
  unfold Middle.col
  by_cases hD : |D| ≤ S ∧ (D - S) % 2 = 0
  · have hD' := abs_le.1 hD.1
    rw [ite_eq_left hD, ite_eq_left ⟨by rw [abs_neg]; exact hD.1, by omega⟩]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ((S + D) / 2).toNat = n := ⟨_, rfl⟩
    have hnS : n ≤ S := by omega
    rw [hn, show ((S + -D) / 2).toNat = S - n by omega]
    unfold Middle.colN
    rw [h n hnS, Nat.choose_symm hnS]
    have e : s ^ (S - n) = s ^ S * s ^ n := by
      have : s ^ S = s ^ (S - n) * s ^ n := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul, hs, one_pow, mul_one]
    rw [e]; push_cast; ring
  · rw [ite_eq_right hD, ite_eq_right (by rw [abs_neg]; omega), mul_zero]

/-- The reflection of the grid. -/
def swp (S x y z w : ℕ) : gridSite S z w x y ≃ gridSite S x y z w where
  toFun q := ⟨q.1.swap, swap_mem_gridSite.2 q.2⟩
  invFun q := ⟨q.1.swap, swap_mem_gridSite.2 q.2⟩
  left_inv q := by ext <;> rfl
  right_inv q := by ext <;> rfl

lemma gridMatrix_swp {S x y z w : ℕ} (q q' : gridSite S z w x y) : gridMatrix 2 2 S x y z w (swp S x y z w q) (swp S x y z w q') = gridMatrix 2 2 S z w x y q q' := by
  simp only [gridMatrix, swp, Equiv.coe_fn_mk]
  unfold gridEntry linkKernel
  simp only [Prod.fst_swap, Prod.snd_swap, gridD_eq_gridX_swap, Prod.swap_swap]
  split_ifs <;> first | rfl | omega

/-- **The good order with the two pairs exchanged.** -/
theorem start_swap {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hp : HasPattern m dn lam (d 2) (d 3) (d 0) (d 1)) (i : ℕ) :
    WaveOnGrid S d i := by
  let π : Equiv.Perm (Fin 4) := Equiv.addRight 2
  obtain ⟨R, C, A, h1, h2, h3, h4, h5, h⟩ := start_core (d := d ∘ π) hS hn hpar hmn hp i
  obtain ⟨ε, hε, hcol⟩ := col_rev h2 h3
  refine ⟨R, C, A, h1, h2, h3, h4, h5, ?_⟩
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
