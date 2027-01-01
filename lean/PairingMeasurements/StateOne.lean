/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1 (first order): the weights of the sectors for every order of the outer spins (`half_all`), and the full statement (`order_one_state`).
-/
import PairingMeasurements.StateHalfB
import ThreePairings.WaveOrder

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology PairingMeasurements.State HalfStrip PairingMeasurements.StateTurn

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The weights do not change under the exchange of two edges. -/
lemma half_carry {d' : Fin 4 → ℕ} {k : Fin 3} (hE : Exch S d d' k) (hq : ∀ b i, q S d' b i = q S d b i) (hLL : ∀ b, bigL d' b = bigL d b) {i R : ℕ} (h : Half S d' i R) : Half S d i R := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [h] with b hb ψ hψ
  obtain ⟨U, hU⟩ := hE b
  have h1 := hb (U ψ) (Exch.state hq hU hψ)
  have e : ∀ H : ℤ, ‖act (sector (spins S d' b) H) (U ψ)‖ = ‖act (sector (spins S d b) H) ψ‖ := fun H => (congrArg norm (hU.sec H ψ)).trans (hU.norm _)
  simp only [e, hLL] at h1
  exact h1

lemma half_one {i R : ℕ} (h : Half S (d ∘ Equiv.swap 0 1) i R) : Half S d i R :=
  half_carry (k := 1) (fun b => by rw [spins_comp]; exact exists_ex_one _) (q_comp d _) (fun b => congrArg Real.log (bigM_comp d _ b)) h

lemma half_two {i R : ℕ} (h : Half S (d ∘ Equiv.swap 1 2) i R) : Half S d i R :=
  half_carry (k := 2) (fun b => by rw [spins_comp]; exact exists_ex_two _) (q_comp d _) (fun b => congrArg Real.log (bigM_comp d _ b)) h

/-- The first three edges in any order. -/
lemma half_perm {i R : ℕ} (σ : Equiv.Perm (Fin 4)) (h3 : σ 3 = 3) (h : Half S (d ∘ σ) i R) : Half S d i R := by
  have key : ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 → σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  rcases key σ h3 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact half_one h
  · exact half_two h
  · exact half_one (half_two h)
  · exact half_two (half_one h)
  · exact half_one (half_two (half_one h))

/-- An order with the pattern, or with the two pairs of the pattern exchanged, that keeps the last edge. -/
theorem good_order {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) : ∃ τ : Equiv.Perm (Fin 4), τ 3 = 3 ∧ Even (S + (d ∘ τ) 0 + (d ∘ τ) 1 + (d ∘ τ) 2 + (d ∘ τ) 3) ∧
    (HasPattern m dn lam ((d ∘ τ) 0) ((d ∘ τ) 1) ((d ∘ τ) 2) ((d ∘ τ) 3) ∨ HasPattern m dn lam ((d ∘ τ) 2) ((d ∘ τ) 3) ((d ∘ τ) 0) ((d ∘ τ) 1)) := by
  obtain ⟨hS, hev, hn, hmn, π, hπ⟩ := hp
  have good : ∀ τ : Equiv.Perm (Fin 4), HasPattern m dn lam ((d ∘ τ) 0) ((d ∘ τ) 1) ((d ∘ τ) 2) ((d ∘ τ) 3) ∨ HasPattern m dn lam ((d ∘ τ) 2) ((d ∘ τ) 3) ((d ∘ τ) 0) ((d ∘ τ) 1) →
      τ 3 = 3 → ∃ τ : Equiv.Perm (Fin 4), τ 3 = 3 ∧ Even (S + (d ∘ τ) 0 + (d ∘ τ) 1 + (d ∘ τ) 2 + (d ∘ τ) 3) ∧
        (HasPattern m dn lam ((d ∘ τ) 0) ((d ∘ τ) 1) ((d ∘ τ) 2) ((d ∘ τ) 3) ∨ HasPattern m dn lam ((d ∘ τ) 2) ((d ∘ τ) 3) ((d ∘ τ) 0) ((d ∘ τ) 1)) := fun τ h h3 => ⟨τ, h3, even_comp τ hev, h⟩
  obtain ⟨p1, p2, p3⟩ := hπ
  obtain ⟨c, hc⟩ := π.surjective 3
  have hcase := (by decide : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) c
  have T : ∀ (ρ : Equiv.Perm (Fin 4)) x, (d ∘ (π * ρ)) x = d (π (ρ x)) := fun _ _ => rfl
  have T3 : ∀ ρ : Equiv.Perm (Fin 4), (π * ρ) 3 = π (ρ 3) := fun _ => rfl
  rcases hcase with rfl | rfl | rfl | rfl
  · obtain ⟨ρ, e0, e1, e2, e3⟩ : ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 1 ∧ ρ 3 = 0 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3, by decide⟩
    refine good (π * ρ) (Or.inr ?_) (by rw [T3, e3]; exact hc)
    rw [T, T, T, T, e0, e1, e2, e3]
    exact ⟨(abs_sub_comm _ _).trans p1, p2, by rw [← p3]; ring⟩
  · obtain ⟨ρ, e0, e1, e2, e3⟩ : ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩
    refine good (π * ρ) (Or.inr ?_) (by rw [T3, e3]; exact hc)
    rw [T, T, T, T, e0, e1, e2, e3]
    exact ⟨p1, p2, p3⟩
  · obtain ⟨ρ, e0, e1, e2, e3⟩ : ∃ ρ : Equiv.Perm (Fin 4), ρ 0 = 0 ∧ ρ 1 = 1 ∧ ρ 2 = 3 ∧ ρ 3 = 2 := ⟨Equiv.swap 2 3, by decide⟩
    refine good (π * ρ) (Or.inl ?_) (by rw [T3, e3]; exact hc)
    rw [T, T, T, T, e0, e1, e2, e3]
    exact ⟨p1, (abs_sub_comm _ _).trans p2, by rw [← p3]; ring⟩
  · exact good π (Or.inl ⟨p1, p2, p3⟩) hc

/-- **The weights of the sectors**, for every order of the outer spins. -/
theorem half_all {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) : Half S d i r.1 := by
  obtain ⟨τ, h3, hev, h⟩ := good_order hp
  obtain ⟨hS, -, hn, hmn, π, hπ⟩ := hp
  have hpar := (pattern_parity hπ).1
  refine half_perm τ h3 (half_grid (ϑ := Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) hS hev hr.1.1 hr.1.2.1 hr.1.2.2 ?_)
  rcases h with h | h
  · exact rec_grid hS hn hpar hmn h ((record_comp τ).2 hr)
  · exact rec_swap hS hn hpar hmn h ((record_comp τ).2 hr)

/-- **Theorem 1.1**, first order. -/
theorem order_one_state {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) (s₀ : ℝ) :
    ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      |‖act (sector (spins S d b) r.1) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧ |‖act (sector (spins S d b) (-(r.1 : ℤ))) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧
      ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ)), ‖act (sector (spins S d b) H) ψ‖ ^ 2 ≤ C / bigL d b ∧
      ∀ k : Fin 3, ‖act (opD (spins S d b) (bigL d b) k - ∑ H ∈ sectors S, (tau d k H : ℂ) • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) ∧
        ∀ s ∈ Set.Icc (-s₀) s₀, ‖act (opW (spins S d b) (bigL d b) k s - ∑ H ∈ sectors S, ah d k H s • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) := by
  obtain ⟨C₁, h1⟩ := half_all hp hr
  have hk := all_k hp.1 hp.2.1 i s₀
  choose CD hD using fun k => (hk k).1
  choose CW hW using fun k => (hk k).2
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |C₁| + ∑ k, |CD k| + ∑ k, |CW k| := ⟨_, rfl⟩
  have z1 : 0 ≤ ∑ k, |CD k| := sum_nonneg fun _ _ => abs_nonneg _
  have z2 : 0 ≤ ∑ k, |CW k| := sum_nonneg fun _ _ => abs_nonneg _
  have t1 : C₁ ≤ T := by linarith [le_abs_self C₁]
  have t2 : ∀ k, CD k ≤ T := fun k => by
    have := single_le_sum (f := fun k => |CD k|) (fun _ _ => abs_nonneg _) (mem_univ k)
    linarith [le_abs_self (CD k), abs_nonneg C₁]
  have t3 : ∀ k, CW k ≤ T := fun k => by
    have := single_le_sum (f := fun k => |CW k|) (fun _ _ => abs_nonneg _) (mem_univ k)
    linarith [le_abs_self (CW k), abs_nonneg C₁]
  refine ⟨T, ?_⟩
  filter_upwards [h1, eventually_all.2 hD, eventually_all.2 hW, hL.eventually_ge_atTop 1] with b h1 hD hW hL1 ψ hψ
  have w1 : C₁ / bigL d b ≤ T / bigL d b := div_le_div_of_nonneg_right t1 (by linarith)
  obtain ⟨a1, a2, a3⟩ := h1 ψ hψ
  exact ⟨a1.trans w1, a2.trans w1, a3.trans w1, fun k => ⟨(hD k ψ hψ).trans (div_le_div_of_nonneg_right (t2 k) (Real.sqrt_nonneg _)),
    fun s hs => (hW k ψ hψ s hs).trans (div_le_div_of_nonneg_right (t3 k) (Real.sqrt_nonneg _))⟩⟩

end PairingMeasurements.StateSite
