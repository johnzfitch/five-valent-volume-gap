/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem "The probabilities": the joint law of `H` and the three rescaled operators `D̂_i` on a state (`joint_law`), from the
probabilities of the levels of `D₀` and from the agreement of the eigenvectors of the three operators.
-/
import PairingMeasurements.JointMain
import PairingMeasurements.BoxTotal
import PairingMeasurements.SpecBox
import PairingMeasurements.StateOne

namespace PairingMeasurements.JointP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ}

lemma mass_step {x m p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : |m - 1 / 2| ≤ η / 2) (hm1 : |m - 1 / 2| ≤ 1 / 4) (h : |x / m - p| < η / 2) : |x - 1 / 2 * p| ≤ η := by
  obtain ⟨a1, a2⟩ := abs_le.1 hm1
  have hm0 : 0 < m := by linarith
  have e : x - 1 / 2 * p = (x / m - p) * m + p * (m - 1 / 2) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hm0, abs_of_nonneg hp0]
  have h1 := mul_le_mul h.le (show m ≤ 1 by linarith) hm0.le ((abs_nonneg _).trans h.le)
  have h2 := mul_le_mul hp1 hm (abs_nonneg _) zero_le_one
  linarith

/-- The law in one of the two sectors. -/
theorem law_sector (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} {H : ℤ} (hH : H ∈ sectors S) {θ C : ℝ}
    (hmass : ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → |‖act (sector (spins S d b) H) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b)
    (hbox : ∀ s : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ φ, Lev S d b 0 H s φ →
      |‖(inner ℂ φ (act (sector (spins S d b) H) ψ) : ℂ)‖ ^ 2 / ‖act (sector (spins S d b) H) ψ‖ ^ 2 - boxProb θ s| < ε)
    (hsame : ∀ s : ℕ, ∀ k : Fin 3, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ φ φ', Lev S d b 0 H s φ → Lev S d b k H s φ' → 1 - ε < ‖(inner ℂ φ φ' : ℂ)‖ ^ 2)
    {w : List Meas} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖(inner ℂ (act (sector (spins S d b) H) ψ) (act (w.map (Meas.op S d b)).prod (act (sector (spins S d b) H) ψ)) : ℂ) -
        1 / 2 * ∑' s : ℕ, (boxProb θ s : ℂ) * (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod‖ < ε := by
  obtain ⟨⟨K₁, hK₁, hA⟩, -⟩ := tame_word (S := S) (d := d) w hw
  obtain ⟨K₂, hK₂, hV⟩ := val_bound w hw H
  obtain ⟨K, hK⟩ : ∃ K, K = K₁ + K₂ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have htot : HasSum (boxProb θ) 1 := BoxTotal.total θ
  have hp1 : ∀ s, boxProb θ s ≤ 1 := fun s => le_hasSum htot s fun j _ => boxProb_nonneg θ j
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ + K * √ρ + K * ρ < ε := by
    have hc : Continuous fun ρ : ℝ => ρ + K * √ρ + K * ρ := by fun_prop
    have h1 := hc.tendsto 0
    simp only [Real.sqrt_zero, mul_zero, add_zero] at h1
    have h2 := (h1.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _).eventually (gt_mem_nhds hε)
    obtain ⟨ρ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h4, h3⟩
  obtain ⟨N, hN⟩ := (htot.tendsto_sum_nat.eventually (lt_mem_nhds (show 1 - ρ < 1 by linarith))).exists
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (2 * (N + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηN : (N + 1) * η ≤ ρ / 2 := by rw [hη]; apply le_of_eq; field_simp
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (Word.bigM_tendsto d)
  have hCL := (hL.const_div_atTop C).eventually (gt_mem_nhds (show 0 < min (η / 2) (1 / 4) by positivity))
  have e1 := (eventually_all_finset (range N)).2 fun s _ => hbox s (η / 2) (half_pos hη0)
  have e2 := (eventually_all_finset (range N)).2 fun s _ => fix_word hS hd hH (hsame s) w hw η hη0
  filter_upwards [hmass, hCL, e1, e2, sector_dim hd hH N] with b b1 b2 b3 b4 b5 ψ hψ
  obtain ⟨φ, hφ, hφL⟩ := exists_lev (S := S) (d := d) b 0 H
  have hm := (b1 ψ hψ).trans b2.le
  have hv : ‖act (sector (spins S d b) H) ψ‖ ≤ 1 := (Ordered.sector_bound H ψ).trans_eq (Ordered.state_norm hψ)
  refine (mean_sector (φ := fun s : Fin N => φ (Fin.castLE b5 s)) (hφ.comp _ (Fin.castLE_injective b5)) (A := toEuclideanLin (w.map (Meas.op S d b)).prod) hK0 hη0.le
    (fun v => (hA b v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (z := fun s => (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod) (fun s => (hV _).trans (by linarith))
    (fun s => (b4 s (mem_range.2 s.2) _ (hφL (Fin.castLE b5 s))).le) hv (boxProb_nonneg θ) htot ?_ (fun s => ?_) hN.le hηN).trans_lt hρ
  · linarith [hm.trans (min_le_left _ _)]
  · exact mass_step (boxProb_nonneg θ s) (hp1 s) (hm.trans (min_le_left _ _)) (hm.trans (min_le_right _ _)) (b3 s (mem_range.2 s.2) ψ hψ _ (hφL (Fin.castLE b5 s)))

/-- The mean of an operator that commutes with the sectors. -/
lemma mean_split {b : ℕ} (hb : S ≤ b) {A : Op (spins S d b)} (hA : ∀ H, Commute A (sector (spins S d b) H)) (ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))) :
    (inner ℂ ψ (act A ψ) : ℂ) = ∑ H ∈ sectors S, inner ℂ (act (sector (spins S d b) H) ψ) (act A (act (sector (spins S d b) H) ψ)) := by
  have h1 : ∀ H, (sector (spins S d b) H)ᴴ = sector (spins S d b) H := fun H => Ordered.pair_herm 0 4 fun x => by split_ifs <;> simp
  have h2 : ∀ H, (inner ℂ (act (sector (spins S d b) H) ψ) (act A (act (sector (spins S d b) H) ψ)) : ℂ) = inner ℂ ψ (act A (act (sector (spins S d b) H) ψ)) := fun H => by
    have h3 : act (sector (spins S d b) H) (act A (act (sector (spins S d b) H) ψ)) = act A (act (sector (spins S d b) H) ψ) := by
      rw [← Ordered.act_move (hA H)]
      have h4 : act (sector (spins S d b) H) (act (sector (spins S d b) H) ψ) = act (sector (spins S d b) H * sector (spins S d b) H) ψ := (Word.act_mul _ _ _).symm
      rw [h4, Ordered.sector_mul, ite_eq_left rfl]
    have h5 := Word.inner_act' (sector (spins S d b) H) ψ (act A (act (sector (spins S d b) H) ψ))
    rw [h1] at h5
    exact h5.symm.trans (congrArg (inner ℂ ψ) h3)
  rw [sum_congr rfl fun H _ => h2 H, ← inner_sum, ← Ordered.act_sum, Ordered.sum_sector hb]

/-- **The joint law**, from the probabilities of the levels (`box_probability`) and from the agreement of the eigenvectors (`same_levels`). -/
theorem joint_law
    (hbox : ∀ {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}, IsPatternOf S d m dn lam → ∀ {i : ℕ} {r : ℕ × ℕ}, IsRecordOf S d m dn lam i r → ∀ {H : ℤ}, H = r.1 ∨ H = -r.1 → ∀ (s : ℕ)
      {ε : ℝ}, 0 < ε → ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 →
        act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
          |‖inner ℂ φ (act (sector (spins S d b) H) ψ)‖ ^ 2 / ‖act (sector (spins S d b) H) ψ‖ ^ 2 - boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s| < ε)
    (hsame : ∀ {S : ℕ} {d : Fin 4 → ℕ}, 0 < S → Even (S + d 0 + d 1 + d 2 + d 3) → ∀ {H : ℤ}, H ∈ sectors S → ∀ (k k' : Fin 3) (s : ℕ) {ε : ℝ}, 0 < ε →
      ∀ᶠ b in atTop, ∀ φ ∈ sectorSpace (spins S d b) H, ∀ φ' ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → ‖φ'‖ = 1 →
        act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
        act (opD (spins S d b) (bigL d b) k') φ' = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k')) (sectorSpace (spins S d b) H) s : ℂ) • φ' →
          1 - ε < ‖inner ℂ φ φ'‖ ^ 2)
    {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Meas} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ (act (w.map (Meas.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' s : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s : ℂ) * (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod‖ < ε := by
  obtain ⟨C, h⟩ := StateSite.order_one_state hp hr 0
  obtain ⟨⟨K, hK, hA⟩, hcomm⟩ := tame_word (S := S) (d := d) w hw
  have hR : (r.1 : ℤ) ≠ -(r.1 : ℤ) := by have := hr.1.1; omega
  have hm : ∀ H : ℤ, H = r.1 ∨ H = -r.1 → H ∈ sectors S := fun H hH => Spec.record_sector hr.1 hH
  have key : ∀ H : ℤ, (hH : H = r.1 ∨ H = -r.1) → _ := fun H hH => law_sector (i := i) hp.1 hp.2.1 (hm H hH) (θ := Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) (C := C)
    (h.mono fun b hb ψ hψ => by
      obtain ⟨g1, g2, -⟩ := hb ψ hψ
      rcases hH with rfl | rfl
      · exact g1
      · exact g2)
    (fun s ε hε => (hbox hp hr hH s hε).mono fun b hb ψ hψ φ hφ => hb ψ hψ φ hφ.1 hφ.2.1 hφ.2.2)
    (fun s k ε hε => (hsame hp.1 hp.2.1 (hm H hH) 0 k s hε).mono fun b hb φ φ' h1 h2 => hb φ h1.1 φ' h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2) hw (ε := ε / 3) (by positivity)
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (Word.bigM_tendsto d)
  have h0 : Tendsto (fun b => K * (C / bigL d b)) atTop (𝓝 0) := by simpa using (hL.const_div_atTop C).const_mul K
  filter_upwards [h, key _ (Or.inl rfl), key _ (Or.inr rfl), h0.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)), eventually_ge_atTop S] with b b1 b2 b3 b4 b5 ψ hψ
  obtain ⟨-, -, g3, -⟩ := b1 ψ hψ
  have k2 := b2 ψ hψ
  have k3 := b3 ψ hψ
  rw [mean_split b5 (hcomm b)]
  have e1 : sectors S = ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ) ∪ (sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ)) := by
    ext H
    simp only [mem_union, mem_insert, mem_singleton, mem_filter]
    constructor
    · intro hH; by_cases h1 : H = r.1 ∨ H = -r.1
      · exact Or.inl h1
      · exact Or.inr ⟨hH, not_or.1 h1⟩
    · rintro (h1 | h1)
      · exact hm H h1
      · exact h1.1
  have e2 : Disjoint ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ) ((sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ))) := by
    rw [disjoint_left]
    intro H h1 h2
    simp only [mem_insert, mem_singleton] at h1
    have h3 := (mem_filter.1 h2).2
    exact h1.elim h3.1 h3.2
  have g4 : ‖∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ)), (inner ℂ (act (sector (spins S d b) H) ψ) (act (w.map (Meas.op S d b)).prod (act (sector (spins S d b) H) ψ)) : ℂ)‖ ≤ K * (C / bigL d b) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left g3 hK))
    rw [mul_sum]
    refine sum_le_sum fun H _ => ?_
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) (act (sector (spins S d b) H) ψ) (act (w.map (Meas.op S d b)).prod (act (sector (spins S d b) H) ψ))).trans (mul_le_mul_of_nonneg_left (hA b _) (norm_nonneg _))
    exact h1.trans_eq (by ring)
  rw [e1, sum_union e2, sum_pair hR, sum_pair hR]
  have e3 : ∀ x y z u v : ℂ, x + y + z - 1 / 2 * (u + v) = (x - 1 / 2 * u) + (y - 1 / 2 * v) + z := fun x y z u v => by ring
  rw [e3]
  refine (norm_add_le _ _).trans_lt ?_
  have := norm_add_le ((inner ℂ (act (sector (spins S d b) r.1) ψ) (act (w.map (Meas.op S d b)).prod (act (sector (spins S d b) r.1) ψ)) : ℂ) -
        1 / 2 * ∑' s : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s : ℂ) * (w.map (Meas.val r.1 ((s + 1 : ℝ) ^ 2))).prod)
    ((inner ℂ (act (sector (spins S d b) (-(r.1 : ℤ))) ψ) (act (w.map (Meas.op S d b)).prod (act (sector (spins S d b) (-(r.1 : ℤ))) ψ)) : ℂ) -
        1 / 2 * ∑' s : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s : ℂ) * (w.map (Meas.val (-(r.1 : ℤ)) ((s + 1 : ℝ) ^ 2))).prod)
  linarith

end PairingMeasurements.JointP
