/-
"The Three Pairings on One State" (`pairings.tex`), the last corollary: the phases of the eigenvectors in every order of the outer spins (`all_off`).
-/
import ThreePairings.WaveOrder

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory ThreePairings.Word PhaseRule

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ}

/-- The sign of a record for the reflection `t ↦ 1 - t`. -/
noncomputable def rs (m dn : ℕ) (lam : ℤ) (r : ℕ × ℕ) (k : ℕ) : ℝ := (-1) ^ (r.2 + k * delta m dn lam r.1)

lemma rs_or (r : ℕ × ℕ) (k : ℕ) : rs m dn lam r k = 1 ∨ rs m dn lam r k = -1 := neg_one_pow_eq_or ℝ _

/-- The difference of two frequencies of one row is an integer with the parity of the signs. -/
lemma freq_int {r r' : ℕ × ℕ} (h : r.1 = r'.1) (k k' : ℕ) : ∃ n : ℤ, (-1) ^ k * gg m dn lam r - (-1) ^ k' * gg m dn lam r' = n ∧
    rs m dn lam r k * rs m dn lam r' k' = (-1) ^ n := by
  unfold gg rs
  rw [← h, ← pow_add]
  set δ := delta m dn lam r.1
  have par : ∀ (n : ℤ) (N : ℕ), Even (n - N) → ((-1 : ℝ)) ^ N = (-1) ^ n := fun n N ⟨a, ha⟩ => by
    rw [show n = (N : ℤ) + 2 * a by omega, zpow_add₀ (by norm_num), zpow_natCast, _root_.zpow_mul]; norm_num
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k' with ⟨a', rfl | rfl⟩
  · refine ⟨r.2 - r'.2, ?_, par _ _ ⟨-(r'.2 + a * δ + a' * δ), by push_cast; ring⟩⟩
    simp only [pow_mul, pow_succ]; push_cast; norm_num
  · refine ⟨r.2 + r'.2 + 2 - δ, ?_, par _ _ ⟨1 - δ * (1 + a + a'), by push_cast; ring⟩⟩
    simp only [pow_mul, pow_succ]; push_cast; norm_num; ring
  · refine ⟨-(r.2 + r'.2 + 2) + δ, ?_, par _ _ ⟨-(1 + r.2 + r'.2 + a * δ + a' * δ), by push_cast; ring⟩⟩
    simp only [pow_mul, pow_succ]; push_cast; norm_num; ring
  · refine ⟨r'.2 - r.2, ?_, par _ _ ⟨-(r.2 + δ * (1 + a + a')), by push_cast; ring⟩⟩
    simp only [pow_mul, pow_succ]; push_cast; norm_num

/-- The reflection `t ↦ 1 - t` in the limit of two records. -/
lemma lr_reflect (r r' : ℕ × ℕ) (k k' : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ((rs m dn lam r k * rs m dn lam r' k' : ℝ) : ℂ) * lr m dn lam r r' k k' (fun t => le c (1 - t)) = lim m dn lam r r' k k' c := by
  rw [← lr_le r r' k k' hc]
  unfold lr lf
  by_cases h : r.1 = r'.1
  swap
  · rw [ite_eq_right h]; simp
  rw [ite_eq_left h]
  obtain ⟨n, h1, h2⟩ := freq_int (m := m) (dn := dn) (lam := lam) h k k'
  rw [h1, h2]
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t => le c t * (Real.cos (Real.pi * n * (1 - t)) : ℂ)) 1
  rw [sub_self, sub_zero] at h3
  have h4 : ∫ t in (0 : ℝ)..1, le c (1 - t) * (Real.cos (Real.pi * n * t) : ℂ) = ∫ t in (0 : ℝ)..1, le c t * (Real.cos (Real.pi * n * (1 - t)) : ℂ) := by
    rw [← h3]
    exact intervalIntegral.integral_congr fun t _ => by simp only [sub_sub_cancel]
  have h5 : ∀ t, Real.cos (Real.pi * n * (1 - t)) = (-1) ^ n * Real.cos (Real.pi * n * t) := fun t => by
    rw [show Real.pi * n * (1 - t) = n * Real.pi - Real.pi * n * t by ring, Real.cos_int_mul_pi_sub]
  have h6 : ∫ t in (0 : ℝ)..1, le c t * (Real.cos (Real.pi * n * (1 - t)) : ℂ) = (((-1) ^ n : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, le c t * (Real.cos (Real.pi * n * t) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [h5]; push_cast; ring
  rw [h4, h6]
  have h7 : (((-1) ^ n : ℝ) : ℂ) * (((-1) ^ n : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_zpow]; norm_num
  linear_combination (((1 : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, le c t * (Real.cos (Real.pi * n * t) : ℂ)) * h7

/-- One step between two orders. -/
lemma off_step {d' : Fin 4 → ℕ} {j : Fin 6} (ht : Turn S d d' {(0, j)}) (hr : ∀ i r, IsRecordOf S d' m dn lam i r ↔ IsRecordOf S d m dn lam i r)
    (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (h : ∀ i, UniformOn S d (levelSet S d i)) {σ : ℕ × ℕ → ℕ → ℝ} (hσ : ∀ r k, σ r k = 1 ∨ σ r k = -1)
    (hl : ∀ r r' k k', ∀ c ∈ Ico (0 : ℝ) 1, ((σ r k * σ r' k' : ℝ) : ℂ) * lr m dn lam r r' k k' (wordLaw [(j, le c)]) = lim m dn lam r r' k k' c)
    (ho : Off S m dn lam d) : Off S m dn lam d' := by
  obtain ⟨W, w1, w2⟩ := ht
  obtain ⟨Ψ, h1, h2⟩ := ho
  have hρ : ∀ i, ∃ ρ, ∀ r, IsRecordOf S d m dn lam i r → r = ρ := fun i => by
    by_cases hx : ∃ r, IsRecordOf S d m dn lam i r
    · obtain ⟨ρ, hρ⟩ := hx
      exact ⟨ρ, fun r h => record_unique hn hpar h hρ⟩
    · exact ⟨(0, 0), fun r h => absurd ⟨r, h⟩ hx⟩
  choose ρ hρ using hρ
  refine ⟨fun i k b => (σ (ρ i) k : ℂ) • W b (Ψ i k b), fun i k => ?_, fun i i' k k' r r' g g' c hc => ?_⟩
  · filter_upwards [h1 i k] with b hb
    have h3 := w1 b _ i _ hb
    refine ⟨Submodule.smul_mem _ _ h3.1, ?_, by rw [map_smul, smul_comm, h3.2.2, smul_comm]⟩
    rw [norm_smul, h3.2.1, Complex.norm_real]
    rcases hσ (ρ i) k with h | h <;> rw [h] <;> norm_num
  · rw [hr] at g g'
    have hw : Allowed [(j, le c)] := fun x hx => by
      rw [List.mem_singleton.1 hx]; exact Or.inr ⟨Iic c, ordConnected_Iic, rfl⟩
    have h3 := (off_word h h1 h2 i i' k k' g g' hw).const_mul ((σ r k * σ r' k' : ℝ) : ℂ)
    rw [hl r r' k k' c hc] at h3
    refine h3.congr fun b => ?_
    beta_reduce
    rw [← hρ i r g, ← hρ i' r' g', word_single, map_smul, w2 (0, j) rfl b (le c), inner_smul_left, inner_smul_right, (W b).inner_map_map, Complex.conj_ofReal]
    change _ * inner ℂ (Ψ i k b) (G S d b j (le c) (Ψ i' k' b)) = _
    push_cast; ring

/-- **The eigenvectors with the scalar products of the waves in every order**, from the sum law. -/
theorem all_off (hs : SumLaws S) (hp : IsPatternOf S d m dn lam) : Off S m dn lam d := by
  obtain ⟨hS, hd, hn, hmn, π, hπ⟩ := id hp
  have back : ∀ (d : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), (d ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin 4)) = d := fun d σ => funext fun x => by simp
  have hpat : ∀ (d : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), IsPatternOf S (d ∘ σ) m dn lam → IsPatternOf S d m dn lam := fun d σ h => by
    obtain ⟨a1, a2, a3, a4, π, hπ⟩ := h
    refine ⟨a1, ?_, a3, a4, σ * π, hπ⟩
    have := even_comp σ⁻¹ a2
    rwa [back] at this
  have key := perm_closure (P := fun d => ¬(IsPatternOf S d m dn lam → Off S m dn lam d)) (fun d h1 h2 => h1 fun h3 => ?_) (fun d h1 h2 => h1 fun h3 => ?_) π⁻¹ (d ∘ π)
  · rw [back] at key
    by_contra h
    refine key (fun h1 => h (h1 hp)) fun h1 => ?_
    obtain ⟨e, W, hW⟩ := good_wave (d := d ∘ π) hS hn hp.parity hmn hπ
    exact good_off hS (even_comp π hd) hn hp.parity hW
  · have h4 := hpat d _ h3
    refine off_step (j := 1) (σ := rs m dn lam) (turn_rot.mono (by simp)) (fun i r => record_comp _) hn hp.parity (all_uniform hs h4) rs_or (fun r r' k k' c hc => ?_) (h2 h4)
    rw [← lr_reflect r r' k k' ⟨hc.1, hc.2.le⟩]
    congr 2
    exact funext fun t => single_law 1 c t
  · have h4 := hpat d _ h3
    refine off_step (j := 0) (σ := fun _ _ => 1) turn_swap (fun i r => record_comp _) hn hp.parity (all_uniform hs h4) (fun _ _ => Or.inl rfl)
      (fun r r' k k' c hc => ?_) (h2 h4)
    rw [← lr_le r r' k k' ⟨hc.1, hc.2.le⟩, show wordLaw [((0 : Fin 6), le c)] = le c from funext fun t => single_law 0 c t]
    simp

end ThreePairings.Wave
