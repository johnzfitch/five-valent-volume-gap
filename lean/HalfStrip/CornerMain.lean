/-
The corner with two zero traces, part 21: the splitting of a pair of the domain at the corner.
-/
import HalfStrip.CornerLimit
import HalfStrip.LocalCut

namespace HalfStrip.Corner

open MeasureTheory Set

/-- A pair of the domain is the sum of the localised pair, which belongs to the graph, and a pair of the domain that vanishes near the corner. -/
theorem corner_split (m : ℕ) {n lam c : ℝ} {closed : Prop} {q : H × H} (hq : InDomain m n lam c closed q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m n lam c closed ∧ InDomain m n lam c closed q₂ ∧
      (∀ᵐ p ∂volume.restrict strip, ρ ≤ dist p (0, 0) → q₁.1 p = 0) ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q₂.1 p = 0 := by
  obtain ⟨F, hF, hqF, h3, h4, h5, h6, h7⟩ := id hq
  obtain ⟨α, hα, C, hC⟩ := id h6
  set ρ₀ := min ρ 1 with hρ₀
  have hρ0 : 0 < ρ₀ := lt_min hρ one_pos
  have hρ1 : ρ₀ ≤ 1 := min_le_right _ _
  set h : ℝ × ℝ → ℝ := fun p => (q.2 p - potential m n lam c p * F p) / 2 with hh
  have hI : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn h (box s t) ∧ F (s, t) = dprim h (s, t) := fun s t hs ht => by
    obtain ⟨i1, e1⟩ := h7 s t hs ht
    refine ⟨i1.div_const 2, ?_⟩
    rw [e1, dprim, hh, integral_div, one_div, inv_mul_eq_div]; rfl
  obtain ⟨hs, ht, γ₁, hγ0, hγ1, K, hK, hstar⟩ := corner_data hF hα (fun p hp => (hC p hp).1) hρ0 hρ1 (fun _ => rfl) hI
  obtain ⟨q₁, hq₁, e1, e2⟩ := exists_local hF hqF h3 h4 h5 h6 (fun _ => rfl) hI hρ0 hρ1 hs ht
  have hd : ∀ p ∈ strip, dist p (0, 0) = max p.1 p.2 := fun p hp => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hp.1, abs_of_pos hp.2.1]
  refine ⟨q₁, q - q₁, (add_sub_cancel _ _).symm, ?_, InDomain.sub hq hq₁, ?_, ρ₀ / 2, by positivity, ?_⟩
  · refine local_mem hρ0 hρ1 (hI ρ₀ ρ₀ hρ0.le ⟨hρ0.le, by linarith [Real.pi_gt_three]⟩).1 (fun p hp => ?_) hγ0 hγ1 hK hstar e1 e2
    exact (hI p.1 p.2 hp.1.1.le ⟨hp.2.1.le, by linarith [hp.2.2, Real.pi_gt_three]⟩).2
  · filter_upwards [e1, ae_strip_mem] with p a1 hp hdist
    rw [hd p hp] at hdist
    rw [a1]
    rcases le_max_iff.1 ((min_le_left _ _).trans hdist : ρ₀ ≤ _) with a | a
    · rw [thr_zero hρ0 a]; ring
    · rw [thr_zero hρ0 a]; ring
  · filter_upwards [e1, hqF, Lp.coeFn_sub q.1 q₁.1, ae_strip_mem] with p a1 a2 a3 hp hdist
    rw [hd p hp, max_lt_iff] at hdist
    change (q.1 - q₁.1 : H) p = 0
    rw [a3, Pi.sub_apply, a1, a2, thr_one hρ0 hdist.1.le, thr_one hρ0 hdist.2.le]; ring

end HalfStrip.Corner
