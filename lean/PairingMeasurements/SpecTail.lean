/-
The mass at the right end is small when the second logarithm is not small: a consequence of the two moving cuts. The constants of a sector.
-/
import PairingMeasurements.SpecPhys

namespace PairingMeasurements.Spec

open Finset Module Radial SectorDat SectorRow Wave PairingMeasurements.Frame ThreePairings VolumeGap Form

variable {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ}

/-- The control of the right end. -/
def Tail (D : Dat) (P : ℕ → ℕ → ℝ) (L C : ℝ) (N : ℕ) : Prop := ∀ (v : ℕ → ℂ) (Λ T : ℕ), Λ ≤ T → T ≤ N →
  ((T : ℝ) - Λ) * ∑ i ∈ range D.n, (if N ≤ band (D.ell i) + Λ then 1 else 0) * ‖v i‖ ^ 2 ≤ 2 * (En D P L v + C * nsq D v) + 2 * T * ∑ κ ∈ range D.n, (if band (D.kay κ) < T then 1 else 0) * ‖tv D P v κ‖ ^ 2

lemma part_form {a : Fin 5 → ℕ} {I K : Fin 5} (v : EuclideanSpace ℂ (SpinIndex a)) (i : ℕ) : ‖part a I K v i‖ ^ 2 = form a I K (fun l => if band l = i then 1 else 0) v := by
  unfold part bandProj
  rw [← form_sq]; congr 1; funext l; split_ifs <;> simp

lemma cut_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : E} {K : ℕ} {p : ℕ → E} (h : Cuts.Pieces v K p) (s : Finset ℕ) : ‖v - ∑ i ∈ s, p i‖ ^ 2 = ‖v‖ ^ 2 - ∑ i ∈ s, ‖p i‖ ^ 2 := by
  have h1 := norm_sub_sq (𝕜 := ℂ) v (∑ i ∈ s, p i)
  have h2 := congrArg Complex.re (h.inner_sum_part s)
  rw [Complex.ofReal_re] at h2
  have h3 : RCLike.re (inner ℂ v (∑ i ∈ s, p i)) = (inner ℂ (∑ i ∈ s, p i) v).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [h3, h2] at h1
  rw [h1, h.norm_sum]; ring

theorem exists_tail (S : ℕ) (d : Fin 4 → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℕ) (H : ℤ) (m : Model S d b H) (P : ℕ → ℕ → ℝ), (∀ v ∈ secSp (spins S d b) (yy d b H), ∀ g : ℝ → ℝ,
    form (spins S d b) 1 2 g v = ∑ i ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).ell i) * ‖co m.e v i‖ ^ 2 ∧
    form (spins S d b) 2 3 g v = ∑ κ ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).kay κ) * ‖tr (dat _ _ _ _ m.F) P (co m.e v) κ‖ ^ 2) →
      Tail (dat _ _ _ _ m.F) P (bigL d b) C ⌊bigL d b⌋₊ := by
  have h0 : ∀ i, (0 : ℝ) ≤ d i := fun i => (d i).cast_nonneg
  refine ⟨3 + 8 * (1 + d 0 + d 1 + d 2 + d 3) * Real.exp 2, by have := h0 0; have := h0 1; have := h0 2; have := h0 3; positivity, fun b H m P hf u Λ T hΛ hT => ?_⟩
  set D := dat _ _ _ _ m.F with hD
  let v := vec D m.e u
  have hv : v ∈ secSp (spins S d b) (yy d b H) := vec_mem m.he u
  have hco : ∀ i < D.n, co m.e v i = u i := fun i hi => co_vec m.he u hi
  have htr : ∀ κ, tr D P (co m.e v) κ = tv D P u κ := fun κ => sum_congr rfl fun i hi => by rw [hco i (mem_range.1 hi)]; rfl
  have f1 : ∀ g : ℝ → ℝ, form (spins S d b) 1 2 g v = ∑ i ∈ range D.n, g (D.ell i) * ‖u i‖ ^ 2 := fun g => by
    rw [(hf v hv g).1]; exact sum_congr rfl fun i hi => by rw [hco i (mem_range.1 hi)]
  have f2 : ∀ g : ℝ → ℝ, form (spins S d b) 2 3 g v = ∑ κ ∈ range D.n, g (D.kay κ) * ‖tv D P u κ‖ ^ 2 := fun g => by
    rw [(hf v hv g).2]; exact sum_congr rfl fun κ _ => by rw [htr]
  have hnv : ‖v‖ ^ 2 = nsq D u := by
    rw [norm_co m.he hv]; exact sum_congr rfl fun i hi => by rw [hco i (mem_range.1 hi)]
  set N := ⌊bigL d b⌋₊ with hN
  let R := spins S d b 1 + spins S d b 2 + spins S d b 3 + 1 + (N + 1)
  have sq := Square.square (a := spins S d b) (I := 1) (K := 2) (J := 3) (by decide) (by decide) (by decide) (Square.bigM_bounds d b 0).1 (c := 1 + d 0 + d 1 + d 2 + d 3) (by linarith [h0 0, h0 1, h0 2, h0 3])
    (Square.bigM_bounds d b 0).2 (Square.bigM_bounds d b 2).2 v R (by omega) (by change N ≤ R; omega)
  rw [f1, f2, hnv] at sq
  have p1 := pieces (a := spins S d b) (I := 1) (K := 2) (by decide) v (X := spins S d b 1 + spins S d b 2) le_rfl
  have p2 := pieces (a := spins S d b) (I := 2) (K := 3) (by decide) v (X := spins S d b 2 + spins S d b 3) le_rfl
  change ∑ k ∈ range R, ‖Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N k‖ ^ 2 ≤ En D P (bigL d b) u + _ at sq
  set hi := ∑ i ∈ range D.n, (if N ≤ band (D.ell i) + Λ then 1 else 0) * ‖u i‖ ^ 2 with hhi
  set lo := ∑ κ ∈ range D.n, (if band (D.kay κ) < T then 1 else 0) * ‖tv D P u κ‖ ^ 2 with hlo
  have one : ∀ t ∈ Ico Λ T, hi ≤ 2 * ‖Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N (N - t)‖ ^ 2 + 2 * lo := fun t ht => by
    obtain ⟨t1, t2⟩ := mem_Ico.1 ht
    let x := v - ∑ i ∈ range (N - t), part (spins S d b) 1 2 v i
    let y := ∑ j ∈ range t, part (spins S d b) 2 3 v j
    have e1 : Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N (N - t) = x - y := by unfold Cuts.defect; rw [show N - (N - t) = t by omega]
    have hx : hi ≤ ‖x‖ ^ 2 := by
      rw [cut_mass p1, hnv]
      simp only [part_form, f1]
      rw [sum_comm]
      unfold nsq
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul, sum_ite_eq]
      split_ifs with c1 c2
      · have := mem_range.1 c2; omega
      · linarith
      · linarith
      · linarith [sq_nonneg ‖u i‖]
    have hy : ‖y‖ ^ 2 ≤ lo := by
      rw [p2.norm_sum]
      simp only [part_form, f2]
      rw [sum_comm]
      refine sum_le_sum fun κ _ => ?_
      rw [← sum_mul, sum_ite_eq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs with c1 c2
      · exact le_rfl
      · have := mem_range.1 c1; omega
      · exact zero_le_one
      · exact le_rfl
    have hxy : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    rw [e1]
    have := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]
  have hlo0 : 0 ≤ lo := sum_nonneg fun κ _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  have tot : ∑ t ∈ Ico Λ T, ‖Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N (N - t)‖ ^ 2 ≤ ∑ k ∈ range R, ‖Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N k‖ ^ 2 := by
    rw [← sum_image (s := Ico Λ T) (g := fun t => N - t) (f := fun k => ‖Cuts.defect v (part (spins S d b) 1 2 v) (part (spins S d b) 2 3 v) N k‖ ^ 2) fun t ht t' ht' h => by
      have := (mem_Ico.1 ht).2; have := (mem_Ico.1 ht').2; simp only at h; omega]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨t, -, rfl⟩ := mem_image.1 hk
    exact mem_range.2 (by omega)
  have s1 := sum_le_sum one
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hΛ, ← mul_sum] at s1
  have hΛ0 : (0 : ℝ) ≤ Λ := Λ.cast_nonneg
  nlinarith [mul_nonneg hΛ0 hlo0]

end PairingMeasurements.Spec
