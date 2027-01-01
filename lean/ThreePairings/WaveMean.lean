/-
"The Three Pairings on One State" (`pairings.tex`): the uniform law of the pair 34 from the law of the pair 23 and the sum law of the two exponents (`other_law`).
The overlap bound gives one inequality for the distribution function, and the mean, which is `1/2`, gives the other one.
-/
import ThreePairings.WordMain

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology ThreePairings.Word

/-- A distribution function that is at most the one of the uniform law, with the mean `1/2`, is the one of the uniform law. -/
lemma dist_lower {F : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K) (mono : Monotone F) (h0 : ∀ v, 0 ≤ F v)
    (h1 : ∀ j ∈ Finset.Icc 1 (K ^ 2), F ((j : ℝ) / K ^ 2) ≤ (j : ℝ) / K ^ 2 + 1 / K ^ 2)
    (hm : ∑ j ∈ Finset.Icc 1 (K ^ 2), (1 - F ((j : ℝ) / K ^ 2)) ≤ (K : ℝ) ^ 2 / 2 + 3) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : v - 7 / K ≤ F v := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  rcases le_or_gt v (2 / K) with h | h
  · have : (2 : ℝ) / K ≤ 7 / K := by gcongr; norm_num
    linarith [h0 v]
  set j₀ := ⌊(K : ℝ) ^ 2 * v⌋₊ with hj
  have a1 : (j₀ : ℝ) ≤ (K : ℝ) ^ 2 * v := Nat.floor_le (mul_nonneg hn.le hv.1)
  have a2 : (K : ℝ) ^ 2 * v < j₀ + 1 := Nat.lt_floor_add_one _
  have a3 : 2 * (K : ℝ) < (K : ℝ) ^ 2 * v := by
    rw [div_lt_iff₀ hK0] at h; nlinarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have a4 : K ≤ j₀ := by
    have : (K : ℝ) < j₀ + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have a5 : j₀ ≤ K ^ 2 := by
    have : (j₀ : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith [hv.2]
    exact_mod_cast this
  set J := Finset.Ioc (j₀ - K) j₀ with hJ
  have hsub : J ⊆ Finset.Icc 1 (K ^ 2) := fun j hj => by rw [hJ, Finset.mem_Ioc] at hj; rw [Finset.mem_Icc]; omega
  set c : ℝ := v - 2 / K - F v with hc
  have pt : ∀ j ∈ Finset.Icc 1 (K ^ 2), (1 - 1 / (K : ℝ) ^ 2) - (j : ℝ) / K ^ 2 + (if j ∈ J then c else 0) ≤ 1 - F ((j : ℝ) / K ^ 2) := fun j hj => by
    split_ifs with h2
    · rw [hJ, Finset.mem_Ioc] at h2
      have b1 : F ((j : ℝ) / K ^ 2) ≤ F v := mono (by
        rw [div_le_iff₀ hn]
        have : (j : ℝ) ≤ j₀ := by exact_mod_cast h2.2
        linarith)
      have b2 : v - 2 / K ≤ (j : ℝ) / K ^ 2 := by
        have b3 : (j₀ : ℝ) + 1 ≤ j + K := by exact_mod_cast (by omega : j₀ + 1 ≤ j + K)
        rw [le_div_iff₀ hn]
        have : (v - 2 / K) * (K : ℝ) ^ 2 = (K : ℝ) ^ 2 * v - 2 * K := by field_simp
        rw [this]; linarith
      have : 0 < 1 / (K : ℝ) ^ 2 := by positivity
      linarith
    · linarith [h1 j hj]
  have h3 := (Finset.sum_le_sum pt).trans hm
  have g1 : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = n * (n + 1) / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, g1, Finset.sum_const, Nat.card_Icc, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.sum_const, hJ,
    Nat.card_Ioc, show j₀ - (j₀ - K) = K by omega, nsmul_eq_mul, nsmul_eq_mul] at h3
  push_cast [Nat.add_sub_cancel] at h3
  have e1 : (K : ℝ) ^ 2 * (1 - 1 / K ^ 2) - (K : ℝ) ^ 2 * (K ^ 2 + 1) / 2 / K ^ 2 = (K : ℝ) ^ 2 / 2 - 3 / 2 := by field_simp; ring
  rw [e1] at h3
  have h4 : c ≤ 5 / K := by rw [le_div_iff₀ hK0]; linarith
  have e2 : (7 : ℝ) / K = 5 / K + 2 / K := by ring
  rw [e2]; linarith

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The exponent as a complex number. -/
noncomputable def idc : ℝ → ℂ := fun t => (t : ℂ)

/-- **The sum law**: `X₂₃ + X₃₄ = 1` on the states, up to `o(1)` in norm. -/
def SumLaw (V : (b : ℕ) → Set (Sp (spins S d b))) : Prop := Small V fun b ψ => ‖G S d b 0 idc ψ + G S d b 1 idc ψ - ψ‖

/-- The distribution function of an exponent. -/
noncomputable def dist (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 6) (ψ : Sp (spins S d b)) (c : ℝ) : ℝ := ‖G S d b k (le c) ψ‖ ^ 2

lemma dist_mono (b : ℕ) (k : Fin 6) (ψ : Sp (spins S d b)) : Monotone (dist S d b k ψ) := fun u v huv => by
  have := G_sq_sub b k huv ψ
  unfold dist
  have h := sq_nonneg ‖G S d b k (le v - le u) ψ‖
  linarith

lemma dist_gt {b : ℕ} (hb : Fine S d b) (k : Fin 6) (ψ : Sp (spins S d b)) {c : ℝ} (hc : c ≤ 2) : ‖G S d b k (gt c) ψ‖ ^ 2 = ‖ψ‖ ^ 2 - dist S d b k ψ c := by
  have h1 : G S d b k (gt c) ψ = G S d b k (le 2 - le c) ψ := hb.congr (fun t ht => by rw [gt, Pi.sub_apply, Pi.sub_apply, le_of_le ht.2]; rfl) ψ
  have h2 : G S d b k (le 2) ψ = ψ := (hb.congr (fun t ht => by rw [le_of_le ht.2]; rfl) ψ).trans (G_one b k ψ)
  rw [h1, G_sq_sub b k hc, h2]; rfl

/-- The mean of an exponent and its distribution function. -/
lemma mean_step {b : ℕ} (hb : Fine S d b) (k : Fin 6) (ψ : Sp (spins S d b)) (h1 : ‖ψ‖ = 1) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.Icc 1 n, (1 - dist S d b k ψ ((j : ℝ) / n)) ≤ n * (inner ℂ ψ (G S d b k idc ψ)).re := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set I := (pairOf k).1
  set K := (pairOf k).2
  have e1 : ∀ c, 1 - dist S d b k ψ c = ∑ i, (if oval S d b k i ≤ c then 0 else 1) * wt (spins S d b) I K ψ i := fun c => by
    unfold dist
    have e0 : (1 : ℝ) = ∑ i, wt (spins S d b) I K ψ i := by rw [sum_wt, h1, one_pow]
    rw [G, F, norm_pairFun_sq]
    conv_lhs => rw [e0]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ - ‖le c (oval S d b k i)‖ ^ 2 * _ = _
    split_ifs with h
    · rw [le_of_le h]; simp [I, K]
    · rw [Word.le_of_lt (not_le.1 h)]; simp [I, K]
  have e2 : (inner ℂ ψ (G S d b k idc ψ)).re = ∑ i, oval S d b k i * wt (spins S d b) I K ψ i := re_inner_pairFun (spins S d b) I K _ ψ
  simp only [e1]
  rw [Finset.sum_comm, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg _ _ _ _ _)
  have h0 := (hb.2 k i).1
  set y := oval S d b k i
  have e3 : ∑ j ∈ Finset.Icc 1 n, (if y ≤ (j : ℝ) / n then (0 : ℝ) else 1) = ((Finset.Icc 1 n).filter fun j : ℕ => ¬ y ≤ (j : ℝ) / n).card := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  rw [e3]
  have h2 : ((Finset.Icc 1 n).filter fun j : ℕ => ¬ y ≤ (j : ℝ) / n) ⊆ Finset.Icc 1 ⌊n * y⌋₊ := fun j hj => by
    rw [Finset.mem_filter, Finset.mem_Icc, not_le, div_lt_iff₀ hn0] at hj
    exact Finset.mem_Icc.2 ⟨hj.1.1, Nat.le_floor (by linarith)⟩
  have h3 := Finset.card_le_card h2
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
  exact (Nat.cast_le.2 h3).trans (Nat.floor_le (by positivity))

/-- **The law of the pair 34.** -/
theorem other_law (hinv : ∀ b, ∀ ψ ∈ V b, ‖ψ‖ = 1) (h0 : ∀ c ∈ Icc (0 : ℝ) 1, Small V fun b ψ => |dist S d b 0 ψ c - c|) (hs : SumLaw V) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Small V fun b ψ => |dist S d b 1 ψ c - c| := by
  -- one inequality, from the overlap bound
  have up : ∀ v ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ b in atTop, ∀ ψ ∈ V b, dist S d b 1 ψ v ≤ v + ε := fun v hv ε hε => by
    set η := min (ε / 6) 1 with hη
    have hη0 : 0 < η := lt_min (by positivity) one_pos
    have hη1 : η ≤ 1 := min_le_right _ _
    have hη2 : η ≤ ε / 6 := min_le_left _ _
    rcases le_or_gt (1 - v) η with hv1 | hv1
    · filter_upwards [fine_ev S d] with b hb ψ hψ
      have := hb.le_const (k := 1) (f := le v) zero_le_one (fun t _ => norm_le_le v t) ψ
      rw [hinv b ψ hψ, mul_one] at this
      have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) this
      unfold dist; linarith
    set u := 1 - v - η with hu
    filter_upwards [fine_ev S d, over_side (S := S) (d := d) (u := u) (v := v) (by linarith) hη0, h0 u ⟨by linarith, by linarith [hv.1]⟩ η hη0] with b hb h1 h2 ψ hψ
    have e0 : G S d b 1 (le v) ψ = G S d b 1 (le v) (G S d b 0 (le u) ψ) + G S d b 1 (le v) (G S d b 0 (gt u) ψ) := by
      rw [← map_add, ← G_add, show le u + gt u = 1 by unfold gt; ring, G_one]
    have h3 := h1 ψ
    rw [hinv b ψ hψ, mul_one] at h3
    have h4 := hb.le_const (k := 1) (f := le v) zero_le_one (fun t _ => norm_le_le v t) (G S d b 0 (gt u) ψ)
    rw [one_mul] at h4
    have h5 := dist_gt hb 0 ψ (c := u) (by linarith [hv.1])
    rw [hinv b ψ hψ] at h5
    have h6 := (abs_le.1 (h2 ψ hψ)).1
    have h7 : ‖G S d b 1 (le v) ψ‖ ≤ η + ‖G S d b 0 (gt u) ψ‖ := by rw [e0]; exact (norm_add_le _ _).trans (add_le_add h3 h4)
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 : ‖G S d b 0 (gt u) ψ‖ ≤ 1 := by
      have := hb.le_const (k := 0) (f := gt u) zero_le_one (fun t _ => norm_gt_le u t) ψ
      rwa [hinv b ψ hψ, mul_one] at this
    unfold dist at h5 h6 ⊢
    nlinarith [norm_nonneg (G S d b 0 (gt u) ψ)]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (7 / ε))
  have hK1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK2 : 1 ≤ K := by exact_mod_cast hK1.le
  have hK3 : 7 / (K : ℝ) ≤ ε := by
    have := (le_max_right 1 (7 / ε)).trans_lt hK
    rw [div_lt_iff₀ hε] at this
    rw [div_le_iff₀ hK0]; linarith
  have hn : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hmem : ∀ j ∈ Finset.Icc 1 (K ^ 2), (j : ℝ) / K ^ 2 ∈ Icc (0 : ℝ) 1 := fun j hj => by
    have h1 : (j : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    exact ⟨by positivity, by rw [div_le_one hn]; exact h1⟩
  have q1 := (Finset.eventually_all (Finset.Icc 1 (K ^ 2))).2 fun j hj => up _ (hmem j hj) (1 / (K : ℝ) ^ 2) (by positivity)
  have q0 := (Finset.eventually_all (Finset.Icc 1 (K ^ 2))).2 fun j hj => h0 _ (hmem j hj) (1 / (K : ℝ) ^ 2) (by positivity)
  filter_upwards [fine_ev S d, q0, q1, up c hc ε hε, hs (1 / (K : ℝ) ^ 2) (by positivity)] with b hb r0 r1 r2 r3 ψ hψ
  have hψ1 := hinv b ψ hψ
  have m0 := mean_step hb 0 ψ hψ1 (n := K ^ 2) (by positivity)
  have m1 := mean_step hb 1 ψ hψ1 (n := K ^ 2) (by positivity)
  push_cast at m0 m1
  have m2 : ∑ j ∈ Finset.Icc 1 (K ^ 2), (1 - 1 / (K : ℝ) ^ 2 - (j : ℝ) / K ^ 2) ≤ ∑ j ∈ Finset.Icc 1 (K ^ 2), (1 - dist S d b 0 ψ ((j : ℝ) / K ^ 2)) :=
    Finset.sum_le_sum fun j hj => by have := (abs_le.1 (r0 j hj ψ hψ)).2; linarith
  have g1 : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = n * (n + 1) / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, g1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at m2
  push_cast [Nat.add_sub_cancel] at m2
  have e1 : (K : ℝ) ^ 2 * (1 - 1 / K ^ 2) - (K : ℝ) ^ 2 * (K ^ 2 + 1) / 2 / K ^ 2 = (K : ℝ) ^ 2 / 2 - 3 / 2 := by field_simp; ring
  rw [e1] at m2
  have m3 : (inner ℂ ψ (G S d b 0 idc ψ)).re + (inner ℂ ψ (G S d b 1 idc ψ)).re - 1 ≤ 1 / (K : ℝ) ^ 2 := by
    have e2 : inner ℂ ψ (G S d b 0 idc ψ + G S d b 1 idc ψ - ψ) = inner ℂ ψ (G S d b 0 idc ψ) + inner ℂ ψ (G S d b 1 idc ψ) - 1 := by
      rw [inner_sub_right, inner_add_right, inner_self_eq_norm_sq_to_K, hψ1]; simp
    have e3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ (G S d b 0 idc ψ + G S d b 1 idc ψ - ψ))
    rw [e2, hψ1, one_mul] at e3
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at e3
    exact e3.trans (r3 ψ hψ)
  have m4 : (K : ℝ) ^ 2 * (inner ℂ ψ (G S d b 1 idc ψ)).re ≤ (K : ℝ) ^ 2 / 2 + 3 := by
    have h1 := mul_le_mul_of_nonneg_left m3 hn.le
    have e4 : (K : ℝ) ^ 2 * (1 / (K : ℝ) ^ 2) = 1 := by field_simp
    rw [e4] at h1
    nlinarith
  have low := dist_lower (F := dist S d b 1 ψ) hK2 (dist_mono b 1 ψ) (fun v => by unfold dist; positivity) (fun j hj => r1 j hj ψ hψ) (m1.trans m4) hc
  exact abs_le.2 ⟨by linarith, by linarith [r2 ψ hψ]⟩

end ThreePairings.Wave
