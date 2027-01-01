/-
"The Three Pairings on One State": the overlap bound of Lemma 3.1 in terms of the observables, for the pairs 23 and 34 (`over_side`) and for a
side pair with the pair 24 (`over_diag`); complementary pairs have separated half lines (`sep`).
-/
import ThreePairings.WordFrame
import ThreePairings.WordRank
import ThreePairings.WordGeom

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- A function of an observable as a function of the spin that vanishes outside the possible spins. -/
lemma cut_form (b : ℕ) (k : Fin 6) (g : ℝ → ℂ) : ∃ f : ℝ → ℂ, F S d b k g = pairFun (spins S d b) (pairOf k).1 (pairOf k).2 f ∧
    (∀ C, 0 ≤ C → (∀ t, ‖g t‖ ≤ C) → ∀ l, ‖f l‖ ≤ C) ∧
      ∀ l, f l ≠ 0 → 0 ≤ l ∧ l ≤ top S d b k ∧ g (observable (spins S d b) (bigM d b) k l) ≠ 0 := by
  refine ⟨_, pairFun_cut (pairOf_ne k).1 _, fun C hC h l => ?_, fun l hl => ?_⟩
  · split_ifs
    · exact h _
    · simpa using hC
  · split_ifs at hl with h1
    · exact ⟨h1.1, h1.2, hl⟩
    · exact absurd rfl hl

lemma le_ne {c t : ℝ} (h : le c t ≠ 0) : t ≤ c := by
  by_contra h1; exact h (le_of_lt (not_le.1 h1))

/-- The complement `1_{t > c}`. -/
noncomputable def gt (c : ℝ) : ℝ → ℂ := 1 - le c

lemma gt_of_le {c t : ℝ} (h : t ≤ c) : gt c t = 0 := by rw [gt, Pi.sub_apply, le_of_le h]; simp
lemma gt_of_lt {c t : ℝ} (h : c < t) : gt c t = 1 := by rw [gt, Pi.sub_apply, le_of_lt h]; simp
lemma gt_ne {c t : ℝ} (h : gt c t ≠ 0) : c < t := by
  by_contra h1; exact h (gt_of_le (not_lt.1 h1))
lemma norm_gt_le (c t : ℝ) : ‖gt c t‖ ≤ 1 := by
  rcases le_or_gt t c with h | h
  · rw [gt_of_le h]; simp
  · rw [gt_of_lt h]; simp

lemma Fine.zero {b : ℕ} (h : Fine S d b) {k : Fin 6} {f : ℝ → ℂ} (hf : ∀ t ∈ Icc (0 : ℝ) 2, f t = 0) (v : Sp (spins S d b)) : G S d b k f v = 0 := by
  have := h.le_const (k := k) (f := f) le_rfl (fun t ht => by rw [hf t ht, norm_zero]) v
  rw [zero_mul] at this
  exact norm_le_zero_iff.1 this

lemma rpow_small {p : ℝ} (hp : p < 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, bigM d b ^ p ≤ ε := by
  have h1 := (tendsto_rpow_neg_atTop (y := -p) (by linarith)).comp (bigM_tendsto d)
  rw [neg_neg] at h1
  exact (h1.eventually (Iic_mem_nhds hε))

lemma one_le_rpow' {M u : ℝ} (hM : 1 < M) (hu : 0 ≤ u) : 1 ≤ M ^ u := Real.one_le_rpow hM.le hu

/-- The pairs 23 and 34. -/
theorem over_side {u v : ℝ} (huv : u + v < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ, ‖G S d b 1 (le v) (G S d b 0 (le u) φ)‖ ≤ ε * ‖φ‖ := by
  rcases lt_or_ge u 0 with hu | hu
  · filter_upwards [fine_ev S d] with b hb φ
    rw [hb.zero (k := 0) (f := le u) (fun t ht => le_of_lt (lt_of_lt_of_le hu ht.1)), map_zero, norm_zero]; positivity
  rcases lt_or_ge v 0 with hv | hv
  · filter_upwards [fine_ev S d] with b hb φ
    rw [hb.zero (k := 1) (f := le v) (fun t ht => le_of_lt (lt_of_lt_of_le hv ht.1)), norm_zero]; positivity
  filter_upwards [fine_ev S d, (bigM_tendsto d).eventually_ge_atTop (2 * dsum d : ℝ), rpow_small (d := d) (p := u + v - 1) (by linarith) (ε := ε / 18) (by positivity)]
    with b hb hD hs φ
  set M := bigM d b with hM
  have hM1 : 1 < M := hb.1
  have hM0 : 0 < M := by linarith
  obtain ⟨f, e1, f1, f2⟩ := cut_form (S := S) (d := d) b 0 (le u)
  obtain ⟨g, e2, g1, g2⟩ := cut_form (S := S) (d := d) b 1 (le v)
  have hu1 := one_le_rpow' hM1 hu
  have hv1 := one_le_rpow' hM1 hv
  have b1 := (outer_real S d b (j := 1) (by decide)).1
  have b3 := (outer_real S d b (j := 3) (by decide)).1
  have h := overlap_low (a := spins S d b) (I := 1) (K := 2) (L := 3) (by decide) (by decide) (by decide) (f := f) (g := g) (f1 1 zero_le_one (norm_le_le u))
    (g1 1 zero_le_one (norm_le_le v)) (x := M ^ u) (y := M ^ v) (m := M / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun l hl => by
      obtain ⟨h3, h4, h5⟩ := f2 l hl
      have h6 := (obs_le_iff S d hM1 0 h3 h4 u).1 (le_ne h5)
      change 1 + l ≤ M ^ u at h6
      linarith)
    (fun l hl => by
      obtain ⟨h3, h4, h5⟩ := g2 l hl
      have h6 := (obs_le_iff S d hM1 1 h3 h4 v).1 (le_ne h5)
      change 1 + l ≤ M ^ v at h6
      linarith) φ
  rw [G, G, e1, e2]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h7 : M ^ (u + v - 1) = M ^ u * M ^ v / M := by rw [Real.rpow_sub hM0, Real.rpow_add hM0, Real.rpow_one]
  rw [h7] at hs
  rw [div_le_iff₀ hM0] at hs
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hu1 hv1 zero_le_one (by linarith)]

/-- A side pair at a small spin, and the pair 24 near its maximal spin. -/
theorem over_diag {k : Fin 6} (hk : k ∈ ({0, 1} : Set (Fin 6))) {u s : ℝ} (hs0 : 0 ≤ s) (hus : 2 * u + s < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ, ‖G S d b 4 (le s) (G S d b k (le u) φ)‖ ≤ ε * ‖φ‖ := by
  rcases lt_or_ge u 0 with hu | hu
  · filter_upwards [fine_ev S d] with b hb φ
    rw [hb.zero (k := k) (f := le u) (fun t ht => le_of_lt (lt_of_lt_of_le hu ht.1)), map_zero, norm_zero]; positivity
  filter_upwards [fine_ev S d, (bigM_tendsto d).eventually_ge_atTop (2 * dsum d + 1 : ℝ),
    rpow_small (d := d) (p := 2 * u + s - 1) (by linarith) (ε := ε ^ 2 / 324) (by positivity)] with b hb hD hsm φ
  set M := bigM d b with hM
  have hM1 : 1 < M := hb.1
  have hM0 : 0 < M := by linarith
  have hD0 : (0 : ℝ) ≤ dsum d := Nat.cast_nonneg _
  obtain ⟨f, e1, f1, f2⟩ := cut_form (S := S) (d := d) b k (le u)
  obtain ⟨g, e2, g1, g2⟩ := cut_form (S := S) (d := d) b 4 (le s)
  have hu1 := one_le_rpow' hM1 hu
  have hs1 := one_le_rpow' hM1 hs0
  have b1 := outer_real S d b (j := 1) (by decide)
  have b2 := outer_real S d b (j := 2) (by decide)
  have b3 := outer_real S d b (j := 3) (by decide)
  have hk4 : (k : ℕ) < 4 := by rcases hk with rfl | rfl <;> decide
  have hfx : ∀ l, f l ≠ 0 → l ≤ M ^ u := fun l hl => by
    obtain ⟨h3, h4, h5⟩ := f2 l hl
    have h6 := (obs_le_iff S d hM1 k h3 h4 u).1 (le_ne h5)
    rw [arg, ite_eq_left hk4] at h6
    linarith
  have hgy : ∀ l, g l ≠ 0 → top S d b 4 - M ^ s ≤ l := fun l hl => by
    obtain ⟨h3, h4, h5⟩ := g2 l hl
    have h6 := (obs_le_iff S d hM1 4 h3 h4 s).1 (le_ne h5)
    change 1 + top S d b 4 - l ≤ M ^ s at h6
    linarith
  have hfin : ∀ p q : ℝ, p ≤ M + dsum d → q ≤ M + dsum d → √((2 * M ^ u + 1) ^ 2 * ((2 * M ^ s + 1) * (p + q + 1)) / (M / 2) ^ 2) ≤ ε := by
    intro p q hp hq
    refine Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩
    have h7 : M ^ (2 * u + s - 1) = (M ^ u) ^ 2 * M ^ s / M := by
      rw [Real.rpow_sub hM0, Real.rpow_add hM0, Real.rpow_one, mul_comm 2 u, Real.rpow_mul hM0.le, Real.rpow_two]
    rw [h7, div_le_iff₀ hM0] at hsm
    rw [div_le_iff₀ (by positivity)]
    have h8 : (2 * M ^ u + 1) ^ 2 ≤ 9 * (M ^ u) ^ 2 := by nlinarith
    have h9 : (2 * M ^ s + 1) * (p + q + 1) ≤ (3 * M ^ s) * (3 * M) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    calc _ ≤ 9 * (M ^ u) ^ 2 * ((3 * M ^ s) * (3 * M)) :=
          (mul_le_mul_of_nonneg_left h9 (by positivity)).trans (mul_le_mul_of_nonneg_right h8 (by positivity))
      _ = 81 * M * ((M ^ u) ^ 2 * M ^ s) := by ring
      _ ≤ 81 * M * (ε ^ 2 / 324 * M) := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := by ring
  rw [G, G, e1, e2]
  rcases hk with rfl | rfl
  · have h := overlap_high (a := spins S d b) (I := 2) (K := 1) (L := 3) (by decide) (by decide) (by decide) (f := f) (g := g)
      (f1 1 zero_le_one (norm_le_le u)) (g1 1 zero_le_one (norm_le_le s)) (x := M ^ u) (y := M ^ s) (m := M / 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hfx hgy φ
    rw [← pairFun_symm (I := 1) (K := 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hfin _ _ b1.2 b3.2) (norm_nonneg _))
  · have h := overlap_high (a := spins S d b) (I := 2) (K := 3) (L := 1) (by decide) (by decide) (by decide) (f := f) (g := g)
      (f1 1 zero_le_one (norm_le_le u)) (g1 1 zero_le_one (norm_le_le s)) (x := M ^ u) (y := M ^ s) (m := M / 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hfx (fun l hl => by rw [add_comm ((spins S d b 3 : ℕ) : ℝ)]; exact hgy l hl) φ
    rw [← pairFun_symm (I := 1) (K := 3)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hfin _ _ b3.2 b1.2) (norm_nonneg _))

/-- Complementary pairs of outer spins. -/
def Compl (k k' : Fin 6) : Prop := (k = 0 ∧ k' = 2) ∨ (k = 2 ∧ k' = 0) ∨ (k = 1 ∧ k' = 3) ∨ (k = 3 ∧ k' = 1) ∨ (k = 4 ∧ k' = 5) ∨ (k = 5 ∧ k' = 4)

lemma Compl.symm {k k' : Fin 6} (h : Compl k k') : Compl k' k := by unfold Compl at *; tauto

lemma Compl.closed {k k' : Fin 6} (h : Compl k k') (a : Fin 5 → ℕ) : Closed a (pairOf k).1 (pairOf k).2 (pairOf k').1 (pairOf k').2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun k => ?_⟩ <;>
    · unfold tot; rw [Fin.sum_univ_five]; simp [pairOf]; abel

lemma Compl.lt {k k' : Fin 6} (h : Compl k k') : ((k : ℕ) < 4 ↔ (k' : ℕ) < 4) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

lemma G_comm {k k' : Fin 6} (h : Compl k k') (b : ℕ) (f g : ℝ → ℂ) (v : Sp (spins S d b)) : G S d b k f (G S d b k' g v) = G S d b k' g (G S d b k f v) := by
  rw [G, G, ← act_mul, ← act_mul]
  exact congrArg (fun B => toEuclideanLin B v) (pairFun_comm (h.closed _) _ _)

/-- On the invariant space a complementary pair cannot have its exponent `≤ u` while that of the pair itself is `> v > u`. -/
theorem sep {k k' : Fin 6} (h : Compl k k') {u v : ℝ} (huv : u < v) :
    ∀ᶠ b in atTop, ∀ φ ∈ invariantSpace (spins S d b), G S d b k' (le u) (G S d b k (gt v) φ) = 0 := by
  rcases lt_or_ge u 0 with hu | hu
  · filter_upwards [fine_ev S d] with b hb φ _
    exact hb.zero (k := k') (f := le u) (fun t ht => le_of_lt (lt_of_lt_of_le hu ht.1)) _
  have hv : 0 < v := by linarith
  -- the difference of the powers beats every constant
  have hpow : ∀ K : ℝ, ∀ᶠ b in atTop, bigM d b ^ u + K < bigM d b ^ v := fun K => by
    have h1 := (tendsto_rpow_atTop (show 0 < v - u by linarith)).comp (bigM_tendsto d)
    filter_upwards [h1.eventually_ge_atTop (|K| + 2), fine_ev S d] with b h2 h3
    have h4 := one_le_rpow' h3.1 hu
    have h5 : bigM d b ^ v = bigM d b ^ u * bigM d b ^ (v - u) := by rw [← Real.rpow_add (by linarith [h3.1])]; congr 1; ring
    rw [h5]
    change |K| + 2 ≤ bigM d b ^ (v - u) at h2
    nlinarith [le_abs_self K, abs_nonneg K]
  have hK0 := Real.sqrt_nonneg (casR S)
  by_cases hk : (k : ℕ) < 4
  · have hk' := h.lt.1 hk
    filter_upwards [hpow (√(casR S) + 2), fine_ev S d] with b h1 hb φ hφ
    obtain ⟨f, e1, -, f2⟩ := cut_form (S := S) (d := d) b k (gt v)
    obtain ⟨g, e2, -, g2⟩ := cut_form (S := S) (d := d) b k' (le u)
    rw [G, G, e1, e2]
    refine near_zero (h.closed _) hφ (x := bigM d b ^ v - 1) (y := bigM d b ^ u) (by linarith [one_le_rpow' hb.1 hu]) (by change _ + √(casR S) + 1 < _; linarith)
      (fun l hl => ?_) fun l hl => ?_
    · obtain ⟨h3, h4, h5⟩ := f2 l hl
      have h6 := (not_congr (obs_le_iff S d hb.1 k h3 h4 v)).1 (not_le.2 (gt_ne h5))
      rw [arg, ite_eq_left hk] at h6
      linarith
    · obtain ⟨h3, h4, h5⟩ := g2 l hl
      have h6 := (obs_le_iff S d hb.1 k' h3 h4 u).1 (le_ne h5)
      rw [arg, ite_eq_left hk'] at h6
      linarith
  · have hk' : ¬ (k' : ℕ) < 4 := fun h' => hk (h.lt.2 h')
    filter_upwards [hpow (√(casR S) + 2 * dsum d + 4), fine_ev S d] with b h1 hb φ hφ
    obtain ⟨f, e1, -, f2⟩ := cut_form (S := S) (d := d) b k (gt v)
    obtain ⟨g, e2, -, g2⟩ := cut_form (S := S) (d := d) b k' (le u)
    have t1 := top_bounds S d b k
    have t2 := top_bounds S d b k'
    rw [G_comm h.symm]
    rcases lt_or_ge (1 + top S d b k) (bigM d b ^ v) with h7 | h7
    · -- there is no such spin
      have : F S d b k (gt v) = 0 := by
        rw [e1, ← zero_smul ℂ (1 : Op (spins S d b)), ← pairFun_const (spins S d b) (pairOf k).1 (pairOf k).2]
        refine congrArg _ (funext fun l => ?_)
        by_contra hl
        obtain ⟨h3, h4, h5⟩ := f2 l hl
        have h6 := (not_congr (obs_le_iff S d hb.1 k h3 h4 v)).1 (not_le.2 (gt_ne h5))
        exact h6 ((arg_bounds S d b k h3 h4).2.trans h7.le)
      rw [G, this, map_zero]; rfl
    rw [G, G, e1, e2]
    refine near_zero (h.symm.closed _) hφ (x := 1 + top S d b k' - bigM d b ^ u) (y := 1 + top S d b k - bigM d b ^ v) (by linarith)
      (by change _ + √(casR S) + 1 < _; linarith) (fun l hl => ?_) fun l hl => ?_
    · obtain ⟨h3, h4, h5⟩ := g2 l hl
      have h6 := (obs_le_iff S d hb.1 k' h3 h4 u).1 (le_ne h5)
      rw [arg, ite_eq_right hk'] at h6
      linarith
    · obtain ⟨h3, h4, h5⟩ := f2 l hl
      have h6 := (not_congr (obs_le_iff S d hb.1 k h3 h4 v)).1 (not_le.2 (gt_ne h5))
      rw [arg, ite_eq_right hk] at h6
      linarith

end ThreePairings.Word
