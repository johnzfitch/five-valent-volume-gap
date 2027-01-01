/-
"The Three Pairings on One State": the hypothesis `UniformOn` (the exponents of the pairs 23 and 34 are asymptotically uniform on a family of
sets of unit vectors), the calculus of small quantities, and the masses of intervals.
-/
import ThreePairings.WordScale

namespace ThreePairings

open Matrix VolumeGap ConservedQuantity Set Filter Topology

/-- `V b` is a set of unit vectors of the invariant space on which the exponents of the pairs 23 and 34 are asymptotically uniform. -/
structure UniformOn (S : ℕ) (d : Fin 4 → ℕ) (V : (b : ℕ) → Set (EuclideanSpace ℂ (SpinIndex (spins S d b)))) : Prop where
  inv : ∀ b, ∀ ψ ∈ V b, ψ ∈ invariantSpace (spins S d b) ∧ ‖ψ‖ = 1
  law : ∀ k ∈ ({0, 1} : Set (Fin 6)), ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ b in atTop, ∀ ψ ∈ V b,
    ‖inner ℂ ψ (toEuclideanLin (word (spins S d b) (bigM d b) [(k, (Set.Iic c).indicator 1)]) ψ) - c‖ < ε

namespace Word

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The quantity `u` is eventually small, uniformly on `V b`. -/
def Small (V : (b : ℕ) → Set (Sp (spins S d b))) (u : (b : ℕ) → Sp (spins S d b) → ℝ) : Prop := ∀ ε > 0, ∀ᶠ b in atTop, ∀ ψ ∈ V b, u b ψ ≤ ε

lemma Small.mono {u v : (b : ℕ) → Sp (spins S d b) → ℝ} (hv : Small V v) (h : ∀ᶠ b in atTop, ∀ ψ ∈ V b, u b ψ ≤ v b ψ) : Small V u := by
  intro ε hε
  filter_upwards [hv ε hε, h] with b h1 h2 ψ hψ
  exact (h2 ψ hψ).trans (h1 ψ hψ)

lemma Small.add {u v : (b : ℕ) → Sp (spins S d b) → ℝ} (hu : Small V u) (hv : Small V v) : Small V fun b ψ => u b ψ + v b ψ := by
  intro ε hε
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)] with b h1 h2 ψ hψ
  linarith [h1 ψ hψ, h2 ψ hψ]

lemma Small.const_mul {u : (b : ℕ) → Sp (spins S d b) → ℝ} (hu : Small V u) {C : ℝ} (hC : 0 ≤ C) : Small V fun b ψ => C * u b ψ := by
  intro ε hε
  filter_upwards [hu (ε / (C + 1)) (by positivity)] with b h1 ψ hψ
  have h2 := h1 ψ hψ
  calc C * u b ψ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2 hC
    _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

lemma small_zero : Small V fun _ _ => 0 := fun _ hε => Eventually.of_forall fun _ _ _ => hε.le

/-- It is enough to be small up to every positive error. -/
lemma Small.approx {u : (b : ℕ) → Sp (spins S d b) → ℝ}
    (h : ∀ ε > 0, ∃ v, Small V v ∧ ∀ᶠ b in atTop, ∀ ψ ∈ V b, u b ψ ≤ v b ψ + ε) : Small V u := by
  intro ε hε
  obtain ⟨v, h1, h2⟩ := h _ (half_pos hε)
  filter_upwards [h1 _ (half_pos hε), h2] with b h3 h4 ψ hψ
  linarith [h3 ψ hψ, h4 ψ hψ]

/-- The indicator of `(-∞, c]`. -/
noncomputable def le (c : ℝ) : ℝ → ℂ := (Iic c).indicator 1

lemma le_of_le {c t : ℝ} (h : t ≤ c) : le c t = 1 := indicator_of_mem (mem_Iic.2 h) _
lemma le_of_lt {c t : ℝ} (h : c < t) : le c t = 0 := indicator_of_notMem (by simpa using h) _
lemma norm_le_le (c t : ℝ) : ‖le c t‖ ≤ 1 := by
  rcases le_or_gt t c with h | h
  · rw [le_of_le h]; simp
  · rw [le_of_lt h]; simp
lemma le_mul (c c' : ℝ) : (fun t => le c t * le c' t) = le (min c c') := by
  funext t
  rcases le_or_gt t c with h | h <;> rcases le_or_gt t c' with h' | h'
  · rw [le_of_le h, le_of_le h', le_of_le (le_min h h'), one_mul]
  · rw [le_of_lt h', le_of_lt (lt_of_le_of_lt (min_le_right _ _) h'), mul_zero]
  · rw [le_of_lt h, le_of_lt (lt_of_le_of_lt (min_le_left _ _) h), zero_mul]
  · rw [le_of_lt h, le_of_lt (lt_of_le_of_lt (min_le_left _ _) h), zero_mul]

lemma fine_ev (S : ℕ) (d : Fin 4 → ℕ) : ∀ᶠ b in atTop, Fine S d b := oval_mem S d

/-- The part of `[0, 1]` below `c`. -/
noncomputable def clip (c : ℝ) : ℝ := max 0 (min c 1)

lemma clip_sub_le {u v : ℝ} (h : u ≤ v) : clip v - clip u ≤ v - u := by
  unfold clip
  rcases max_cases 0 (min v 1) with h1 | h1 <;> rcases max_cases 0 (min u 1) with h2 | h2 <;> rcases min_cases v 1 with h3 | h3 <;>
    rcases min_cases u 1 with h4 | h4 <;> linarith

lemma clip_one_sub (c : ℝ) : clip (1 - c) = 1 - clip c := by
  unfold clip
  rcases max_cases 0 (min (1 - c) 1) with h1 | h1 <;> rcases max_cases 0 (min c 1) with h2 | h2 <;> rcases min_cases (1 - c) 1 with h3 | h3 <;>
    rcases min_cases c 1 with h4 | h4 <;> linarith

lemma G_sq_le (b : ℕ) (k : Fin 6) (c : ℝ) (ψ : Sp (spins S d b)) : inner ℂ ψ (G S d b k (le c) ψ) = ((‖G S d b k (le c) ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [G, F, inner_pairFun, norm_pairFun_sq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul]
  congr 1
  rcases le_or_gt (observable (spins S d b) (bigM d b) k (sval (spins S d b) (pairOf k).1 (pairOf k).2 i)) c with h | h
  · rw [le_of_le h]; simp
  · rw [le_of_lt h]; simp

lemma G_sq_sub (b : ℕ) (k : Fin 6) {u v : ℝ} (huv : u ≤ v) (ψ : Sp (spins S d b)) :
    ‖G S d b k (le v - le u) ψ‖ ^ 2 = ‖G S d b k (le v) ψ‖ ^ 2 - ‖G S d b k (le u) ψ‖ ^ 2 := by
  rw [G, G, G, F, F, F, norm_pairFun_sq, norm_pairFun_sq, norm_pairFun_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  rw [Pi.sub_apply]
  rcases le_or_gt (observable (spins S d b) (bigM d b) k (sval (spins S d b) (pairOf k).1 (pairOf k).2 i)) u with h | h
  · rw [le_of_le h, le_of_le (h.trans huv)]; simp
  · rw [le_of_lt h]; simp

lemma word_single (b : ℕ) (k : Fin 6) (f : ℝ → ℂ) : word (spins S d b) (bigM d b) [(k, f)] = F S d b k f := by
  unfold word F; simp

variable (h : UniformOn S d V)
include h

theorem mass {k : Fin 6} (hk : k ∈ ({0, 1} : Set (Fin 6))) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ ∈ V b, |‖G S d b k (le c) ψ‖ ^ 2 - clip c| ≤ ε := by
  have key : ∀ c ∈ Icc (0 : ℝ) 1, ∀ᶠ b in atTop, ∀ ψ ∈ V b, |‖G S d b k (le c) ψ‖ ^ 2 - c| ≤ ε := by
    intro c hc
    filter_upwards [h.law k hk c hc ε hε] with b hb ψ hψ
    have h1 := hb ψ hψ
    rw [word_single] at h1
    change ‖inner ℂ ψ (G S d b k (le c) ψ) - c‖ < ε at h1
    rw [G_sq_le, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.le
  rcases lt_or_ge c 0 with h0 | h0
  · filter_upwards [fine_ev S d] with b hb ψ hψ
    have h1 : ‖G S d b k (le c) ψ‖ ≤ 0 * ‖ψ‖ := hb.le_const le_rfl (fun t ht => by rw [le_of_lt (lt_of_lt_of_le h0 ht.1)]; simp) ψ
    have h2 : ‖G S d b k (le c) ψ‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    rw [h2, clip, min_eq_left (by linarith), max_eq_left h0.le]
    simpa using hε.le
  rcases le_or_gt c 1 with h1 | h1
  · filter_upwards [key c ⟨h0, h1⟩] with b hb ψ hψ
    rw [clip, min_eq_left h1, max_eq_right h0]
    exact hb ψ hψ
  · filter_upwards [key 1 ⟨zero_le_one, le_rfl⟩, fine_ev S d] with b hb hf ψ hψ
    have h2 := (abs_le.1 (hb ψ hψ)).1
    have h3 : ‖G S d b k (le 1) ψ‖ ≤ ‖G S d b k (le c) ψ‖ := hf.le (fun t _ => by
      rcases le_or_gt t 1 with h4 | h4
      · rw [le_of_le h4, le_of_le (h4.trans h1.le)]
      · rw [le_of_lt h4]; simp) ψ
    have h4 : ‖G S d b k (le c) ψ‖ ≤ 1 * ‖ψ‖ := hf.le_const zero_le_one (fun t _ => norm_le_le _ _) ψ
    rw [(h.inv b ψ hψ).2, mul_one] at h4
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h6 := pow_le_one₀ (n := 2) (norm_nonneg _) h4
    rw [clip, min_eq_right h1.le, max_eq_right zero_le_one, abs_le]
    constructor <;> linarith

/-- A short interval has a small mass. -/
theorem short {k : Fin 6} (hk : k ∈ ({0, 1} : Set (Fin 6))) {u v η : ℝ} (huv : u ≤ v) (hη : 0 < η) (huv' : v - u < η ^ 2) :
    ∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b k (le v - le u) ψ‖ ≤ η := by
  have hε : 0 < (η ^ 2 - (v - u)) / 2 := by linarith
  filter_upwards [mass h hk u hε, mass h hk v hε] with b h1 h2 ψ hψ
  refine le_of_sq_le_sq ?_ hη.le
  rw [G_sq_sub b k huv]
  have := (abs_le.1 (h1 ψ hψ)).1
  have := (abs_le.1 (h2 ψ hψ)).2
  have := clip_sub_le huv
  linarith

/-- A bounded function that vanishes on `[0, 2]` except at one point is negligible. -/
theorem small_point {k : Fin 6} (hk : k ∈ ({0, 1} : Set (Fin 6))) {f : ℝ → ℂ} {C c : ℝ} (hC : 0 ≤ C) (hf : ∀ t ∈ Icc (0 : ℝ) 2, ‖f t‖ ≤ C)
    (hc : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ c → f t = 0) : Small V fun b ψ => ‖G S d b k f ψ‖ := by
  intro ε hε
  set η := ε / (C + 1) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [short h hk (u := c - η ^ 2 / 2) (v := c) (by nlinarith [sq_nonneg η]) hη0 (by nlinarith [pow_pos hη0 2]), fine_ev S d]
    with b h1 h2 ψ hψ
  have h3 : ‖G S d b k f ψ‖ ≤ ‖G S d b k ((C : ℂ) • (le c - le (c - η ^ 2 / 2))) ψ‖ := h2.le (fun t ht => by
    by_cases h4 : t = c
    · rw [Pi.smul_apply, Pi.sub_apply, le_of_le h4.le, le_of_lt (by rw [h4]; linarith [pow_pos hη0 2])]
      simpa [abs_of_nonneg hC] using hf t ht
    · rw [hc t ht h4, norm_zero]; exact norm_nonneg _) ψ
  rw [G_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at h3
  calc _ ≤ C * η := h3.trans (mul_le_mul_of_nonneg_left (h1 ψ hψ) hC)
    _ ≤ (C + 1) * η := by nlinarith
    _ = ε := by rw [hη]; field_simp

end Word

end ThreePairings
