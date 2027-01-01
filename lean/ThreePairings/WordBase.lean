/-
"The Three Pairings on One State", the last proof of Section 4: if the indicators of the half lines of every observable act by the law
(`Base`), then all ordered products do (`word_of_base`).
-/
import ThreePairings.WordRel

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The theorem for the indicators of half lines of the observable `k`. -/
def Base (V : (b : ℕ) → Set (Sp (spins S d b))) (k : Fin 6) : Prop := ∀ s, Rel V (fun b => F S d b k (le s)) fun t => le s (law k t)

lemma law_cont (k : Fin 6) : Continuous (law k) := by
  fin_cases k
  · exact continuous_id
  · exact continuous_const.sub continuous_id
  · exact continuous_id
  · exact continuous_const.sub continuous_id
  · exact ((continuous_const.mul continuous_id).sub continuous_const).abs
  · exact ((continuous_const.mul continuous_id).sub continuous_const).abs

lemma law_cases (k : Fin 6) : (∀ t, law k t = t) ∨ (∀ t, law k t = 1 - t) ∨ ∀ t, law k t = |2 * t - 1| := by
  fin_cases k
  · exact Or.inl fun _ => rfl
  · exact Or.inr (Or.inl fun _ => rfl)
  · exact Or.inl fun _ => rfl
  · exact Or.inr (Or.inl fun _ => rfl)
  · exact Or.inr (Or.inr fun _ => rfl)
  · exact Or.inr (Or.inr fun _ => rfl)

lemma law_mem (k : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : law k t ∈ Icc (-1 : ℝ) 3 := by
  obtain ⟨h0, h1⟩ := ht
  rcases law_cases k with h | h | h <;> rw [h]
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨by linarith [abs_nonneg (2 * t - 1)], abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The preimage of a short interval lies in two short intervals. -/
lemma law_thin (k : Fin 6) (c : ℝ) : ∃ p q, ∀ δ > 0, ∀ t, c - δ < law k t → law k t ≤ c + δ →
    (p - 2 * δ < t ∧ t ≤ p + 2 * δ) ∨ (q - 2 * δ < t ∧ t ≤ q + 2 * δ) := by
  rcases law_cases k with h | h | h
  · exact ⟨c, c, fun δ hδ t h1 h2 => by rw [h] at h1 h2; left; constructor <;> linarith⟩
  · exact ⟨1 - c, 1 - c, fun δ hδ t h1 h2 => by rw [h] at h1 h2; left; constructor <;> linarith⟩
  · refine ⟨(1 + c) / 2, (1 - c) / 2, fun δ hδ t h1 h2 => ?_⟩
    rw [h] at h1 h2
    rcases abs_cases (2 * t - 1) with h3 | h3 <;> rw [h3.1] at h1 h2
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- A short interval of the observable `k` has a small mass, also on `g(X₂₃) ψ`. -/
theorem thin (h : UniformOn S d V) {k : Fin 6} (hk : Base V k) (c x : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0,
    (∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b k (le (c + δ) - le (c - δ)) (G S d b 0 (le x) ψ)‖ ≤ η) ∧
      ∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (fun t => (le (c + δ) (law k t) - le (c - δ) (law k t)) * le x t) ψ‖ ≤ η := by
  obtain ⟨p, q, hpq⟩ := law_thin k c
  have hη' : 0 < η / 4 := by positivity
  set δ := (η / 4) ^ 2 / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : ∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (fun t => (le (c + δ) (law k t) - le (c - δ) (law k t)) * le x t) ψ‖ ≤ η / 2 := by
    filter_upwards [fine_ev S d, short h (k := 0) (by simp) (u := p - 2 * δ) (v := p + 2 * δ) (by linarith) hη' (by nlinarith),
      short h (k := 0) (by simp) (u := q - 2 * δ) (v := q + 2 * δ) (by linarith) hη' (by nlinarith)] with b h3 h4 h5 ψ hψ
    have h6 : ‖G S d b 0 (fun t => (le (c + δ) (law k t) - le (c - δ) (law k t)) * le x t) ψ‖ ≤
        ‖G S d b 0 ((le (p + 2 * δ) - le (p - 2 * δ)) + (le (q + 2 * δ) - le (q - 2 * δ))) ψ‖ := by
      refine h3.le (fun t _ => ?_) ψ
      have pos : ∀ u v : ℝ, u ≤ v → ∃ r : ℝ, 0 ≤ r ∧ (le v - le u) t = (r : ℂ) ∧ (u < t → t ≤ v → r = 1) := fun u v huv => by
        rw [Pi.sub_apply]
        rcases le_or_gt t u with h7 | h7
        · exact ⟨0, le_rfl, by rw [le_of_le h7, le_of_le (h7.trans huv)]; simp, fun h8 => absurd h7 (not_le.2 h8)⟩
        rcases le_or_gt t v with h8 | h8
        · exact ⟨1, zero_le_one, by rw [le_of_le h8, le_of_lt h7]; simp, fun _ _ => rfl⟩
        · exact ⟨0, le_rfl, by rw [le_of_lt h8, le_of_lt h7]; simp, fun _ h9 => absurd h8 (not_lt.2 h9)⟩
      obtain ⟨r, hr, e1, f1⟩ := pos (p - 2 * δ) (p + 2 * δ) (by linarith)
      obtain ⟨r', hr', e2, f2⟩ := pos (q - 2 * δ) (q + 2 * δ) (by linarith)
      rw [Pi.add_apply, e1, e2, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul]
      rcases le_or_gt (law k t) (c - δ) with h7 | h7
      · rw [le_of_le h7, le_of_le (by linarith), sub_self, norm_zero, zero_mul]; positivity
      rcases le_or_gt (law k t) (c + δ) with h8 | h8
      · rw [le_of_le h8, le_of_lt h7, sub_zero, norm_one, one_mul]
        refine (norm_le_le _ _).trans ?_
        rcases hpq δ hδ0 t h7 h8 with h9 | h9
        · rw [f1 h9.1 h9.2]; linarith
        · rw [f2 h9.1 h9.2]; linarith
      · rw [le_of_lt h8, le_of_lt h7, sub_self, norm_zero, zero_mul]; positivity
    rw [G_add] at h6
    exact h6.trans ((norm_add_le _ _).trans (by linarith [h4 ψ hψ, h5 ψ hψ]))
  refine ⟨δ, hδ0, ?_, h2.mono fun b hb ψ hψ => (hb ψ hψ).trans (by linarith)⟩
  filter_upwards [h2, hk (c + δ) x _ hη', hk (c - δ) x _ hη'] with b h3 h4 h5 ψ hψ
  have e : G S d b 0 (fun t => (le (c + δ) (law k t) - le (c - δ) (law k t)) * le x t) ψ =
      G S d b 0 (fun t => le (c + δ) (law k t) * le x t) ψ - G S d b 0 (fun t => le (c - δ) (law k t) * le x t) ψ := by
    rw [← G_sub]; congr 2; funext t; simp [sub_mul]
  have h6 := h3 ψ hψ
  have h7 := h4 ψ hψ
  have h8 := h5 ψ hψ
  rw [e] at h6
  rw [G_sub]
  change ‖G S d b k (le (c + δ)) (G S d b 0 (le x) ψ) - _‖ ≤ _ at h7
  change ‖G S d b k (le (c - δ)) (G S d b 0 (le x) ψ) - _‖ ≤ _ at h8
  set y := G S d b 0 (fun t => le (c + δ) (law k t) * le x t) ψ
  set y' := G S d b 0 (fun t => le (c - δ) (law k t) * le x t) ψ
  set z := G S d b k (le (c + δ)) (G S d b 0 (le x) ψ)
  set z' := G S d b k (le (c - δ)) (G S d b 0 (le x) ψ)
  have : z - z' = (z - y) + (y - y') - (z' - y') := by abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_add_le (z - y) (y - y')]

lemma good_lower (h : UniformOn S d V) (k : Fin 6) {A : Set ℝ} (hA : IsLowerSet A) : Good V fun t => A.indicator 1 (law k t) := by
  have e : (fun t => A.indicator (1 : ℝ → ℂ) (law k t)) = (law k ⁻¹' A).indicator 1 := by funext t; rfl
  rw [e]
  refine good_ordConnected h ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hz
  rcases law_cases k with h3 | h3 | h3 <;> simp only [mem_preimage, h3] at hx hy ⊢
  · exact hA h2 hy
  · exact hA (by linarith) hx
  · rcases le_total |2 * x - 1| |2 * y - 1| with h4 | h4
    · refine hA (abs_le.2 ⟨?_, ?_⟩) hy
      · linarith [neg_abs_le (2 * x - 1)]
      · linarith [le_abs_self (2 * y - 1)]
    · refine hA (abs_le.2 ⟨?_, ?_⟩) hx
      · linarith [neg_abs_le (2 * x - 1)]
      · linarith [le_abs_self (2 * y - 1)]

lemma rel_step {k : Fin 6} (hk : Base V k) {σ : ℝ → ℂ} (hσ : σ ∈ Step) : Rel V (fun b => F S d b k σ) fun t => σ (law k t) := by
  intro c
  have hz : ∀ (b : ℕ) (j : Fin 6) (v : Sp (spins S d b)), G S d b j 0 v = 0 := fun b j v => by
    have := G_smul (S := S) (d := d) b j 0 0 v
    rwa [zero_smul, zero_smul] at this
  induction hσ using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hk s c
  | zero =>
    refine small_zero.mono (Eventually.of_forall fun b ψ _ => le_of_eq ?_)
    have e' : (fun t => (0 : ℝ → ℂ) (law k t) * le c t) = 0 := by funext t; simp
    change ‖G S d b k 0 _ - _‖ = 0
    rw [e', hz, hz, sub_zero, norm_zero]
  | add x y _ _ hx hy =>
    refine (hx.add hy).mono (Eventually.of_forall fun b ψ _ => ?_)
    have e' : (fun t => (x + y) (law k t) * le c t) = (fun t => x (law k t) * le c t) + fun t => y (law k t) * le c t := by funext t; simp [add_mul]
    change ‖G S d b k (x + y) _ - _‖ ≤ _
    rw [e', G_add, G_add, add_sub_add_comm]
    exact norm_add_le _ _
  | smul s x _ hx =>
    refine (hx.const_mul (norm_nonneg s)).mono (Eventually.of_forall fun b ψ _ => ?_)
    have e' : (fun t => (s • x) (law k t) * le c t) = s • fun t => x (law k t) * le c t := by funext t; simp [mul_assoc]
    change ‖G S d b k (s • x) _ - _‖ ≤ _
    rw [e', G_smul, G_smul, ← smul_sub, norm_smul]

/-- The relation for the indicators of lower sets. -/
lemma rel_lower (h : UniformOn S d V) {k : Fin 6} (hk : Base V k) {A : Set ℝ} (hA : IsLowerSet A) :
    Rel V (fun b => F S d b k (A.indicator 1)) fun t => A.indicator 1 (law k t) := by
  obtain ⟨s, hs⟩ := lower_eq hA
  have hi : ∀ t, ‖A.indicator (1 : ℝ → ℂ) t - le s t‖ ≤ 1 := fun t => by
    unfold le
    by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ Iic s <;> simp [h1, h2]
  refine Rel.limit fun c ε hε => ?_
  obtain ⟨δ, hδ, h1, h2⟩ := thin h hk s c hε
  have key : ∀ t ∈ Icc (-1 : ℝ) 3, ‖A.indicator (1 : ℝ → ℂ) t - le s t‖ ≤ ‖le (s + δ) t - le (s - δ) t‖ := fun t ht => by
    by_cases h3 : t = s
    · rw [h3, le_of_le (show s ≤ s + δ by linarith), le_of_lt (show s - δ < s by linarith)]
      simpa [h3] using hi s
    · rw [hs t ht h3, sub_self, norm_zero]; exact norm_nonneg _
  refine ⟨_, _, hk s, ?_, ?_⟩
  · filter_upwards [h1, fine_ev S d] with b h3 h4 ψ hψ
    refine le_trans ?_ (h3 ψ hψ)
    have e : toEuclideanLin (F S d b k (A.indicator 1) - F S d b k (le s)) (G S d b 0 (le c) ψ) = G S d b k (A.indicator 1 - le s) (G S d b 0 (le c) ψ) := by
      rw [G_sub, act_sub]
    rw [e]
    exact h4.le (fun t ht => key t ⟨by linarith [ht.1], by linarith [ht.2]⟩) _
  · filter_upwards [h2, fine_ev S d] with b h3 h4 ψ hψ
    refine le_trans ?_ (h3 ψ hψ)
    refine h4.le (fun t ht => ?_) _
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (key _ (law_mem k ht)) (norm_nonneg _)

/-- All that the induction over the word needs of one factor. -/
structure Factor (V : (b : ℕ) → Set (Sp (spins S d b))) (A : (b : ℕ) → Op (spins S d b)) (w : ℝ → ℂ) : Prop where
  rel : Rel V A w
  bdd : Bdd A
  good : Good V w

theorem factor_of_allowed (h : UniformOn S d V) {k : Fin 6} (hk : Base V k) {f : ℝ → ℂ}
    (hf : Continuous f ∨ ∃ A : Set ℝ, A.OrdConnected ∧ f = A.indicator 1) : Factor V (fun b => F S d b k f) fun t => f (law k t) := by
  have hn := fun b ψ hψ => (h.inv b ψ hψ).2
  rcases hf with hf | ⟨A, hA, rfl⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 3)).exists_bound_of_continuousOn hf.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
    refine ⟨Rel.limit fun c ε hε => ?_, bdd_F k hC0 fun t ht => hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Good.limit (hf.comp (law_cont k)).measurable (fun ε hε => ?_) hn⟩
    · obtain ⟨σ, hσ, h1⟩ := step_approx hf hε
      refine ⟨_, _, rel_step hk hσ, ?_, ?_⟩ <;> filter_upwards [fine_ev S d] with b hb ψ hψ
      · have e : toEuclideanLin (F S d b k f - F S d b k σ) (G S d b 0 (le c) ψ) = G S d b k (f - σ) (G S d b 0 (le c) ψ) := by
          rw [G_sub, act_sub]
        have h2 := hb.le_const (k := k) (f := f - σ) hε.le (fun t ht => h1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (G S d b 0 (le c) ψ)
        have h3 := hb.le_const (k := 0) zero_le_one (fun t _ => norm_le_le c t) ψ
        rw [hn b ψ hψ] at h3
        rw [e]
        nlinarith
      · have h2 := hb.le_const (k := 0) (f := fun t => (f (law k t) - σ (law k t)) * le c t) hε.le (fun t ht => by
          rw [norm_mul]
          have := h1 _ (law_mem k ht)
          nlinarith [norm_le_le c t, norm_nonneg (f (law k t) - σ (law k t)), norm_nonneg (le c t)]) ψ
        rwa [hn b ψ hψ, mul_one] at h2
    · obtain ⟨σ, hσ, h1⟩ := step_approx hf hε
      refine ⟨fun t => σ (law k t), ?_, fun t ht => h1 _ (law_mem k ht)⟩
      clear h1
      induction hσ using Submodule.span_induction with
      | mem x hx => obtain ⟨s, rfl⟩ := hx; exact good_lower h k (isLowerSet_Iic s)
      | zero => exact good_step Step.zero_mem
      | add x y _ _ hx hy =>
        exact hx.add hy
      | smul s x _ hx => exact hx.smul s
  · obtain ⟨B, C, hB, hC, he⟩ := ordConnected_eq hA
    have hb : ∀ (D : Set ℝ) (t : ℝ), ‖D.indicator (1 : ℝ → ℂ) t‖ ≤ 1 := fun D t => by
      by_cases h1 : t ∈ D
      · rw [indicator_of_mem h1]; simp
      · rw [indicator_of_notMem h1]; simp
    refine ⟨fun c => ?_, bdd_F k zero_le_one fun t _ => hb A t, ?_⟩
    · refine ((rel_lower h hk hB c).add (rel_lower h hk hC c)).mono (Eventually.of_forall fun b ψ _ => ?_)
      have e : (fun t => A.indicator (1 : ℝ → ℂ) (law k t) * le c t) =
          (fun t => B.indicator (1 : ℝ → ℂ) (law k t) * le c t) - fun t => C.indicator (1 : ℝ → ℂ) (law k t) * le c t := by
        funext t; rw [he]; simp [sub_mul]
      change ‖G S d b k (A.indicator 1) _ - _‖ ≤ ‖G S d b k (B.indicator 1) _ - _‖ + ‖G S d b k (C.indicator 1) _ - _‖
      rw [e, he, G_sub, G_sub, sub_sub_sub_comm]
      exact norm_sub_le _ _
    · rw [he]
      exact (good_lower h k hB).sub (good_lower h k hC)

lemma allowed_cons {x : Fin 6 × (ℝ → ℂ)} {w : List (Fin 6 × (ℝ → ℂ))} (h : Allowed (x :: w)) : Allowed w := fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem factor_word (h : UniformOn S d V) (hB : ∀ k, Base V k) {w : List (Fin 6 × (ℝ → ℂ))} (hw : Allowed w) :
    Factor V (fun b => word (spins S d b) (bigM d b) w) (wordLaw w) := by
  induction w with
  | nil =>
    have h1 := factor_of_allowed h (hB 0) (f := fun _ => 1) (Or.inl continuous_const)
    have e : ∀ b, F S d b 0 (fun _ => 1) = 1 := fun b => (pairFun_const _ _ _ 1).trans (one_smul _ _)
    simp only [e] at h1
    exact h1
  | cons x w ih =>
    have h1 := factor_of_allowed h (hB x.1) (hw x List.mem_cons_self)
    have h2 := ih (allowed_cons hw)
    have e : ∀ b, word (spins S d b) (bigM d b) (x :: w) = F S d b x.1 x.2 * word (spins S d b) (bigM d b) w := fun b => by
      unfold word F; rw [List.map_cons, List.prod_cons]
    have e' : wordLaw (x :: w) = fun t => x.2 (law x.1 t) * wordLaw w t := by
      funext t; unfold wordLaw; rw [List.map_cons, List.prod_cons]
    simp only [e, e']
    exact ⟨h1.rel.mul h2.rel h1.bdd h1.good h2.good, h1.bdd.mul h2.bdd, h1.good.mul h2.good⟩

end ThreePairings.Word
