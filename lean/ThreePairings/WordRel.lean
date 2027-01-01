/-
"The Three Pairings on One State", the last proof of Section 4: the relation `Rel A w` (the operator `A` acts on every state `g(X₂₃) ψ` as the
multiplication by `w(X₂₃)`), and the reduction of the theorem to the indicators of half lines of each observable (`Base`).
-/
import ThreePairings.WordStep

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The class contains a function that agrees with one of its members except at one point. -/
lemma Good.point (h : UniformOn S d V) {g g' : ℝ → ℂ} (hg' : Good V g') (hm : Measurable g) {C c : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 2, ‖g t‖ ≤ C)
    (hc : ∀ t ∈ Icc (0 : ℝ) 2, t ≠ c → g t = g' t) : Good V g := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_two⟩)
  obtain ⟨C', hC0', hC'⟩ := hg'.bdd
  refine ⟨⟨C, hC0, hC⟩, hm, fun ε hε => ?_⟩
  obtain ⟨σ, hσ, h1, h2⟩ := hg'.app (ε / 2) (half_pos hε)
  refine ⟨σ, hσ, ?_, ?_⟩
  · have h3 := small_point h (k := 0) (by simp) (f := g - g') (C := C + C') (c := c) (by positivity)
      (fun t ht => (norm_sub_le _ _).trans (add_le_add (hC t ht) (hC' t ht))) (fun t ht hne => by rw [Pi.sub_apply, hc t ht hne, sub_self])
    filter_upwards [h1, h3 _ (half_pos hε)] with b h4 h5 ψ hψ
    rw [← sub_add_sub_cancel g g' σ, G_add]
    exact (norm_add_le _ _).trans (by linarith [h4 ψ hψ, h5 ψ hψ])
  · have : ∫ t in (0 : ℝ)..1, ‖g t - σ t‖ = ∫ t in (0 : ℝ)..1, ‖g' t - σ t‖ := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff]
      filter_upwards [this] with t ht htI
      rw [uIoc_of_le zero_le_one] at htI
      rw [hc t ⟨htI.1.le, htI.2.trans one_le_two⟩ ht]
    rw [this]; linarith

lemma good_ordConnected (h : UniformOn S d V) {A : Set ℝ} (hA : A.OrdConnected) : Good V (A.indicator 1) := by
  have key : ∀ B : Set ℝ, IsLowerSet B → Good V (B.indicator 1) := fun B hB => by
    obtain ⟨c, hc⟩ := lower_eq hB
    refine (good_step (le_mem c)).point h (measurable_one.indicator hB.ordConnected.measurableSet) (C := 1) (fun t _ => ?_)
      fun t ht => hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases h1 : t ∈ B
    · rw [indicator_of_mem h1]; simp
    · rw [indicator_of_notMem h1]; simp
  obtain ⟨B, C, hB, hC, he⟩ := ordConnected_eq hA
  -- a product of the first with the complement of the second
  have h1 : A.indicator (1 : ℝ → ℂ) = fun t => B.indicator 1 t * (Cᶜ).indicator (1 : ℝ → ℂ) t := by
    funext t
    have h2 := congrFun he t
    rw [Pi.sub_apply] at h2
    by_cases h3 : t ∈ B <;> by_cases h4 : t ∈ C
    · rw [h2, indicator_of_mem h3, indicator_of_mem h4, indicator_of_notMem (show t ∉ Cᶜ from fun h => h h4)]; simp
    · rw [h2, indicator_of_mem h3, indicator_of_notMem h4, indicator_of_mem h4]; simp
    · rw [indicator_of_notMem h3, indicator_of_mem h4] at h2
      by_cases h5 : t ∈ A
      · rw [indicator_of_mem h5] at h2; norm_num [Pi.one_apply] at h2
      · rw [indicator_of_notMem h5] at h2; norm_num [Pi.one_apply] at h2
    · rw [h2, indicator_of_notMem h3, indicator_of_notMem h4]; simp
  have h6 : Good V ((Cᶜ).indicator (1 : ℝ → ℂ)) := by
    obtain ⟨c, hc⟩ := lower_eq hC
    refine (good_step (Step.sub_mem (le_mem 2) (le_mem c))).point h (measurable_one.indicator hC.ordConnected.measurableSet.compl) (C := 1) (c := c)
      (fun t _ => ?_) fun t ht hne => ?_
    · by_cases h1 : t ∈ Cᶜ
      · rw [indicator_of_mem h1]; simp
      · rw [indicator_of_notMem h1]; simp
    · rw [Pi.sub_apply, ← hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hne, le_of_le ht.2, indicator_compl]
      rfl
  rw [h1]
  exact (key B hB).mul h6

/-- `A` acts on the states `1_{X ≤ c} ψ` as the multiplication by `w(X)`. -/
def Rel (V : (b : ℕ) → Set (Sp (spins S d b))) (A : (b : ℕ) → Op (spins S d b)) (w : ℝ → ℂ) : Prop :=
  ∀ c, Small V fun b ψ => ‖toEuclideanLin (A b) (G S d b 0 (le c) ψ) - G S d b 0 (fun t => w t * le c t) ψ‖

/-- A bounded family of operators. -/
def Bdd (A : (b : ℕ) → Op (spins S d b)) : Prop := ∃ C ≥ 0, ∀ᶠ b in atTop, ∀ v, ‖toEuclideanLin (A b) v‖ ≤ C * ‖v‖

lemma bdd_F (k : Fin 6) {f : ℝ → ℂ} {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ t ∈ Icc (0 : ℝ) 2, ‖f t‖ ≤ C) : Bdd fun b => F S d b k f :=
  ⟨C, h0, by filter_upwards [fine_ev S d] with b hb v using hb.le_const h0 hC v⟩

lemma Bdd.mul {A B : (b : ℕ) → Op (spins S d b)} (hA : Bdd A) (hB : Bdd B) : Bdd fun b => A b * B b := by
  obtain ⟨C, h0, h1⟩ := hA
  obtain ⟨C', h0', h2⟩ := hB
  refine ⟨C * C', by positivity, ?_⟩
  filter_upwards [h1, h2] with b h3 h4 v
  rw [act_mul, mul_assoc]
  exact (h3 _).trans (mul_le_mul_of_nonneg_left (h4 v) h0)

/-- The relation holds on all states `g(X) ψ` with `g` in the class. -/
theorem Rel.good {A : (b : ℕ) → Op (spins S d b)} {w : ℝ → ℂ} (h : Rel V A w) (hA : Bdd A) {D : ℝ} (hw : ∀ t ∈ Icc (0 : ℝ) 2, ‖w t‖ ≤ D)
    {g : ℝ → ℂ} (hg : Good V g) : Small V fun b ψ => ‖toEuclideanLin (A b) (G S d b 0 g ψ) - G S d b 0 (fun t => w t * g t) ψ‖ := by
  have hstep : ∀ σ ∈ Step, Small V fun b ψ => ‖toEuclideanLin (A b) (G S d b 0 σ ψ) - G S d b 0 (fun t => w t * σ t) ψ‖ := by
    intro σ hσ
    induction hσ using Submodule.span_induction with
    | mem x hx => obtain ⟨c, rfl⟩ := hx; exact h c
    | zero =>
      refine small_zero.mono (Eventually.of_forall fun b ψ _ => le_of_eq ?_)
      have e : ∀ v : Sp (spins S d b), G S d b 0 0 v = 0 := fun v => by
        have := G_smul (S := S) (d := d) b 0 0 0 v
        rwa [zero_smul, zero_smul] at this
      have e' : (fun t => w t * (0 : ℝ → ℂ) t) = 0 := by funext t; simp
      rw [e', e, map_zero, sub_zero, norm_zero]
    | add x y _ _ hx hy =>
      refine (hx.add hy).mono (Eventually.of_forall fun b ψ _ => ?_)
      have e' : (fun t => w t * (x + y) t) = (fun t => w t * x t) + fun t => w t * y t := by funext t; simp [mul_add]
      rw [e', G_add, G_add, map_add, add_sub_add_comm]
      exact norm_add_le _ _
    | smul c x _ hx =>
      refine (hx.const_mul (norm_nonneg c)).mono (Eventually.of_forall fun b ψ _ => ?_)
      have e' : (fun t => w t * (c • x) t) = c • fun t => w t * x t := by funext t; simp [mul_left_comm]
      rw [e', G_smul, G_smul, map_smul, ← smul_sub, norm_smul]
  obtain ⟨C, hC0, hC⟩ := hA
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hw 0 ⟨le_rfl, zero_le_two⟩)
  refine Small.approx fun ε hε => ?_
  obtain ⟨σ, hσ, h1, -⟩ := hg.app (ε / (C + D + 1)) (by positivity)
  refine ⟨_, hstep σ hσ, ?_⟩
  filter_upwards [h1, hC, fine_ev S d] with b h2 h3 h4 ψ hψ
  have e1 : G S d b 0 g ψ = G S d b 0 (g - σ) ψ + G S d b 0 σ ψ := by rw [← G_add, sub_add_cancel]
  have e2 : G S d b 0 (fun t => w t * g t) ψ = G S d b 0 w (G S d b 0 (g - σ) ψ) + G S d b 0 (fun t => w t * σ t) ψ := by
    rw [G_mul, ← G_add]; congr 2; funext t; simp [mul_sub]
  rw [e1, e2, map_add, add_sub_add_comm]
  have h5 := h3 (G S d b 0 (g - σ) ψ)
  have h6 := h4.le_const (k := 0) hD0 hw (G S d b 0 (g - σ) ψ)
  have h7 : (C + D) * ‖G S d b 0 (g - σ) ψ‖ ≤ ε := by
    calc _ ≤ (C + D + 1) * (ε / (C + D + 1)) := mul_le_mul (by linarith) (h2 ψ hψ) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  have h8 := norm_sub_le (toEuclideanLin (A b) (G S d b 0 (g - σ) ψ)) (G S d b 0 w (G S d b 0 (g - σ) ψ))
  refine (norm_add_le _ _).trans ?_
  linarith

lemma Rel.mul {A B : (b : ℕ) → Op (spins S d b)} {w w' : ℝ → ℂ} (h : Rel V A w) (h' : Rel V B w') (hA : Bdd A) (hw : Good V w) (hw' : Good V w') :
    Rel V (fun b => A b * B b) fun t => w t * w' t := by
  intro c
  obtain ⟨D, -, hD⟩ := hw.bdd
  have h1 := h.good hA hD (hw'.mul (good_step (le_mem c)))
  obtain ⟨C, hC0, hC⟩ := hA
  refine (((h' c).const_mul hC0).add h1).mono ?_
  filter_upwards [hC] with b hb ψ hψ
  rw [act_mul]
  have e : (fun t => w t * w' t * le c t) = fun t => w t * (w' t * le c t) := by funext t; ring
  rw [e]
  have h2 := hb (toEuclideanLin (B b) (G S d b 0 (le c) ψ) - G S d b 0 (fun t => w' t * le c t) ψ)
  rw [map_sub] at h2
  refine le_trans ?_ (add_le_add_left h2 _)
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- A uniform limit of relations is a relation. -/
lemma Rel.limit {A : (b : ℕ) → Op (spins S d b)} {w : ℝ → ℂ}
    (h : ∀ c, ∀ ε > 0, ∃ A' w', Rel V A' w' ∧ (∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖toEuclideanLin (A b - A' b) (G S d b 0 (le c) ψ)‖ ≤ ε) ∧
      ∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (fun t => (w t - w' t) * le c t) ψ‖ ≤ ε) : Rel V A w := by
  intro c
  refine Small.approx fun ε hε => ?_
  obtain ⟨A', w', h1, h2, h3⟩ := h c (ε / 2) (half_pos hε)
  refine ⟨_, h1 c, ?_⟩
  filter_upwards [h2, h3] with b h4 h5 ψ hψ
  have e : G S d b 0 (fun t => (w t - w' t) * le c t) ψ = G S d b 0 (fun t => w t * le c t) ψ - G S d b 0 (fun t => w' t * le c t) ψ := by
    rw [← G_sub]; congr 2; funext t; simp [sub_mul]
  have h6 := h4 ψ hψ
  have h7 := h5 ψ hψ
  rw [act_sub] at h6
  rw [e] at h7
  set x := toEuclideanLin (A b) (G S d b 0 (le c) ψ)
  set x' := toEuclideanLin (A' b) (G S d b 0 (le c) ψ)
  set y := G S d b 0 (fun t => w t * le c t) ψ
  set y' := G S d b 0 (fun t => w' t * le c t) ψ
  have : x - y = (x - x') + (x' - y') - (y - y') := by abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_add_le (x - x') (x' - y')]

end ThreePairings.Word
