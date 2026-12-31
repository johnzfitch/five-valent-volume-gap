/-
"Square-root growth for four outer spins of bounded diameter", Section 7: the estimates (I), (II), (III) of
`DiamFaces.lean` give the input norm from the force and the moments, and the kernel is mapped onto the moments.
-/
import SquareRootGrowth.DiamOrder

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

/-- The estimates (I) for at most `N` moments, (II) and (III). -/
structure Faces (N D : ℕ) (Γ : ℝ) : Prop where
  corner : ∀ q ≤ N, FirstCorner q D Γ
  base : BaseBand D Γ
  tail : TailBound D Γ

/-- The label of the pair `(a₄, a₅)` is at most `N`. -/
def Adm (N : ℕ) (c : Spins) : Prop := ∃ q ≤ N, 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|

/-- All localized moments are at most `E`. -/
def MomB (c : Spins) (δ : ℝ) (w : ℕ → ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ q : ℕ, 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅| → ∀ j < q, |mom c δ w j| ≤ E

lemma et_nonneg {c : Spins} (hb : 0 < c.b) (w : ℕ → ℕ → ℝ) : 0 ≤ et c w := div_nonneg (Real.sqrt_nonneg _) hb.le

lemma win_b {D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) : 0 < c.b := by
  have h1 : 0 < kap c ^ 2 := pow_pos (kap_pos c) 2
  have h2 : 0 ≤ c.b := by unfold Spins.b; positivity
  rcases h2.lt_or_eq with h3 | h3
  · exact h3
  · have := h.lo; rw [← h3, mul_zero] at this; linarith

lemma corner_unif {D : ℕ} {Γ : ℝ} (N : ℕ) (h : ∀ q ≤ N, FirstCorner q D Γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ),
      InWin D Γ c → Adm N c → K₀ ≤ kap c → OnNds c w → et c w ≤ E → MomB c δ w E → CornerB c w δ (C * E) := by
  have one : ∀ q ≤ N, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ C K₀ : ℝ, 0 ≤ C ∧
      ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ), InWin D Γ c → 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅| → K₀ ≤ kap c →
        OnNds c w → et c w ≤ E → MomB c δ w E → CornerB c w δ (C * E) := by
    intro q hq
    obtain ⟨δ₀, h0, h1⟩ := h q hq
    refine ⟨δ₀, h0, fun δ hδ hδ' => ?_⟩
    obtain ⟨C, K₀, hC, h2⟩ := h1 δ hδ hδ'
    exact ⟨C, K₀, hC, fun c w E g1 g2 g3 g4 g5 g6 => h2 c w E g1 g2 g3 g4 g5 (g6 q g2)⟩
  clear h
  induction N with
  | zero =>
    obtain ⟨δ₀, h0, h1⟩ := one 0 le_rfl
    refine ⟨δ₀, h0, fun δ hδ hδ' => ?_⟩
    obtain ⟨C, K₀, hC, h2⟩ := h1 δ hδ hδ'
    refine ⟨C, K₀, hC, fun c w E g1 ⟨q, hq, g2⟩ => ?_⟩
    obtain rfl : q = 0 := by omega
    exact h2 c w E g1 g2
  | succ N ih =>
    obtain ⟨d1, p1, f1⟩ := ih fun q hq => one q (by omega)
    obtain ⟨d2, p2, f2⟩ := one (N + 1) le_rfl
    refine ⟨min d1 d2, lt_min p1 p2, fun δ hδ hδ' => ?_⟩
    obtain ⟨C1, K1, hC1, h1⟩ := f1 δ hδ (hδ'.trans (min_le_left _ _))
    obtain ⟨C2, K2, hC2, h2⟩ := f2 δ hδ (hδ'.trans (min_le_right _ _))
    refine ⟨max C1 C2, max K1 K2, hC1.trans (le_max_left _ _), fun c w E g1 ⟨q, hq, g2⟩ g3 g4 g5 g6 => ?_⟩
    have hE : 0 ≤ E := (et_nonneg (win_b g1) w).trans g5
    have mono : ∀ C, C ≤ max C1 C2 → CornerB c w δ (C * E) → CornerB c w δ (max C1 C2 * E) :=
      fun C hC hc i l hp hk => (hc i l hp hk).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hE) (by
          obtain ⟨u1, u2, -⟩ := (mem_nds g1.fit).1 hp
          have u1' : (1 : ℝ) ≤ i := by exact_mod_cast u1
          have u2' : (1 : ℝ) ≤ l := by exact_mod_cast u2
          have := kap_pos c
          exact Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _))
    by_cases hqN : q ≤ N
    · exact mono _ (le_max_left _ _) (h1 c w E g1 ⟨q, hqN, g2⟩ ((le_max_left _ _).trans g3) g4 g5 g6)
    · obtain rfl : q = N + 1 := by omega
      exact mono _ (le_max_right _ _) (h2 c w E g1 g2 ((le_max_right _ _).trans g3) g4 g5 g6)

lemma BandB.mono {c : Spins} {w : ℕ → ℕ → ℝ} {R E E' : ℝ} (h : BandB c w R E) (hE : E ≤ E') : BandB c w R E' :=
  fun i l hi => (h i l hi).trans (mul_le_mul_of_nonneg_right hE
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg i) (kap_pos c).le) _))

lemma CornerB.mono {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} {δ E E' : ℝ} (hδ : 0 < δ) (h : CornerB c w δ E)
    (hE : E ≤ E') : CornerB c w δ E' := fun i l hp hk => (h i l hp hk).trans (mul_le_mul_of_nonneg_right hE (by
  obtain ⟨u1, u2, -⟩ := (mem_nds hc).1 hp
  have u1' : (1 : ℝ) ≤ i := by exact_mod_cast u1
  have u2' : (1 : ℝ) ≤ l := by exact_mod_cast u2
  have := kap_pos c
  exact Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _))

/-- What (I), (II), (III) give together, at one scale `δ` of the moments. -/
def Core (N D : ℕ) (Γ δ : ℝ) : Prop :=
  (∀ R : ℝ, ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ), InWin D Γ c → Adm N c → K₀ ≤ kap c →
    OnNds c w → et c w ≤ E → MomB c δ w E → BandB c w R (C * E)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ R K₀ : ℝ, 0 ≤ R ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ), InWin D Γ c → Adm N c → K₀ ≤ kap c →
    OnNds c w → et c w ≤ E → MomB c δ w E → tailM c w R ≤ ε * E ^ 2

lemma tailM_anti {c : Spins} {w : ℕ → ℕ → ℝ} {R R' : ℝ} (h : R ≤ R') : tailM c w R' ≤ tailM c w R := by
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨h1, (mul_le_mul_of_nonneg_right h (kap_pos c).le).trans_lt h2⟩

theorem core_of_faces {N D : ℕ} {Γ : ℝ} (h : Faces N D Γ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ Core N D Γ δ := by
  obtain ⟨hc, hb, ht⟩ := h
  obtain ⟨δ₀, h0, h1⟩ := corner_unif N hc
  have hδ : 0 < min δ₀ (1 / 2) := lt_min h0 (by norm_num)
  refine ⟨min δ₀ (1 / 2), hδ, min_le_right _ _, ?_⟩
  generalize hd : min δ₀ (1 / 2) = δ at *
  obtain ⟨C1, K1, hC1, f1⟩ := h1 δ hδ (hd ▸ min_le_left _ _)
  have band : ∀ R : ℝ, ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ), InWin D Γ c → Adm N c →
      K₀ ≤ kap c → OnNds c w → et c w ≤ E → MomB c δ w E → BandB c w R (C * E) := by
    intro R
    obtain ⟨C2, K2, hC2, f2⟩ := hb δ hδ R
    refine ⟨C2 * (C1 + 1), max K1 K2, by positivity, fun c w E g1 g2 g3 g4 g5 g6 => ?_⟩
    have hE : 0 ≤ E := (et_nonneg (win_b g1) w).trans g5
    have hcor := (f1 c w E g1 g2 ((le_max_left _ _).trans g3) g4 g5 g6).mono g1.fit hδ
      (show C1 * E ≤ (C1 + 1) * E by linarith)
    rw [mul_assoc]
    exact f2 c w _ g1 ((le_max_right _ _).trans g3) g4 (g5.trans (by nlinarith)) hcor
  refine ⟨band, fun ε hε => ?_⟩
  obtain ⟨R₀, f3⟩ := ht δ ε hδ hε
  obtain ⟨C2, K2, hC2, f2⟩ := band R₀
  obtain ⟨R₁, K3, f4⟩ := f3 (C1 + C2)
  refine ⟨max R₁ 0, max K1 (max K2 K3), le_max_right _ _, fun c w E g1 g2 g3 g4 g5 g6 => ?_⟩
  have hE : 0 ≤ E := (et_nonneg (win_b g1) w).trans g5
  have k1 := (le_max_left _ _).trans g3
  have k2 := (le_max_left K2 K3).trans ((le_max_right _ _).trans g3)
  have k3 := (le_max_right K2 K3).trans ((le_max_right _ _).trans g3)
  refine (tailM_anti (le_max_left _ _)).trans (f4 c w E g1 k3 g4 g5 ?_ ?_)
  · exact (f1 c w E g1 g2 k1 g4 g5 g6).mono g1.fit hδ (mul_le_mul_of_nonneg_right (by linarith) hE)
  · exact (f2 c w E g1 g2 k2 g4 g5 g6).mono (mul_le_mul_of_nonneg_right (by linarith) hE)

lemma mass_split (c : Spins) (w : ℕ → ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    massD c w ≤ bandM c w ⌊R * kap c⌋₊ + tailM c w R := by
  unfold massD bandM tailM
  rw [← sum_filter_add_sum_filter_not (nds c) (fun p => p.1 ≤ ⌊R * kap c⌋₊)]
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
    div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le)
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨h1, (Nat.floor_lt (mul_nonneg hR (kap_pos c).le)).1 (not_le.1 h2)⟩

lemma floor_I {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) : (⌊R * κ⌋₊ : ℝ) ≤ (R + 1) * κ :=
  (Nat.floor_le (by positivity)).trans (by nlinarith)

/-- **The input norm** from the force and the moments. -/
theorem mass_core {N D : ℕ} {Γ δ : ℝ} (h : Core N D Γ δ) : ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (E : ℝ),
    InWin D Γ c → Adm N c → K₀ ≤ kap c → OnNds c w → et c w ≤ E → MomB c δ w E → massD c w ≤ C * E ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨R, K1, hR, f1⟩ := h2 1 one_pos
  obtain ⟨C, K2, hC, f2⟩ := h1 (R + 1)
  refine ⟨16 * (R + 1) ^ 3 * C ^ 2 + 1, max K1 K2, by positivity, fun c w E g1 g2 g3 g4 g5 g6 => ?_⟩
  have hE : 0 ≤ E := (et_nonneg (win_b g1) w).trans g5
  have t := f1 c w E g1 g2 ((le_max_left _ _).trans g3) g4 g5 g6
  have b := bandM_of_band g1.fit hR (floor_I hR (kap_pos c)) (f2 c w E g1 g2 ((le_max_right _ _).trans g3) g4 g5 g6)
    (mul_nonneg hC hE)
  calc massD c w ≤ _ := mass_split c w hR
    _ ≤ 16 * (R + 1) ^ 3 * (C * E) ^ 2 + 1 * E ^ 2 := add_le_add b t
    _ = _ := by ring

/-! ### The kernel -/

lemma czZ_lin (c : Spins) (v w : ℕ → ℕ → ℝ) (x : ℝ) (i l : ℕ) :
    czZ c (v + x • w) i l = czZ c v i l + x * czZ c w i l := by
  unfold czZ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma mom_lin (c : Spins) (δ : ℝ) (v w : ℕ → ℕ → ℝ) (x : ℝ) (j : ℕ) :
    mom c δ (v + x • w) j = mom c δ v j + x * mom c δ w j := by
  unfold mom
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma forceD_zero_iff (c : Spins) (w : ℕ → ℕ → ℝ) : forceD c w = 0 ↔ ∀ p ∈ cls c, czZ c w p.1 p.2 = 0 := by
  unfold forceD
  rw [sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)]
  refine forall₂_congr fun p _ => ?_
  rw [mul_eq_zero, or_iff_right (Do_pos _ _ _).ne', sq_eq_zero_iff]

lemma czZ_zero (c : Spins) (i l : ℕ) : czZ c 0 i l = 0 := by unfold czZ; simp
lemma mom_zero (c : Spins) (δ : ℝ) (j : ℕ) : mom c δ 0 j = 0 := by unfold mom; simp

/-- The kernel of `Z` on the grid. -/
def ker (c : Spins) : Submodule ℝ (ℕ → ℕ → ℝ) where
  carrier := {v | OnNds c v ∧ ∀ p ∈ cls c, czZ c v p.1 p.2 = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => czZ_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i l h => by simp only [Pi.add_apply, h1 i l h, h3 i l h, add_zero], fun p hp => ?_⟩
    have := czZ_lin c v w 1 p.1 p.2
    rw [one_smul] at this
    rw [this, h2 p hp, h4 p hp]; ring
  smul_mem' := by
    rintro x v ⟨h1, h2⟩
    refine ⟨fun i l h => by simp only [Pi.smul_apply, h1 i l h, smul_zero], fun p hp => ?_⟩
    have := czZ_lin c 0 v x p.1 p.2
    rw [zero_add] at this
    rw [this, h2 p hp, czZ_zero]; ring

/-- The moments on the kernel. -/
noncomputable def momL (c : Spins) (δ : ℝ) (q : ℕ) : ker c →ₗ[ℝ] (Fin q → ℝ) where
  toFun v j := mom c δ v j
  map_add' v w := by
    ext j; have := mom_lin c δ v w 1 j
    rw [one_smul, one_mul] at this; exact this
  map_smul' x v := by
    ext j; have := mom_lin c δ 0 v x j
    rw [zero_add, mom_zero, zero_add] at this; exact this

/-- The values on the first row. -/
def rowL (c : Spins) (q : ℕ) : ker c →ₗ[ℝ] (Fin q → ℝ) where
  toFun v j := (v : ℕ → ℕ → ℝ) (j + 1) (q - j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma zero_of_mass {c : Spins} {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (h : massD c w ≤ 0) : w = 0 := by
  have h0 : ∀ p ∈ nds c, 0 ≤ w p.1 p.2 ^ 2 / Ds c.S p.1 p.2 := fun p _ => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le
  have h1 := (sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h (sum_nonneg h0))
  funext i l
  by_cases hp : (i, l) ∈ nds c
  · have := h1 _ hp
    rwa [div_eq_zero_iff, or_iff_left (Ds_pos _ _ _).ne', sq_eq_zero_iff] at this
  · exact hw i l hp

/-- If the kernel has a free first row and is determined by its moments, then it takes all values of the moments. -/
theorem mom_surj {c : Spins} {δ : ℝ} {q : ℕ} (hc : Fit c) (hp : (swp c).Pairing) (hq : 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|)
    (hrow : ∀ j < q, (j + 1, q - j) ∈ nds c) (hinj : ∀ v ∈ ker c, (∀ j < q, mom c δ v j = 0) → v = 0) (y : Fin q → ℝ) :
    ∃ v ∈ ker c, ∀ j : Fin q, mom c δ v j = y j := by
  have h1 : Function.Injective (momL c δ q) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (hinj v v.2 fun j hj => congrFun hv ⟨j, hj⟩)
  have : FiniteDimensional ℝ (ker c) := FiniteDimensional.of_injective _ h1
  have hn : c.n = q := by
    have : (2 : ℝ) * q = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast hq
    unfold Spins.n; linarith
  have h2 : Function.Surjective (rowL c q) := by
    intro φ
    obtain ⟨v, g1, g2, g3⟩ := kernel_free hc hp fun i => if h : i - 1 < q then φ ⟨i - 1, h⟩ else 0
    refine ⟨⟨v, g1, (forceD_zero_iff c v).1 g2⟩, funext fun j => ?_⟩
    change v (j + 1) (q - j) = φ j
    rw [g3 _ _ (hrow j j.2) (by rw [hn]; push_cast [Nat.cast_sub j.2.le]; ring)]
    simp
  have h3 := LinearMap.finrank_le_finrank_of_injective h1
  have h4 := (rowL c q).finrank_le_finrank_of_surjective h2
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm h3 h4)).1 h1 y
  exact ⟨v, v.2, fun j => congrFun hv j⟩

end SquareRootGrowth.Diam
