/-
A chain of column diagonals: each pair of neighbours shares one row diagonal. The estimate of the block by the stages of
Theorem F.2, for sequences on `ℤ` with step `2` and finite support, and for the grid of every common spin.
-/
import VolumeGap.EqualWeightsBlock
import VolumeGap.EqualWeightsLattice

namespace VolumeGap

open Finset Matrix

/-- The square of the coupling is at most `ρ` times the square of the own rows plus the diagonal `Λ`. -/
theorem coupling_sum {C : ℤ → Prop} {q p n₁ n₂ a Λ : ℤ → ℝ} {ρ : ℝ} {K : ℤ} (ha : InWin K a)
    (hC : ∀ B, ¬C B → a B = 0) (hcross : ∀ B, C B → C (B + 2) → n₁ (B + 2) * n₂ (B + 2) = ρ * (q B * p B))
    (hdiag : ∀ B, C B → n₁ (B + 2) ^ 2 + n₂ B ^ 2 ≤ ρ * (q B ^ 2 + p (B - 2) ^ 2) + Λ B) :
    ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 ≤
      ρ * ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 + ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
  have win : InWin K a := ha
  have s1 : ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 =
      ∑ B ∈ Icc (-K) K, (n₁ (B + 2) ^ 2 + n₂ B ^ 2) * a B ^ 2 +
        ∑ B ∈ Icc (-K) K, 2 * (n₁ (B + 2) * n₂ (B + 2)) * (a B * a (B + 2)) := by
    have t1 : ∀ f : ℤ → ℝ, InWin K (fun B => f (B + 2)) → (∀ B, a B = 0 → f (B + 2) = 0) →
        ∑ B ∈ Icc (-K) K, f B = ∑ B ∈ Icc (-K) K, f (B + 2) := by
      intro f h1 h2
      have h3 : ∑ B ∈ Icc (-K) K, f B = ∑ B ∈ Icc (-K - 2) (K - 2), f (B + 2) := by
        have e : Icc (-K) K = (Icc (-K - 2) (K - 2)).map (addRightEmbedding (2 : ℤ)) := by
          rw [Finset.map_add_right_Icc]; congr 1 <;> ring
        rw [e, Finset.sum_map]; rfl
      rw [h3]
      have h4 : ∑ B ∈ Icc (-K) (K - 2), f (B + 2) = ∑ B ∈ Icc (-K - 2) (K - 2), f (B + 2) :=
        sum_subset (Icc_subset_Icc (by omega) le_rfl) fun B h5 h6 => by
          by_contra h; have := h1 B h; exact h6 (mem_Icc.2 ⟨by omega, (mem_Icc.1 h5).2⟩)
      have h5 : ∑ B ∈ Icc (-K) (K - 2), f (B + 2) = ∑ B ∈ Icc (-K) K, f (B + 2) :=
        sum_subset (Icc_subset_Icc le_rfl (by omega)) fun B h5 h6 => by
          by_contra h; have := h1 B h; exact h6 (mem_Icc.2 ⟨(mem_Icc.1 h5).1, this.2⟩)
      rw [← h4, h5]
    have a1 := t1 (fun B => n₁ B ^ 2 * a (B - 2) ^ 2)
      (win.mono fun B h => by simp [h]) (fun B h => by simp [h])
    have a2 := t1 (fun B => 2 * (n₁ B * n₂ B) * (a (B - 2) * a B))
      (win.mono fun B h => by simp [h]) (fun B h => by simp [h])
    simp only [add_sub_cancel_right] at a1 a2
    rw [← a2]
    simp only [add_mul, sum_add_distrib]
    rw [← a1, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun B _ => by ring
  have s2 : ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 =
      ∑ B ∈ Icc (-K) K, (q B ^ 2 + p (B - 2) ^ 2) * a B ^ 2 +
        ∑ B ∈ Icc (-K) K, 2 * (q B * p B) * (a B * a (B + 2)) := by
    have a1 := sum_shift (K := K) (f := fun B => p (B - 2) ^ 2 * a B ^ 2) (win.mono fun B h => by simp [h])
    simp only [add_sub_cancel_right] at a1
    simp only [add_mul, sum_add_distrib]
    rw [← a1, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun B _ => by ring
  rw [s1, s2, mul_add, mul_sum, mul_sum]
  have s3 : ∑ B ∈ Icc (-K) K, 2 * (n₁ (B + 2) * n₂ (B + 2)) * (a B * a (B + 2)) =
      ∑ B ∈ Icc (-K) K, ρ * (2 * (q B * p B) * (a B * a (B + 2))) := sum_congr rfl fun B _ => by
    by_cases h1 : C B
    · by_cases h2 : C (B + 2)
      · rw [hcross B h1 h2]; ring
      · rw [hC _ h2]; ring
    · rw [hC _ h1]; ring
  have s4 : ∑ B ∈ Icc (-K) K, (n₁ (B + 2) ^ 2 + n₂ B ^ 2) * a B ^ 2 ≤
      ∑ B ∈ Icc (-K) K, ρ * ((q B ^ 2 + p (B - 2) ^ 2) * a B ^ 2) + ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases h1 : C B
    · have := mul_le_mul_of_nonneg_right (hdiag B h1) (sq_nonneg (a B))
      linarith
    · rw [hC _ h1]; norm_num
  rw [s3]; linarith

/-- One stage of a chain of diagonals. -/
theorem stage_sum {C : ℤ → Prop} {q p n₁ n₂ u w a Λ : ℤ → ℝ} {ρ α β lam : ℝ} {K : ℤ} (H : ChainWeights C q p u w)
    (ha : InWin K a) (hC : ∀ B, ¬C B → a B = 0) (hβ : 0 ≤ β) (hρ : 0 ≤ α - β * ρ)
    (hcross : ∀ B, C B → C (B + 2) → n₁ (B + 2) * n₂ (B + 2) = ρ * (q B * p B))
    (hdiag : ∀ B, C B → n₁ (B + 2) ^ 2 + n₂ B ^ 2 ≤ ρ * (q B ^ 2 + p (B - 2) ^ 2) + Λ B)
    (hV : ∀ B, C B → lam ≤ (α - β * ρ) * (u B - w B) - β * Λ B) :
    lam * ∑ B ∈ Icc (-K) K, a B ^ 2 ≤ α * ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 -
      β * ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 := by
  have e1 := mul_le_mul_of_nonneg_left (chain_bound H ha hC) hρ
  have e2 := mul_le_mul_of_nonneg_left (coupling_sum ha hC hcross hdiag) hβ
  have e3 : lam * ∑ B ∈ Icc (-K) K, a B ^ 2 ≤ (α - β * ρ) * ∑ B ∈ Icc (-K) K, (u B - w B) * a B ^ 2 -
      β * ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases h1 : C B
    · have := mul_le_mul_of_nonneg_right (hV B h1) (sq_nonneg (a B))
      linarith
    · rw [hC _ h1]; norm_num
  linarith

/-- The parts of the rows: `x` from the diagonal that owns them, `y` from the one before. -/
lemma split_sq {β x y : ℝ} (hβ : 0 < β) : β / (1 + β) * x ^ 2 - β * y ^ 2 ≤ (x + y) ^ 2 := by
  have h : (x + y) ^ 2 - (β / (1 + β) * x ^ 2 - β * y ^ 2) = (x / (1 + β) + y) ^ 2 * (1 + β) := by field_simp; ring
  have : 0 ≤ (x / (1 + β) + y) ^ 2 * (1 + β) := by positivity
  linarith

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma diag_sum_ite {A : Finset (ℤ × ℤ)} {K δ : ℤ} {F : ℤ × ℤ → ℝ} (hK : ∀ p ∈ A, -K ≤ p.1 ∧ p.1 ≤ K)
    (h0 : ∀ p, p ∉ A → F p = 0) :
    ∑ B ∈ Icc (-K) K, F (B, B + δ) = ∑ p ∈ A, if p.2 = p.1 + δ then F p else 0 := by
  rw [← diag_sum_le hK h0, sum_filter]

/-- A sum over some diagonals `c - b = r k` of the grid. -/
lemma diags_sum_le {A : Finset (ℤ × ℤ)} {K : ℤ} {n : ℕ} {r : ℕ → ℤ} (hr : ∀ i j, r i = r j → i = j) {F : ℤ × ℤ → ℝ}
    (hK : ∀ p ∈ A, -K ≤ p.1 ∧ p.1 ≤ K) (h0 : ∀ p, p ∉ A → F p = 0) (hF : ∀ p, 0 ≤ F p) :
    ∑ k ∈ range n, ∑ B ∈ Icc (-K) K, F (B, B + r k) ≤ ∑ p ∈ A, F p := by
  simp only [diag_sum_ite hK h0]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  by_cases h : ∃ k ∈ range n, p.2 = p.1 + r k
  · obtain ⟨k, hk, hp⟩ := h
    rw [sum_eq_single_of_mem k hk fun j _ hj => ite_eq_right fun h' => hj (hr _ _ (by omega)), ite_eq_left hp]
  · push Not at h
    rw [sum_eq_zero fun k hk => ite_eq_right (h k hk)]
    exact hF p

lemma diags_sum_eq {A : Finset (ℤ × ℤ)} {K : ℤ} {n : ℕ} {r : ℕ → ℤ} (hr : ∀ i j, r i = r j → i = j) {F : ℤ × ℤ → ℝ}
    (hK : ∀ p ∈ A, -K ≤ p.1 ∧ p.1 ≤ K) (h0 : ∀ p, p ∉ A → F p = 0)
    (hF : ∀ p ∈ A, F p ≠ 0 → ∃ k ∈ range n, p.2 = p.1 + r k) :
    ∑ p ∈ A, F p = ∑ k ∈ range n, ∑ B ∈ Icc (-K) K, F (B, B + r k) := by
  simp only [diag_sum_ite hK h0]
  rw [sum_comm]
  refine sum_congr rfl fun p hpA => ?_
  by_cases h : F p = 0
  · rw [h]; simp
  · obtain ⟨k, hk, hp⟩ := hF p hpA h
    rw [sum_eq_single_of_mem k hk fun j _ hj => ite_eq_right fun h' => hj (hr _ _ (by omega)), ite_eq_left hp]

/-- The column at `B` of the stage `k`: the site `(B, B + S - 2 - 4 k)`. -/
def StCol (S a₂ a₃ a₄ a₅ k : ℕ) (B : ℤ) : Prop := (B, B + ((S : ℤ) - 2 - 4 * k)) ∈ gridSite S a₂ a₃ a₄ a₅

set_option maxHeartbeats 800000 in
/-- **The gap from the stages.** The stage `k < n` has the columns `c - b = S - 2 - 4 k` and owns the rows
`c - b = S - 4 k`; the coupling to the rows `S - 4 (k + 1)` costs `β k`. -/
theorem gap_of_stages {n : ℕ} (hn : 2 * S < 4 * n + 2) {g : ℝ} (hg : 0 ≤ g) (β : ℕ → ℝ)
    (hβ : ∀ k, k + 1 < n → 0 < β k) (hβn : ∀ k, k + 1 = n → β k = 0)
    (h : ∀ k < n, ∀ (K : ℤ) (a : ℤ → ℝ), InWin K a → (∀ B, ¬StCol S a₂ a₃ a₄ a₅ k B → a B = 0) →
      g ^ 2 * ∑ B ∈ Icc (-K) K, a B ^ 2 ≤
        (if k = 0 then 1 else β (k - 1) / (1 + β (k - 1))) * ∑ B ∈ Icc (-K) K,
          (2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k)) * a B +
            2 * gridX S a₂ a₃ (B + 2, B + ((S : ℤ) - 4 * k)) * a (B + 2)) ^ 2 -
        β k * ∑ B ∈ Icc (-K) K, (2 * gridX S a₂ a₃ (B, B + ((S : ℤ) - 4 * k - 4)) * a (B - 2) +
          2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k - 2)) * a B) ^ 2) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  refine gap_of_class gridMatrix_isHermitian (col := fun p => tailColour S p) gridMatrix_tailColour ?_ hg
  intro y hy
  set v : ℤ × ℤ → ℝ := fun q => if h : q ∈ gridSite S a₂ a₃ a₄ a₅ then y ⟨q, h⟩ else 0 with hv
  have hv0 : ∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → v p = 0 := fun p hp => by simp [hv, hp]
  have hvy : ∀ p : gridSite S a₂ a₃ a₄ a₅, y p = v p := fun p => by simp [hv]
  have hvc : ∀ p : ℤ × ℤ, (p.1 - p.2 + S - 2) % 4 ≠ 0 → v p = 0 := fun p hp => by
    by_cases h1 : p ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [← hvy ⟨p, h1⟩]; exact hy _ (by simp [tailColour, hp])
    · exact hv0 p h1
  set K : ℤ := a₂ + a₃ + 10 with hK
  have hKs : ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, 0 ≤ p.1 ∧ p.1 ≤ K - 10 := fun p hp => by
    have := mem_gridSite.1 hp; omega
  have hKs' : ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, -K ≤ p.1 ∧ p.1 ≤ K := fun p hp => by
    have := hKs p hp; omega
  set a : ℕ → ℤ → ℝ := fun k B => v (B, B + ((S : ℤ) - 2 - 4 * k)) with ha
  have ha0 : ∀ k B, a k B ≠ 0 → StCol S a₂ a₃ a₄ a₅ k B := fun k B hB => by
    by_contra h1; exact hB (hv0 _ h1)
  have key := fun k hk => h k hk K (a k)
    (fun B hB => by have := hKs _ (ha0 k B hB); dsimp only at this; omega) (fun B hB => by_contra fun h1 => hB (ha0 k B h1))
  -- the norm of the vector
  have n1 : ∑ p, y p ^ 2 = ∑ k ∈ range n, ∑ B ∈ Icc (-K) K, a k B ^ 2 := by
    have e1 : ∑ p, y p ^ 2 = ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, v p ^ 2 := by
      rw [← Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) (fun p => v p ^ 2)]
      exact sum_congr rfl fun p _ => congrArg (· ^ 2) (hvy p)
    rw [e1]
    refine diags_sum_eq (r := fun k => (S : ℤ) - 2 - 4 * k) (F := fun p => v p ^ 2) (fun i j hij => by omega) hKs' (fun p hp => by simp [hv0 p hp]) fun p hp hp0 => ?_
    have h1 := mem_gridSite.1 hp
    have h2 : (p.1 - p.2 + S - 2) % 4 = 0 := by
      by_contra h2; exact hp0 (by simp [hvc p h2])
    exact ⟨((p.1 - p.2 + S - 2) / 4).toNat, mem_range.2 (by omega), by omega⟩
  -- the norm of the image
  set G := gridOp 2 2 S a₂ a₃ a₄ a₅ v with hG
  have hG0 : ∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → G p = 0 := fun p hp => gridOp_support hv0 hp
  have e1 : ∑ p, (gridMatrix 2 2 S a₂ a₃ a₄ a₅ *ᵥ y) p ^ 2 = ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, G p ^ 2 := by
    rw [← Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) (fun p => G p ^ 2)]
    exact sum_congr rfl fun p _ => congrArg (· ^ 2) (gridMatrix_mulVec y p)
  have e2 := diags_sum_le (n := n) (r := fun k => (S : ℤ) - 4 * k) (F := fun p => G p ^ 2) (fun i j hij => by omega) hKs' (fun p hp => by simp [hG0 p hp]) (fun p => sq_nonneg _)
  rw [n1, e1, mul_sum]
  refine le_trans ?_ e2
  -- the rows
  set X : ℕ → ℤ → ℝ := fun k B => 2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k)) * a k B +
    2 * gridX S a₂ a₃ (B + 2, B + ((S : ℤ) - 4 * k)) * a k (B + 2) with hX
  set Y : ℕ → ℤ → ℝ := fun k B => 2 * gridX S a₂ a₃ (B, B + ((S : ℤ) - 4 * k - 4)) * a k (B - 2) +
    2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k - 2)) * a k B with hY
  have rowS : ∀ (k : ℕ) (B : ℤ), G (B, B + ((S : ℤ) - 4 * (k + 1 : ℕ))) = X (k + 1) B + Y k B := fun k B => by
    rw [hG, gridOp_apply]
    dsimp only
    rw [hX, hY, ha, abs_two]
    dsimp only
    push_cast
    rw [show B + 2 + ((S : ℤ) - 2 - 4 * (k + 1)) = B + (S - 4 * (k + 1)) by ring,
      show B - 2 + ((S : ℤ) - 2 - 4 * k) = B + (S - 4 * (k + 1)) by ring,
      show B + ((S : ℤ) - 4 * (k + 1)) + 2 = B + (S - 2 - 4 * k) by ring,
      show B + ((S : ℤ) - 4 * (k + 1)) - 2 = B + (S - 2 - 4 * (k + 1)) by ring,
      show B + ((S : ℤ) - 4 * k - 4) = B + (S - 4 * (k + 1)) by ring,
      show B + ((S : ℤ) - 4 * k - 2) = B + (S - 2 - 4 * k) by ring]
    ring
  have row0 : ∀ B : ℤ, G (B, B + ((S : ℤ) - 4 * (0 : ℕ))) = X 0 B := fun B => by
    have z1 : v (B - 2, B + ((S : ℤ) - 4 * (0 : ℕ))) = 0 := hv0 _ fun h1 => by
      have := mem_gridSite.1 h1; push_cast at this; omega
    have z2 : v (B, B + ((S : ℤ) - 4 * (0 : ℕ)) + 2) = 0 := hv0 _ fun h1 => by
      have := mem_gridSite.1 h1; push_cast at this; omega
    rw [hG, gridOp_apply]
    dsimp only
    rw [z1, z2, hX, ha, abs_two]
    dsimp only
    rw [show B + 2 + ((S : ℤ) - 2 - 4 * (0 : ℕ)) = B + (S - 4 * (0 : ℕ)) by ring,
      show B + ((S : ℤ) - 4 * (0 : ℕ)) - 2 = B + (S - 2 - 4 * (0 : ℕ)) by ring]
    ring
  -- the sum over the stages, by induction
  have tel : ∀ j, j + 1 ≤ n → ∑ k ∈ range (j + 1), g ^ 2 * ∑ B ∈ Icc (-K) K, a k B ^ 2 ≤
      ∑ k ∈ range (j + 1), ∑ B ∈ Icc (-K) K, G (B, B + ((S : ℤ) - 4 * k)) ^ 2 -
        β j * ∑ B ∈ Icc (-K) K, Y j B ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro h1
      have := key 0 (by omega)
      rw [sum_range_one, sum_range_one]
      simp only [row0]
      rw [ite_eq_left rfl, one_mul] at this
      exact this
    | succ j ih =>
      intro h1
      have h2 := ih (by omega)
      have h3 := key (j + 1) (by omega)
      rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel] at h3
      rw [sum_range_succ, sum_range_succ _ (j + 1)]
      have h4 : β j / (1 + β j) * ∑ B ∈ Icc (-K) K, X (j + 1) B ^ 2 - β j * ∑ B ∈ Icc (-K) K, Y j B ^ 2 ≤
          ∑ B ∈ Icc (-K) K, G (B, B + ((S : ℤ) - 4 * (j + 1 : ℕ))) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_le_sum fun B _ => ?_
        rw [rowS]
        exact split_sq (hβ j (by omega))
      linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have := tel j le_rfl
    rw [hβn j rfl, zero_mul, sub_zero] at this
    exact this

end VolumeGap
