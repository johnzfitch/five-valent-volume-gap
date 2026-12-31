/-
"Square-root growth on the half-step family", Theorem 1.1, the upper bound for each fixed level: `n` products of
tents with separated supports.
-/
import SquareRootGrowth.GrowthLinks

namespace SquareRootGrowth

open Finset

/-- The tent on `(s, 3s)` with the top at `2s`. -/
noncomputable def tent (s x : ℝ) : ℝ := max 0 (1 - |x / s - 2|)

lemma tent_nonneg (s x : ℝ) : 0 ≤ tent s x := le_max_left _ _
lemma tent_le_one (s x : ℝ) : tent s x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (x / s - 2)])
lemma tent_zero {s x : ℝ} (hs : 0 < s) (h : x ≤ s ∨ 3 * s ≤ x) : tent s x = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · have : x / s ≤ 1 := (div_le_one hs).2 h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : 3 ≤ x / s := (le_div_iff₀ hs).2 h
    rw [abs_of_nonneg (by linarith)]; linarith
lemma tent_lip {s : ℝ} (hs : 0 < s) (x : ℝ) : |tent s (x + 1) - tent s x| ≤ 1 / s := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ?_
  rw [show 1 - |(x + 1) / s - 2| - (1 - |x / s - 2|) = |x / s - 2| - |(x + 1) / s - 2| by ring]
  refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
  rw [show x / s - 2 - ((x + 1) / s - 2) = -(1 / s) by ring, abs_neg, abs_of_pos (by positivity)]
lemma tent_half {s x : ℝ} (hs : 0 < s) (h1 : 2 * s ≤ x) (h2 : x ≤ 2 * s + s / 2) : 1 / 2 ≤ tent s x := by
  refine le_trans ?_ (le_max_right _ _)
  have : 2 ≤ x / s := (le_div_iff₀ hs).2 h1
  have : x / s ≤ 5 / 2 := (div_le_iff₀ hs).2 (by linarith)
  rw [abs_of_nonneg (by linarith)]; linarith

/-- The trial array of the block `j`. -/
noncomputable def trialW (s j i l : ℕ) : ℝ := tent s ((i : ℝ) - 4 * s * j) * tent s l

lemma trialW_zero {s j i l : ℕ} (hs : 0 < s)
    (h : i ≤ 4 * s * j + s ∨ 4 * s * j + 3 * s ≤ i ∨ l ≤ s ∨ 3 * s ≤ l) : trialW s j i l = 0 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold trialW
  rcases h with h | h | h | h
  · rw [tent_zero hs' (Or.inl _), zero_mul]
    have : (i : ℝ) ≤ 4 * s * j + s := by exact_mod_cast h
    linarith
  · rw [tent_zero hs' (Or.inr _), zero_mul]
    have : (4 * s * j + 3 * s : ℝ) ≤ i := by exact_mod_cast h
    linarith
  · rw [tent_zero (x := (l : ℝ)) hs' (Or.inl (by exact_mod_cast h)), mul_zero]
  · rw [tent_zero (x := (l : ℝ)) hs' (Or.inr (by exact_mod_cast h)), mul_zero]

/-- A mixed difference with four nearly equal coefficients. -/
lemma four_bound {A X₁ X₂ Y₁ Y₂ δ f f' g g' e : ℝ} (hA : 0 ≤ A) (hX₁ : |X₁ - A| ≤ δ) (hX₂ : |X₂ - A| ≤ δ)
    (hY₁ : |Y₁ - A| ≤ δ) (hY₂ : |Y₂ - A| ≤ δ) (hf : 0 ≤ f) (hf1 : f ≤ 1) (hf' : 0 ≤ f') (hf1' : f' ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hg' : 0 ≤ g') (hg1' : g' ≤ 1) (h1 : |f' - f| ≤ e) (h2 : |g' - g| ≤ e) :
    |X₁ * (f' * g') + X₂ * (f * g) - Y₁ * (f * g') - Y₂ * (f' * g)| ≤ A * (e * e) + 4 * δ := by
  have key : ∀ {X u v : ℝ}, |X - A| ≤ δ → 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |(X - A) * (u * v)| ≤ δ := by
    intro X u v hX hu hu1 hv hv1
    rw [abs_mul, abs_of_nonneg (mul_nonneg hu hv)]
    calc _ ≤ |X - A| * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      _ ≤ δ := by rw [mul_one]; exact hX
  have k1 := abs_le.1 (key hX₁ hf' hf1' hg' hg1')
  have k2 := abs_le.1 (key hX₂ hf hf1 hg hg1)
  have k3 := abs_le.1 (key hY₁ hf hf1 hg' hg1')
  have k4 := abs_le.1 (key hY₂ hf' hf1' hg hg1)
  have k5 : |A * ((f' - f) * (g' - g))| ≤ A * (e * e) := by
    rw [abs_mul, abs_of_nonneg hA, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) hA
  have k5 := abs_le.1 k5
  rw [show X₁ * (f' * g') + X₂ * (f * g) - Y₁ * (f * g') - Y₂ * (f' * g) =
    A * ((f' - f) * (g' - g)) + (X₁ - A) * (f' * g') + (X₂ - A) * (f * g) - (Y₁ - A) * (f * g')
      - (Y₂ - A) * (f' * g) by ring, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2, k5.1, k5.2]

lemma sum_sq_disjoint {n : ℕ} (c x : Fin n → ℝ) (h : ∀ j k, j ≠ k → x j * x k = 0) :
    (∑ j, c j * x j) ^ 2 = ∑ j, c j ^ 2 * x j ^ 2 := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j]
  · ring
  · intro k _ hk
    have := h j k hk.symm
    linear_combination c j * c k * this
  · exact fun h => absurd (mem_univ _) h

section Block

variable {K a s n : ℕ}

lemma trialW_onNodes (hs : 0 < s) (h4 : 4 * s ≤ K) (ha : (n + 3) * K ≤ a) {j : ℕ} (hj : j < n) :
    OnNodes K a (trialW s j) := by
  intro i l h
  rw [mem_nodes] at h
  refine trialW_zero hs ?_
  by_contra hc
  push Not at hc
  have h1 : 4 * s * (j + 1) ≤ K * n := Nat.mul_le_mul h4 hj
  have h2 : (n + 3) * K = K * n + 3 * K := by ring
  have h3 : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
  omega

lemma four_factor {B a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (ha' : a ≤ B) (hb' : b ≤ B) (hc' : c ≤ B) (hd' : d ≤ B) : √(a * b * c * d) ≤ B ^ 2 := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc a * b * c * d ≤ B * B * B * B := by gcongr
    _ = _ := by ring

/-- The outputs of one block. -/
lemma trial_cell (hs : 0 < s) (h4 : 4 * s ≤ K) (h8 : K ≤ 8 * s) (ha : (n + 3) * K ≤ a) {c₀ c₁ : ℝ} (h0 : 0 < c₀)
    (hK0 : c₀ ^ 2 * a ≤ (K : ℝ) ^ 2) (hK1 : (K : ℝ) ^ 2 ≤ c₁ ^ 2 * a) {j : ℕ} (hj : j < n) {i l : ℕ}
    (hc : (i, l) ∈ cells K a) (hi1 : 4 * s * j + s ≤ i) (hi2 : i < 4 * s * j + 3 * s) (hl1 : s ≤ l) :
    |cellZ K a (trialW s j) i l| ≤
      32 / c₀ ^ 2 + 4 * ((2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 + 64 / c₀ ^ 2 + 1) := by
  rw [mem_cells] at hc
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have h8r : (K : ℝ) ≤ 8 * s := by exact_mod_cast h8
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hin : i + 1 ≤ n * K := by
    have h1 : 4 * s * (j + 1) ≤ K * n := Nat.mul_le_mul h4 hj
    have h3 : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
    rw [mul_comm n]; omega
  have hinr : (i : ℝ) + 1 ≤ n * K := by exact_mod_cast hin
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hc.1
  have hir : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hlr0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs2 : (a : ℝ) / s ^ 2 ≤ 64 / c₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hE : ∀ t : ℝ, |t| ≤ (2 * n + 4) * K → t ^ 2 / a ≤ (2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 := by
    intro t ht
    rw [div_le_iff₀ har, ← sq_abs]
    calc |t| ^ 2 ≤ ((2 * n + 4) * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      _ = (2 * n + 4 : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
      _ ≤ (2 * n + 4 : ℝ) ^ 2 * (c₁ ^ 2 * a) := by gcongr
      _ = _ := by ring
  have hc64 : (0 : ℝ) ≤ 64 / c₀ ^ 2 := by positivity
  have hx : ∀ m : ℕ, i + l ≤ m → m ≤ i + l + 1 → |lx a m - a / 2| ≤
      (2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 + 64 / c₀ ^ 2 + 1 := by
    intro m hm1 hm2
    refine (lx_dev (by omega) (by omega)).trans ?_
    have hm1r : (s : ℝ) ≤ m := by exact_mod_cast (show s ≤ m by omega)
    have hm2r : (m : ℝ) ≤ i + l + 1 := by exact_mod_cast hm2
    have e1 := hE m (by rw [abs_of_nonneg (Nat.cast_nonneg m)]; nlinarith)
    have e2 : (a : ℝ) / m ^ 2 ≤ a / s ^ 2 := by gcongr
    linarith
  have hy : ∀ t : ℝ, kk K i l ≤ t → t ≤ kk K i l + 1 → |ly a t - a / 2| ≤
      (2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 + 64 / c₀ ^ 2 + 1 := by
    intro t h1 h2
    unfold kk at h1 h2
    have ht : |t| ≤ (2 * n + 4) * K := by rw [abs_le]; constructor <;> nlinarith
    have hcap : (K : ℝ) + i + 1 ≤ a + l := by exact_mod_cast hc.2.2
    refine (ly_dev (by omega) (pow_le_pow_left₀ (by linarith) (by linarith) 2)).trans ?_
    have e1 := hE t ht
    have e2 : t ^ 2 / (2 * a) = (t ^ 2 / a) / 2 := by field_simp
    have e3 : 0 ≤ t ^ 2 / (a : ℝ) := by positivity
    linarith
  have hZ := four_bound (A := (a : ℝ) / 2) (e := 1 / s) (by positivity) (hx (i + l + 1) (by omega) le_rfl)
    (hx (i + l) le_rfl (by omega)) (hy _ le_rfl (by linarith)) (hy _ (by linarith) le_rfl)
    (tent_nonneg s ((i : ℝ) - 4 * s * j)) (tent_le_one _ _) (tent_nonneg s ((i : ℝ) - 4 * s * j + 1))
    (tent_le_one _ _) (tent_nonneg s (l : ℝ)) (tent_le_one _ _) (tent_nonneg s ((l : ℝ) + 1)) (tent_le_one _ _)
    (tent_lip hsr _) (tent_lip hsr _)
  have e : (a : ℝ) / 2 * (1 / s * (1 / s)) = a / s ^ 2 / 2 := by field_simp
  rw [e] at hZ
  unfold cellZ trialW
  push_cast
  rw [show (i : ℝ) + 1 - 4 * s * j = i - 4 * s * j + 1 by ring]
  refine hZ.trans ?_
  have : (64 : ℝ) / c₀ ^ 2 / 2 = 32 / c₀ ^ 2 := by ring
  linarith

/-- The force of one block. -/
lemma trial_force (hs : 0 < s) (h4 : 4 * s ≤ K) (h8 : K ≤ 8 * s) (ha : (n + 3) * K ≤ a) {c₀ c₁ : ℝ} (h0 : 0 < c₀)
    (hK0 : c₀ ^ 2 * a ≤ (K : ℝ) ^ 2) (hK1 : (K : ℝ) ^ 2 ≤ c₁ ^ 2 * a) {j : ℕ} (hj : j < n) {B : ℝ}
    (hB : B = 32 / c₀ ^ 2 + 4 * ((2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 + 64 / c₀ ^ 2 + 1)) :
    forceN K a (trialW s j) ≤ (K : ℝ) ^ 4 * (2 * n + 4) ^ 2 * B ^ 2 := by
  classical
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set C := (Ico (4 * s * j + s) (4 * s * j + 3 * s)) ×ˢ range K with hC
  have h1 : ∀ p ∈ cells K a, Dc K p.1 p.2 * cellZ K a (trialW s j) p.1 p.2 ^ 2 ≤
      if p ∈ C then ((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2 else 0 := by
    rintro ⟨i, l⟩ hp
    have hc := mem_cells.1 hp
    dsimp only
    by_cases hz : 4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s ∧ s ≤ l
    · rw [ite_eq_left (by rw [hC, mem_product, mem_Ico, mem_range]; exact ⟨⟨hz.1, hz.2.1⟩, hc.1⟩)]
      have h2 := trial_cell hs h4 h8 ha h0 hK0 hK1 hj hp hz.1 hz.2.1 hz.2.2
      rw [← hB] at h2
      have hin : i + 1 ≤ n * K := by
        have h1 : 4 * s * (j + 1) ≤ K * n := Nat.mul_le_mul h4 hj
        have h3 : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
        rw [mul_comm n]; omega
      have hinr : (i : ℝ) + 1 ≤ n * K := by exact_mod_cast hin
      have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hc.1
      have hir : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hlr0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hD : Dc K i l ≤ ((2 * n + 4) * K : ℝ) ^ 2 :=
        (Dc_bounds hc.1).2.trans (four_factor (by positivity) (by positivity) (by linarith) (by positivity)
          (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))
      refine mul_le_mul hD ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    · have h2 : cellZ K a (trialW s j) i l = 0 := by
        have : ∀ i' l', i ≤ i' → i' ≤ i + 1 → l ≤ l' → l' ≤ l + 1 → trialW s j i' l' = 0 :=
          fun i' l' _ _ _ _ => trialW_zero hs (by omega)
        unfold cellZ
        rw [this i l (by omega) (by omega) (by omega) (by omega),
          this (i + 1) l (by omega) (by omega) (by omega) (by omega),
          this i (l + 1) (by omega) (by omega) (by omega) (by omega),
          this (i + 1) (l + 1) (by omega) (by omega) (by omega) (by omega)]
        ring
      rw [h2]
      split_ifs
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
      · simp
  calc forceN K a (trialW s j) ≤ ∑ p ∈ cells K a, if p ∈ C then ((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2 else 0 :=
        sum_le_sum h1
    _ = ∑ p ∈ cells K a with p ∈ C, ((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2 := (sum_filter _ _).symm
    _ ≤ ∑ p ∈ C, ((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) fun _ _ _ => by positivity
    _ = ((2 * s : ℕ) * K : ℝ) * (((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2) := by
        rw [sum_const, nsmul_eq_mul, hC, card_product, Nat.card_Ico, card_range]
        rw [show 4 * s * j + 3 * s - (4 * s * j + s) = 2 * s by omega]; push_cast; ring
    _ ≤ (K * K : ℝ) * (((2 * n + 4) * K : ℝ) ^ 2 * B ^ 2) := by
        have : ((2 * s : ℕ) : ℝ) ≤ K := by exact_mod_cast (show 2 * s ≤ K by omega)
        gcongr
    _ = _ := by ring

/-- The mass of one block. -/
lemma trial_mass (hs : 0 < s) (h4 : 4 * s ≤ K) (h8 : K ≤ 8 * s) (ha : (n + 3) * K ≤ a) {j : ℕ} (hj : j < n) :
    1 / (4096 * (2 * n + 4) ^ 2) ≤ massN K a (trialW s j) := by
  classical
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h8r : (K : ℝ) ≤ 8 * s := by exact_mod_cast h8
  have hj1 : 4 * s * j + 4 * s ≤ n * K := by
    have h1 : 4 * s * (j + 1) ≤ K * n := Nat.mul_le_mul h4 hj
    have h3 : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
    rw [mul_comm n]; omega
  set C := (Icc (4 * s * j + 2 * s) (4 * s * j + 2 * s + s / 2)) ×ˢ (Icc (2 * s) (2 * s + s / 2)) with hC
  have hsub : C ⊆ nodes K a := by
    rintro ⟨i, l⟩ hp
    rw [hC, mem_product, mem_Icc, mem_Icc] at hp
    dsimp only at hp
    rw [mem_nodes]
    have h2 : (n + 3) * K = n * K + 3 * K := by ring
    omega
  have hterm : ∀ p ∈ C, 1 / (16 * ((2 * n + 4) * K : ℝ) ^ 2) ≤ trialW s j p.1 p.2 ^ 2 / Dn K p.1 p.2 := by
    rintro ⟨i, l⟩ hp
    have hn := mem_nodes.1 (hsub hp)
    rw [hC, mem_product, mem_Icc, mem_Icc] at hp
    dsimp only at hp ⊢
    have hinr : (i : ℝ) + 1 ≤ n * K := by exact_mod_cast (show i + 1 ≤ n * K by omega)
    have hlr : (l : ℝ) ≤ K := by exact_mod_cast hn.2.2.1
    have hir : (1 : ℝ) ≤ i := by exact_mod_cast hn.1
    have hlr0 : (1 : ℝ) ≤ l := by exact_mod_cast hn.2.1
    have hK1 : (1 : ℝ) ≤ K := by linarith
    have hD : Dn K i l ≤ ((2 * n + 4) * K : ℝ) ^ 2 :=
      (Dn_bounds hn.1 hn.2.1 hn.2.2.1).2.trans (four_factor (by positivity) (by positivity) (by linarith)
        (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith))
    have hW : 1 / 4 ≤ trialW s j i l := by
      have a1 : (4 * s * j + 2 * s : ℝ) ≤ i := by exact_mod_cast hp.1.1
      have a2 : (2 * (i : ℝ)) ≤ 2 * (4 * s * j + 2 * s) + s := by
        exact_mod_cast (show 2 * i ≤ 2 * (4 * s * j + 2 * s) + s by omega)
      have b1 : (2 * s : ℝ) ≤ l := by exact_mod_cast hp.2.1
      have b2 : (2 * (l : ℝ)) ≤ 2 * (2 * s) + s := by exact_mod_cast (show 2 * l ≤ 2 * (2 * s) + s by omega)
      have t1 := tent_half (x := (i : ℝ) - 4 * s * j) hsr (by linarith) (by linarith)
      have t2 := tent_half (x := (l : ℝ)) hsr (by linarith) (by linarith)
      unfold trialW
      nlinarith
    calc _ = (1 / 4) ^ 2 / ((2 * n + 4) * K : ℝ) ^ 2 := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hW 2) (Dn_pos _ _ _) hD
  have hcard : ((s : ℝ) / 2) ^ 2 ≤ (C.card : ℝ) := by
    rw [hC, card_product, Nat.card_Icc, Nat.card_Icc]
    have e1 : 4 * s * j + 2 * s + s / 2 + 1 - (4 * s * j + 2 * s) = s / 2 + 1 := by omega
    have e2 : 2 * s + s / 2 + 1 - 2 * s = s / 2 + 1 := by omega
    have h : (s : ℝ) / 2 ≤ ((s / 2 + 1 : ℕ) : ℝ) := by
      have : (s : ℝ) ≤ 2 * ((s / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ 2 * (s / 2 + 1) by omega)
      linarith
    rw [e1, e2, sq]; push_cast at h ⊢
    exact mul_le_mul h h (by positivity) (by positivity)
  calc _ ≤ ((s : ℝ) / 2) ^ 2 * (1 / (16 * ((2 * n + 4) * K : ℝ) ^ 2)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (K : ℝ) ^ 2 ≤ 64 * s ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 16 * (2 * n + 4) ^ 2 by positivity)]
    _ ≤ (C.card : ℝ) * (1 / (16 * ((2 * n + 4) * K : ℝ) ^ 2)) := by gcongr
    _ = ∑ p ∈ C, 1 / (16 * ((2 * n + 4) * K : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ C, trialW s j p.1 p.2 ^ 2 / Dn K p.1 p.2 := sum_le_sum hterm
    _ ≤ massN K a (trialW s j) :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => div_nonneg (sq_nonneg _) (Dn_pos _ _ _).le

lemma trial_disjoint (hs : 0 < s) {j k : ℕ} (hjk : j ≠ k) (i l : ℕ) : trialW s j i l * trialW s k i l = 0 := by
  by_contra h
  have h1 := mt (trialW_zero (s := s) (j := j) (i := i) (l := l) hs) (left_ne_zero_of_mul h)
  have h2 := mt (trialW_zero (s := s) (j := k) (i := i) (l := l) hs) (right_ne_zero_of_mul h)
  push Not at h1 h2
  rcases lt_or_gt_of_ne hjk with h3 | h3
  · have : 4 * s * (j + 1) ≤ 4 * s * k := Nat.mul_le_mul_left _ h3
    have e : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
    omega
  · have : 4 * s * (k + 1) ≤ 4 * s * j := Nat.mul_le_mul_left _ h3
    have e : 4 * s * (k + 1) = 4 * s * k + 4 * s := by ring
    omega

lemma trial_cell_disjoint (hs : 0 < s) {j k : ℕ} (hjk : j ≠ k) (i l : ℕ) :
    cellZ K a (trialW s j) i l * cellZ K a (trialW s k) i l = 0 := by
  have key : ∀ j, ¬(4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s) → cellZ K a (trialW s j) i l = 0 := by
    intro j hz
    have : ∀ i' l', i ≤ i' → i' ≤ i + 1 → trialW s j i' l' = 0 := fun i' l' _ _ => trialW_zero hs (by omega)
    unfold cellZ
    rw [this i l (by omega) (by omega), this (i + 1) l (by omega) (by omega),
      this i (l + 1) (by omega) (by omega), this (i + 1) (l + 1) (by omega) (by omega)]
    ring
  by_cases h1 : 4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s
  · rw [key k, mul_zero]
    rcases lt_or_gt_of_ne hjk with h3 | h3
    · have : 4 * s * (j + 1) ≤ 4 * s * k := Nat.mul_le_mul_left _ h3
      have e : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
      omega
    · have : 4 * s * (k + 1) ≤ 4 * s * j := Nat.mul_le_mul_left _ h3
      have e : 4 * s * (k + 1) = 4 * s * k + 4 * s := by ring
      omega
  · rw [key j h1, zero_mul]

lemma cellZ_sum (c : Fin n → ℝ) (W : Fin n → ℕ → ℕ → ℝ) (i l : ℕ) :
    cellZ K a (fun i l => ∑ m, c m * W m i l) i l = ∑ m, c m * cellZ K a (W m) i l := by
  unfold cellZ
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

end Block

/-- **Theorem 1.1**, the upper bound for each fixed level. -/
theorem family_levels' {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (n : ℕ) : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ K a : ℕ,
    a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a → n ≤ levelCount (familyMatrix K a) (C * familyScale K a) := by
  set B : ℝ := 32 / c₀ ^ 2 + 4 * ((2 * n + 4 : ℝ) ^ 2 * c₁ ^ 2 + 64 / c₀ ^ 2 + 1) with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hc1 : 0 < c₁ := h0.trans h1
  refine ⟨512 * c₁ * (2 * n + 4) ^ 2 * B, max 2 (max ⌈((n + 3) * c₁) ^ 2⌉₊ ⌈(4 / c₀) ^ 2⌉₊), fun K a ha hK0 hK1 => ?_⟩
  have ha2 : 2 ≤ a := (le_max_left _ _).trans ha
  have ha3 : ((n + 3) * c₁) ^ 2 ≤ (a : ℝ) :=
    Nat.ceil_le.1 (((le_max_left _ _).trans (le_max_right _ _)).trans ha)
  have ha4 : (4 / c₀) ^ 2 ≤ (a : ℝ) := Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans ha)
  have har : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hsq : √(a : ℝ) ^ 2 = a := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(a : ℝ) := Real.sqrt_nonneg _
  have hK4r : (4 : ℝ) ≤ K := by
    have h2 := Real.le_sqrt_of_sq_le ha4
    rw [div_le_iff₀ h0] at h2
    linarith
  have hK4 : 4 ≤ K := by exact_mod_cast hK4r
  have hKa : (n + 3) * K ≤ a := by
    have h2 := Real.le_sqrt_of_sq_le ha3
    have h3 : ((n + 3) * K : ℝ) ≤ a := by
      calc ((n + 3) * K : ℝ) ≤ (n + 3) * (c₁ * √a) := by gcongr
        _ = (n + 3) * c₁ * √a := by ring
        _ ≤ √a * √a := by gcongr
        _ = a := by rw [← sq, hsq]
    exact_mod_cast h3
  have q0 : c₀ ^ 2 * a ≤ (K : ℝ) ^ 2 := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hK0 2
  have q1 : (K : ℝ) ^ 2 ≤ c₁ ^ 2 * a := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hK1 2
  set s := K / 4 with hs
  have hsp : 0 < s := by omega
  have h4 : 4 * s ≤ K := by omega
  have h8 : K ≤ 8 * s := by omega
  have hscale : (K : ℝ) ^ 2 * a / 16 ≤ familyScale K a ^ 2 := by
    unfold familyScale
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    calc (K : ℝ) ^ 2 * a / 16 = (K / 2 : ℝ) ^ 2 * (a / 4) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by linarith) (by positivity)
          (by positivity)
  have hsc0 : 0 ≤ familyScale K a := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  refine levels_of_arrays (by omega) ha2 (by positivity) (fun m => trialW s m)
    (fun m => trialW_onNodes hsp h4 hKa m.2) fun c hc => ?_
  have hm : massN K a (fun i l => ∑ m : Fin n, c m * trialW s m i l) =
      ∑ m : Fin n, c m ^ 2 * massN K a (trialW s m) := by
    unfold massN
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_sq_disjoint c (fun m => trialW s m p.1 p.2)
      fun j k hjk => trial_disjoint hsp (fun h => hjk (Fin.ext h)) _ _, sum_div]
    exact sum_congr rfl fun m _ => by ring
  have hf : forceN K a (fun i l => ∑ m : Fin n, c m * trialW s m i l) =
      ∑ m : Fin n, c m ^ 2 * forceN K a (trialW s m) := by
    unfold forceN
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [cellZ_sum c (fun m => trialW s m), sum_sq_disjoint c (fun m => cellZ K a (trialW s m) p.1 p.2)
      fun j k hjk => trial_cell_disjoint hsp (fun h => hjk (Fin.ext h)) _ _, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [hm, hf]
  have hmass := fun m : Fin n => trial_mass (a := a) hsp h4 h8 hKa m.2
  constructor
  · obtain ⟨m, hm⟩ := Function.ne_iff.1 hc
    have hp : ∀ m : Fin n, 0 < massN K a (trialW s m) := fun m => lt_of_lt_of_le (by positivity) (hmass m)
    exact sum_pos' (fun m _ => mul_nonneg (sq_nonneg _) (hp m).le)
      ⟨m, mem_univ _, mul_pos (sq_pos_of_ne_zero hm) (hp m)⟩
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have hforce := trial_force (a := a) hsp h4 h8 hKa h0 q0 q1 m.2 hB
    have h5 : 4 * forceN K a (trialW s m) ≤ (512 * c₁ * (2 * n + 4) ^ 2 * B * familyScale K a) ^ 2 *
        massN K a (trialW s m) := by
      calc 4 * forceN K a (trialW s m) ≤ 4 * ((K : ℝ) ^ 4 * (2 * n + 4) ^ 2 * B ^ 2) := by gcongr
        _ = 4 * ((K : ℝ) ^ 2 * K ^ 2 * (2 * n + 4) ^ 2 * B ^ 2) := by ring
        _ ≤ 4 * ((K : ℝ) ^ 2 * (c₁ ^ 2 * a) * (2 * n + 4) ^ 2 * B ^ 2) := by gcongr
        _ = (512 * c₁ * (2 * n + 4) ^ 2 * B) ^ 2 * ((K : ℝ) ^ 2 * a / 16) * (1 / (4096 * (2 * n + 4) ^ 2)) := by
            field_simp; ring
        _ ≤ (512 * c₁ * (2 * n + 4) ^ 2 * B) ^ 2 * familyScale K a ^ 2 * massN K a (trialW s m) := by
            gcongr; exact hmass m
        _ = _ := by ring
    calc _ = c m ^ 2 * (4 * forceN K a (trialW s m)) := by ring
      _ ≤ c m ^ 2 * _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = _ := by ring

end SquareRootGrowth
