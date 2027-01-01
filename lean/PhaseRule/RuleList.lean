/-
Counting: a list of functions of `L` that separate by powers of `1 / L` has an eventual order, and singular values close to it are all the
singular values. Nothing here depends on the strip.
-/
import Mathlib

namespace PhaseRule.Rule

open Filter Topology Set

/-- A linear order whose initial segments are finite is the order of `ℕ`. -/
lemma exists_enum {α : Type*} [LinearOrder α] [Infinite α] (h : ∀ a : α, (Iio a).Finite) : ∃ e : ℕ → α, StrictMono e ∧ Function.Surjective e := by
  have h1 : StrictMono fun a : α => (Iio a).ncard := fun a b hab =>
    ncard_lt_ncard ((ssubset_iff_of_subset (Iio_subset_Iio hab.le)).2 ⟨a, hab, lt_irrefl a⟩) (h b)
  have : Infinite (range fun a : α => (Iio a).ncard) := (infinite_range_of_injective h1.injective).to_subtype
  classical
  let e := (Nat.Subtype.orderIsoOfNat (range fun a : α => (Iio a).ncard)).trans (h1.orderIso _).symm
  exact ⟨e, e.strictMono, e.surjective⟩

/-- The infimum in the definition of a list with multiplicity, by a numbering. -/
lemma sInf_encard {α : Type*} {U : ℝ → Set α} {e : ℕ → α} (he : Function.Injective e) {i : ℕ} {y : ℝ}
    (h1 : ∀ x, y ≤ x → ∀ k ≤ i, e k ∈ U x) (h2 : ∀ x < y, U x ⊆ e '' Iio i) : sInf {x | (i : ℕ∞) < (U x).encard} = y := by
  have h3 : {x | (i : ℕ∞) < (U x).encard} = Ici y := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hlt
      have h4 := encard_le_encard (h2 x (not_le.1 hlt))
      rw [he.encard_image, ← Finset.coe_Iio, encard_coe_eq_coe_finsetCard, Nat.card_Iio] at h4
      exact absurd hx (not_lt.2 h4)
    · have h4 : e '' Iic i ⊆ U x := image_subset_iff.2 fun k hk => h1 x hx k hk
      have h5 := encard_le_encard h4
      rw [he.encard_image, ← Finset.coe_Iic, encard_coe_eq_coe_finsetCard, Nat.card_Iic] at h5
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) h5
  rw [h3, csInf_Ici]

/-- `Y · q` is smaller than `Y · q'` for large `L`, by at least a power of `1 / L`. -/
def Sep {α : Type*} (Y : ℝ → α → ℝ) (q q' : α) : Prop := ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, Y L q + a / L ^ n ≤ Y L q'

variable {α : Type*} {Y : ℝ → α → ℝ} {β : α → ℝ}

lemma Sep.lt {q q' : α} (h : Sep Y q q') : ∀ᶠ L in atTop, Y L q < Y L q' := by
  obtain ⟨n, a, ha, h1⟩ := h
  filter_upwards [h1, eventually_gt_atTop 0] with L h2 h3
  have : 0 < a / L ^ n := by positivity
  linarith

lemma Sep.trans {q q' q'' : α} (h : Sep Y q q') (h' : Sep Y q' q'') : Sep Y q q'' := by
  obtain ⟨n, a, ha, h1⟩ := h
  refine ⟨n, a, ha, ?_⟩
  filter_upwards [h1, h'.lt] with L h2 h3 using h2.trans h3.le

lemma Sep.irrefl (q : α) : ¬ Sep Y q q := fun h => by
  obtain ⟨L, hL⟩ := h.lt.exists
  exact lt_irrefl _ hL

lemma Sep.beta_le (hlim : ∀ q, Tendsto (fun L => L * Y L q) atTop (𝓝 (β q))) {q q' : α} (h : Sep Y q q') : β q ≤ β q' := by
  refine le_of_tendsto_of_tendsto (hlim q) (hlim q') ?_
  filter_upwards [h.lt, eventually_ge_atTop 0] with L h1 h2 using mul_le_mul_of_nonneg_left h1.le h2

/-- The numbering of the records in the eventual order. -/
theorem exists_numbering [Infinite α] (hfin : ∀ x, {q | β q ≤ x}.Finite) (hlim : ∀ q, Tendsto (fun L => L * Y L q) atTop (𝓝 (β q)))
    (hsep : ∀ q q', q ≠ q' → Sep Y q q' ∨ Sep Y q' q) :
    ∃ e : ℕ → α, Function.Bijective e ∧ Monotone (β ∘ e) ∧ ∀ i j, i < j → Sep Y (e i) (e j) := by
  classical
  have hsto : IsStrictTotalOrder α (Sep Y) :=
    { trichotomous := fun a b h1 h2 => by
        by_contra h
        rcases hsep a b h with h | h
        · exact h1 h
        · exact h2 h
      irrefl := Sep.irrefl
      trans := fun _ _ _ => Sep.trans }
  let _ : LinearOrder α := linearOrderOfSTO (Sep Y)
  obtain ⟨e, h1, h2⟩ := exists_enum (α := α) fun a => (hfin (β a)).subset fun b hb => Sep.beta_le hlim hb
  refine ⟨e, ⟨h1.injective, h2⟩, monotone_nat_of_le_succ fun n => ?_, fun i j hij => h1 hij⟩
  exact Sep.beta_le hlim (h1 (Nat.lt_succ_self n))

/-- A power of `L` times `e^{-L}` is below any power of `1 / L`. -/
lemma eventually_small (C : ℝ) (N n : ℕ) {a : ℝ} (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, C * L ^ N * Real.exp (-L) < a / L ^ n := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + n)).const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const ha, eventually_gt_atTop 0] with L h2 h3
  rw [lt_div_iff₀ (by positivity)]
  calc _ = C * (L ^ (N + n) * Real.exp (-L)) := by rw [pow_add]; ring
    _ < a := h2

lemma exists_step {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (i : ℕ) : ∃ K ≥ i, b K < b (K + 1) := by
  by_contra! h
  have h1 : ∀ k, b (i + k) ≤ b i := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (h (i + k) (Nat.le_add_right _ _)).trans ih
  obtain ⟨k, hk1, hk2⟩ := ((hb.eventually_gt_atTop (b i)).and (eventually_ge_atTop i)).exists
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk2
  exact absurd (h1 l) (not_le.2 hk1)

/-- **The count.** If each member of the list is close to some `σ_j` and `L σ_i` has the limit `β_i`, then the number `i` is close to `σ_i`. -/
theorem count {ι : Type*} {l : Filter ι} {len : ι → ℝ} (hlen : Tendsto len l atTop) {σ : ι → ℕ → ℝ} (hσ : ∀ᶠ c in l, Monotone (σ c))
    {Z : ℝ → ℕ → ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) (hlim : ∀ k, Tendsto (fun L => L * Z L k) atTop (𝓝 (b k)))
    (hlow : ∀ k, Tendsto (fun c => len c * σ c k) l (𝓝 (b k))) (hsep : ∀ i j, i < j → Sep Z i j)
    (hex : ∀ k, ∃ (N : ℕ) (C : ℝ), ∀ᶠ c in l, ∃ j, |σ c j - Z (len c) k| ≤ C * len c ^ N * Real.exp (-len c)) (i : ℕ) :
    (∃ (N : ℕ) (C : ℝ), ∀ᶠ c in l, |σ c i - Z (len c) i| ≤ C * len c ^ N * Real.exp (-len c)) ∧ ∀ᶠ c in l, σ c i < σ c (i + 1) := by
  obtain ⟨K, hK, hstep⟩ := exists_step hb (i + 1)
  choose N C hNC using hex
  -- the chosen singular values are ordered
  have h1 : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), k < k' → ∀ j j',
      |σ c j - Z (len c) k| ≤ C k * len c ^ N k * Real.exp (-len c) →
      |σ c j' - Z (len c) k'| ≤ C k' * len c ^ N k' * Real.exp (-len c) → σ c j < σ c j' := by
    rw [Filter.eventually_all_finset]
    intro k _
    rw [Filter.eventually_all_finset]
    intro k' _
    by_cases hkk : k < k'
    · obtain ⟨n, a, ha, h2⟩ := hsep k k' hkk
      filter_upwards [hlen.eventually h2, hlen.eventually (eventually_small (C k) (N k) n (half_pos ha)),
        hlen.eventually (eventually_small (C k') (N k') n (half_pos ha))] with c h3 h4 h5 _ j j' h6 h7
      have h8 := (abs_le.1 h6).2
      have h9 := (abs_le.1 h7).1
      have h10 : a / 2 / len c ^ n + a / 2 / len c ^ n = a / len c ^ n := by ring
      linarith
    · exact Eventually.of_forall fun c h => absurd h hkk
  -- the last one is below the next level
  have h2 : ∀ᶠ c in l, ∀ j, |σ c j - Z (len c) K| ≤ C K * len c ^ N K * Real.exp (-len c) → σ c j < σ c (K + 1) := by
    have h3 : 0 < (b (K + 1) - b K) / 4 := by linarith
    filter_upwards [(hlow (K + 1)).eventually_const_lt (show b (K + 1) - (b (K + 1) - b K) / 4 < b (K + 1) by linarith),
      ((hlim K).comp hlen).eventually_lt_const (show b K < b K + (b (K + 1) - b K) / 4 by linarith),
      hlen.eventually (eventually_small (C K) (N K) 1 h3), hlen.eventually_gt_atTop 0] with c h4 h5 h6 h7 j h8
    have h9 := (abs_le.1 h8).2
    rw [pow_one, lt_div_iff₀ h7] at h6
    simp only [Function.comp] at h5
    have h10 := mul_le_mul_of_nonneg_left h9 h7.le
    refine lt_of_mul_lt_mul_left ?_ h7.le
    nlinarith
  have hall : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), |σ c k - Z (len c) k| ≤ C k * len c ^ N k * Real.exp (-len c) := by
    have h3 : ∀ᶠ c in l, ∀ k ∈ Finset.range (K + 1), ∃ j, |σ c j - Z (len c) k| ≤ C k * len c ^ N k * Real.exp (-len c) :=
      (Filter.eventually_all_finset _).2 fun k _ => hNC k
    filter_upwards [h1, h2, h3, hσ] with c h1 h2 h3 hσ
    choose! f hf using h3
    have hmono : ∀ k ∈ Finset.range (K + 1), ∀ k' ∈ Finset.range (K + 1), k < k' → f k < f k' := fun k hk k' hk' h =>
      hσ.reflect_lt (h1 k hk k' hk' h _ _ (hf k hk) (hf k' hk'))
    have hK' : f K < K + 1 := hσ.reflect_lt (h2 _ (hf K (by simp)))
    have hge : ∀ k ≤ K, k ≤ f k := fun k => by
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        have h4 := hmono k (Finset.mem_range.2 (by omega)) (k + 1) (Finset.mem_range.2 (by omega)) (Nat.lt_succ_self k)
        have := ih (by omega)
        omega
    have hle : ∀ d ≤ K, f (K - d) ≤ K - d := fun d => by
      induction d with
      | zero => exact fun _ => by simpa using Nat.lt_succ_iff.1 hK'
      | succ d ih =>
        intro hd
        have h4 := hmono (K - (d + 1)) (Finset.mem_range.2 (by omega)) (K - d) (Finset.mem_range.2 (by omega)) (by omega)
        have := ih (by omega)
        omega
    intro k hk
    have hk' : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
    have h4 := hle (K - k) (by omega)
    rw [Nat.sub_sub_self hk'] at h4
    have h5 := hf k hk
    rwa [le_antisymm h4 (hge k hk')] at h5
  refine ⟨⟨N i, C i, hall.mono fun c h => h i (Finset.mem_range.2 (by omega))⟩, ?_⟩
  filter_upwards [hall, h1] with c h3 h4
  exact h4 i (Finset.mem_range.2 (by omega)) (i + 1) (Finset.mem_range.2 (by omega)) (Nat.lt_succ_self i) i (i + 1)
    (h3 i (Finset.mem_range.2 (by omega))) (h3 (i + 1) (Finset.mem_range.2 (by omega)))

end PhaseRule.Rule
