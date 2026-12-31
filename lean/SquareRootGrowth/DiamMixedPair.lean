/-
"Square-root growth for four outer spins of bounded diameter", Section 3: summation by parts. For integral `J` no
output of a source is lost, so `Z` on the retained sites is the operator on the full rectangle.
-/
import SquareRootGrowth.DiamMixedApprox

namespace SquareRootGrowth.Diam

open Finset VolumeGap Matrix UniformGap UniformGap.FreeRowAux

/-- The labels of the two pairs: `k = q, …, q + N - 1` and `ℓ = p, …, p + N' - 1`; `J` is integral. -/
structure Par (c : Spins) (J q N p N' : ℕ) : Prop where
  S : c.S = 2 * J
  sum : c.a₄ + c.a₅ + 2 = 2 * q + 2 * N
  dif : c.a₄ = c.a₅ + 2 * q ∨ c.a₅ = c.a₄ + 2 * q
  sum' : c.a₂ + c.a₃ + 2 = 2 * p + 2 * N'
  dif' : c.a₂ = c.a₃ + 2 * p ∨ c.a₃ = c.a₂ + 2 * p

variable {c : Spins} {J q N p N' : ℕ}

lemma half_abs {x y q : ℕ} (h : x = y + 2 * q ∨ y = x + 2 * q) : |(x : ℝ) - y| / 2 = q := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases h with rfl | rfl <;> push_cast
  · rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; ring
  · rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; ring

lemma Par.b (h : Par c J q N p N') : c.b = q + N := by
  have : (c.a₄ : ℝ) + c.a₅ + 2 = 2 * q + 2 * N := by exact_mod_cast h.sum
  unfold Spins.b; linarith
lemma Par.a (h : Par c J q N p N') : c.a = p + N' := by
  have : (c.a₂ : ℝ) + c.a₃ + 2 = 2 * p + 2 * N' := by exact_mod_cast h.sum'
  unfold Spins.a; linarith
lemma Par.n (h : Par c J q N p N') : c.n = q := half_abs h.dif
lemma Par.m (h : Par c J q N p N') : c.m = p := half_abs h.dif'

lemma Par.xk (h : Par c J q N p N') (i : ℕ) : xk c ((q : ℝ) + i) = starkLink N q i := by
  unfold Diam.xk linkSq starkLink starkSq; rw [h.b, h.n]
lemma Par.yl (h : Par c J q N p N') (i : ℕ) : yl c ((p : ℝ) + i) = starkLink N' p i := by
  unfold Diam.yl linkSq starkLink starkSq; rw [h.a, h.m]

/-- The array of the indices as a function of the labels `(k, ℓ)`. -/
def lab (q p : ℕ) (φ : ℕ → ℕ → ℝ) (k ℓ : ℕ) : ℝ := if q ≤ k ∧ p ≤ ℓ then φ (k - q) (ℓ - p) else 0

/-- The transpose of `Z` at the labels `(k, ℓ)`. -/
noncomputable def zT (c : Spins) (Φ : ℕ → ℕ → ℝ) (k ℓ : ℕ) : ℝ :=
  xk c k * Φ (k - 1) ℓ + xk c ((k : ℝ) + 1) * Φ (k + 1) ℓ - yl c ℓ * Φ k (ℓ - 1) - yl c ((ℓ : ℝ) + 1) * Φ k (ℓ + 1)

lemma zT_lab (h : Par c J q N p N') (φ : ℕ → ℕ → ℝ) {k ℓ : ℕ} (hk : q ≤ k) (hℓ : p ≤ ℓ) : zT c (lab q p φ) k ℓ =
    chainOp (starkLink N q) (fun j => φ j (ℓ - p)) (k - q) - chainOp (starkLink N' p) (φ (k - q)) (ℓ - p) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  have e1 : Diam.xk c ((q + j : ℕ) : ℝ) = starkLink N q j := by rw [Nat.cast_add]; exact h.xk j
  have e2 : Diam.xk c (((q + j : ℕ) : ℝ) + 1) = starkLink N q (j + 1) := by
    rw [← h.xk (j + 1)]; congr 1; push_cast; ring
  have e3 : Diam.yl c ((p + i : ℕ) : ℝ) = starkLink N' p i := by rw [Nat.cast_add]; exact h.yl i
  have e4 : Diam.yl c (((p + i : ℕ) : ℝ) + 1) = starkLink N' p (i + 1) := by
    rw [← h.yl (i + 1)]; congr 1; push_cast; ring
  unfold zT chainOp
  rw [e1, e2, e3, e4]
  have l1 : lab q p φ (q + j + 1) (p + i) = φ (j + 1) i := by
    unfold lab; rw [ite_eq_left (by omega)]; congr 1 <;> omega
  have l2 : lab q p φ (q + j) (p + i + 1) = φ j (i + 1) := by
    unfold lab; rw [ite_eq_left (by omega)]; congr 1 <;> omega
  have l3 : starkLink N q j * lab q p φ (q + j - 1) (p + i) = if j = 0 then 0 else starkLink N q j * φ (j - 1) i := by
    split_ifs with h0
    · rw [h0, starkLink_zero, zero_mul]
    · unfold lab; rw [ite_eq_left (by omega)]; congr 2 <;> omega
  have l4 : starkLink N' p i * lab q p φ (q + j) (p + i - 1) = if i = 0 then 0 else starkLink N' p i * φ j (i - 1) := by
    split_ifs with h0
    · rw [h0, starkLink_zero, zero_mul]
    · unfold lab; rw [ite_eq_left (by omega)]; congr 2 <;> omega
  rw [l1, l2, l3, l4]
  simp only [Nat.add_sub_cancel_left]
  ring

lemma mixed_shift {M : ℕ} (g : ℕ → ℝ) (h0 : g 0 = 0) (hM : g M = 0) : ∑ i ∈ range M, g (i + 1) = ∑ i ∈ range M, g i := by
  have h1 := sum_range_succ g M
  have h2 := sum_range_succ' g M
  linarith

/-- **Summation by parts.** -/
theorem mixed_parts (hc : Fit c) (h : Par c J q N p N') {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {Φ : ℕ → ℕ → ℝ}
    (hΦ : ∀ k ℓ, ¬ (q ≤ k ∧ k < q + N ∧ p ≤ ℓ ∧ ℓ < p + N') → Φ k ℓ = 0) :
    ∑ s ∈ nds c, w s.1 s.2 * zT c Φ (s.1 + s.2 - 1) (J + s.1 - s.2) =
      ∑ s ∈ cls c, czZ c w s.1 s.2 * Φ (s.1 + s.2) (J + s.1 - s.2) := by
  classical
  obtain ⟨hS, g1, g2, g3, g4⟩ := h
  have hz : ∀ i l, ¬ (1 ≤ i ∧ 1 ≤ l ∧ l ≤ J) → w i l = 0 := fun i l hn => hw i l fun hm => by
    have := (mem_nds hc).1 hm; exact hn (by omega)
  set M := c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅ + 2 with hM
  have hb : box c = range M ×ˢ range M := rfl
  have hzM : ∀ i l, M ≤ i ∨ M ≤ l → w i l = 0 := fun i l hn => hw i l fun hm => by
    have := (mem_nds hc).1 hm; omega
  have eL : ∑ s ∈ nds c, w s.1 s.2 * zT c Φ (s.1 + s.2 - 1) (J + s.1 - s.2) =
      ∑ i ∈ range M, ∑ l ∈ range M, w i l * zT c Φ (i + l - 1) (J + i - l) := by
    rw [← sum_product' (range M) (range M) fun i l => w i l * zT c Φ (i + l - 1) (J + i - l), ← hb]
    exact sum_subset (filter_subset _ _) fun s _ hs => by rw [hw s.1 s.2 hs, zero_mul]
  have eR : ∑ s ∈ cls c, czZ c w s.1 s.2 * Φ (s.1 + s.2) (J + s.1 - s.2) =
      ∑ i ∈ range M, ∑ l ∈ range M, czZ c w i l * Φ (i + l) (J + i - l) := by
    rw [← sum_product' (range M) (range M) fun i l => czZ c w i l * Φ (i + l) (J + i - l), ← hb]
    refine sum_subset (filter_subset _ _) fun s _ hs => ?_
    obtain ⟨i, l⟩ := s
    dsimp only at *
    by_cases hl : l ≤ J
    · rw [hΦ _ _ fun hr => hs ((mem_cls hc).2 (by omega)), mul_zero]
    · unfold czZ
      rw [hz (i + 1) (l + 1) (by omega), hz i l (by omega), hz i (l + 1) (by omega), hz (i + 1) l (by omega)]
      ring
  have t1 : ∑ i ∈ range M, ∑ l ∈ range M, xk c ((i : ℝ) + l + 1) * w (i + 1) (l + 1) * Φ (i + l) (J + i - l) =
      ∑ i ∈ range M, ∑ l ∈ range M, w i l * (xk c ((i : ℝ) + l - 1) * Φ (i + l - 1 - 1) (J + i - l)) := by
    rw [← mixed_shift (fun i => ∑ l ∈ range M, w i l * (xk c ((i : ℝ) + l - 1) * Φ (i + l - 1 - 1) (J + i - l)))
      (sum_eq_zero fun l _ => by rw [hz 0 l (by omega), zero_mul]) (sum_eq_zero fun l _ => by rw [hzM M l (by omega), zero_mul])]
    refine sum_congr rfl fun i _ => ?_
    rw [← mixed_shift (fun l => w (i + 1) l * (xk c (((i + 1 : ℕ) : ℝ) + l - 1) * Φ (i + 1 + l - 1 - 1) (J + (i + 1) - l)))
      (by rw [hz (i + 1) 0 (by omega), zero_mul]) (by rw [hzM (i + 1) M (by omega), zero_mul])]
    refine sum_congr rfl fun l _ => ?_
    rw [show i + 1 + (l + 1) - 1 - 1 = i + l by omega, show J + (i + 1) - (l + 1) = J + i - l by omega,
      show ((i + 1 : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) - 1 = (i : ℝ) + l + 1 by push_cast; ring]
    ring
  have t3 : ∑ i ∈ range M, ∑ l ∈ range M, yl c (ll c.S i l) * w i (l + 1) * Φ (i + l) (J + i - l) =
      ∑ i ∈ range M, ∑ l ∈ range M, w i l * (yl c (ll c.S i l + 1) * Φ (i + l - 1) (J + i - l + 1)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← mixed_shift (fun l => w i l * (yl c (ll c.S i l + 1) * Φ (i + l - 1) (J + i - l + 1)))
      (by rw [hz i 0 (by omega), zero_mul]) (by rw [hzM i M (by omega), zero_mul])]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l + 1 ≤ J
    · rw [show i + (l + 1) - 1 = i + l by omega, show J + i - (l + 1) + 1 = J + i - l by omega,
        show ll c.S i (l + 1) + 1 = ll c.S i l by unfold ll; push_cast; ring]
      ring
    · rw [hz i (l + 1) (by omega)]; ring
  have t4 : ∑ i ∈ range M, ∑ l ∈ range M, yl c (ll c.S i l + 1) * w (i + 1) l * Φ (i + l) (J + i - l) =
      ∑ i ∈ range M, ∑ l ∈ range M, w i l * (yl c (ll c.S i l) * Φ (i + l - 1) (J + i - l - 1)) := by
    rw [← mixed_shift (fun i => ∑ l ∈ range M, w i l * (yl c (ll c.S i l) * Φ (i + l - 1) (J + i - l - 1)))
      (sum_eq_zero fun l _ => by rw [hz 0 l (by omega), zero_mul]) (sum_eq_zero fun l _ => by rw [hzM M l (by omega), zero_mul])]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [show i + 1 + l - 1 = i + l by omega, show J + (i + 1) - l - 1 = J + i - l by omega,
      show ll c.S (i + 1) l = ll c.S i l + 1 by unfold ll; push_cast; ring]
    ring
  rw [eL, eR]
  have e1 : ∑ i ∈ range M, ∑ l ∈ range M, czZ c w i l * Φ (i + l) (J + i - l) =
      ∑ i ∈ range M, ∑ l ∈ range M, xk c ((i : ℝ) + l + 1) * w (i + 1) (l + 1) * Φ (i + l) (J + i - l) +
      ∑ i ∈ range M, ∑ l ∈ range M, w i l * (xk c ((i : ℝ) + l) * Φ (i + l) (J + i - l)) -
      ∑ i ∈ range M, ∑ l ∈ range M, yl c (ll c.S i l) * w i (l + 1) * Φ (i + l) (J + i - l) -
      ∑ i ∈ range M, ∑ l ∈ range M, yl c (ll c.S i l + 1) * w (i + 1) l * Φ (i + l) (J + i - l) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by unfold czZ; ring
  rw [e1, t1, t3, t4]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases hs : 1 ≤ i ∧ 1 ≤ l ∧ l ≤ J
  · obtain ⟨s1, s2, s3⟩ := hs
    have c1 : ((i + l - 1 : ℕ) : ℝ) = (i : ℝ) + l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((J + i - l : ℕ) : ℝ) = ll c.S i l := by
      rw [Nat.cast_sub (by omega)]; unfold ll; rw [hS]; push_cast; ring
    unfold zT
    rw [c1, c2, show i + l - 1 + 1 = i + l by omega, sub_add_cancel]
    ring
  · rw [hz i l hs]; ring

end SquareRootGrowth.Diam
