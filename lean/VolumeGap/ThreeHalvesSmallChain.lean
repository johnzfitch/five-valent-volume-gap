/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim: the elimination along a chain is sound.
-/
import VolumeGap.ThreeHalvesSmallCode
import VolumeGap.BoundedLegsPsd
import Mathlib.Algebra.BigOperators.Intervals

namespace VolumeGap

open Finset

/-- One step: the variable `y` is eliminated from `e y² + w (a y + b z)²`. -/
lemma th_step {e M F w : ℕ} {ε a b : ℝ} (hε : (e : ℝ) ≤ ε) (hM : w * a ^ 2 ≤ M) (hF : (F : ℝ) ≤ w * b ^ 2) (y z : ℝ) :
    ((e * F / (e + M) : ℕ) : ℝ) * z ^ 2 ≤ ε * y ^ 2 + w * (a * y + b * z) ^ 2 := by
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : (e : ℝ) * y ^ 2 ≤ ε * y ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg _)
  set g : ℕ := e * F / (e + M) with hg
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h2 : (g : ℝ) * (e + M) ≤ e * F := by exact_mod_cast Nat.div_mul_le_self (e * F) (e + M)
  have hA : 0 ≤ w * a ^ 2 := by positivity
  suffices h : (g : ℝ) * z ^ 2 ≤ e * y ^ 2 + w * (a * y + b * z) ^ 2 by linarith
  rcases (add_nonneg he hA).eq_or_lt with h0 | h0
  · have e0 : e = 0 := by
      have : (e : ℝ) = 0 := by linarith
      exact_mod_cast this
    have : g = 0 := by rw [hg, e0, Nat.zero_mul, Nat.zero_div]
    rw [this, e0, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    positivity
  · have h3 : (g : ℝ) * (e + w * a ^ 2) ≤ e * (w * b ^ 2) :=
      (mul_le_mul_of_nonneg_left (by linarith) hg0).trans (h2.trans (mul_le_mul_of_nonneg_left hF he))
    have h4 : 0 ≤ (e + w * a ^ 2) * (e * y ^ 2 + w * (a * y + b * z) ^ 2 - g * z ^ 2) := by
      have : (e + w * a ^ 2) * (e * y ^ 2 + w * (a * y + b * z) ^ 2 - g * z ^ 2) =
          ((e + w * a ^ 2) * y + w * a * b * z) ^ 2 + (e * (w * b ^ 2) - g * (e + w * a ^ 2)) * z ^ 2 := by ring
      rw [this]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    linarith [nonneg_of_mul_nonneg_right h4 h0]

theorem thRec_sound {w : ℕ} {L G N F nx : ℕ → ℕ} : ∀ (m B g : ℕ), thRec w L G N F nx m B g = true →
    ∀ (γ : ℝ) (c : ℕ → ℕ) (y a b d : ℕ → ℝ), (g : ℝ) ≤ γ → c 0 = B → (∀ j < m, c (j + 1) = nx (c j)) →
    (∀ j ≤ m, (N (c j) : ℝ) ≤ a j ^ 2 ∧ a j ^ 2 ≤ N (c j) + 1) → (∀ j < m, (F (c j) : ℝ) ≤ b j ^ 2) →
    (∀ j ≤ m, (G (c j) : ℝ) - L (c j) ≤ d j) →
    0 ≤ γ * y 0 ^ 2 + ∑ j ∈ range (m + 1), d j * y j ^ 2 +
      w * (∑ j ∈ range m, (a j * y j + b j * y (j + 1)) ^ 2 + (a m * y m) ^ 2) := by
  intro m
  induction m with
  | zero =>
    intro B g h γ c y a b d hg hc _ hN _ hd
    have h1 : L B ≤ g + G B + w * N B := Nat.le_of_ble_eq_true h
    have h1' : (L B : ℝ) ≤ g + G B + w * N B := by exact_mod_cast h1
    have h2 := (hN 0 le_rfl).1
    have h3 := hd 0 le_rfl
    rw [hc] at h2 h3
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) w)
    have h5 : 0 ≤ (γ + d 0 + w * a 0 ^ 2) * y 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [zero_add, sum_range_one, sum_range_zero]
    linarith
  | succ m ih =>
    intro B g h γ c y a b d hg hc hnx hN hF hd
    change blkF (g + G B) (fun h => blkF (L B) fun l => and (Nat.ble l h) <|
      blkF (h - l) fun e => blkF (w * F B) fun f => blkF (e * f / (e + w * (N B + 1))) fun g' =>
      blkF (nx B) fun B' => thRec w L G N F nx m B' g') = true at h
    simp only [blkF_eq] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 : L B ≤ g + G B := Nat.le_of_ble_eq_true h1
    have h0 := hN 0 (Nat.zero_le _)
    have hf := hF 0 (Nat.succ_pos _)
    have h3 := hd 0 (Nat.zero_le _)
    rw [hc] at h0 hf h3
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have hs := th_step (e := g + G B - L B) (M := w * (N B + 1)) (F := w * F B) (w := w) (ε := γ + d 0) (a := a 0)
      (b := b 0) (by rw [Nat.cast_sub h1]; push_cast; linarith)
      (by push_cast; exact mul_le_mul_of_nonneg_left h0.2 hw)
      (by push_cast; exact mul_le_mul_of_nonneg_left hf hw) (y 0) (y 1)
    have hi := ih _ _ h2 _ (fun j => c (j + 1)) (fun j => y (j + 1)) (fun j => a (j + 1)) (fun j => b (j + 1))
      (fun j => d (j + 1)) le_rfl (by rw [← hc]; exact hnx 0 (Nat.succ_pos _)) (fun j hj => hnx _ (by omega))
      (fun j hj => hN _ (by omega)) (fun j hj => hF _ (by omega)) (fun j hj => hd _ (by omega))
    rw [sum_range_succ' (fun j => d j * y j ^ 2) (m + 1),
      sum_range_succ' (fun j => (a j * y j + b j * y (j + 1)) ^ 2) m]
    simp only [zero_add] at hi ⊢
    linarith

/-- The quadratic form of a chain with the columns `lo, lo + 2, …, lo + 2m`; `q`, `p` are the links of a column to the row
above and to the row below. -/
noncomputable def thForm (w : ℝ) (D q p X : ℕ → ℝ) (lo m : ℕ) : ℝ :=
  w * ((p lo * X lo) ^ 2 + ∑ j ∈ range m, (q (lo + 2 * j) * X (lo + 2 * j) +
      p (lo + 2 * (j + 1)) * X (lo + 2 * (j + 1))) ^ 2 + (q (lo + 2 * m) * X (lo + 2 * m)) ^ 2) +
    ∑ j ∈ range (m + 1), D (lo + 2 * j) * X (lo + 2 * j) ^ 2

theorem thChain_sound {w lo hi m : ℕ} {L G Q P : ℕ → ℕ} (h : thChain w L G Q P lo hi = true) (hm : hi = lo + 2 * m)
    {D q p : ℕ → ℝ} (hQ : ∀ j ≤ m, (Q (lo + 2 * j) : ℝ) ≤ q (lo + 2 * j) ^ 2 ∧ q (lo + 2 * j) ^ 2 ≤ Q (lo + 2 * j) + 1)
    (hP : ∀ j ≤ m, (P (lo + 2 * j) : ℝ) ≤ p (lo + 2 * j) ^ 2 ∧ p (lo + 2 * j) ^ 2 ≤ P (lo + 2 * j) + 1)
    (hD : ∀ j ≤ m, (G (lo + 2 * j) : ℝ) - L (lo + 2 * j) ≤ D (lo + 2 * j)) (X : ℕ → ℝ) :
    0 ≤ thForm w D q p X lo m := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  unfold thChain at h
  rw [Nat.ble_eq_true_of_le (show lo ≤ hi by omega)] at h
  dsimp only at h
  rw [blkF_eq, show Nat.div (Nat.sub hi lo) 2 = m by change (hi - lo) / 2 = m; omega] at h
  unfold thForm
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · have := thRec_sound _ _ _ h (w * p lo ^ 2) (fun j => lo + 2 * j) (fun j => X (lo + 2 * j)) (fun j => q (lo + 2 * j))
      (fun j => p (lo + 2 * (j + 1))) (fun j => D (lo + 2 * j))
      (by
        change ((w * P lo : ℕ) : ℝ) ≤ _
        push_cast; exact mul_le_mul_of_nonneg_left (hP 0 (Nat.zero_le _)).1 hw)
      rfl (fun j _ => rfl) hQ (fun j hj => (hP (j + 1) hj).1) hD
    rw [mul_zero, add_zero] at this
    linarith
  · have := thRec_sound _ _ _ h (w * q hi ^ 2) (fun j => lo + 2 * (m - j)) (fun j => X (lo + 2 * (m - j)))
      (fun j => p (lo + 2 * (m - j))) (fun j => q (lo + 2 * (m - (j + 1)))) (fun j => D (lo + 2 * (m - j)))
      (by
        change ((w * Q hi : ℕ) : ℝ) ≤ _
        push_cast; rw [hm]; exact mul_le_mul_of_nonneg_left (hQ m le_rfl).1 hw)
      (by rw [Nat.sub_zero, hm]) (fun j hj => by change _ = lo + 2 * (m - j) - 2; omega) (fun j _ => hP _ (by omega))
      (fun j hj => by
        rw [show Nat.sub (lo + 2 * (m - j)) 2 = lo + 2 * (m - (j + 1)) by
          change lo + 2 * (m - j) - 2 = _; omega]
        exact (hQ _ (by omega)).1) (fun j _ => hD _ (by omega))
    rw [Nat.sub_zero, Nat.sub_self, mul_zero, add_zero] at this
    have e1 := sum_range_reflect (fun j => D (lo + 2 * j) * X (lo + 2 * j) ^ 2) (m + 1)
    have e2 := sum_range_reflect (fun j => (q (lo + 2 * j) * X (lo + 2 * j) +
      p (lo + 2 * (j + 1)) * X (lo + 2 * (j + 1))) ^ 2) m
    have e3 : ∑ j ∈ range m, (p (lo + 2 * (m - j)) * X (lo + 2 * (m - j)) +
        q (lo + 2 * (m - (j + 1))) * X (lo + 2 * (m - (j + 1)))) ^ 2 =
        ∑ j ∈ range m, (q (lo + 2 * j) * X (lo + 2 * j) + p (lo + 2 * (j + 1)) * X (lo + 2 * (j + 1))) ^ 2 := by
      rw [← e2]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [show m - 1 - j + 1 = m - j by omega, show m - (j + 1) = m - 1 - j by omega, add_comm]
    have e4 : ∑ j ∈ range (m + 1), D (lo + 2 * (m - j)) * X (lo + 2 * (m - j)) ^ 2 =
        ∑ j ∈ range (m + 1), D (lo + 2 * j) * X (lo + 2 * j) ^ 2 := by
      rw [← e1]
      exact sum_congr rfl fun j _ => by rw [show m + 1 - 1 - j = m - j by omega]
    rw [e3, e4, ← hm] at this
    rw [← hm]
    linarith

end VolumeGap
