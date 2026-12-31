/-
The slice `j₁ = 5/2`, small legs: a stage that passes the integer checker satisfies its estimate.
-/
import VolumeGap.EqualWeightsFiveColumn
import VolumeGap.EqualWeightsFiveLattice

namespace VolumeGap

open Finset

/-- What the checker shows for the column `(B, C)`: the weight `w` and the bounds `x`, `x'` at this column and the next. -/
def ColOK (ex : Bool) (S V m N M K0 K1 K2 B C : ℕ) (x x' w : ℝ) : Prop :=
  (m ≤ B → B + 2 ≤ V → M ≤ C → C + 2 ≤ N →
    (K0 : ℝ) + K1 * rLam S V m N M B C ≤ K2 * (x - w) ∧ 0 < rG S (B + C + 2) * (16 * rT N M (C + 2)) + w ∧
      x' * (rG S (B + C + 2) * (16 * rT N M (C + 2)) + w) ≤ w * (rG S (B + C + 4) * (16 * rT V m (B + 2)))) ∧
  (ex = false → m ≤ B + 2 → B + 2 ≤ V → x' ≤ rG S (B + C + 4) * (16 * rT V m (B + 2)))

theorem stRun_sound {ex : Bool} {S V m N0 N1 N M0 M K0 K1 K2 : ℕ} (hK2 : 0 < K2)
    (hN0 : N0 ≤ N) (hN1 : N ≤ N1) (hM : M0 ≤ M) (hex : ex = true → M = M0) (hex2 : ex = true ∨ 2 ≤ M0) (hS : S ≤ 5) :
    ∀ (n B C u v : ℕ), stRun ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 n B C u v = true →
      B ≤ C + S → S ≤ B + C → ∃ U W : ℕ → ℝ, U 0 = u - v ∧
        ∀ i < n, ColOK ex S V m N M K0 K1 K2 (B + 2 * i) (C + 2 * i) (U i) (U (i + 1)) (W i) := by
  intro n
  induction n with
  | zero => intro B C u v _ _ _; exact ⟨fun _ => u - v, fun _ => 0, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro B C u v h hBC hs
    have h' : stCol (stRun ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 n (B + 2) (C + 2)) ex S (V * V) (m * m)
        (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 B C u v = true := by
      have e : stRun ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 (n + 1) B C u v =
        fN (B + 2) fun B' => fN (C + 2) fun C' => stCol (stRun ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2
          n B' C') ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0) K0 K1 K2 B C u v := rfl
      rw [e, fN_eq, fN_eq] at h
      exact h
    obtain ⟨u', v', w, h1, h2, h3⟩ := stCol_sound h' hK2 hN0 hN1 hM hex hex2 hS hBC hs
    obtain ⟨U, W, hU, hUW⟩ := ih (B + 2) (C + 2) u' v' h1 (by omega) (by omega)
    refine ⟨fun i => Nat.casesOn i ((u : ℝ) - v) U, fun i => Nat.casesOn i w W, rfl, fun i hi => ?_⟩
    cases i with
    | zero =>
      show ColOK ex S V m N M K0 K1 K2 B C ((u : ℝ) - v) (U 0) w
      rw [hU]
      exact ⟨h2, h3⟩
    | succ i =>
      have := hUW i (by omega)
      rw [show B + 2 + 2 * i = B + 2 * (i + 1) by ring, show C + 2 + 2 * i = C + 2 * (i + 1) by ring] at this
      exact this

lemma pairLinkSq_rT {a b V m : ℕ} (hV : V = a + b + 2) (hm : (m : ℤ) = |(a : ℤ) - b|) (x : ℝ) :
    pairLinkSq a b (x / 2) = rT V m x / 16 := by
  have h1 : (m : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
    have : (m : ℤ) ^ 2 = ((a : ℤ) - b) ^ 2 := by rw [hm, sq_abs]
    exact_mod_cast this
  unfold pairLinkSq rT
  rw [h1, hV]
  push_cast
  rw [show 4 * (x / 2) ^ 2 - 1 = x ^ 2 - 1 by ring, div_div, mul_comm (x ^ 2 - 1) 16, ← div_div]
  congr 1
  ring

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The squares of the four links at the column `(B, C)` in the units of the checker. -/
lemma links_rT {V m N M : ℕ} (hV : V = a₂ + a₃ + 2) (hm : (m : ℤ) = |(a₂ : ℤ) - a₃|) (hN : N = a₄ + a₅ + 2)
    (hM : (M : ℤ) = |(a₄ : ℤ) - a₅|) {B C : ℤ} (h : (B, C) ∈ gridSite S a₂ a₃ a₄ a₅) {f g : ℝ}
    (hf : f = (S + 2 - (B - C)) * (S + (B - C))) (hg : g = (S - (B - C)) * (S + 2 + (B - C))) :
    (2 * gridX S a₂ a₃ (B, C)) ^ 2 = f / 1024 * (rG S (B + C) * (16 * rT V m B)) ∧
    (2 * gridX S a₂ a₃ (B + 2, C)) ^ 2 = g / 1024 * (rG S (B + C + 2) * (16 * rT V m (B + 2))) ∧
    (2 * gridD S a₄ a₅ (B, C)) ^ 2 = g / 1024 * (rG S (B + C) * (16 * rT N M C)) ∧
    (2 * gridD S a₄ a₅ (B, C + 2)) ^ 2 = f / 1024 * (rG S (B + C + 2) * (16 * rT N M (C + 2))) := by
  obtain ⟨h1, h2, h3, h4⟩ := gridLinks_sq h
  dsimp only at h1 h2 h3 h4
  rw [show (B : ℝ) / 2 + 1 = (B + 2) / 2 by ring] at h2
  rw [show (C : ℝ) / 2 + 1 = (C + 2) / 2 by ring] at h4
  rw [mul_pow, h1, mul_pow, h2, mul_pow, h3, mul_pow, h4, pairLinkSq_rT hV hm, pairLinkSq_rT hV hm, pairLinkSq_rT hN hM,
    pairLinkSq_rT hN hM, hf, hg]
  unfold gridF gridG rG
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

set_option maxHeartbeats 800000 in
theorem stage_sound {ex : Bool} {V m N N0 N1 M M0 k f g an ad bn bd B0 C0 n : ℕ} {lam : ℝ} (hS : S ≤ 5)
    (h : stage1 ex S V m N0 N1 M0 f g an ad bn bd B0 C0 n = true) (hV : V = a₂ + a₃ + 2) (hm : (m : ℤ) = |(a₂ : ℤ) - a₃|)
    (hN : N = a₄ + a₅ + 2) (hM : (M : ℤ) = |(a₄ : ℤ) - a₅|) (hN0 : N0 ≤ N) (hN1 : N ≤ N1) (hM0 : M0 ≤ M)
    (hex : ex = true → M = M0) (hex2 : ex = true ∨ 2 ≤ M0) (hC0 : (C0 : ℤ) = B0 + ((S : ℤ) - 2 - 4 * k))
    (hBC : B0 ≤ C0 + S) (hs : S ≤ B0 + C0)
    (hf : (f : ℤ) = (2 * S - 4 * k) * (4 * k + 2)) (hg : (g : ℤ) = (2 * S - 4 * k - 2) * (4 * k + 4)) (hf0 : 0 < f)
    (had : 0 < ad) (hbd : 0 < bd) (hB : ∀ B, StCol S a₂ a₃ a₄ a₅ k B → ∃ i < n, B = B0 + 2 * (i : ℤ))
    (hst : ex = true → ∀ B : ℤ, B0 ≤ B → StCol S a₂ a₃ a₄ a₅ k (B + 2) → StCol S a₂ a₃ a₄ a₅ k B)
    (hlam : 1024 * lam ≤ 21274) (K : ℤ) (a : ℤ → ℝ) (ha : InWin K a) (hC : ∀ B, ¬StCol S a₂ a₃ a₄ a₅ k B → a B = 0) :
    lam * ∑ B ∈ Icc (-K) K, a B ^ 2 ≤ (an / ad : ℝ) * ∑ B ∈ Icc (-K) K,
          (2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k)) * a B +
            2 * gridX S a₂ a₃ (B + 2, B + ((S : ℤ) - 4 * k)) * a (B + 2)) ^ 2 -
        (bn / bd : ℝ) * ∑ B ∈ Icc (-K) K, (2 * gridX S a₂ a₃ (B, B + ((S : ℤ) - 4 * k - 4)) * a (B - 2) +
          2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k - 2)) * a B) ^ 2 := by
  -- the checker
  obtain ⟨hK2, h⟩ : 0 < an * bd * f - bn * ad * g ∧ stRun ex S (V * V) (m * m) (N0 * N0) (N1 * N1) M0 (M0 * M0)
      (21274 * (ad * bd)) (bn * ad * g) (an * bd * f - bn * ad * g) n B0 C0
      (stG S (B0 + C0) * stT (V * V) (m * m) (B0 * B0)) 0 = true := by
    unfold stage1 at h
    simp only [fN_eq, Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, h.2⟩
  obtain ⟨U, W, hU, hUW⟩ := stRun_sound hK2 hN0 hN1 hM0 hex hex2 hS n B0 C0 _ _ h hBC hs
  -- the numbers
  have had' : (0 : ℝ) < ad := by exact_mod_cast had
  have hbd' : (0 : ℝ) < bd := by exact_mod_cast hbd
  have hf0' : (0 : ℝ) < f := by exact_mod_cast hf0
  have hfr : ∀ B : ℤ, (f : ℝ) = (S + 2 - ((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ))) *
      (S + ((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ))) := fun B => by
    have : (f : ℝ) = (2 * S - 4 * k) * (4 * k + 2) := by exact_mod_cast hf
    rw [this]; push_cast; ring
  have hgr : ∀ B : ℤ, (g : ℝ) = (S - ((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ))) *
      (S + 2 + ((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ))) := fun B => by
    have : (g : ℝ) = (2 * S - 4 * k - 2) * (4 * k + 4) := by exact_mod_cast hg
    rw [this]; push_cast; ring
  have hK2r : ((an * bd * f - bn * ad * g : ℕ) : ℝ) = an * bd * f - bn * ad * g := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have key : (an / ad : ℝ) - bn / bd * (g / f) = ((an * bd * f - bn * ad * g : ℕ) : ℝ) / (ad * bd * f) := by
    rw [hK2r]; field_simp
  have site : ∀ i : ℕ, StCol S a₂ a₃ a₄ a₅ k (B0 + 2 * (i : ℤ)) → m ≤ B0 + 2 * i ∧ B0 + 2 * i + 2 ≤ V ∧ M ≤ C0 + 2 * i ∧
      C0 + 2 * i + 2 ≤ N := fun i hi => by
    have := mem_gridSite.1 hi
    rcases abs_cases ((a₂ : ℤ) - a₃) with h1 | h1 <;> rcases abs_cases ((a₄ : ℤ) - a₅) with h2 | h2 <;> dsimp only at this <;> omega
  -- the links
  have L := fun B (hB : StCol S a₂ a₃ a₄ a₅ k B) => links_rT hV hm hN hM hB (hfr B) (hgr B)
  have eC : ∀ i : ℕ, ((B0 + 2 * (i : ℤ) + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ) = ((C0 + 2 * i : ℕ) : ℝ) := fun i => by
    have : (B0 + 2 * (i : ℤ) + ((S : ℤ) - 2 - 4 * k) : ℤ) = ((C0 + 2 * i : ℕ) : ℤ) := by push_cast; rw [hC0]; ring
    rw [this]; norm_cast
  have eB : ∀ i : ℕ, ((B0 + 2 * (i : ℤ) : ℤ) : ℝ) = ((B0 + 2 * i : ℕ) : ℝ) := fun i => by push_cast; ring
  have ix : ∀ i : ℕ, ((B0 + 2 * (i : ℤ) - B0) / 2).toNat = i := fun i => by omega
  refine stage_sum (C := StCol S a₂ a₃ a₄ a₅ k) (ρ := g / f)
    (u := fun B => f / 1024 * U ((B - B0) / 2).toNat) (w := fun B => f / 1024 * W ((B - B0) / 2).toNat)
    (q := fun B => 2 * gridD S a₄ a₅ (B, B + ((S : ℤ) - 4 * k)))
    (p := fun B => 2 * gridX S a₂ a₃ (B + 2, B + ((S : ℤ) - 4 * k)))
    (Λ := fun B => g / 1024 * rLam S V m N M B (B + ((S : ℤ) - 2 - 4 * k) : ℤ)) ⟨?_, ?_⟩ ha hC (by positivity) ?_ ?_ ?_ ?_
  · intro B hB2
    have p2 := (L _ hB2).1
    obtain ⟨i, hi, e⟩ := hB _ hB2
    rw [show B + 2 + ((S : ℤ) - 2 - 4 * k) = B + (S - 4 * k) by ring] at p2
    by_cases hB1 : StCol S a₂ a₃ a₄ a₅ k B
    · obtain ⟨j, hj, e'⟩ := hB _ hB1
      obtain rfl : i = j + 1 := by omega
      left
      subst e'
      have q2 := (L _ hB1).2.2.2
      rw [show B0 + 2 * (j : ℤ) + ((S : ℤ) - 2 - 4 * k) + 2 = B0 + 2 * (j : ℤ) + (S - 4 * k) by ring, eC, eB] at q2
      obtain ⟨s1, s2, s3, s4⟩ := site j hB1
      obtain ⟨-, w2, w3⟩ := (hUW j hj).1 s1 s2 s3 s4
      rw [show ((B0 + 2 * (j : ℤ) + 2 - B0) / 2).toNat = j + 1 by omega, ix, q2, p2]
      have e3 : ((B0 + 2 * (j : ℤ) + 2 : ℤ) : ℝ) = ((B0 + 2 * j : ℕ) : ℝ) + 2 := by push_cast; ring
      have e4 : ((B0 + 2 * (j : ℤ) + (S - 4 * k) : ℤ) : ℝ) = ((C0 + 2 * j : ℕ) : ℝ) + 2 := by
        rw [← eC]; push_cast; ring
      rw [e3, e4, show ((B0 + 2 * j : ℕ) : ℝ) + 2 + (((C0 + 2 * j : ℕ) : ℝ) + 2) =
        ((B0 + 2 * j : ℕ) : ℝ) + ((C0 + 2 * j : ℕ) : ℝ) + 4 by ring]
      generalize rG S (((B0 + 2 * j : ℕ) : ℝ) + ((C0 + 2 * j : ℕ) : ℝ) + 2) * _ = Q at w2 w3 ⊢
      generalize rG S (((B0 + 2 * j : ℕ) : ℝ) + ((C0 + 2 * j : ℕ) : ℝ) + 4) * _ = P at w3 ⊢
      have hc : (0 : ℝ) < f / 1024 := by positivity
      generalize (f : ℝ) / 1024 = c at hc ⊢
      constructor
      · rw [← mul_add]; exact mul_pos hc w2
      · have := mul_le_mul_of_nonneg_left w3 (mul_pos hc hc).le
        linarith
    · right
      refine ⟨hB1, ?_⟩
      rw [p2, e, ix]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show B + ((S : ℤ) - 4 * k) = B0 + 2 * (i : ℤ) + ((S : ℤ) - 2 - 4 * k) by linarith, eC, eB]
      rw [e] at hB2
      obtain ⟨s1, s2, s3, s4⟩ := site i hB2
      cases i with
      | zero =>
        rw [hU, Nat.cast_mul, stG_cast hs]
        have b1 := (stT_bounds s1 (show B0 + 2 * 0 ≤ V by omega)).1
        have g0 : 0 ≤ rG S (B0 + C0) := by
          have : (S : ℝ) ≤ B0 + C0 := by exact_mod_cast hs
          exact mul_nonneg (by positivity) (by linarith)
        have := mul_le_mul_of_nonneg_left b1 g0
        simpa using this
      | succ j =>
        have hx : ex = false := by
          by_contra hx
          rw [Bool.not_eq_false] at hx
          refine hB1 (hst hx B (by push_cast at e; omega) ?_)
          rw [e]; exact hB2
        have := (hUW j (by omega)).2 hx (by omega) (by omega)
        rw [show (((B0 + 2 * (j + 1) : ℕ) : ℝ)) = ((B0 + 2 * j : ℕ) : ℝ) + 2 by push_cast; ring,
          show ((B0 + 2 * j : ℕ) : ℝ) + 2 + ((C0 + 2 * (j + 1) : ℕ) : ℝ) =
            ((B0 + 2 * j : ℕ) : ℝ) + ((C0 + 2 * j : ℕ) : ℝ) + 4 by push_cast; ring]
        exact this
  · intro B hB1 _
    obtain ⟨j, hj, rfl⟩ := hB _ hB1
    have q2 := (L _ hB1).2.2.2
    rw [show B0 + 2 * (j : ℤ) + ((S : ℤ) - 2 - 4 * k) + 2 = B0 + 2 * (j : ℤ) + (S - 4 * k) by ring, eC, eB] at q2
    obtain ⟨s1, s2, s3, s4⟩ := site j hB1
    obtain ⟨-, w2, -⟩ := (hUW j hj).1 s1 s2 s3 s4
    rw [ix, q2, ← mul_add]
    exact (mul_pos (by positivity) w2).le
  · rw [key]; positivity
  · intro B hB1 hB2
    have hs1 := mem_gridSite.1 hB1
    dsimp only at hs1
    have := gridX_mul_gridD_plaquette S a₂ a₃ a₄ a₅ (t := (B, B + ((S : ℤ) - 2 - 4 * k))) (by dsimp only; omega)
      (by dsimp only; omega)
    dsimp only at this ⊢
    rw [show B + ((S : ℤ) - 2 - 4 * k) + 2 = B + (S - 4 * k) by ring] at this
    rw [show B + 2 + ((S : ℤ) - 4 * k - 4) = B + (S - 2 - 4 * k) by ring,
      show B + 2 + ((S : ℤ) - 4 * k - 2) = B + (S - 4 * k) by ring]
    have e1 : gridF (S / 2) (((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ)) / 2 - 1 / 2) = f / 4 := by
      rw [hfr B]; unfold gridF; ring
    have e2 : gridF (S / 2) (((B : ℝ) - ((B + ((S : ℤ) - 2 - 4 * k) : ℤ) : ℝ)) / 2 + 1 / 2) = g / 4 := by
      rw [hgr B]; unfold gridF; ring
    rw [e1, e2] at this
    rw [div_mul_eq_mul_div, eq_div_iff hf0'.ne']
    linarith
  · intro B hB1
    obtain ⟨l1, l2, l3, l4⟩ := L _ hB1
    rw [show B + 2 + ((S : ℤ) - 4 * k - 4) = B + (S - 2 - 4 * k) by ring,
      show B + ((S : ℤ) - 4 * k - 2) = B + (S - 2 - 4 * k) by ring,
      show B - 2 + 2 = B by ring, show B - 2 + ((S : ℤ) - 4 * k) = B + (S - 2 - 4 * k) by ring,
      show B + ((S : ℤ) - 4 * k) = B + (S - 2 - 4 * k) + 2 by ring, l1, l2, l3, l4]
    unfold rLam
    refine le_of_eq ?_
    field_simp
    ring
  · intro B hB1
    obtain ⟨j, hj, rfl⟩ := hB _ hB1
    obtain ⟨s1, s2, s3, s4⟩ := site j hB1
    obtain ⟨w1, -, -⟩ := (hUW j hj).1 s1 s2 s3 s4
    rw [ix, key, eC, eB]
    push_cast at w1 ⊢
    generalize rLam S V m N M _ _ = Λ at w1 ⊢
    generalize ((an * bd * f - bn * ad * g : ℕ) : ℝ) = K2 at w1 ⊢
    have e : K2 / (ad * bd * f) * (f / 1024 * U j - f / 1024 * W j) - bn / bd * (g / 1024 * Λ) =
        (K2 * (U j - W j) - bn * ad * g * Λ) / (1024 * (ad * bd)) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hlam (mul_pos had' hbd').le
    linarith

end VolumeGap
