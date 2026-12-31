/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the integer checker on boxes proves the inequality of the row weights.
-/
import VolumeGap.EqualWeightsBoxCode

namespace VolumeGap

/-- The lower bound of `K (v² - C²) x` for a line at a corner. -/
noncomputable def lineX (C0 C1 s' S0 S1 l : ℤ) : Option (ℤ × ℤ) → ℤ
  | none => 0
  | some e => lmZ S0 S1 (lmZ C0 C1 (e.1 - l) - e.2 + l * s')

/-- The test of a corner. -/
noncomputable def cornerB (a K s' v0 v1 C0 C1 A0 A1 kk0 kk1 H t l : ℤ) (e : Option (ℤ × ℤ)) : Bool :=
  nnB (rowLo K (l * kk0) (l * kk1) (v0 * A0 * (a * K + 4 * C0)) (v1 * A1 * (a * K + 4 * C1)) H
    (lineX C0 C1 s' (K * A0 * (v0 + C0)) (K * A1 * (v1 + C1)) l e) (v1 * (A1 - 2) * (a * K + 4 * C1 + 8) + t))

lemma boxT_eq (a K s' v0 v1 C0 C1 A0 A1 kk0 kk1 : ℤ) (k : (ℤ → ℤ → ℤ → Option (ℤ × ℤ) → Bool) → Bool) :
    boxT a K s' v0 v1 C0 C1 A0 A1 kk0 kk1 k = k (cornerB a K s' v0 v1 C0 C1 A0 A1 kk0 kk1) := by
  unfold boxT
  simp only [fI_eq]
  congr 1
  funext H t l e
  rcases e with _ | e
  · simp only [corner, fI_eq, cornerB, lineX, rowLo, mul_assoc]
  · simp only [corner, fI_eq, cornerB, lineX, rowLo, lineD, mul_assoc]

section
variable {v0 v1 C0 C1 A0 A1 : ℤ} {v C : ℝ} {a K : ℤ}

/-- `x` is a value of the line `e` at `k`. -/
def OnLine (C k x : ℝ) : Option (ℤ × ℤ) → Prop
  | none => x = 0
  | some e => x = e.1 * C - e.2 - k / C

lemma cornerB_sound (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {s s' kk0 kk1 H t l : ℤ}
    {h T x : ℝ} {e : Option (ℤ × ℤ)} (hl : 0 ≤ l) (h0 : (kk0 : ℝ) ≤ (C - s) ^ 2) (h1 : (C - s) ^ 2 ≤ kk1)
    (hs : (C - s) ^ 2 ≤ C * (C - s')) (hH : (H : ℝ) ≤ h) (hT : T ≤ t)
    (hc : cornerB a K s' v0 v1 C0 C1 A0 A1 kk0 kk1 H t l e = true) (hx : OnLine C (l * (C - s) ^ 2) x e) :
    0 ≤ l * (C - s) ^ 2 * K * h + 2 * (v * (v - C) * (a * K + 4 * C)) *
      (K * ((v - C) * (v + C)) * x - 2 * (v * (v - C - 2) * (a * K + 4 * C + 8) + T)) := by
  have hl' : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hC : 0 < C := by linarith [b.lC0, b.hC]
  have hX : ((lineX C0 C1 s' (K * A0 * (v0 + C0)) (K * A1 * (v1 + C1)) l e : ℤ) : ℝ) ≤
      K * ((v - C) * (v + C)) * x := by
    rcases e with _ | e
    · rw [show x = 0 from hx]; simp [lineX]
    · refine lineX_le b hK ?_
      rw [show x = e.1 * C - e.2 - l * (C - s) ^ 2 / C from hx]
      have e1 := lmZ_le (a0 := C0) (a1 := C1) (x := e.1 - l) (a := C) (y := e.1 - l) hC.le b.lC0 b.lC1
        (by push_cast; exact le_rfl)
      have e2 : l * (C - s) ^ 2 / C ≤ l * (C - s') := by
        rw [div_le_iff₀ hC]; nlinarith [mul_le_mul_of_nonneg_left hs hl']
      push_cast
      nlinarith
  have hR : v * (v - C - 2) * (a * K + 4 * C + 8) + T ≤ ((v1 * (A1 - 2) * (a * K + 4 * C1 + 8) + t : ℤ) : ℝ) := by
    have := next_le b ha hK
    push_cast at this ⊢
    linarith
  have key := rowLo_le b ha hK (k0 := l * kk0) (k1 := l * kk1) (k := l * (C - s) ^ 2) (by positivity)
    (by push_cast; gcongr) (by push_cast; gcongr) hH hX hR
  refine le_trans ?_ key
  exact_mod_cast nnB_iff.1 hc

end

lemma segT_sound {f : ℤ → Option (ℤ × ℤ) → Bool} {lines : List (Option (ℤ × ℤ))} {y : ℝ} :
    ∀ {ls : List ℤ} {p : ℤ}, segT f lines (p :: ls) = true → (p : ℝ) ≤ y → y ≤ ((p :: ls).getLast (by simp) : ℤ) →
      ls ≠ [] → ∃ p' q' : ℤ, ∃ e ∈ lines, p' ∈ p :: ls ∧ q' ∈ p :: ls ∧ (p' : ℝ) ≤ y ∧ y ≤ q' ∧ f p' e = true ∧
        f q' e = true := by
  intro ls
  induction ls with
  | nil => intro p _ _ _ h; exact absurd rfl h
  | cons q r ih =>
    intro p h hp hy _
    have h' : ((lines.any fun e => and (f p e) (f q e)) && segT f lines (q :: r)) = true := h
    rw [Bool.and_eq_true, List.any_eq_true] at h'
    obtain ⟨⟨e, he, h1⟩, h2⟩ := h'
    rw [Bool.and_eq_true] at h1
    rcases le_total y q with hq | hq
    · exact ⟨p, q, e, he, by simp, by simp, hp, hq, h1.1, h1.2⟩
    · by_cases hr : r = []
      · subst hr
        have : y ≤ q := by simpa using hy
        exact ⟨p, q, e, he, by simp, by simp, hp, this, h1.1, h1.2⟩
      · obtain ⟨p', q', e', a1, a2, a3, a4⟩ := ih h2 hq (by simpa using hy) hr
        exact ⟨p', q', e', a1, List.mem_cons_of_mem _ a2, List.mem_cons_of_mem _ a3, a4⟩

/-- The row polynomial on a line is affine in `k`. -/
lemma rowF_line {a K v C Q T D : ℝ} {e : Option (ℤ × ℤ)} {x : ℝ → ℝ} (hx : ∀ k, OnLine C k (x k) e) {p q y : ℝ}
    (hD : 0 ≤ D) (h0 : 0 ≤ rowF a K v C Q T (x (p * D)) (p * D)) (h1 : 0 ≤ rowF a K v C Q T (x (q * D)) (q * D))
    (hp : p ≤ y) (hq : y ≤ q) : 0 ≤ rowF a K v C Q T (x (y * D)) (y * D) := by
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ, ∀ k, rowF a K v C Q T (x k) k = α + β * k := by
    rcases e with _ | e
    · refine ⟨rowF a K v C Q T 0 0, rowF a K v C Q T 0 1 - rowF a K v C Q T 0 0, fun k => ?_⟩
      rw [show x k = 0 from hx k]; unfold rowF; ring
    · refine ⟨rowF a K v C Q T (e.1 * C - e.2) 0,
        rowF a K v C Q T (e.1 * C - e.2 - 1 / C) 1 - rowF a K v C Q T (e.1 * C - e.2) 0, fun k => ?_⟩
      rw [show x k = e.1 * C - e.2 - k / C from hx k]; unfold rowF; ring
  rw [hαβ] at h0 h1 ⊢
  exact affine_nonneg h0 h1 (mul_le_mul_of_nonneg_right hp hD) (mul_le_mul_of_nonneg_right hq hD)

theorem cover_sound {T : ℤ → ℤ → ℤ → ℤ → Bool} : ∀ {f v0 v1 C0 C1 : ℕ}, cover T f v0 v1 C0 C1 = true →
    ∀ {v C : ℕ}, v0 ≤ v → v ≤ v1 → C0 ≤ C → C ≤ C1 → C + 2 ≤ v →
      ∃ w0 w1 D0 D1 : ℕ, v0 ≤ w0 ∧ w0 ≤ v ∧ v ≤ w1 ∧ C0 ≤ D0 ∧ D0 ≤ C ∧ C ≤ D1 ∧ T w0 w1 D0 D1 = true := by
  intro f
  induction f with
  | zero => intro v0 v1 C0 C1 h; exact absurd h (by simp [cover])
  | succ f ih =>
    intro v0 v1 C0 C1 h v C h1 h2 h3 h4 h5
    have h' : cond (Nat.ble v1 (C0 + 1)) true (
      fN (min C1 (v1 - 2)) fun C1 =>
      cond (T (Int.ofNat v0) (Int.ofNat v1) (Int.ofNat C0) (Int.ofNat C1)) true <|
      cond (and (Nat.blt C0 C1) (or (Nat.ble v1 v0) (Nat.ble ((v1 - v0) * C0) ((C1 - C0) * v0))))
        (fN ((C0 + C1) / 2) fun m => and (cover T f v0 v1 C0 m) (fN (m + 1) fun m' => cover T f v0 v1 m' C1))
        (cond (Nat.blt v0 v1)
          (fN ((v0 + v1) / 2) fun m => and (cover T f v0 m C0 C1) (fN (m + 1) fun m' => cover T f m' v1 C0 C1))
          false)) = true := h
    simp only [fN_eq] at h'
    have n0 : Nat.ble v1 (C0 + 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    rw [n0, cond_false] at h'
    have h6 : C ≤ min C1 (v1 - 2) := by omega
    generalize min C1 (v1 - 2) = E at h' h6
    by_cases c1 : T (Int.ofNat v0) (Int.ofNat v1) (Int.ofNat C0) (Int.ofNat E) = true
    · exact ⟨v0, v1, C0, E, le_rfl, h1, h2, le_rfl, h3, h6, c1⟩
    rw [Bool.not_eq_true] at c1
    rw [c1, cond_false] at h'
    cases c2 : (and (Nat.blt C0 E) (or (Nat.ble v1 v0) (Nat.ble ((v1 - v0) * C0) ((E - C0) * v0))))
    · rw [c2, cond_false] at h'
      cases c3 : Nat.blt v0 v1
      · rw [c3, cond_false] at h'; exact absurd h' (by simp)
      · rw [c3, cond_true, Bool.and_eq_true] at h'
        rcases le_or_gt v ((v0 + v1) / 2) with hv | hv
        · exact ih h'.1 h1 hv h3 h6 h5
        · obtain ⟨w0, w1, D0, D1, x0, x1⟩ := ih h'.2 hv h2 h3 h6 h5
          exact ⟨w0, w1, D0, D1, by omega, x1⟩
    · rw [c2, cond_true, Bool.and_eq_true] at h'
      rcases le_or_gt C ((C0 + E) / 2) with hv | hv
      · exact ih h'.1 h1 h2 h3 hv h5
      · obtain ⟨w0, w1, D0, D1, x0, x1, x2, x3, x4⟩ := ih h'.2 h1 h2 hv h6 h5
        exact ⟨w0, w1, D0, D1, x0, x1, x2, by omega, x4⟩

lemma lowA_spec {v0 C1 : ℤ} {v C : ℝ} (h0 : (v0 : ℝ) ≤ v) (h1 : C ≤ C1) (h : 2 ≤ v - C) :
    ((lowA v0 C1 : ℤ) : ℝ) ≤ v - C ∧ 2 ≤ ((lowA v0 C1 : ℤ) : ℝ) := by
  unfold lowA
  rcases hz : v0 - C1 - 2 with n | n
  · have e : (v0 : ℝ) - C1 - 2 = n := by
      have : v0 - C1 - 2 = (n : ℤ) := hz
      exact_mod_cast this
    show ((Int.ofNat n + 2 : ℤ) : ℝ) ≤ _ ∧ 2 ≤ ((Int.ofNat n + 2 : ℤ) : ℝ)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    constructor
    · have : ((Int.ofNat n : ℤ) : ℝ) = n := by simp
      rw [this]; linarith
    · have : ((Int.ofNat n : ℤ) : ℝ) = n := by simp
      rw [this]; linarith
  · show ((2 : ℤ) : ℝ) ≤ _ ∧ 2 ≤ ((2 : ℤ) : ℝ)
    push_cast
    exact ⟨h, le_rfl⟩

/-- The box of a test. -/
lemma inBox_of {w0 w1 D0 D1 v C : ℕ} (h1 : w0 ≤ v) (h2 : v ≤ w1) (h3 : D0 ≤ C) (h4 : C ≤ D1) (h5 : C + 2 ≤ v)
    (h6 : 2 ≤ D0) : InBox w0 w1 D0 D1 (lowA w0 D1) (w1 - D0) v C := by
  have h5' : (C : ℝ) + 2 ≤ v := by exact_mod_cast h5
  have h1' : (w0 : ℝ) ≤ v := by exact_mod_cast h1
  have h2' : (v : ℝ) ≤ w1 := by exact_mod_cast h2
  have h3' : (D0 : ℝ) ≤ C := by exact_mod_cast h3
  have h4' : (C : ℝ) ≤ D1 := by exact_mod_cast h4
  obtain ⟨a1, a2⟩ := lowA_spec (v0 := w0) (C1 := D1) (v := v) (C := C) (by push_cast; exact h1') (by push_cast; exact h4')
    (by linarith)
  exact ⟨by push_cast; exact h1', by push_cast; exact h2', by push_cast; exact h3', by push_cast; exact h4', a1,
    by push_cast; linarith, a2, by push_cast; exact_mod_cast h6, by push_cast; positivity⟩

end VolumeGap
