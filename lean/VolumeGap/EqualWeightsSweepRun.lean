/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: a successful run of the checker gives weights of a chain.
-/
import VolumeGap.EqualWeightsSweepCode

namespace VolumeGap

section
variable {ex : Bool} {nd qn qd pn pd : ℤ → ℤ} {last : ℤ}

lemma runS_sound : ∀ {f : ℕ} {B u : ℤ}, runS ex nd qn qd pn pd last f B u = true →
    ∃ F : ℕ → ℤ, F 0 = u ∧ ∀ i : ℕ, B + 2 * i ≤ last →
      0 < qn (B + 2 * i) + qd (B + 2 * i) * (F i - nd (B + 2 * i)) ∧ (ex = true ∨ 0 < F i - nd (B + 2 * i)) ∧
      (B + 2 * i + 2 ≤ last → F (i + 1) = (F i - nd (B + 2 * i)) * pn (B + 2 * i) * qd (B + 2 * i) /
        (pd (B + 2 * i) * (qn (B + 2 * i) + qd (B + 2 * i) * (F i - nd (B + 2 * i))))) := by
  intro f
  induction f with
  | zero => intro B u h; exact absurd h (by simp [runS])
  | succ f ih =>
    intro B u h
    have h' : (fI (u - nd B) fun w => fI (qd B) fun d => fI (qn B + d * w) fun D =>
      and (posB D) (and (or ex (posB w)) (cond (nnB (last - B - 2))
        (fI (w * pn B * d / (pd B * D)) fun u' => fI (B + 2) fun B' => runS ex nd qn qd pn pd last f B' u') true))) =
          true := h
    simp only [fI_eq, Bool.and_eq_true, Bool.or_eq_true, posB_iff] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    cases hc : nnB (last - B - 2)
    · have hl : ¬0 ≤ last - B - 2 := fun h0 => by rw [nnB_iff.2 h0] at hc; exact absurd hc (by simp)
      refine ⟨fun _ => u, rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨h1, h2, fun h0 => absurd (by omega) hl⟩
    · rw [hc, Bool.cond_true] at h3
      obtain ⟨F, F0, hF⟩ := ih h3
      refine ⟨fun i => Nat.casesOn i u F, rfl, fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨h1, h2, fun _ => F0⟩
      | succ i =>
        have e : B + 2 * ((i + 1 : ℕ) : ℤ) = B + 2 + 2 * i := by push_cast; ring
        rw [e] at hi ⊢
        exact hF i hi

/-- The weights from a run. `q`, `p` are the squares of the links; with `ex` they are the ones of the run. -/
theorem run_links {f : ℕ} {B0 u0 : ℤ} (hrun : runS ex nd qn qd pn pd last f B0 u0 = true) {Col : ℤ → Prop}
    {q p : ℤ → ℝ} (hcol : ∀ B, Col B → ∃ i : ℕ, B = B0 + 2 * i ∧ B ≤ last)
    (hqd : ∀ B, B0 ≤ B → 0 < qd B) (hpd : ∀ B, B0 ≤ B → 0 < pd B) (hqn : ∀ B, B0 ≤ B → B ≤ last → 0 ≤ qn B)
    (hq0 : ∀ B, Col B → 0 ≤ q B ∧ 64 * q B ≤ qn B / qd B)
    (hex : ex = true → (∀ B, Col B → 64 * q B = qn B / qd B) ∧ ∀ i : ℕ, Col (B0 + 2 * i + 2) → Col (B0 + 2 * i))
    (hp : ∀ B, B0 ≤ B → Col (B + 2) → 64 * p B = pn B / pd B ∧ 0 ≤ p B)
    (hp0 : Col B0 → (u0 : ℝ) ≤ 64 * p (B0 - 2)) :
    ∃ u w : ℝ → ℝ,
      (∀ B, Col (B + 2) → (Col B ∧ 0 < q B + w (B / 2) ∧ u (B / 2 + 1) * (q B + w (B / 2)) ≤ w (B / 2) * p B) ∨
        (¬Col B ∧ u (B / 2 + 1) ≤ p B ∧ (B + 2 = B0 → u (B / 2 + 1) = u0 / 64))) ∧
      (∀ B, Col B → 0 < q B + w (B / 2)) ∧ ∀ B : ℤ, Col B → u (B / 2) - w (B / 2) = nd B / 64 := by
  obtain ⟨F, F0, hF⟩ := runS_sound hrun
  have key : ∀ i : ℕ, B0 + 2 * (i : ℤ) ≤ last → ((B0 + 2 * i - B0) / 2).toNat = i := fun i _ => by omega
  have fl : ∀ B : ℤ, ⌊2 * ((B : ℝ) / 2)⌋ = B := fun B => by
    rw [show 2 * ((B : ℝ) / 2) = (B : ℝ) by ring, Int.floor_intCast]
  have fl' : ∀ B : ℤ, ⌊2 * ((B : ℝ) / 2 + 1)⌋ = B + 2 := fun B => by
    rw [show 2 * ((B : ℝ) / 2 + 1) = ((B + 2 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  refine ⟨fun x => (F ((⌊2 * x⌋ - B0) / 2).toNat : ℝ) / 64,
    fun x => ((F ((⌊2 * x⌋ - B0) / 2).toNat : ℝ) - nd ⌊2 * x⌋) / 64, ?_, ?_, ?_⟩
  · -- the links
    have pos : ∀ B, Col B → 0 < q B + ((F ((B - B0) / 2).toNat : ℝ) - nd B) / 64 := by
      intro B hB
      obtain ⟨i, rfl, hl⟩ := hcol B hB
      rw [key i hl]
      obtain ⟨g1, g2, -⟩ := hF i hl
      have hd : (0 : ℝ) < qd (B0 + 2 * i) := by exact_mod_cast hqd _ (by omega)
      cases hx : ex
      · have : (0 : ℝ) < F i - nd (B0 + 2 * i) := by
          rcases g2 with g2 | g2
          · rw [hx] at g2; exact absurd g2 (by simp)
          · exact_mod_cast g2
        have := (hq0 _ hB).1
        linarith
      · have h1 := (hex hx).1 _ hB
        have g1' : (0 : ℝ) < qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)) := by exact_mod_cast g1
        have : 64 * q (B0 + 2 * i) + ((F i : ℝ) - nd (B0 + 2 * i)) =
            (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i))) / qd (B0 + 2 * i) := by
          rw [h1]; field_simp
        have h3 : 0 < 64 * q (B0 + 2 * i) + ((F i : ℝ) - nd (B0 + 2 * i)) := by rw [this]; positivity
        linarith
    intro B hB2
    simp only [fl, fl']
    by_cases hB : Col B
    · refine Or.inl ⟨hB, pos B hB, ?_⟩
      have p0 := pos B hB
      obtain ⟨i, rfl, hl⟩ := hcol B hB
      obtain ⟨i', hi', hl'⟩ := hcol _ hB2
      obtain ⟨hpe, hp1⟩ := hp _ (by omega) hB2
      rw [key i hl] at p0 ⊢
      rw [show ((B0 + 2 * (i : ℤ) + 2 - B0) / 2).toNat = i + 1 by omega]
      obtain ⟨g1, g2, g3⟩ := hF i hl
      rw [g3 (by omega)]
      have hd : (0 : ℝ) < qd (B0 + 2 * i) := by exact_mod_cast hqd _ (by omega)
      have hd' : (0 : ℝ) < pd (B0 + 2 * i) := by exact_mod_cast hpd _ (by omega)
      have hdZ : 0 < pd (B0 + 2 * i) := hpd _ (by omega)
      have g1' : (0 : ℝ) < qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)) := by exact_mod_cast g1
      have div := ediv_le_real (x := (F i - nd (B0 + 2 * i)) * pn (B0 + 2 * i) * qd (B0 + 2 * i))
        (y := pd (B0 + 2 * i) * (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)))) (mul_pos hdZ g1)
      have hqB := hq0 _ hB
      have hexB : ex = true → 64 * q (B0 + 2 * i) = qn (B0 + 2 * i) / qd (B0 + 2 * i) := fun h => (hex h).1 _ hB
      have hwB : ex = true ∨ (0 : ℝ) < F i - nd (B0 + 2 * i) := g2.imp id fun h => by exact_mod_cast h
      push_cast at div
      generalize ((((F i - nd (B0 + 2 * i)) * pn (B0 + 2 * i) * qd (B0 + 2 * i) /
        (pd (B0 + 2 * i) * (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i))))) : ℤ) : ℝ) = U at div ⊢
      generalize (F i : ℝ) - nd (B0 + 2 * i) = w at *
      generalize (qn (B0 + 2 * i) : ℝ) = Q at *
      generalize (qd (B0 + 2 * i) : ℝ) = d at *
      generalize (pn (B0 + 2 * i) : ℝ) = P at *
      generalize (pd (B0 + 2 * i) : ℝ) = d' at *
      generalize p (B0 + 2 * i) = p' at *
      generalize q (B0 + 2 * i) = q' at *
      have hP : P = 64 * p' * d' := by rw [hpe]; field_simp
      have eX : w * P * d / (d' * (Q + d * w)) = 64 * (w * p') * d / (Q + d * w) := by rw [hP]; field_simp
      rw [eX] at div
      rcases hwB with h | h
      · have hq := hexB h
        have e : q' + w / 64 = (Q + d * w) / (64 * d) := by
          have : q' = Q / d / 64 := by linarith
          rw [this]; field_simp
        have := mul_le_mul_of_nonneg_right div p0.le
        have e2 : 64 * (w * p') * d / (Q + d * w) * (q' + w / 64) = w * p' := by
          have hne := g1'.ne'
          rw [e]; generalize Q + d * w = D at hne ⊢; field_simp
        rw [e2] at this
        linarith
      · have h5 : q' + w / 64 ≤ (Q + d * w) / (64 * d) := by
          rw [show (Q + d * w) / (64 * d) = (Q / d + w) / 64 by field_simp]
          linarith [hqB.2]
        have h6 : 0 ≤ 64 * (w * p') * d / (Q + d * w) := by positivity
        have h7 := (mul_le_mul_of_nonneg_right div p0.le).trans (mul_le_mul_of_nonneg_left h5 h6)
        have e2 : 64 * (w * p') * d / (Q + d * w) * ((Q + d * w) / (64 * d)) = w * p' := by
          have hne := g1'.ne'
          generalize Q + d * w = D at hne ⊢; field_simp
        rw [e2] at h7
        linarith
    · refine Or.inr ⟨hB, ?_, fun h => by
        rw [h, show ((B0 - B0) / 2).toNat = 0 by simp, F0]⟩
      obtain ⟨i, hi, hl⟩ := hcol _ hB2
      rw [hi, show ((B0 + 2 * (i : ℤ) - B0) / 2).toNat = i by omega]
      cases i with
      | zero =>
        have hb : B = B0 - 2 := by push_cast at hi; omega
        rw [F0, hb]
        have : Col B0 := by rw [hb] at hB2; simpa using hB2
        linarith [hp0 this]
      | succ i =>
        have hb : B = B0 + 2 * i := by push_cast at hi; omega
        subst hb
        obtain ⟨g1, g2, g3⟩ := hF i (by omega)
        have hw : 0 < F i - nd (B0 + 2 * i) := by
          rcases g2 with g2 | g2
          · exact absurd ((hex g2).2 i hB2) hB
          · exact g2
        rw [g3 (by omega)]
        obtain ⟨hpe, hp1⟩ := hp _ (by omega) hB2
        have hd : (0 : ℝ) < qd (B0 + 2 * i) := by exact_mod_cast hqd _ (by omega)
        have hd' : (0 : ℝ) < pd (B0 + 2 * i) := by exact_mod_cast hpd _ (by omega)
        have hdZ : 0 < pd (B0 + 2 * i) := hpd _ (by omega)
        have hQ : (0 : ℝ) ≤ qn (B0 + 2 * i) := by exact_mod_cast hqn _ (by omega) (by omega)
        have hw' : (0 : ℝ) < F i - nd (B0 + 2 * i) := by exact_mod_cast hw
        have div := ediv_le_real (x := (F i - nd (B0 + 2 * i)) * pn (B0 + 2 * i) * qd (B0 + 2 * i))
          (y := pd (B0 + 2 * i) * (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)))) (mul_pos hdZ g1)
        push_cast at div
        have : (F i - nd (B0 + 2 * i) : ℝ) * pn (B0 + 2 * i) * qd (B0 + 2 * i) /
            (pd (B0 + 2 * i) * (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)))) ≤ 64 * p (B0 + 2 * i) := by
          have hP : (pn (B0 + 2 * i) : ℝ) = 64 * p (B0 + 2 * i) * pd (B0 + 2 * i) := by rw [hpe]; field_simp
          have : (0 : ℝ) < qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)) := by positivity
          rw [div_le_iff₀ (by positivity), hP]
          have h9 : 0 ≤ 64 * p (B0 + 2 * i) * pd (B0 + 2 * i) * qn (B0 + 2 * i) := by positivity
          nlinarith
        linarith
  · intro B hB
    simp only [fl]
    obtain ⟨i, rfl, hl⟩ := hcol B hB
    rw [key i hl]
    obtain ⟨g1, g2, -⟩ := hF i hl
    have hd : (0 : ℝ) < qd (B0 + 2 * i) := by exact_mod_cast hqd _ (by omega)
    cases hx : ex
    · have : (0 : ℝ) < F i - nd (B0 + 2 * i) := by
        rcases g2 with g2 | g2
        · rw [hx] at g2; exact absurd g2 (by simp)
        · exact_mod_cast g2
      have := (hq0 _ hB).1
      linarith
    · have h1 := (hex hx).1 _ hB
      have g1' : (0 : ℝ) < qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i)) := by exact_mod_cast g1
      have : 64 * q (B0 + 2 * i) + ((F i : ℝ) - nd (B0 + 2 * i)) =
          (qn (B0 + 2 * i) + qd (B0 + 2 * i) * (F i - nd (B0 + 2 * i))) / qd (B0 + 2 * i) := by
        rw [h1]; field_simp
      have h3 : 0 < 64 * q (B0 + 2 * i) + ((F i : ℝ) - nd (B0 + 2 * i)) := by rw [this]; positivity
      linarith
  · intro B hB
    simp only [fl]
    ring

end

end VolumeGap
