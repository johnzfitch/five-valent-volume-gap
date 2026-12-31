/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: what the tests of the second chain and of the first chain with
`N = n + s - 1` prove.
-/
import VolumeGap.EqualWeightsBoxSound

namespace VolumeGap

/-- The coefficient of `κ` in `rowF`. -/
noncomputable def rowH (a K v C Q T : ℝ) : ℝ :=
  2 * a * K * v * (v - C) ^ 2 * (v + C) / C +
    v * (a * K + 4 * C + 8) * ((v - C) * ((v - C) * (v + C) - Q) + 2 * Q) - Q * T

/-- The value of `x` on a line. -/
noncomputable def lineV (C k : ℝ) : Option (ℤ × ℤ) → ℝ
  | none => 0
  | some e => e.1 * C - e.2 - k / C

lemma onLine_lineV (C k : ℝ) (e : Option (ℤ × ℤ)) : OnLine C k (lineV C k e) e := by cases e <;> rfl

lemma ediv_add_one_ge {x y : ℤ} (hy : 0 < y) : (x : ℝ) / y ≤ ((x / y + 1 : ℤ) : ℝ) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hy']
  exact_mod_cast (Int.lt_ediv_add_one_mul_self x hy).le

section
variable {v0 v1 C0 C1 A0 A1 : ℤ} {v C : ℝ} {a K : ℤ}

lemma segT_row (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {s s' kk0 kk1 H t p : ℤ} {ls : List ℤ}
    {Q T y : ℝ} {lines : List (Option (ℤ × ℤ))} (hl : ∀ l ∈ p :: ls, 0 ≤ l) (hls : ls ≠ [])
    (h0 : (kk0 : ℝ) ≤ (C - s) ^ 2) (h1 : (C - s) ^ 2 ≤ kk1)
    (hs : (C - s) ^ 2 ≤ C * (C - s')) (hH : (H : ℝ) ≤ rowH a K v C Q T) (hT : T ≤ t)
    (hc : segT (cornerB a K s' v0 v1 C0 C1 A0 A1 kk0 kk1 H t) lines (p :: ls) = true)
    (hp : (p : ℝ) ≤ y) (hy : y ≤ ((p :: ls).getLast (by simp) : ℤ)) :
    ∃ e ∈ lines, 0 ≤ rowF a K v C Q T (lineV C (y * (C - s) ^ 2) e) (y * (C - s) ^ 2) := by
  obtain ⟨p', q', e, he, m1, m2, a1, a2, a3, a4⟩ := segT_sound hc hp hy hls
  refine ⟨e, he, rowF_line (x := fun k => lineV C k e) (fun k => onLine_lineV C k e) (sq_nonneg _) ?_ ?_ a1 a2⟩
  · exact cornerB_sound b ha hK (hl _ m1) h0 h1 hs hH hT a3 (onLine_lineV _ _ _)
  · exact cornerB_sound b ha hK (hl _ m2) h0 h1 hs hH hT a4 (onLine_lineV _ _ _)

/-- `rowH` from bounds of its parts. -/
lemma rowH_ge (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {Q T E' : ℝ} {E Q1 t : ℤ}
    (hE : (E : ℝ) ≤ v * (a * K + 4 * C + 8) * E')
    (hE' : E' = (v - C) * ((v - C) * (v + C) - Q) + 2 * Q) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Q1) (hT0 : 0 ≤ T) (hT : T ≤ t) :
    ((headZ a K v0 C0 C1 A0 + E - Q1 * t : ℤ) : ℝ) ≤ rowH a K v C Q T := by
  have e1 := head_le b ha hK
  have e2 : Q * T ≤ Q1 * t := mul_le_mul hQ hT hT0 (hQ0.trans hQ)
  unfold rowH headZ
  rw [← hE']
  push_cast at e1 ⊢
  linarith

end

theorem near_test {h G a K : ℤ} {f V0 V1 : ℕ} (hh : 0 ≤ h) (hG : 0 ≤ G) (ha : 0 ≤ a) (hK : 0 < K) (hV : 2 ≤ V0)
    (hc : cover (nearB h G a K) f V0 V1 2 V1 = true) {v C : ℕ} (h1 : V0 ≤ v) (h2 : v ≤ V1) (h3 : 2 ≤ C)
    (h4 : C + 2 ≤ v) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 10) :
    ∃ e ∈ [none, some ((8 : ℤ), (0 : ℤ))], 0 ≤ rowF a K v C (((v : ℝ) - C) * (v + C + 2 * h))
      (32 * K * (G * v + 1000 * (C * C)) / (1000 * (v - 1))) (lineV C (y * (C : ℝ) ^ 2) e) (y * (C : ℝ) ^ 2) := by
  obtain ⟨w0, w1, D0, D1, x0, x1, x2, x3, x4, x5, ht⟩ := cover_sound hc h1 h2 h3 (by omega) h4
  have b := inBox_of x1 x2 x4 x5 h4 x3
  simp only [nearB, fI_eq, boxT_eq] at ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := id b
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hw0 : (2 : ℤ) ≤ w0 := by exact_mod_cast hV.trans x0
  have hw0' : (2 : ℝ) ≤ ((w0 : ℤ) : ℝ) := by exact_mod_cast hw0
  have hA : 0 < (v : ℝ) - C := by linarith
  have hC : 0 < (C : ℝ) := by linarith
  have hv : 0 < (v : ℝ) := by linarith
  have hv1 : 0 < (v : ℝ) - 1 := by linarith
  set T : ℝ := 32 * K * (G * v + 1000 * (C * C)) / (1000 * (v - 1)) with hTd
  have hT0 : 0 ≤ T := by positivity
  have hT : T ≤ ((32 * K * (G * w1 + 1000 * (D1 * D1)) / (1000 * (w0 - 1)) + 1 : ℤ) : ℝ) := by
    refine le_trans ?_ (ediv_add_one_ge (by linarith))
    have : (0 : ℝ) < ((w0 : ℤ) : ℝ) - 1 := by linarith
    push_cast at this b2 b4 b1 ⊢
    rw [hTd]
    gcongr
  have hH := rowH_ge b ha hK (Q := ((v : ℝ) - C) * (v + C + 2 * h)) (T := T)
    (E' := 2 * ((v : ℝ) - C) * (v + C - h * (v - C - 2)))
    (E := lmZ (w0 * (a * K + 4 * D0 + 8)) (w1 * (a * K + 4 * D1 + 8))
      (lmZ (2 * lowA w0 D1) (2 * (w1 - D0)) (w0 + D0 - h * (w1 - D0 - 2))))
    (Q1 := (w1 - D0) * (w1 + D1 + 2 * h)) ?_ (by ring) (by positivity) ?_ hT0 hT
  · have := segT_row b ha hK (s := 0) (s' := 0) (y := y) (by decide) (by decide) (by push_cast at b3 ⊢; nlinarith)
      (by push_cast at b4 ⊢; nlinarith) (by push_cast; nlinarith) hH hT ht (by simpa using hy0) (by simpa using hy)
    simpa using this
  · refine lmZ_le (by positivity) ?_ ?_ (lmZ_le (by positivity) ?_ ?_ ?_)
    · push_cast at b1 b3 b9 b8 ⊢; gcongr
    · push_cast at b2 b4 ⊢; gcongr
    · push_cast; linarith
    · push_cast at b6 ⊢; linarith
    · push_cast at b1 b3 b6 ⊢
      have := mul_le_mul_of_nonneg_left (show (v : ℝ) - C - 2 ≤ w1 - D0 - 2 by linarith) hh'
      linarith
  · push_cast at b2 b4 b6 ⊢
    have : (0 : ℝ) ≤ (w1 : ℝ) - D0 := by linarith
    gcongr

theorem long_test {s s' G z a K : ℤ} {f V0 V1 : ℕ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4)
    (hs : ∀ x : ℝ, 4 ≤ x → (x - s) ^ 2 ≤ x * (x - s')) (hG : 0 ≤ G)
    (hz : 0 < z) (ha : 0 ≤ a) (hK : 0 < K)
    (hc : cover (longB s s' G z a K) f V0 V1 4 V1 = true) {v C : ℕ} (h1 : V0 ≤ v) (h2 : v ≤ V1) (h3 : 4 ≤ C)
    (h4 : C + 2 ≤ v) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 8) :
    ∃ e ∈ [none, some ((5 : ℤ), (0 : ℤ)), some (8, 48)], 0 ≤ rowF a K v C (((v : ℝ) - C) * (v + C) + 4 * C - 4)
      (32 * K * G * (4 * v + z) / (1000 * z)) (lineV C (y * ((C : ℝ) - s) ^ 2) e) (y * ((C : ℝ) - s) ^ 2) := by
  obtain ⟨w0, w1, D0, D1, x0, x1, x2, x3, x4, x5, ht⟩ := cover_sound hc h1 h2 h3 (by omega) h4
  have b := inBox_of x1 x2 x4 x5 h4 (by omega)
  simp only [longB, fI_eq, boxT_eq] at ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := id b
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hs4' : (s : ℝ) ≤ 4 := by exact_mod_cast hs4
  have hD4 : (4 : ℝ) ≤ ((D0 : ℤ) : ℝ) := by exact_mod_cast x3
  have hA : 0 < (v : ℝ) - C := by linarith
  have hC : 4 ≤ (C : ℝ) := by linarith
  have hv : 0 < (v : ℝ) := by linarith
  set T : ℝ := 32 * K * G * (4 * v + z) / (1000 * z) with hTd
  have hT0 : 0 ≤ T := by positivity
  have hT : T ≤ ((32 * K * G * (4 * w1 + z) / (1000 * z) + 1 : ℤ) : ℝ) := by
    refine le_trans ?_ (ediv_add_one_ge (by linarith))
    push_cast at b2 ⊢
    rw [hTd]
    gcongr
  have hE0 : 0 ≤ 2 * (((v : ℝ) - C) * (v - C + 2) + 4 * C - 4) := by nlinarith
  have hH := rowH_ge b ha hK (Q := ((v : ℝ) - C) * (v + C) + 4 * C - 4) (T := T)
    (E' := 2 * (((v : ℝ) - C) * (v - C + 2) + 4 * C - 4))
    (E := w0 * (a * K + 4 * D0 + 8) * (2 * (lowA w0 D1 * (lowA w0 D1 + 2) + 4 * D0 - 4)))
    (Q1 := (w1 - D0) * (w1 + D1) + 4 * D1 - 4) ?_ (by ring) (by nlinarith) ?_ hT0 hT
  · have := segT_row b ha hK (s := s) (s' := s') (y := y) (by decide) (by decide)
      (by push_cast at b3 hD4 ⊢; nlinarith) (by push_cast at b4 ⊢; nlinarith) (hs _ hC) hH hT ht
      (by simpa using hy0) (by simpa using hy)
    exact this
  · have hA0 : (0 : ℝ) ≤ ((lowA w0 D1 : ℤ) : ℝ) := by linarith
    have e1 : ((lowA w0 D1 : ℤ) : ℝ) * (((lowA w0 D1 : ℤ) : ℝ) + 2) ≤ ((v : ℝ) - C) * (v - C + 2) := by gcongr
    push_cast at b1 b3 b9 b8 hD4 ⊢
    have e2 : 2 * (((lowA w0 D1 : ℤ) : ℝ) * (((lowA w0 D1 : ℤ) : ℝ) + 2) + 4 * D0 - 4) ≤
        2 * (((v : ℝ) - C) * (v - C + 2) + 4 * C - 4) := by linarith
    refine mul_le_mul (by gcongr) e2 ?_ (by positivity)
    have : 0 ≤ ((lowA w0 D1 : ℤ) : ℝ) * (((lowA w0 D1 : ℤ) : ℝ) + 2) := by positivity
    linarith
  · push_cast at b2 b4 b6 ⊢
    have : (0 : ℝ) ≤ (w1 : ℝ) - D0 := by linarith
    have e1 : ((v : ℝ) - C) * (v + C) ≤ (w1 - D0) * (w1 + D1) := by gcongr
    linarith

end VolumeGap
