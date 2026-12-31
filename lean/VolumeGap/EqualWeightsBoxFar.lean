/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: what the test of the first chain proves when the first pair has the
larger sum. The difference `t` of the squares of the two sums enters as `16 t = 2 v (v - C) j`, `0 ≤ j ≤ 16`.
-/
import VolumeGap.EqualWeightsBoxTests

namespace VolumeGap

section
variable {v0 v1 C0 C1 A0 A1 : ℤ} {v C : ℝ} {a K : ℤ}

/-- The row polynomial with a separate coefficient of `κ`. -/
noncomputable def rowG (a K v C h T x k : ℝ) : ℝ :=
  k * K * h + 2 * (v * (v - C) * (a * K + 4 * C)) *
    (K * ((v - C) * (v + C)) * x - 2 * (v * (v - C - 2) * (a * K + 4 * C + 8) + T))

lemma rowG_line {a K v C h T D : ℝ} {e : Option (ℤ × ℤ)} {p q y : ℝ}
    (hD : 0 ≤ D) (h0 : 0 ≤ rowG a K v C h T (lineV C (p * D) e) (p * D))
    (h1 : 0 ≤ rowG a K v C h T (lineV C (q * D) e) (q * D))
    (hp : p ≤ y) (hq : y ≤ q) : 0 ≤ rowG a K v C h T (lineV C (y * D) e) (y * D) := by
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ, ∀ k, rowG a K v C h T (lineV C k e) k = α + β * k := by
    refine ⟨rowG a K v C h T (lineV C 0 e) 0,
      rowG a K v C h T (lineV C 1 e) 1 - rowG a K v C h T (lineV C 0 e) 0, fun k => ?_⟩
    rcases e with _ | e <;> simp only [rowG, lineV] <;> ring
  rw [hαβ] at h0 h1 ⊢
  exact affine_nonneg h0 h1 (mul_le_mul_of_nonneg_right hp hD) (mul_le_mul_of_nonneg_right hq hD)

/-- The coefficient of `κ` with the square of `j` replaced by a line below it. -/
noncomputable def farH (a K v C D t b p q j : ℝ) : ℝ :=
  2 * a * K * v * (v - C) ^ 2 * (v + C) / C +
    v * (a * K + 4 * C + 8) * ((v - C - 2) * D + 2 * ((v - C) * (v + C))) - ((v - C) * (v + C) - D) * t +
    (v * (a * K + 4 * C + 8) * (v - C - 2) * (2 * v * (v - C)) - b * ((v - C) * (v + C) - D)) * j / 16 +
    b * (2 * v * (v - C)) * (4 * (p + q) * j - (p + q) ^ 2) / 1024

lemma farH_le {a K v C D t b p q j : ℝ} (hv : 0 ≤ v) (hA : 0 ≤ v - C) (ht : 0 ≤ t) (hb : 0 ≤ b) (hj : 0 ≤ j) :
    farH a K v C D t b p q j ≤
      rowH a K v C ((v - C) * (v + C) - D - 2 * v * (v - C) * j / 16) (t + b * j / 16) := by
  have e : rowH a K v C ((v - C) * (v + C) - D - 2 * v * (v - C) * j / 16) (t + b * j / 16) -
      farH a K v C D t b p q j = v * (v - C) * j * t / 8 + v * (v - C) * b * (2 * j - (p + q)) ^ 2 / 512 := by
    unfold rowH farH; ring
  have : 0 ≤ v * (v - C) * j * t / 8 + v * (v - C) * b * (2 * j - (p + q)) ^ 2 / 512 := by positivity
  linarith

lemma far_pair (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {Hp Hq tp tq p q : ℤ} {D t β j y : ℝ}
    (hHp : (Hp : ℝ) ≤ farH a K v C D t β p q p) (hHq : (Hq : ℝ) ≤ farH a K v C D t β p q q)
    (hTp : t + β * p / 16 ≤ tp) (hTq : t + β * q / 16 ≤ tq)
    (ht : 0 ≤ t) (hb : 0 ≤ β) (hj : 0 ≤ j)
    (hc : segT (fun l e => and (cornerB a K 0 v0 v1 C0 C1 A0 A1 (C0 * C0) (C1 * C1) Hp tp l e)
      (cornerB a K 0 v0 v1 C0 C1 A0 A1 (C0 * C0) (C1 * C1) Hq tq l e)) [none, some (8, 0)] corners = true)
    (hy0 : 0 ≤ y) (hy : y ≤ 10) (hp : (p : ℝ) ≤ j) (hq : j ≤ q) :
    ∃ e ∈ [none, some ((8 : ℤ), (0 : ℤ))], 0 ≤ rowF a K v C ((v - C) * (v + C) - D - 2 * v * (v - C) * j / 16)
      (t + β * j / 16) (lineV C (y * C ^ 2) e) (y * C ^ 2) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := id b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hC : 0 < C := by linarith
  have hA : 0 ≤ v - C := by linarith
  have hv : 0 ≤ v := by linarith
  obtain ⟨p', q', e, he, m1, m2, a1, a2, a3, a4⟩ := segT_sound hc (by simpa using hy0) (by simpa using hy) (by simp)
  simp only [Bool.and_eq_true] at a3 a4
  have hl : ∀ l ∈ corners, (0 : ℤ) ≤ l := by decide
  have h0 : ((C0 * C0 : ℤ) : ℝ) ≤ (C - ((0 : ℤ) : ℝ)) ^ 2 := by push_cast; nlinarith
  have h1 : (C - ((0 : ℤ) : ℝ)) ^ 2 ≤ ((C1 * C1 : ℤ) : ℝ) := by push_cast; nlinarith
  have hs : (C - ((0 : ℤ) : ℝ)) ^ 2 ≤ C * (C - ((0 : ℤ) : ℝ)) := le_of_eq (by push_cast; ring)
  have corner : ∀ {l H T' : ℤ} {h T : ℝ}, l ∈ corners → (H : ℝ) ≤ h → T ≤ T' →
      cornerB a K 0 v0 v1 C0 C1 A0 A1 (C0 * C0) (C1 * C1) H T' l e = true →
      0 ≤ rowG a K v C h T (lineV C (l * C ^ 2) e) (l * C ^ 2) := fun {l H T' h T} hl' hH hT hc' => by
    have := cornerB_sound b ha hK (s := 0) (s' := 0) (hl _ hl') h0 h1 hs hH hT hc' (onLine_lineV _ _ _)
    simpa [rowG] using this
  have r1 := rowG_line (sq_nonneg C) (corner m1 hHp hTp a3.1) (corner m2 hHp hTp a4.1) a1 a2
  have r2 := rowG_line (sq_nonneg C) (corner m1 hHq hTq a3.2) (corner m2 hHq hTq a4.2) a1 a2
  refine ⟨e, he, ?_⟩
  have key : 0 ≤ rowG a K v C (farH a K v C D t β p q j) (t + β * j / 16) (lineV C (y * C ^ 2) e) (y * C ^ 2) := by
    generalize lineV C (y * C ^ 2) e = x at r1 r2 ⊢
    obtain ⟨α, γ, hαγ⟩ : ∃ α γ : ℝ, ∀ j : ℝ,
        rowG a K v C (farH a K v C D t β p q j) (t + β * j / 16) x (y * C ^ 2) = α + γ * j := by
      refine ⟨rowG a K v C (farH a K v C D t β p q 0) (t + β * 0 / 16) x (y * C ^ 2),
        rowG a K v C (farH a K v C D t β p q 1) (t + β * 1 / 16) x (y * C ^ 2) -
        rowG a K v C (farH a K v C D t β p q 0) (t + β * 0 / 16) x (y * C ^ 2), fun j => ?_⟩
      simp only [rowG, farH]; ring
    rw [hαγ] at r1 r2 ⊢
    exact affine_nonneg r1 r2 hp hq
  have := farH_le (a := a) (K := K) (C := C) (D := D) (p := p) (q := q) hv hA ht hb hj
  have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ y * C ^ 2 * K)
  refine key.trans ?_
  exact add_le_add h3 le_rfl

lemma far_base (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {g0 E Q1 t0 : ℤ} {g D T : ℝ}
    (g1 : (g0 : ℝ) ≤ g) (g2 : (0 : ℝ) ≤ g0) (E1 : (E : ℝ) ≤ D) (E2 : (0 : ℝ) ≤ E)
    (Q1' : (v - C) * (v + C) - D ≤ (Q1 : ℝ)) (Q0 : 0 ≤ (v - C) * (v + C) - D) (hT0 : 0 ≤ T) (hT : T ≤ t0) :
    ((headZ a K v0 C0 C1 A0 + g0 * ((A0 - 2) * E + 2 * (A0 * (v0 + C0))) - Q1 * t0 : ℤ) : ℝ) ≤
      2 * a * K * v * (v - C) ^ 2 * (v + C) / C + g * ((v - C - 2) * D + 2 * ((v - C) * (v + C))) -
        ((v - C) * (v + C) - D) * T := by
  have e1 := head_le b ha hK
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have e2 : ((v - C) * (v + C) - D) * T ≤ Q1 * t0 := mul_le_mul Q1' hT hT0 (Q0.trans Q1')
  have hA2 : (0 : ℝ) ≤ (A0 : ℝ) - 2 := by linarith
  have hA0 : (0 : ℝ) < A0 := by linarith
  have hC0 : (0 : ℝ) < C0 := by linarith
  have hA : 0 ≤ v - C := by linarith
  have hg : 0 ≤ g := g2.trans g1
  have hA3 : 0 ≤ v - C - 2 := by linarith
  have e3 : (g0 : ℝ) * ((A0 - 2) * E + 2 * (A0 * (v0 + C0))) ≤ g * ((v - C - 2) * D + 2 * ((v - C) * (v + C))) := by
    gcongr
  unfold headZ
  push_cast at e1 ⊢
  linarith

end

set_option maxHeartbeats 800000 in
theorem far_test {h G L1 L2 z a K : ℤ} {f V0 V1 : ℕ} (hh : 0 ≤ h) (hG : 0 ≤ G) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hz : 0 < z) (ha : 0 ≤ a) (hK : 0 < K) (hV : 2 ≤ V0) (hz8 : 3 * z < 8 * V0)
    (hc : cover (farB h G L1 L2 z a K) f V0 V1 2 V1 = true) {v C : ℕ} (h1 : V0 ≤ v) (h2 : v ≤ V1) (h3 : 2 ≤ C)
    (h4 : C + 2 ≤ v) {y j : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 10) (hj0 : 0 ≤ j) (hj : j ≤ 16)
    (hD : 2 * h * (C : ℝ) + h * h ≤ (v - C) * (v + C) - 2 * v * (v - C) * j / 16) :
    ∃ e ∈ [none, some ((8 : ℤ), (0 : ℤ))], 0 ≤ rowF a K v C
      (((v : ℝ) - C) * (v + C) - (2 * h * C + h * h) - 2 * v * (v - C) * j / 16)
      (32 * K * (8 * G * v + 500 * z * (L1 * (C * C) + 2 * L2 * C)) / (1000 * (8 * v - 3 * z)) +
        64 * K * z * C * v * (v - C) / (8 * v - 3 * z) * j / 16) (lineV C (y * (C : ℝ) ^ 2) e) (y * (C : ℝ) ^ 2) := by
  obtain ⟨w0, w1, D0, D1, x0, x1, x2, x3, x4, x5, ht⟩ := cover_sound hc h1 h2 h3 (by omega) h4
  have b := inBox_of x1 x2 x4 x5 h4 x3
  simp only [farB, fI_eq, boxT_eq, Bool.and_eq_true] at ht
  obtain ⟨t1, t2, t3, t4, -⟩ := ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := id b
  have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hL1' : (0 : ℝ) ≤ L1 := by exact_mod_cast hL1
  have hL2' : (0 : ℝ) ≤ L2 := by exact_mod_cast hL2
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have d0Z : 0 < 8 * (w0 : ℤ) - 3 * z := by omega
  have d1Z : 0 < 8 * (w1 : ℤ) - 3 * z := by omega
  have d0 : (0 : ℝ) < 8 * (w0 : ℝ) - 3 * z := by exact_mod_cast d0Z
  have d1 : (0 : ℝ) < 8 * (w1 : ℝ) - 3 * z := by exact_mod_cast d1Z
  have hA : 0 < (v : ℝ) - C := by linarith
  have hC : 0 < (C : ℝ) := by linarith
  have hv : 0 < (v : ℝ) := by linarith
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = lowA w0 D1 := ⟨_, rfl⟩
  rw [← hA0] at t1 t2 t3 t4 b b5 b7
  have hA0' : (0 : ℝ) < A0 := by linarith
  push_cast at b1 b2 b3 b4 b6 b8 b9
  have hd : 0 < 8 * (v : ℝ) - 3 * z := by linarith
  have hA1 : (0 : ℝ) < (w1 : ℝ) - D0 := by linarith
  have hw1 : (0 : ℝ) < (w1 : ℝ) := by linarith
  have hD0 : (0 : ℝ) < (D0 : ℝ) := by linarith
  have hD1 : (0 : ℝ) < (D1 : ℝ) := by linarith
  -- the gain at `t = 0` and the slope
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = 32 * K * (8 * G * v + 500 * z * (L1 * (C * C) + 2 * L2 * C)) / (1000 * (8 * v - 3 * z)) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = 64 * K * z * C * v * (v - C) / (8 * v - 3 * z) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTd]; positivity
  have hβ0 : 0 ≤ β := by rw [hβd]; positivity
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℤ, t0 = 32 * K * (8 * G * w1 + 500 * z * (L1 * (D1 * D1) + 2 * L2 * D1)) /
    (1000 * (8 * w0 - 3 * z)) + 1 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℤ, B1 = 64 * K * z * D1 * w1 * (w1 - D0) / (8 * w0 - 3 * z) + 1 := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = 64 * K * z * D0 * w0 * A0 / (8 * w1 - 3 * z) := ⟨_, rfl⟩
  rw [← ht0, ← hB1, ← hB0] at t1 t2 t3 t4
  have hT : T ≤ t0 := by
    rw [ht0]
    refine le_trans ?_ (ediv_add_one_ge (by linarith))
    push_cast
    rw [hTd]
    gcongr
  have hβ1 : β ≤ B1 := by
    rw [hB1]
    refine le_trans ?_ (ediv_add_one_ge d0Z)
    push_cast
    rw [hβd]
    gcongr
  have hβ2 : (B0 : ℝ) ≤ β := by
    rw [hB0]
    refine (ediv_le_real d1Z).trans ?_
    push_cast
    rw [hβd]
    gcongr
  rw [← hTd, ← hβd]
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℤ, g0 = w0 * (a * K + 4 * D0 + 8) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℤ, m0 = 2 * w0 * A0 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 2 * h * D0 + h * h := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = (w1 - D0) * (w1 + D1) - E := ⟨_, rfl⟩
  rw [← hg0, ← hm0, ← hE, ← hQ] at t1 t2 t3 t4
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = v * (a * K + 4 * C + 8) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 * v * (v - C) := ⟨_, rfl⟩
  have g1 : (g0 : ℝ) ≤ g := by rw [hg0, hg]; push_cast; gcongr
  have g2 : (0 : ℝ) ≤ g0 := by rw [hg0]; push_cast; positivity
  have m1 : (m0 : ℝ) ≤ m := by rw [hm0, hm]; push_cast; gcongr
  have m2 : (0 : ℝ) ≤ m0 := by rw [hm0]; push_cast; positivity
  have m3 : 0 ≤ m := m2.trans m1
  have m4 : m ≤ ((2 * w1 * (w1 - D0) : ℤ) : ℝ) := by rw [hm]; push_cast; gcongr
  have E1 : (E : ℝ) ≤ 2 * h * C + h * h := by rw [hE]; push_cast; gcongr
  have E2 : (0 : ℝ) ≤ E := by rw [hE]; push_cast; positivity
  have Q1 : (v - C) * (v + C) - (2 * h * C + h * h) ≤ (Q : ℝ) := by
    have : ((v : ℝ) - C) * (v + C) ≤ (w1 - D0) * (w1 + D1) := by gcongr
    have e : (E : ℝ) = 2 * h * D0 + h * h := by rw [hE]; push_cast; ring
    have : 2 * h * (D0 : ℝ) + h * h ≤ 2 * h * C + h * h := by gcongr
    rw [hQ]; push_cast; rw [e]
    linarith
  have Q0 : 0 ≤ ((v : ℝ) - C) * (v + C) - (2 * h * C + h * h) := by
    have : 0 ≤ 2 * (v : ℝ) * (v - C) * j / 16 := by positivity
    linarith
  obtain ⟨base, hb⟩ : ∃ base : ℤ, base = headZ a K w0 D0 D1 A0 + g0 * ((A0 - 2) * E + 2 * (A0 * (w0 + D0))) - Q * t0 :=
    ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ sl : ℤ, sl = g0 * (A0 - 2) * m0 - B1 * Q := ⟨_, rfl⟩
  rw [← hb, ← hsl] at t1 t2 t3 t4
  have hA2 : (0 : ℝ) ≤ (A0 : ℝ) - 2 := by linarith
  have hg00 : 0 ≤ g := g2.trans g1
  have hA3 : 0 ≤ (v : ℝ) - C - 2 := by linarith
  have q1 := far_base b ha hK g1 g2 E1 E2 (Q1 := Q) Q1 Q0 hT0 hT
  rw [← hb] at q1
  have q2 : (sl : ℝ) ≤ g * (v - C - 2) * m - β * ((v - C) * (v + C) - (2 * h * C + h * h)) := by
    have e1 : (g0 : ℝ) * (A0 - 2) * m0 ≤ g * (v - C - 2) * m := by gcongr
    have e2 : β * (((v : ℝ) - C) * (v + C) - (2 * h * C + h * h)) ≤ B1 * Q :=
      mul_le_mul hβ1 Q1 Q0 (hβ0.trans hβ1)
    rw [hsl]; push_cast; linarith
  have q3 : ((B0 * m0 : ℤ) : ℝ) ≤ β * m := by push_cast; exact mul_le_mul hβ2 m1 m2 hβ0
  have q4 : β * m ≤ ((B1 * (2 * w1 * (w1 - D0)) : ℤ) : ℝ) := by
    rw [Int.cast_mul]; exact mul_le_mul hβ1 m4 m3 (hβ0.trans hβ1)
  have hc1 : ∀ p o s : ℤ, 0 ≤ p → s = p + o →
      ((base + sl * p / 16 + lmZ (B0 * m0) (B1 * (2 * w1 * (w1 - D0))) ((3 * p - o) * s) / 1024 : ℤ) : ℝ) ≤
        farH a K v C (2 * h * C + h * h) T β p o p := by
    intro p o s hp hs
    have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
    have f1 := ediv_le_real (x := sl * p) (y := 16) (by norm_num)
    have f2 := ediv_le_real (x := lmZ (B0 * m0) (B1 * (2 * w1 * (w1 - D0))) ((3 * p - o) * s)) (y := 1024) (by norm_num)
    have f3 := lmZ_le (x := (3 * p - o) * s) (y := (3 * p - o) * (p + o)) (by positivity) q3 q4
      (by rw [hs]; push_cast; exact le_rfl)
    have f4 := mul_le_mul_of_nonneg_right q2 hp'
    have e : farH a K v C (2 * h * C + h * h) T β p o p =
        (2 * a * K * v * ((v : ℝ) - C) ^ 2 * (v + C) / C +
          g * (((v : ℝ) - C - 2) * (2 * h * C + h * h) + 2 * ((v - C) * (v + C))) -
          ((v - C) * (v + C) - (2 * h * C + h * h)) * T) +
        (g * (v - C - 2) * m - β * ((v - C) * (v + C) - (2 * h * C + h * h))) * p / 16 +
          β * m * ((3 * p - o) * (p + o)) / 1024 := by
      rw [hg, hm]; unfold farH; ring
    rw [e]
    push_cast at f1 f2 f3 f4 ⊢
    linarith
  have hc2 : ∀ p o s : ℤ, 0 ≤ p → s = o + p →
      ((base + sl * p / 16 + lmZ (B0 * m0) (B1 * (2 * w1 * (w1 - D0))) ((3 * p - o) * s) / 1024 : ℤ) : ℝ) ≤
        farH a K v C (2 * h * C + h * h) T β o p p := fun p o s hp hs => by
    have := hc1 p o s hp (by rw [hs, add_comm])
    refine this.trans (le_of_eq ?_)
    unfold farH; ring
  have ht1 : ∀ p : ℤ, 0 ≤ p → T + β * p / 16 ≤ ((t0 + B1 * p / 16 + 1 : ℤ) : ℝ) := fun p hp => by
    have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
    have := ediv_add_one_ge (x := B1 * p) (y := 16) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right hβ1 hp'
    push_cast at this ⊢
    linarith
  have fin : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → (p : ℝ) ≤ j → j ≤ q → _ := fun p q hp hq hpj hqj hc =>
    far_pair b ha hK (hc1 p q (p + q) hp rfl) (hc2 q p (p + q) hq rfl) (ht1 p hp) (ht1 q hq) hT0 hβ0 hj0 hc hy0 hy hpj hqj
  rcases le_total j 2 with j1 | j1
  · exact fin 0 2 (by norm_num) (by norm_num) (by simpa using hj0) (by exact_mod_cast j1) t1
  rcases le_total j 4 with j2 | j2
  · exact fin 2 4 (by norm_num) (by norm_num) (by exact_mod_cast j1) (by exact_mod_cast j2) t2
  rcases le_total j 8 with j3 | j3
  · exact fin 4 8 (by norm_num) (by norm_num) (by exact_mod_cast j2) (by exact_mod_cast j3) t3
  · exact fin 8 16 (by norm_num) (by norm_num) (by exact_mod_cast j3) (by exact_mod_cast hj) t4

end VolumeGap
