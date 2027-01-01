/-
Compactness of the finite operators in the half-strip, part 5: bounds of the two multipliers on bounded strips. The multiplier of
the output is bounded. The multiplier of the input is at most a constant times `1 + 4 / (X - Y) + 4 / (X + Y)`, and against an array
of size `(i / K) ^ (1/8)` the two poles keep the exponent `7/8`, which is integrable.
-/
import HalfStrip.CompactSum

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam

/-- The product that the diagonal and the area have in common. -/
noncomputable def XX (S j m : ℕ) : ℝ := ((j : ℝ) + 1) * (kp S + (j + 1)) * (((m : ℝ) + 1) * (MM S - m))

lemma XX_pos (S j : ℕ) {m : ℕ} (hm : m < MM S) : 0 < XX S j m := by
  have h : (m : ℝ) + 1 ≤ MM S := by exact_mod_cast hm
  have := kp_pos S
  have : (0 : ℝ) < MM S - m := by linarith
  unfold XX; positivity

lemma Do_ar (S j : ℕ) {m : ℕ} (hS : 1 ≤ S) (hm : m < MM S) : 1 / 2 ≤ Do S j m * ar S j m := by
  have hX := XX_pos S j hm
  have hm1 : (m : ℝ) + 1 ≤ MM S := by exact_mod_cast hm
  have hm2 : 2 * m ≤ S := by unfold MM at hm; omega
  have h1 := ar_ge S j hm
  have hM : (MM S : ℝ) - m ≤ ((S - 2 * m : ℕ) : ℝ) + 1 := by
    have : MM S ≤ (S - 2 * m) + 1 + m := by unfold MM; omega
    have : (MM S : ℝ) ≤ ((S - 2 * m : ℕ) : ℝ) + 1 + m := by exact_mod_cast this
    linarith
  have h2 := (dd_two (2 * j) (S - 2 * m) (2 * m) (by omega)).1
  have e : ((2 * j : ℕ) : ℝ) + ((S - 2 * m : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) + 2 = 2 * j + S + 2 := by
    have : 2 * j + (S - 2 * m) + 2 * m + 2 = 2 * j + S + 2 := by omega
    exact_mod_cast this
  rw [e] at h2
  have h3 : √(XX S j m) ≤ √((((2 * j : ℕ) : ℝ) + 1) * (2 * j + S + 2) * (((S - 2 * m : ℕ) : ℝ) + 1) * (((2 * m : ℕ) : ℝ) + 1)) := by
    refine Real.sqrt_le_sqrt ?_
    have p1 : (j : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have p2 : kp S + ((j : ℝ) + 1) ≤ 2 * j + S + 2 := by
      unfold kp; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
    have p3 : (m : ℝ) + 1 ≤ ((2 * m : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have p4 := kp_pos S
    have p5 : (0 : ℝ) ≤ MM S - m := by linarith
    calc XX S j m = ((j : ℝ) + 1) * (kp S + (j + 1)) * (MM S - m) * (m + 1) := by unfold XX; ring
      _ ≤ _ := by gcongr
  have h4 : 0 < √(XX S j m) := Real.sqrt_pos.2 hX
  have h5 : √(XX S j m) / 2 ≤ Do S j m := le_trans (by linarith) h2
  calc (1 : ℝ) / 2 = √(XX S j m) / 2 * (1 / √(XX S j m)) := by field_simp
    _ ≤ _ := mul_le_mul h5 h1 (by positivity) (Do_pos _ _ _).le

lemma Ds_two (S j : ℕ) {m : ℕ} (hm : 2 * m + 1 ≤ S) :
    √(XX S j m) ≤ Ds S (j + 1) (m + 1) ∧ Ds S (j + 1) (m + 1) ≤ 4 * √(XX S j m) := by
  have hmM : m < MM S := by unfold MM; omega
  have hX := XX_pos S j hmM
  have hm1 : (m : ℝ) + 1 ≤ MM S := by exact_mod_cast hmM
  have e0 : Ds S (j + 1) (m + 1) = dd (2 * j + 1) (S - 1 - 2 * m) (2 * m + 1) := by unfold Ds; congr 1; omega
  have hM : (MM S : ℝ) - m ≤ ((S - 1 - 2 * m : ℕ) : ℝ) + 1 := by
    have : MM S ≤ (S - 1 - 2 * m) + 1 + m := by unfold MM; omega
    have : (MM S : ℝ) ≤ ((S - 1 - 2 * m : ℕ) : ℝ) + 1 + m := by exact_mod_cast this
    linarith
  have hM' : ((S - 1 - 2 * m : ℕ) : ℝ) + 1 ≤ 2 * (MM S - m) := by
    have : (S - 1 - 2 * m) + 1 + 2 * m ≤ 2 * MM S := by unfold MM; omega
    have : ((S - 1 - 2 * m : ℕ) : ℝ) + 1 + 2 * m ≤ 2 * MM S := by exact_mod_cast this
    linarith
  have h2 := dd_two (2 * j + 1) (S - 1 - 2 * m) (2 * m + 1) (by omega)
  have e : ((2 * j + 1 : ℕ) : ℝ) + ((S - 1 - 2 * m : ℕ) : ℝ) + ((2 * m + 1 : ℕ) : ℝ) + 2 = 2 * (kp S + (j + 1)) := by
    have : 2 * j + 1 + (S - 1 - 2 * m) + (2 * m + 1) + 2 = 2 * j + S + 3 := by omega
    have : ((2 * j + 1 : ℕ) : ℝ) + ((S - 1 - 2 * m : ℕ) : ℝ) + ((2 * m + 1 : ℕ) : ℝ) + 2 = 2 * j + S + 3 := by exact_mod_cast this
    rw [this]; unfold kp; ring
  rw [e, ← e0] at h2
  have p4 := kp_pos S
  have p5 : (0 : ℝ) ≤ MM S - m := by linarith
  have f1 : ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * (j + 1) := by push_cast; ring
  have f2 : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * (m + 1) := by push_cast; ring
  rw [f1, f2] at h2
  constructor
  · refine le_trans ?_ h2.1
    rw [le_div_iff₀ two_pos]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hX.le]
    calc XX S j m * 2 ^ 2 = 1 * (4 * ((j : ℝ) + 1) * (kp S + (j + 1)) * (MM S - m) * (m + 1)) := by unfold XX; ring
      _ ≤ 2 * (4 * ((j : ℝ) + 1) * (kp S + (j + 1)) * (MM S - m) * (m + 1)) := by gcongr; norm_num
      _ = 2 * ((j : ℝ) + 1) * (2 * (kp S + (j + 1))) * (MM S - m) * (2 * (m + 1)) := by ring
      _ ≤ _ := by gcongr
  · refine h2.2.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, Real.sq_sqrt hX.le]
    calc _ ≤ 2 * ((j : ℝ) + 1) * (2 * (kp S + (j + 1))) * (2 * (MM S - m)) * (2 * (m + 1)) := by gcongr
      _ = _ := by unfold XX; ring

lemma Ds_ar (S j : ℕ) {m : ℕ} (hm : 2 * m + 1 ≤ S) :
    1 ≤ Ds S (j + 1) (m + 1) * ar S j m ∧ √(Ds S (j + 1) (m + 1) / ar S j m) ≤ 2 * √(XX S j m) := by
  have hmM : m < MM S := by unfold MM; omega
  have h4 : 0 < √(XX S j m) := Real.sqrt_pos.2 (XX_pos S j hmM)
  have h1 : 1 / √(XX S j m) ≤ ar S j m := ar_ge S j hmM
  have ha := ar_pos S j hmM
  obtain ⟨h2, h3⟩ := Ds_two S j hm
  constructor
  · calc (1 : ℝ) = √(XX S j m) * (1 / √(XX S j m)) := by field_simp
      _ ≤ _ := mul_le_mul h2 h1 (by positivity) (Ds_pos _ _ _).le
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ ha]
    rw [div_le_iff₀ h4] at h1
    nlinarith

/-- `1 + j + m` and `1 + j + (M - 1 - m)`. -/
lemma vv_bound {c : Spins} {D : ℕ} {Γ R : ℝ} (h : InWin D Γ c) (hR : 0 ≤ R) (hcap : (R + 3) * kp c.S + D + 2 ≤ c.b)
    (hD : 2 * (D : ℝ) ≤ c.b) {I N j m : ℕ} (hI : (I : ℝ) ≤ R * kp c.S) (hj : j < I) (hN : N ≤ MM c.S)
    (hp : (j + 1, m + 1) ∈ nds c) :
    |vv c I N j m| ≤ 2 * (16 * ((D : ℝ) ^ 2 + 1) * zz (j + m) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kp c.S ^ 2) +
      2 * (16 * ((D : ℝ) ^ 2 + 1) * zz (j + (MM c.S - 1 - m)) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kp c.S ^ 2) := by
  obtain ⟨fit, up, lo, ab, m_le, n_le⟩ := h
  have hκ := kp_pos c.S
  have ek : kap c = kp c.S := rfl
  rw [ek] at lo
  have hb0 : 0 < c.b := by nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hn0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have ab' := abs_le.1 ab
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := (mem_nds fit).1 hp
  have hS1 : 2 * m + 1 ≤ c.S := by omega
  have jr : (j : ℝ) + 1 ≤ R * kp c.S := le_trans (by exact_mod_cast hj) hI
  have mr : 2 * (m : ℝ) + 1 ≤ c.S := by exact_mod_cast hS1
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hSk : (c.S : ℝ) + 1 = 2 * kp c.S := by unfold kp; ring
  have g4' : (c.a₂ : ℝ) - c.a₃ ≤ c.S + 2 * (j + 1) - 2 * (m + 1) := by exact_mod_cast g4
  have g5' : (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * (j + 1) - 2 * (m + 1) := by exact_mod_cast g5
  have g7' : (c.a₄ : ℝ) - c.a₅ ≤ 2 * (j + 1) + 2 * (m + 1) - 2 := by exact_mod_cast g7
  have g8' : (c.a₅ : ℝ) - c.a₄ ≤ 2 * (j + 1) + 2 * (m + 1) - 2 := by exact_mod_cast g8
  have q1 : c.n ≤ (j : ℝ) + m + 1 := by
    have : |(c.a₄ : ℝ) - c.a₅| ≤ 2 * (j + 1) + 2 * (m + 1) - 2 := by rw [abs_le]; constructor <;> linarith
    unfold Spins.n; linarith
  have q2 : c.m ≤ (c.S : ℝ) / 2 + j - m := by
    have : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * (j + 1) - 2 * (m + 1) := by rw [abs_le]; constructor <;> linarith
    unfold Spins.m; linarith
  have qr : ((MM c.S - 1 - m : ℕ) : ℝ) ≤ (c.S : ℝ) / 2 - m := by
    have : 2 * (MM c.S - 1 - m) + 2 * m ≤ c.S := by unfold MM; omega
    have : 2 * ((MM c.S - 1 - m : ℕ) : ℝ) + 2 * m ≤ c.S := by exact_mod_cast this
    linarith
  set P1 := 16 * ((D : ℝ) ^ 2 + 1) * zz (j + m) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kp c.S ^ 2 with hP1
  set P2 := 16 * ((D : ℝ) ^ 2 + 1) * zz (j + (MM c.S - 1 - m)) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kp c.S ^ 2 with hP2
  have T0 : (0 : ℝ) ≤ R + 3 := by linarith
  have bx : |c.b - c.b| ≤ (D : ℝ) := by rw [sub_self, abs_zero]; exact hD0
  have X : ∀ t : ℝ, (j : ℝ) + m + 1 ≤ t → t ≤ (j : ℝ) + m + 2 → |dX c t| ≤ P1 := by
    intro t h1 h2
    have := link_term (x := j + m) (X := xk c t) (w := 1) (H := 1) hn0 n_le hκ lo hb0 bx (by linarith) (by linarith)
      zero_le_one (by simp) T0 rfl (fun _ => by push_cast; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    rw [mul_one, one_mul] at this
    exact this
  have Y : ∀ t : ℝ, (c.S : ℝ) / 2 + j - m ≤ t → t ≤ (c.S : ℝ) / 2 + j - m + 1 → 1 ≤ t → |dY c t| ≤ P2 := by
    intro t h1 h2 h3
    have := link_term (x := j + (MM c.S - 1 - m)) (X := yl c t) (w := 1) (H := 1) hm0 m_le hκ lo hb0 ab (by linarith)
      (by linarith) zero_le_one (by simp) T0 rfl
      (fun _ => by push_cast; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    rw [mul_one, one_mul] at this
    exact this
  have z1 := X _ le_rfl (by linarith)
  have z2 := X ((j : ℝ) + m + 2) (by linarith) le_rfl
  have P1p : 0 ≤ P1 := (abs_nonneg _).trans z1
  have z3 := Y ((c.S : ℝ) / 2 + j - m + 1) (by linarith) le_rfl (by linarith)
  have P2p : 0 ≤ P2 := (abs_nonneg _).trans z3
  have w2 : |(if j + 1 < I ∧ m + 1 < N then dX c ((j : ℝ) + m + 2) else 0)| ≤ P1 := by
    split_ifs; exacts [z2, by simpa using P1p]
  have w3 : |(if j + 1 < I then dY c ((c.S : ℝ) / 2 + j - m + 1) else 0)| ≤ P2 := by
    split_ifs; exacts [z3, by simpa using P2p]
  have w4 : |(if m + 1 < N then dY c ((c.S : ℝ) / 2 + j - m) else 0)| ≤ P2 := by
    split_ifs with hN'
    · refine Y _ le_rfl (by linarith) ?_
      have : 2 * m + 2 ≤ c.S := by unfold MM at hN; omega
      have : 2 * (m : ℝ) + 2 ≤ c.S := by exact_mod_cast this
      linarith
    · simpa using P2p
  unfold vv
  rw [abs_le] at *
  constructor <;> linarith [z1.1, z1.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2]

/-- **The multiplier of the input** on a bounded strip, by the two labels. -/
theorem ps_bound (D : ℕ) (Γ R : ℝ) (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (I N j m : ℕ), InWin D Γ c →
    (R + 3) * kp c.S + D + 2 ≤ c.b → 2 * (D : ℝ) ≤ c.b → (I : ℝ) ≤ R * kp c.S → N ≤ MM c.S →
      |ps c I N j m| ≤ C * (1 + kp c.S / (1 + ((j + m : ℕ) : ℝ)) + kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ))) := by
  set A : ℝ := 16 * ((D : ℝ) ^ 2 + 1) with hA
  set B : ℝ := |4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D| with hB
  set W : ℝ := 2 * (R + 1) with hW
  refine ⟨4 * W * (A + 2 * B), by positivity, fun c I N j m h hcap hD hI hN => ?_⟩
  have hκ := kp_pos c.S
  have hrhs : 0 ≤ 4 * W * (A + 2 * B) * (1 + kp c.S / (1 + ((j + m : ℕ) : ℝ)) + kp c.S / (1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ))) := by
    positivity
  unfold ps
  split_ifs with hp
  swap
  · simpa using hrhs
  obtain ⟨hp, hj, hm⟩ := hp
  have hS := h.fit.pos
  have hm1 : 2 * m + 1 ≤ c.S := by have := (mem_nds h.fit).1 hp; omega
  have hmM : m < MM c.S := by unfold MM; omega
  have hm2 : (m : ℝ) + 1 ≤ MM c.S := by exact_mod_cast hmM
  have hv := vv_bound h hR hcap hD hI hj hN hp
  have hs := (Ds_ar c.S j hm1).2
  have hk1 : 1 ≤ kp c.S := by unfold kp; have : (1 : ℝ) ≤ c.S := by exact_mod_cast hS
                              linarith
  have hM2 : (MM c.S : ℝ) ≤ 2 * kp c.S := by have := MM_le_kp c.S; linarith
  have jr : (j : ℝ) + 1 ≤ R * kp c.S := le_trans (by exact_mod_cast hj) hI
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hMm : (0 : ℝ) ≤ MM c.S - m := by linarith
  have eQ : 1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ) = j + (MM c.S - m) := by
    have : 1 + (j + (MM c.S - 1 - m)) + m = j + MM c.S := by omega
    have : 1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ) + m = j + MM c.S := by exact_mod_cast this
    linarith
  have eP : 1 + ((j + m : ℕ) : ℝ) = 1 + j + m := by push_cast; ring
  set κ := kp c.S with hκd
  set P := 1 + ((j + m : ℕ) : ℝ) with hP
  set Q := 1 + ((j + (MM c.S - 1 - m) : ℕ) : ℝ) with hQ
  have hP0 : 0 < P := by rw [eP]; positivity
  have hQ0 : 0 < Q := by rw [eQ]; linarith
  have hW2 : 2 ≤ W := by rw [hW]; linarith
  have k1 : κ + (j + 1) ≤ W / 2 * κ := by rw [hW]; linarith
  have x1 : √(XX c.S j m) ≤ W * κ * P := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc XX c.S j m = ((j : ℝ) + 1) * (m + 1) * ((κ + (j + 1)) * (MM c.S - m)) := by unfold XX; ring
      _ ≤ (P * P) * ((W / 2 * κ) * (2 * κ)) := by
          have : (j : ℝ) + 1 ≤ P := by linarith
          have : (m : ℝ) + 1 ≤ P := by linarith
          have : (MM c.S : ℝ) - m ≤ 2 * κ := by linarith
          gcongr
      _ = 1 * W * κ ^ 2 * P ^ 2 := by ring
      _ ≤ W * W * κ ^ 2 * P ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have x2 : √(XX c.S j m) ≤ W * κ * Q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc XX c.S j m = ((j : ℝ) + 1) * (MM c.S - m) * ((κ + (j + 1)) * (m + 1)) := by unfold XX; ring
      _ ≤ (Q * Q) * ((W / 2 * κ) * (2 * κ)) := by
          have : (j : ℝ) + 1 ≤ Q := by linarith
          have : (MM c.S : ℝ) - m ≤ Q := by linarith
          have : (m : ℝ) + 1 ≤ 2 * κ := by linarith
          gcongr
      _ = 1 * W * κ ^ 2 * Q ^ 2 := by ring
      _ ≤ W * W * κ ^ 2 * Q ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have x3 : √(XX c.S j m) ≤ W * κ ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc XX c.S j m = ((j : ℝ) + 1) * (κ + (j + 1)) * ((m + 1) * (MM c.S - m)) := by unfold XX; ring
      _ ≤ (W / 2 * κ) * (W / 2 * κ) * ((2 * κ) * (2 * κ)) := by
          have : (j : ℝ) + 1 ≤ W / 2 * κ := by linarith
          have : (m : ℝ) + 1 ≤ 2 * κ := by linarith
          have : (MM c.S : ℝ) - m ≤ 2 * κ := by linarith
          gcongr
      _ = _ := by ring
  have hv' : |vv c I N j m| ≤ 2 * A * (1 / P ^ 2) + 2 * A * (1 / Q ^ 2) + 4 * B / κ ^ 2 := by
    refine hv.trans ?_
    have : (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / κ ^ 2 ≤ B / κ ^ 2 := by gcongr; exact le_abs_self _
    have e : 4 * B / κ ^ 2 = 4 * (B / κ ^ 2) := by ring
    unfold zz; rw [e]; linarith
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hX0 := Real.sqrt_nonneg (XX c.S j m)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := abs_nonneg _
  calc _ ≤ 2 * √(XX c.S j m) * (2 * A * (1 / P ^ 2) + 2 * A * (1 / Q ^ 2) + 4 * B / κ ^ 2) := by gcongr
    _ = 4 * A * (√(XX c.S j m) * (1 / P ^ 2)) + 4 * A * (√(XX c.S j m) * (1 / Q ^ 2)) + 8 * B * (√(XX c.S j m) / κ ^ 2) := by ring
    _ ≤ 4 * A * (W * κ * P * (1 / P ^ 2)) + 4 * A * (W * κ * Q * (1 / Q ^ 2)) + 8 * B * (W * κ ^ 2 / κ ^ 2) := by gcongr
    _ = 4 * W * A * (κ / P + κ / Q) + 4 * W * (2 * B) * 1 := by field_simp; ring
    _ ≤ 4 * W * (A + 2 * B) * (κ / P + κ / Q) + 4 * W * (A + 2 * B) * 1 := by gcongr <;> linarith
    _ = _ := by ring

end HalfStrip
