/-
"Square-root growth on the half-step family", Section 7: the force equation between two neighbouring columns.
`fc n s` is the value at distance `n` from the free wall and in the row `K R + s`; the mesh is that of `T = (U / K R)²`.
-/
import SquareRootGrowth.GrowthWalls
import SquareRootGrowth.GrowthTransport

namespace SquareRootGrowth

open Finset UniformGap

lemma link_dev {x a e : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (h : |4 * x ^ 2 - a ^ 2| ≤ e) : |2 * x - a| ≤ e / a := by
  rw [le_div_iff₀ ha]
  have e1 : 4 * x ^ 2 - a ^ 2 = (2 * x - a) * (2 * x + a) := by ring
  rw [e1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * x + a)] at h
  exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h

/-- The coefficients of one pair of links. -/
lemma pair_dev {x y a e₁ e₂ v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (h1 : |4 * x ^ 2 - a ^ 2| ≤ e₁)
    (h2 : |4 * y ^ 2 - a ^ 2| ≤ e₁) (h3 : |4 * x ^ 2 - 4 * y ^ 2 + v| ≤ e₂) (hv : 0 ≤ v) (he : e₁ ≤ a ^ 2 / 2) :
    |(x + y) / a - 1| ≤ e₁ / a ^ 2 ∧ |2 * (x - y) / a + v / (2 * a ^ 2)| ≤ (e₂ + v * (e₁ / a ^ 2)) / a ^ 2 := by
  have p1 := link_dev hx ha h1
  have p2 := link_dev hy ha h2
  have he0 : 0 ≤ e₁ := (abs_nonneg _).trans h1
  have hs : |x + y - a| ≤ e₁ / a := by
    have : x + y - a = ((2 * x - a) + (2 * y - a)) / 2 := by ring
    rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos]
    exact (abs_add_le _ _).trans (by linarith)
  constructor
  · have : (x + y) / a - 1 = (x + y - a) / a := by field_simp
    rw [this, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    refine hs.trans (le_of_eq ?_); field_simp
  · have hlow : a / 2 ≤ x + y := by
      have h4 : e₁ / a ≤ a / 2 := by rw [div_le_iff₀ ha]; linarith
      have := (abs_le.1 hs).1; linarith
    have hpos : 0 < x + y := by linarith
    have e : 2 * (x - y) / a + v / (2 * a ^ 2) =
        ((4 * x ^ 2 - 4 * y ^ 2 + v) * a + v * (x + y - a)) / (2 * a ^ 2 * (x + y)) := by field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * a ^ 2 * (x + y)), div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : |(4 * x ^ 2 - 4 * y ^ 2 + v) * a + v * (x + y - a)| ≤ (e₂ + v * (e₁ / a ^ 2)) * a := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg hv]
      have h6 : |4 * x ^ 2 - 4 * y ^ 2 + v| * a ≤ e₂ * a := mul_le_mul_of_nonneg_right h3 ha.le
      have h7 : v * |x + y - a| ≤ v * (e₁ / a) := mul_le_mul_of_nonneg_left hs hv
      have h8 : v * (e₁ / a ^ 2) * a = v * (e₁ / a) := by field_simp
      linarith
    have he2 : 0 ≤ e₂ := (abs_nonneg _).trans h3
    have h9 : 0 ≤ e₂ + v * (e₁ / a ^ 2) := by positivity
    calc _ ≤ (e₂ + v * (e₁ / a ^ 2)) * a * a ^ 2 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (e₂ + v * (e₁ / a ^ 2)) * (2 * a ^ 2 * (a / 2)) := by ring
      _ ≤ _ := by gcongr

lemma cell_alg {a x x' y y' p r s t κ δ δ' : ℝ} (ha : a ≠ 0)
    (p1 : |(x' + y) / a - 1| ≤ δ ∧ |2 * (x' - y) / a + κ / (2 * a ^ 2)| ≤ δ')
    (p2 : |(x + y') / a - 1| ≤ δ ∧ |2 * (x - y') / a + κ / (2 * a ^ 2)| ≤ δ') :
    ((p - r) - (s - t) - κ / (2 * a ^ 2) * ((r + p) / 2 + (t + s) / 2)) ^ 2 ≤
      5 * (4 / a ^ 2 * (x' * p + x * t - y * r - y' * s) ^ 2 + δ ^ 2 * ((p - r) ^ 2 + (s - t) ^ 2) +
        δ' ^ 2 * (((r + p) / 2) ^ 2 + ((t + s) / 2) ^ 2)) := by
  have sqb : ∀ {u v : ℝ} (z : ℝ), |u| ≤ v → (u * z) ^ 2 ≤ v ^ 2 * z ^ 2 := fun {u v} z h => by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2) (sq_nonneg _)
  have q1 := sqb (p - r) p1.1
  have q2 := sqb (s - t) p2.1
  have q3 := sqb ((r + p) / 2) p1.2
  have q4 := sqb ((t + s) / 2) p2.2
  have e : p - r - (s - t) - κ / (2 * a ^ 2) * ((r + p) / 2 + (t + s) / 2) =
      2 / a * (x' * p + x * t - y * r - y' * s) - ((x' + y) / a - 1) * (p - r) + ((x + y') / a - 1) * (s - t) -
        (2 * (x' - y) / a + κ / (2 * a ^ 2)) * ((r + p) / 2) -
        (2 * (x - y') / a + κ / (2 * a ^ 2)) * ((t + s) / 2) := by field_simp; ring
  rw [e]
  have five : ∀ A B C D E : ℝ, (A - B + C - D - E) ^ 2 ≤ 5 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 + E ^ 2) := by
    intro A B C D E
    nlinarith [sq_nonneg (A + B), sq_nonneg (A - C), sq_nonneg (A + D), sq_nonneg (A + E), sq_nonneg (B + C),
      sq_nonneg (B - D), sq_nonneg (B - E), sq_nonneg (C + D), sq_nonneg (C + E), sq_nonneg (D - E)]
  refine (five _ _ _ _ _).trans ?_
  have e6 : (2 / a * (x' * p + x * t - y * r - y' * s)) ^ 2 = 4 / a ^ 2 * (x' * p + x * t - y * r - y' * s) ^ 2 := by
    ring
  rw [e6]
  linarith

/-- The relative deviation of the links from `a / 2`. -/
noncomputable def d1 (Γ : ℝ) (K a i : ℕ) : ℝ := (VV K i ^ 2 + 2 * Γ * a) / a ^ 2
/-- The error in the drift between the columns `n` and `n + 1`. -/
noncomputable def d2 (Γ : ℝ) (K a i n : ℕ) : ℝ :=
  ((2 * n + 4) * VV K i + 3 * Γ * a + K * VV K i * d1 Γ K a i) / a ^ 2

section
variable {Γ : ℝ} {K a : ℕ}

lemma cx_le_a (hw : Win Γ K a) {n : ℕ} (h1 : K ≤ n) : cx a n ≤ Γ * a := by
  have hK1 := hw.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hn : (K : ℝ) ≤ n := by exact_mod_cast h1
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hsq : (K : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hKr
  unfold cx
  rw [div_le_iff₀ (by linarith)]
  have h3 : (a : ℝ) ^ 2 ≤ a * (Γ * K ^ 2) := by
    calc (a : ℝ) ^ 2 = a * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw.up ha
  have hΓ : 0 ≤ Γ * a := by nlinarith [hw.low]
  have h4 : Γ * a * K ^ 2 ≤ Γ * a * (4 * n ^ 2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hΓ
  nlinarith [sq_nonneg (n : ℝ)]

lemma cell_dev (hΓ : 1 ≤ Γ) (hw : Win Γ K a) {i l n : ℕ} (hi : K ≤ i) (hl : l + n + 1 = K)
    (hV : 2 * VV K i ≤ a) (hsm : VV K i ^ 2 + 2 * Γ * a ≤ a ^ 2 / 2) :
    (|(lX a (i + l + 1) + lY K a (i - l)) / a - 1| ≤ d1 Γ K a i ∧
      |2 * (lX a (i + l + 1) - lY K a (i - l)) / a + K * VV K i / (2 * a ^ 2)| ≤ d2 Γ K a i n) ∧
    (|(lX a (i + l) + lY K a (i - l + 1)) / a - 1| ≤ d1 Γ K a i ∧
      |2 * (lX a (i + l) - lY K a (i - l + 1)) / a + K * VV K i / (2 * a ^ 2)| ≤ d2 Γ K a i n) := by
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hi
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hln : (l : ℝ) + n + 1 = K := by exact_mod_cast hl
  have hVdef : VV K i = K + 2 * i + 1 / 2 := rfl
  have hVp := VV_pos K i
  have ha : (0 : ℝ) < a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hna : i + l + 1 ≤ a := by
    have : ((i + l + 1 : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  have hKa : K + i + 1 ≤ a := by
    have : ((K + i + 1 : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  have ex' : 4 * lX a (i + l + 1) ^ 2 = (a : ℝ) ^ 2 - (i + l + 1) ^ 2 + cx a (i + l + 1) := by
    unfold lX; rw [four_lx_sq (by omega) hna]; push_cast; ring
  have ex : 4 * lX a (i + l) ^ 2 = (a : ℝ) ^ 2 - (i + l) ^ 2 + cx a (i + l) := by
    unfold lX; rw [four_lx_sq (by have := hw.K1; omega) (by omega)]; push_cast; ring
  have ey := four_lY_sq (K := K) (a := a) (m := i - l) (by omega) (by omega)
  have ey' := four_lY_sq (K := K) (a := a) (m := i - l + 1) (by omega) (by omega)
  push_cast at ey ey'
  have c0' := cx_nonneg (a := a) (n := i + l + 1) (by omega) hna
  have c0 := cx_nonneg (a := a) (n := i + l) (by have := hw.K1; omega) (by omega)
  have c1' := cx_le_a hw (n := i + l + 1) (by omega)
  have c1 := cx_le_a hw (n := i + l) (by omega)
  have hΓa : (a : ℝ) ≤ Γ * a := le_mul_of_one_le_left ha.le hΓ
  set V := VV K i with hV0
  have sq1 : ((i : ℝ) + l + 1) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have sq2 : ((i : ℝ) + l) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have sq3 : ((K : ℝ) - 1 / 2 + (i - l)) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have sq4 : ((K : ℝ) - 1 / 2 + (i - l + 1)) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hKV : 0 ≤ K * V := by positivity
  have hnV : 0 ≤ n * V := by positivity
  have p1 := pair_dev (x := lX a (i + l + 1)) (y := lY K a (i - l)) (a := a) (e₁ := V ^ 2 + 2 * Γ * a)
    (e₂ := (2 * n + 4) * V + 3 * Γ * a) (v := K * V) (lx_nonneg _ _) (ly_nonneg _ _) ha
    (by rw [ex', abs_le]; constructor <;> linarith [sq_nonneg ((i : ℝ) + l + 1)])
    (by rw [ey, abs_le]; constructor <;> linarith [sq_nonneg ((K : ℝ) - 1 / 2 + (i - l))])
    (by
      have e : 4 * lX a (i + l + 1) ^ 2 - 4 * lY K a (i - l) ^ 2 + K * V =
          (a - 1 / 4) + cx a (i + l + 1) + (2 * n + 1 / 2) * V := by
        rw [ex', ey, hVdef, ← hln]; ring
      rw [e, abs_of_nonneg (by linarith)]; linarith) hKV hsm
  have p2 := pair_dev (x := lX a (i + l)) (y := lY K a (i - l + 1)) (a := a) (e₁ := V ^ 2 + 2 * Γ * a)
    (e₂ := (2 * n + 4) * V + 3 * Γ * a) (v := K * V) (lx_nonneg _ _) (ly_nonneg _ _) ha
    (by rw [ex, abs_le]; constructor <;> linarith [sq_nonneg ((i : ℝ) + l)])
    (by rw [ey', abs_le]; constructor <;> linarith [sq_nonneg ((K : ℝ) - 1 / 2 + (i - l + 1))])
    (by
      have e : 4 * lX a (i + l) ^ 2 - 4 * lY K a (i - l + 1) ^ 2 + K * V =
          (a - 1 / 4) + cx a (i + l) + (2 * n + 5 / 2) * V := by
        rw [ex, ey', hVdef, ← hln]; ring
      rw [e, abs_of_nonneg (by linarith)]; linarith) hKV hsm
  exact ⟨p1, p2⟩

/-- **The force equation of a cell**, as a relation between two columns. -/
lemma cell_rel (hΓ : 1 ≤ Γ) (hw : Win Γ K a) (w : ℕ → ℕ → ℝ) {i l n : ℕ} (hi : K ≤ i) (hl : l + n + 1 = K)
    (hV : 2 * VV K i ≤ a) (hsm : VV K i ^ 2 + 2 * Γ * a ≤ a ^ 2 / 2) :
    ((w (i + 1) (l + 1) - w i (l + 1)) - (w (i + 1) l - w i l) -
      K * VV K i / (2 * a ^ 2) * ((w i (l + 1) + w (i + 1) (l + 1)) / 2 + (w i l + w (i + 1) l) / 2)) ^ 2 ≤
    5 * (4 / a ^ 2 * cellZ K a w i l ^ 2 +
      d1 Γ K a i ^ 2 * ((w (i + 1) (l + 1) - w i (l + 1)) ^ 2 + (w (i + 1) l - w i l) ^ 2) +
      d2 Γ K a i n ^ 2 * (((w i (l + 1) + w (i + 1) (l + 1)) / 2) ^ 2 + ((w i l + w (i + 1) l) / 2) ^ 2)) := by
  have ha : (a : ℝ) ≠ 0 := by have := VV_pos K i; have : (0 : ℝ) < a := by linarith
                              exact this.ne'
  obtain ⟨p1, p2⟩ := cell_dev hΓ hw hi hl hV hsm
  have eZ : cellZ K a w i l = lX a (i + l + 1) * w (i + 1) (l + 1) + lX a (i + l) * w i l -
      lY K a (i - l) * w i (l + 1) - lY K a (i - l + 1) * w (i + 1) l := by
    unfold cellZ lX lY kk; push_cast
    rw [show (K : ℝ) - 1 / 2 + (i - l) = K - 1 / 2 + i - l by ring,
      show (K : ℝ) - 1 / 2 + (i - l + 1) = K - 1 / 2 + i - l + 1 by ring]
  rw [eZ]
  exact cell_alg ha p1 p2

end

end SquareRootGrowth
