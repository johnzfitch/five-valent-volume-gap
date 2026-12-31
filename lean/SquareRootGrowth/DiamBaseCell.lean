/-
"Square-root growth for four outer spins of bounded diameter", Section 5, proof of Lemma (base): the residual `R_p` of
an array for the exact chain is the force plus an error with the coefficients `O((1 + p)⁻² + K⁻²)`. No inverse square of
the second label occurs, because the link `y` and the link of the chain contain the same factor.
-/
import SquareRootGrowth.DiamCell
import SquareRootGrowth.DiamBaseSums

namespace SquareRootGrowth.Diam.Wave

open Finset UniformGap

/-- The bottom label of the second pair and the site of the origin. -/
structure Lab (c : Spins) (M : ℕ) (σ : ℤ) : Prop where
  bot : (M : ℝ) = 2 * c.m
  org : (c.S : ℤ) = 2 * σ + M

lemma exists_lab {c : Spins} (hc : Fit c) : ∃ M σ, Lab c M σ := by
  refine ⟨((c.a₂ : ℤ) - c.a₃).natAbs, ((c.S : ℤ) - ((c.a₂ : ℤ) - c.a₃).natAbs) / 2, ?_, ?_⟩
  · unfold Spins.m
    rw [Nat.cast_natAbs]; push_cast; ring
  · have := hc.l_mod; omega

lemma al_nonneg (M : ℕ) (z : ℤ) : 0 ≤ al M z := by
  unfold al; split_ifs
  · exact le_rfl
  · exact (lkk_pos _).le

lemma al_le (M : ℕ) (z : ℤ) : al M z ≤ 1 := by
  unfold al; split_ifs
  · norm_num
  · generalize (z - 1).toNat = n
    have h1 := fpq M n; have h2 := fpq M (n + 1)
    have h3 := fp_pos M n; have h4 := fq_nonneg M n; have h5 := fp_pos M (n + 1); have h6 := fq_nonneg M (n + 1)
    refine Real.sqrt_le_one.2 ?_
    nlinarith

/-- The link `y` is the link of the chain times `√(a² - t²)`. -/
lemma yl_eq {c : Spins} {M : ℕ} (hM : (M : ℝ) = 2 * c.m) {z : ℤ} {t : ℝ} (hz : 0 ≤ z) (ht : t = z + M / 2) (hta : t ≤ c.a) :
    yl c t = √(c.a ^ 2 - t ^ 2) * al M z := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hm : c.m = M / 2 := by linarith
  unfold yl linkSq
  rcases hz.eq_or_lt with h | h
  · subst h
    rw [al_nonpos le_rfl, mul_zero, hm, ht]; simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at ht
    have h0 : 0 ≤ c.a ^ 2 - t ^ 2 := by nlinarith
    have e : (t ^ 2 - c.m ^ 2) / (4 * t ^ 2 - 1) = lkk M n ^ 2 := by
      rw [lkk_sq', hm, ht]
      have : 4 * ((n : ℝ) + 1 + M / 2) ^ 2 - 1 = (2 * n + M + 1) * (2 * n + M + 3) := by ring
      rw [this]; congr 1; ring
    rw [al_nat, mul_div_assoc, e, Real.sqrt_mul h0, Real.sqrt_sq (lkk_pos n).le]

/-- One link `y` times one entry, against the link of the chain. -/
lemma chain_term {c : Spins} {M D : ℕ} (hM : (M : ℝ) = 2 * c.m) {w H Γ T κ t : ℝ} {z : ℤ} (hκ : 0 < κ) (hb : κ ^ 2 ≤ Γ * c.b)
    (hb0 : 0 < c.b) (hbb : |c.a - c.b| ≤ D) (hb2 : c.b ≤ 2 * c.a) (hH : 0 ≤ H) (hw : |w| ≤ H) (_hT : 0 ≤ T) (ht : t = z + M / 2)
    (h : w ≠ 0 → 0 ≤ z ∧ t ≤ c.a ∧ t ≤ T * κ) :
    |(2 / c.b * yl c t - 2 * al M z) * w| ≤ H * ((4 * Γ ^ 2 * T ^ 2 + 2 * Γ * D) / κ ^ 2) := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hΓ : 0 < Γ := pos_of_mul_pos_left (hκ2.trans_le hb) hb0.le
  by_cases h0 : w = 0
  · rw [h0, mul_zero, abs_zero]; positivity
  obtain ⟨h1, h2, h3⟩ := h h0
  have ha : 0 < c.a := by linarith
  have ht0 : 0 ≤ t := by rw [ht]; have : (0 : ℝ) ≤ z := by exact_mod_cast h1
                         positivity
  have hs : 0 ≤ c.a ^ 2 - t ^ 2 := by nlinarith
  rw [yl_eq hM h1 ht h2]
  have hbi : 1 / c.b ≤ Γ / κ ^ 2 := by rw [div_le_div_iff₀ hb0 hκ2]; linarith
  have hai : 1 / c.a ≤ 2 * (Γ / κ ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbi (by norm_num))
    rw [mul_one_div, div_le_div_iff₀ ha hb0]; linarith
  have h4 : t ^ 2 / c.a ≤ 2 * Γ * T ^ 2 := by
    calc t ^ 2 / c.a = t ^ 2 * (1 / c.a) := by ring
      _ ≤ (T * κ) ^ 2 * (2 * (Γ / κ ^ 2)) := by gcongr
      _ = _ := by field_simp
  have h5 : c.a - t ^ 2 / c.a ≤ √(c.a ^ 2 - t ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h6 : t ^ 2 / c.a ≤ c.a := by rw [div_le_iff₀ ha]; nlinarith
    have h7 : (c.a - t ^ 2 / c.a) ^ 2 = c.a ^ 2 - 2 * t ^ 2 + (t ^ 2 / c.a) * (t ^ 2 / c.a) := by field_simp; ring
    have h8 : (t ^ 2 / c.a) * (t ^ 2 / c.a) ≤ t ^ 2 / c.a * c.a := by gcongr
    have h9 : t ^ 2 / c.a * c.a = t ^ 2 := by field_simp
    rw [h7]; linarith
  have h6 : √(c.a ^ 2 - t ^ 2) ≤ c.a := Real.sqrt_le_iff.2 ⟨ha.le, by nlinarith [sq_nonneg t]⟩
  have h7 : |√(c.a ^ 2 - t ^ 2) - c.b| ≤ 2 * Γ * T ^ 2 + D := by
    have := abs_le.1 hbb
    rw [abs_le]; constructor <;> linarith
  have a0 := al_nonneg M z; have a1 := al_le M z
  have e : 2 / c.b * (√(c.a ^ 2 - t ^ 2) * al M z) - 2 * al M z = 2 * al M z * (1 / c.b) * (√(c.a ^ 2 - t ^ 2) - c.b) := by
    field_simp
  rw [e, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2 * al M z * (1 / c.b) by positivity), mul_comm H]
  refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
  calc _ ≤ 2 * 1 * (Γ / κ ^ 2) * (2 * Γ * T ^ 2 + D) := by gcongr
    _ = _ := by ring

/-- The constants of the error. -/
noncomputable def e1 (D : ℕ) : ℝ := 40 * ((D : ℝ) + 1) ^ 2
noncomputable def e2 (D : ℕ) (Γ R : ℝ) : ℝ := 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + 2 * Γ * D)

set_option maxHeartbeats 800000 in
/-- **One cell.** The residual for the exact chain. -/
lemma rs_cell {c : Spins} {D M : ℕ} {σ : ℤ} {Γ R H : ℝ} {I j m : ℕ} (h : Far D Γ R c I) (hL : Lab c M σ) {w : ℕ → ℕ → ℝ}
    (hw : OnNds c w) (hj : j < I) (hm : m < LL c.S) (hH : ∀ i l, i ≤ j + 1 → i + l ≤ j + m + 2 → |w i l| ≤ H) :
    |rs M σ w j m| ≤ 2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0) +
      H * (e1 D * zz (j + m) + e2 D Γ R / kap c ^ 2) := by
  obtain ⟨⟨fit, up, lo, ab, m_le, n_le⟩, hR, hI, hcap, hD2⟩ := h
  obtain ⟨bot, org⟩ := hL
  have hκ := kap_pos c
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 0 (by omega) (by omega))
  have hb0 : 0 < c.b := by nlinarith
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le lo) hb0.le
  have hm2 : 2 * m + 1 ≤ c.S := by unfold LL at hm; omega
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hn0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have hjr : (j : ℝ) + 1 ≤ (R + 1) * kap c := le_trans (by exact_mod_cast hj) hI
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmr0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmr : 2 * (m : ℝ) + 1 ≤ c.S := by exact_mod_cast hm2
  have hSk : (c.S : ℝ) + 1 = 2 * kap c := by unfold kap; ring
  have hσ : (c.S : ℝ) = 2 * σ + M := by exact_mod_cast org
  have ab' := abs_le.1 ab
  have z1 := zz_nonneg (j + m)
  have hE1 : 0 ≤ e1 D := by unfold e1; positivity
  have hE2 : 0 ≤ e2 D Γ R := by unfold e2; positivity
  have hrest : 0 ≤ H * (e1 D * zz (j + m) + e2 D Γ R / kap c ^ 2) := by positivity
  -- the labels of a source
  have key : ∀ i l : ℕ, w i l ≠ 0 → c.n ≤ (i : ℝ) + l - 1 ∧ (i : ℝ) + l ≤ c.b ∧ c.m ≤ (c.S : ℝ) / 2 + i - l ∧
      (c.S : ℝ) / 2 + i - l + 1 ≤ c.a ∧ 1 ≤ i ∧ 1 ≤ l ∧ 0 ≤ σ + i - l := by
    intro i l hne
    have hp : (i, l) ∈ nds c := by by_contra hp; exact hne (hw i l hp)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := (mem_nds fit).1 hp
    have g4' : (c.a₂ : ℝ) - c.a₃ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g4
    have g5' : (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g5
    have g6' : (c.S : ℝ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ := by exact_mod_cast g6
    have g7' : (c.a₄ : ℝ) - c.a₅ ≤ 2 * i + 2 * l - 2 := by exact_mod_cast g7
    have g8' : (c.a₅ : ℝ) - c.a₄ ≤ 2 * i + 2 * l - 2 := by exact_mod_cast g8
    have g9' : (2 : ℝ) * i + 2 * l - 2 ≤ c.a₄ + c.a₅ := by exact_mod_cast g9
    have q1 : |(c.a₄ : ℝ) - c.a₅| ≤ 2 * i + 2 * l - 2 := by rw [abs_le]; constructor <;> linarith
    have q2 : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * i - 2 * l := by rw [abs_le]; constructor <;> linarith
    have q3 : c.m ≤ (c.S : ℝ) / 2 + i - l := by unfold Spins.m; linarith
    refine ⟨by unfold Spins.n; linarith, by unfold Spins.b; linarith, q3, by unfold Spins.a; linarith, g1, g2, ?_⟩
    have : (0 : ℝ) ≤ σ + i - l := by linarith
    exact_mod_cast this
  by_cases hneg : σ + j - m < 0
  · -- below the bottom label all entries vanish
    have hz : ∀ i l : ℕ, σ + i - l < 0 → w i l = 0 := fun i l hil => by
      by_contra hne; have := (key i l hne).2.2.2.2.2.2; omega
    have : rs M σ w j m = 0 := by
      unfold rs
      rw [hz (j + 1) (m + 1) (by push_cast; omega), hz j m hneg, hz j (m + 1) (by push_cast; omega),
        al_nonpos (z := σ + j - m + 1) (by omega)]
      ring
    rw [this, abs_zero]
    refine add_nonneg (mul_nonneg (by positivity) ?_) hrest
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  push Not at hneg
  have hnegr : (0 : ℝ) ≤ σ + j - m := by exact_mod_cast hneg
  by_cases hc : (j, m) ∈ cls c
  · rw [ite_eq_left hc]
    have hll : ll c.S j m = (c.S : ℝ) / 2 + j - m := rfl
    have T0 : (0 : ℝ) ≤ R + 3 := by linarith
    have bx : |c.b - c.b| ≤ (D : ℝ) := by rw [sub_self, abs_zero]; exact hD0
    have x1 := link_term (x := j + m) (X := xk c ((j : ℝ) + m + 1)) (w := w (j + 1) (m + 1)) hn0 n_le hκ lo hb0
      bx (by linarith) (by linarith) hH0 (hH _ _ le_rfl (by omega)) T0 rfl (fun hne => by
        have := key _ _ hne; push_cast at this ⊢
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have x2 := link_term (x := j + m) (X := xk c ((j : ℝ) + m)) (w := w j m) hn0 n_le hκ lo hb0
      bx (by linarith) (by linarith) hH0 (hH _ _ (by omega) (by omega)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1.2.2.2.2.1
        push_cast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have y1 := chain_term (z := σ + j - m) (t := ll c.S j m) (w := w j (m + 1)) bot hκ lo hb0 ab (by linarith) hH0
      (hH _ _ (by omega) (by omega)) T0 (by rw [hll]; push_cast; linarith) (fun hne => by
        have h1 := key _ _ hne
        push_cast at h1; rw [hll]
        exact ⟨hneg, by linarith, by linarith⟩)
    have y2 := chain_term (z := σ + j - m + 1) (t := ll c.S j m + 1) (w := w (j + 1) m) bot hκ lo hb0 ab (by linarith) hH0
      (hH _ _ le_rfl (by omega)) T0 (by rw [hll]; push_cast; linarith) (fun hne => by
        have h1 := key _ _ hne
        push_cast at h1; rw [hll]
        exact ⟨by omega, by linarith, by linarith⟩)
    have e : rs M σ w j m = 2 / c.b * czZ c w j m - 2 / c.b * (xk c ((j : ℝ) + m + 1) - c.b / 2) * w (j + 1) (m + 1)
        - 2 / c.b * (xk c ((j : ℝ) + m) - c.b / 2) * w j m
        + (2 / c.b * yl c (ll c.S j m) - 2 * al M (σ + j - m)) * w j (m + 1)
        + (2 / c.b * yl c (ll c.S j m + 1) - 2 * al M (σ + j - m + 1)) * w (j + 1) m := by
      unfold rs czZ; field_simp; ring
    have e0 : |2 / c.b * czZ c w j m| = 2 / c.b * |czZ c w j m| := by rw [abs_mul, abs_of_pos (by positivity)]
    rw [e, ← e0]
    generalize 2 / c.b * (xk c ((j : ℝ) + m + 1) - c.b / 2) * w (j + 1) (m + 1) = A1 at *
    generalize 2 / c.b * (xk c ((j : ℝ) + m) - c.b / 2) * w j m = A2 at *
    generalize (2 / c.b * yl c (ll c.S j m) - 2 * al M (σ + j - m)) * w j (m + 1) = A3 at *
    generalize (2 / c.b * yl c (ll c.S j m + 1) - 2 * al M (σ + j - m + 1)) * w (j + 1) m = A4 at *
    have hs : |2 / c.b * czZ c w j m - A1 - A2 + A3 + A4| ≤ |2 / c.b * czZ c w j m| + |A1| + |A2| + |A3| + |A4| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (2 / c.b * czZ c w j m), neg_abs_le (2 / c.b * czZ c w j m), le_abs_self A1,
        neg_abs_le A1, le_abs_self A2, neg_abs_le A2, le_abs_self A3, neg_abs_le A3, le_abs_self A4, neg_abs_le A4]
    refine hs.trans ?_
    have hP : 32 * ((D : ℝ) ^ 2 + 1) * zz (j + m) ≤ e1 D * zz (j + m) := by
      unfold e1; exact mul_le_mul_of_nonneg_right (by nlinarith) z1
    have hQ : 2 * ((4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) + 2 * ((4 * Γ ^ 2 * (R + 3) ^ 2 + 2 * Γ * D) / kap c ^ 2) ≤
        e2 D Γ R / kap c ^ 2 := by
      unfold e2
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      gcongr
      nlinarith [mul_nonneg hΓ.le hD0]
    have hfin := mul_le_mul_of_nonneg_left (add_le_add hP hQ) hH0
    linarith
  · rw [ite_eq_right hc, mul_zero, zero_add]
    have hrs : |rs M σ w j m| ≤ 6 * H := by
      have h1 := hH (j + 1) (m + 1) le_rfl (by omega); have h2 := hH j m (by omega) (by omega)
      have h3 := hH j (m + 1) (by omega) (by omega); have h4 := hH (j + 1) m le_rfl (by omega)
      have t : ∀ z v, |v| ≤ H → |2 * al M z * v| ≤ 2 * H := fun z v hv => by
        have a0 := al_nonneg M z; have a1 := al_le M z
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc _ ≤ 2 * 1 * H := by gcongr
          _ = _ := by ring
      have h5 := abs_le.1 (t (σ + j - m) _ h3); have h6 := abs_le.1 (t (σ + j - m + 1) _ h4)
      have h1 := abs_le.1 h1; have h2 := abs_le.1 h2
      unfold rs; rw [abs_le]; constructor <;> linarith
    -- the first label is at most `D`
    have hx : (j : ℝ) + m ≤ D := by
      by_contra hcon
      push Not at hcon
      have r1 : |(c.a₄ : ℝ) - c.a₅| < 2 * j + 2 * m := by have := n_le; unfold Spins.n at this; linarith
      have r2 : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * j - 2 * m := by
        have : 2 * c.m = |(c.a₂ : ℝ) - c.a₃| := by unfold Spins.m; ring
        linarith
      have r3 : (2 : ℝ) * j + 2 * m ≤ c.a₄ + c.a₅ := by
        have : (j : ℝ) + m + 1 ≤ c.b := by linarith
        unfold Spins.b at this; linarith
      have r4 : (c.S : ℝ) + 2 * j - 2 * m ≤ c.a₂ + c.a₃ := by
        have : (c.S : ℝ) / 2 + j - m + 1 ≤ c.a := by linarith
        unfold Spins.a at this; linarith
      have r1' := abs_lt.1 r1; have r2' := abs_le.1 r2
      refine hc ((mem_cls fit).2 ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · exact_mod_cast r2'.2
      · exact_mod_cast (show (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * j - 2 * m by linarith)
      · exact_mod_cast r4
      · exact_mod_cast r1'.2.le
      · exact_mod_cast (show (c.a₅ : ℝ) - c.a₄ ≤ 2 * j + 2 * m by linarith)
      · exact_mod_cast r3
    have hz : 1 ≤ ((D : ℝ) + 1) ^ 2 * zz (j + m) := by
      unfold zz
      rw [mul_one_div, one_le_div (by positivity)]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hq : 0 ≤ e2 D Γ R / kap c ^ 2 := by positivity
    refine hrs.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by unfold e1; linarith) hH0

end SquareRootGrowth.Diam.Wave
