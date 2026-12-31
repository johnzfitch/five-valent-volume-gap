/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the tail is small, for all pairs of outer
spins and for both parities of `S`.
-/
import SquareRootGrowth.DiamTailRow
import SquareRootGrowth.DiamTailSum
import SquareRootGrowth.DiamAssembly

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The bounds at the two corners in one constant. -/
lemma cor_of {c : Spins} {w : ℕ → ℕ → ℝ} {J : ℕ} {δ R E : ℝ} (hw : OnNds c w) (hfit : Fit c)
    (hδ : 0 < δ) (hE : 0 ≤ E) (hR : 1 ≤ R) (hJ : (J : ℝ) ≤ R * kap c) (h1 : CornerB c w δ E) (h2 : BandB c w R E) :
    Cor c w J (2 * R * (1 + (1 / δ) ^ (3 / 8 : ℝ)) * E) := by
  have hK := cK_pos c
  have hK0 : (0 : ℝ) < cK c := by linarith
  obtain ⟨k1, k2⟩ := kap_cK c
  have hκ := kap_pos c
  have hθ : 0 ≤ (1 / δ) ^ (3 / 8 : ℝ) := by positivity
  set θ := (1 / δ) ^ (3 / 8 : ℝ) with hθd
  -- from `kap` to `K`
  have cmp : ∀ x p : ℝ, 0 ≤ x → 0 ≤ p → p ≤ 1 → (x / kap c) ^ p ≤ 2 * (x / cK c) ^ p := by
    intro x p hx hp hp1
    have h3 : x / kap c ≤ 2 * (x / cK c) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hκ hK0]
      nlinarith
    refine (Real.rpow_le_rpow (by positivity) h3 hp).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_base (by norm_num) le_rfl (by norm_num) hp hp1) (by positivity)
  have band : ∀ i l : ℕ, i ≤ J → |w i l| ≤ E * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) := fun i l hi =>
    h2 i l (le_trans (by exact_mod_cast hi) hJ)
  refine ⟨by positivity, fun i l hi => ?_, fun i l hi => ?_⟩
  · by_cases hn : (i, l) ∈ nds c
    swap
    · rw [hw i l hn, abs_zero]; positivity
    have hn' := (mem_nds hfit).1 hn
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hn'.1
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have g := cmp ((i : ℝ) + l) (3 / 8) (by linarith) (by norm_num) (by norm_num)
    have g0 : 0 ≤ (((i : ℝ) + l) / cK c) ^ (3 / 8 : ℝ) := by positivity
    have gκ : 0 ≤ (((i : ℝ) + l) / kap c) ^ (3 / 8 : ℝ) := by positivity
    have key : |w i l| ≤ E * (R * θ * (((i : ℝ) + l) / kap c) ^ (3 / 8 : ℝ)) := by
      by_cases h3 : (i : ℝ) + l - 1 ≤ δ * kap c
      · refine (h1 i l hn h3).trans (mul_le_mul_of_nonneg_left ?_ hE)
        have h4 : ((i : ℝ) + l - 1) / (δ * kap c) ≤ 1 / δ * (((i : ℝ) + l) / kap c) := by
          rw [div_mul_div_comm, one_mul]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        refine (Real.rpow_le_rpow (div_nonneg (by linarith) (by positivity)) h4 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← hθd]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hθ hR) gκ
      · push Not at h3
        refine (band i l hi).trans (mul_le_mul_of_nonneg_left ?_ hE)
        have hJr : (i : ℝ) ≤ J := by exact_mod_cast hi
        have h4 : ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) ≤ R :=
          rpow_le_base (by positivity) (by rw [div_le_iff₀ hκ]; linarith) hR (by norm_num) (by norm_num)
        have h5 : 1 ≤ θ * (((i : ℝ) + l) / kap c) ^ (3 / 8 : ℝ) := by
          rw [hθd, ← Real.mul_rpow (by positivity) (by positivity)]
          refine Real.one_le_rpow ?_ (by norm_num)
          rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; linarith
        calc _ ≤ R * 1 := by rw [mul_one]; exact h4
          _ ≤ R * (θ * (((i : ℝ) + l) / kap c) ^ (3 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = _ := by ring
    refine key.trans ?_
    have t := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ E * (R * θ))
    have t2 : 0 ≤ E * R * (((i : ℝ) + l) / cK c) ^ (3 / 8 : ℝ) := by positivity
    linarith
  · have g := cmp (i : ℝ) (1 / 8) (Nat.cast_nonneg i) (by norm_num) (by norm_num)
    have g0 : 0 ≤ ((i : ℝ) / cK c) ^ (1 / 8 : ℝ) := by positivity
    refine (band i l hi).trans ((mul_le_mul_of_nonneg_left g hE).trans ?_)
    have h3 : 1 ≤ R * (1 + θ) := one_le_mul_of_one_le_of_one_le hR (by linarith)
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * E * ((i : ℝ) / cK c) ^ (1 / 8 : ℝ))
    linarith

/-- One edge of the cut row against the constant link. -/
lemma edge_alg {b X Y p q G M : ℝ} (hG : 0 ≤ G) (h1 : |2 * X - b| ≤ G) (h2 : |2 * Y - b| ≤ G) (hp : |p| ≤ M) (hq : |q| ≤ M) :
    (X * p - Y * q) ^ 2 ≤ b ^ 2 * (p - q) ^ 2 + 2 * (G * M) ^ 2 := by
  have a1 : |(2 * X - b) * p| ≤ G * M := by rw [abs_mul]; exact mul_le_mul h1 hp (abs_nonneg _) hG
  have a2 : |(2 * Y - b) * q| ≤ G * M := by rw [abs_mul]; exact mul_le_mul h2 hq (abs_nonneg _) hG
  have a3 : |(2 * X - b) * p / 2 - (2 * Y - b) * q / 2| ≤ G * M := by
    have := abs_le.1 a1; have := abs_le.1 a2
    rw [abs_le]; constructor <;> linarith
  have a4 := sq_abs_le a3
  have e : X * p - Y * q = b / 2 * (p - q) + ((2 * X - b) * p / 2 - (2 * Y - b) * q / 2) := by ring
  rw [e]
  generalize (2 * X - b) * p / 2 - (2 * Y - b) * q / 2 = T at *
  nlinarith only [sq_nonneg (b / 2 * (p - q) - T), sq_nonneg (b * (p - q)), a4]

set_option maxHeartbeats 800000 in
/-- What is known in the cut row, for the energy. -/
lemma low_of {D P : ℕ} {Γ Γ' : ℝ} (hΓ : 1 ≤ Γ) (hΓ' : 1 ≤ Γ') : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ) (H : ℝ),
    Far D Γ (8 * P + 8) c (P * cK c) → Lks Γ' (cK c) (ca c) (P * cK c) (nds c) (cx' c) (cy' c) → D ≤ P * cK c →
      OnNds c w → Cor c w (P * cK c) H →
        Low (cK c) (ca c) (P * cK c) (cx' c) (cy' c) w (C * (forceD c w / c.b ^ 2 + H ^ 2)) := by
  set R : ℝ := 8 * P + 8 with hR
  have hR8 : 8 ≤ R := by rw [hR]; linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  set Q : ℝ := 102 * rC D Γ R ^ 2 with hQ
  set G : ℝ := (R ^ 2 + 2) * Γ' with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨4 + 512 * (R + 1) + (Q + 4 * R ^ 2) + 2 * Γ' * (G * R) ^ 2 + R ^ 2, by positivity,
    fun c w H hf hk hD hw hH => ?_⟩
  have hK := cK_pos c
  have hK1 : 1 ≤ cK c := by unfold cK; omega
  have hK0 : (0 : ℝ) < cK c := by linarith
  have hfit := hf.win.fit
  have hb := win_b hf.win
  have hbd := ca_eq hfit
  have hb1 : 1 ≤ c.b := by rw [← hbd]; exact_mod_cast (show 1 ≤ ca c by unfold ca; omega)
  obtain ⟨k1, k2⟩ := kap_cK c
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hF := forceD_nonneg c w
  have hF' : 0 ≤ forceD c w / c.b ^ 2 := by positivity
  have hFb : c.b ^ 2 * (forceD c w / c.b ^ 2) = forceD c w := by field_simp
  have hH0 := hH.H0
  set J := P * cK c with hJ
  have hJr : (J : ℝ) = P * cK c := by rw [hJ]; push_cast; ring
  -- the entries of the row
  have hpt : ∀ l, |w J l| ≤ H * R := fun l => (hH.c2 J l le_rfl).trans (mul_le_mul_of_nonneg_left (by
    refine rpow_le_base (by positivity) ?_ (by linarith) (by norm_num) (by norm_num)
    rw [div_le_iff₀ hK0, hJr]
    exact mul_le_mul_of_nonneg_right (by linarith) hK0.le) hH0)
  have hHR : 0 ≤ H * R := by positivity
  have hG2 : 0 ≤ 2 * Γ' * (G * R) ^ 2 := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hH2 := sq_nonneg H
  refine ⟨?_, ?_, fun l _ => ?_⟩
  · refine (forceG_le hf.win hw hD).trans ?_
    rw [hbd]
    have h1 : 4 * forceD c w = c.b ^ 2 * (4 * (forceD c w / c.b ^ 2)) := by rw [← hFb]; ring_nf; field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 : 4 * (forceD c w / c.b ^ 2) ≤ 4 * (forceD c w / c.b ^ 2 + H ^ 2) := by linarith
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 512 * (R + 1) := by positivity
    have : 0 ≤ R ^ 2 := sq_nonneg R
    linarith
  · -- the links at the row
    have hV : VV (cK c) J ≤ R * cK c / 2 := by
      unfold VV; rw [hJr, hR]; nlinarith
    have hVb : 2 * VV (cK c) J ≤ (ca c : ℝ) := by
      rw [hbd]
      have h1 := hf.cap
      have h2 : R * kap c ≤ c.b := by linarith [kap_pos c, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
      have hV' : 2 * VV (cK c) J ≤ R * kap c := by
        unfold VV; rw [hJr, hR]
        nlinarith [mul_le_mul_of_nonneg_left k2 hP0]
      linarith
    have hV0 := VV_pos (cK c) J
    have hlow := hk.win.low
    rw [hbd] at hlow
    have dev : VV (cK c) J ^ 2 + 2 * Γ' * c.b ≤ G * c.b := by
      have h1 : VV (cK c) J ^ 2 ≤ (R * cK c / 2) ^ 2 := pow_le_pow_left₀ hV0.le hV 2
      have h2 : R ^ 2 * (cK c : ℝ) ^ 2 ≤ R ^ 2 * (Γ' * c.b) := mul_le_mul_of_nonneg_left hlow (sq_nonneg R)
      have h3 : 0 ≤ R ^ 2 * (Γ' * c.b) := by positivity
      rw [hG]; nlinarith
    have site : ∀ l ∈ range (cK c), rwt (cK c) l * (cx' c (J + l) * w J (l + 1) - cy' c (J - l) * w J l) ^ 2 ≤
        c.b ^ 2 * (rwt (cK c) l * (w J (l + 1) - w J l) ^ 2) + 2 * cK c * (G * (H * R)) ^ 2 := by
      intro l hl
      rw [mem_range] at hl
      obtain ⟨r0, -, r2⟩ := rwt_facts hl
      obtain ⟨d1, -, d2, -⟩ := hk.dx J l le_rfl hl hVb
      rw [hbd] at d1 d2
      have q1 := link_dev (hk.x0 _) hb (d1.trans dev)
      have q2 := link_dev (hk.y0 _) hb (d2.trans dev)
      rw [mul_div_assoc, div_self hb.ne', mul_one] at q1 q2
      have h1 := edge_alg hG0 q1 q2 (hpt (l + 1)) (hpt l)
      have h2 := mul_le_mul_of_nonneg_left h1 r0
      have h3 : rwt (cK c) l ≤ cK c := r2.trans (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * (G * (H * R)) ^ 2)
      linarith
    refine (sum_le_sum site).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hbd]
    have hrow := row_sum hΓ hf hw hH
    have hsum : ∑ l ∈ range (cK c), rwt (cK c) l * (w J (l + 1) - w J l) ^ 2 ≤
        512 * (R + 1) * (forceD c w / c.b ^ 2) + (Q + 4 * R ^ 2) * H ^ 2 := by
      have h0 : 0 ≤ 4 * R ^ 2 * H ^ 2 := by positivity
      rcases (show cK c = LL c.S ∨ cK c = LL c.S + 1 by unfold cK LL; omega) with h | h
      · have : range (cK c) = range (LL c.S) := by rw [← h]
        rw [this]; linarith
      · have : range (cK c) = range (LL c.S + 1) := by rw [← h]
        rw [this, sum_range_succ]
        obtain ⟨r0, -, r2⟩ := rwt_facts (K := cK c) (m := LL c.S) (by omega)
        have h1 : (cK c : ℝ) - LL c.S = 1 := by rw [h]; push_cast; ring
        rw [h1] at r2
        have h2 : (w J (LL c.S + 1) - w J (LL c.S)) ^ 2 ≤ (2 * (H * R)) ^ 2 := by
          refine sq_abs_le ?_
          have := abs_le.1 (hpt (LL c.S + 1)); have := abs_le.1 (hpt (LL c.S))
          rw [abs_le]; constructor <;> linarith
        have h3 := mul_le_mul r2 h2 (sq_nonneg _) zero_le_one
        linarith
    have t1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg c.b)
    have t2 : (cK c : ℝ) * (2 * cK c * (G * (H * R)) ^ 2) ≤ c.b ^ 2 * (2 * Γ' * (G * R) ^ 2 * H ^ 2) := by
      calc _ = (cK c : ℝ) ^ 2 * (2 * (G * (H * R)) ^ 2) := by ring
        _ ≤ (Γ' * c.b) * (2 * (G * (H * R)) ^ 2) := mul_le_mul_of_nonneg_right hlow (by positivity)
        _ ≤ (Γ' * (c.b * c.b)) * (2 * (G * (H * R)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb.le hb1) (by linarith)
        _ = _ := by ring
    refine (add_le_add t1 t2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have u1 : 0 ≤ (4 + (Q + 4 * R ^ 2) + 2 * Γ' * (G * R) ^ 2 + R ^ 2) * (forceD c w / c.b ^ 2) := by positivity
    have u2 : 0 ≤ (4 + 512 * (R + 1) + R ^ 2) * H ^ 2 := by positivity
    linarith
  · have h1 := sq_abs_le (hpt l)
    have u1 : 0 ≤ (4 + 512 * (R + 1) + (Q + 4 * R ^ 2) + 2 * Γ' * (G * R) ^ 2 + R ^ 2) * (forceD c w / c.b ^ 2) := by
      positivity
    have u2 : 0 ≤ (4 + 512 * (R + 1) + (Q + 4 * R ^ 2) + 2 * Γ' * (G * R) ^ 2) * H ^ 2 := by positivity
    rw [mul_pow] at h1
    linarith

set_option maxHeartbeats 800000 in
/-- **(III) The tail.** -/
theorem tailBound (D : ℕ) (Γ : ℝ) : TailBound D Γ := by
  intro δ ε hδ hε
  by_cases hΓ : 1 ≤ Γ
  swap
  · exact ⟨0, fun A => ⟨0, 0, fun c w E h _ _ _ _ _ => absurd (win_one h) hΓ⟩⟩
  obtain ⟨Γ', hΓ', P, hP1, K₁, hK₁, hL⟩ := lks_of D Γ
  obtain ⟨C, hC, hlow⟩ := low_of (D := D) (P := P) hΓ hΓ'
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  refine ⟨2 * P, fun A => ?_⟩
  set θ : ℝ := 2 * (2 * P) * (1 + (1 / δ) ^ (3 / 8 : ℝ)) * |A| with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set T : ℝ := C * (1 + θ ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨b, K₂, htail⟩ := tail_abs hΓ' hP (show 0 < ε / (4 * (T + 1)) by positivity)
  refine ⟨2 * b, K₁ + K₂ + D + Γ * (8 * P + 8 + 2 * D + 6), fun c w E h hκ hw hE hcor hband => ?_⟩
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hX : 0 ≤ Γ * (8 * P + 8 + 2 * D + 6) := by positivity
  have hK2 : (0 : ℝ) ≤ K₂ := Nat.cast_nonneg K₂
  have hfit := h.fit
  have hb := win_b h
  have hκ0 := kap_pos c
  obtain ⟨k1, k2⟩ := kap_cK c
  have hK := cK_pos c
  have hE0 : 0 ≤ E := le_trans (div_nonneg (Real.sqrt_nonneg _) hb.le) hE
  have hk := hL c h (by linarith)
  have hcap := far_b (R := 8 * P + 8) h (by linarith) (by linarith)
  have hf : Far D Γ (8 * P + 8) c (P * cK c) := by
    refine ⟨h, by positivity, ?_, by linarith, ?_⟩
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ P)]
    · have : 0 ≤ (8 * (P : ℝ) + 8 + 3) * kap c := by positivity
      linarith
  have hDJ : D ≤ P * cK c := by
    have h1 : (D : ℝ) ≤ cK c := by linarith
    have h2 : D ≤ cK c := by exact_mod_cast h1
    exact h2.trans (Nat.le_mul_of_pos_left _ hP1)
  -- the bounds with `|A|`
  have hAE : A * E ≤ |A| * E := mul_le_mul_of_nonneg_right (le_abs_self A) hE0
  have hcor' : CornerB c w δ (|A| * E) := fun i l hp hi => (hcor i l hp hi).trans (mul_le_mul_of_nonneg_right hAE (by
    have h1 := (mem_nds hfit).1 hp
    have : (1 : ℝ) ≤ i := by exact_mod_cast h1.1
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    exact Real.rpow_nonneg (div_nonneg (by linarith) (by positivity)) _))
  have hband' : BandB c w (2 * P) (|A| * E) := fun i l hi => (hband i l hi).trans (mul_le_mul_of_nonneg_right hAE (by positivity))
  have hH := cor_of (J := P * cK c) hw hfit hδ (by positivity) (by linarith) (by
    push_cast; nlinarith [mul_le_mul_of_nonneg_left k2 (by linarith : (0 : ℝ) ≤ P)]) hcor' hband'
  have hl := hlow c w _ hf hk hDJ hw hH
  have ht := htail (cK c) (ca c) (P * cK c) (nds c) (cx' c) (cy' c) w _ (by
    have : (K₂ : ℝ) ≤ cK c := by linarith
    exact_mod_cast this) hk (by push_cast; exact le_rfl) hw hl
  -- the force
  have hF : forceD c w / c.b ^ 2 ≤ E ^ 2 := by
    have h1 : et c w ^ 2 = forceD c w / c.b ^ 2 := by unfold et; rw [div_pow, Real.sq_sqrt (forceD_nonneg c w)]
    rw [← h1]
    exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hb.le) hE 2
  have hTE : C * (forceD c w / c.b ^ 2 + (2 * (2 * P) * (1 + (1 / δ) ^ (3 / 8 : ℝ)) * (|A| * E)) ^ 2) ≤ T * E ^ 2 := by
    calc _ ≤ C * (E ^ 2 + (θ * E) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hF (le_of_eq ?_)) hC
          rw [hθ]; ring
      _ = _ := by rw [hT]; ring
  -- the sum over the rows
  have hsum : tailM c w (2 * b) ≤ 4 * ∑ i ∈ Ico (cK c * b) (ca c), Gr (cK c) w i := by
    have h7 : ∑ i ∈ Ico (cK c * b) (ca c), Gr (cK c) w i =
        ∑ p ∈ Ico (cK c * b) (ca c) ×ˢ Ico 1 (cK c + 1), w p.1 p.2 ^ 2 / Dn (cK c) p.1 p.2 := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => ?_
      unfold Gr
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact sum_congr rfl fun l _ => by rw [add_comm 1 l]
    rw [h7, mul_sum]
    unfold tailM
    have h8 : ∀ p ∈ (nds c).filter (fun p => 2 * (b : ℝ) * kap c < p.1), w p.1 p.2 ^ 2 / Ds c.S p.1 p.2 ≤
        4 * (w p.1 p.2 ^ 2 / Dn (cK c) p.1 p.2) := by
      rintro ⟨i, l⟩ hp
      have h1 := (mem_nds hfit).1 (mem_filter.1 hp).1
      have h2 := Dn_cmp hfit.pos (i := i) h1.2.1 h1.2.2.1
      have d1 := Ds_pos c.S i l
      have d2 := Dn_pos (cK c) i l
      rw [← mul_div_assoc, div_le_div_iff₀ d1 d2]
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (w i l))]
    refine (sum_le_sum h8).trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
      mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (Dn_pos _ _ _).le))
    rintro ⟨i, l⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have h1 := hk.sub i l hp1
    have h2 : ((cK c * b : ℕ) : ℝ) ≤ i := by
      push_cast
      have := mul_le_mul_of_nonneg_right k2 (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      simp only at hp2
      linarith
    have h3 : cK c * b ≤ i := by exact_mod_cast h2
    rw [mem_product, mem_Ico, mem_Ico]
    simp only
    omega
  refine hsum.trans ?_
  have h1 := ht.trans (mul_le_mul_of_nonneg_left hTE (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  have e : 4 * (ε / (4 * (T + 1)) * (T * E ^ 2)) = ε * E ^ 2 * (T / (T + 1)) := by field_simp
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)

end SquareRootGrowth.Diam
