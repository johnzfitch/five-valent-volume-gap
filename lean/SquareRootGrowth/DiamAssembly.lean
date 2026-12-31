/-
"Square-root growth for four outer spins of bounded diameter", Section 7: the gap and the count of Theorem 1.1 from
the four estimates of `DiamFaces.lean`.
-/
import SquareRootGrowth.DiamCore

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

lemma massD_lin (c : Spins) (w v : ℕ → ℕ → ℝ) (x : ℝ) :
    massD c (w + x • v) = massD c w + 2 * x * innD c w v + x ^ 2 * massD c v := by
  unfold massD innD
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma massD_nonneg (c : Spins) (w : ℕ → ℕ → ℝ) : 0 ≤ massD c w :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le

lemma forceD_nonneg (c : Spins) (w : ℕ → ℕ → ℝ) : 0 ≤ forceD c w :=
  sum_nonneg fun _ _ => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)

/-- For large `K` the outer spins are far larger than `K`. -/
lemma far_b {D : ℕ} {Γ R : ℝ} {c : Spins} (h : InWin D Γ c) (h1 : 1 ≤ kap c)
    (h2 : Γ * (R + 2 * D + 6) ≤ kap c) : (R + 3) * kap c + 2 * D + 3 ≤ c.b := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hb := win_b h
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((pow_pos (kap_pos c) 2).trans_le h.lo) hb.le
  have h3 : Γ * ((R + 2 * D + 6) * kap c) ≤ Γ * c.b := by
    refine le_trans ?_ h.lo
    rw [← mul_assoc, sq]; exact mul_le_mul_of_nonneg_right h2 (kap_pos c).le
  have h4 := le_of_mul_le_mul_left h3 hΓ
  nlinarith [mul_nonneg hD (sub_nonneg.2 h1)]

lemma adm_row {D q : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hq : 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|)
    (h1 : 2 * D + 1 ≤ kap c) (h2 : Γ * (2 * D + 6) ≤ kap c) : ∀ j < q, (j + 1, q - j) ∈ nds c := by
  intro j hj
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hb := far_b (R := 0) h (by linarith) (by linarith : Γ * (0 + 2 * D + 6) ≤ kap c)
  have hn := h.n_le; have hm := h.m_le; have hab := (abs_le.1 h.ab).1
  have hqr : (2 : ℝ) * q = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast hq
  have hk : kap c = ((c.S : ℝ) + 1) / 2 := rfl
  unfold Spins.n at hn; unfold Spins.m at hm; unfold Spins.a Spins.b at hab; unfold Spins.b at hb
  have g1 : q ≤ D := by have : (q : ℝ) ≤ D := by linarith
                        exact_mod_cast this
  have g2 : |(c.a₂ : ℤ) - c.a₃| ≤ 2 * D := by
    have : |(c.a₂ : ℝ) - c.a₃| ≤ 2 * D := by linarith
    exact_mod_cast this
  have g3 : 4 * D + 1 ≤ c.S := by
    have : (4 : ℝ) * D + 1 ≤ c.S := by linarith
    exact_mod_cast this
  have g4 : c.S + 2 * D ≤ c.a₂ + c.a₃ := by
    have : (c.S : ℝ) + 2 * D ≤ c.a₂ + c.a₃ := by linarith
    exact_mod_cast this
  have g5 := abs_le.1 g2
  have g6 : |(c.a₄ : ℤ) - c.a₅| ≤ c.a₄ + c.a₅ := by rw [abs_le]; omega
  have g7 := abs_le.1 hq.symm.le
  rw [mem_nds h.fit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The gap -/

/-- The input norm by the force alone for a repeated spin: no condition on the array. -/
theorem mass_rep {N D : ℕ} {Γ δ : ℝ} (h : Core N D Γ δ) : ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ),
    InWin D Γ c → K₀ ≤ kap c → c.a₄ = c.a₅ → OnNds c w → massD c w ≤ C * et c w ^ 2 := by
  obtain ⟨C, K₀, hC, f⟩ := mass_core h
  refine ⟨C, K₀, hC, fun c w g1 g2 g3 g4 => f c w _ g1 ⟨0, Nat.zero_le _, by rw [g3]; simp⟩ g2 g4 le_rfl ?_⟩
  intro q hq j hj
  rw [g3, sub_self, abs_zero] at hq; omega

/-- The same for arrays orthogonal to the kernel, when the kernel has a free first row. -/
theorem mass_pair {N D : ℕ} {Γ δ : ℝ} (h : Core N D Γ δ) : ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ),
    InWin D Γ c → Adm N c → K₀ ≤ kap c → (swp c).Pairing → OnNds c w →
      (∀ v, OnNds c v → forceD c v = 0 → innD c w v = 0) → massD c w ≤ C * et c w ^ 2 := by
  obtain ⟨C, K₀, hC, f⟩ := mass_core h
  refine ⟨C, max K₀ (max (2 * D + 1) (Γ * (2 * D + 6))), hC, fun c w g1 g2 g3 g4 g5 g6 => ?_⟩
  have k0 := (le_max_left _ _).trans g3
  have k1 := (le_max_left _ _).trans ((le_max_right _ _).trans g3)
  have k2 := (le_max_right _ _).trans ((le_max_right _ _).trans g3)
  obtain ⟨q, hqN, hq⟩ := g2
  have uniq : ∀ q' : ℕ, 2 * (q' : ℤ) = |(c.a₄ : ℤ) - c.a₅| → q' = q := fun q' h' => by omega
  have hinj : ∀ v ∈ ker c, (∀ j < q, mom c δ v j = 0) → v = 0 := by
    rintro v ⟨hv1, hv2⟩ hv3
    refine zero_of_mass hv1 ?_
    have he : et c v = 0 := by unfold et; rw [(forceD_zero_iff c v).2 hv2]; simp
    have := f c v 0 g1 ⟨q, hqN, hq⟩ k0 hv1 he.le fun q' hq' j hj => by
      rw [uniq q' hq'] at hj; rw [hv3 j hj, abs_zero]
    simpa using this
  obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := mom_surj g1.fit g4 hq (adm_row g1 hq k1 k2) hinj fun j => mom c δ w j
  have hv0 := (forceD_zero_iff c v).2 hv2
  have e1 : et c (w + (-1 : ℝ) • v) = et c w := by
    unfold et; congr 2
    refine sum_congr rfl fun p hp => ?_
    rw [czZ_lin, hv2 p hp, mul_zero, add_zero]
  have e2 := massD_lin c w v (-1)
  rw [g6 v hv1 hv0] at e2
  have e3 := f c (w + (-1 : ℝ) • v) (et c w) g1 ⟨q, hqN, hq⟩ k0
    (fun i l hp => by simp only [Pi.add_apply, Pi.smul_apply, g5 i l hp, hv1 i l hp, smul_zero, add_zero]) e1.le
    (fun q' hq' j hj => by
      rw [uniq q' hq'] at hj
      rw [mom_lin, hv3 ⟨j, hj⟩]
      simp only [neg_one_mul, add_neg_cancel, abs_zero]
      exact et_nonneg (win_b g1) w)
  have := massD_nonneg c v
  linarith

/-- The same for two residues, without a condition on the array. -/
theorem mass_two {N D : ℕ} {Γ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h : Core N D Γ δ)
    (hM : ∀ q ≤ N, MixedMoments q D Γ) : ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ),
    InWin D Γ c → Adm N c → K₀ ≤ kap c → TwoRes c → OnNds c w → massD c w ≤ C * et c w ^ 2 := by
  obtain ⟨C, K₀, hC, f⟩ := mass_core h
  set ε : ℝ := 1 / (2 * (C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hun : ∀ n ≤ N, ∃ B K₁ : ℝ, 0 ≤ B ∧ ∀ (c : Spins) (w : ℕ → ℕ → ℝ), InWin D Γ c → K₁ ≤ kap c → TwoRes c →
      OnNds c w → ∀ q ≤ n, 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅| → ∀ j < q, |mom c δ w j| ≤ ε * √(massD c w) + B * et c w := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, 0, le_rfl, fun c w _ _ _ _ q hq _ j hj => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨B1, K1, hB1, f1⟩ := ih (by omega)
      obtain ⟨B2, K2, f2⟩ := hM (n + 1) hn δ hδ hδ1 ε hε0
      refine ⟨max B1 B2, max K1 K2, hB1.trans (le_max_left _ _), fun c w g1 g2 g3 g4 q hq g5 j hj => ?_⟩
      have he := et_nonneg (win_b g1) w
      by_cases hqn : q ≤ n
      · exact (f1 c w g1 ((le_max_left _ _).trans g2) g3 g4 q hqn g5 j hj).trans
          (by have := mul_le_mul_of_nonneg_right (le_max_left B1 B2) he; linarith)
      · obtain rfl : q = n + 1 := by omega
        exact (f2 c w g1 g5 ((le_max_right _ _).trans g2) g4 g3.1 g3.2.1 g3.2.2 j hj).trans
          (by have := mul_le_mul_of_nonneg_right (le_max_right B1 B2) he; linarith)
  obtain ⟨B, K₁, hB, f1⟩ := hun N le_rfl
  refine ⟨4 * C * (B + 1) ^ 2, max K₀ K₁, by positivity, fun c w g1 g2 g3 g4 g5 => ?_⟩
  have he := et_nonneg (win_b g1) w
  have hm := massD_nonneg c w
  have hs := Real.sqrt_nonneg (massD c w)
  have h1 := f c w (ε * √(massD c w) + (B + 1) * et c w) g1 g2 ((le_max_left _ _).trans g3) g5
    (by nlinarith [mul_nonneg hε0.le hs, mul_nonneg hB he]) (fun q hq j hj => by
      obtain ⟨q', hq', hq''⟩ := g2
      obtain rfl : q = q' := by omega
      have := f1 c w g1 ((le_max_right _ _).trans g3) g4 g5 q hq' hq j hj
      linarith)
  have h2 : (ε * √(massD c w) + (B + 1) * et c w) ^ 2 ≤ 2 * ε ^ 2 * massD c w + 2 * (B + 1) ^ 2 * et c w ^ 2 := by
    have := sq_nonneg (ε * √(massD c w) - (B + 1) * et c w)
    have e := Real.sq_sqrt hm
    calc _ ≤ 2 * ε ^ 2 * √(massD c w) ^ 2 + 2 * (B + 1) ^ 2 * et c w ^ 2 := by linarith
      _ = _ := by rw [e]
  have h3 : C * (2 * ε ^ 2) ≤ 1 / 2 := by
    rw [hε, div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  have h5 := mul_le_mul_of_nonneg_right h3 hm
  linarith

/-- From the input norm to the form of the gap. -/
lemma gap_form {c₁ C S b B : ℝ} (hc₁ : 0 < c₁) (hC : 0 ≤ C) (hS : 0 ≤ S) (hb : 0 ≤ b) (hB : 0 < B) (hbB : b ≤ 2 * B)
    (hSb : S / 2 ≤ c₁ * √(b / 2)) {m f : ℝ} (hf : 0 ≤ f) (h : m ≤ C * (√f / B) ^ 2) :
    (1 / (c₁ * (C + 1)) * (S / 2) * √(b / 2)) ^ 2 * m ≤ 4 * f := by
  have hr := Real.sq_sqrt (show 0 ≤ b / 2 by linarith)
  have hr0 := Real.sqrt_nonneg (b / 2)
  have h1 : 1 / (c₁ * (C + 1)) * (S / 2) * √(b / 2) ≤ 1 / (C + 1) * B := by
    calc _ ≤ 1 / (c₁ * (C + 1)) * (c₁ * √(b / 2)) * √(b / 2) := by gcongr
      _ = 1 / (C + 1) * √(b / 2) ^ 2 := by field_simp
      _ ≤ _ := by rw [hr]; gcongr; linarith
  have h2 : (1 / (c₁ * (C + 1)) * (S / 2) * √(b / 2)) ^ 2 ≤ (1 / (C + 1) * B) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : C / (C + 1) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  calc _ ≤ (1 / (c₁ * (C + 1)) * (S / 2) * √(b / 2)) ^ 2 * (C * (√f / B) ^ 2) := by gcongr
    _ ≤ (1 / (C + 1) * B) ^ 2 * (C * (√f / B) ^ 2) := by gcongr
    _ = C / (C + 1) ^ 2 * √f ^ 2 := by field_simp
    _ ≤ _ := by rw [Real.sq_sqrt hf]; gcongr

/-! ### The count -/

/-- **Rounding**: for every `M` a bounded number of linear conditions forces `et > M ‖w‖`. The conditions are the
vanishing of the array on a mesh. They work in every order of the outer spins, by (I), (II), (III) alone. -/
theorem count_core {N D : ℕ} {Γ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h : Core N D Γ δ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ n : ℕ, ∃ K₀ : ℝ, ∀ c : Spins, InWin D Γ c → Adm N c → K₀ ≤ kap c → ∃ P : Fin n → ℕ × ℕ → ℝ, ∀ w, OnNds c w →
      (∀ j, ∑ p ∈ nds c, P j p * w p.1 p.2 = 0) → 0 < massD c w → M * √(massD c w) < et c w := by
  classical
  obtain ⟨h1, h2⟩ := h
  set A : ℝ := M + 14 / δ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨R, K1, hR, f1⟩ := h2 (1 / (4 * (A ^ 2 + 1))) (by positivity)
  obtain ⟨C, K2, hC, f2⟩ := h1 (R + 1)
  set V : ℝ := 8 * (R + 1) * A + |vc D Γ R| * (C * A) with hV
  have hV0 : 0 ≤ V := by positivity
  set θ : ℝ := 1 / (128 * (R + 1) * (V ^ 2 + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  set T : ℕ := ⌈2 * (R + 1) / θ ^ 2⌉₊ + 1 with hT
  refine ⟨T * T, max (max K1 K2) (max (max (1 / δ) 1) (max (Γ * (R + 2 * D + 6)) (2 / θ ^ 2))), fun c g1 g2 g3 => ?_⟩
  have k1 := ((le_max_left _ _).trans (le_max_left _ _)).trans g3
  have k2 := ((le_max_right _ _).trans (le_max_left _ _)).trans g3
  have k3 := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans g3
  have k4 := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans g3
  have k5 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans g3
  have k6 := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans g3
  clear g3
  have hκ := kap_pos c
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hb := win_b g1
  set s : ℕ := ⌊θ ^ 2 * kap c⌋₊ with hs
  have s0 : 2 ≤ θ ^ 2 * kap c := by rw [div_le_iff₀ (by positivity)] at k6; linarith
  have s1 : (s : ℝ) ≤ θ ^ 2 * kap c := Nat.floor_le (by positivity)
  have s2 : θ ^ 2 * kap c / 2 ≤ s := by have := Nat.lt_floor_add_one (θ ^ 2 * kap c); rw [← hs] at this; linarith
  have s3 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  refine ⟨fun j p => if p = (s * (finProdFinEquiv.symm j).1, s * (finProdFinEquiv.symm j).2) then 1 else 0,
    fun w hw hP hm => ?_⟩
  by_contra hcon
  push Not at hcon
  set E := A * √(massD c w) with hE
  have hsq := Real.sq_sqrt hm.le
  have hs0 := Real.sqrt_nonneg (massD c w)
  have e1 : et c w ≤ E := hcon.trans (by rw [hE, hA]; gcongr; linarith [show 0 < 14 / δ by positivity])
  have e2 : MomB c δ w E := fun q _ j _ => by
    refine (mom_le g1.fit hδ (by linarith) ?_ w j).trans ?_
    · rw [div_le_iff₀ hδ] at k3; linarith
    · rw [hE, hA]; gcongr; linarith
  have hE0 : 0 ≤ E := by positivity
  have t := f1 c w E g1 g2 k1 hw e1 e2
  have b := f2 c w E g1 g2 k2 hw e1 e2
  have far : Far D Γ R c ⌊R * kap c⌋₊ := by
    have := far_b g1 k4 k5
    have h3 : 0 ≤ (R + 3) * kap c := by positivity
    exact ⟨g1, hR, floor_I hR hκ, by linarith, by linarith⟩
  have var := var_le far hw b (mul_nonneg hC hE0)
  have hvar : ∑ j ∈ range ⌊R * kap c⌋₊, ∑ m ∈ range (LL c.S), |mix w j m| ≤ V * √(massD c w) := by
    refine var.trans ?_
    calc _ ≤ 8 * (R + 1) * E + |vc D Γ R| * (C * E) := by gcongr; exact le_abs_self _
      _ = _ := by rw [hE, hV]; ring
  have cnt : ∀ x : ℕ, (s : ℝ) * x ≤ (R + 1) * kap c → x < T := by
    intro x hx
    have h3 : θ ^ 2 * kap c / 2 * x ≤ (R + 1) * kap c := (mul_le_mul_of_nonneg_right s2 (Nat.cast_nonneg x)).trans hx
    have h4 : kap c * (θ ^ 2 * x) ≤ kap c * (2 * (R + 1)) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hκ
    have h6 : (x : ℝ) ≤ 2 * (R + 1) / θ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h7 : x ≤ ⌈2 * (R + 1) / θ ^ 2⌉₊ := by exact_mod_cast h6.trans (Nat.le_ceil _)
    omega
  have hz : ∀ x y, s * x ≤ ⌊R * kap c⌋₊ → s * y ≤ LL c.S → w (s * x) (s * y) = 0 := by
    intro x y hx hy
    have hx' : (s : ℝ) * x ≤ (R + 1) * kap c := le_trans (by exact_mod_cast hx) (floor_I hR hκ)
    have hy' : (s : ℝ) * y ≤ (R + 1) * kap c := by
      have : (s : ℝ) * y ≤ LL c.S := by exact_mod_cast hy
      have := LL_le c
      nlinarith [mul_nonneg hR hκ.le]
    have h3 := hP (finProdFinEquiv (⟨x, cnt x hx'⟩, ⟨y, cnt y hy'⟩))
    simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, sum_ite_eq'] at h3
    by_cases h4 : (s * x, s * y) ∈ nds c
    · rwa [ite_eq_left h4] at h3
    · exact hw _ _ h4
  have r := bandM_of_mesh g1.fit hR (floor_I hR hκ) s3 hw hz hvar
  have r1 : √(s : ℝ) / √(kap c) ≤ θ := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hκ)]
    calc √(s : ℝ) ≤ √(θ ^ 2 * kap c) := Real.sqrt_le_sqrt s1
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0.le]
  have r2 : bandM c w ⌊R * kap c⌋₊ ≤ 1 / 4 * massD c w := by
    refine r.trans ?_
    calc (V * √(massD c w)) ^ 2 * (32 * (R + 1) * (√(s : ℝ) / √(kap c)))
        ≤ (V * √(massD c w)) ^ 2 * (32 * (R + 1) * θ) := by gcongr
      _ = V ^ 2 / (V ^ 2 + 1) * (1 / 4) * √(massD c w) ^ 2 := by rw [hθ]; field_simp; ring
      _ ≤ 1 * (1 / 4) * √(massD c w) ^ 2 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := by rw [hsq]; ring
  have t2 : tailM c w R ≤ 1 / 4 * massD c w := by
    refine t.trans ?_
    calc _ = A ^ 2 / (A ^ 2 + 1) * (1 / 4) * √(massD c w) ^ 2 := by rw [hE]; field_simp
      _ ≤ 1 * (1 / 4) * √(massD c w) ^ 2 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := by rw [hsq]; ring
  have := mass_split c w hR
  linarith

/-- From the form of `count_core` to the form of the count. -/
lemma count_form {M b B m f : ℝ} (hb : 0 ≤ b) (hB : 0 < B) (hbB : b ≤ 2 * B) (hm : 0 < m) (hf : 0 ≤ f)
    (h : |M| * √m < √f / B) : (M * (b / 2)) ^ 2 * m < 4 * f := by
  have h1 : |M| * √m * B < √f := (lt_div_iff₀ hB).1 h
  have h2 : (|M| * √m * B) ^ 2 < √f ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hm.le, Real.sq_sqrt hf] at h2
  have h3 : (b / 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg M) hm.le)
  calc (M * (b / 2)) ^ 2 * m = M ^ 2 * m * (b / 2) ^ 2 := by ring
    _ ≤ M ^ 2 * m * B ^ 2 := h4
    _ < f := h2
    _ ≤ _ := by linarith

lemma adm_ord {D : ℕ} {c₀ c₁ : ℝ} {b : ℕ} {c : Spins} (h : Near D c₀ c₁ b c) (hc : Fit c) : Adm (D / 2) c := by
  have hn := h.n_le
  unfold Spins.n at hn
  have h1 : |(c.a₄ : ℤ) - c.a₅| ≤ D := by
    have : |(c.a₄ : ℝ) - c.a₅| ≤ D := by linarith
    exact_mod_cast this
  have h2 := hc.k_even
  rw [Int.abs_eq_natAbs] at h1
  refine ⟨((c.a₄ : ℤ) - c.a₅).natAbs / 2, by omega, by rw [Int.abs_eq_natAbs]; omega⟩

/-! ### The assembly -/

lemma pos_of_window {D S a b c d : ℕ} {c₀ c₁ : ℝ} (h0 : 0 < c₀) (hb : 1 ≤ b) (h : InWindow D c₀ c₁ S a b c d) : 1 ≤ S := by
  by_contra hS
  obtain rfl : S = 0 := by omega
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 := h.2.2.2.2.2.1
  have h2 := mul_pos h0 (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < b / 2))
  rw [Nat.cast_zero, zero_div] at h1
  linarith

/-- **The gap from the four estimates.** -/
theorem arrGap_of_faces (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (h : Faces (D / 2) D (gam c₀ c₁))
    (hM : ∀ q ≤ D / 2, MixedMoments q D (gam c₀ c₁)) : ArrGap D c₀ c₁ := by
  have hc₁ := h0.trans h1
  obtain ⟨δ, hδ, hδ1, hc⟩ := core_of_faces h
  obtain ⟨C1, K1, hC1, f1⟩ := mass_rep hc
  obtain ⟨C2, K2, hC2, f2⟩ := mass_pair hc
  obtain ⟨C3, K3, hC3, f3⟩ := mass_two hδ hδ1 hc hM
  obtain ⟨b₀, hw⟩ := win_of_near D (c₁ := c₁) h0 (max (D + 1) (max K1 (max K2 K3)))
  refine ⟨1 / (c₁ * (C1 + C2 + C3 + 1)), by positivity, b₀ + D + 1, fun S a b c d hb hin => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, -, g7⟩ := id hin
  have big : ∀ σ, Fit (ord S a b c d σ) → InWin D (gam c₀ c₁) (ord S a b c d σ) ∧
      max (D + 1 : ℝ) (max K1 (max K2 K3)) ≤ kap (ord S a b c d σ) ∧ (b : ℝ) ≤ 2 * (ord S a b c d σ).b ∧
        0 < (ord S a b c d σ).b := fun σ hσ => hw b _ (by omega) (near_ord hin σ) hσ
  have hS : 1 ≤ S := pos_of_window h0 (by omega) hin
  have hDS : D < 8 * (S + 2) := by
    obtain ⟨σ, hσ⟩ := exists_fit hS g5
    have h3 := (le_max_left _ _).trans (big σ hσ).2.1
    have h4 : kap (ord S a b c d σ) = ((S : ℝ) + 1) / 2 := rfl
    rw [h4] at h3
    have : (D : ℝ) < 8 * (S + 2) := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
                                       linarith
    exact_mod_cast this
  obtain ⟨σ, hσ, hcase⟩ := order_all hS (by omega) hDS g1 g2 g3 g4 g5
  obtain ⟨w1, w2, w3, w4⟩ := big σ hσ
  have ad := adm_ord (near_ord hin σ) hσ
  have k := (le_max_right _ _).trans w2
  have k1 := (le_max_left _ _).trans k
  have k2 := (le_max_left _ _).trans ((le_max_right _ _).trans k)
  have k3 := (le_max_right _ _).trans ((le_max_right _ _).trans k)
  refine ⟨σ, hσ, fun w hon horth => ?_⟩
  refine gap_form hc₁ (by positivity) (Nat.cast_nonneg S) (Nat.cast_nonneg b) w4 w3 g7 (forceD_nonneg _ _) ?_
  change massD _ w ≤ (C1 + C2 + C3) * et _ w ^ 2
  have he := sq_nonneg (et (ord S a b c d σ) w)
  rcases hcase with u | u | u
  · exact (f1 _ w w1 k1 u hon).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  · exact (f2 _ w w1 ad k2 u hon horth).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  · exact (f3 _ w w1 ad k3 u hon).trans (mul_le_mul_of_nonneg_right (by linarith) he)

/-- **The count from the estimates (I), (II), (III).** The estimate (IV) is not used. -/
theorem arrCount_of_faces (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h : Faces (D / 2) D (gam c₀ c₁)) (M : ℝ) :
    ArrCount D c₀ c₁ M := by
  obtain ⟨δ, hδ, hδ1, hc⟩ := core_of_faces h
  obtain ⟨n, K₀, f⟩ := count_core hδ hδ1 hc (abs_nonneg M)
  obtain ⟨b₀, hw⟩ := win_of_near D (c₁ := c₁) h0 K₀
  refine ⟨n, b₀ + 1, fun S a b c d hb hin => ?_⟩
  have hS : 1 ≤ S := pos_of_window h0 (by omega) hin
  obtain ⟨σ, hσ⟩ := exists_fit hS hin.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4⟩ := hw b _ (by omega) (near_ord hin σ) hσ
  obtain ⟨P, hP⟩ := f _ w1 (adm_ord (near_ord hin σ) hσ) w2
  exact ⟨σ, hσ, P, fun w g1 g2 g3 => count_form (Nat.cast_nonneg b) w4 w3 g3 (forceD_nonneg _ _) (hP w g1 g2 g3)⟩

/-- **Theorem 1.1, the gap, from the four estimates**: this is the statement of `diameter_gap`. -/
theorem _root_.SquareRootGrowth.diameter_gap_of_faces (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁)
    (h : Faces (D / 2) D (gam c₀ c₁)) (hM : ∀ q ≤ D / 2, MixedMoments q D (gam c₀ c₁)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      gridMatrix 2 2 S a b c d ≠ 0 ∧ GapAtLeast (gridMatrix 2 2 S a b c d) (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) :=
  diameter_gap_of_arr D h0 h1 (arrGap_of_faces D h0 h1 h hM)

/-- **Theorem 1.1, the count, from the estimates (I), (II), (III)**: this is the statement of `diameter_count`. -/
theorem _root_.SquareRootGrowth.diameter_count_of_faces (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀)
    (h : Faces (D / 2) D (gam c₀ c₁)) (M : ℝ) :
    ∃ n b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      levelCount (gridMatrix 2 2 S a b c d) (M * ((b : ℝ) / 2)) ≤ n :=
  diameter_count_of_arr D M (arrCount_of_faces D h0 h M)

/-! ### A repeated outer spin: no moments, and (IV) is not used -/

/-- **The gap for a repeated outer spin** needs (I) without moments, (II) and (III) only. For `D ≤ 2` every
configuration has a repeated spin (`rep_of_two`). -/
theorem _root_.SquareRootGrowth.diameter_gap_rep (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁)
    (h : Faces 0 D (gam c₀ c₁)) : ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      (a = b ∨ b = c ∨ c = d) →
        gridMatrix 2 2 S a b c d ≠ 0 ∧ GapAtLeast (gridMatrix 2 2 S a b c d) (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) := by
  have hc₁ := h0.trans h1
  obtain ⟨δ, -, -, hc⟩ := core_of_faces h
  obtain ⟨C, K, hC, f⟩ := mass_rep hc
  obtain ⟨b₀, hw⟩ := win_of_near D (c₁ := c₁) h0 K
  obtain ⟨b₁, h2⟩ := diameter_ne_zero D h0 h1
  refine ⟨1 / (c₁ * (C + 1)), by positivity, b₀ + b₁ + 1, fun S a b c d hb hin hr => ⟨h2 S a b c d (by omega) hin, ?_⟩⟩
  obtain ⟨σ, hσ, he⟩ := order_rep (pos_of_window h0 (by omega) hin) hin.2.2.2.2.1 hr
  obtain ⟨w1, w2, w3, w4⟩ := hw b _ (by omega) (near_ord hin σ) hσ
  exact (ord_gap S a b c d σ _).1 (gap_of_arr hσ (by positivity) fun w hon _ =>
    gap_form hc₁ hC (Nat.cast_nonneg S) (Nat.cast_nonneg b) w4 w3 hin.2.2.2.2.2.2 (forceD_nonneg _ _) (f _ w w1 w2 he hon))

/-- **The count for a repeated outer spin.** -/
theorem _root_.SquareRootGrowth.diameter_count_rep (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h : Faces 0 D (gam c₀ c₁)) (M : ℝ) :
    ∃ n b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d → (a = b ∨ b = c ∨ c = d) →
      levelCount (gridMatrix 2 2 S a b c d) (M * ((b : ℝ) / 2)) ≤ n := by
  obtain ⟨δ, hδ, hδ1, hc⟩ := core_of_faces h
  obtain ⟨n, K₀, f⟩ := count_core hδ hδ1 hc (abs_nonneg M)
  obtain ⟨b₀, hw⟩ := win_of_near D (c₁ := c₁) h0 K₀
  refine ⟨n, b₀ + 1, fun S a b c d hb hin hr => ?_⟩
  obtain ⟨σ, hσ, he⟩ := order_rep (pos_of_window h0 (by omega) hin) hin.2.2.2.2.1 hr
  obtain ⟨w1, w2, w3, w4⟩ := hw b _ (by omega) (near_ord hin σ) hσ
  obtain ⟨P, hP⟩ := f _ w1 ⟨0, le_rfl, by rw [he]; simp⟩ w2
  rw [ord_level S a b c d σ]
  exact count_of_arr hσ P fun w g1 g2 g3 =>
    count_form (Nat.cast_nonneg b) w4 w3 g3 (forceD_nonneg _ _) (hP w g1 g2 g3)

/-- For `D ≤ 2` two of the four outer spins agree. -/
lemma rep_of_two {D S a b c d : ℕ} {c₀ c₁ : ℝ} (hD : D ≤ 2) (h : InWindow D c₀ c₁ S a b c d) : a = b ∨ b = c ∨ c = d := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  omega

end SquareRootGrowth.Diam
