/-
"Two Reflections at Fixed Common Spin", Lemma 3.1 (the low end): the expansion at all sites of the grid (`left_solution_P`), for `0 < p ≤ P` with any
`P`, and a joint eigenfunction that is not zero (`left_nonzero`).
-/
import TwoReflections.LeftTower

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R a dn : ℕ} {κ : ℤ} {P : ℝ}

/-- The two waves of the frozen statement. -/
noncomputable def fw (S a dn R j : ℕ) (N p : ℝ) : ℂ := (N : ℂ) ^ (-(p * I)) + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - j) * (N : ℂ) ^ (p * I)

lemma fw_norm (S a dn R j : ℕ) {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) : ‖fw S a dn R j N p‖ ≤ 2 := by
  have h1 : ‖(N : ℂ) ^ (-(p * I))‖ = 1 := by
    have := Waves.norm_wave hN (-p); push_cast at this; rwa [neg_mul] at this
  have h2 : ‖(N : ℂ) ^ (p * I)‖ = 1 := Waves.norm_wave hN p
  rw [fw]
  refine (norm_add_le _ _).trans ?_
  rw [h1, norm_mul, norm_mul, norm_mul, h2, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_pow, one_mul, mul_one, mul_one]
  linarith [norm_reflLeft S a dn R hp]

/-- One diagonal, late sites. -/
lemma diag_late {G : ℝ → Fun} {α β : ℝ → ℂ} {c₀ : ℝ} (h : Tow S R a dn κ P G α β c₀) {j : ℕ} (hj : j ≤ S) : ∃ (K : ℝ) (t₀ : ℕ), 0 ≤ K ∧ ∀ p, 0 < p → p ≤ P → ∀ t, t₀ ≤ t →
    ‖(ni S j t : ℂ) ^ κ * ((α p)⁻¹ * G p ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ))) - pr S R j * fw S a dn R j (ni S j t) p‖ ≤ K / (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  have w1 := wave_at (P := P) (-1) (((j : ℝ) + S / 2 + 1) / 2)
  have w2 := wave_at (P := P) 1 (((j : ℝ) + S / 2 + 1) / 2)
  have E' := (h.lev.exp j).err.sub ((app_const (P := P) (pr S R j)).mul (((app_self h.lev.ha).mul w1).add (((app_const ((-1) ^ j)).mul (app_self h.lev.hb)).mul w2))).err
  have E₀ : App P (fun z => qf S κ G j z - pr S R j * (α z.1 * (((z.2 : ℝ) + ((j : ℝ) + S / 2 + 1) / 2 : ℝ) : ℂ) ^ (((-1 * z.1 : ℝ) : ℂ) * I) +
      (-1) ^ j * β z.1 * (((z.2 : ℝ) + ((j : ℝ) + S / 2 + 1) / 2 : ℝ) : ℂ) ^ (((1 * z.1 : ℝ) : ℂ) * I))) fun _ => 0 :=
    ⟨E'.congr_left fun z => by simp only [ww]; generalize (((z.2 : ℝ) + ((j : ℝ) + S / 2 + 1) / 2 : ℝ) : ℂ) = Y; ring, isBigO_const_const (0 : ℂ) one_ne_zero _⟩
  obtain ⟨K, t₀, hK, H⟩ := E₀.exists_bound
  have hc := h.pos
  refine ⟨c₀⁻¹ * K, t₀, by positivity, fun p hp hp' t ht => ?_⟩
  have E := H p hp hp' t ht
  have a1 := h.low p hp hp'
  have a0 : α p ≠ 0 := norm_pos_iff.1 (hc.trans_le a1)
  rw [sub_zero, h.refl p hp hp'] at E
  simp only [qf] at E
  have x1 : (((-1 * p : ℝ) : ℂ) * I) = -(p * I) := by push_cast; ring
  have x2 : (((1 * p : ℝ) : ℂ) * I) = p * I := by push_cast; ring
  have n1 : (t : ℝ) + ((j : ℝ) + S / 2 + 1) / 2 = ni S j t := rfl
  rw [x1, x2, n1] at E
  have sg : ((-1 : ℂ)) ^ (S + 1) * (-1) ^ (S - j) = -(-1) ^ j := by
    rw [← pow_add, show S + 1 + (S - j) = j + 1 + 2 * (S - j) by omega, pow_add, pow_mul, pow_succ]; norm_num
  rw [fw]
  generalize (ni S j t : ℂ) ^ (-(p * I)) = w₁ at *
  generalize (ni S j t : ℂ) ^ (p * I : ℂ) = w₂ at *
  have id : (ni S j t : ℂ) ^ κ * ((α p)⁻¹ * G p ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ))) - pr S R j * (w₁ + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - j) * w₂) =
      (α p)⁻¹ * ((ni S j t : ℂ) ^ κ * G p ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ)) - pr S R j * (α p * w₁ + (-1) ^ j * (-reflLeft S a dn R p * α p) * w₂)) := by
    have := inv_mul_cancel₀ a0
    linear_combination (-pr S R j * reflLeft S a dn R p * w₂) * sg + pr S R j * (w₁ - (-1) ^ j * reflLeft S a dn R p * w₂) * this
  rw [id, norm_mul, norm_inv, mul_div_assoc]
  exact mul_le_mul (inv_anti₀ hc a1) E (norm_nonneg _) (by positivity)

/-- The solutions are not zero: the diagonals `0` and `1` see the incoming wave. -/
lemma Tow.ne_zero {G : ℝ → Fun} {α β : ℝ → ℂ} {c₀ : ℝ} (h : Tow S R a dn κ P G α β c₀) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ P) : G p ≠ 0 := fun hz => by
  have p0 : pr S R 0 = 1 := by simp [pr, profile, Polynomial.coeff_zero_eq_eval_zero]
  have p1 : pr S R 1 = R := by
    have := pr_three hRS hR 0
    rw [pm, ite_eq_left rfl, p0] at this
    push_cast at this; linear_combination this
  obtain ⟨K, t₀, hK, H⟩ := (h.lev.exp 0).exists_bound
  obtain ⟨K', t₀', hK', H'⟩ := (h.lev.exp 1).exists_bound
  have T : Tendsto (fun t : ℕ => (K + K') / (((t : ℝ) + 1) ^ (3 / 4 : ℝ))) atTop (nhds 0) :=
    (Waves.root_tendsto.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_div_atTop _
  obtain ⟨t, h1, h2, h3⟩ := ((T.eventually (gt_mem_nhds (mul_pos two_pos h.pos))).and ((eventually_ge_atTop t₀).and (eventually_ge_atTop t₀'))).exists
  have a1 := H p hp hp' t h2
  have a2 := H' p hp hp' t h3
  have q0 : ∀ j, qf S κ G j (p, t) = 0 := fun j => by simp [qf, hz]
  rw [q0, p0, one_mul, zero_sub, norm_neg] at a1
  rw [q0, p1, zero_sub, norm_neg, norm_mul, Complex.norm_natCast] at a2
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have a3 : ‖ww α β 1 (p, t)‖ ≤ K' / (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := (le_mul_of_one_le_left (norm_nonneg _) r1).trans a2
  have e : ww α β 0 (p, t) + ww α β 1 (p, t) = 2 * (α p * wave (-1) (p, t)) := by simp only [ww]; ring
  have a4 := norm_add_le (ww α β 0 (p, t)) (ww α β 1 (p, t))
  rw [e, norm_mul, norm_mul, wave_norm, Complex.norm_ofNat, mul_one] at a4
  have := h.low p hp hp'
  rw [add_div] at h1
  linarith

/-- One site. -/
lemma site_bound {G : ℝ → Fun} {α β : ℝ → ℂ} {c₀ : ℝ} (h : Tow S R a dn κ P G α β c₀) (i k : ℤ) (j : ℕ) {N : ℝ} (hN : 0 < N) : ∃ K, 0 ≤ K ∧ ∀ p, 0 < p → p ≤ P →
    ‖(N : ℂ) ^ κ * ((α p)⁻¹ * G p i k) - pr S R j * fw S a dn R j N p‖ ≤ K := by
  obtain ⟨C, hC⟩ := h.bd i k
  have hc := h.pos
  refine ⟨‖(N : ℂ) ^ κ‖ * (c₀⁻¹ * |C|) + ‖pr S R j‖ * 2, by positivity, fun p hp hp' => ?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_inv]
  have := h.low p hp hp'
  have := (hC p hp hp').trans (le_abs_self C)
  have := fw_norm S a dn R j hN hp.ne'
  gcongr

/-- **The left problem, solved**, for `0 < p ≤ P`, with the error `O(N^(-3/4))`. -/
theorem left_solution_strong_P (hpar : dn % 2 = S % 2) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) (P : ℝ) : ∃ C : ℝ, ∀ p, 0 < p → p ≤ P →
    ∃ g, IsLeft S (-a) dn R (p * I) g ∧ g ≠ 0 ∧ ∀ i k, OnGrid S (-a) dn i k →
      ‖((rowN S i k ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k - profile S R (diag S i k) *
          ((rowN S i k : ℂ) ^ (-(p * I)) + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - diag S i k) * (rowN S i k : ℂ) ^ (p * I))‖ ≤
        C * rowN S i k ^ (-(3 / 4) : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q, S = R + 2 * q := ⟨(S - R) / 2, by omega⟩
  set S := R + 2 * q with hS
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, 2 * κ = (S : ℤ) + 4 - 2 * a + dn := ⟨((S : ℤ) + 4 - 2 * a + dn) / 2, by omega⟩
  obtain ⟨G, α, β, c₀, h⟩ := tower (a := a) hR0 (by omega) P q hκ
  rw [← hS] at h
  have hκ' : ((S : ℝ) / 2 + 2 - a + dn / 2) = κ := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this ⊢; linarith
  choose! K t₀ hK H using fun j (hj : j ≤ S) => diag_late h hj
  -- the constant of a diagonal
  have D : ∀ j ≤ S, ∃ C, 0 ≤ C ∧ ∀ p, 0 < p → p ≤ P → ∀ i k, OnGrid S (-a) dn i k → diag S i k = j →
      ‖(rowN S i k : ℂ) ^ κ * ((α p)⁻¹ * G p i k) - pr S R j * fw S a dn R j (rowN S i k) p‖ ≤ C * rowN S i k ^ (-(3 / 4) : ℝ) := fun j hj => by
    have pos : ∀ t : ℕ, 0 < rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) ∨ rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) ≤ 0 := fun t => lt_or_ge _ _
    have F : ∀ t : ℕ, ∃ M, 0 ≤ M ∧ (0 < rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) → ∀ p, 0 < p → p ≤ P →
        ‖(rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) : ℂ) ^ κ * ((α p)⁻¹ * G p ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ))) -
          pr S R j * fw S a dn R j (rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ))) p‖ ≤ M * rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) ^ (-(3 / 4) : ℝ)) := fun t => by
      rcases pos t with h0 | h0
      · obtain ⟨M, hM, hb⟩ := site_bound h ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) j h0
        have r0 := Real.rpow_pos_of_pos h0 (-(3 / 4))
        exact ⟨M / rowN S ((t : ℤ) - S + j) ((t : ℤ) - S + (S / 2 : ℕ)) ^ (-(3 / 4) : ℝ), by positivity, fun _ p hp hp' => by rw [div_mul_cancel₀ _ r0.ne']; exact hb p hp hp'⟩
      · exact ⟨0, le_rfl, fun h1 => absurd h1 (not_lt.2 h0)⟩
    choose M hM0 hM using F
    refine ⟨K j * ((S + 1) ^ (3 / 4 : ℝ)) + ∑ t ∈ Finset.range (t₀ j + S), M t, add_nonneg (mul_nonneg (hK j hj) (by positivity)) (Finset.sum_nonneg fun t _ => hM0 t), fun p hp hp' i k hon hd => ?_⟩
    have g1 := (abs_nonneg _).trans hon.1
    have g2 := (abs_nonneg _).trans hon.2.1
    have g3 := abs_le.1 hon.2.2.1
    have hN : 0 < rowN S i k := by
      have : (0 : ℝ) ≤ i := by exact_mod_cast g1
      have : (0 : ℝ) ≤ ((2 * k + (S % 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast g2
      rw [Int.cast_add, Int.cast_natCast] at this
      rw [Int.cast_mul, Int.cast_ofNat] at this
      unfold rowN; linarith
    have r0 := Real.rpow_pos_of_pos hN (-(3 / 4))
    unfold diag at hd
    have e1 : i = k - (S / 2 : ℕ) + j := by push_cast; omega
    by_cases late : (t₀ j : ℤ) ≤ k - (S / 2 : ℕ)
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, k = t + (S / 2 : ℕ) := ⟨(k - (S / 2 : ℕ)).toNat, by omega⟩
      have e2 : i = (t : ℤ) + j := by omega
      subst ht e2
      have E := H j hj p hp hp' t (by omega)
      rw [ni_eq] at hN r0 ⊢
      refine E.trans ?_
      have n1 : ni S j t ≤ (S + 1) * ((t : ℝ) + 1) := by
        have : (j : ℝ) ≤ S := by exact_mod_cast hj
        have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
        have s0 : (0 : ℝ) ≤ S := S.cast_nonneg
        unfold ni; nlinarith
      have n2 : ((ni S j t) ^ (3 / 4 : ℝ)) ≤ ((S + 1) ^ (3 / 4 : ℝ)) * (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; exact Real.rpow_le_rpow hN.le n1 (by norm_num)
      have n3 : (ni S j t) ^ (-(3 / 4) : ℝ) = 1 / ((ni S j t) ^ (3 / 4 : ℝ)) := by rw [Real.rpow_neg hN.le, one_div]
      have n4 : 0 < ((ni S j t) ^ (3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN _
      have n5 : K j / (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ K j * ((S + 1) ^ (3 / 4 : ℝ)) * (1 / ((ni S j t) ^ (3 / 4 : ℝ))) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) n4, mul_assoc]
        exact mul_le_mul_of_nonneg_left n2 (hK j hj)
      rw [n3]
      refine n5.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hM0 t)) (by positivity))
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, k = (t : ℤ) - S + (S / 2 : ℕ) := ⟨(k - (S / 2 : ℕ) + S).toNat, by omega⟩
      have e2 : i = (t : ℤ) - S + j := by omega
      subst ht e2
      refine (hM t hN p hp hp').trans (mul_le_mul_of_nonneg_right ?_ r0.le)
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (hK j hj) (by positivity)))
      exact Finset.single_le_sum (f := M) (fun t _ => hM0 t) (Finset.mem_range.2 (by omega))
  choose! C hC0 hC using D
  refine ⟨∑ j ∈ Finset.range (S + 1), C j, fun p hp hp' => ⟨fun i k => (α p)⁻¹ * G p i k, (h.lev.left p hp hp').smul _, fun hz => ?_, fun i k hon => ?_⟩⟩
  · -- not zero, from the diagonals `0` and `1`
    refine h.ne_zero hR0 hRS hR hp hp' ?_
    funext i k
    exact (mul_eq_zero.1 (congrFun (congrFun hz i) k)).resolve_left (inv_ne_zero (norm_pos_iff.1 (h.pos.trans_le (h.low p hp hp'))))
  · have dj : diag S i k ≤ S := by
      have g3 := abs_le.1 hon.2.2.1
      unfold diag; omega
    have hN : 0 ≤ rowN S i k := by
      have g1 := (abs_nonneg _).trans hon.1
      have g2 := (abs_nonneg _).trans hon.2.1
      have : (0 : ℝ) ≤ i := by exact_mod_cast g1
      have : (0 : ℝ) ≤ ((2 * k + (S % 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast g2
      rw [Int.cast_add, Int.cast_natCast] at this
      rw [Int.cast_mul, Int.cast_ofNat] at this
      unfold rowN; linarith
    rw [hκ', Real.rpow_intCast, ofReal_zpow]
    exact (hC _ dj p hp hp' i k hon rfl).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun j hj => hC0 j (by have := Finset.mem_range.1 hj; omega)) (Finset.mem_range.2 (by omega))) (Real.rpow_nonneg hN _))

/-- The strong form for `0 < p ≤ 1`: `left_solution` of `Left.lean` with the error `O(N^(-3/4))`, and `g ≠ 0`. -/
theorem left_solution_strong (hpar : dn % 2 = S % 2) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∃ C : ℝ, ∀ p ∈ Set.Ioc (0 : ℝ) 1,
    ∃ g, IsLeft S (-a) dn R (p * I) g ∧ g ≠ 0 ∧ ∀ i k, OnGrid S (-a) dn i k →
      ‖((rowN S i k ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k - profile S R (diag S i k) *
          ((rowN S i k : ℂ) ^ (-(p * I)) + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - diag S i k) * (rowN S i k : ℂ) ^ (p * I))‖ ≤
        C * rowN S i k ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C, h⟩ := left_solution_strong_P (a := a) hpar hR0 hRS hR 1
  exact ⟨C, fun p hp => h p hp.1 hp.2⟩

/-- On the grid the rows are at least `1 / 2`, so the strong error is below the weak one. -/
lemma strong_weak {m dn i k : ℤ} (hon : OnGrid S m dn i k) (C : ℝ) : C * rowN S i k ^ (-(3 / 4) : ℝ) ≤ 2 * |C| * rowN S i k ^ (-(1 / 2) : ℝ) := by
  have hN : 1 / 2 ≤ rowN S i k := by
    have g1 := (abs_nonneg _).trans hon.1
    have g2 := (abs_nonneg _).trans hon.2.1
    have : (0 : ℝ) ≤ i := by exact_mod_cast g1
    have : (0 : ℝ) ≤ ((2 * k + (S % 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast g2
    rw [Int.cast_add, Int.cast_natCast] at this
    rw [Int.cast_mul, Int.cast_ofNat] at this
    unfold rowN; linarith
  have h0 : 0 < rowN S i k := by linarith
  have e : rowN S i k ^ (-(3 / 4) : ℝ) = rowN S i k ^ (-(1 / 4) : ℝ) * rowN S i k ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add h0]; norm_num
  have h1 : rowN S i k ^ (-(1 / 4) : ℝ) ≤ 2 := by
    calc rowN S i k ^ (-(1 / 4) : ℝ) ≤ (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [Real.rpow_neg_one]; norm_num
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
  calc C * rowN S i k ^ (-(1 / 4) : ℝ) ≤ |C| * rowN S i k ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg h0.le _)
    _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = 2 * |C| := mul_comm _ _

/-- **The left problem, solved**, for `0 < p ≤ P`; the error in the form of `Left.lean`. -/
theorem left_solution_P (hpar : dn % 2 = S % 2) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) (P : ℝ) : ∃ C : ℝ, ∀ p, 0 < p → p ≤ P →
    ∃ g, IsLeft S (-a) dn R (p * I) g ∧ g ≠ 0 ∧ ∀ i k, OnGrid S (-a) dn i k →
      ‖((rowN S i k ^ ((S : ℝ) / 2 + 2 - a + dn / 2) : ℝ) : ℂ) * g i k - profile S R (diag S i k) *
          ((rowN S i k : ℂ) ^ (-(p * I)) + (-1) ^ (S + 1) * reflLeft S a dn R p * (-1) ^ (S - diag S i k) * (rowN S i k : ℂ) ^ (p * I))‖ ≤
        C * rowN S i k ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, h⟩ := left_solution_strong_P (a := a) hpar hR0 hRS hR P
  exact ⟨2 * |C|, fun p hp hp' => (h p hp hp').imp fun g hg => ⟨hg.1, hg.2.1, fun i k hon => (hg.2.2 i k hon).trans (strong_weak hon C)⟩⟩

end TwoReflections.Left
