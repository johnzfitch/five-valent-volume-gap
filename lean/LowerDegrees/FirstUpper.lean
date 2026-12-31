/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.3: the size of the spread array. In the
row `n` it is `b_n / L` up to `O(n^{-5/2})` for `n > 8L`, and `O(n^{-5/2})` for `n ≤ 8L`.
-/
import LowerDegrees.FirstSpread
import LowerDegrees.FirstLocal
import LowerDegrees.FirstConst

namespace LowerDegrees

open Finset ThreeSpin SharpSlope

theorem firstP_tele (M : ℕ) : firstP (M + 1) * (1 / (((M + 1 : ℕ) : ℝ) + 1)) ≤ 2 * firstP M - 2 * firstP (M + 1) := by
  have q := firstP_sqrt M
  have p0 := firstP_pos M
  have p1 := firstP_pos (M + 1)
  have a0 : firstP M * √((M : ℝ) + 1) = 1 := by unfold firstP; field_simp
  have a1 : firstP (M + 1) * √((M : ℝ) + 2) = 1 := by
    unfold firstP; push_cast; rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]; field_simp
  have a2 : 1 / (((M + 1 : ℕ) : ℝ) + 1) = firstP (M + 1) ^ 2 := (firstP_sq _).symm
  rw [a2]
  have t := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2 * (firstP M * firstP (M + 1)))
  have t2 : 2 * (firstP M * firstP (M + 1)) * √((M : ℝ) + 1) = 2 * firstP (M + 1) := by
    linear_combination 2 * firstP (M + 1) * a0
  have t3 : 2 * (firstP M * firstP (M + 1)) * √((M : ℝ) + 2) = 2 * firstP M := by
    linear_combination 2 * firstP M * a1
  have t4 : firstP (M + 1) * firstP (M + 1) ^ 2 ≤ firstP M * firstP (M + 1) * firstP (M + 1) := by
    have := mul_le_mul_of_nonneg_right (firstP_succ M) (sq_nonneg (firstP (M + 1)))
    linarith
  rw [mul_add, t2, t3] at t
  linarith

theorem firstP_tail (h H : ℕ) : ∑ u ∈ Ioc h H, firstP u * (1 / ((u : ℝ) + 1)) ≤ 2 * firstP h := by
  rcases Nat.lt_or_ge H h with hH | hH
  · rw [Ioc_eq_empty (by omega), sum_empty]; have := firstP_pos h; positivity
  have : ∑ u ∈ Ioc h H, firstP u * (1 / ((u : ℝ) + 1)) ≤ 2 * firstP h - 2 * firstP H := by
    induction H, hH using Nat.le_induction with
    | base => simp
    | succ H hH ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one (by omega), sum_insert (by simp)]
      have := firstP_tele H
      linarith
  have := firstP_pos H
  linarith

theorem fsC_decay {m : ℕ} (hm : 1 ≤ m) : ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ a b r h : ℕ, a + 2 ≤ b → r ≤ a →
    |fsC b m a r h| ≤ K * firstP h * Real.exp (-(ε * (((h : ℝ) + 1) / layerScale b m a r))) := by
  obtain ⟨K, ε, hK, hε, H⟩ := first_norm hm
  refine ⟨2 * K, ε, by positivity, hε, fun a b r h hab hr => ?_⟩
  have N0 := firstScale_pos (m := m) hab r
  obtain ⟨N, hN⟩ : ∃ N, N = layerScale b m a r := ⟨_, rfl⟩
  unfold fsC
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t : ∀ u ∈ Ioc h (r / 2), |transfer b m a r m u| ≤
      K * Real.exp (-(ε * (((h : ℝ) + 1) / layerScale b m a r))) * (firstP u * (1 / ((u : ℝ) + 1))) := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hu
    obtain ⟨β, e, -, hβ⟩ := H a b r hab hr u (by omega)
    have p := firstP_pos u
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ firstP u * (1 / ((u : ℝ) + 1)))]
    refine mul_le_mul_of_nonneg_right (hβ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)) (by positivity)
    have : (h : ℝ) ≤ u := by exact_mod_cast h1.le
    have : ((h : ℝ) + 1) / layerScale b m a r ≤ ((u : ℝ) + 1) / layerScale b m a r := by gcongr
    linarith [mul_le_mul_of_nonneg_left this hε.le]
  refine (sum_le_sum t).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (firstP_tail h (r / 2)) (by positivity)).trans (le_of_eq (by ring))

theorem first_absorb {ε : ℝ} (hε : 0 < ε) : ∃ E : ℝ, 0 ≤ E ∧ ∀ y : ℝ, 0 ≤ y →
    (1 + y ^ 2 + y ^ 4) * Real.exp (-(ε * y)) ≤ E := by
  refine ⟨1 + 2 / ε ^ 2 + 24 / ε ^ 4, by positivity, fun y hy => ?_⟩
  have x0 : 0 ≤ ε * y := by positivity
  have h2 := Real.pow_div_factorial_le_exp (ε * y) x0 2
  have h4 := Real.pow_div_factorial_le_exp (ε * y) x0 4
  have h0 := Real.one_le_exp x0
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at h2
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have a2 : y ^ 2 ≤ 2 / ε ^ 2 * Real.exp (ε * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [mul_pow ε y 2]
  have a4 : y ^ 4 ≤ 24 / ε ^ 4 * Real.exp (ε * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [mul_pow ε y 4]
  linarith

section
variable {b m a r : ℕ}

theorem fst_linkV (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) {d : ℕ} (hd : d + 1 ≤ r) :
    |linkV (rayZ a) b m a (r - d) - 1| ≤ 3 * (1 / layerScale b m a r) ^ 2 + 8 * (d : ℝ) ^ 2 / (b : ℝ) ^ 2 := by
  have u := fstU_near (m := m) hm hab (by omega : d ≤ r)
  have U := fstU_bounds (m := m) hab (by omega : r - d ≤ a + 1)
  have eρ : firstDen b m a r / b = 1 / layerScale b m a r := by rw [firstScale_eq, one_div_div]
  rw [eρ] at u
  refine le_trans ?_ u
  obtain ⟨j, hj⟩ : ∃ j, r - d = j + 1 := ⟨r - d - 1, by omega⟩
  rw [hj] at U ⊢
  have ja : (j : ℝ) ≤ a := by exact_mod_cast (by omega : j ≤ a)
  obtain ⟨q, hq⟩ : ∃ q, q = linkV (rayZ a) b m a (j + 1) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; unfold linkV; positivity
  have qq : q ^ 2 = 1 - fstU b m a (j + 1) := by
    rw [hq]; unfold linkV fstU
    rw [Nat.add_sub_cancel, first_link (by omega), div_pow,
      Real.sq_sqrt (by push_cast; exact mul_nonneg (by positivity) (by linarith))]
    push_cast; field_simp; ring
  rw [← hq]
  have q1 : q ≤ 1 := by nlinarith [U.1]
  rw [abs_of_nonpos (by linarith)]
  nlinarith

theorem fst_linkP (hm : 1 ≤ m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ b n : ℕ, 1 ≤ n → n ≤ b →
    |simP b m n - 1| ≤ M * (1 / (n : ℝ) ^ 2 + ((n : ℝ) / b) ^ 2) := by
  obtain ⟨K, hK, H⟩ := simP_near hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c0 : 0 ≤ ((m : ℝ) ^ 2 - 1 / 4) / 2 := by nlinarith
  refine ⟨((m : ℝ) ^ 2 - 1 / 4) / 2 + K, by positivity, fun b n h1 h2 => ?_⟩
  have h := H b n n (by omega) h1 h2 (Or.inr rfl)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have e : (1 / (n : ℝ)) ^ 3 ≤ (1 / (n : ℝ)) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith)).2 n1) (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = ((m : ℝ) ^ 2 - 1 / 4) / 2 := ⟨_, rfl⟩
  rw [← hc] at h c0 ⊢
  have e2 : 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 := by rw [one_div_pow]
  rw [e2]
  have p : 0 ≤ (1 / (n : ℝ)) ^ 2 := by positivity
  have p2 : 0 ≤ ((n : ℝ) / b) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left e hK
  obtain ⟨g1, g2⟩ := abs_le.1 h
  have k1 := mul_nonneg c0 p
  have k2 := mul_nonneg c0 p2
  have k3 := mul_nonneg hK p2
  have k4 := mul_nonneg hK p
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

set_option maxHeartbeats 800000 in
/-- The rows `1 ≤ h + 1 ≤ r / 2` of the array. -/
theorem fsx_size {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b a r L i l h : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L → l < L →
    1 ≤ i → h + 1 = i + l → h + 1 ≤ r / 2 → 4 * l ≤ i + l → i + 2 * l ≤ r →
    |fsx b m a r L i l - (if 8 * (L : ℝ) ≤ (h : ℝ) + 1 then transfer b m a r m (h + 1) / L else 0)| ≤
      K * (firstP h * (1 / ((h : ℝ) + 1) ^ 2)) := by
  obtain ⟨B, ε, hB, hε, nrm⟩ := first_norm hm
  obtain ⟨C, δ, hC, hδ, dec⟩ := fsC_decay hm
  obtain ⟨E, hE, abso⟩ := first_absorb hδ
  obtain ⟨M, hM, lp⟩ := fst_linkP hm
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 32 + 4 * M := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨24 * B + 96 * C + 4 * (Q * (C * E)), by positivity, fun b a r L i l h hab hr hL hlL hi hh hH hl hd => ?_⟩
  have N0 := firstScale_pos (m := m) hab r
  have NB := firstScale_sq (m := m) hab r
  have LV := fun d (hd : d + 1 ≤ r) => fst_linkV (m := m) hm hab hr hd
  have D0 := dec a b r h hab hr
  have D1 := dec a b r (h + 1) hab hr
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have p := firstP_pos h
  rw [fsx_main hi hh hH]
  obtain ⟨N, hN⟩ : ∃ N, N = layerScale b m a r := ⟨_, rfl⟩
  rw [← hN] at N0 NB LV D0 D1
  obtain ⟨T, hT⟩ : ∃ T, T = (h : ℝ) + 1 := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have T0 : 0 < T := by linarith
  have eT : T = (i : ℝ) + l := by rw [hT]; exact_mod_cast hh
  have lT : 4 * (l : ℝ) ≤ T := by rw [eT]; exact_mod_cast hl
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  -- the errors of the links
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / T ^ 2 * (1 + (T / N) ^ 2 + (T / N) ^ 4) := ⟨_, rfl⟩
  have Z1 : 1 / T ^ 2 ≤ Z := by
    rw [hZ]; refine le_mul_of_one_le_right (by positivity) ?_
    have : 0 ≤ (T / N) ^ 2 + (T / N) ^ 4 := by positivity
    linarith
  have eZ : Z = 1 / T ^ 2 + 1 / N ^ 2 + T ^ 2 / N ^ 4 := by rw [hZ]; field_simp
  have z1 : 0 ≤ 1 / N ^ 2 := by positivity
  have z2 : 0 ≤ T ^ 2 / N ^ 4 := by positivity
  have z3 : 0 ≤ 1 / T ^ 2 := by positivity
  have hb2 : T ^ 2 / (b : ℝ) ^ 2 ≤ T ^ 2 / N ^ 4 := by
    refine div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) ?_
    calc N ^ 4 = (N ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg N) NB 2
  have lq : ∀ d : ℕ, d + 1 ≤ r → (d : ℝ) ≤ 2 * T → |linkV (rayZ a) b m a (r - d) - 1| ≤ Q * Z := by
    intro d h1 h2
    refine (LV d h1).trans ?_
    have a1 : 8 * (d : ℝ) ^ 2 / (b : ℝ) ^ 2 ≤ 32 * (T ^ 2 / (b : ℝ) ^ 2) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := pow_le_pow_left₀ (Nat.cast_nonneg d) h2 2
      nlinarith
    have a2 : 32 * Z ≤ Q * Z := mul_le_mul_of_nonneg_right (by rw [hQ]; linarith) (z3.trans Z1)
    rw [one_div_pow]
    linarith
  have lp : ∀ n : ℕ, 1 ≤ n → n ≤ b → T / 2 ≤ n → (n : ℝ) ≤ 2 * T → |simP b m n - 1| ≤ Q * Z := by
    intro n h1 h2 h3 h4
    refine (lp b n h1 h2).trans ?_
    have a1 : 1 / (n : ℝ) ^ 2 ≤ 4 * (1 / T ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by have : (0 : ℝ) < n := by linarith
                                           positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    have a2 : ((n : ℝ) / b) ^ 2 ≤ 4 * (T ^ 2 / (b : ℝ) ^ 2) := by
      rw [div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := pow_le_pow_left₀ (Nat.cast_nonneg n) h4 2
      nlinarith
    calc _ ≤ M * (4 * Z) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ ≤ Q * Z := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hQ]; linarith) (z3.trans Z1)
  -- the sums of the transfer
  obtain ⟨X, hX⟩ : ∃ X, X = C * firstP h * Real.exp (-(δ * (T / N))) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have c0 : |fsC b m a r h| ≤ X := by rw [hX, hT]; exact D0
  have c1 : |fsC b m a r (h + 1)| ≤ X := by
    refine D1.trans ?_
    rw [hX]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (firstP_succ h) hC) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity)
    have : T / N ≤ (((h + 1 : ℕ) : ℝ) + 1) / N := by rw [hT]; push_cast; gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left this hδ.le]
  have XZ : X * Z ≤ C * E * (firstP h * (1 / T ^ 2)) := by
    have := mul_le_mul_of_nonneg_left (abso (T / N) (by positivity)) (by positivity : 0 ≤ C * firstP h * (1 / T ^ 2))
    rw [hX, hZ]
    calc _ = C * firstP h * (1 / T ^ 2) * ((1 + (T / N) ^ 2 + (T / N) ^ 4) * Real.exp (-(δ * (T / N)))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have X1 : X ≤ C * firstP h := by
    rw [hX]; refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ δ * (T / N) := by positivity
    linarith
  have err : ∀ g c Φ : ℝ, |g| ≤ Q * Z → |c| ≤ X → 0 ≤ Φ → Φ ≤ 1 → |g * (c * Φ)| ≤ Q * (C * E) * (firstP h * (1 / T ^ 2)) := by
    intro g c Φ h1 h2 h3 h4
    rw [abs_mul, abs_mul, abs_of_nonneg h3]
    have QZ : 0 ≤ Q * Z := mul_nonneg Q0 (z3.trans Z1)
    calc _ ≤ Q * Z * (X * 1) := by gcongr
      _ = Q * (X * Z) := by ring
      _ ≤ Q * (C * E * (firstP h * (1 / T ^ 2))) := mul_le_mul_of_nonneg_left XZ Q0
      _ = _ := by ring
  rw [← hT]
  have Φb := fun u (hu : 0 ≤ u) => fcΦ_bounds (t := T) L0 T0 hu
  have Φb' := fun u (hu : 0 ≤ u) => fcΦ_bounds (t := T + 1) L0 (by linarith) hu
  have Y0 : 0 ≤ Q * (C * E) * (firstP h * (1 / T ^ 2)) := by positivity
  have iT : T / 2 ≤ i := by linarith
  have iT' : (i : ℝ) ≤ T := by linarith
  have e1 := err (simP b m i - 1) (fsC b m a r h) (fcΦ L T (l + 1)) (lp i hi (by omega) iT (by linarith)) c0
    (Φb _ (by positivity)).1 (Φb _ (by positivity)).2
  have e2 : |(linkV (rayZ a) b m a (r - i - 2 * l) - 1) * (fsC b m a r (h + 1) * fcΦ L (T + 1) (l + 1))| ≤
      Q * (C * E) * (firstP h * (1 / T ^ 2)) := by
    refine err _ _ _ ?_ c1 (Φb' _ (by positivity)).1 (Φb' _ (by positivity)).2
    rw [show r - i - 2 * l = r - (i + 2 * l) by omega]
    exact lq _ (by omega) (by push_cast; linarith)
  have e3 : |(if 1 ≤ l then (simP b m (i + 1) - 1) * (fsC b m a r (h + 1) * fcΦ L (T + 1) l) -
      (linkV (rayZ a) b m a (r - i - 2 * l + 1) - 1) * (fsC b m a r h * fcΦ L T l) else 0)| ≤
      2 * (Q * (C * E) * (firstP h * (1 / T ^ 2))) := by
    split_ifs with hl1
    · have f1 := err (simP b m (i + 1) - 1) (fsC b m a r (h + 1)) (fcΦ L (T + 1) l)
        (lp (i + 1) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith)) c1
        (Φb' _ (by positivity)).1 (Φb' _ (by positivity)).2
      have f2 := err (linkV (rayZ a) b m a (r - i - 2 * l + 1) - 1) (fsC b m a r h) (fcΦ L T l) (by
        rw [show r - i - 2 * l + 1 = r - (i + 2 * l - 1) by omega]
        refine lq _ (by omega) ?_
        rw [Nat.cast_sub (by omega)]; push_cast; linarith) c0
        (Φb _ (by positivity)).1 (Φb _ (by positivity)).2
      exact (abs_sub _ _).trans (by linarith)
    · rw [abs_zero]; positivity
  -- the frozen part
  have main : |fsC b m a r (h + 1) * fcρ L (T + 1) l - fsC b m a r h * fcρ L T l -
      (if 8 * (L : ℝ) ≤ T then transfer b m a r m (h + 1) / L else 0)| ≤
        (24 * B + 96 * C) * (firstP h * (1 / T ^ 2)) := by
    have st := fsC_step (b := b) (m := m) (a := a) hH
    split_ifs with h8
    · have hl1 : (l : ℝ) + 1 ≤ L := by exact_mod_cast hlL
      rw [fcρ_high L0 h8 hl1, fcρ_high L0 (by linarith) hl1, ← st]
      rw [show fsC b m a r (h + 1) * (1 / L) - fsC b m a r h * (1 / L) - (fsC b m a r (h + 1) - fsC b m a r h) / L = 0 by ring,
        abs_zero]
      positivity
    · have g1 := fcρ_le L0 T0 l0 (not_le.1 h8).le
      have g2 := fcρ_step L0 T1 l0 (not_le.1 h8).le
      have bb : |transfer b m a r m (h + 1)| ≤ B * (firstP h * (1 / T)) := by
        obtain ⟨β, e, -, hβ⟩ := nrm a b r hab hr (h + 1) (by omega)
        have p1 := firstP_pos (h + 1)
        have hβ' : |β| ≤ B := hβ.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 (by
          have := firstScale_pos (m := m) hab r
          have : 0 ≤ ε * ((((h + 1 : ℕ) : ℝ) + 1) / layerScale b m a r) := by positivity
          linarith)))
        rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ firstP (h + 1) * (1 / (((h + 1 : ℕ) : ℝ) + 1)))]
        refine mul_le_mul hβ' (mul_le_mul (firstP_succ h) ?_ (by positivity) p.le) (by positivity) hB
        exact one_div_le_one_div_of_le T0 (by rw [hT]; push_cast; linarith)
      rw [sub_zero, show fsC b m a r (h + 1) * fcρ L (T + 1) l - fsC b m a r h * fcρ L T l =
        transfer b m a r m (h + 1) * fcρ L T l + fsC b m a r (h + 1) * (fcρ L (T + 1) l - fcρ L T l) by rw [← st]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have k1 := mul_le_mul bb g1 (abs_nonneg _) (by positivity)
      have k2 := mul_le_mul (c1.trans X1) g2 (abs_nonneg _) (by positivity)
      have k3 : B * (firstP h * (1 / T)) * (24 / T) + C * firstP h * (96 / T ^ 2) =
        (24 * B + 96 * C) * (firstP h * (1 / T ^ 2)) := by field_simp
      linarith
  obtain ⟨m1, m2⟩ := abs_le.1 main
  obtain ⟨u1, u2⟩ := abs_le.1 e1
  obtain ⟨v1, v2⟩ := abs_le.1 e2
  obtain ⟨w1, w2⟩ := abs_le.1 e3
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LowerDegrees
