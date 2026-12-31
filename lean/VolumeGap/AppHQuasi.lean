/-
Appendix H: Lemma H.2 (quasimode).
-/
import VolumeGap.AppHRows

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ} {s : Signs}

/-! ### The components of the quasimode -/

lemma row_even {i : ℕ} (h : Even i) : sixRow i = true := by simp [sixRow, Nat.even_iff.1 h]
lemma row_odd {i : ℕ} (h : Odd i) : sixRow i = false := by simp [sixRow, Nat.odd_iff.1 h]

variable (v : Fin 2 → ℝ)

lemma quasi_off {ρ : Bool} {i : ℕ} (h : ρ ≠ sixRow i) (σ : Bool) : comp (quasimode n s v) (ρ, i, σ) = 0 := by
  unfold comp
  split_ifs with hv
  · exact ite_eq_right h
  · rfl

lemma quasi_p {i : ℕ} (h : Even i) (hi : i ≤ n) : pC (quasimode n s v) i = qL n s v i := by
  have hv : SixValid n (true, i, false) := ⟨hi, by simp⟩
  rw [pC, comp_of_valid hv]; simp [quasimode, row_even h]
lemma quasi_r {i : ℕ} (h : Even i) (hi : i ≤ n) : rC (quasimode n s v) i = (steps n s i *ᵥ v) 1 := by
  have hv : SixValid n (true, i, true) := ⟨hi, by simp⟩
  rw [rC, comp_of_valid hv]; simp [quasimode, row_even h, qR]
lemma quasi_a {i : ℕ} (h : Odd i) (hi : i ≤ n) : aC (quasimode n s v) i = qL n s v i := by
  have hv : SixValid n (false, i, false) := ⟨hi, fun _ => ⟨fun _ => h.pos, by simp⟩⟩
  rw [aC, comp_of_valid hv]; simp [quasimode, row_odd h]
lemma quasi_b {i : ℕ} (h : Odd i) (hi : i < n) : bC (quasimode n s v) i = (steps n s i *ᵥ v) 1 := by
  have hv : SixValid n (false, i, true) := ⟨hi.le, fun _ => ⟨by simp, fun _ => hi⟩⟩
  rw [bC, comp_of_valid hv]; simp [quasimode, row_odd h, qR]

lemma quasi_a0 {i : ℕ} (h : Even i) : aC (quasimode n s v) i = 0 := quasi_off v (by simp [row_even h]) _
lemma quasi_b0 {i : ℕ} (h : Even i) : bC (quasimode n s v) i = 0 := quasi_off v (by simp [row_even h]) _
lemma quasi_p0 {i : ℕ} (h : Odd i) : pC (quasimode n s v) i = 0 := quasi_off v (by simp [row_odd h]) _
lemma quasi_r0 {i : ℕ} (h : Odd i) : rC (quasimode n s v) i = 0 := quasi_off v (by simp [row_odd h]) _
lemma quasi_m0 {i : ℕ} (h : Even i) : mC s (quasimode n s v) i = 0 := by
  rw [mC_eq, quasi_a0 v h, quasi_b0 v h]; ring
lemma quasi_P0 {i : ℕ} (h : Odd i) : PC s (quasimode n s v) i = 0 := by
  rw [PC_eq, quasi_p0 v h, quasi_r0 v h]; ring

lemma steps_even {i : ℕ} (h : Even i) :
    (steps n s (i + 1) *ᵥ v) 0 = a1 n s i * (steps n s i *ᵥ v) 1 ∧
    (steps n s (i + 1) *ᵥ v) 1 = b1 n s i * (steps n s i *ᵥ v) 0 + c1 n s i * (steps n s i *ᵥ v) 1 := by
  rw [steps, ite_eq_left h, ← mulVec_mulVec]
  constructor <;> simp [M1, mulVec, dotProduct, Fin.sum_univ_two]

lemma steps_odd {i : ℕ} (h : Odd i) :
    (steps n s (i + 1) *ᵥ v) 0 = a2 n s i * (steps n s i *ᵥ v) 1 ∧
    (steps n s (i + 1) *ᵥ v) 1 = b2 n s i * (steps n s i *ᵥ v) 0 + c2 n s i * (steps n s i *ᵥ v) 1 := by
  rw [steps, ite_eq_right (Nat.not_even_iff_odd.2 h), ← mulVec_mulVec]
  constructor <;> simp [M2, mulVec, dotProduct, Fin.sum_univ_two]

lemma quasi_P (hn : 1 ≤ n) {i : ℕ} (h : Even i) (hi : i ≤ n) :
    PC s (quasimode n s v) i = (steps n s i *ᵥ v) 0 := by
  rw [PC_eq, quasi_p v h hi, quasi_r v h hi]
  rcases i with _ | j
  · have k := uA_ne (s := s) hn hi (Or.inl (rfl : true = true))
    simp only [steps, one_mulVec, qL]; field_simp; ring
  · have hj : Odd j := by rw [← Nat.not_even_iff_odd]; intro h'; exact (Nat.not_even_iff_odd.2 h'.add_one) h
    obtain ⟨e1, e2⟩ := steps_odd (n := n) (s := s) v hj
    have hx := (xh_pos hn).ne'
    have k1 : uA n s false (j + 1) ≠ 0 := uA_ne hn hi (Or.inr (by omega))
    have k2 : dY n s true (j + 1) ≠ 0 := dY_ne (by omega) hi
    have k3 : uB n s true (j + 1) ≠ 0 := uB_ne (Or.inl rfl)
    rw [e1, e2, qL, ite_eq_right (Nat.not_even_iff_odd.2 hj), b2, c2]; field_simp; ring

lemma quasi_m (hn : 1 ≤ n) {i : ℕ} (h : Odd i) (hi : i < n) :
    mC s (quasimode n s v) i = (steps n s i *ᵥ v) 0 := by
  rw [mC_eq, quasi_a v h hi.le, quasi_b v h hi]
  rcases i with _ | j
  · exact absurd h (by decide)
  · have hj : Even j := by rw [← Nat.not_odd_iff_even]; intro h'; exact (Nat.not_odd_iff_even.2 h'.add_one) h
    obtain ⟨e1, e2⟩ := steps_even (n := n) (s := s) v hj
    have hx := (xh_pos hn).ne'
    have k1 : uA n s true (j + 1) ≠ 0 := uA_ne hn hi.le (Or.inl rfl)
    have k2 : dY n s false (j + 1) ≠ 0 := dY_ne (by omega) hi.le
    have k3 : uB n s false (j + 1) ≠ 0 := uB_ne (Or.inr hi)
    rw [e1, e2, qL, ite_eq_left hj, b1, c1]; field_simp; ring

/-- The quasimode starts from `W_0 = v`. -/
lemma quasi_W0 (hn : 1 ≤ n) : WC s (quasimode n s v) 0 = v := by
  ext j; fin_cases j
  · simpa [WC, steps] using quasi_P v hn (by decide : Even 0) (Nat.zero_le n)
  · simpa [WC, steps] using quasi_r (n := n) (s := s) v (by decide : Even 0) (Nat.zero_le n)

/-- It ends at `W_{n-1} = 𝖳 v`. -/
lemma quasi_Wn (ho : Odd n) : WC s (quasimode n s v) (n - 1) = TT n s *ᵥ v := by
  have he : Even (n - 1) := Nat.Odd.sub_odd ho odd_one
  ext j; fin_cases j
  · simpa [WC, TT] using quasi_P v ho.pos he (Nat.sub_le n 1)
  · simpa [WC, TT] using quasi_r (n := n) (s := s) v he (Nat.sub_le n 1)

/-! ### The equations -/

/-- All equations hold except the two at `L₊(n)` and `R₊(n)`. -/
theorem quasi_eqs (ho : Odd n) {p : SixSite} (h1 : p ≠ (true, n, false)) (h2 : p ≠ (true, n, true)) :
    EqAt s (quasimode n s v) p := by
  intro hp
  have hn := ho.pos
  have hx := (xh_pos (n := n) hn).ne'
  obtain ⟨ρ, i, σ⟩ := p
  have hi : i ≤ n := hp.1
  rcases Nat.even_or_odd i with he | hod
  · have hs : Odd (i + 1) := he.add_one
    cases ρ <;> cases σ
    · -- `L₋(i)`, `i` even
      have h0 : 1 ≤ i := (hp.2 rfl).1 rfl
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : Odd j := by rw [← Nat.not_even_iff_odd]; intro h'; exact (Nat.not_even_iff_odd.2 h'.add_one) he
      have k1 : uA n s false (j + 1) ≠ 0 := uA_ne hn hi (Or.inr h0)
      rw [(ladK_rows _ _).2.2.1, quasi_P v hn he hi, Nat.add_sub_cancel, quasi_b v hj (by omega),
        (steps_odd v hj).1, a2]
      field_simp; ring
    · -- `R₋(i)`, `i` even
      have h0 : i < n := (hp.2 rfl).2 rfl
      have k2 : dY n s false (i + 1) ≠ 0 := dY_ne (by omega) h0
      rw [(ladK_rows _ _).2.2.2, quasi_P v hn he hi, quasi_a v hs h0, qL, ite_eq_left he]
      field_simp; ring
    · rw [(ladK_rows _ _).1, quasi_m0 v he]
      rcases i with _ | j
      · rw [dY_zero]; ring
      · have hj : Odd j := by rw [← Nat.not_even_iff_odd]; intro h'; exact (Nat.not_even_iff_odd.2 h'.add_one) he
        rw [Nat.add_sub_cancel, quasi_r0 v hj]; ring
    · rw [(ladK_rows _ _).2.1, quasi_m0 v he, quasi_p0 v hs]; ring
  · have hs : Even (i + 1) := hod.add_one
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := hod.pos; omega⟩
    have hj : Even j := by rw [← Nat.not_odd_iff_even]; intro h'; exact (Nat.not_odd_iff_even.2 h'.add_one) hod
    cases ρ <;> cases σ
    · rw [(ladK_rows _ _).2.2.1, quasi_P0 v hod, Nat.add_sub_cancel, quasi_b0 v hj]; ring
    · rw [(ladK_rows _ _).2.2.2, quasi_P0 v hod, quasi_a0 v hs]; ring
    · -- `L₊(i)`, `i` odd
      have h0 : j + 1 < n := lt_of_le_of_ne hi fun h => h1 (by rw [h])
      have k1 : uA n s true (j + 1) ≠ 0 := uA_ne hn hi (Or.inl rfl)
      rw [(ladK_rows _ _).1, quasi_m v hn hod h0, Nat.add_sub_cancel, quasi_r v hj (by omega),
        (steps_even v hj).1, a1]
      field_simp; ring
    · -- `R₊(i)`, `i` odd
      have h0 : j + 1 < n := lt_of_le_of_ne hi fun h => h2 (by rw [h])
      have k2 : dY n s true (j + 1 + 1) ≠ 0 := dY_ne (by omega) h0
      rw [(ladK_rows _ _).2.1, quasi_m v hn hod h0, quasi_p v hs h0, qL, ite_eq_right (Nat.not_even_iff_odd.2 hod)]
      field_simp; ring

/-! ### The residual -/

/-- `β₋(n-1) x²/y_n = (n+2)/(8 √(n(n+1)))`. -/
theorem resid_const (hn : 1 ≤ n) :
    beta n false (n - 1) * xh n ^ 2 / yh n n = ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1))) := by
  have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy := yh_pos (n := n) hn le_rfl
  rw [← sq_eq_sq₀ (div_nonneg (mul_nonneg (beta_nonneg _ _) (sq_nonneg _)) hy.le) (by positivity), div_pow, mul_pow,
    div_pow, mul_pow, Real.sq_sqrt (by positivity), beta_false_sq (Nat.sub_le n 1), yh_sq (by omega), xh_sq,
    Nat.cast_sub hn]
  have h1 : (n : ℝ) - 1 + 2 ≠ 0 := by linarith
  have h2 : 2 * ((n : ℝ) - 1) + 2 ≠ 0 := by linarith
  push_cast
  rw [show (n : ℝ) - (n - 1) = 1 by ring, show 2 * ((n : ℝ) - 1) + 2 = 2 * n by ring,
    show (n : ℝ) + 1 - n = 1 by ring]
  field_simp
  ring

/-- The paper's estimate `(n+2)/(8 √(n(n+1))) ≤ √n/4` holds for `n ≥ 2`. -/
theorem resid_const_le (hn : 2 ≤ n) : ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1))) ≤ √n / 4 := by
  have h0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0)) (sub_nonneg.2 h0)]

/-- It fails for `n = 1`: there `3/(8√2) > 1/4`. -/
theorem resid_const_one : √((1 : ℕ) : ℝ) / 4 < (((1 : ℕ) : ℝ) + 2) / (8 * √(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1))) := by
  have h : √(2 : ℝ) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- `‖𝖪 ψ‖ ≤ y_n |r| + (β₋(n-1) x²/y_n) |P|` with `(P, r) = 𝖳 v`. -/
lemma quasi_resid (ho : Odd n) : vnorm (ladK n s *ᵥ quasimode n s v) ≤
    yh n n * |(TT n s *ᵥ v) 1| + ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1))) * |(TT n s *ᵥ v) 0| := by
  have hn := ho.pos
  have hx := xh_pos (n := n) hn
  have hy := yh_pos (n := n) hn le_rfl
  set ψ := quasimode n s v with hψ
  have vL : SixValid n (true, n, false) := ⟨le_rfl, by simp⟩
  have vR : SixValid n (true, n, true) := ⟨le_rfl, by simp⟩
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hkev : Even k := by have := Nat.Odd.sub_odd ho odd_one; rwa [hk, Nat.add_sub_cancel] at this
  have hm : |mC s ψ n| ≤ xh n * beta n false (n - 1) * |(TT n s *ᵥ v) 0| / yh n n := by
    rw [mC_eq, uB_end, zero_mul, add_zero, abs_mul, abs_uA, hψ, quasi_a v ho le_rfl]
    have e : qL n s v n = -(xh n * uB n s false (n - 1) * (TT n s *ᵥ v) 0 / dY n s false n) := by
      have : qL n s v (k + 1) = -(xh n * uB n s false k * (steps n s k *ᵥ v) 0 / dY n s false (k + 1)) := by
        rw [qL, ite_eq_left hkev]
      rw [← hk] at this
      rw [this, TT, show n - 1 = k by omega]
    rw [e, abs_neg, abs_div, abs_mul, abs_mul, abs_uB, abs_dY, abs_of_pos hx]
    exact mul_le_of_le_one_left (div_nonneg (by have := beta_nonneg (n := n) false (n - 1); positivity) hy.le)
      (alpha_le_one hn _ le_rfl)
  have hr : rC ψ (n - 1) = (TT n s *ᵥ v) 1 := quasi_r v (Nat.Odd.sub_odd ho odd_one) (Nat.sub_le n 1)
  have hsq : vnorm (ladK n s *ᵥ ψ) ^ 2 ≤ (xh n * |mC s ψ n| + yh n n * |rC ψ (n - 1)|) ^ 2 := by
    rw [vnorm_sq, sum_eq_add (⟨(true, n, false), vL⟩ : Site n) ⟨(true, n, true), vR⟩ (by simp)
      (fun p _ hp => by
        rw [quasi_eqs v ho (fun h => hp.1 (Subtype.ext h)) (fun h => hp.2 (Subtype.ext h)) p.2]; ring)
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h), (ladK_rows ψ n).1, (ladK_rows ψ n).2.1, dY_end]
    have u1 : uA n s true n ^ 2 + uB n s true n ^ 2 = 1 := by
      rw [← sq_abs, abs_uA, ← sq_abs (uB _ _ _ _), abs_uB, unit_sq hn _ le_rfl]
    have u2 : dY n s true n ^ 2 = yh n n ^ 2 := by rw [← sq_abs, abs_dY]
    have u3 : uA n s true n * mC s ψ n * dY n s true n * rC ψ (n - 1) ≤ |mC s ψ n| * (yh n n * |rC ψ (n - 1)|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_uA, abs_dY, mul_assoc]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) (alpha_le_one hn _ le_rfl)
    have h1 := mul_le_mul_of_nonneg_left u3 hx.le
    calc _ = xh n ^ 2 * mC s ψ n ^ 2 * (uA n s true n ^ 2 + uB n s true n ^ 2) + dY n s true n ^ 2 * rC ψ (n - 1) ^ 2 +
          2 * (xh n * (uA n s true n * mC s ψ n * dY n s true n * rC ψ (n - 1))) := by ring
      _ ≤ xh n ^ 2 * |mC s ψ n| ^ 2 + yh n n ^ 2 * |rC ψ (n - 1)| ^ 2 +
          2 * (xh n * (|mC s ψ n| * (yh n n * |rC ψ (n - 1)|))) := by
        rw [u1, u2, sq_abs, sq_abs]; linarith
      _ = _ := by ring
  have h2 := le_of_sq_le_sq hsq (by positivity)
  rw [hr] at h2
  refine h2.trans ?_
  rw [← resid_const hn, add_comm]
  refine add_le_add le_rfl ?_
  calc xh n * |mC s ψ n| ≤ xh n * (xh n * beta n false (n - 1) * |(TT n s *ᵥ v) 0| / yh n n) := by gcongr
    _ = _ := by ring

/-- `‖v‖² ≤ 2 ‖ψ‖²`. -/
lemma quasi_norm (hn : 1 ≤ n) : vnorm v ≤ √2 * vnorm (quasimode n s v) := by
  set ψ := quasimode n s v with hψ
  have vL : SixValid n (true, 0, false) := ⟨Nat.zero_le n, by simp⟩
  have vR : SixValid n (true, 0, true) := ⟨Nat.zero_le n, by simp⟩
  have h1 : pC ψ 0 ^ 2 + rC ψ 0 ^ 2 ≤ vnorm ψ ^ 2 := by
    rw [vnorm_sq, pC, rC, comp_of_valid vL, comp_of_valid vR]
    have : ({⟨(true, 0, false), vL⟩, ⟨(true, 0, true), vR⟩} : Finset (Site n)) ⊆ univ := subset_univ _
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => sq_nonneg _)
    rw [sum_pair (by simp)]
  have h2 := quasi_W0 (n := n) (s := s) v hn
  have h3 : PC s ψ 0 = v 0 := congrFun h2 0
  have h4 : rC ψ 0 = v 1 := congrFun h2 1
  have u1 : uA n s true 0 ^ 2 + uB n s true 0 ^ 2 = 1 := by
    rw [← sq_abs, abs_uA, ← sq_abs (uB _ _ _ _), abs_uB, unit_sq hn _ (Nat.zero_le n)]
  rw [← sq_le_sq₀ (vnorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)), mul_pow, Real.sq_sqrt (by norm_num)]
  rw [vnorm_sq v, Fin.sum_univ_two, ← h3, ← h4]
  have h5 : PC s ψ 0 ^ 2 ≤ pC ψ 0 ^ 2 + rC ψ 0 ^ 2 := by
    rw [PC_eq]
    calc _ ≤ (uA n s true 0 ^ 2 + uB n s true 0 ^ 2) * (pC ψ 0 ^ 2 + rC ψ 0 ^ 2) := by
          nlinarith [sq_nonneg (uA n s true 0 * rC ψ 0 - uB n s true 0 * pC ψ 0)]
      _ = _ := by rw [u1, one_mul]
  nlinarith [sq_nonneg (pC ψ 0)]

end VolumeGap.AppH
