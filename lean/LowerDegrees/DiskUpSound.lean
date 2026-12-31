/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the program of the upper certificate is sound
(`upAll_sound`).
-/
import LowerDegrees.DiskUp
import LowerDegrees.DiskTri

namespace LowerDegrees.Disk

open Finset ThreeSpin.Sh Polynomial

/-! ### Enclosures -/

/-- `p ≤ s u` and `s u ≤ p` for the coefficients -/
def Lo (s : ℚ) (p : ℕ[X]) (u : ℕ → ℚ) : Prop := ∀ n, (p.coeff n : ℚ) ≤ s * u n
def Hi (s : ℚ) (p : ℕ[X]) (u : ℕ → ℚ) : Prop := ∀ n, s * u n ≤ p.coeff n

theorem coeff_mul_cast (p q : ℕ[X]) (n : ℕ) :
    ((p * q).coeff n : ℚ) = ∑ j ∈ range (n + 1), (p.coeff j : ℚ) * q.coeff (n - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; push_cast; rfl

theorem Lo.mul {s s' : ℚ} {p q : ℕ[X]} {u v : ℕ → ℚ} (h : Lo s p u) (h' : Lo s' q v) (hs : 0 ≤ s) (hu : ∀ n, 0 ≤ u n) :
    Lo (s * s') (p * q) (cv u v) := fun n => by
  rw [coeff_mul_cast, cv, mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul (h j) (h' (n - j)) (by positivity) (mul_nonneg hs (hu j))).trans (le_of_eq (by ring))

theorem Hi.mul {s s' : ℚ} {p q : ℕ[X]} {u v : ℕ → ℚ} (h : Hi s p u) (h' : Hi s' q v) (hs : 0 ≤ s') (hv : ∀ n, 0 ≤ v n) :
    Hi (s * s') (p * q) (cv u v) := fun n => by
  rw [coeff_mul_cast, cv, mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul (h j) (h' (n - j)) (mul_nonneg hs (hv _)) (by positivity))

theorem Lo.sum {s : ℚ} {p : ℕ → ℕ[X]} {u : ℕ → ℕ → ℚ} {m : ℕ} (h : ∀ r < m, Lo s (p r) (u r)) :
    Lo s (∑ r ∈ range m, p r) fun n => ∑ r ∈ range m, u r n := fun n => by
  rw [finset_sum_coeff, mul_sum]; push_cast; exact sum_le_sum fun r hr => h r (mem_range.1 hr) n

theorem Hi.sum {s : ℚ} {p : ℕ → ℕ[X]} {u : ℕ → ℕ → ℚ} {m : ℕ} (h : ∀ r < m, Hi s (p r) (u r)) :
    Hi s (∑ r ∈ range m, p r) fun n => ∑ r ∈ range m, u r n := fun n => by
  rw [finset_sum_coeff, mul_sum]; push_cast; exact sum_le_sum fun r hr => h r (mem_range.1 hr) n

theorem Lo.add {s : ℚ} {p q : ℕ[X]} {u v : ℕ → ℚ} (h : Lo s p u) (h' : Lo s q v) : Lo s (p + q) fun n => u n + v n :=
  fun n => by rw [coeff_add]; push_cast; have := h n; have := h' n; linarith

theorem Hi.add {s : ℚ} {p q : ℕ[X]} {u v : ℕ → ℚ} (h : Hi s p u) (h' : Hi s q v) : Hi s (p + q) fun n => u n + v n :=
  fun n => by rw [coeff_add]; push_cast; have := h n; have := h' n; linarith

theorem Lo.const {s s' α : ℚ} {a : ℕ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Lo s' p u) (ha : (a : ℚ) ≤ s * α) (h0 : 0 ≤ s * α) :
    Lo (s * s') (C a * p) fun n => α * u n := fun n => by
  rw [coeff_C_mul]; push_cast
  exact (mul_le_mul ha (h n) (by positivity) h0).trans (le_of_eq (by ring))

theorem Hi.const {s s' α : ℚ} {a : ℕ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Hi s' p u) (ha : s * α ≤ a) (h0 : ∀ n, 0 ≤ s' * u n) :
    Hi (s * s') (C a * p) fun n => α * u n := fun n => by
  rw [coeff_C_mul]; push_cast
  exact le_trans (le_of_eq (by ring)) (mul_le_mul ha (h n) (h0 n) (by positivity))

theorem Lo.mz {s : ℚ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Lo s p u) (m : ℕ) : Lo s (X ^ m * p) (mz m u) := fun n => by
  rw [coeff_X_pow_mul']; unfold Disk.mz; split_ifs
  · exact h _
  · simp

theorem Hi.mz {s : ℚ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Hi s p u) (m : ℕ) : Hi s (X ^ m * p) (mz m u) := fun n => by
  rw [coeff_X_pow_mul']; unfold Disk.mz; split_ifs
  · exact h _
  · simp

theorem Lo.cut {s : ℚ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Lo s p u) {H i : ℕ} (hi : i ≤ H) :
    Lo s (pcut H i p) (trc (H + 1 - i) fun l => u (i + l)) := fun n => by
  rw [pcut, poly_coeff, show H - i + 1 = H + 1 - i by omega]; unfold trc; split_ifs
  · exact h _
  · simp

theorem Hi.cut {s : ℚ} {p : ℕ[X]} {u : ℕ → ℚ} (h : Hi s p u) {H i : ℕ} (hi : i ≤ H) :
    Hi s (pcut H i p) (trc (H + 1 - i) fun l => u (i + l)) := fun n => by
  rw [pcut, poly_coeff, show H - i + 1 = H + 1 - i by omega]; unfold trc; split_ifs
  · exact h _
  · simp

theorem pP_lo {S : ℕ} (hS : 1 ≤ S) (i : ℕ) : Lo S (pP S i) (certB i) := fun n => by
  rw [pP, poly_coeff]
  split_ifs
  · exact (bt_bounds hS i n).1
  · push_cast; exact mul_nonneg (by positivity) (certB_nonneg i n)

theorem pQ_hi {S : ℕ} (hS : 1 ≤ S) (i : ℕ) : Hi S (pQ S i) (certB i) := fun n => by
  rw [pQ, coeff_add, coeff_C_mul, pP, pO, poly_coeff, poly_coeff]
  refine (bt_bounds hS i n).2.trans ?_
  by_cases h : n < i + 1
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left h]; push_cast; linarith
  · rw [ite_eq_right (by omega)]; positivity

theorem trc_nonneg {u : ℕ → ℚ} (hu : ∀ n, 0 ≤ u n) (m n : ℕ) : 0 ≤ trc m u n := by
  unfold trc; split_ifs
  · exact hu n
  · exact le_rfl

theorem rq_nonneg {H : ℕ} {t : ℕ → ℚ} (ht : ∀ n, 0 ≤ t n) (i n : ℕ) : 0 ≤ rq H t i n :=
  trc_nonneg (fun _ => cv_nonneg (certB_nonneg i) ht _) _ _

theorem pw_lo {S Tt H i : ℕ} {T : ℕ[X]} {t : ℕ → ℚ} (hS : 1 ≤ S) (hT : Lo Tt T t) (ht : ∀ n, 0 ≤ t n) (hi : i ≤ H) :
    Lo (S * (S * Tt)) (pw H T i (pP S i)) fun n => (2 * (i : ℚ) + 3) * cv (certB i) (rq H t i) n := by
  have h1 := (pP_lo hS i).mul hT (by positivity) (certB_nonneg i)
  have h2 := (pP_lo hS i).mul (h1.cut hi) (by positivity) (certB_nonneg i)
  have h3 := h2.const (s := 1) (α := 2 * (i : ℚ) + 3) (a := 2 * i + 3) (by push_cast; linarith) (by positivity)
  rw [one_mul] at h3; exact h3

theorem pw_hi {S Tt H i : ℕ} {T : ℕ[X]} {t : ℕ → ℚ} (hS : 1 ≤ S) (hT : Hi Tt T t) (ht : ∀ n, 0 ≤ t n) (hi : i ≤ H) :
    Hi (S * (S * Tt)) (pw H T i (pQ S i)) fun n => (2 * (i : ℚ) + 3) * cv (certB i) (rq H t i) n := by
  have h1 := (pQ_hi hS i).mul hT (by positivity) ht
  have h2 := (pQ_hi hS i).mul (h1.cut hi) (by positivity) (rq_nonneg ht i)
  have h3 := h2.const (s := 1) (α := 2 * (i : ℚ) + 3) (a := 2 * i + 3) (by push_cast; linarith)
    fun n => mul_nonneg (by positivity) (cv_nonneg (certB_nonneg i) (rq_nonneg ht i) n)
  rw [one_mul] at h3; exact h3

theorem mu_sub (i : ℕ) : 10 * i ≤ 3 * i ^ 3 + 6 * i ^ 2 + 4 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> norm_num
  · nlinarith [Nat.mul_le_mul h h, Nat.mul_le_mul (Nat.mul_le_mul h h) h, Nat.mul_le_mul h (le_refl (i * i))]

theorem muT_bounds (Tt : ℕ) {H : ℕ} (hH : 0 < H) (i : ℕ) :
    (muT Tt H i : ℚ) ≤ Tt * muQ H i ∧ Tt * muQ H i ≤ (muT Tt H i + 1 : ℕ) ∧ 0 ≤ muQ H i := by
  have e : Tt * muQ H i = ((2 * (3 * i ^ 3 + 6 * i ^ 2 + 4 - 10 * i) * Tt : ℕ) : ℚ) / ((2 * i + 1) * H ^ 2 : ℕ) := by
    unfold muQ; push_cast [Nat.cast_sub (mu_sub i)]; ring
  have hd : 0 < (2 * i + 1) * H ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [e, muT_eq]; exact Nat.cast_div_le
  · rw [e, muT_eq, div_le_iff₀ (by exact_mod_cast hd)]
    have := Nat.lt_div_mul_add (a := 2 * (3 * i ^ 3 + 6 * i ^ 2 + 4 - 10 * i) * Tt) hd
    have h2 : 2 * (3 * i ^ 3 + 6 * i ^ 2 + 4 - 10 * i) * Tt ≤
      (2 * (3 * i ^ 3 + 6 * i ^ 2 + 4 - 10 * i) * Tt / ((2 * i + 1) * H ^ 2) + 1) * ((2 * i + 1) * H ^ 2) := by
      rw [add_mul, one_mul]; exact this.le
    exact_mod_cast h2
  · have h : (10 * i : ℚ) ≤ 3 * i ^ 3 + 6 * i ^ 2 + 4 := by exact_mod_cast mu_sub i
    unfold muQ; exact div_nonneg (by linarith) (by positivity)

theorem mz_nonneg {u : ℕ → ℚ} (hu : ∀ n, 0 ≤ u n) (m n : ℕ) : 0 ≤ mz m u n := by
  unfold mz; split_ifs
  · exact hu _
  · exact le_rfl

theorem pm_lo {S H : ℕ} (hS : 1 ≤ S) (hH : 0 < H) (Tt i : ℕ) :
    Lo (Tt * S) (pm H i (muT Tt H i) (pP S i)) fun n => muQ H i * mz (H + 1 - i) (certB i) n := by
  have hb := muT_bounds Tt hH i
  have := ((pP_lo hS i).mz (H + 1 - i)).const (s := Tt) (α := muQ H i) hb.1 (mul_nonneg (by positivity) hb.2.2)
  rw [← mul_assoc] at this; exact this

theorem pm_hi {S H : ℕ} (hS : 1 ≤ S) (hH : 0 < H) (Tt i : ℕ) :
    Hi (Tt * S) (pm H i (muT Tt H i + 1) (pQ S i)) fun n => muQ H i * mz (H + 1 - i) (certB i) n := by
  have hb := muT_bounds Tt hH i
  have := ((pQ_hi hS i).mz (H + 1 - i)).const (s := Tt) (α := muQ H i) hb.2.1
    fun n => mul_nonneg (by positivity) (mz_nonneg (certB_nonneg i) _ n)
  rw [← mul_assoc] at this; exact this

/-! ### The whole program -/

/-- the constant of the boundary term -/
def cT (Tt H : ℕ) : ℕ := Tt * (4 * H * (H + 3)) / (2 * H + 3)

theorem cT_bounds (Tt H : ℕ) : (cT Tt H : ℚ) ≤ Tt * cQ H ∧ Tt * cQ H ≤ (cT Tt H + 1 : ℕ) := by
  have e : Tt * cQ H = ((Tt * (4 * H * (H + 3)) : ℕ) : ℚ) / (2 * H + 3 : ℕ) := by unfold cQ; push_cast; ring
  have hd : 0 < 2 * H + 3 := by omega
  constructor
  · rw [e, cT]; exact Nat.cast_div_le
  · rw [e, cT, div_le_iff₀ (by exact_mod_cast hd)]
    have h2 : Tt * (4 * H * (H + 3)) ≤ (Tt * (4 * H * (H + 3)) / (2 * H + 3) + 1) * (2 * H + 3) := by
      rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hd).le
    exact_mod_cast h2

noncomputable def aPl (S Tt H : ℕ) : ℕ[X] := C S * (C Tt * ∑ r ∈ range (H + 1), pP S r + C (cT Tt H) * pP S (H + 1))
noncomputable def aPh (S Tt H : ℕ) : ℕ[X] := C S * (C Tt * ∑ r ∈ range (H + 1), pQ S r + C (cT Tt H + 1) * pQ S (H + 1))
noncomputable def aWh (S H : ℕ) (T : ℕ[X]) : ℕ[X] := ∑ r ∈ range (H + 1), pw H T r (pQ S r)
noncomputable def aNl (S Tt H : ℕ) (T : ℕ[X]) : ℕ[X] :=
  ∑ r ∈ range (H + 1), pw H T r (pP S r) + C S * ∑ r ∈ range (H + 1), pm H r (muT Tt H r) (pP S r)
noncomputable def aNh (S Tt H : ℕ) (T : ℕ[X]) : ℕ[X] :=
  aWh S H T + C S * ∑ r ∈ range (H + 1), pm H r (muT Tt H r + 1) (pQ S r)

theorem upAll_eq {x S Tt H v e : ℕ} {t : List ℕ} (ht : t.length = H + 1) (hx : 3 ≤ x) (hH : H < 1310)
    (hT : ∀ r ≤ H, ∀ k, (pP S r * poly (H + 1) fun j => t.getD j 0).coeff k < x)
    (hT' : ∀ r ≤ H, ∀ k, (pQ S r * poly (H + 1) fun j => t.getD j 0).coeff k < x) (h : upAll x S Tt H t v e = true) :
    ∃ Pl Ph Nl Nh Wh : ℕ, Pl = (aPl S Tt H).eval x ∧ Ph = (aPh S Tt H).eval x ∧
      Nl = (aNl S Tt H (poly (H + 1) fun j => t.getD j 0)).eval x ∧
      Nh = (aNh S Tt H (poly (H + 1) fun j => t.getD j 0)).eval x ∧
      Wh = (aWh S H (poly (H + 1) fun j => t.getD j 0)).eval x ∧
      ∑ j ∈ range (H + 1), t.getD j 0 * (Wh / x ^ j % x) ≤ v ∧
      ∑ j ∈ range (H + 1), ((Ph / x ^ j % x - Nl / x ^ j % x) + (Nh / x ^ j % x - Pl / x ^ j % x)) ^ 2 ≤ e := by
  set T := poly (H + 1) fun j => t.getD j 0 with hTd
  have hev : evl x t = T.eval x := by rw [evl_eq, ht, hTd, poly_eval]
  have e1 : upAll x S Tt H t v e = fN x fun X => fN S fun S => fN Tt fun Tt => fN (X ^ 32) fun Y => fN (evl X t) fun T =>
    dtab S (H + 1) fun E => fLN (rev' E []) fun D => fN (X ^ (H + 2) / (X - 1)) fun o =>
    fN (pkb X Y (den S (H + 1)) 32 41 D E) fun P => fN (P + 2 * o) fun Q => fN (cT Tt H) fun c =>
    upRows X Y S T Tt H D (H + 1) H (drop' 1 E) (o / X) X ⟨0, 0, 0, 0, 0, 0⟩ fun A =>
      fN (S * (Tt * A.F + c * P)) fun Pl => fN (S * (Tt * (A.F + 2 * A.O) + (c + 1) * Q)) fun Ph =>
      fN (A.Wl + S * A.Ml) fun Nl => fN (A.Wh + S * A.Mh) fun Nh =>
      digs X t Pl Ph Nl Nh A.Wh 0 0 fun V E => cond (Nat.ble V v) (Nat.ble E e) false := rfl
  rw [e1] at h
  simp only [fN_eq] at h
  obtain ⟨E, hE, hD, h⟩ := dtab_sound' h
  rw [fLN_eq, ones_eq hx, show ∑ j ∈ range (H + 2), x ^ j = (pO (H + 1)).eval x from (pO_eval _ _).symm, pO_div (by omega),
    pkb_row hD hE (by omega), pP_eval (le_refl _), hev] at h
  have hr := upRows_eq (Tt := Tt) T (by omega : 2 ≤ x) (by omega) hD hT hT' (fun A =>
      digs x t (S * (Tt * A.F + cT Tt H * (pP S (H + 1)).eval x))
        (S * (Tt * (A.F + 2 * A.O) + (cT Tt H + 1) * ((pP S (H + 1)).eval x + 2 * (pO (H + 1)).eval x)))
        (A.Wl + S * A.Ml) (A.Wh + S * A.Mh) A.Wh 0 0 fun V E => cond (Nat.ble V v) (Nat.ble E e) false)
    (H + 1) H (drop' 1 E) 0 0 0 0 0 0 (le_refl _) (le_refl _) hE.tail
  rw [show H + 1 - H = 1 by omega, pow_one] at hr
  rw [hr, digs_eq] at h
  have hf : ∀ f : ℕ → ℕ, ∑ u ∈ range (H + 1), f (H - u) = ∑ r ∈ range (H + 1), f r := fun f => by
    have := sum_range_reflect f (H + 1)
    rw [Nat.add_sub_cancel] at this; exact this
  simp only [zero_add] at h
  rw [hf fun r => (pP S r).eval x, hf fun r => (pO r).eval x, hf fun r => (pw H T r (pP S r)).eval x,
    hf fun r => (pw H T r (pQ S r)).eval x, hf fun r => (pm H r (muT Tt H r) (pP S r)).eval x,
    hf fun r => (pm H r (muT Tt H r + 1) (pQ S r)).eval x, ht] at h
  obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true h
  refine ⟨_, _, _, _, _, ?_, ?_, ?_, ?_, ?_, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
  · simp [aPl, eval_finset_sum]
  · simp [aPh, pQ, eval_finset_sum, sum_add_distrib, mul_sum]
  · simp [aNl, eval_finset_sum]
  · simp [aNh, aWh, eval_finset_sum]
  · simp [aWh, eval_finset_sum]

end LowerDegrees.Disk
