/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the bounds of `V` and of the residual from the program
of the upper certificate (`upAll_sound`).
-/
import LowerDegrees.DiskUpSound

namespace LowerDegrees.Disk

open Finset ThreeSpin.Sh Polynomial

theorem sum_one_le {m a : ℕ} {p : ℕ → ℕ[X]} (h : ∀ r < m, (p r).eval 1 ≤ a) : (∑ r ∈ range m, p r).eval 1 ≤ m * a := by
  rw [eval_finset_sum]
  refine (sum_le_card_nsmul _ _ a fun r hr => h r (mem_range.1 hr)).trans (by simp)

theorem small {p : ℕ[X]} {a x : ℕ} (h : p.eval 1 ≤ a) (hx : a < x) (k : ℕ) : p.coeff k < x :=
  (coeff_le_eval_one p k).trans_lt (h.trans_lt hx)

/-- the distance of the two sides -/
theorem abs_le_dist {pl ph nl nh : ℕ} {P N s : ℚ} (h1 : (pl : ℚ) ≤ s * P) (h2 : s * P ≤ ph) (h3 : (nl : ℚ) ≤ s * N)
    (h4 : s * N ≤ nh) : ((P - N) * s) ^ 2 ≤ ((((ph - nl) + (nh - pl)) ^ 2 : ℕ) : ℚ) := by
  have a1 : (ph : ℚ) ≤ ((ph - nl : ℕ) : ℚ) + nl := by exact_mod_cast (by omega : ph ≤ ph - nl + nl)
  have a2 : (nh : ℚ) ≤ ((nh - pl : ℕ) : ℚ) + pl := by exact_mod_cast (by omega : nh ≤ nh - pl + pl)
  have b1 : (0 : ℚ) ≤ ((ph - nl : ℕ) : ℚ) := by positivity
  have b2 : (0 : ℚ) ≤ ((nh - pl : ℕ) : ℚ) := by positivity
  push_cast
  refine sq_le_sq' ?_ ?_ <;> linarith

/-- **Soundness of the program of the upper certificate.** -/
theorem upAll_sound {x S Tt H v e T1 : ℕ} {t : List ℕ} (ht : t.length = H + 1) (hS : 1 ≤ S) (hTt : 0 < Tt)
    (hT1 : ∑ j ∈ range (H + 1), t.getD j 0 = T1) (hH0 : 0 < H) (hH : H < 1310)
    (hx1 : (H + 1) * ((2 * H + 3) * ((H + 2) * (S + 2) * ((H + 2) * (S + 2) * T1))) +
      S * ((H + 1) * ((26 * H ^ 3 * Tt + 1) * ((H + 2) * (S + 2)))) < x)
    (hx2 : S * (Tt * ((H + 1) * ((H + 2) * (S + 2))) + (Tt * (4 * H * (H + 3)) + 1) * ((H + 2) * (S + 2))) < x)
    (hx3 : (H + 2) * (S + 2) * T1 < x) (h : upAll x S Tt H t v e = true) :
    certV H (fun j => (t.getD j 0 : ℚ) / Tt) * (S * (S * Tt) * Tt) ≤ v ∧
      certE H (fun j => (t.getD j 0 : ℚ) / Tt) * (S * (S * Tt)) ^ 2 ≤ e := by
  set M := (H + 2) * (S + 2) with hM
  set T := poly (H + 1) fun j => t.getD j 0 with hTd
  set tq : ℕ → ℚ := fun j => (t.getD j 0 : ℚ) / Tt with htq
  have hTt' : (0 : ℚ) < Tt := by exact_mod_cast hTt
  have hS' : (0 : ℚ) < S := by exact_mod_cast (by omega : 0 < S)
  have htq0 : ∀ n, 0 ≤ tq n := fun n => by positivity
  have hx : 3 ≤ x := by
    have h1 : 2 ≤ M := by rw [hM]; nlinarith
    have h2 : 2 ≤ (H + 1) * M := h1.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : 2 ≤ Tt * ((H + 1) * M) := h2.trans (Nat.le_mul_of_pos_left _ hTt)
    have h4 : 2 ≤ S * (Tt * ((H + 1) * M) + (Tt * (4 * H * (H + 3)) + 1) * M) :=
      (h3.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ hS)
    omega
  have hTone : T.eval 1 = T1 := by rw [hTd, poly_eval, ← hT1]; simp
  have hP1 : ∀ r < H + 2, (pP S r).eval 1 ≤ M := fun r hr => pP_one hS hr
  have hQ1 : ∀ r < H + 2, (pQ S r).eval 1 ≤ M := fun r hr => pQ_one hS hr
  have hT : ∀ r ≤ H, ∀ k, (pP S r * T).coeff k < x := fun r hr => small (by
    rw [eval_mul, hTone]; exact Nat.mul_le_mul_right _ (hP1 r (by omega))) hx3
  have hT' : ∀ r ≤ H, ∀ k, (pQ S r * T).coeff k < x := fun r hr => small (by
    rw [eval_mul, hTone]; exact Nat.mul_le_mul_right _ (hQ1 r (by omega))) hx3
  obtain ⟨Pl, Ph, Nl, Nh, Wh, rfl, rfl, rfl, rfl, rfl, hv, he⟩ := upAll_eq ht hx hH hT hT' h
  rw [← hTd] at hv he
  -- the sizes
  have sW : (aWh S H T).eval 1 ≤ (H + 1) * ((2 * H + 3) * (M * (M * T1))) :=
    sum_one_le fun r hr => pw_one (by omega) (hQ1 r (by omega)) hTone.le
  have sNh : (aNh S Tt H T).eval 1 ≤ (H + 1) * ((2 * H + 3) * (M * (M * T1))) +
      S * ((H + 1) * ((26 * H ^ 3 * Tt + 1) * M)) := by
    rw [aNh, eval_add, eval_mul, eval_C]
    exact Nat.add_le_add sW (Nat.mul_le_mul_left _ (sum_one_le fun r hr =>
      pm_one (Nat.succ_le_succ (muT_le Tt (by omega) hH0)) (hQ1 r (by omega))))
  have sNl : (aNl S Tt H T).eval 1 ≤ (H + 1) * ((2 * H + 3) * (M * (M * T1))) +
      S * ((H + 1) * ((26 * H ^ 3 * Tt + 1) * M)) := by
    rw [aNl, eval_add, eval_mul, eval_C]
    exact Nat.add_le_add (sum_one_le fun r hr => pw_one (by omega) (hP1 r (by omega)) hTone.le)
      (Nat.mul_le_mul_left _ (sum_one_le fun r hr =>
        pm_one ((muT_le Tt (by omega) hH0).trans (Nat.le_succ _)) (hP1 r (by omega))))
  have hc : cT Tt H ≤ Tt * (4 * H * (H + 3)) := Nat.div_le_self _ _
  have sPh : (aPh S Tt H).eval 1 ≤ S * (Tt * ((H + 1) * M) + (Tt * (4 * H * (H + 3)) + 1) * M) := by
    simp only [aPh, eval_add, eval_mul, eval_C]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (sum_one_le fun r hr => hQ1 r (by omega)))
      (Nat.mul_le_mul (by omega) (hQ1 _ (by omega))))
  have sPl : (aPl S Tt H).eval 1 ≤ S * (Tt * ((H + 1) * M) + (Tt * (4 * H * (H + 3)) + 1) * M) := by
    simp only [aPl, eval_add, eval_mul, eval_C]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (sum_one_le fun r hr => hP1 r (by omega)))
      (Nat.mul_le_mul (by omega) (hP1 _ (by omega))))
  simp only [digit _ (small sPl hx2), digit _ (small sPh hx2), digit _ (small sNl hx1), digit _ (small sNh hx1),
    digit _ (small sW (lt_of_le_of_lt (Nat.le_add_right _ _) hx1))] at hv he
  -- the enclosures
  have hTc : ∀ n, (T.coeff n : ℚ) = Tt * tq n := fun n => by
    rw [hTd, poly_coeff, htq]
    split_ifs with hn
    · field_simp
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : t.length ≤ n)]; simp
  have hTl : Lo Tt T tq := fun n => (hTc n).le
  have hTh : Hi Tt T tq := fun n => (hTc n).ge
  have lW : Hi (S * (S * Tt)) (aWh S H T) (wq H tq) := Hi.sum fun r hr => pw_hi hS hTh htq0 (by omega)
  have lNl : Lo (S * (S * Tt)) (aNl S Tt H T) fun n => wq H tq n + ∑ i ∈ range (H + 1), muQ H i * mz (H + 1 - i) (certB i) n := by
    refine (Lo.sum fun r hr => pw_lo hS hTl htq0 (by omega)).add fun n => ?_
    have := (Lo.sum (m := H + 1) fun r _ => pm_lo hS hH0 Tt r).const (s := S) (α := 1) (a := S) (by simp) (by positivity) n
    refine this.trans (le_of_eq ?_); ring
  have lNh : Hi (S * (S * Tt)) (aNh S Tt H T) fun n => wq H tq n + ∑ i ∈ range (H + 1), muQ H i * mz (H + 1 - i) (certB i) n := by
    refine lW.add fun n => ?_
    have := (Hi.sum (m := H + 1) fun r _ => pm_hi hS hH0 Tt r).const (s := S) (α := 1) (a := S) (by simp)
      (fun n => mul_nonneg (by positivity) (sum_nonneg fun i _ =>
        mul_nonneg (muT_bounds Tt hH0 i).2.2 (mz_nonneg (certB_nonneg i) _ _))) n
    refine le_trans (le_of_eq ?_) this; ring
  have hcQ : 0 ≤ cQ H := by unfold cQ; positivity
  have lPl : Lo (S * (S * Tt)) (aPl S Tt H) fun n => ∑ i ∈ range (H + 1), certB i n + cQ H * certB (H + 1) n := fun n => by
    have a1 := (Lo.sum (m := H + 1) fun r _ => pP_lo hS r).const (s := Tt) (α := 1) (a := Tt) (by simp) (by positivity)
    have a2 := (pP_lo hS (H + 1)).const (s := Tt) (α := cQ H) (cT_bounds Tt H).1 (by positivity)
    have := (a1.add a2).const (s := S) (α := 1) (a := S) (by simp) (by positivity) n
    refine this.trans (le_of_eq ?_); ring
  have lPh : Hi (S * (S * Tt)) (aPh S Tt H) fun n => ∑ i ∈ range (H + 1), certB i n + cQ H * certB (H + 1) n := fun n => by
    have hb0 : ∀ n, 0 ≤ ∑ i ∈ range (H + 1), certB i n := fun n => sum_nonneg fun i _ => certB_nonneg i n
    have a1 := (Hi.sum (m := H + 1) fun r _ => pQ_hi hS r).const (s := Tt) (α := 1) (a := Tt) (by simp)
      fun n => mul_nonneg (by positivity) (hb0 n)
    have a2 := (pQ_hi hS (H + 1)).const (s := Tt) (α := cQ H) (cT_bounds Tt H).2
      fun n => mul_nonneg (by positivity) (certB_nonneg _ n)
    have := (a1.add a2).const (s := S) (α := 1) (a := S) (by simp) (fun n => by
      have := hb0 n; have := certB_nonneg (H + 1) n; positivity) n
    refine le_trans (le_of_eq ?_) this; ring
  constructor
  · rw [certV_eq, sum_mul]
    refine le_trans (sum_le_sum fun n _ => ?_) ((Nat.cast_le (α := ℚ)).2 hv |>.trans' (by push_cast; exact le_refl _))
    calc tq n * wq H tq n * (S * (S * Tt) * Tt) = (Tt * tq n) * (S * (S * Tt) * wq H tq n) := by ring
      _ = (t.getD n 0 : ℚ) * (S * (S * Tt) * wq H tq n) := by rw [htq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (lW n) (by positivity)
  · have hE : certE H tq = ∑ n ∈ range (H + 1), res H tq n ^ 2 := rfl
    rw [hE, sum_mul]
    refine le_trans (sum_le_sum fun n hn => ?_) ((Nat.cast_le (α := ℚ)).2 he |>.trans' (by rw [Nat.cast_sum]))
    rw [res_eq hH0 (by simpa [Nat.lt_succ_iff] using hn), ← mul_pow]
    exact abs_le_dist (lPl n) (lPh n) (lNl n) (lNh n)

end LowerDegrees.Disk
