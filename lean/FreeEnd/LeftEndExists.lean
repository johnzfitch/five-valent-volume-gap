/-
The left end, part 16: the products satisfy `IsLeft`, `IsLeft` is linear, the traces of the products span the sines, and the existence.
-/
import FreeEnd.LeftEndSol

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

theorem om_box {s t : ℝ} (ht : t < Real.pi) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : Icc a s ×ˢ Icc c t ⊆ Om := fun _ hp =>
  ⟨ha.trans_le hp.1.1, hc.trans_le hp.2.1, hp.2.2.trans_lt ht⟩

/-- The integral equation for the products. -/
theorem zz_int (cl : Bool) (j : ℕ) {p q : ℝ[X]} {m n : ℝ} (hp : Eig (ax j) (j + 1 / 2) m p) (hq : Eig (ay cl j) (j + 1 / 2) n q) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Icc 0 Real.pi) : zz' cl j p q (s, t) = dprim (fun r => cc m n r * zz' cl j p q r) (s, t) := by
  obtain ⟨C, hC, hb⟩ := zz_bound cl j p q
  have hc := fun p q => (zz_smooth cl j p q).continuousOn
  have hi := cc_int m n (hc p q) hC (fun s t hs ht => (hb s t hs ht).1) s
  have hOI : Om ⊆ Ioi 0 ×ˢ Icc 0 Real.pi := prod_mono le_rfl Ioo_subset_Icc_self
  rcases eq_or_lt_of_le hs with h0 | h0
  · subst h0
    have := (hb 0 t le_rfl ht).1
    rw [Real.sinh_zero, mul_zero] at this
    rw [abs_nonpos_iff.1 this, dprim, box]; simp
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · subst h1
    have := (hb s 0 hs ht).2
    rw [mul_zero] at this
    rw [abs_nonpos_iff.1 this, dprim, box]; simp
  have key : ∀ x ∈ Ioo 0 Real.pi, zz' cl j p q (s, x) = dprim (fun r => cc m n r * zz' cl j p q r) (s, x) := by
    intro x hx
    refine dprim_of_rect (γ := 3 / 8) (by norm_num) h0 hx.1 (fun a ha c hc' => ?_) (hi.mono_set (prod_mono le_rfl (Ioc_subset_Ioc_right hx.2.le))) ?_
    · have hO := om_box (s := s) hx.2 ha.1 hc'.1
      refine rect_ts (g := fun r => (zz' cl j (dd (ax j) p) q r - zz' cl j p (dd (ay cl j) q) r) / Real.sin r.2) ha.2.le hc'.2.le (fun r hr => zz_t (hO hr) cl j p q)
        (fun r hr => zz_st (hO hr) cl j hp hq) ?_ ?_
      · exact ((((hc _ _).sub (hc _ _)).mono hOI).div (by fun_prop) fun r hr => (om_facts (s := r.1) (t := r.2) hr).2.1.ne').mono hO
      · exact (((cc_cont m n).mul (hc p q)).mono hOI).mono hO
    · refine ⟨C * Real.cosh s * (s * x) ^ (1 / 8 : ℝ), fun r hr => ?_⟩
      have r1 : 0 < r.1 := hr.1.1
      have r2 : 0 < r.2 := hr.2.1
      have b := hb r.1 r.2 r1.le ⟨r2.le, hr.2.2.trans hx.2.le⟩
      have hch := Real.one_le_cosh s
      have b1 : |zz' cl j p q r| ≤ C * Real.cosh s * min r.1 r.2 := by
        rcases min_choice r.1 r.2 with e | e <;> rw [e]
        · refine b.1.trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (sinh_bounds r1.le hr.1.2).2.1 hC
        · refine b.2.trans (mul_le_mul_of_nonneg_right ?_ r2.le); nlinarith
      have b2 : min r.1 r.2 ≤ (r.1 * r.2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) r1.le
      have b3 : (r.1 * r.2) ^ (1 / 2 : ℝ) = (r.1 * r.2) ^ (1 / 8 : ℝ) * (r.1 * r.2) ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have b4 : (r.1 * r.2) ^ (1 / 8 : ℝ) ≤ (s * x) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul hr.1.2 hr.2.2 r2.le hs) (by norm_num)
      rw [b3] at b2
      calc _ ≤ C * Real.cosh s * ((r.1 * r.2) ^ (1 / 8 : ℝ) * (r.1 * r.2) ^ (3 / 8 : ℝ)) := b1.trans (by gcongr)
        _ ≤ C * Real.cosh s * ((s * x) ^ (1 / 8 : ℝ) * (r.1 * r.2) ^ (3 / 8 : ℝ)) := by gcongr
        _ = _ := by ring
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · subst h2
    have c1 : ContinuousOn (fun x => zz' cl j p q (s, x)) (Icc 0 Real.pi) :=
      (hc p q).comp (by fun_prop : Continuous fun x : ℝ => ((s, x) : ℝ × ℝ)).continuousOn fun x hx => ⟨h0, hx⟩
    have c2 := dprim_cont_t ht.1 hi
    refine EqOn.of_subset_closure (s := Ioo 0 Real.pi) (t := Icc 0 Real.pi) (fun x hx => key x hx) c1 c2 Ioo_subset_Icc_self ?_ ht
    rw [closure_Ioo Real.pi_pos.ne]
  · exact key t ⟨h1, h2⟩

/-- The products are solutions. -/
theorem zz_isLeft (cl : Bool) (j : ℕ) {p q : ℝ[X]} {m n : ℝ} {closed : Prop} (hcl : closed → cl = true) (hp : Eig (ax j) (j + 1 / 2) m p)
    (hq : Eig (ay cl j) (j + 1 / 2) n q) : IsLeft m n closed (zz' cl j p q) := by
  obtain ⟨C, hC, hb⟩ := zz_bound cl j p q
  refine ⟨zz_cont cl j p q, fun t ht => ?_, fun s hs => ?_, fun h s hs => ?_, ⟨1, one_pos, C * Real.cosh 1, fun r hr => ?_⟩, fun s t hs ht => ?_⟩
  · have := (hb 0 t le_rfl ht).1
    rw [Real.sinh_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
  · have := (hb s 0 hs ⟨le_rfl, Real.pi_pos.le⟩).2
    rw [mul_zero] at this; exact abs_nonpos_iff.1 this
  · rw [zz', hcl h]; simp [ww]
  · have key : ∀ τ : ℝ, dist r (0, τ) ≤ 1 → |zz' cl j p q r| ≤ C * Real.cosh 1 * dist r (0, τ) ^ (1 : ℝ) := fun τ hd => by
      have h1 : r.1 ≤ dist r (0, τ) := by
        rw [Prod.dist_eq]; refine le_trans ?_ (le_max_left _ _)
        simp only [Real.dist_eq, sub_zero]; exact le_abs_self _
      rw [Real.rpow_one, mul_assoc]
      have hr1 : 0 ≤ r.1 := hr.1
      refine (hb r.1 r.2 hr1 hr.2).1.trans (mul_le_mul_of_nonneg_left ((sinh_bounds hr1 (h1.trans hd)).2.1.trans ?_) hC)
      have := Real.cosh_pos 1
      gcongr
    exact ⟨key 0, key Real.pi⟩
  · have hi := (cc_int m n (zz_smooth cl j p q).continuousOn hC (fun s t hs ht => (hb s t hs ht).1) s).mono_set (prod_mono le_rfl (Ioc_subset_Ioc_right ht.2) : box s t ⊆ box s Real.pi)
    have e : (fun r => potential m n 0 0 r * zz' cl j p q r) = fun r => -2 * (cc m n r * zz' cl j p q r) := by funext r; rw [cc_eq]; ring
    rw [e]
    refine ⟨hi.const_mul (-2), ?_⟩
    rw [integral_const_mul, zz_int cl j hp hq hs ht, dprim, box]; ring

theorem isLeft_zero (m n : ℝ) (closed : Prop) : IsLeft m n closed fun _ => 0 := by
  refine ⟨continuousOn_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ⟨1, one_pos, 0, fun _ _ => by simp⟩, fun s t _ _ => by simp⟩

theorem IsLeft.add_smul {m n : ℝ} {closed : Prop} {P Q : ℝ × ℝ → ℝ} (hP : IsLeft m n closed P) (hQ : IsLeft m n closed Q) (c : ℝ) :
    IsLeft m n closed fun r => P r + c * Q r := by
  obtain ⟨a1, a2, a3, a4, ⟨α, hα, A, a5⟩, a6⟩ := hP
  obtain ⟨b1, b2, b3, b4, ⟨β, hβ, B, b5⟩, b6⟩ := hQ
  refine ⟨a1.add (b1.const_smul c), fun t ht => by simp [a2 t ht, b2 t ht], fun s hs => by simp [a3 s hs, b3 s hs],
    fun h s hs => by simp [a4 h s hs, b4 h s hs], ⟨min α β, lt_min hα hβ, |A| + |c| * |B|, fun r hr => ?_⟩, fun s t hs ht => ?_⟩
  · have key : ∀ d, 0 ≤ d → d ≤ 1 → |P r| ≤ A * d ^ α → |Q r| ≤ B * d ^ β → |P r + c * Q r| ≤ (|A| + |c| * |B|) * d ^ min α β := fun d h0 h1 h2 h3 => by
      have k1 : d ^ α ≤ d ^ min α β := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (lt_min hα hβ).le (min_le_left _ _)
      have k2 : d ^ β ≤ d ^ min α β := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (lt_min hα hβ).le (min_le_right _ _)
      have n1 : 0 ≤ d ^ α := Real.rpow_nonneg h0 _
      have n2 : 0 ≤ d ^ β := Real.rpow_nonneg h0 _
      have l1 : |P r| ≤ |A| * d ^ min α β := h2.trans (mul_le_mul (le_abs_self A) k1 n1 (abs_nonneg A))
      have l2 : |Q r| ≤ |B| * d ^ min α β := h3.trans (mul_le_mul (le_abs_self B) k2 n2 (abs_nonneg B))
      have := mul_le_mul_of_nonneg_left l2 (abs_nonneg c)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; linarith
    exact ⟨fun h => key _ dist_nonneg h ((a5 r hr).1 h) ((b5 r hr).1 h), fun h => key _ dist_nonneg h ((a5 r hr).2 h) ((b5 r hr).2 h)⟩
  · obtain ⟨i1, e1⟩ := a6 s t hs ht
    obtain ⟨i2, e2⟩ := b6 s t hs ht
    have e : (fun r => potential m n 0 0 r * (P r + c * Q r)) = fun r => potential m n 0 0 r * P r + c * (potential m n 0 0 r * Q r) := by funext r; ring
    rw [e]
    refine ⟨i1.add (i2.const_mul c), ?_⟩
    rw [integral_add i1 (i2.const_mul c), integral_const_mul]; simp only [e1, e2]; ring

theorem isLeft_sum {m n : ℝ} {closed : Prop} {ι : Type*} (S : Finset ι) (P : ι → ℝ × ℝ → ℝ) (hP : ∀ i, IsLeft m n closed (P i)) (c : ι → ℝ) :
    IsLeft m n closed fun r => ∑ i ∈ S, c i * P i r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isLeft_zero m n closed
  | insert a S ha ih =>
    have := IsLeft.add_smul ih (hP a) (c a)
    convert this using 1
    funext r; rw [Finset.sum_insert ha]; ring

end FreeEnd.LeftEnd
