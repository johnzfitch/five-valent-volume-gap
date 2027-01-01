/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on all three pairings, second part: on a state every ordered product of the operators `W_i(s)`, of functions of
the `D_i` and of functions of `H` acts as the product of the scalars in the sectors (`ordered_products`).
-/
import PairingMeasurements.StateOne
import PairingMeasurements.StateOrdK
import PairingMeasurements.StateTurnC
import PairingMeasurements.StateOrder
import ThreePairings.WordOp
import ThreePairings.WordScale

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings Filter Topology

namespace Ordered

section Calculus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

lemma matFun_le {f g : ℝ → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) (v : EuclideanSpace ℂ ι) : ‖act (matFun hA f) v‖ ≤ ‖act (matFun hA g) v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Word.norm_matFun_sq, Word.norm_matFun_sq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h _) 2) (sq_nonneg _)

lemma matFun_bound {f : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c) (v : EuclideanSpace ℂ ι) : ‖act (matFun hA f) v‖ ≤ c * ‖v‖ := by
  refine (matFun_le hA (g := fun _ => (c : ℂ)) (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg hc]; exact h x) v).trans ?_
  rw [matFun_const, act, Word.act_smul, Word.act_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

/-- A bounded continuous function near a point. -/
lemma cont_near {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x - f t‖ ≤ ε + C * |x - t| := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hf t ε hε
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨2 * K / δ, by positivity, fun x => ?_⟩
  by_cases hx : |x - t| < δ
  · have h1 := (h x hx).le
    rw [dist_eq_norm] at h1
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have h2 : 2 * K ≤ 2 * K / δ * |x - t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hx) (by positivity)
    linarith [norm_sub_le (f x) (f t), hK x, hK t]

/-- An approximate eigenvector of `A` is one of `f(A)`. -/
lemma matFun_near {f : ℝ → ℂ} {t ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (h : ∀ x, ‖f x - f t‖ ≤ ε + C * |x - t|) (v : EuclideanSpace ℂ ι) :
    ‖act (matFun hA f) v - f t • v‖ ≤ ε * ‖v‖ + C * ‖act A v - (t : ℂ) • v‖ := by
  have e1 : act (matFun hA f) v - f t • v = act (matFun hA fun x => f x + (-f t)) v := by
    rw [← matFun_add, matFun_const, act, act, Word.act_add, Word.act_smul, Word.act_one, neg_smul, sub_eq_add_neg]
  have e2 : act (matFun hA fun x => (x : ℂ) + (-(t : ℂ))) v = act A v - (t : ℂ) • v := by
    rw [← matFun_add, matFun_const, matFun_id, act, Word.act_add, Word.act_smul, Word.act_one, neg_smul, sub_eq_add_neg]
  have h1 := matFun_le hA (f := fun x => f x + (-f t)) (g := fun x => (ε : ℂ) + ((C * |x - t| : ℝ) : ℂ)) (fun x => by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← sub_eq_add_neg]; exact h x) v
  rw [e1]
  refine h1.trans ?_
  rw [← matFun_add, act, Word.act_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [matFun_const, Word.act_smul, Word.act_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
  · have h2 := matFun_le hA (f := fun x => ((C * |x - t| : ℝ) : ℂ)) (g := fun x => (C : ℂ) * ((x : ℂ) + (-(t : ℂ)))) (fun x => by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_abs]) v
    refine h2.trans (le_of_eq ?_)
    rw [← matFun_mul, matFun_const, act, Word.act_mul, Word.act_smul, Word.act_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact congrArg (fun z => C * ‖z‖) e2

end Calculus

section Operators

variable {a : Fin 5 → ℕ}

lemma pair_bound (I K : Fin 5) {f : ℝ → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act (pairFun a I K f) v‖ ≤ ‖v‖ :=
  (matFun_bound _ zero_le_one (fun _ => h _) v).trans_eq (one_mul _)

lemma sign_bound (I K : Fin 5) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act (signOp a I K) v‖ ≤ ‖v‖ :=
  pair_bound I K (fun x => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _) v

lemma mul_bound {A B : Op a} (hA : ∀ v, ‖act A v‖ ≤ ‖v‖) (hB : ∀ v, ‖act B v‖ ≤ ‖v‖) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act (A * B) v‖ ≤ ‖v‖ := by
  rw [act, Word.act_mul]; exact (hA _).trans (hB v)

lemma opW_bound (L : ℝ) (k : Fin 3) (s : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act (opW a L k s) v‖ ≤ ‖v‖ := by
  have hx : ∀ x : ℝ, ‖Complex.exp (Complex.I * s * x)‖ ≤ 1 := fun x => by
    rw [show Complex.I * s * x = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : ∀ I K v, ‖act (logFun a I K fun x => Complex.exp (Complex.I * s * x)) v‖ ≤ ‖v‖ := fun I K v => pair_bound I K (fun _ => hx _) v
  have h2 : ∀ I K v, ‖act (logFun a I K fun x => Complex.exp (Complex.I * s * (x - L : ℝ))) v‖ ≤ ‖v‖ := fun I K v => pair_bound I K (fun _ => hx _) v
  unfold opW
  refine mul_bound (fun v => ?_) (fun v => ?_) v <;> fin_cases k
  · exact h1 1 2 v
  · exact h1 1 2 v
  · exact mul_bound (mul_bound (sign_bound 2 3) (h1 1 3)) (sign_bound 2 3) v
  · exact h2 2 3 v
  · exact mul_bound (mul_bound (sign_bound 1 2) (h2 1 3)) (sign_bound 1 2) v
  · exact h2 2 3 v

lemma log_comm {I K : Fin 5} (h0 : I ≠ K) (h1 : I ≠ 0) (h2 : I ≠ 4) (h3 : K ≠ 0) (h4 : K ≠ 4) (f : ℝ → ℂ) (H : ℤ) : Commute (logFun a I K f) (sector a H) :=
  StateTurn.far_comm h0 h1 h2 h3 h4 _ _

lemma sign_comm {I K : Fin 5} (h0 : I ≠ K) (h1 : I ≠ 0) (h2 : I ≠ 4) (h3 : K ≠ 0) (h4 : K ≠ 4) (H : ℤ) : Commute (signOp a I K) (sector a H) :=
  StateTurn.far_comm h0 h1 h2 h3 h4 _ _

lemma comm_three {A B P : Op a} (hA : Commute A P) (hB : Commute B P) : Commute (A * B * A) P := (hA.mul_left hB).mul_left hA

lemma funX_comm (k : Fin 3) (f : ℝ → ℂ) (H : ℤ) : Commute (funX a k f) (sector a H) := by
  have h1 : Commute (logFun a 1 2 f) (sector a H) := log_comm (by decide) (by decide) (by decide) (by decide) (by decide) f H
  have h2 : Commute (signOp a 2 3 * logFun a 1 3 f * signOp a 2 3) (sector a H) :=
    comm_three (sign_comm (by decide) (by decide) (by decide) (by decide) (by decide) H) (log_comm (by decide) (by decide) (by decide) (by decide) (by decide) f H)
  match k with
  | 0 => exact h1
  | 1 => exact h1
  | 2 => exact h2

lemma funY_comm (L : ℝ) (k : Fin 3) (f : ℝ → ℂ) (H : ℤ) : Commute (funY a L k f) (sector a H) := by
  have h1 : Commute (logFun a 2 3 fun x => f (x - L)) (sector a H) := log_comm (by decide) (by decide) (by decide) (by decide) (by decide) _ H
  have h2 : Commute (signOp a 1 2 * logFun a 1 3 (fun x => f (x - L)) * signOp a 1 2) (sector a H) :=
    comm_three (sign_comm (by decide) (by decide) (by decide) (by decide) (by decide) H) (log_comm (by decide) (by decide) (by decide) (by decide) (by decide) _ H)
  match k with
  | 0 => exact h1
  | 1 => exact h2
  | 2 => exact h1

lemma pair_herm (I K : Fin 5) {f : ℝ → ℂ} (h : ∀ x, star (f x) = f x) : (pairFun a I K f)ᴴ = pairFun a I K f := by
  rw [pairFun_conjTranspose]; exact congrArg _ (funext h)

lemma sign_herm (I K : Fin 5) : (signOp a I K)ᴴ = signOp a I K := pair_herm I K fun _ => Complex.conj_ofReal _

/-- The operators `D_i` are symmetric. -/
theorem opD_herm (a : Fin 5 → ℕ) (L : ℝ) (k : Fin 3) : (opD a L k).IsHermitian := by
  have h1 : ∀ I K, (logFun a I K fun x => (x : ℂ))ᴴ = logFun a I K fun x => (x : ℂ) := fun I K => pair_herm I K fun _ => Complex.conj_ofReal _
  have h2 : ∀ I K, (logFun a I K fun x => ((x - L : ℝ) : ℂ))ᴴ = logFun a I K fun x => ((x - L : ℝ) : ℂ) := fun I K => pair_herm I K fun _ => Complex.conj_ofReal _
  have h3 : ∀ {A B : Op a}, Aᴴ = A → Bᴴ = B → (A * B * A)ᴴ = A * B * A := fun hA hB => by rw [conjTranspose_mul, conjTranspose_mul, hA, hB, Matrix.mul_assoc]
  refine IsHermitian.add ?_ ?_ <;> fin_cases k
  · exact h1 1 2
  · exact h1 1 2
  · exact h3 (sign_herm 2 3) (h1 1 3)
  · exact h2 2 3
  · exact h3 (sign_herm 1 2) (h2 1 3)
  · exact h2 2 3

lemma opD_comm (L : ℝ) (k : Fin 3) (H : ℤ) : Commute (opD a L k) (sector a H) := (funX_comm k _ H).add_left (funY_comm L k _ H)

lemma opW_comm (L : ℝ) (k : Fin 3) (s : ℝ) (H : ℤ) : Commute (opW a L k s) (sector a H) := (funX_comm k _ H).mul_left (funY_comm L k _ H)

lemma sector_bound (H : ℤ) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act (sector a H) v‖ ≤ ‖v‖ :=
  pair_bound 0 4 (fun x => by split_ifs <;> simp) v

lemma sector_mul (H H' : ℤ) : sector a H * sector a H' = if H = H' then sector a H else 0 := by
  unfold sector
  rw [pairFun_mul]
  split_ifs with h
  · subst h
    exact congrArg _ (funext fun l => by split_ifs <;> simp)
  · have e : (fun l : ℝ => (if 2 * l = (a 4 : ℝ) + H then (1 : ℂ) else 0) * if 2 * l = (a 4 : ℝ) + H' then 1 else 0) = fun _ => 0 := funext fun l => by
      by_cases h1 : 2 * l = (a 4 : ℝ) + H
      · rw [ite_eq_right (c := 2 * l = (a 4 : ℝ) + H') (fun h2 => h (by exact_mod_cast (add_left_cancel (h1.symm.trans h2)))), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [e, pairFun_const, zero_smul]

lemma sector_inner (H : ℤ) (v : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ v (act (sector a H) v) = ((‖act (sector a H) v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (sector a H)ᴴ = sector a H := pair_herm 0 4 fun x => by split_ifs <;> simp
  have h2 : act (sector a H) v = act (sector a H) (act (sector a H) v) := by
    have h := Word.act_mul (sector a H) (sector a H) v
    rw [sector_mul, ite_eq_left rfl] at h
    exact h
  have h3 : inner ℂ v (act (sector a H) v) = inner ℂ (act (sector a H) v) (act (sector a H) v) :=
    (congrArg (inner ℂ v) h2).trans ((Word.inner_act' _ _ _).trans (by rw [h1]))
  rw [h3, inner_self_eq_norm_sq_to_K]; norm_cast

end Operators

end Ordered

end PairingMeasurements
