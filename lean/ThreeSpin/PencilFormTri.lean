/-
Helpers for `ThreeSpin.PencilForm`: the triangular basis `tri` of Appendix A, on which `ℒ(H)` has links to
the nearest neighbours only (`lM_tri`).
-/
import ThreeSpin.PencilFormBasis

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

/-- `κ (κ - 1) ⋯ (κ - p + 1)`. -/
noncomputable def fall (κ : ℂ) (p : ℕ) : ℂ := ∏ i ∈ range p, (κ - i)

lemma fall_succ (κ : ℂ) (p : ℕ) : fall κ (p + 1) = fall κ p * (κ - p) := prod_range_succ _ _

lemma fall_succ' (κ : ℂ) (p : ℕ) : fall κ (p + 1) = κ * fall (κ - 1) p := by
  rw [fall, fall, prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact prod_congr rfl fun i _ => by push_cast; ring

lemma fall_ne {κ : ℂ} (h : ∀ j : ℕ, κ ≠ j) (p : ℕ) : fall κ p ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (h i)

/-- The coefficients of the triangular basis. -/
noncomputable def cf (κ : ℂ) (r v p : ℕ) : ℂ := (-1) ^ p * (r.descFactorial p : ℂ) * (v.choose p : ℂ) / fall κ p

lemma cf_zero (κ : ℂ) (r v : ℕ) : cf κ r v 0 = 1 := by simp [cf, fall]

lemma cf_large {κ : ℂ} {r v p : ℕ} (h : r < p ∨ v < p) : cf κ r v p = 0 := by
  rcases h with h | h
  · rw [cf, Nat.descFactorial_of_lt h]; simp
  · rw [cf, Nat.choose_eq_zero_of_lt h]; simp

lemma desc_succ (r p : ℕ) : (r.descFactorial (p + 1) : ℂ) = ((r : ℂ) - p) * r.descFactorial p := by
  rcases lt_or_ge r p with h | h
  · rw [Nat.descFactorial_of_lt h, Nat.descFactorial_of_lt (by omega)]; simp
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]

lemma choose_succ (v p : ℕ) : (v.choose (p + 1) : ℂ) = (v.choose p : ℂ) * ((v : ℂ) - p) / (p + 1) := by
  have h0 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  rw [eq_div_iff h0]
  rcases lt_or_ge v p with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq v p

/-- The recursion of the coefficients. -/
lemma cf_succ {κ : ℂ} (h : ∀ j : ℕ, κ ≠ j) (r v p : ℕ) :
    cf κ r v (p + 1) = -(((r : ℂ) - p) * ((v : ℂ) - p) / ((p + 1) * (κ - p))) * cf κ r v p := by
  have h0 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  have h1 := fall_ne h p
  have h2 := sub_ne_zero.2 (h p)
  rw [cf, cf, desc_succ, choose_succ, fall_succ, pow_succ]
  field_simp

lemma cf_v_succ (κ : ℂ) (r v p : ℕ) : cf κ r (v + 1) p * ((v : ℂ) + 1 - p) = ((v : ℂ) + 1) * cf κ r v p := by
  have : ((v + 1).choose p : ℂ) * ((v : ℂ) + 1 - p) = ((v : ℂ) + 1) * v.choose p := by
    rcases lt_or_ge (v + 1) p with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have h1 := Nat.add_one_mul_choose_eq v p
      have h2 := Nat.choose_succ_right_eq (v + 1) p
      have h3 : ((v + 1 - p : ℕ) : ℂ) = (v : ℂ) + 1 - p := by rw [Nat.cast_sub h]; push_cast; ring
      rw [← h3]
      have h4 : (v + 1).choose p * (v + 1 - p) = (v + 1) * v.choose p := by
        rw [← h2, ← h1]
      exact_mod_cast h4
  rw [cf, cf]
  linear_combination ((-1) ^ p * (r.descFactorial p : ℂ) / fall κ p) * this

/-- The coefficients of the row above. -/
lemma cf_up {κ : ℂ} (h : ∀ j : ℕ, κ ≠ j) (r v p : ℕ) :
    cf κ r (v + 1) (p + 1) = -(((r : ℂ) - p) * ((v : ℂ) + 1) / ((p + 1) * (κ - p))) * cf κ r v p := by
  have h0 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  have h2 := sub_ne_zero.2 (h p)
  rw [cf_succ h]
  have := cf_v_succ κ r v p
  push_cast
  field_simp
  linear_combination -((r : ℂ) - p) * this

lemma cf_shift_up {κ : ℂ} (h : ∀ j : ℕ, κ ≠ j) (h1 : κ + 1 ≠ 0) (h2 : κ + 2 ≠ 0) (r v p : ℕ) :
    cf (κ + 2) (r + 1) (v + 1) (p + 1) = -(((r : ℂ) + 1) * ((v : ℂ) + 1) * (κ + 1 - p) /
      ((p + 1) * ((κ + 2) * (κ + 1)))) * cf κ r v p := by
  have h0 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  have hf := fall_ne h p
  have e1 : fall (κ + 2) (p + 1) * (κ + 1 - p) = (κ + 2) * (κ + 1) * fall κ p := by
    have : fall (κ + 2) (p + 2) = (κ + 2) * (κ + 1) * fall κ p := by
      rw [fall_succ', show κ + 2 - 1 = κ + 1 by ring, fall_succ', show κ + 1 - 1 = κ by ring, mul_assoc]
    rw [← this, fall_succ _ (p + 1)]; push_cast; ring
  have e2 : ((r + 1).descFactorial (p + 1) : ℂ) = ((r : ℂ) + 1) * r.descFactorial p := by
    rw [Nat.succ_descFactorial_succ]; push_cast; ring
  have e3 : ((v + 1).choose (p + 1) : ℂ) = ((v : ℂ) + 1) * v.choose p / (p + 1) := by
    rw [eq_div_iff h0]; exact_mod_cast (Nat.add_one_mul_choose_eq v p).symm
  by_cases hz : κ + 1 - p = 0
  · -- the falling factorial vanishes only beyond the range
    exfalso
    rcases p with _ | _ | p
    · apply h1; simpa using hz
    · exact h 0 (by push_cast at hz ⊢; linear_combination hz)
    · exact h (p + 1) (by push_cast at hz ⊢; linear_combination hz)
  have hne : fall (κ + 2) (p + 1) ≠ 0 := fun h' => by
    rw [h', zero_mul] at e1
    exact mul_ne_zero (mul_ne_zero h2 h1) hf e1.symm
  rw [cf, cf, e2, e3, pow_succ, div_eq_iff hne]
  field_simp
  linear_combination ((r.descFactorial p : ℂ) * (v.choose p)) * e1

lemma cf_shift_down {κ : ℂ} (h : ∀ j : ℕ, κ ≠ j) (r v p : ℕ) :
    (r : ℂ) * v * cf (κ - 2) (r - 1) (v - 1) p =
      -(κ * (κ - 1) * (p + 1) / (κ - (p + 1))) * cf κ r v (p + 1) := by
  have h0 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
  have hf := fall_ne h (p + 2)
  have hf1 := fall_ne h (p + 1)
  have hκ : κ ≠ 0 := by simpa using h 0
  have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.2 (by simpa using h 1)
  have hκ2 : κ - (p + 1) ≠ 0 := sub_ne_zero.2 (by simpa using h (p + 1))
  rcases r with _ | r
  · rw [cf_large (Or.inl (Nat.succ_pos p))]; simp
  rcases v with _ | v
  · rw [cf_large (r := r + 1) (Or.inr (Nat.succ_pos p))]; simp
  have e1 : fall κ (p + 2) = κ * (κ - 1) * fall (κ - 2) p := by
    rw [fall_succ', fall_succ', show κ - 1 - 1 = κ - 2 by ring, mul_assoc]
  have hg : fall (κ - 2) p ≠ 0 := fun h' => hf (by rw [e1, h', mul_zero])
  have e4 : fall κ (p + 1) * (κ - (p + 1)) = κ * (κ - 1) * fall (κ - 2) p := by
    rw [← e1, fall_succ _ (p + 1)]; push_cast; rfl
  have e2 : ((r + 1).descFactorial (p + 1) : ℂ) = ((r : ℂ) + 1) * r.descFactorial p := by
    rw [Nat.succ_descFactorial_succ]; push_cast; ring
  have e3 : ((v + 1).choose (p + 1) : ℂ) = ((v : ℂ) + 1) * v.choose p / (p + 1) := by
    rw [eq_div_iff h0]; exact_mod_cast (Nat.add_one_mul_choose_eq v p).symm
  simp only [Nat.add_sub_cancel, cf]
  rw [e2, e3, pow_succ]
  push_cast
  field_simp
  linear_combination ((r.descFactorial p) * (v.choose p)) * e4

variable {a : Fin 3 → ℕ} {M : ℤ} {F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ}

/-- The triangular basis. -/
noncomputable def tri (F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ) (σ : ℂ) (x k m : ℤ) :
    E a := ∑ p ∈ range (((a 2 + m) / 2).toNat + 1),
  cf (σ - k) ((a 2 + m) / 2).toNat ((x - k) / 2).toNat p • st F x (k + 2 * p) (m - 2 * p)

lemma tri_range (σ : ℂ) {x k m : ℤ} {r v N : ℕ} (hr : ((a 2 + m) / 2).toNat = r) (hv : ((x - k) / 2).toNat = v)
    (hN : r < N) : tri F σ x k m = ∑ p ∈ range N, cf (σ - k) r v p • st F x (k + 2 * p) (m - 2 * p) := by
  rw [tri, hr, hv]
  refine sum_subset (range_mono (by omega)) fun p _ hp => ?_
  rw [cf_large (Or.inl (by simpa using hp)), zero_smul]

lemma sum_two {W : Type*} [AddCommGroup W] [Module ℂ W] {A B C : ℕ → ℂ} (Y : ℕ → W) {N : ℕ} (hN : A N = 0)
    (h0 : C 0 = A 0) (h1 : ∀ p < N, C (p + 1) = A (p + 1) + B p) :
    ∑ p ∈ range N, (A p • Y p + B p • Y (p + 1)) = ∑ p ∈ range (N + 1), C p • Y p := by
  have e : ∑ p ∈ range N, A p • Y p = ∑ p ∈ range (N + 1), A p • Y p := by
    rw [sum_range_succ, hN, zero_smul, add_zero]
  rw [sum_add_distrib, e, sum_range_succ', sum_range_succ', h0, add_right_comm, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p hp => by rw [h1 p (mem_range.1 hp), add_smul]

lemma sum_three {W : Type*} [AddCommGroup W] [Module ℂ W] {f g h C D : ℕ → ℂ} (Z : ℕ → W) {N : ℕ}
    (hN : f N = 0) (hN' : f (N + 1) = 0) (hg : g N = 0) (h0 : C 0 = f 0) (h1 : C 1 = f 1 + g 0)
    (h2 : ∀ p < N, C (p + 2) + D p = f (p + 2) + g (p + 1) + h p) :
    ∑ p ∈ range N, (f p • Z p + g p • Z (p + 1) + h p • Z (p + 2)) =
      ∑ p ∈ range (N + 2), C p • Z p + ∑ p ∈ range N, D p • Z (p + 2) := by
  have e1 : ∑ p ∈ range N, f p • Z p = ∑ p ∈ range (N + 2), f p • Z p := by
    rw [sum_range_succ, sum_range_succ, hN, hN', zero_smul, add_zero, zero_smul, add_zero]
  have e2 : ∑ p ∈ range N, g p • Z (p + 1) = ∑ p ∈ range (N + 1), g p • Z (p + 1) := by
    rw [sum_range_succ, hg, zero_smul, add_zero]
  have e3 : ∑ p ∈ range N, C (p + 2) • Z (p + 2) + ∑ p ∈ range N, D p • Z (p + 2) =
      ∑ p ∈ range N, f (p + 2) • Z (p + 2) + ∑ p ∈ range N, g (p + 1) • Z (p + 2) +
        ∑ p ∈ range N, h p • Z (p + 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun p hp => by rw [← add_smul, h2 p (mem_range.1 hp), add_smul, add_smul]
  rw [sum_add_distrib, sum_add_distrib, e1, e2]
  simp only [sum_range_succ' _ (N + 1), sum_range_succ' _ N, zero_add, h0, h1, add_smul]
  have : ∀ (A B C C' f1 g0 f0 : W) (F G : W), C' = F + G + B → 
      F + f1 + f0 + (G + g0) + B = C' + (f1 + g0) + f0 := by intros; subst_vars; abel
  have e4 := this 0 (∑ p ∈ range N, h p • Z (p + 2)) 0 _ (f 1 • Z 1) (g 0 • Z 1) (f 0 • Z 0) _ _ e3
  refine e4.trans ?_
  abel

/-- **`ℒ(H)` on the triangular basis**: only the links between nearest neighbours remain. -/
theorem lM_tri (hF : IsFrame F) (H : ℂ) {x k m : ℤ} (hp : (x, k) ∈ pairSite (a 0) (a 1))
    (hm : -(a 2 : ℤ) ≤ m ∧ m ≤ a 2 ∧ (m - a 2) % 2 = 0) {u v r q : ℕ} (hx : x = u + v) (hk : k = u - v)
    (hA : (a 2 : ℤ) = r + q) (hm' : m = r - q) {σ κ : ℂ} (hσ : σ = H + ((k : ℂ) + m) / 2 - 1)
    (hκ : κ = σ - k) (h0 : ∀ j : ℕ, κ ≠ j) (h1 : κ + 1 ≠ 0) (h2 : κ + 2 ≠ 0 ∨ (q : ℂ) * u = 0) :
    (2 : ℂ) • op (lM a H) (tri F σ x k m) =
      ((xl (a 0) (a 1) (x + 2) : ℂ) * (σ - u)) • tri F σ (x + 2) k m +
      ((xl (a 0) (a 1) x : ℂ) * (u * v * (v + σ + 1))) • tri F σ (x - 2) k m -
      (Complex.I * (q * u * (κ + 2))) • tri F σ x (k - 2) (m + 2) +
      (Complex.I * (r * v * ((σ - u) * (κ - r) * (v + σ + 1) * (κ + q + 1)) / (κ * (κ - 1) * (κ + 1)))) •
        tri F σ x (k + 2) (m - 2) := by
  have hκ0 : κ ≠ 0 := by simpa using h0 0
  have hκ1 : κ - 1 ≠ 0 := sub_ne_zero.2 (by simpa using h0 1)
  have hσκ : σ = κ + u - v := by rw [hκ, hk]; push_cast; ring
  have hkc : (k : ℂ) = u - v := by rw [hk]; push_cast; rfl
  have hmc : (m : ℂ) = r - q := by rw [hm']; push_cast; rfl
  have hxc : (x : ℂ) = u + v := by rw [hx]; push_cast; rfl
  have hAc : (a 2 : ℂ) = r + q := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hA
  -- the states of the four rows
  set X := (xl (a 0) (a 1) (x + 2) : ℂ)
  set X' := (xl (a 0) (a 1) x : ℂ)
  have t0 : tri F σ x k m = ∑ p ∈ range (r + 1), cf κ r v p • st F x (k + 2 * p) (m - 2 * p) := by
    rw [hκ]; exact tri_range σ (by omega) (by omega) (by omega)
  have t1 : tri F σ (x + 2) k m = ∑ p ∈ range (r + 2), cf κ r (v + 1) p • st F (x + 2) (k + 2 * p) (m - 2 * p) := by
    rw [hκ]; exact tri_range σ (by omega) (by omega) (by omega)
  have t2 : tri F σ (x - 2) k m = ∑ p ∈ range (r + 2), cf κ r (v - 1) p • st F (x - 2) (k + 2 * p) (m - 2 * p) := by
    rw [hκ]; exact tri_range σ (by omega) (by omega) (by omega)
  set Z : ℕ → E a := fun p => st F x (k - 2 + 2 * p) (m + 2 - 2 * p) with hZ
  have t3 : tri F σ x (k - 2) (m + 2) = ∑ p ∈ range (r + 3), cf (κ + 2) (r + 1) (v + 1) p • Z p := by
    have : κ + 2 = σ - ((k - 2 : ℤ) : ℂ) := by rw [hκ]; push_cast; ring
    rw [this]; exact tri_range σ (by omega) (by omega) (by omega)
  have t4 : (r : ℂ) * v * 1 = 0 ∨ tri F σ x (k + 2) (m - 2) =
      ∑ p ∈ range (r + 1), cf (κ - 2) (r - 1) (v - 1) p • Z (p + 2) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · left; simp [hr]
    right
    have : κ - 2 = σ - ((k + 2 : ℤ) : ℂ) := by rw [hκ]; push_cast; ring
    rw [this, tri_range σ (r := r - 1) (v := v - 1) (N := r + 1) (by omega) (by omega) (by omega)]
    refine sum_congr rfl fun p _ => ?_
    simp only [hZ]; congr 2 <;> push_cast <;> ring
  -- one term
  have step : ∀ p ∈ range (r + 1), cf κ r v p • ((2 : ℂ) • op (lM a H) (st F x (k + 2 * p) (m - 2 * p))) =
      ((X * (σ - u - p) * cf κ r v p) • st F (x + 2) (k + 2 * p) (m - 2 * p) -
        (X * (r - p) * cf κ r v p) • st F (x + 2) (k + 2 * (p + 1 : ℕ)) (m - 2 * (p + 1 : ℕ))) +
      ((X' * ((u + p) * (v - p) * (v - p + σ + 1)) * cf κ r v p) • st F (x - 2) (k + 2 * p) (m - 2 * p) +
        (X' * ((r - p) * ((v - p) * (v - p - 1))) * cf κ r v p) •
          st F (x - 2) (k + 2 * (p + 1 : ℕ)) (m - 2 * (p + 1 : ℕ))) +
      ((-(Complex.I * ((q + p) * (u + p) * (κ - 2 * p + 2))) * cf κ r v p) • Z p +
        (Complex.I * ((k + 2 * p) * ((r - p) * (q + p + 1)) - (m - 2 * p) * ((u + p) * (v - p + 1))) *
          cf κ r v p) • Z (p + 1) +
        (Complex.I * ((r - p) * (v - p) * (σ - m + 2 * p + 2)) * cf κ r v p) • Z (p + 2)) := by
    intro p hp'
    rw [mem_range] at hp'
    by_cases hpv : v < p
    · rw [cf_large (Or.inr hpv)]; simp
    have hpk := mem_pairSite.1 hp
    dsimp only at hpk
    have hps : (x, k + 2 * (p : ℤ)) ∈ pairSite (a 0) (a 1) := mem_pairSite.2 (by dsimp only; omega)
    rw [lM_state hF H hps (by omega) (u := u + p) (v := v - p) (p := r - p) (q := q + p) (σ := σ)
      (by push_cast; rw [hxc, hkc]; ring) (by push_cast; rw [hxc, hkc]; ring)
      (by push_cast; rw [hAc, hmc]; ring) (by push_cast; rw [hAc, hmc]; ring) (by rw [hσ]; push_cast; ring)]
    have z0 : Z p = st F x (k + 2 * p - 2) (m - 2 * p + 2) := by simp only [hZ]; congr 1 <;> ring
    have z1 : Z (p + 1) = st F x (k + 2 * p) (m - 2 * p) := by
      simp only [hZ]; congr 1 <;> push_cast <;> ring
    have z2 : Z (p + 2) = st F x (k + 2 * p + 2) (m - 2 * p - 2) := by
      simp only [hZ]; congr 1 <;> push_cast <;> ring
    have z3 : k + 2 * ((p + 1 : ℕ) : ℤ) = k + 2 * p + 2 := by push_cast; ring
    have z4 : m - 2 * ((p + 1 : ℕ) : ℤ) = m - 2 * p - 2 := by push_cast; ring
    rw [z0, z1, z2, z3, z4, hκ]
    push_cast
    module
  have row1 : ∑ p ∈ range (r + 1), ((X * (σ - u - p) * cf κ r v p) • st F (x + 2) (k + 2 * p) (m - 2 * p) -
        (X * (r - p) * cf κ r v p) • st F (x + 2) (k + 2 * (p + 1 : ℕ)) (m - 2 * (p + 1 : ℕ))) =
      (X * (σ - u)) • tri F σ (x + 2) k m := by
    rw [t1, smul_sum]
    simp only [smul_smul, sub_eq_add_neg _ ((X * (_ - _) * _) • _), ← neg_smul]
    refine sum_two (A := fun p : ℕ => X * (σ - u - p) * cf κ r v p)
      (B := fun p : ℕ => -(X * (r - p) * cf κ r v p)) (C := fun p : ℕ => X * (σ - u) * cf κ r (v + 1) p)
      (fun p : ℕ => st F (x + 2) (k + 2 * p) (m - 2 * p)) ?_ ?_ fun p _ => ?_
    · simp only [cf_large (Or.inl (Nat.lt_succ_self r)), mul_zero]
    · simp only [cf_zero]; push_cast; ring
    · have hp1 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
      have hp2 := sub_ne_zero.2 (h0 p)
      simp only [cf_up h0, cf_succ h0, hσκ]
      push_cast
      field_simp
      ring
  have row2 : ∑ p ∈ range (r + 1), ((X' * ((u + p) * (v - p) * (v - p + σ + 1)) * cf κ r v p) •
          st F (x - 2) (k + 2 * p) (m - 2 * p) + (X' * ((r - p) * ((v - p) * (v - p - 1))) * cf κ r v p) •
          st F (x - 2) (k + 2 * (p + 1 : ℕ)) (m - 2 * (p + 1 : ℕ))) =
      (X' * (u * v * (v + σ + 1))) • tri F σ (x - 2) k m := by
    rw [t2, smul_sum]
    simp only [smul_smul]
    refine sum_two (A := fun p : ℕ => X' * ((u + p) * (v - p) * (v - p + σ + 1)) * cf κ r v p)
      (B := fun p : ℕ => X' * ((r - p) * ((v - p) * (v - p - 1))) * cf κ r v p)
      (C := fun p : ℕ => X' * (u * v * (v + σ + 1)) * cf κ r (v - 1) p)
      (fun p : ℕ => st F (x - 2) (k + 2 * p) (m - 2 * p)) ?_ ?_ fun p _ => ?_
    · simp only [cf_large (Or.inl (Nat.lt_succ_self r)), mul_zero]
    · simp only [cf_zero]; push_cast; ring
    · have hp1 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
      have hp2 := sub_ne_zero.2 (h0 p)
      have hv : (v : ℂ) * cf κ r (v - 1) (p + 1) = (v - (p + 1)) * cf κ r v (p + 1) := by
        rcases v with _ | v
        · rw [cf_large (Or.inr (Nat.succ_pos p))]; simp
        · have := cf_v_succ κ r v (p + 1)
          rw [Nat.add_sub_cancel]; push_cast at this ⊢; linear_combination -this
      rw [show X' * ((u : ℂ) * v * (v + σ + 1)) * cf κ r (v - 1) (p + 1) =
        X' * (u * (v + σ + 1)) * (v * cf κ r (v - 1) (p + 1)) by ring, hv]
      simp only [cf_succ h0, hσκ]
      push_cast
      field_simp
      ring
  have row3 : ∑ p ∈ range (r + 1), ((-(Complex.I * ((q + p) * (u + p) * (κ - 2 * p + 2))) * cf κ r v p) • Z p +
        (Complex.I * ((k + 2 * p) * ((r - p) * (q + p + 1)) - (m - 2 * p) * ((u + p) * (v - p + 1))) *
          cf κ r v p) • Z (p + 1) +
        (Complex.I * ((r - p) * (v - p) * (σ - m + 2 * p + 2)) * cf κ r v p) • Z (p + 2)) =
      (-(Complex.I * (q * u * (κ + 2)))) • tri F σ x (k - 2) (m + 2) +
      (Complex.I * (r * v * ((σ - u) * (κ - r) * (v + σ + 1) * (κ + q + 1)) / (κ * (κ - 1) * (κ + 1)))) •
        tri F σ x (k + 2) (m - 2) := by
    have t4' : (Complex.I * (r * v * ((σ - u) * (κ - r) * (v + σ + 1) * (κ + q + 1)) / (κ * (κ - 1) * (κ + 1)))) •
        tri F σ x (k + 2) (m - 2) = ∑ p ∈ range (r + 1), (Complex.I * ((σ - u) * (κ - r) * (v + σ + 1) *
          (κ + q + 1)) / (κ * (κ - 1) * (κ + 1)) * (r * v * cf (κ - 2) (r - 1) (v - 1) p)) • Z (p + 2) := by
      rcases t4 with h | h
      · rw [mul_one] at h
        rw [h]
        simp only [zero_mul, mul_zero, zero_div, zero_smul, sum_const_zero]
      · rw [h, smul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [smul_smul]; congr 1; ring
    have hs : ∀ p : ℕ, -(Complex.I * (q * u * (κ + 2))) * cf (κ + 2) (r + 1) (v + 1) (p + 1) =
        Complex.I * (q * u * ((r + 1) * (v + 1) * (κ + 1 - p) / ((p + 1) * (κ + 1)))) * cf κ r v p := by
      intro p
      rcases h2 with h2 | h2
      · have hp1 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
        rw [cf_shift_up h0 h1 h2]
        field_simp
      · rw [h2]; ring
    rw [t3, t4', smul_sum]
    simp only [smul_smul]
    refine sum_three (N := r + 1) Z (by simp only [cf_large (Or.inl (Nat.lt_succ_self r)), mul_zero])
      (by simp only [cf_large (Or.inl (show r < r + 1 + 1 by omega)), mul_zero])
      (by simp only [cf_large (Or.inl (Nat.lt_succ_self r)), mul_zero]) ?_ ?_ fun p _ => ?_
    · simp only [cf_zero]; push_cast; ring
    · have e1 := cf_succ h0 r v 0
      have e2 := hs 0
      rw [zero_add] at e1 e2
      have hp2 := sub_ne_zero.2 (h0 0)
      rw [e2, e1, cf_zero, hkc, hmc]
      push_cast at hp2 ⊢
      field_simp
      ring
    · have hp1 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
      have hp1' : (p : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := ℂ) (p + 1)
      have hp2 := sub_ne_zero.2 (h0 p)
      have hp3 := sub_ne_zero.2 (h0 (p + 1))
      rw [show p + 2 = (p + 1) + 1 from rfl, hs (p + 1), cf_shift_down h0]
      simp only [cf_succ h0, hσκ, hkc, hmc]
      push_cast at hp3 ⊢
      field_simp
      ring
  rw [t0, map_sum, smul_sum]
  simp only [map_smul]
  have e : ∀ p : ℕ, (2 : ℂ) • cf κ r v p • op (lM a H) (st F x (k + 2 * p) (m - 2 * p)) =
      cf κ r v p • ((2 : ℂ) • op (lM a H) (st F x (k + 2 * p) (m - 2 * p))) := fun p => smul_comm _ _ _
  simp only [e]
  rw [sum_congr rfl step, sum_add_distrib, sum_add_distrib, row1, row2, row3]
  module

end PForm

end ThreeSpin
