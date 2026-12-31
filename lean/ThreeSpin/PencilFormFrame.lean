/-
Helpers for `ThreeSpin.PencilForm`: a basis `e x k m` of the three spins (`x = 2ℓ` for the pair of the
first two spins, `k`, `m` twice the weights of the pair and of the third spin) on which the ladder
operators have rational coefficients (`exists_ladder`).
-/
import ThreeSpin.PencilFormSymm
import ThreeSpin.GridSym

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped Kronecker

local notation "op" => toEuclideanLin

set_option linter.unusedSimpArgs false

/-- The scale `√(u! v!)`. -/
noncomputable def Wt (u v : ℕ) : ℝ := √((u.factorial : ℝ) * v.factorial)

lemma Wt_pos (u v : ℕ) : 0 < Wt u v := Real.sqrt_pos.2 (by positivity)

lemma Wt_plus (u v : ℕ) : √(((u : ℝ) + 1) * (v + 1)) * Wt u (v + 1) = (v + 1) * Wt (u + 1) v := by
  rw [Wt, Wt, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ v + 1),
    ← Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

lemma Wt_minus (u v : ℕ) : √(((u : ℝ) + 1) * (v + 1)) * Wt (u + 1) v = (u + 1) * Wt u (v + 1) := by
  have h := Wt_plus v u
  rw [mul_comm ((v : ℝ) + 1)] at h
  have hc : ∀ a b, Wt a b = Wt b a := fun a b => by rw [Wt, Wt, mul_comm]
  rwa [hc v, hc (v + 1)] at h

lemma Wt_up (u v : ℕ) : √(((u : ℝ) + 1) * (v + 1)) * Wt u v = Wt (u + 1) (v + 1) := by
  rw [Wt, Wt, ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

lemma Wt_down (u v : ℕ) : √(((u : ℝ) + 1) * (v + 1)) * Wt (u + 1) (v + 1) = (u + 1) * (v + 1) * Wt u v := by
  rw [← Wt_up, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- The scale in the labels. -/
noncomputable def Wl (x k : ℤ) : ℝ := Wt ((x + k) / 2).toNat ((x - k) / 2).toNat

lemma Wl_eq {x k : ℤ} {u v : ℕ} (h1 : x = u + v) (h2 : k = u - v) : Wl x k = Wt u v := by
  unfold Wl; congr 1 <;> omega

/-- A column of a matrix, extended by zero. -/
noncomputable def ext0 {ι α : Type*} [DecidableEq α] {s : Finset α} (F : Matrix ι s ℂ) (p : α) : ι → ℂ :=
  if h : p ∈ s then fun i => F i ⟨p, h⟩ else 0

lemma ext0_mul {ι α : Type*} [DecidableEq α] {s : Finset α} (F : Matrix ι s ℂ) (N : Matrix s s ℂ)
    (p : s) : (fun i => (F * N) i p) = ∑ q : s, N q p • ext0 F q.1 := by
  ext i
  rw [mul_apply, Finset.sum_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [ext0, dite_eq_left q.2, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma sum_ext0 {ι α : Type*} [DecidableEq α] {s : Finset α} (F : Matrix ι s ℂ) (p : α) (c : ℂ) :
    ∑ q : s, (if q.1 = p then c else 0) • ext0 F q.1 = c • ext0 F p := by
  rw [Finset.sum_coe_sort s fun q => (if q = p then c else 0) • ext0 F q]
  simp only [ite_smul, zero_smul]
  rw [sum_ite_eq' s p]
  split_ifs with h
  · rfl
  · rw [ext0, dite_eq_right h, smul_zero]

section Pair

variable {b c : ℕ} {F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ}

/-- The scaled states of the pair. -/
noncomputable def phi (F : Matrix (Fin (b + 1) × Fin (c + 1)) (pairSite b c) ℂ) (x k : ℤ) :
    Fin (b + 1) × Fin (c + 1) → ℂ := (Wl x k : ℂ) • ext0 F (x, k)

lemma phi_zero {x k : ℤ} (h : (x, k) ∉ pairSite b c) : phi F x k = 0 := by
  rw [phi, ext0, dite_eq_right h, smul_zero]

/-- The horizontal link. -/
noncomputable def xl (b c : ℕ) (x : ℤ) : ℝ := √(pairLinkSq b c ((x : ℝ) / 2))

lemma mulVec_col {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι ι ℂ) (F : Matrix ι κ ℂ) (p : κ) :
    X *ᵥ (fun i => F i p) = fun i => (X * F) i p := rfl

lemma phi_plus (h : jPlus (pairJ b c) * F = F * plusMat b c) {x k : ℤ} (hk : k ≠ -x - 2) :
    jPlus (pairJ b c) *ᵥ phi F x k = (((x : ℂ) - k) / 2) • phi F x (k + 2) := by
  by_cases hp : (x, k) ∈ pairSite b c
  swap
  · rw [phi_zero hp, mulVec_zero]
    by_cases hq : (x, k + 2) ∈ pairSite b c
    · have : (x : ℂ) - k = 0 := by
        rw [mem_pairSite] at hp hq
        dsimp only at hp hq
        have : x = k := by omega
        rw [this, sub_self]
      rw [this]; simp
    · rw [phi_zero hq, smul_zero]
  have e : jPlus (pairJ b c) *ᵥ ext0 F (x, k) = ((lam (x, k + 2) : ℝ) : ℂ) • ext0 F (x, k + 2) := by
    have h0 : ext0 F (x, k) = fun i => F i ⟨(x, k), hp⟩ := dite_eq_left hp
    rw [h0, mulVec_col, h, ext0_mul, ← sum_ext0]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    unfold plusMat
    by_cases hq : q.1 = (x, k + 2)
    · rw [ite_eq_left hq, hq, ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hq, ite_eq_right fun h' => hq (Prod.ext h'.1 h'.2)]
  rw [phi, phi, mulVec_smul, e, smul_smul, smul_smul]
  by_cases hq : (x, k + 2) ∈ pairSite b c
  · congr 1
    rw [mem_pairSite] at hp hq
    dsimp only at hp hq
    obtain ⟨u, v, h1, h2⟩ : ∃ u v : ℕ, x = u + (v + 1 : ℕ) ∧ k = u - (v + 1 : ℕ) :=
      ⟨((x + k) / 2).toNat, ((x - k) / 2 - 1).toNat, by omega, by omega⟩
    rw [Wl_eq h1 h2, Wl_eq (u := u + 1) (v := v) (by push_cast at *; omega) (by push_cast at *; omega)]
    have := Wt_plus u v
    have hl : lam (x, k + 2) = √(((u : ℝ) + 1) * (v + 1)) := by
      rw [lam, h1, h2]; push_cast; congr 1; ring
    rw [← hl] at this
    have h3 := congrArg Complex.ofReal this
    push_cast at h3
    rw [mul_comm, h3, h1, h2]; push_cast; ring
  · rw [ext0, dite_eq_right hq, smul_zero, smul_zero]

lemma phi_minus (h : (jPlus (pairJ b c))ᴴ * F = F * (plusMat b c)ᴴ) {x k : ℤ} (hk : k ≠ x + 2) :
    (jPlus (pairJ b c))ᴴ *ᵥ phi F x k = (((x : ℂ) + k) / 2) • phi F x (k - 2) := by
  by_cases hp : (x, k) ∈ pairSite b c
  swap
  · rw [phi_zero hp, mulVec_zero]
    by_cases hq : (x, k - 2) ∈ pairSite b c
    · have : (x : ℂ) + k = 0 := by
        rw [mem_pairSite] at hp hq
        dsimp only at hp hq
        have : x = -k := by omega
        rw [this]; push_cast; ring
      rw [this]; simp
    · rw [phi_zero hq, smul_zero]
  have e : (jPlus (pairJ b c))ᴴ *ᵥ ext0 F (x, k) = ((lam (x, k) : ℝ) : ℂ) • ext0 F (x, k - 2) := by
    have h0 : ext0 F (x, k) = fun i => F i ⟨(x, k), hp⟩ := dite_eq_left hp
    rw [h0, mulVec_col, h, ext0_mul, ← sum_ext0]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    rw [conjTranspose_apply]
    unfold plusMat
    by_cases hq : q.1 = (x, k - 2)
    · rw [ite_eq_left hq, hq, ite_eq_left ⟨rfl, by dsimp only; omega⟩]
      exact Complex.conj_ofReal _
    · rw [ite_eq_right hq, ite_eq_right fun h' => hq (Prod.ext h'.1.symm (by
        have := h'.2; dsimp only at this ⊢; omega)), star_zero]
  rw [phi, phi, mulVec_smul, e, smul_smul, smul_smul]
  by_cases hq : (x, k - 2) ∈ pairSite b c
  · congr 1
    rw [mem_pairSite] at hp hq
    dsimp only at hp hq
    obtain ⟨u, v, h1, h2⟩ : ∃ u v : ℕ, x = (u + 1 : ℕ) + v ∧ k = (u + 1 : ℕ) - v :=
      ⟨((x + k) / 2 - 1).toNat, ((x - k) / 2).toNat, by omega, by omega⟩
    rw [Wl_eq h1 h2, Wl_eq (u := u) (v := v + 1) (by push_cast at *; omega) (by push_cast at *; omega)]
    have := Wt_minus u v
    have hl : lam (x, k) = √(((u : ℝ) + 1) * (v + 1)) := by
      rw [lam, h1, h2]; push_cast; congr 1; ring
    rw [← hl] at this
    have h3 := congrArg Complex.ofReal this
    push_cast at h3
    rw [mul_comm, h3, h1, h2]; push_cast; ring
  · rw [ext0, dite_eq_right hq, smul_zero, smul_zero]

lemma phi_z (h : pairJ b c 2 * F = F * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2)) (x k : ℤ) :
    pairJ b c 2 *ᵥ phi F x k = ((k : ℂ) / 2) • phi F x k := by
  by_cases hp : (x, k) ∈ pairSite b c
  swap
  · rw [phi_zero hp, mulVec_zero, smul_zero]
  have h0 : ext0 F (x, k) = fun i => F i ⟨(x, k), hp⟩ := dite_eq_left hp
  rw [phi, mulVec_smul, h0, mulVec_col, h]
  ext i
  simp only [mul_diagonal, Pi.smul_apply, smul_eq_mul]
  ring

lemma phi_cross (h : ((2 : ℂ) • cross (jB b c) (jC b c) 2) * F = F * of (fun p q : pairSite b c =>
        ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ))) {x k : ℤ} (hp : (x, k) ∈ pairSite b c) :
    ((2 : ℂ) • cross (jB b c) (jC b c) 2) *ᵥ phi F x k = (xl b c (x + 2) : ℂ) • phi F (x + 2) k +
      ((xl b c x : ℂ) * (((x : ℂ) + k) / 2 * (((x : ℂ) - k) / 2))) • phi F (x - 2) k := by
  have h0 : ext0 F (x, k) = fun i => F i ⟨(x, k), hp⟩ := dite_eq_left hp
  have e : ((2 : ℂ) • cross (jB b c) (jC b c) 2) *ᵥ ext0 F (x, k) =
      ((rayX b c (x + 2, k) : ℝ) : ℂ) • ext0 F (x + 2, k) +
        ((rayX b c (x, k) : ℝ) : ℂ) • ext0 F (x - 2, k) := by
    rw [h0, mulVec_col, h, ext0_mul, ← sum_ext0, ← sum_ext0, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← add_smul, of_apply]
    congr 1
    unfold linkKernel
    dsimp only
    by_cases h1 : q.1 = (x + 2, k)
    · have h2 : q.1 ≠ (x - 2, k) := by rw [h1]; intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      rw [ite_eq_left h1, ite_eq_right h2, h1, ite_eq_right (by dsimp only; omega),
        ite_eq_left ⟨rfl, rfl⟩, add_zero]
    by_cases h2 : q.1 = (x - 2, k)
    · rw [ite_eq_left h2, ite_eq_right h1, h2, ite_eq_left ⟨by dsimp only; omega, rfl⟩, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right, ite_eq_right]
      · split_ifs <;> simp
      · exact fun h' => h1 (Prod.ext h'.1 h'.2)
      · exact fun h' => h2 (Prod.ext (by have := h'.1; dsimp only at this ⊢; omega) h'.2.symm)
  rw [phi, phi, phi, mulVec_smul, e, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hp' := mem_pairSite.1 hp
  dsimp only at hp'
  congr 1
  · by_cases hq : (x + 2, k) ∈ pairSite b c
    · congr 1
      obtain ⟨u, v, h1, h2⟩ : ∃ u v : ℕ, x = u + v ∧ k = u - v :=
        ⟨((x + k) / 2).toNat, ((x - k) / 2).toNat, by omega, by omega⟩
      rw [Wl_eq h1 h2, Wl_eq (u := u + 1) (v := v + 1) (by push_cast; omega) (by push_cast; omega),
        ← Wt_up, rayX, xl]
      have hl : √((((x + 2 : ℤ) : ℝ) / 2) ^ 2 - ((k : ℝ) / 2) ^ 2) = √(((u : ℝ) + 1) * (v + 1)) := by
        rw [h1, h2]; push_cast; congr 1; ring
      dsimp only
      rw [hl]; push_cast; ring
    · rw [ext0, dite_eq_right hq, smul_zero, smul_zero]
  · by_cases hq : (x - 2, k) ∈ pairSite b c
    · congr 1
      rw [mem_pairSite] at hq
      dsimp only at hq
      obtain ⟨u, v, h1, h2⟩ : ∃ u v : ℕ, x = (u + 1 : ℕ) + (v + 1 : ℕ) ∧ k = (u + 1 : ℕ) - (v + 1 : ℕ) :=
        ⟨((x + k) / 2 - 1).toNat, ((x - k) / 2 - 1).toNat, by omega, by omega⟩
      have hw := Wt_down u v
      have hl : √(((x : ℝ) / 2) ^ 2 - ((k : ℝ) / 2) ^ 2) = √(((u : ℝ) + 1) * (v + 1)) := by
        rw [h1, h2]; push_cast; congr 1; ring
      rw [Wl_eq h1 h2, Wl_eq (u := u) (v := v) (by push_cast at *; omega) (by push_cast at *; omega), rayX, xl]
      dsimp only
      rw [hl]
      have h3 := congrArg Complex.ofReal hw
      push_cast at h3
      have e1 : ((x : ℂ) + k) / 2 = u + 1 := by rw [h1, h2]; push_cast; ring
      have e2 : ((x : ℂ) - k) / 2 = v + 1 := by rw [h1, h2]; push_cast; ring
      rw [e1, e2]; push_cast
      linear_combination ((√(pairLinkSq b c ((x : ℝ) / 2)) : ℝ) : ℂ) * h3
    · rw [ext0, dite_eq_right hq, smul_zero, smul_zero]

end Pair

section Single

variable {n : ℕ}

/-- The scaled states of a spin. -/
noncomputable def eta (n : ℕ) (m : ℤ) : Fin (n + 1) → ℂ :=
  fun i => if m = n - 2 * (i : ℕ) then (Wl n m : ℂ) else 0

lemma eta_zero {m : ℤ} (h : ¬(-(n : ℤ) ≤ m ∧ m ≤ n ∧ (m - n) % 2 = 0)) : eta n m = 0 := by
  ext i; rw [eta, ite_eq_right (by have := i.2; omega)]; rfl

lemma eta_z (m : ℤ) : spinMat n 2 *ᵥ eta n m = ((m : ℂ) / 2) • eta n m := by
  ext i
  rw [spinMat_two, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, eta]
  split_ifs with h
  · rw [spinWeight, h]; push_cast; ring
  · simp

lemma eta_plus {m : ℤ} (hm : m ≠ -n - 2) : spinPlus n *ᵥ eta n m = (((n : ℂ) - m) / 2) • eta n (m + 2) := by
  ext i
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [spinPlus, eta, ite_mul, zero_mul]
  by_cases h : m + 2 = n - 2 * (i : ℕ)
  swap
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : (i : ℕ) + 1 = j
    · rw [ite_eq_left hj, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right hj]
  rw [ite_eq_left h]
  have hi : (i : ℕ) + 1 < n + 1 := by omega
  rw [sum_eq_single ⟨(i : ℕ) + 1, hi⟩ (fun j _ hj => by
    rw [ite_eq_right fun h' => hj (Fin.ext h'.symm)]) (by simp)]
  rw [ite_eq_left rfl, ite_eq_left (by push_cast; omega)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, n = u + (i + 1) := ⟨n - (i + 1), by omega⟩
  rw [Wl_eq (u := u) (v := i + 1) (by omega) (by push_cast; omega),
    Wl_eq (u := u + 1) (v := i) (by push_cast; omega) (by push_cast; omega)]
  have hw := Wt_plus u i
  have hu' : (n : ℝ) = u + ((i : ℕ) + 1) := by exact_mod_cast hu
  have hl : √((((i : ℕ) + 1 : ℕ) : ℝ) * ((n : ℝ) + 1 - ((i : ℕ) + 1 : ℕ))) =
      √(((u : ℝ) + 1) * ((i : ℕ) + 1)) := by
    congr 1; push_cast; linear_combination ((i : ℕ) + 1 : ℝ) * hu'
  dsimp only
  rw [hl]
  have h3 := congrArg Complex.ofReal hw
  have h4 : ((n : ℂ) - m) / 2 = (i : ℕ) + 1 := by
    have : m = n - 2 * (i : ℕ) - 2 := by omega
    rw [this]; push_cast; ring
  rw [h4]
  push_cast at h3 ⊢
  exact h3

lemma eta_minus {m : ℤ} (hm : m ≠ n + 2) :
    (spinPlus n)ᴴ *ᵥ eta n m = (((n : ℂ) + m) / 2) • eta n (m - 2) := by
  ext i
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp only [conjTranspose_apply, spinPlus, eta]
  by_cases h : m - 2 = n - 2 * (i : ℕ)
  swap
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) + 1 = i
    · rw [ite_eq_right (c := m = _) (by omega), mul_zero]
    · rw [ite_eq_right hj, star_zero, zero_mul]
  rw [ite_eq_left h]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (i : ℕ) = j + 1 := ⟨i - 1, by omega⟩
  have hi := i.2
  rw [sum_eq_single ⟨j, by omega⟩ (fun j' _ hj' => by
    rw [ite_eq_right fun h' => hj' (Fin.ext (by dsimp only; omega)), star_zero, zero_mul]) (by simp)]
  rw [ite_eq_left hj.symm, ite_eq_left (by dsimp only; omega)]
  obtain ⟨u, hu⟩ : ∃ u : ℕ, n = u + (j + 1) := ⟨n - (j + 1), by omega⟩
  rw [Wl_eq (u := u + 1) (v := j) (by push_cast; omega) (by push_cast; omega),
    Wl_eq (u := u) (v := j + 1) (by push_cast; omega) (by push_cast; omega)]
  have hw := Wt_minus u j
  have hu' : (n : ℝ) = u + ((j : ℕ) + 1) := by exact_mod_cast hu
  have hl : √(((i : ℕ) : ℝ) * ((n : ℝ) + 1 - (i : ℕ))) = √(((u : ℝ) + 1) * (j + 1)) := by
    rw [hj]; congr 1; push_cast; linear_combination ((j : ℕ) + 1 : ℝ) * hu'
  rw [hl, Complex.star_def, Complex.conj_ofReal]
  have h3 := congrArg Complex.ofReal hw
  have h4 : ((n : ℂ) + m) / 2 = u + 1 := by
    have h5 : (n : ℤ) + m = 2 * u + 2 := by omega
    have : (n : ℂ) + m = 2 * u + 2 := by exact_mod_cast h5
    rw [this]; ring
  rw [h4]
  push_cast at h3 ⊢
  exact h3

end Single

end PForm

end ThreeSpin
