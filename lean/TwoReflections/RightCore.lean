/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the component `n₀` of the solution that starts with the lowest power of `t` at the cap, with its coefficient
(`CAP.md`, Section 3, the number `κ`).
-/
import TwoReflections.RightLead
import TwoReflections.RightPsi

namespace TwoReflections.Right.Lead

open Complex MeasureTheory Set Filter Topology Sph Polynomial

/-- `f = O(t^n)` on `[0, 1]`. -/
def Ord (n : ℕ) (f : ℝ → ℂ) : Prop := ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ K * t ^ n

theorem Ord.mono {n m : ℕ} {f : ℝ → ℂ} (h : Ord n f) (hm : m ≤ n) : Ord m f := by
  obtain ⟨K, hK, h⟩ := h
  exact ⟨K, hK, fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1 ht.2 hm) hK)⟩

theorem Ord.mul {n m : ℕ} {f g : ℝ → ℂ} (hf : Ord n f) (hg : Ord m g) : Ord (n + m) fun t => f t * g t := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨L, hL, h'⟩ := hg
  refine ⟨K * L, by positivity, fun t ht => ?_⟩
  have := ht.1
  rw [norm_mul]
  exact (mul_le_mul (h t ht) (h' t ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Ord.add {n : ℕ} {f g : ℝ → ℂ} (hf : Ord n f) (hg : Ord n g) : Ord n fun t => f t + g t := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨L, hL, h'⟩ := hg
  exact ⟨K + L, by positivity, fun t ht => (norm_add_le _ _).trans ((add_le_add (h t ht) (h' t ht)).trans_eq (by ring))⟩

theorem Ord.zero (n : ℕ) : Ord n fun _ => 0 := ⟨0, le_rfl, fun t ht => by simp⟩

theorem Ord.sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → ℝ → ℂ} (h : ∀ i ∈ s, Ord n (f i)) : Ord n fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ord.zero n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ord_cont {f : ℝ → ℂ} (h : Continuous f) : Ord 0 f := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuousOn (s := Icc (0 : ℝ) 1))
  exact ⟨K, (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one)), fun t ht => by simpa using hK t ht⟩

theorem ord_sinh (n : ℕ) : Ord n fun t => (Real.sinh (t / 2) : ℂ) ^ n := by
  refine ⟨1, zero_le_one, fun t ht => ?_⟩
  have h := (sinh_le (t := t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  rw [norm_pow, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans_eq (by ring)) n

theorem ord_one (S : ℕ) : Ord 1 fun t => (Real.cosh t : ℂ) * (Real.cosh (t / 2) : ℂ) ^ S - 1 := by
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.cosh (t / 2) : ℂ)) ((Real.sinh (t / 2) * (1 / 2) : ℝ) : ℂ) t := fun t =>
    ((hasDerivAt_id t).div_const 2).cosh.ofReal_comp
  have h1 := fun t : ℝ => ((Real.hasDerivAt_cosh t).ofReal_comp.fun_mul ((h2 t).fun_pow S)).sub_const 1
  obtain ⟨K, hK, h⟩ := ord_cont (f := fun t : ℝ => (Real.sinh t : ℂ) * (Real.cosh (t / 2) : ℂ) ^ S + (Real.cosh t : ℂ) *
    (S * (Real.cosh (t / 2) : ℂ) ^ (S - 1) * ((Real.sinh (t / 2) * (1 / 2) : ℝ) : ℂ))) (by fun_prop)
  exact ⟨K, hK, grow 0 h1 (by simp) hK h⟩

theorem exp_combine (S n j l : ℕ) (hn : n ≤ S) (hj : j ≤ n) (hl : l ≤ S - n) (N : ℤ) (z : ℂ) (t τ θ : ℝ) :
    cexp (-(I * ((N - S / 2 : ℝ) : ℂ) * θ)) * (cexp ((τ + θ * I) / 2) ^ (n - j + l) * cexp (-((τ + θ * I) / 2)) ^ (j + (S - n - l))) * (size t τ θ : ℂ) ^ (-z) =
      wt ((N - n + j - l : ℤ) : ℝ) z (fun _ τ _ => cexp (((n - j + l - S / 2 : ℝ) : ℂ) * τ)) t τ θ := by
  rw [wt, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← mul_assoc, ← exp_add]
  congr 2
  rw [Nat.sub_sub]
  push_cast [Nat.cast_sub hj, Nat.cast_sub (show n + l ≤ S by omega)]
  ring

theorem coeff_kerS (S n : ℕ) (t τ θ : ℝ) : (kerS S 0 t τ θ).coeff n = S.choose n * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (S - n + 1),
    (n.choose j * (S - n).choose l * ((Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)) * (Real.sinh (t / 2) : ℂ) ^ (j + l))) *
      (cexp ((τ + θ * I) / 2) ^ (n - j + l) * cexp (-((τ + θ * I) / 2)) ^ (j + (S - n - l))) := by
  set x := cexp ((τ + θ * I) / 2) with hx
  set y := cexp (-((τ + θ * I) / 2)) with hy
  have e1 : cexp (t / 2) = Real.cosh (t / 2) + Real.sinh (t / 2) := by push_cast; exact (Complex.cosh_add_sinh _).symm
  have e2 : cexp (-(t / 2)) = Real.cosh (t / 2) - Real.sinh (t / 2) := by push_cast; exact (Complex.cosh_sub_sinh _).symm
  have h1 : va 1 t τ θ + vb 1 t τ θ = Real.sinh (t / 2) * y + Real.cosh (t / 2) * x := by
    rw [va, vb, ofReal_one, one_mul, ← hx, ← hy, e1, e2]; ring
  have h2 : va 1 t τ θ - vb 1 t τ θ = Real.sinh (t / 2) * x + Real.cosh (t / 2) * y := by
    rw [va, vb, ofReal_one, one_mul, ← hx, ← hy, e1, e2]; ring
  have h3 : kerS S 0 t τ θ = (C (va 1 t τ θ + vb 1 t τ θ) * X + C (va 1 t τ θ - vb 1 t τ θ)) ^ S := by
    rw [kerS, Alg.ker, pow_zero, mul_one, Alg.fA]; congr 1; simp only [C_add, C_sub]; ring
  have h4 : ((C (va 1 t τ θ + vb 1 t τ θ) * X + C (va 1 t τ θ - vb 1 t τ θ)) ^ S).coeff n = S.choose n * ((va 1 t τ θ + vb 1 t τ θ) ^ n * (va 1 t τ θ - vb 1 t τ θ) ^ (S - n)) := by
    rw [add_pow, finsetSum_coeff]
    have : ∀ m ∈ Finset.range (S + 1), ((C (va 1 t τ θ + vb 1 t τ θ) * X) ^ m * C (va 1 t τ θ - vb 1 t τ θ) ^ (S - m) * (S.choose m : ℂ[X])).coeff n =
        if n = m then S.choose m * ((va 1 t τ θ + vb 1 t τ θ) ^ m * (va 1 t τ θ - vb 1 t τ θ) ^ (S - m)) else 0 := fun m _ => by
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp
  rw [h3, h4, h1, h2, add_pow, add_pow, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The component `n` as a finite sum of the integrals `hh`. -/
theorem psi_hh (S n : ℕ) (hn : n ≤ S) (N : ℤ) (p t : ℝ) : psi S 0 (N - S / 2) p t n = Real.cosh t * (S.choose n * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (S - n + 1),
    (n.choose j * (S - n).choose l * ((Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)) * (Real.sinh (t / 2) : ℂ) ^ (j + l))) *
      hh (n - j + l - S / 2) (N - n + j - l) (zz S p) t) := by
  have hb : ∀ j ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (S - n + 1), |(n - j + l - S / 2 : ℝ)| ≤ (zz S p).re - 1 := fun j hj l hl => by
    have h1 : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have h2 : l + n ≤ S := by have := Finset.mem_range.1 hl; omega
    have h1' : (j : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (l + n : ℝ) ≤ S := by exact_mod_cast h2
    have h3 : (n : ℝ) ≤ S := by exact_mod_cast hn
    have h4 : (0 : ℝ) ≤ l := by positivity
    have h5 : (0 : ℝ) ≤ j := by positivity
    have h6 : (zz S p).re = S / 2 + 1 := by simpa using zz_re S 0 p
    rw [h6, abs_le]; constructor <;> linarith
  rw [psi, phi, ip]
  congr 1
  have key : ∀ x : ℝ × ℝ, wt (N - S / 2) (zz (S + 0) p) (fun t τ θ => (kerS S 0 t τ θ).coeff n) t x.1 x.2 = S.choose n * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (S - n + 1),
      (n.choose j * (S - n).choose l * ((Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)) * (Real.sinh (t / 2) : ℂ) ^ (j + l))) *
        wt ((N - n + j - l : ℤ) : ℝ) (zz S p) (fun _ τ _ => cexp (((n - j + l - S / 2 : ℝ) : ℂ) * τ)) t x.1 x.2 := fun x => by
    rw [wt, coeff_kerS, add_zero, mul_left_comm, mul_assoc (S.choose n : ℂ)]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← exp_combine S n j l hn (by have := Finset.mem_range.1 hj; omega) (by have := Finset.mem_range.1 hl; omega)]
    ring
  have hi := fun (j) (hj : j ∈ Finset.range (n + 1)) (l) (hl : l ∈ Finset.range (S - n + 1)) =>
    ((nice_hh (hb j hj l hl) ((N - n + j - l : ℤ) : ℝ)).integrable t).const_mul
      (n.choose j * (S - n).choose l * ((Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)) * (Real.sinh (t / 2) : ℂ) ^ (j + l)))
  rw [sph]
  simp only [key]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [integral_const_mul]; rfl
    · exact fun l hl => hi j hj l hl
  · intro j hj
    refine integrable_finsetSum _ ?_
    exact fun l hl => hi j hj l hl

/-- **The component with the lowest power**: `n₀` is the point of `[0, S]` next to `N = k + S / 2`. -/
theorem psi_lead {S n : ℕ} (hn : n ≤ S) {N : ℤ} (h1 : n < S → N ≤ n) (h2 : 0 < n → n ≤ N) (p : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ‖psi S 0 (N - S / 2) p t n - S.choose n * lead (N - n).natAbs (n - S / 2) (zz S p) * t ^ (N - n).natAbs‖ ≤ K * t ^ ((N - n).natAbs + 1) := by
  set m := (N - n).natAbs with hm
  have h6 : (zz S p).re = S / 2 + 1 := by simpa using zz_re S 0 p
  have hb : ∀ j ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (S - n + 1), |(n - j + l - S / 2 : ℝ)| ≤ (zz S p).re - 1 := fun j hj l hl => by
    have h1 : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have h2 : l + n ≤ S := by have := Finset.mem_range.1 hl; omega
    have h1' : (j : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (l + n : ℝ) ≤ S := by exact_mod_cast h2
    have h3 : (n : ℝ) ≤ S := by exact_mod_cast hn
    have h4 : (0 : ℝ) ≤ l := by positivity
    have h5 : (0 : ℝ) ≤ j := by positivity
    rw [h6, abs_le]; constructor <;> linarith
  let G : ℕ → ℕ → ℝ → ℂ := fun j l t => (n.choose j * (S - n).choose l * ((Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)) * (Real.sinh (t / 2) : ℂ) ^ (j + l))) *
      hh (n - j + l - S / 2) (N - n + j - l) (zz S p) t
  have small : ∀ j ∈ Finset.range (n + 1), ∀ l ∈ Finset.range (S - n + 1), ¬(j = 0 ∧ l = 0) → Ord (m + 1) (G j l) := fun j hj l hl hne => by
    have h3 : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have h4 : l + n ≤ S := by have := Finset.mem_range.1 hl; omega
    have o1 := ((ord_cont (f := fun t => (n.choose j * (S - n).choose l * (Real.cosh (t / 2) : ℂ) ^ (n - j + (S - n - l)))) (by fun_prop)).mul (ord_sinh (j + l))).mul
      (hh_order _ (n - j + l - S / 2) (N - n + j - l) (zz S p) (hb j hj l hl) le_rfl)
    have o2 := o1.mono (m := m + 1) (by omega)
    obtain ⟨K, hK, h⟩ := o2
    exact ⟨K, hK, fun t ht => le_of_eq_of_le (by simp only [G]; congr 1; ring) (h t ht)⟩
  have main : Ord (m + 1) fun t => (Real.cosh t : ℂ) * G 0 0 t - lead m (n - S / 2) (zz S p) * t ^ m := by
    have b0 := hb 0 (by simp) 0 (by simp)
    simp only [Nat.cast_zero, sub_zero, add_zero] at b0
    have o1 : Ord (m + 1) fun t => hh (n - S / 2) (N - n) (zz S p) t - lead m (n - S / 2) (zz S p) * t ^ m := hh_lead m _ _ _ b0 hm.symm
    have o2 := hh_order m (n - S / 2) (N - n) (zz S p) b0 hm.le
    have o3 := (o1.add (((ord_one S).mul (show Ord m _ from o2)).mono (m := m + 1) (by omega)))
    obtain ⟨K, hK, h⟩ := o3
    refine ⟨K, hK, fun t ht => le_of_eq_of_le ?_ (h t ht)⟩
    simp only [G]
    congr 1
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero, pow_zero, mul_one, Nat.cast_zero, sub_zero, show n + (S - n) = S by omega]
    ring
  have rest : Ord (m + 1) fun t => (Real.cosh t : ℂ) * (∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (S - n + 1), G j l t) - lead m (n - S / 2) (zz S p) * t ^ m := by
    have o1 : Ord (m + 1) fun t => ∑ x ∈ ((Finset.range (n + 1)) ×ˢ (Finset.range (S - n + 1))).erase (0, 0), G x.1 x.2 t := Ord.sum fun x hx => by
      rw [Finset.mem_erase, Finset.mem_product] at hx
      exact small _ hx.2.1 _ hx.2.2 fun h => hx.1 (Prod.ext h.1 h.2)
    have o2 := main.add (((ord_cont (f := fun t => (Real.cosh t : ℂ)) (by fun_prop)).mul o1).mono (m := m + 1) (by omega))
    obtain ⟨K, hK, h⟩ := o2
    refine ⟨K, hK, fun t ht => le_of_eq_of_le ?_ (h t ht)⟩
    dsimp only
    rw [← Finset.sum_product' (Finset.range (n + 1)) (Finset.range (S - n + 1)) (fun j l => G j l t), ← Finset.add_sum_erase _ _ (show ((0, 0) : ℕ × ℕ) ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (S - n + 1)) by simp)]
    congr 1; ring
  obtain ⟨K, hK, h⟩ := rest
  refine ⟨S.choose n * K, by positivity, fun t ht => ?_⟩
  rw [psi_hh S n hn, show ∀ a b c d e : ℂ, a * (b * c) - b * d * e = b * (a * c - d * e) from fun a b c d e => by ring, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) (by positivity)

end TwoReflections.Right.Lead
