/-
Helper for Proposition 5.1 of "The Three-Spin Limit of the Five-Valent Volume Operator" (`m = 2`), the
end of the proof.

* `form_sum`: the second part of the pairing in the physical coordinates;
* `form_le`: its bound by the energies and the difference form;
* `free_bound`: the resonant part of least norm is at most `κ π/√12 + S` times the image;
* `ray_two_sq`: `25/16 < μ²`.
-/
import ThreeSpin.InverseTwo

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

section End

variable {a b : ℕ} {M : ℤ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {c : ℝ}

lemma vec_back (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (f : Fin (a + 1) → ℝ) (j : Fin (a + 1)) : ∑ l, (∑ i, f i * χ l i) * χ l j = f j := by
  have h : ∀ i j, ∑ l, χ l i * χ l j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hχ.right i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc _ = ∑ i, f i * ∑ l, χ l i * χ l j := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    _ = _ := by simp [h]

/-- The two horizontal vectors. -/
noncomputable def hz1 (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ) (i : Fin (b + 1)) : ℝ :=
  ∑ k : Fin (b + 1), ξ k i

/-- The horizontal vector of the nodes. -/
noncomputable def hzx (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ) (i : Fin (b + 1)) : ℝ :=
  ∑ k : Fin (b + 1), ξ k i * nd b k

theorem form_sum (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (f : Fin (a + 1) → ℝ) (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    ∑ l, (∑ j, f j * χ l j) * ∑ k : Fin (b + 1), (nd b k - nd a l) * invHat ξ χ r k l =
      ∑ i, ∑ j, r i j * (hzx ξ i * f j - hz1 ξ i * (jacobi (a + 1) (spinLink a) *ᵥ f) j) := by
  set F : Fin (a + 1) → ℝ := fun l => ∑ j, f j * χ l j with hF
  have e1 : ∀ i j, r i j * (hzx ξ i * f j - hz1 ξ i * (jacobi (a + 1) (spinLink a) *ᵥ f) j) =
      ∑ l, ∑ k : Fin (b + 1), F l * ((nd b k - nd a l) * (ξ k i * r i j * χ l j)) := fun i j => by
    have h1 := vec_back hχ f j
    have h2 := vec_back hχ (jacobi (a + 1) (spinLink a) *ᵥ f) j
    simp_rw [chain_hat hχ f] at h2
    rw [← h1, ← h2]
    unfold hzx hz1
    rw [sum_mul_sum, sum_mul_sum, sum_comm, sum_comm (s := (univ : Finset (Fin (b + 1)))),
      ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ => by simp only [hF]; ring
  simp_rw [e1, hat_apply, mul_sum]
  calc _ = ∑ l, ∑ i, ∑ k : Fin (b + 1), ∑ j, F l * ((nd b k - nd a l) * (ξ k i * r i j * χ l j)) :=
        sum_congr rfl fun l _ => sum_comm
    _ = ∑ i, ∑ l, ∑ k : Fin (b + 1), ∑ j, F l * ((nd b k - nd a l) * (ξ k i * r i j * χ l j)) :=
        sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k : Fin (b + 1), F l * ((nd b k - nd a l) * (ξ k i * r i j * χ l j)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

lemma ext_colour (hM : (a + M) % 2 = 0) {f : Fin (a + 1) → ℝ}
    (hf : ∀ j : Fin (a + 1), ¬(odd' 2 a M 0 j ∧ ¬Src 2 a M 0 j) → f j = 0) (g : ℤ)
    (hg : Tf f ((a + M) / 2) g ≠ 0) : g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3) := by
  by_cases h : ∃ j : Fin (a + 1), g = j - (a + M) / 2
  · obtain ⟨j, rfl⟩ := h
    rw [Tf_at] at hg
    have h1 : odd' 2 a M 0 j ∧ ¬Src 2 a M 0 j := by
      by_contra h'; exact hg (by rw [hf j h', abs_zero])
    unfold odd' Src rL idxG at h1
    push_cast at h1
    omega
  · push Not at h; exact absurd (Tf_out h) hg

theorem form_le (hM : (a + M) % 2 = 0) {f : Fin (a + 1) → ℝ}
    (hf : ∀ j : Fin (a + 1), ¬(odd' 2 a M 0 j ∧ ¬Src 2 a M 0 j) → f j = 0) {α : ℝ}
    (hα : (a : ℝ) + 1 ≤ α) {K : ℕ} (hK : b + 3 ≤ K)
    {r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (hr : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ¬Tgt 2 a M i j → r i j = 0) :
    (∑ i, ∑ j, r i j * (hzx ξ i * f j - hz1 ξ i * (jacobi (a + 1) (spinLink a) *ᵥ f) j)) ^ 2 ≤
      sqn r * (Df f ((a + M) / 2) K / 4 * (∑ i : Fin (b + 1), cas 2 i * hzx ξ i ^ 2 +
        α ^ 2 * ∑ i : Fin (b + 1), cas 2 i * hz1 ξ i ^ 2)) := by
  classical
  set g₀ : ℤ := (a + M) / 2 with hg₀
  set Yf := jacobi (a + 1) (spinLink a) *ᵥ f with hYf
  have hc := ext_colour hM hf
  have hD := Df_nonneg f g₀ K
  have hz : ∀ j, f j * Yf j = 0 := fun j => by
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have c1 := hc (j - g₀) (by rw [Tf_at]; exact abs_ne_zero.2 h1)
    have h3 := chain_entry (f := f) (g₀ := g₀) hα j
    rcases eq_or_ne (Tf f g₀ (j - g₀ - 1)) 0 with e1 | e1
    · rcases eq_or_ne (Tf f g₀ (j - g₀ + 1)) 0 with e2 | e2
      · rw [e1, e2, add_zero, mul_zero] at h3
        exact h2 (abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _)))
      · have := hc _ e2; omega
    · have := hc _ e1; omega
  have e1 : ∑ i, ∑ j, r i j * (hzx ξ i * f j - hz1 ξ i * Yf j) = ∑ i : Fin (b + 1),
      ∑ j : Fin (a + 1), r i j *
        (if Tgt 2 a M i j then hzx ξ i * f j - hz1 ξ i * Yf j else 0) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [hr i j h]; ring
  rw [e1]
  refine (cs_prod _ _).trans (mul_le_mul_of_nonneg_left ?_ (sqn_nonneg r))
  have row : ∀ i : Fin (b + 1), ∑ j : Fin (a + 1),
      (if Tgt 2 a M i j then hzx ξ i * f j - hz1 ξ i * Yf j else 0) ^ 2 ≤
      Df f g₀ K / 4 * (cas 2 i * hzx ξ i ^ 2 + α ^ 2 * (cas 2 i * hz1 ξ i ^ 2)) := fun i => by
    have hi := i.2
    have m1 := mid_le hc (K := K) (n := 2 + i) (by omega)
    have m2 := mid_chain_le hα hc (K := K) (n := 2 + i) (by omega)
    set A := ∑ j : Fin (a + 1), (if -((2 + i : ℕ) : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ (2 + i : ℕ) then
      f j ^ 2 else 0)
    set B := ∑ j : Fin (a + 1), (if -((2 + i : ℕ) : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ (2 + i : ℕ) then
      Yf j ^ 2 else 0)
    have h1 : ∑ j : Fin (a + 1),
        (if Tgt 2 a M i j then hzx ξ i * f j - hz1 ξ i * Yf j else 0) ^ 2 ≤
        hzx ξ i ^ 2 * A + hz1 ξ i ^ 2 * B := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases h : Tgt 2 a M i j
      · have h' : -((2 + i : ℕ) : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ (2 + i : ℕ) := by
          unfold Tgt rL idxG at h; push_cast at h ⊢; omega
        rw [ite_eq_left h, ite_eq_left h', ite_eq_left h']
        refine le_of_eq ?_
        linear_combination (-2 * hzx ξ i * hz1 ξ i) * hz j
      · rw [ite_eq_right h, zero_pow two_ne_zero]
        split_ifs <;> positivity
    have hcas : cas 2 i = ((2 + i : ℕ) : ℝ) * ((2 + i : ℕ) + 1) := by unfold cas; push_cast; ring
    have hle : ((2 + i : ℕ) : ℝ) * ((2 + i : ℕ) - 1) ≤ cas 2 i := by
      rw [hcas]; gcongr; linarith
    calc _ ≤ hzx ξ i ^ 2 * A + hz1 ξ i ^ 2 * B := h1
      _ ≤ hzx ξ i ^ 2 * (cas 2 i / 4 * Df f g₀ K) +
          hz1 ξ i ^ 2 * (α ^ 2 * (cas 2 i / 4 * Df f g₀ K)) := by
          gcongr
          · refine m1.trans ?_; gcongr
          · rw [hcas]; exact m2
      _ = _ := by ring
  refine (sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum]

/-- **The free data**: the resonant part of least norm. -/
theorem free_bound (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) (hM : (a + M) % 2 = 0)
    (hξ : EigBasis (stark (b + 1) (2 : ℕ)) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k))
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ) {κ S : ℝ} (hκ : 0 ≤ κ)
    (hS : 0 ≤ S) (hκ1 : ∀ v : ℝ, |v| ≤ b - 2 → qq b v ^ 2 ≤ κ ^ 2 * wR b 2 v)
    (hS1 : (b ^ 2 * eBd b + b * (b ^ 2 + 6 * b + 13)) + ((b : ℝ) - 1) ^ 2 * eBd b ≤
      S ^ 2 * (31 * b * ((b : ℝ) - 1) ^ 2))
    {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (hψ : OnSrc 2 M ψ) :
    ∃ h : Fin (a + 1) → ℝ, (∀ j : Fin (a + 1), odd' 2 a M 0 j → ¬Src 2 a M 0 j →
        raySolve hab ξ χ (rayZ' b 2 a ψ) h 0 j = 0) ∧
      ∑ l, h l ^ 2 ≤ (κ * cp + S) ^ 2 * sqn (rayZ' b 2 a ψ) := by
  have hb2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨h, ⟨f, f1, f2⟩, hz, hH⟩ := min_data hab hpar hξ hχ hψ (extV hab 2 M ξ χ)
    (row_mem_extV hab)
  refine ⟨h, hz, ?_⟩
  set r := rayZ' b 2 a ψ with hr
  have hp := pair_off hab hpar hξ hχ hψ (h := h)
    (e := Matrix.of fun i j => if i = 0 then f j else 0) (fun i j hs => by
      rw [of_apply]
      split_ifs with hi
      · subst hi; exact f1 j fun h' => h'.2 hs
      · rfl) (fun l => by
      rw [sum_eq_single 0 (fun i _ hi => sum_eq_zero fun j _ => by
        rw [of_apply, ite_eq_right hi, zero_mul]) (fun h => absurd (mem_univ _) h), f2, mul_sum]
      exact sum_congr rfl fun j _ => by rw [of_apply, ite_eq_left rfl]; ring)
  rw [← hH, sum_eq_single 0 (fun i _ hi => sum_eq_zero fun j _ => by
    rw [of_apply, ite_eq_right hi, mul_zero]) (fun h => absurd (mem_univ _) h)] at hp
  simp only [of_apply, ite_true] at hp
  have hrz : ∀ l, invHat ξ χ r (matchIx hab l) l = 0 := fun l => by
    have h1 : invHat ξ χ r (matchIx hab l) l =
        (nd b (matchIx hab l) + nd a l) * invHat ξ χ ψ (matchIx hab l) l := hat_sumOp hξ hχ ψ _ l
    rw [h1, nd_matchIx hab hpar]; ring
  rw [pair_split hab hpar hc h0 f r hrz, form_sum hχ f r] at hp
  set F : Fin (a + 1) → ℝ := fun l => ∑ j, f j * χ l j with hF
  set H := ∑ l, h l ^ 2 with hHdef
  set R := sqn r with hR
  have hR0 : 0 ≤ R := sqn_nonneg r
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  have hy : ∀ l : Fin (a + 1), |nd a l| ≤ b - 2 := fun l => (nd_abs_le l.2).trans (by linarith)
  have hHF : H = ∑ l : Fin (a + 1), c * wR b 2 (nd a l) * F l ^ 2 := sum_congr rfl fun l _ => by
    rw [f2, mul_pow, (h0 _).2, nd_matchIx hab hpar, wR_neg]
  -- the first part
  set G : Fin (a + 1) → ℝ := fun l => ∑ k ∈ univ.erase (matchIx hab l),
    √c * (qq b (nd a l) - (qq b (nd b k) - √(wR b 2 (nd b k)))) / (nd b k + nd a l) *
      invHat ξ χ r k l with hG
  set P1 := ∑ l, F l * G l with hP1
  have hq : ∀ l : Fin (a + 1), 0 < qq b (nd a l) := fun l => by have := qq_ge (hy l); linarith
  have hGl : ∀ l, G l ^ 2 ≤ c * qq b (nd a l) ^ 2 * (cp ^ 2 * ∑ k, invHat ξ χ r k l ^ 2) := fun l => by
    set q := qq b (nd a l) with hqd
    have hql : 10 * (b : ℝ) + 6 ≤ q := qq_ge (hy l)
    have hw : ∀ k : Fin (b + 1), (qq b (nd a l) - (qq b (nd b k) - √(wR b 2 (nd b k)))) ^ 2 ≤
        q ^ 2 := fun k => by
      have hx := nd_abs_le (b := b) k.2
      have hx2 : nd b k ^ 2 ≤ (b : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hQ : 2 * (b : ℝ) + 6 ≤ qq b (nd b k) := by unfold qq; linarith
      have hW : wR b 2 (nd b k) = qq b (nd b k) ^ 2 - (2 * b + 6) ^ 2 := wR_two b _
      have h1 : √(wR b 2 (nd b k)) ≤ qq b (nd b k) :=
        Real.sqrt_le_iff.2 ⟨by linarith, by rw [hW]; nlinarith⟩
      have h2 : qq b (nd b k) - (2 * b + 6) ≤ √(wR b 2 (nd b k)) :=
        Real.le_sqrt_of_sq_le (by rw [hW]; nlinarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase (matchIx hab l)) (fun k : Fin (b + 1) =>
      √c * (qq b (nd a l) - (qq b (nd b k) - √(wR b 2 (nd b k)))) / (nd b k + nd a l))
      (fun k => invHat ξ χ r k l)
    refine hcs.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
      sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [cp_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_sq_le (matchIx hab l)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [nd_matchIx hab hpar, sub_neg_eq_add, div_pow, mul_pow, Real.sq_sqrt hc.le, mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw k) hc.le) (sq_nonneg _)
  have hP1b : P1 ^ 2 ≤ (κ * cp) ^ 2 * (H * R) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (a + 1)))
      (fun l => F l * (√c * qq b (nd a l))) (fun l => G l / (√c * qq b (nd a l)))
    have hsc := Real.sqrt_pos.2 hc
    have e1 : ∑ l, F l * (√c * qq b (nd a l)) * (G l / (√c * qq b (nd a l))) = P1 :=
      sum_congr rfl fun l _ => by have := (hq l).ne'; field_simp
    have e2 : ∑ l, (F l * (√c * qq b (nd a l))) ^ 2 ≤ κ ^ 2 * H := by
      rw [hHF, mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]
      have := mul_le_mul_of_nonneg_left (hκ1 _ (hy l)) (mul_nonneg hc.le (sq_nonneg (F l)))
      linarith
    have e3 : ∑ l, (G l / (√c * qq b (nd a l))) ^ 2 ≤ cp ^ 2 * R := by
      have : R = ∑ l, ∑ k, invHat ξ χ r k l ^ 2 := by
        rw [hR, ← sqn_hat hξ hχ r]; unfold sqn; exact sum_comm
      rw [this, mul_sum]
      refine sum_le_sum fun l _ => ?_
      have := hq l
      rw [div_pow, mul_pow, Real.sq_sqrt hc.le, div_le_iff₀ (by positivity)]
      have := hGl l
      linarith
    rw [e1] at hcs
    refine hcs.trans ((mul_le_mul e2 e3 (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans (le_of_eq (by ring)))
  -- the second part
  set P2 := ∑ i, ∑ j, r i j * (hzx ξ i * f j - hz1 ξ i * (jacobi (a + 1) (spinLink a) *ᵥ f) j)
  set g₀ : ℤ := (a + M) / 2 with hg₀
  set K : ℕ := a + b + 10 + g₀.natAbs with hK
  set D := Df f g₀ K with hD
  have hD0 : 0 ≤ D := Df_nonneg _ _ _
  set α : ℝ := (b : ℝ) - 1 with hα
  have hα0 : 0 < α := by linarith
  have k1 := form_le (ξ := ξ) (b := b) hM f1 (α := α) (by linarith) (K := K) (by omega) (r := r)
    fun i j ht => rayZ'_eq_zero_of_src hM hψ i j ht
  have k2 := chain_le (f := f) (g₀ := g₀) (α := α) (by linarith) (K := K) fun j => by
    have := j.2; rw [mem_Icc]; omega
  have k3 : 31 * b * (α ^ 2 / 4 * D) * c ≤ H := by
    have e1 : α ^ 2 * ∑ j, f j ^ 2 - ∑ j, (jacobi (a + 1) (spinLink a) *ᵥ f) j ^ 2 =
        ∑ l : Fin (a + 1), (α ^ 2 - nd a l ^ 2) * F l ^ 2 := by
      rw [← vec_parseval hχ f, ← vec_parseval hχ (jacobi (a + 1) (spinLink a) *ᵥ f), mul_sum,
        ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by rw [chain_hat hχ f]; ring
    rw [e1] at k2
    have hb0 : (0 : ℝ) ≤ 31 * b := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 hb0) hc.le).trans ?_
    rw [hHF, mul_sum, sum_mul]
    refine sum_le_sum fun l _ => ?_
    have hyl : nd a l ^ 2 ≤ ((b : ℝ) - 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy l) 2
    have hW : 31 * (b : ℝ) * (α ^ 2 - nd a l ^ 2) ≤ wR b 2 (nd a l) := by
      set Z := α ^ 2 - nd a l ^ 2 with hZ
      have e2 : wR b 2 (nd a l) = (Z + (6 * b + 3)) * (Z + (10 * b + 15)) := by
        rw [wR_two, hZ, hα]; unfold qq; ring
      rw [e2]
      nlinarith [sq_nonneg (2 * Z - (15 * b - 18))]
    have := mul_le_mul_of_nonneg_right hW (mul_nonneg hc.le (sq_nonneg (F l)))
    linarith
  have hP2b : (√c * P2) ^ 2 ≤ S ^ 2 * (H * R) := by
    have hE1 : ∑ i : Fin (b + 1), cas 2 i * hz1 ξ i ^ 2 ≤ eBd b := energy_one hξ hc h0
    have hEx : ∑ i : Fin (b + 1), cas 2 i * hzx ξ i ^ 2 ≤
        b ^ 2 * eBd b + b * (b ^ 2 + 6 * b + 13) := energy_node hξ hc h0
    rw [mul_pow, Real.sq_sqrt hc.le]
    calc c * P2 ^ 2 ≤ c * (R * (D / 4 * (∑ i : Fin (b + 1), cas 2 i * hzx ξ i ^ 2 +
          α ^ 2 * ∑ i : Fin (b + 1), cas 2 i * hz1 ξ i ^ 2))) := by gcongr
      _ ≤ c * (R * (D / 4 * (S ^ 2 * (31 * b * α ^ 2)))) := by
          gcongr
          refine le_trans ?_ hS1
          gcongr
      _ = S ^ 2 * R * (31 * b * (α ^ 2 / 4 * D) * c) := by ring
      _ ≤ S ^ 2 * R * H := by gcongr
      _ = _ := by ring
  have hcp := cp_pos
  set u := √(H * R) with hu
  have hu2 : u ^ 2 = H * R := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have q1 : |P1| ≤ κ * cp * u := abs_le_of_sq_le_sq (by rw [mul_pow, hu2]; exact hP1b)
    (by positivity)
  have q2 : |√c * P2| ≤ S * u := abs_le_of_sq_le_sq (by rw [mul_pow S u, hu2]; exact hP2b)
    (by positivity)
  have q3 : H ≤ (κ * cp + S) * u := by
    have h1 := neg_abs_le P1
    have h2 := le_abs_self (√c * P2)
    have h3 : H = -(P1 - √c * P2) := hp
    linarith
  rcases hH0.eq_or_lt with h' | h'
  · rw [← h']; positivity
  · refine le_of_mul_le_mul_left ?_ h'
    calc H * H ≤ ((κ * cp + S) * u) * ((κ * cp + S) * u) := by gcongr
      _ = (κ * cp + S) ^ 2 * u ^ 2 := by ring
      _ = _ := by rw [hu2]; ring

lemma sizeP_two : sizeP 2 = 16 / (3 * Real.pi) := by
  have h1 := sizeP_mul_sizeS_succ 1
  have h2 := sizeP_mul_sizeS (l := 2) (by norm_num)
  rw [sizeP_one] at h1
  have hpi := Real.pi_pos
  have h3 : sizeS (1 + 1) = 3 * Real.pi / 4 := by
    field_simp at h1 ⊢; push_cast at h1; linarith
  rw [show (2 : ℕ) = 1 + 1 from rfl, h3] at h2
  field_simp at h2 ⊢; push_cast at h2; linarith

/-- **Proposition 5.1.** -/
theorem ray_two_sq (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * 2) a M)) μ) (hμ0 : μ ≠ 0) :
    25 / 16 < μ ^ 2 := by
  have hpi := pi_sq_lt
  have hM := ray_parity hμ
  have hl2 := Real.log_two_lt_d9
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hH := hSum_le_log b
  rcases Nat.lt_or_ge b 57 with hb | hb
  · have hb' : (b : ℝ) ≤ 56 := by exact_mod_cast (by omega : b ≤ 56)
    have h3 := Real.log_le_log (by linarith) (hb'.trans (by norm_num : (56 : ℝ) ≤ 64))
    have := ray_row hab hpar (R := 2.945) (fun y hy =>
      (rayR_two_le hab hpar ha hy).trans (by linarith)) hμ hμ0
    push_cast at this
    linarith
  have hb' : (57 : ℝ) ≤ b := by exact_mod_cast hb
  -- `b = 56 s⁸`
  set s : ℝ := (b / 56) ^ (1 / 8 : ℝ) with hs
  have hs8 : s ^ 8 = b / 56 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hs0 : 0 < s := by linarith
  have hlog : hSum b ≤ 5.04 * s ^ 2 := by
    have e : (b : ℝ) = 64 * (7 / 8) * s ^ 8 := by rw [hs8]; ring
    have h1 := Real.log_le_sub_one_of_pos hs0
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow] at hH
    push_cast at hH
    nlinarith [sq_nonneg (s - 1)]
  have hE : eBd b ≤ 13.3 * b * s ^ 2 := by
    have h1 : 2 * ((b : ℝ) + 3) ^ 2 / (b + 1) ≤ 2.2 * b := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hS := hSum_nonneg b
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
    calc eBd b = 2 * (b + 3) + 2 * ((b : ℝ) + 3) ^ 2 / (b + 1) * hSum b := by unfold eBd; ring
      _ ≤ 2.12 * b * s ^ 2 + 2.2 * b * (5.04 * s ^ 2) := by
          refine add_le_add ?_ (mul_le_mul h1 hlog hS (by positivity))
          calc 2 * ((b : ℝ) + 3) ≤ 2.12 * b * 1 := by linarith
            _ ≤ _ := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (by linarith : (0 : ℝ) < b) (pow_pos hs0 2)]
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b 2
  obtain ⟨χ, hχ⟩ := spin_basis a
  have key := ray_interp (M := M) hab hpar (by norm_num) hξ (fun k => (hξ0 k).1.ne') hχ
    (L := 1.94 * s) (by positivity) (fun ψ₀ hψ₀ => by
      obtain ⟨h, h1, h2⟩ := free_bound (κ := 1.023) (S := s) hab hpar ha hM hξ hc hξ0 hχ
        (by norm_num) hs0.le (fun v hv => by
          have := qq_ge hv
          rw [wR_two]
          nlinarith) (by
          have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
          have c1 : (b : ℝ) ^ 2 ≤ 1.04 * ((b : ℝ) - 1) ^ 2 := by nlinarith
          have c2 : (b : ℝ) ^ 2 + 6 * b + 13 ≤ 1.16 * ((b : ℝ) - 1) ^ 2 := by nlinarith
          have hbs : 0 ≤ 13.3 * (b : ℝ) * s ^ 2 := by positivity
          calc (b : ℝ) ^ 2 * eBd b + b * (b ^ 2 + 6 * b + 13) + ((b : ℝ) - 1) ^ 2 * eBd b ≤
                1.04 * ((b : ℝ) - 1) ^ 2 * (13.3 * b * s ^ 2) +
                  b * (1.16 * ((b : ℝ) - 1) ^ 2) * s ^ 2 +
                  ((b : ℝ) - 1) ^ 2 * (13.3 * b * s ^ 2) := by
                refine add_le_add (add_le_add ?_ ?_) (by gcongr)
                · exact (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans
                    (mul_le_mul_of_nonneg_right c1 hbs)
                · calc _ ≤ b * (1.16 * ((b : ℝ) - 1) ^ 2) * 1 := by rw [mul_one]; gcongr
                    _ ≤ _ := by gcongr
            _ = 28.292 * (s ^ 2 * (b * ((b : ℝ) - 1) ^ 2)) := by ring
            _ ≤ 31 * (s ^ 2 * (b * ((b : ℝ) - 1) ^ 2)) := by gcongr; norm_num
            _ = _ := by ring) hψ₀
      refine ⟨h, h1, h2.trans ?_⟩
      have h3 := cp_lt
      have h4 := cp_pos
      have := sqn_nonneg (rayZ' b 2 a ψ₀)
      gcongr
      linarith) hμ hμ0
  have hP : 8.3 ≤ sizeP 2 ^ 4 := by
    have hp0 := Real.pi_pos
    rw [sizeP_two, div_pow, le_div_iff₀ (by positivity)]
    have : Real.pi ^ 4 ≤ 9.87 ^ 2 := by
      rw [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hpi.le 2
    nlinarith
  have hB : bSq 2 = 147 / 32 := by unfold bSq; norm_num
  have hD : 112 * s ^ 8 ≤ Dlt b 2 := by rw [hs8]; unfold Dlt; push_cast; linarith
  have hcp := cp_lt
  have hcp0 := cp_pos
  have lo : 4200 * s ^ 8 ≤ sizeP 2 ^ 4 * bSq 2 * Dlt b 2 := by
    rw [hB]
    calc 4200 * s ^ 8 ≤ 8.3 * (147 / 32) * (112 * s ^ 8) := by nlinarith [pow_pos hs0 8]
      _ ≤ _ := by gcongr
  have up : ((1.94 * s) ^ 2 + 1 / 4) ^ 3 * (1.94 * s + cp) ^ 2 ≤ 540 * s ^ 8 := by
    have u1 : (1.94 * s) ^ 2 + 1 / 4 ≤ 4.02 * s ^ 2 := by nlinarith
    have u2 : 1.94 * s + cp ≤ 2.85 * s := by nlinarith
    calc _ ≤ (4.02 * s ^ 2) ^ 3 * (2.85 * s) ^ 2 := by gcongr
      _ = (4.02 ^ 3 * 2.85 ^ 2) * s ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  have h8 : μ ^ 8 ≤ (25 / 16) ^ 4 := by
    rw [show μ ^ 8 = (μ ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (not_lt.1 hcon) 4
  have : 4200 * s ^ 8 ≤ 540 * s ^ 8 * (25 / 16) ^ 4 :=
    lo.trans (key.trans (mul_le_mul up h8 (by positivity) (by positivity)))
  nlinarith [pow_pos hs0 8]

end End

end ThreeSpin
