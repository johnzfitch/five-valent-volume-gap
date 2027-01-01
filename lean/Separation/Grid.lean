/-
"Completeness of Separation" (`complete.tex`), the forward half: the operator `Q` of "The Other Conserved Quantity" on the arrays of the recoupling grid commutes with the finite
operator `A_a` of "Four Outer Spins at Fixed Differences". The signs `(-1)^l`, `l` the index of the angle, carry the matrix of `T/i` to the signs of `finiteOp`.
-/
import ConservedQuantity.LinksBasis
import ConservedQuantity.Finite
import HalfStrip.Cells

namespace Separation.Grid

open Matrix Finset VolumeGap ConservedQuantity HalfStrip

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The two matrices commute. -/
theorem skewK_comm (S a₂ a₃ a₄ a₅ : ℕ) : skewK S a₂ a₃ a₄ a₅ * linksQ S a₂ a₃ a₄ a₅ = linksQ S a₂ a₃ a₄ a₅ * skewK S a₂ a₃ a₄ a₅ := by
  obtain ⟨U, h1, -, -, hQ, hT⟩ := exists_links ![S, a₂, a₃, a₄, a₅]
  set Qc := (linksQ S a₂ a₃ a₄ a₅).map (fun x : ℝ => (x : ℂ)) with hQc
  set Kc := (skewK S a₂ a₃ a₄ a₅).map (fun x : ℝ => Complex.I * (x : ℂ)) with hKc
  have hQ' : ∀ v, toEuclideanLin (opQ ![S, a₂, a₃, a₄, a₅]) (U v) = U (toEuclideanLin Qc v) := hQ
  have hT' : ∀ v, toEuclideanLin (opT ![S, a₂, a₃, a₄, a₅]) (U v) = U (toEuclideanLin Kc v) := hT
  have h2 : ∀ v, toEuclideanLin Qc (toEuclideanLin Kc v) = toEuclideanLin Kc (toEuclideanLin Qc v) := fun v => by
    apply U.injective
    refine (hQ' _).symm.trans (Eq.trans ?_ (hT' _))
    refine (congrArg _ (hT' v).symm).trans (Eq.trans ?_ (congrArg _ (hQ' v)))
    have h3 : U v ∈ invariantSpace ![S, a₂, a₃, a₄, a₅] := by rw [← h1]; exact ⟨v, rfl⟩
    have h0 : opQ ![S, a₂, a₃, a₄, a₅] = transfer ![S, a₂, a₃, a₄, a₅] 0 := by rw [transfer_expand]; simp
    exact (comm_of_transfer isScalar_opQ (fun u => by rw [h0, transfer_comm]) h3).1
  have h4 : Qc * Kc = Kc * Qc := by
    apply toEuclideanLin.injective
    ext1 v
    have := congrArg WithLp.ofLp (h2 v)
    apply (WithLp.ofLp_injective 2)
    simpa [toEuclideanLin, Matrix.mulVec_mulVec] using this
  ext p r
  have h5 := congrFun (congrFun h4 p) r
  simp only [Matrix.mul_apply, hQc, hKc, map_apply] at h5 ⊢
  have h6 : Complex.I * ((∑ j, linksQ S a₂ a₃ a₄ a₅ p j * skewK S a₂ a₃ a₄ a₅ j r : ℝ) : ℂ) =
      Complex.I * ((∑ j, skewK S a₂ a₃ a₄ a₅ p j * linksQ S a₂ a₃ a₄ a₅ j r : ℝ) : ℂ) := by
    push_cast
    rw [mul_sum, mul_sum]
    refine (sum_congr rfl fun j _ => ?_).trans (h5.trans (sum_congr rfl fun j _ => ?_)) <;> ring
  exact_mod_cast (mul_left_cancel₀ Complex.I_ne_zero h6).symm

/-- The entries of `Q` as a function of two sites. -/
noncomputable def qEntry (S a₂ a₃ a₄ a₅ : ℕ) (p q : ℤ × ℤ) : ℝ :=
  if p = q then 1 / 4 * ((p.1 / 2 : ℝ) * (p.1 / 2 + 1) - (casR a₂ + casR a₃)) * ((p.2 / 2 : ℝ) * (p.2 / 2 + 1) - (casR a₄ + casR a₅))
  else if q = (p.1 - 2, p.2 - 2) then linkSame S a₂ a₃ a₄ a₅ p
  else if p = (q.1 - 2, q.2 - 2) then linkSame S a₂ a₃ a₄ a₅ q
  else if q = (p.1 - 2, p.2 + 2) then linkOpp S a₂ a₃ a₄ a₅ p
  else if p = (q.1 - 2, q.2 + 2) then linkOpp S a₂ a₃ a₄ a₅ q
  else 0

theorem linksQ_eq (p q : gridSite S a₂ a₃ a₄ a₅) : linksQ S a₂ a₃ a₄ a₅ p q = qEntry S a₂ a₃ a₄ a₅ p.1 q.1 := by
  unfold linksQ qEntry
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]

/-- The sign `(-1)^l` of a site. -/
noncomputable def gam (S : ℕ) (p : ℤ × ℤ) : ℝ := (-1) ^ colIndex S p

theorem gam_sq (S : ℕ) (p : ℤ × ℤ) : gam S p * gam S p = 1 := by unfold gam; rw [← mul_pow]; norm_num

/-- `Q` on arrays, with the signs. -/
noncomputable def qOp (S a₂ a₃ a₄ a₅ : ℕ) (ξ : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  ∑ q ∈ gridSite S a₂ a₃ a₄ a₅, gam S p * gam S q * qEntry S a₂ a₃ a₄ a₅ p q * ξ q

theorem qEntry_symm (p q : ℤ × ℤ) : qEntry S a₂ a₃ a₄ a₅ p q = qEntry S a₂ a₃ a₄ a₅ q p := by
  unfold qEntry
  by_cases h : p = q
  · subst h; rfl
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Prod.mk.injEq]
  split_ifs <;> first | rfl | omega

/-- `Q` joins only sites of the same colour. -/
theorem qEntry_colour {p q : ℤ × ℤ} (h : isSource S p ≠ isSource S q) : qEntry S a₂ a₃ a₄ a₅ p q = 0 := by
  unfold isSource at h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have h' : ¬((p1 + p2 - S) / 2 % 2 = 1 ↔ (q1 + q2 - S) / 2 % 2 = 1) := fun hh => h (by simpa only [decide_eq_decide] using hh)
  unfold qEntry
  simp only [Prod.mk.injEq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The sign of the parity of `2ℓ`, the same at all sites. -/
noncomputable def eps (a₂ a₃ : ℕ) : ℝ := if (a₂ + a₃) % 2 = 0 then 1 else -1

lemma pow_one {i j : ℕ} (h : (i + j) % 2 = 0) : (-1 : ℝ) ^ i * (-1) ^ j = 1 := by
  rw [← pow_add]; exact Even.neg_one_pow (Nat.even_iff.2 h)

lemma pow_neg {i j : ℕ} (h : (i + j) % 2 = 1) : (-1 : ℝ) ^ i * (-1) ^ j = -1 := by
  rw [← pow_add]; exact Odd.neg_one_pow (Nat.odd_iff.2 h)

lemma sign_eq {p q : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅) (h1 : isSource S p = false) (h2 : isSource S q = true)
    (h6 : (q = (p.1 + 2, p.2) ∨ p = (q.1 + 2, q.2)) ∨ (q = (p.1, p.2 + 2) ∨ p = (q.1, q.2 + 2))) :
    (if p.2 = q.2 then 1 else -1 : ℝ) = eps a₂ a₃ * (gam S p * gam S q * (if num S p < num S q then 1 else -1)) := by
  obtain ⟨⟨-, -, -, a1⟩, -, b1, b2, b3, b4⟩ := mem_gridSite.1 hp
  obtain ⟨⟨-, -, -, c1⟩, -, d1, d2, d3, d4⟩ := mem_gridSite.1 hq
  unfold isSource at h1 h2
  rw [decide_eq_false_iff_not] at h1
  rw [decide_eq_true_eq] at h2
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  dsimp only at *
  obtain ⟨u, hu⟩ : ∃ u, p1 + p2 - S = 2 * u := ⟨(p1 + p2 - S) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, q1 + q2 - S = 2 * v := ⟨(q1 + q2 - S) / 2, by omega⟩
  have e1 : num S (p1, p2) = u.toNat := by unfold num; dsimp only; congr 1; omega
  have e2 : num S (q1, q2) = v.toNat := by unfold num; dsimp only; congr 1; omega
  have hu2 : u % 2 = 0 := by clear a1 c1; omega
  have hv2 : v % 2 = 1 := by clear a1 c1; omega
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 ≤ v := by omega
  have f1 : (p1 - p2 + S) / 2 = u - p2 + S := by omega
  have f2 : (q1 - q2 + S) / 2 = v - q2 + S := by omega
  have g1 : 0 ≤ u - p2 + S := by omega
  have g2 : 0 ≤ v - q2 + S := by omega
  rw [e1, e2]
  unfold gam colIndex
  dsimp only
  rw [f1, f2]
  have hpar : ((a₂ + a₃ : ℕ) : ℤ) % 2 = p1 % 2 := by push_cast; omega
  clear a1 c1 h1 h2 e1 e2 f1 f2 b1 b2 b3 b4 d1 d2 d3 d4 hp hq
  unfold eps
  have hz : ∀ x : ℤ, 0 ≤ x → ((x / 2).toNat : ℤ) = x / 2 := fun x hx => Int.toNat_of_nonneg (by omega)
  have i1 := hz _ g1
  have i2 := hz _ g2
  generalize ((u - p2 + S) / 2).toNat = i at i1 ⊢
  generalize ((v - q2 + S) / 2).toNat = j at i2 ⊢
  by_cases hs : (a₂ + a₃) % 2 = 0
  · rw [ite_eq_left hs]
    simp only [Prod.mk.injEq] at h6
    rcases h6 with (h6 | h6) | (h6 | h6)
    · rw [pow_one (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · rw [pow_neg (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [pow_neg (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [pow_one (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [ite_eq_right hs]
    simp only [Prod.mk.injEq] at h6
    rcases h6 with (h6 | h6) | (h6 | h6)
    · rw [pow_neg (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    · rw [pow_one (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [pow_one (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [pow_neg (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring

/-- The entries of `finiteOp` are those of `skewK` with the signs. -/
theorem entry_eq {p q : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∈ gridSite S a₂ a₃ a₄ a₅) (h1 : isSource S p = false) (h2 : isSource S q = true) :
    (if p.2 = q.2 then 1 else -1) * gridEntry 2 2 S a₂ a₃ a₄ a₅ p q / (2 * pairSum a₂ a₃) =
      4 * eps a₂ a₃ / pairSum a₂ a₃ * (gam S p * gam S q * skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ ⟨q, hq⟩) := by
  have h3 : gridEntry 2 2 S a₂ a₃ a₄ a₅ p q = 2 * gridEntry 1 1 S a₂ a₃ a₄ a₅ p q := by
    unfold gridEntry linkKernel; simp only [abs_two, abs_one, one_mul]; split_ifs <;> ring
  have h4 : skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ ⟨q, hq⟩ = (if num S p < num S q then 1 else -1) * (gridEntry 1 1 S a₂ a₃ a₄ a₅ p q / 4) := rfl
  rw [h3, h4]
  by_cases h0 : gridEntry 1 1 S a₂ a₃ a₄ a₅ p q = 0
  · rw [h0]; ring
  suffices h5 : (if p.2 = q.2 then 1 else -1 : ℝ) = eps a₂ a₃ * (gam S p * gam S q * (if num S p < num S q then 1 else -1)) by rw [h5]; ring
  have h6 : (q = (p.1 + 2, p.2) ∨ p = (q.1 + 2, q.2)) ∨ (q = (p.1, p.2 + 2) ∨ p = (q.1, q.2 + 2)) := by
    by_contra hno
    push Not at hno
    refine h0 ?_
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    unfold gridEntry linkKernel
    simp only [ne_eq, Prod.mk.injEq] at hno ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact sign_eq hp hq h1 h2 h6

/-- **The commutation on arrays.** -/
theorem finiteOp_qOp (ξ : ℤ × ℤ → ℝ) {p : ℤ × ℤ} (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (h : isSource S p = false) :
    finiteOp S a₂ a₃ a₄ a₅ (qOp S a₂ a₃ a₄ a₅ ξ) p = qOp S a₂ a₃ a₄ a₅ (finiteOp S a₂ a₃ a₄ a₅ ξ) p := by
  -- the entry of the product at `(p, r)`
  have hk0 : ∀ q r : gridSite S a₂ a₃ a₄ a₅, isSource S q.1 = isSource S r.1 → skewK S a₂ a₃ a₄ a₅ q r = 0 := fun q r hqr => by
    by_contra hne
    have h1 : gridMatrix 1 1 S a₂ a₃ a₄ a₅ q r ≠ 0 := fun h0 => hne (by rw [skewK, h0]; ring)
    have h2 := grid_num h1
    have a1 := mem_gridSite.1 q.2
    have a2 := mem_gridSite.1 r.2
    unfold isSource at hqr
    rw [decide_eq_decide] at hqr
    unfold num at h2
    omega
  have hc : ∀ r : gridSite S a₂ a₃ a₄ a₅, ∑ q : gridSite S a₂ a₃ a₄ a₅, skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * linksQ S a₂ a₃ a₄ a₅ q r = ∑ q : gridSite S a₂ a₃ a₄ a₅, linksQ S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * skewK S a₂ a₃ a₄ a₅ q r := fun r => by
    have := congrFun (congrFun (skewK_comm S a₂ a₃ a₄ a₅) ⟨p, hp⟩) r
    simpa only [Matrix.mul_apply] using this
  have e1 : finiteOp S a₂ a₃ a₄ a₅ (qOp S a₂ a₃ a₄ a₅ ξ) p =
      ∑ r : gridSite S a₂ a₃ a₄ a₅, 4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * (∑ q : gridSite S a₂ a₃ a₄ a₅, skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * linksQ S a₂ a₃ a₄ a₅ q r) * ξ r.1 := by
    unfold finiteOp
    rw [sum_filter, ← sum_coe_sort (gridSite S a₂ a₃ a₄ a₅)]
    calc _ = ∑ q : gridSite S a₂ a₃ a₄ a₅, ∑ r : gridSite S a₂ a₃ a₄ a₅, 4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * (skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * linksQ S a₂ a₃ a₄ a₅ q r) * ξ r.1 := by
          refine sum_congr rfl fun q _ => ?_
          by_cases hq : isSource S q.1 = true
          · rw [ite_eq_left hq, entry_eq hp q.2 h hq]
            unfold qOp
            rw [← sum_coe_sort (gridSite S a₂ a₃ a₄ a₅), mul_sum]
            refine sum_congr rfl fun r _ => ?_
            rw [linksQ_eq]
            linear_combination (4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * skewK S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * qEntry S a₂ a₃ a₄ a₅ q.1 r.1 * ξ r.1) * gam_sq S q.1
          · rw [ite_eq_right hq]
            refine (sum_eq_zero fun r _ => ?_).symm
            rw [hk0 _ _ (by rw [h]; simpa using hq)]; ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum, sum_mul]
  have e2 : qOp S a₂ a₃ a₄ a₅ (finiteOp S a₂ a₃ a₄ a₅ ξ) p =
      ∑ r : gridSite S a₂ a₃ a₄ a₅, 4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * (∑ q : gridSite S a₂ a₃ a₄ a₅, linksQ S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * skewK S a₂ a₃ a₄ a₅ q r) * ξ r.1 := by
    unfold qOp
    rw [← sum_coe_sort (gridSite S a₂ a₃ a₄ a₅)]
    calc _ = ∑ q : gridSite S a₂ a₃ a₄ a₅, ∑ r : gridSite S a₂ a₃ a₄ a₅, 4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * (linksQ S a₂ a₃ a₄ a₅ ⟨p, hp⟩ q * skewK S a₂ a₃ a₄ a₅ q r) * ξ r.1 := by
          refine sum_congr rfl fun q _ => ?_
          by_cases hq : isSource S q.1 = false
          · unfold finiteOp
            rw [sum_filter, ← sum_coe_sort (gridSite S a₂ a₃ a₄ a₅), mul_sum]
            refine sum_congr rfl fun r _ => ?_
            by_cases hr : isSource S r.1 = true
            · rw [ite_eq_left hr, entry_eq q.2 r.2 hq hr, linksQ_eq]
              linear_combination (4 * eps a₂ a₃ / pairSum a₂ a₃ * gam S p * gam S r.1 * skewK S a₂ a₃ a₄ a₅ q r * qEntry S a₂ a₃ a₄ a₅ p q.1 * ξ r.1) * gam_sq S q.1
            · rw [ite_eq_right hr, hk0 _ _ (by rw [hq]; simpa using hr)]; ring
          · have h0 : qEntry S a₂ a₃ a₄ a₅ p q.1 = 0 := qEntry_colour (by rw [h]; exact fun h' => hq h'.symm)
            rw [linksQ_eq, h0]; simp
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum, sum_mul]
  rw [e1, e2]
  exact sum_congr rfl fun r _ => by rw [hc r]

end Separation.Grid
