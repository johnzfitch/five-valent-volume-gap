/-
"The Volume Gap at Five-Valent Vertices", Lemma B.2 (window identity) and the parts of Corollary 6.8
(ladders) that concern one order of the outer spins.
-/
import VolumeGap.HeronStark
import VolumeGap.StarkWindowsFull

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The positions of the two classes on two rails -/

/-- The triangle conditions at the point `(i, j)` of the rectangle. -/
def Tri (m₁ m₂ S i j : ℤ) : Prop :=
  (m₁ + 2 * i) - (m₂ + 2 * j) ≤ S ∧ (m₂ + 2 * j) - (m₁ + 2 * i) ≤ S ∧ S ≤ (m₁ + 2 * i) + (m₂ + 2 * j)

/-- **Lemma B.2**, the combinatorial part: one parity class is closed, or the positions of the two
classes are the intervals `[l, h]` and `[l + 1, h + 1]`. -/
lemma rail_dichotomy {m₁ m₂ S n : ℤ} (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂) (hS : 1 ≤ S) (hp : (m₁ + m₂ - S) % 2 = 0) :
    (∃ ε : ℤ, ∀ i j i' j' : ℤ, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ n → 0 ≤ i' → i' ≤ 1 → 0 ≤ j' → j' ≤ n →
      (i + j) % 2 = ε % 2 → Tri m₁ m₂ S i j →
      (i' = i ∧ (j' = j + 1 ∨ j' = j - 1) ∨ j' = j ∧ (i' = i + 1 ∨ i' = i - 1)) →
      Tri m₁ m₂ S i' j') ∨
    ∃ ε l h : ℤ, 0 ≤ l ∧ l ≤ h ∧ h + 1 ≤ n ∧ ∀ i j : ℤ, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ n →
      ((i + j) % 2 = ε % 2 → (Tri m₁ m₂ S i j ↔ l ≤ j ∧ j ≤ h)) ∧
      ((i + j) % 2 ≠ ε % 2 → (Tri m₁ m₂ S i j ↔ l + 1 ≤ j ∧ j ≤ h + 1)) := by
  obtain ⟨B, hB⟩ : ∃ B, 2 * B = S + m₁ - m₂ := ⟨(S + m₁ - m₂) / 2, by omega⟩
  unfold Tri
  rcases le_or_gt S m₁ with hc | hc
  · -- the lower extra position is on the rail `0`
    obtain ⟨A, hA⟩ : ∃ A, 2 * A = m₁ + 2 - S - m₂ := ⟨(m₁ + 2 - S - m₂) / 2, by omega⟩
    by_cases hlow : 1 ≤ A ∧ A - 1 ≤ n
    · by_cases hhigh : B + 1 ≤ n ∧ (A - 1) % 2 ≠ B % 2
      · right
        refine ⟨A - 1, A - 1, B, by omega, by omega, by omega, fun i j a b c d => ?_⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> constructor <;> intro e <;>
          constructor <;> intro f <;> omega
      · left
        refine ⟨A, fun i j i' j' a b c d a' b' c' d' e f g => ?_⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> omega
    · left
      refine ⟨B + 1, fun i j i' j' a b c d a' b' c' d' e f g => ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, i + j = B + 1 + 2 * t := ⟨(i + j - B - 1) / 2, by omega⟩
      clear e hp
      have hlow' : A ≤ 0 ∨ n < A - 1 := by omega
      clear hlow
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> omega
  · -- the lower extra position is on the rail `1`
    obtain ⟨A, hA⟩ : ∃ A, 2 * A = S - m₁ - m₂ := ⟨(S - m₁ - m₂) / 2, by omega⟩
    by_cases hlow : 1 ≤ A ∧ A - 1 ≤ n ∧ m₁ + 2 ≤ S
    · by_cases hhigh : B + 1 ≤ n ∧ A % 2 ≠ B % 2
      · right
        refine ⟨A, A - 1, B, by omega, by omega, by omega, fun i j a b c d => ?_⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> constructor <;> intro e <;>
          constructor <;> intro f <;> omega
      · left
        refine ⟨A + 1, fun i j i' j' a b c d a' b' c' d' e f g => ?_⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> omega
    · left
      refine ⟨B + 1, fun i j i' j' a b c d a' b' c' d' e f g => ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, i + j = B + 1 + 2 * t := ⟨(i + j - B - 1) / 2, by omega⟩
      clear e hp
      have hlow' : A ≤ 0 ∨ n < A - 1 ∨ S < m₁ + 2 := by omega
      clear hlow
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> omega

/-! ### A window of `H' + 1` -/

section Window

variable {N : ℕ} {m : ℝ}

/-- The gauge `(-1)^k` carries `H + 1` to `-(H - 1)`. -/
lemma stark_gauge (y : Fin N → ℝ) (j : Fin N) :
    (stark N m *ᵥ fun k => (-1) ^ (k : ℕ) * y k) j = -((-1) ^ (j : ℕ) * (stark N m *ᵥ y) j) := by
  change ∑ k, stark N m j k * ((-1) ^ (k : ℕ) * y k) = -((-1) ^ (j : ℕ) * ∑ k, stark N m j k * y k)
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : (k : ℕ) = j + 1
  · rw [h1, pow_succ]; ring
  by_cases h2 : (j : ℕ) = k + 1
  · rw [h2, pow_succ]; ring
  · have : stark N m j k = 0 := by
      rw [stark_eq_jacobi, jacobi, ite_eq_right h1, ite_eq_right h2]
    rw [this]; ring

/-- Theorem 6.7 for `H + 1`. -/
lemma window_plus (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) (hb : b + 2 ≤ N) {y : Fin N → ℝ}
    (hy : ∀ i : Fin N, ((i : ℕ) < a ∨ b < i) → y i = 0) :
    (15 - √97) / 6 * ∑ j, y j ^ 2 ≤ ∑ i : Fin N,
      if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ b + 1 then ((stark N m *ᵥ y) i + y i) ^ 2 else 0 := by
  have hs : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h := stark_window_aux hm hab hb (x := fun k => (-1) ^ (k : ℕ) * y k)
    fun i hi => by rw [hy i hi, mul_zero]
  rw [← sum_sq_eq_dotProduct] at h
  simp only [stark_gauge] at h
  convert h using 1
  · congr 1
    exact sum_congr rfl fun k _ => by rw [mul_pow, hs, one_mul]
  · refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [show -((-1) ^ (k : ℕ) * (stark N m *ᵥ y) k) - (-1) ^ (k : ℕ) * y k =
        (-1) ^ (k : ℕ) * -((stark N m *ᵥ y) k + y k) by ring, mul_pow, hs, one_mul, neg_sq]
    · rfl

/-- The window on two rails: `Z i j` says that the point is a site. -/
lemma rails_window {m₁ : ℝ} (h₁ : 0 ≤ m₁) (hm : 0 ≤ m) {ε l h : ℕ} (hlh : l ≤ h) (hh : h + 2 ≤ N)
    {V : Fin 2 → Fin N → ℝ} {Z : Fin 2 → Fin N → Prop} [∀ i j, Decidable (Z i j)]
    (hV : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → V i j = 0)
    (hV2 : ∀ (i : Fin 2) (j : Fin N), ((j : ℕ) < l ∨ h < j) → V i j = 0)
    (hZ : ∀ (i : Fin 2) (j : Fin N), ((i : ℕ) + j) % 2 ≠ ε % 2 → l + 1 ≤ (j : ℕ) → (j : ℕ) ≤ h + 1 →
      Z i j) :
    (15 - √97) / 6 * ∑ i, ∑ j, V i j ^ 2 ≤
      ∑ i, ∑ j, if Z i j then kronOp (stark 2 m₁) (stark N m) V i j ^ 2 else 0 := by
  rw [rails_norm hV]
  refine (window_plus hm hlh hh (y := fun j => V 0 j + V 1 j) fun j hj => by
    rw [hV2 0 j hj, hV2 1 j hj, add_zero]).trans ?_
  rw [Fin.sum_univ_two, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn : ∀ i, 0 ≤ if Z i j then kronOp (stark 2 m₁) (stark N m) V i j ^ 2 else 0 := fun i => by
    split_ifs <;> positivity
  by_cases hj : l + 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ h + 1
  · rw [ite_eq_left hj]
    rcases Nat.mod_two_eq_zero_or_one (j + ε) with hp | hp
    · have hij : (((1 : Fin 2) : ℕ) + j) % 2 ≠ ε % 2 := by simp; omega
      have := nn 0
      rw [← rails_other h₁ hV 1 j hij, ite_eq_left (hZ 1 j hij hj.1 hj.2)]
      linarith
    · have hij : (((0 : Fin 2) : ℕ) + j) % 2 ≠ ε % 2 := by simp; omega
      have := nn 1
      rw [← rails_other h₁ hV 0 j hij, ite_eq_left (hZ 0 j hij hj.1 hj.2)]
      linarith
  · rw [ite_eq_right hj]; exact add_nonneg (nn 0) (nn 1)

end Window

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma exists_colour_of_parity (h : (|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) % 2 = 0) (ε : ℤ) :
    ∃ κ : Bool, ∀ i j : ℕ,
      gridColour S (rectPt a₂ a₃ a₄ a₅ i j) = κ ↔ ((i : ℤ) + j) % 2 = ε % 2 := by
  obtain ⟨e, he⟩ := exists_colour_parity h false
  by_cases hc : (e : ℤ) % 2 = ε % 2
  · exact ⟨false, fun i j => (he i j).trans (by omega)⟩
  · refine ⟨true, fun i j => ?_⟩
    rw [← Bool.not_eq_false, he i j]; omega

lemma exists_rectPt_of_pairRect {p : ℤ × ℤ} (hp : p ∈ pairRect a₂ a₃ a₄ a₅) :
    ∃ i j : ℕ, i ≤ min a₂ a₃ ∧ j ≤ min a₄ a₅ ∧ p = rectPt a₂ a₃ a₄ a₅ i j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨((p.1 - |(a₂ : ℤ) - a₃|) / 2).toNat, ((p.2 - |(a₄ : ℤ) - a₅|) / 2).toNat, ?_, ?_,
    Prod.ext ?_ ?_⟩ <;> (try simp only [rectPt])
  · rcases abs_cases ((a₂ : ℤ) - a₃) with e | e <;> omega
  · rcases abs_cases ((a₄ : ℤ) - a₅) with e | e <;> omega
  · rcases abs_cases ((a₂ : ℤ) - a₃) with e | e <;> omega
  · rcases abs_cases ((a₄ : ℤ) - a₅) with e | e <;> omega

/-- With a spin `1/2` in the first pair the nonzero eigenvalues of `W₀` have modulus at least
`c_*`. -/
theorem ladder_stark (hS : 1 ≤ S) (h1 : min a₂ a₃ = 1) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) √((15 - √97) / 6) := by
  classical
  have hc1 : √((15 - √97) / 6) ≤ 1 := Real.sqrt_le_one.2 (by linarith [cStar_le])
  by_cases hcl : ∃ κ, ColourClosed S a₂ a₃ a₄ a₅ κ
  · obtain ⟨κ, hκ⟩ := hcl
    exact fun μ hμ h0 => hc1.trans ((closed_region hκ (Or.inr (Or.inl h1))).1 μ hμ h0)
  have hpar : (|(a₂ : ℤ) - a₃| + |(a₄ : ℤ) - a₅| - S) % 2 = 0 := by
    by_contra hne
    refine hcl ⟨true, fun p hp => ?_⟩
    obtain ⟨i, j, rfl⟩ := exists_rectPt hp
    exact absurd ((rectPt_mem_iff (by omega) (by omega)).1 hp).2.2.2 hne
  have hsite : ∀ i j : ℕ, i ≤ min a₂ a₃ → j ≤ min a₄ a₅ →
      (rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅ ↔
        Tri |(a₂ : ℤ) - a₃| |(a₄ : ℤ) - a₅| S i j) := fun i j hi hj => by
    rw [rectPt_mem_iff hi hj, Tri]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hpar⟩⟩
  rcases rail_dichotomy (n := (min a₄ a₅ : ℕ)) (abs_nonneg ((a₂ : ℤ) - a₃))
    (abs_nonneg ((a₄ : ℤ) - a₅))
    (by exact_mod_cast hS : (1 : ℤ) ≤ S) hpar with ⟨ε, hε⟩ | ⟨ε, l, h, hl, hlh, hh, hT⟩
  · -- a closed class
    refine absurd ?_ hcl
    obtain ⟨κ, hκ⟩ := exists_colour_of_parity hpar ε
    refine ⟨κ, fun p hp hc q hq hpq => ?_⟩
    obtain ⟨i, j, rfl⟩ := exists_rectPt hp
    obtain ⟨i', j', hi', hj', rfl⟩ := exists_rectPt_of_pairRect hq
    have bi := i.2
    have bj := j.2
    refine (hsite i' j' hi' hj').2 (hε i j i' j' (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ((hκ i j).1 hc) ((hsite i j (by omega) (by omega)).1 hp) ?_)
    simp only [rectPt, Prod.mk.injEq] at hpq
    omega
  -- a shifted window
  obtain ⟨κ, hκ⟩ := exists_colour_of_parity hpar ε
  refine gap_of_colour κ (Real.sqrt_nonneg _) fun x hx => ?_
  rw [Real.sq_sqrt cStar_nonneg, sum_sq_siteExt]
  have e1 : ∑ p, (starkGrid S a₂ a₃ a₄ a₅ *ᵥ x) p ^ 2 =
      ∑ i : Fin (min a₂ a₃ + 1), ∑ j : Fin (min a₄ a₅ + 1), if rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅ then
        kronOp (stark (min a₂ a₃ + 1) (|(a₂ : ℝ) - a₃| / 2))
          (stark (min a₄ a₅ + 1) (|(a₄ : ℝ) - a₅| / 2))
          (fun i j => siteExt x (rectPt a₂ a₃ a₄ a₅ i j)) i j ^ 2 else 0 := by
    have := sum_site S (g := fun p => if p ∈ gridSite S a₂ a₃ a₄ a₅ then
      kOp a₂ a₃ a₄ a₅ (siteExt x) p ^ 2 else 0) fun i j hij => ite_eq_right hij
    refine Eq.trans (sum_congr rfl fun p _ => ?_) (this.trans ?_)
    · rw [starkGrid_mulVec, ite_eq_left p.2]
    · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [kOp, linkOp_rect (siteExt_beyond x)]
  rw [e1]
  have hV : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      ((i : ℕ) + j) % 2 ≠ (ε % 2).toNat % 2 → siteExt x (rectPt a₂ a₃ a₄ a₅ i j) = 0 :=
    fun i j hij => by
      by_cases hs : rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅
      · refine (siteExt_coe x ⟨_, hs⟩).trans (hx ⟨_, hs⟩ fun hc => hij ?_)
        have := (hκ i j).1 hc
        omega
      · exact siteExt_of_notMem x hs
  have hV2 : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      ((j : ℕ) < l.toNat ∨ h.toNat < j) → siteExt x (rectPt a₂ a₃ a₄ a₅ i j) = 0 := fun i j hj => by
    have bi := i.2
    have bj := j.2
    by_cases hc : ((i : ℕ) + j) % 2 = (ε % 2).toNat % 2
    · refine siteExt_of_notMem x fun hs => ?_
      have h3 := ((hT i j (by omega) (by omega) (by omega) (by omega)).1 (by omega)).1
        ((hsite i j (by omega) (by omega)).1 hs)
      omega
    · exact hV i j hc
  have hZ : ∀ (i : Fin (min a₂ a₃ + 1)) (j : Fin (min a₄ a₅ + 1)),
      ((i : ℕ) + j) % 2 ≠ (ε % 2).toNat % 2 → l.toNat + 1 ≤ (j : ℕ) → (j : ℕ) ≤ h.toNat + 1 →
      rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅ := fun i j hc j1 j2 => by
    have bi := i.2
    have bj := j.2
    exact (hsite i j (by omega) (by omega)).2 (((hT i j (by omega) (by omega) (by omega)
      (by omega)).2 (by omega)).2 (by omega))
  have hm1 : (0 : ℝ) ≤ |(a₂ : ℝ) - a₃| / 2 := by positivity
  have hm2 : (0 : ℝ) ≤ |(a₄ : ℝ) - a₅| / 2 := by positivity
  have hlh' : l.toNat ≤ h.toNat := by omega
  have hh' : h.toNat + 2 ≤ min a₄ a₅ + 1 := by omega
  clear hx e1 hT hsite hκ hh hcl
  generalize |(a₂ : ℝ) - a₃| / 2 = m₁ at *
  have key : ∀ (n : ℕ), n = 1 → ∀ (V : Fin (n + 1) → Fin (min a₄ a₅ + 1) → ℝ)
      (Z : Fin (n + 1) → Fin (min a₄ a₅ + 1) → Prop) [∀ i j, Decidable (Z i j)],
      (∀ (i : Fin (n + 1)) (j : Fin (min a₄ a₅ + 1)), ((i : ℕ) + j) % 2 ≠ (ε % 2).toNat % 2 → V i j = 0) →
      (∀ (i : Fin (n + 1)) (j : Fin (min a₄ a₅ + 1)), ((j : ℕ) < l.toNat ∨ h.toNat < j) → V i j = 0) →
      (∀ (i : Fin (n + 1)) (j : Fin (min a₄ a₅ + 1)), ((i : ℕ) + j) % 2 ≠ (ε % 2).toNat % 2 → l.toNat + 1 ≤ (j : ℕ) → (j : ℕ) ≤ h.toNat + 1 →
        Z i j) →
      (15 - √97) / 6 * ∑ i, ∑ j, V i j ^ 2 ≤ ∑ i, ∑ j, if Z i j then
        kronOp (stark (n + 1) m₁) (stark (min a₄ a₅ + 1) (|(a₄ : ℝ) - a₅| / 2)) V i j ^ 2 else 0 := by
    intro n hn V Z _ a b c
    subst hn
    exact rails_window hm1 hm2 hlh' hh' a b c
  exact key _ h1 (fun i j => siteExt x (rectPt a₂ a₃ a₄ a₅ i j))
    (fun i j => rectPt a₂ a₃ a₄ a₅ i j ∈ gridSite S a₂ a₃ a₄ a₅) hV hV2 hZ

/-! ### The constants -/

/-- `2 √μ c_* ≥ 6.215` for half-integral `s ≥ 3/2`: `μ ≥ 45/4`. -/
lemma ladder_const_odd (hS : 2 ≤ S) (hO : ¬Even S) :
    6.215 ≤ 2 * √(((S : ℝ) + 2) * heronPhi S) * √((15 - √97) / 6) := by
  have hmu : 45 / 4 ≤ ((S : ℝ) + 2) * heronPhi S := by
    obtain ⟨K, hK⟩ := Nat.not_even_iff_odd.1 hO
    rw [heronPhi_eq, ite_eq_right hO, show (S - 1) / 2 = K by omega, mul_div_assoc',
      le_div_iff₀ (Real.Wallis.W_pos K)]
    rcases (by omega : K = 1 ∨ 2 ≤ K) with rfl | h2
    · subst hK; norm_num [Real.Wallis.W]
    · have h3 : (5 : ℝ) ≤ S := by exact_mod_cast (by omega : 5 ≤ S)
      have h4 := Real.Wallis.W_le K
      have h5 := Real.pi_lt_four
      nlinarith
  have hs : √97 ≤ 9.849 := Real.sqrt_le_iff.2 (by norm_num)
  rw [mul_assoc, ← Real.sqrt_mul (by linarith)]
  have h6 : 6.215 / 2 ≤ √(((S : ℝ) + 2) * heronPhi S * ((15 - √97) / 6)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : 45 / 4 * ((15 - √97) / 6) ≤ ((S : ℝ) + 2) * heronPhi S * ((15 - √97) / 6) :=
      mul_le_mul_of_nonneg_right hmu cStar_nonneg
    refine le_trans ?_ this
    norm_num at hs ⊢
    linarith
  linarith

lemma ladder_const_even (hS : 2 ≤ S) (hE : Even S) :
    4 * √2 ≤ 2 * √(((S : ℝ) + 2) * heronPhi S) * 1 := by
  have h : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have : 2 * √2 ≤ √(((S : ℝ) + 2) * heronPhi S) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [heronPhi_eq, ite_eq_left hE, mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith
  linarith

/-- For integral `s` the colour `1` is closed if both pairs have integral sums. -/
lemma even_closed (hE : Even S) (h : ((a₂ + a₃) % 2 = 0 ∧ (a₄ + a₅) % 2 = 0) ∨
    (a₂ + a₃ + a₄ + a₅) % 2 = 1) : ColourClosed S a₂ a₃ a₄ a₅ false := by
  intro p hp hc q hq hpq
  rw [Nat.even_iff] at hE
  rw [mem_gridSite] at hp ⊢
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have hc' : ¬(p.1 + p.2 - S) / 2 % 2 = 0 := by simpa [gridColour] using hc
  have b1 := abs_le.1 q1
  have b2 := abs_le.1 q4
  simp only [Prod.ext_iff] at hpq
  refine ⟨⟨by omega, by omega, q2, q3⟩, ⟨by omega, by omega, q5, q6⟩, ?_, ?_, ?_, ?_⟩ <;>
    rcases hpq with e | e | e | e <;> omega

end VolumeGap
