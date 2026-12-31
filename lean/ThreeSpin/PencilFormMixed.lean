/-
Helpers for `ThreeSpin.PencilForm`: Theorem A.1 for mixed parities (`rank_mixed`).
-/
import ThreeSpin.PencilFormGauge
import ThreeSpin.PencilFormEqual

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- The four links at a site. -/
lemma sum_four {s : Finset (ℤ × ℤ)} {φ : ℤ × ℤ → ℂ} (hφ : ∀ p, φ p ≠ 0 → p ∈ s) (G : ℤ × ℤ → ℂ) {p₁ p₂ p₃ p₄ : ℤ × ℤ}
    (c₁ c₂ c₃ c₄ : ℂ) (h : ∀ r, G r = (if r = p₁ then c₁ else 0) + (if r = p₂ then c₂ else 0) +
      (if r = p₃ then c₃ else 0) + if r = p₄ then c₄ else 0) :
    ∑ r : s, G r.1 * φ r.1 = c₁ * φ p₁ + c₂ * φ p₂ + c₃ * φ p₃ + c₄ * φ p₄ := by
  have h1 : ∀ (p : ℤ × ℤ) (c : ℂ), ∑ r : s, (if r.1 = p then c else 0) * φ r.1 = c * φ p := fun p c =>
    sum_link (W := ℂ) φ p c fun hp => by
      have : φ p = 0 := by by_contra h0; exact hp (hφ p h0)
      rw [this, smul_zero]
  rw [← h1 p₁, ← h1 p₂, ← h1 p₃, ← h1 p₄, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by rw [h]; ring

/-- The column operator, downwards. -/
noncomputable def dnY (D : ℂ) (j : ℕ) : ℂ := -(Complex.I * ((j + 1) * (D - 2 * j)))
/-- The column operator, upwards. -/
noncomputable def upY (A : ℕ) (D : ℂ) (j : ℕ) : ℂ := Complex.I * ((A - j) * ((D - 2 * j - (A - j)) * (D - 2 * j + j + 1)) /
  ((D - 2 * j) * (D - 2 * j - 1) * (D - 2 * j + 1)))

/-- The factors of the column operator do not vanish. -/
lemma colY {H : ℂ} (hH : Off a H) {σ D : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1) (hD : D = σ - M + a 2)
    (hpar : (a 0 + a 1 + a 2 + M) % 2 = 0) (hbc : (a 0 + a 1) % 2 = 0) {j : ℕ} (hj : j < a 2)
    (hk : -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j) :
    D - 2 * j ≠ 0 ∧ D - 2 * j - 1 ≠ 0 ∧ D - 2 * j + 1 ≠ 0 ∧ D - 2 * j - (a 2 - j) ≠ 0 ∧
      D - 2 * j + j + 1 ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (a 0 + a 1 - a 2 + M : ℤ) + 2 * j = 2 * w :=
    ⟨((a 0 + a 1 - a 2 + M + 2 * j : ℤ) / 2).toNat, by omega⟩
  have hw' : (a 0 : ℂ) + a 1 - a 2 + M + 2 * j = 2 * w := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hw
  obtain ⟨t, ht⟩ : ∃ t : ℕ, a 2 = j + 1 + t := ⟨a 2 - (j + 1), by omega⟩
  have ht' : (a 2 : ℂ) = j + 1 + t := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) ht
  -- `D - 2 j = H + R/2 - (w + j + 1)`
  have key : ∀ n : ℕ, D - 2 * j ≠ n - (w + j + 1) := by
    intro n h
    refine hH n ?_
    push_cast
    linear_combination h - hD - hσ + hw' / 2
  refine ⟨fun h => key (w + j + 1) ?_, fun h => key (w + j + 2) ?_, fun h => key (w + j) ?_,
    fun h => key (w + j + 2 + t) ?_, fun h => key w ?_⟩
  · push_cast; linear_combination h
  · push_cast; linear_combination h
  · push_cast; linear_combination h
  · push_cast; linear_combination h + ht'
  · linear_combination h

variable (a M) in
/-- The sources. -/
def srcS : Finset (ℤ × ℤ) := (sSite a M).filter fun p => cl p = false
variable (a M) in
/-- The targets. -/
def tarS : Finset (ℤ × ℤ) := (sSite a M).filter fun p => cl p = true

lemma mem_srcS {p : ℤ × ℤ} : p ∈ srcS a M ↔ p ∈ sSite a M ∧ cl p = false := mem_filter
lemma mem_tarS {p : ℤ × ℤ} : p ∈ tarS a M ↔ p ∈ sSite a M ∧ cl p = true := mem_filter

/-- The links into a site. -/
lemma Wg_row (σ : ℂ) (x k : ℤ) (r : ℤ × ℤ) : Wg a M σ (x, k) r =
    (if r = (x - 2, k) then (xl (a 0) (a 1) x : ℂ) else 0) + (if r = (x + 2, k) then (xl (a 0) (a 1) (x + 2) : ℂ) else 0) +
    (if r = (x, k - 2) then Complex.I * (((a 2 : ℂ) + (M - (k - 2))) / 2 *
      ((σ - (k - 2) - ((a 2 : ℂ) + (M - (k - 2))) / 2) * (σ - (k - 2) + ((a 2 : ℂ) - (M - (k - 2))) / 2 + 1)) /
        ((σ - (k - 2)) * (σ - (k - 2) - 1) * (σ - (k - 2) + 1))) else 0) +
    if r = (x, k + 2) then -(Complex.I * (((a 2 : ℂ) - (M - (k + 2))) / 2 * (σ - (k + 2) + 2))) else 0 := by
  obtain ⟨y, l⟩ := r
  unfold Wg
  simp only [Prod.mk.injEq]
  by_cases h1 : y = x - 2 ∧ l = k
  · obtain ⟨rfl, rfl⟩ := h1
    simp [show ¬(x - 2 = x + 2) by omega]
  by_cases h2 : y = x + 2 ∧ l = k
  · obtain ⟨rfl, rfl⟩ := h2
    simp [show ¬(x + 2 = x - 2) by omega, show ¬(x = x + 2 + 2) by omega]
  by_cases h3 : y = x ∧ l = k - 2
  · obtain ⟨rfl, rfl⟩ := h3
    simp [show ¬(k = k - 2 - 2) by omega, show ¬(k - 2 = k + 2) by omega, show ¬(y = y - 2) by omega,
      show ¬(y = y + 2) by omega]
  by_cases h4 : y = x ∧ l = k + 2
  · obtain ⟨rfl, rfl⟩ := h4
    simp [show ¬(k + 2 = k - 2) by omega, show ¬(y = y - 2) by omega, show ¬(y = y + 2) by omega]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- The links out of a site. -/
lemma Wg_col (σ : ℂ) (x k : ℤ) (r : ℤ × ℤ) : Wg a M σ r (x, k) =
    (if r = (x - 2, k) then (xl (a 0) (a 1) x : ℂ) else 0) + (if r = (x + 2, k) then (xl (a 0) (a 1) (x + 2) : ℂ) else 0) +
    (if r = (x, k - 2) then -(Complex.I * (((a 2 : ℂ) - (M - k)) / 2 * (σ - k + 2))) else 0) +
    if r = (x, k + 2) then Complex.I * (((a 2 : ℂ) + (M - k)) / 2 *
      ((σ - k - ((a 2 : ℂ) + (M - k)) / 2) * (σ - k + ((a 2 : ℂ) - (M - k)) / 2 + 1)) /
        ((σ - k) * (σ - k - 1) * (σ - k + 1))) else 0 := by
  unfold Wg
  dsimp only
  by_cases h1 : r = (x - 2, k)
  · simp [h1, show ¬(x - 2 = x + 2) by omega]
  by_cases h2 : r = (x + 2, k)
  · simp [h2, show ¬(x + 2 = x - 2) by omega]
  by_cases h3 : r = (x, k - 2)
  · simp [h3, show ¬(k - 2 = k + 2) by omega]
  by_cases h4 : r = (x, k + 2)
  · simp [h4, show ¬(k + 2 = k - 2) by omega]
  · simp [h1, h2, h3, h4]

/-- **Theorem A.1 for mixed parities**, away from the lattice and the points above it. -/
theorem rank_mixed (hbc : (a 0 + a 1) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1) (M : ℤ) {H : ℂ} (hH : Off a H) :
    finrank ℂ ↥((V a M).map (op (uT a 2))) ≤ finrank ℂ ↥((V a M).map (op (lM a H))) := by
  classical
  by_cases hpar : (a 2 + a 0 + a 1 + M) % 2 = 0
  swap
  · rw [V_eq_bot_of_parity hpar, Submodule.map_bot, Submodule.map_bot]
  by_cases hne : (sSite a M).Nonempty
  swap
  · have h1 := finrank_map_ker (op (uT a 2)) (V a M)
    rw [finrank_V, not_nonempty_iff_eq_empty.1 hne, card_empty] at h1
    omega
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = H + (M : ℂ) / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = σ - M + a 2 := ⟨_, rfl⟩
  have g := gd_of_off hH hσ hp₀
  have hcol := fun {j : ℕ} (hj : j < a 2) hk => colY hH hσ hD (by omega) hbc hj hk
  have hds : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → dnY D j * upY (a 2) D j = sY (a 2) D (j + 1) := by
    intro j hj hk
    obtain ⟨c1, c2, c3, -, -⟩ := hcol hj hk
    have e : (D + 2 - 2 * ((j + 1 : ℕ) : ℂ)) ^ 2 - 1 = (D - 2 * j - 1) * (D - 2 * j + 1) := by push_cast; ring
    have hI : ∀ x y : ℂ, -(Complex.I * x) * (Complex.I * y) = x * y := fun x y => by
      linear_combination (-(x * y)) * Complex.I_mul_I
    rw [dnY, upY, sY, e, hI, eq_div_iff (mul_ne_zero c2 c3)]
    push_cast
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = D - 2 * j := ⟨_, rfl⟩
    have hDκ : D = κ + 2 * j := by rw [hκ]; ring
    rw [← hκ] at c1 c2 c3 ⊢
    rw [hDκ]
    field_simp
    ring
  have hdD : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → (D - 2 * j) ^ 2 - 1 ≠ 0 := by
    intro j hj hk
    obtain ⟨-, c2, c3, -, -⟩ := hcol hj hk
    have e : (D - 2 * j) ^ 2 - 1 = (D - 2 * j - 1) * (D - 2 * j + 1) := by ring
    rw [e]; exact mul_ne_zero c2 c3
  have hdn : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → dnY D j ≠ 0 := by
    intro j hj hk
    obtain ⟨c1, -⟩ := hcol hj hk
    exact neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) c1))
  have hup : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → upY (a 2) D j ≠ 0 := by
    intro j hj hk
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcol hj hk
    refine mul_ne_zero Complex.I_ne_zero (div_ne_zero (mul_ne_zero ?_ (mul_ne_zero c4 c5))
      (mul_ne_zero (mul_ne_zero c1 c2) c3))
    rw [sub_ne_zero]; exact_mod_cast (Nat.ne_of_lt hj).symm
  let iS : srcS a M → sSite a M := fun p => ⟨p.1, (mem_srcS.1 p.2).1⟩
  let iT : tarS a M → sSite a M := fun p => ⟨p.1, (mem_tarS.1 p.2).1⟩
  have hS : ∀ p, cl (iS p).1 = false := fun p => (mem_srcS.1 p.2).2
  have hT : ∀ p, cl (iT p).1 = true := fun p => (mem_tarS.1 p.2).2
  have h := rank_two_blocks (σ := σ) iT iS iS iT hT hS hS hT
  have low : ∀ {φ : ℤ × ℤ → ℂ}, (∀ p, φ p ≠ 0 → p ∈ srcS a M) → ∀ {x k : ℤ}, k = M - a 2 + 2 * (0 : ℕ) →
      φ (x, k - 2) = 0 := by
    intro φ hφ x k hk
    by_contra h0
    have := (mem_sSite.1 (mem_srcS.1 (hφ _ h0)).1).2
    dsimp only at this; omega
  have b1 : (Matrix.of fun i j => Nf a M σ (iT i).1 (iS j).1).rank = Fintype.card (srcS a M) := by
    refine rank_of_inj _ fun w hw => ?_
    let φ : ℤ × ℤ → ℂ := fun p => if h : p ∈ srcS a M then RR σ p * w ⟨p, h⟩ else 0
    have hφ : ∀ p, φ p ≠ 0 → p ∈ srcS a M := fun p h => by
      by_contra h0; exact h (dite_eq_right h0)
    have hφ' : ∀ p : srcS a M, φ p.1 = RR σ p.1 * w p := fun p => dite_eq_left p.2
    have hz := core_zero hbc hmix (D := D) (lo := dnY D) (up := upY (a 2) D) (φ := φ)
      (fun p hp => mem_srcS.1 (hφ p hp)) hdD hds hdn (fun x k hp hc j hj => by
        have e1 := congrFun hw ⟨(x, k), mem_tarS.2 ⟨hp, hc⟩⟩
        have e2 : 1 / 2 * TT σ (x, k) * ∑ r : srcS a M, Wg a M σ (x, k) r.1 * φ r.1 = 0 := by
          rw [mul_sum]
          refine Eq.trans (sum_congr rfl fun r _ => ?_) e1
          rw [hφ']
          change _ = Nf a M σ (x, k) r.1 * w r
          rw [Nf_gauge g hp (iS r).2]; ring
        have e3 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero (by norm_num) (TT_ne g hp))
        rw [sum_four hφ _ _ _ _ _ (Wg_row σ x k)] at e3
        have hkc : (k : ℂ) = M - a 2 + 2 * j := by rw [hj]; push_cast; rfl
        refine Eq.trans ?_ e3
        congr 1
        · congr 1
          split_ifs with h0
          · rw [low hφ (by rw [hj, h0]), mul_zero]
          · congr 1
            rw [upY, Nat.cast_sub (Nat.pos_of_ne_zero h0), hkc, hD]
            push_cast
            congr 2 <;> ring
        · congr 1
          rw [dnY, hkc, hD]; ring)
    funext p
    have := hz p.1
    rw [hφ'] at this
    exact (mul_eq_zero.1 this).resolve_left (RR_ne g (mem_srcS.1 p.2).1)
  have b2 : (Matrix.of fun i j => Nf a M σ (iS i).1 (iT j).1).rank = Fintype.card (srcS a M) := by
    rw [← rank_transpose]
    refine rank_of_inj _ fun w hw => ?_
    let φ : ℤ × ℤ → ℂ := fun p => if h : p ∈ srcS a M then TT σ p * w ⟨p, h⟩ else 0
    have hφ : ∀ p, φ p ≠ 0 → p ∈ srcS a M := fun p h => by
      by_contra h0; exact h (dite_eq_right h0)
    have hφ' : ∀ p : srcS a M, φ p.1 = TT σ p.1 * w p := fun p => dite_eq_left p.2
    have hz := core_zero hbc hmix (D := D) (lo := upY (a 2) D) (up := dnY D) (φ := φ)
      (fun p hp => mem_srcS.1 (hφ p hp)) hdD (fun j hj hk => by rw [mul_comm]; exact hds j hj hk) hup
      (fun x k hp hc j hj => by
        have e1 := congrFun hw ⟨(x, k), mem_tarS.2 ⟨hp, hc⟩⟩
        have e2 : 1 / 2 * RR σ (x, k) * ∑ r : srcS a M, Wg a M σ r.1 (x, k) * φ r.1 = 0 := by
          rw [mul_sum]
          refine Eq.trans (sum_congr rfl fun r _ => ?_) e1
          rw [hφ']
          change _ = Nf a M σ r.1 (x, k) * w r
          rw [Nf_gauge g (iS r).2 hp]; ring
        have e3 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero (by norm_num) (RR_ne g hp))
        rw [sum_four hφ _ _ _ _ _ (Wg_col σ x k)] at e3
        have hkc : (k : ℂ) = M - a 2 + 2 * j := by rw [hj]; push_cast; rfl
        refine Eq.trans ?_ e3
        congr 1
        · congr 1
          split_ifs with h0
          · rw [low hφ (by rw [hj, h0]), mul_zero]
          · congr 1
            rw [dnY, Nat.cast_sub (Nat.pos_of_ne_zero h0), hkc, hD]
            push_cast
            ring
        · congr 1
          rw [upY, hkc, hD]
          congr 2 <;> ring)
    funext p
    have := hz p.1
    rw [hφ'] at this
    exact (mul_eq_zero.1 this).resolve_left (TT_ne g (mem_srcS.1 p.2).1)
  rw [b1, b2, Fintype.card_coe, ← rank_lM hH hσ] at h
  rw [(rank_uT hbc).1]
  have e1 := (ray_nullity (a 0) (a 1) (a 2) M hbc hpar).1 (Or.inl hmix)
  have e8 : (rayMatrix (a 0) (a 1) (a 2) M).rank +
      finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) =
      (raySite (a 0) (a 1) (a 2) M).card := by
    have h := (toLin' (rayMatrix (a 0) (a 1) (a 2) M)).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h
  have e2 : (raySource (a 0) (a 1) (a 2) M).card + (rayTarget (a 0) (a 1) (a 2) M).card =
      (raySite (a 0) (a 1) (a 2) M).card := by
    rw [raySource, rayTarget, ← card_filter_add_card_filter_not (s := raySite (a 0) (a 1) (a 2) M)
      fun p => (p.1 + p.2) / 2 % 2 = 1]
    congr 2
    exact filter_congr fun p _ => by omega
  obtain ⟨e3, -⟩ := card_colour (M := M) hbc
  have e4 : (srcS a M).card = (raySource (a 0) (a 1) (a 2) M).card := e3
  omega

end PForm

end ThreeSpin
