/-
Helpers for `ThreeSpin.PencilForm`: the links of `ℒ(H)` away from the lattice are, up to a diagonal gauge,
those of the operator `X ⊗ 1 + 1 ⊗ Y` of the rectangle (`Nf_gauge`), and a function on the sources in its
kernel vanishes (`core_zero`).
-/
import ThreeSpin.PencilFormRect
import ThreeSpin.PencilFormLower

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

variable {a : Fin 3 → ℕ} {M : ℤ}

/-! ### The gauge -/

/-- The factor of the target in `u`. -/
noncomputable def tP (σ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | u + 2 => tP σ u * (σ - (u + 1 : ℕ)) / (u + 1 : ℕ)

/-- The factor of the source in `u`. -/
noncomputable def rP (σ : ℂ) : ℕ → ℂ
  | 0 => σ
  | u + 1 => (u + 1 : ℕ) / tP σ u

/-- The factor of the target in `v`. -/
noncomputable def tQ (σ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | v + 2 => tQ σ v / ((v + 1 : ℕ) * ((v + 1 : ℕ) + σ + 1))

/-- The factor of the source in `v`. -/
noncomputable def rQ (σ : ℂ) : ℕ → ℂ
  | 0 => 1
  | v + 1 => (v + 1 : ℕ) * ((v + 1 : ℕ) + σ + 1) / tQ σ v

lemma tP_ne {σ : ℂ} (h : ∀ u : ℕ, σ - u ≠ 0) (u : ℕ) : tP σ u ≠ 0 := by
  induction u using Nat.twoStepInduction with
  | zero => simp [tP]
  | one => simp [tP]
  | more u h0 _ =>
    rw [tP]
    exact div_ne_zero (mul_ne_zero h0 (h _)) (Nat.cast_ne_zero.2 (by omega))

lemma rP_ne {σ : ℂ} (h : ∀ u : ℕ, σ - u ≠ 0) (u : ℕ) : rP σ u ≠ 0 := by
  cases u with
  | zero => have := h 0; rw [rP]; simpa using this
  | succ u => rw [rP]; exact div_ne_zero (Nat.cast_ne_zero.2 (by omega)) (tP_ne h _)

lemma P_up {σ : ℂ} (h : ∀ u : ℕ, σ - u ≠ 0) (u : ℕ) : tP σ (u + 1) * rP σ u = σ - u := by
  cases u with
  | zero => simp [tP, rP]
  | succ u =>
    have h1 := tP_ne h u
    have h2 : ((u + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [tP, rP]; field_simp

lemma P_down {σ : ℂ} (h : ∀ u : ℕ, σ - u ≠ 0) (u : ℕ) : tP σ u * rP σ (u + 1) = (u + 1 : ℕ) := by
  rw [rP, mul_div_cancel₀ _ (tP_ne h u)]

lemma tQ_ne {σ : ℂ} {V : ℕ} (h : ∀ v ≤ V, (v : ℂ) + σ + 1 ≠ 0) (v : ℕ) (hv : v ≤ V + 1) : tQ σ v ≠ 0 := by
  induction v using Nat.twoStepInduction with
  | zero => simp [tQ]
  | one => simp [tQ]
  | more v h0 _ =>
    rw [tQ]
    exact div_ne_zero (h0 (by omega)) (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (h _ (by omega)))

lemma rQ_ne {σ : ℂ} {V : ℕ} (h : ∀ v ≤ V, (v : ℂ) + σ + 1 ≠ 0) (v : ℕ) (hv : v ≤ V) : rQ σ v ≠ 0 := by
  cases v with
  | zero => simp [rQ]
  | succ v =>
    rw [rQ]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (h _ hv)) (tQ_ne h _ (by omega))

lemma Q_up {σ : ℂ} {V : ℕ} (h : ∀ v ≤ V, (v : ℂ) + σ + 1 ≠ 0) (v : ℕ) (hv : v ≤ V) :
    tQ σ (v + 1) * rQ σ v = 1 := by
  cases v with
  | zero => simp [tQ, rQ]
  | succ v =>
    have h1 := tQ_ne h v (by omega)
    have h2 : ((v + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h3 := h (v + 1) hv
    rw [tQ, rQ]; field_simp

lemma Q_down {σ : ℂ} {V : ℕ} (h : ∀ v ≤ V, (v : ℂ) + σ + 1 ≠ 0) (v : ℕ) (hv : v ≤ V) :
    tQ σ v * rQ σ (v + 1) = (v + 1 : ℕ) * ((v + 1 : ℕ) + σ + 1) := by
  rw [rQ, mul_div_cancel₀ _ (tQ_ne h v (by omega))]

/-- The factor of a target. -/
noncomputable def TT (σ : ℂ) (p : ℤ × ℤ) : ℂ := tP σ ((p.1 + p.2) / 2).toNat * tQ σ ((p.1 - p.2) / 2).toNat
/-- The factor of a source. -/
noncomputable def RR (σ : ℂ) (p : ℤ × ℤ) : ℂ := rP σ ((p.1 + p.2) / 2).toNat * rQ σ ((p.1 - p.2) / 2).toNat

variable (a) in
/-- The links in the gauge. -/
noncomputable def Wg (M : ℤ) (σ : ℂ) (p q : ℤ × ℤ) : ℂ :=
  if p = (q.1 + 2, q.2) then (xl (a 0) (a 1) (q.1 + 2) : ℂ)
  else if p = (q.1 - 2, q.2) then (xl (a 0) (a 1) q.1 : ℂ)
  else if p = (q.1, q.2 - 2) then -(Complex.I * (((a 2 : ℂ) - (M - q.2)) / 2 * (σ - q.2 + 2)))
  else if p = (q.1, q.2 + 2) then Complex.I * (((a 2 : ℂ) + (M - q.2)) / 2 *
    ((σ - q.2 - ((a 2 : ℂ) + (M - q.2)) / 2) * (σ - q.2 + ((a 2 : ℂ) - (M - q.2)) / 2 + 1)) /
        ((σ - q.2) * (σ - q.2 - 1) * (σ - q.2 + 1)))
  else 0

/-- The bounds for the gauge. -/
structure Gd (a : Fin 3 → ℕ) (M : ℤ) (σ : ℂ) (V : ℕ) : Prop where
  u : ∀ u : ℕ, σ - u ≠ 0
  v : ∀ v ≤ V, (v : ℂ) + σ + 1 ≠ 0
  site : ∀ p ∈ sSite a M, ((p.1 - p.2) / 2).toNat ≤ V

lemma TT_ne {σ : ℂ} {V : ℕ} (g : Gd a M σ V) {p : ℤ × ℤ} (hp : p ∈ sSite a M) : TT σ p ≠ 0 :=
  mul_ne_zero (tP_ne g.u _) (tQ_ne g.v _ ((g.site p hp).trans (Nat.le_succ _)))

lemma RR_ne {σ : ℂ} {V : ℕ} (g : Gd a M σ V) {p : ℤ × ℤ} (hp : p ∈ sSite a M) : RR σ p ≠ 0 :=
  mul_ne_zero (rP_ne g.u _) (rQ_ne g.v _ (g.site p hp))

lemma gd_of_off {H : ℂ} (hH : Off a H) {σ : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1) {p₀ : ℤ × ℤ} (hp : p₀ ∈ sSite a M) :
    Gd a M σ (((a 0 + a 1 + a 2 : ℤ) - M) / 2).toNat := by
  obtain ⟨p1, p2, p3, p4⟩ := mem_sSite.1 hp
  rw [mem_pairSite] at p1
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (a 0 + a 1 + a 2 : ℤ) - M = 2 * w :=
    ⟨(((a 0 + a 1 + a 2 : ℤ) - M) / 2).toNat, by omega⟩
  have hw' : (a 0 : ℂ) + a 1 + a 2 - M = 2 * w := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hw
  have hVw : (((a 0 + a 1 + a 2 : ℤ) - M) / 2).toNat = w := by omega
  rw [hVw]
  refine ⟨fun u h => hH (w + 1 + u) ?_, fun v hv h => hH (w - v) ?_, fun p hp => ?_⟩
  · push_cast; linear_combination h - hσ + hw' / 2
  · rw [Nat.cast_sub hv]; push_cast; linear_combination h - hσ + hw' / 2
  · obtain ⟨q1, q2, q3, q4⟩ := mem_sSite.1 hp
    rw [mem_pairSite] at q1
    omega

/-- **The gauge.** -/
theorem Nf_gauge {σ : ℂ} {V : ℕ} (g : Gd a M σ V) {p q : ℤ × ℤ} (hp : p ∈ sSite a M) (hq : q ∈ sSite a M) :
    Nf a M σ p q = 1 / 2 * (TT σ p * RR σ q) * Wg a M σ p q := by
  have hv := g.site q hq
  have hvp := g.site p hp
  obtain ⟨u, v, r, q', e1, e2, e3, e4, e5, e6⟩ := site_nat hq
  obtain ⟨u', v', -, -, f1, f2, -⟩ := site_nat hp
  have cu : ((q.1 : ℂ) + q.2) / 2 = u := by rw [e1, e2]; push_cast; ring
  have cv : ((q.1 : ℂ) - q.2) / 2 = v := by rw [e1, e2]; push_cast; ring
  have nu : ((q.1 + q.2) / 2).toNat = u := by omega
  have nv : ((q.1 - q.2) / 2).toNat = v := by omega
  have nu' : ((p.1 + p.2) / 2).toNat = u' := by omega
  have nv' : ((p.1 - p.2) / 2).toNat = v' := by omega
  rw [nv] at hv
  rw [nv'] at hvp
  have key : TT σ p * RR σ q = (tP σ u' * rP σ u) * (tQ σ v' * rQ σ v) := by
    rw [TT, RR, nu, nv, nu', nv']; ring
  rw [key]
  unfold Nf Wg
  rw [cu, cv]
  by_cases h1 : p = (q.1 + 2, q.2)
  · rw [ite_eq_left h1, ite_eq_left h1]
    have g1 : p.1 = q.1 + 2 := by rw [h1]
    have g2 : p.2 = q.2 := by rw [h1]
    obtain rfl : u' = u + 1 := by omega
    obtain rfl : v' = v + 1 := by omega
    rw [P_up g.u, Q_up g.v _ hv]; ring
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : p = (q.1 - 2, q.2)
  · rw [ite_eq_left h2, ite_eq_left h2]
    have g1 : p.1 = q.1 - 2 := by rw [h2]
    have g2 : p.2 = q.2 := by rw [h2]
    obtain rfl : u = u' + 1 := by omega
    obtain rfl : v = v' + 1 := by omega
    rw [P_down g.u, Q_down g.v _ hvp]; ring
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : p = (q.1, q.2 - 2)
  · rw [ite_eq_left h3, ite_eq_left h3]
    have g1 : p.1 = q.1 := by rw [h3]
    have g2 : p.2 = q.2 - 2 := by rw [h3]
    obtain rfl : u = u' + 1 := by omega
    obtain rfl : v' = v + 1 := by omega
    rw [P_down g.u, Q_up g.v _ hv]; ring
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : p = (q.1, q.2 + 2)
  · rw [ite_eq_left h4, ite_eq_left h4]
    have g1 : p.1 = q.1 := by rw [h4]
    have g2 : p.2 = q.2 + 2 := by rw [h4]
    obtain rfl : u' = u + 1 := by omega
    obtain rfl : v = v' + 1 := by omega
    rw [P_up g.u, Q_down g.v _ hvp]; ring
  · rw [ite_eq_right h4, ite_eq_right h4, mul_zero]

/-! ### Functions on the sources -/

/-- **A function on the sources in the kernel vanishes.** -/
theorem core_zero (hbc : (a 0 + a 1) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1) {D : ℂ} {lo up : ℕ → ℂ}
    {φ : ℤ × ℤ → ℂ} (hφ : ∀ p, φ p ≠ 0 → p ∈ sSite a M ∧ cl p = false)
    (hD : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → (D - 2 * j) ^ 2 - 1 ≠ 0)
    (hs : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → lo j * up j = sY (a 2) D (j + 1))
    (hlo : ∀ j < a 2, -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * j → lo j ≠ 0)
    (heq : ∀ x k : ℤ, (x, k) ∈ sSite a M → cl (x, k) = true → ∀ j : ℕ, k = M - a 2 + 2 * j →
      (xl (a 0) (a 1) x : ℂ) * φ (x - 2, k) + (xl (a 0) (a 1) (x + 2) : ℂ) * φ (x + 2, k) +
        (if j = 0 then 0 else up (j - 1) * φ (x, k - 2)) + lo j * φ (x, k + 2) = 0) : ∀ p, φ p = 0 := by
  have h0 : ∀ x k : ℤ, ¬(((0 ≤ x ∧ x ≤ a 0 + a 1) ∧ (a 0 : ℤ) - a 1 ≤ x ∧ (a 1 : ℤ) - a 0 ≤ x ∧
      (x - a 0 - a 1) % 2 = 0 ∧ (x - k) % 2 = 0 ∧ k ≤ x - 2 ∧ -k ≤ x - 2) ∧ -(a 2 : ℤ) ≤ M - k ∧ M - k ≤ a 2 ∧
      (M - k - a 2) % 2 = 0 ∧ (x - k) / 2 % 2 = 1) → φ (x, k) = 0 := by
    intro x k h
    by_contra hne
    obtain ⟨h1, h2⟩ := hφ _ hne
    rw [mem_sSite, mem_pairSite] at h1
    simp only [cl, decide_eq_false_iff_not] at h2
    exact h (by dsimp only at h1; omega)
  set μ : ℤ := |(a 0 : ℤ) - a 1| with hμ
  have hμ' : (μ = (a 0 : ℤ) - a 1 ∨ μ = (a 1 : ℤ) - a 0) ∧ (a 0 : ℤ) - a 1 ≤ μ ∧ (a 1 : ℤ) - a 0 ≤ μ := by
    refine ⟨?_, le_abs_self _, ?_⟩
    · rcases abs_choice ((a 0 : ℤ) - a 1) with h | h <;> omega
    · have := neg_abs_le ((a 0 : ℤ) - a 1); omega
  obtain ⟨n, hn⟩ : ∃ n, n = min (a 0) (a 1) := ⟨_, rfl⟩
  have hn' : (a 0 : ℤ) + a 1 = μ + 2 * n := by omega
  let f : ℕ → ℕ → ℂ := fun i j => φ (μ + 2 * i, M - a 2 + 2 * j)
  by_cases hpar : (a 0 + a 1 + a 2 + M) % 2 = 0
  swap
  · intro p; exact h0 p.1 p.2 (by omega)
  have hrect : ∀ i j : ℕ, i ≤ n → j ≤ a 2 →
      (if i = 0 then 0 else (xl (a 0) (a 1) (μ + 2 * i) : ℂ) * f (i - 1) j) +
      (xl (a 0) (a 1) (μ + 2 * (i + 1 : ℕ)) : ℂ) * f (i + 1) j +
      (if j = 0 then 0 else up (j - 1) * f i (j - 1)) + lo j * f i (j + 1) = 0 := by
    intro i j hi hj
    have r1 : (if i = 0 then 0 else (xl (a 0) (a 1) (μ + 2 * i) : ℂ) * f (i - 1) j) =
        (xl (a 0) (a 1) (μ + 2 * i) : ℂ) * φ (μ + 2 * i - 2, M - a 2 + 2 * j) := by
      split_ifs with h
      · rw [h0 _ _ (by omega), mul_zero]
      · simp only [f]; rw [show μ + 2 * ((i - 1 : ℕ) : ℤ) = μ + 2 * i - 2 by omega]
    have r2 : (if j = 0 then 0 else up (j - 1) * f i (j - 1)) =
        (if j = 0 then 0 else up (j - 1) * φ (μ + 2 * i, M - a 2 + 2 * j - 2)) := by
      split_ifs with h
      · rfl
      · simp only [f]; rw [show M - a 2 + 2 * ((j - 1 : ℕ) : ℤ) = M - a 2 + 2 * j - 2 by omega]
    rw [r1, r2]
    simp only [f]
    rw [show μ + 2 * ((i + 1 : ℕ) : ℤ) = μ + 2 * i + 2 by push_cast; ring,
      show M - a 2 + 2 * ((j + 1 : ℕ) : ℤ) = M - a 2 + 2 * j + 2 by push_cast; ring]
    by_cases hT : ((μ + 2 * i) - (M - a 2 + 2 * j)) / 2 % 2 = 0
    · by_cases hsite : M - a 2 + 2 * j ≤ μ + 2 * i ∧ -(M - a 2 + 2 * j) ≤ μ + 2 * i
      · refine heq _ _ ?_ ?_ j rfl
        · rw [mem_sSite, mem_pairSite]; dsimp only; omega
        · simp only [cl, decide_eq_true_eq]; exact hT
      · rw [h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega)]; simp
    · rw [h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega), h0 _ _ (by omega)]; simp
  have z1 : ∀ i j, n < i → f i j = 0 := fun i j h => h0 _ _ (by omega)
  have z2 : ∀ i j, a 2 < j → f i j = 0 := fun i j h => h0 _ _ (by omega)
  have hf : ∀ i j, f i j = 0 := by
    by_cases he : -((a 0 : ℤ) + a 1) ≤ M - a 2
    · have hL : ∀ i : ℕ, xl (a 0) (a 1) (μ + 2 * i) = starkLink (n + 1) (|(a 0 : ℝ) - a 1| / 2) i := by
        intro i; rw [hn]; exact pairLink_eq (a 0) (a 1) i
      refine rect_zero (n := n) (a := a 2) (D := D) (lo := lo) (up := up) (m := |(a 0 : ℝ) - a 1| / 2)
        (by omega) (by positivity) (fun i h1 h2 => ?_)
        (fun i hi => hs i hi (by omega)) (fun i hi => hlo i hi (by omega)) z1 z2 (fun i j hi hj => ?_)
      · have := hD (i - 1) (by omega) (by omega)
        rw [Nat.cast_sub h1] at this
        intro h; apply this; rw [← h]; push_cast; ring
      · rw [← hL, ← hL]; exact hrect i j hi hj
    · have : ∀ j i, f i j = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro i
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact h0 _ _ (by omega)
          by_cases h1 : n < i
          · exact z1 _ _ h1
          by_cases h2 : a 2 < j
          · exact z2 _ _ h2
          by_cases h3 : -((a 0 : ℤ) + a 1) ≤ M - a 2 + 2 * (j - 1 : ℕ)
          swap
          · exact h0 _ _ (by omega)
          have h := hrect i (j - 1) (by omega) (by omega)
          rw [ih (j - 1) (by omega), ih (j - 1) (by omega), ih (j - 1 - 1) (by omega), Nat.sub_add_cancel hj] at h
          have h' : lo (j - 1) * f i j = 0 := by simpa using h
          exact (mul_eq_zero.1 h').resolve_left (hlo _ (by omega) h3)
      exact fun i j => this j i
  intro p
  by_cases hp : φ p = 0
  · exact hp
  obtain ⟨h1, -⟩ := hφ p hp
  rw [mem_sSite, mem_pairSite] at h1
  have := hf ((p.1 - μ) / 2).toNat ((p.2 - (M - a 2)) / 2).toNat
  simp only [f] at this
  rw [show μ + 2 * (((p.1 - μ) / 2).toNat : ℤ) = p.1 by omega,
    show M - a 2 + 2 * (((p.2 - (M - a 2)) / 2).toNat : ℤ) = p.2 by omega] at this
  exact this

end PForm

end ThreeSpin
