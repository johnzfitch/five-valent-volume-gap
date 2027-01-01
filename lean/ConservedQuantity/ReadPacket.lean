/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the scalar products of a packet with a wave error, and with an eigenvector whose wave has another leg
spin.
-/
import ConservedQuantity.ReadWave

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- The packet as a vector. -/
noncomputable def pv (S x y z w R₁ : ℕ) (k : ℝ → ℂ) (R p : ℝ) : EuclideanSpace ℂ (gridSite S x y z w) := vec fun s => pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) s

/-- A profile of a packet with the bound `B`. -/
structure Prof (k : ℝ → ℂ) (B : ℝ) : Prop where
  deriv : ∃ k' : ℝ → ℂ, (∀ x, HasDerivAt k (k' x) x) ∧ ∀ x, ‖k' x‖ ≤ B
  bound : ∀ x, ‖k x‖ ≤ B
  zero : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0

theorem Prof.nonneg {k : ℝ → ℂ} {B : ℝ} (h : Prof k B) : 0 ≤ B := (norm_nonneg _).trans (h.bound 0)

theorem pv_zero {R₁ : ℕ} {k : ℝ → ℂ} {B R p : ℝ} (hk : Prof k B) (hS : 0 < S) (hR : 1 ≤ R) (s : gridSite S x y z w) (h : ¬win R s) :
    pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) s = 0 := by
  obtain ⟨W, -, hW⟩ := col_bound S R₁
  refine (pack_window (R := R) (p := p) (o := col S R₁ 1) hk.zero hS hR hk.bound (hW 1 (by norm_num))).1 s s.2 ?_
  unfold win at h
  rw [not_and_or, not_le, not_le] at h
  rcases h with h | h
  · left; linarith
  · right; linarith

/-- The norm of a packet. -/
theorem pv_norm (hS : 0 < S) (hn : dn % 2 = S % 2) (R₁ : ℕ) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R →
    5 * R ≤ secondSmallest x y z w + 1 → ∀ (k : ℝ → ℂ) (B p : ℝ), Prof k B → ‖pv S x y z w R₁ k R p‖ ≤ K * B := by
  obtain ⟨W, hW0, hW⟩ := col_bound S R₁
  obtain ⟨C₀, h0, h⟩ := window_sum (m := m) (lam := lam) hS hn
  refine ⟨W * √(8 * (S + 1)), C₀, by positivity, h0, fun x y z w hp R hR hRM k B p hk => ?_⟩
  have hB := hk.nonneg
  have h1 := pack_window (x := x) (y := y) (z := z) (w := w) (R := R) (p := p) (o := col S R₁ 1) hk.zero hS (by linarith) hk.bound (hW 1 (by norm_num))
  have h2 := sum_window (T := √(8 * (S + 1))) (X := B * W) (R := R) hS ((h x y z w hp R hR hRM).trans_eq (Real.sq_sqrt (by positivity)).symm)
    (a := fun s : gridSite S x y z w => pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) s) (fun s hs => pv_zero hk hS (by linarith) s hs) fun s _ => h1.2 s s.2
  refine (norm_vec_le (by positivity) h2).trans (le_of_eq (by ring))

/-- The explicit wave with real links. -/
theorem gv_flat (hS : 0 < S) (R₁ : ℕ) (p : ℝ) {M : ℝ} (hM : 0 < M) : (gv fun s : gridSite S x y z w => TwoReflections.Mode.flat S R₁ lam p M s) =
    vec fun s : gridSite S x y z w => wave S R₁ p (alphaW S R₁ lam p M) (betaW p M) s := by
  unfold gv
  exact congrArg _ (funext fun s => flat_wave hS R₁ lam p hM s.2)

/-- A packet is almost orthogonal to an explicit wave with another leg spin. -/
theorem pv_other (hS : 0 < S) (hn : dn % 2 = S % 2) {R₁ R₂ : ℕ} (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) (hRS' : R₂ ≤ S) (hR₂ : R₂ % 2 = S % 2) (hne : R₁ ≠ R₂) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → ∀ R : ℝ, C₀ ≤ R → 5 * R ≤ M →
      ∀ (k : ℝ → ℂ) (B : ℝ), Prof k B → ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ p' ∈ Set.Ioo (0 : ℝ) 1,
        ‖inner ℂ (pv S x y z w R₁ k R p) (gv fun s => TwoReflections.Mode.flat S R₂ lam p' M s)‖ ≤ K * B / R := by
  obtain ⟨K, C₀, h0, h1, h⟩ := pair_ne (m := m) (lam := lam) hS hn hR0 hRS hR₁ hRS' hR₂ hne
  refine ⟨K, C₀, h0, h1, fun x y z w hp M hM R hR hRM k B hk p hp1 p' hp1' => ?_⟩
  obtain ⟨k', d1, d2⟩ := hk.deriv
  have hM0 : 0 < M := by linarith
  rw [gv_flat hS R₂ p' hM0, pv, inner_vec]
  have := h x y z w hp R hR (hM ▸ hRM) k k' B d1 hk.bound d2 hk.zero p ⟨by linarith [hp1.1], hp1.2.le⟩ p' ⟨by linarith [hp1'.1], hp1'.2.le⟩ (alphaW S R₂ lam p' M) (betaW p' M)
    (norm_alphaW S R₂ lam hp1'.1 M).le (norm_betaW p' M).le
  rw [← sum_coe_sort] at this
  exact this

end ConservedQuantity.Read
