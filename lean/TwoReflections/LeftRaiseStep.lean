/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: from the level `J` to the level `J + 1` (`Lev.next`).

In the raised value the leading terms cancel in pairs along two diagonals. What remains is a difference along a diagonal, which `Lev.diff` gives, and a
term `(J + 1) / (2 N)`. So the raised profile is `(1 - X²)` times the old one, and the two waves are multiplied by `J + 1 + x` and `J + 1 - x`.
-/
import TwoReflections.LeftDiffNorth
import TwoReflections.LeftEdgeRaise
import TwoReflections.LeftLowRaise

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

lemma exp2_add {F F' : ℝ → ℝ} {a b a' b' : ℝ} (h : Expand.Exp2 F a b) (h' : Expand.Exp2 F' a' b') : Expand.Exp2 (fun u => F u + F' u) (a + a') (b + b') := by
  obtain ⟨C, u₀, h0, h1, h2⟩ := h
  obtain ⟨C', u₀', h0', h1', h2'⟩ := h'
  refine ⟨C + C', max u₀ u₀', by positivity, h1.trans (le_max_left _ _), fun u hu => ?_⟩
  have q := h2 u ((le_max_left _ _).trans hu)
  have q' := h2' u ((le_max_right _ _).trans hu)
  rw [show F u + F' u - (a + a') - (b + b') / u = (F u - a - b / u) + (F' u - a' - b' / u) by ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add q q')

/-- The two coefficients of one diagonal, for the pairs east and south, or north and west. -/
lemma pair_coef (a b a' b' : ℝ) (κ : ℤ) (J : ℝ) (h : (a - b) - (a' - b') - 2 * κ = -2 * (J + 1)) :
    (∃ e, Expand.Exp2 (fun u => (u + a) / (u + b) * ((u + 1) / (u + 2)) ^ κ * (1 / 2)) (1 / 2) e) ∧
      Expand.Exp2 (fun u => (u + a) / (u + b) * ((u + 1) / (u + 2)) ^ κ * (1 / 2) + (u + a') / (u + b') * ((u + 1) / (u + 0)) ^ κ * (-1 / 2)) 0 (-(J + 1)) := by
  have h1 := ((Expand.exp2_lin a b).mul (Expand.exp2_zpow 1 2 κ)).mul (Expand.exp2_const (1 / 2))
  have h2 := ((Expand.exp2_lin a' b').mul (Expand.exp2_zpow 1 0 κ)).mul (Expand.exp2_const (-1 / 2))
  exact ⟨⟨_, h1.congr (fun _ => rfl) (by ring) rfl⟩, (exp2_add h1 h2).congr (fun _ => rfl) (by ring) (by linear_combination h / 2)⟩

/-- One pair: two values on the same diagonal with coefficients that nearly cancel. -/
theorem pair_app (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : (dn - S) % 2 = 0) (hκ : 2 * κ = S + 4 + 2 * m + dn) (h : Lev S R m dn κ P G α β) (j : ℕ)
    {f f' : ℝ → ℝ} {b c : ℝ} (hf : ∃ b', Expand.Exp2 f (1 / 2) b') (hf' : Expand.Exp2 (fun u => f u + f' u) 0 b) :
    App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * ((f (2 * (z.2 : ℝ) + c) : ℂ) * qf S κ G j (z.1, z.2 + 1) + (f' (2 * (z.2 : ℝ) + c) : ℂ) * qf S κ G j z)) fun z =>
      1 / 2 * dd S R α β j z + (b / 2 : ℝ) * (pr S R j * ww α β j z) := by
  obtain ⟨b', hf⟩ := hf
  have A := ((app_exp (P := P) hf c).1.mul (h.diff hS hRS hR hpar hκ j)).add ((app_exp (P := P) hf' c).2.mul (h.exp j))
  refine A.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · push_cast; ring
  · push_cast; ring

/-- The raised family. -/
noncomputable def raiseG (S : ℕ) (m dn : ℤ) (G : ℝ → Fun) : ℝ → Fun := fun p => cut (S + 2) m dn (raise (off S) m (dn / 2) (G p))

/-- The factors of the two waves. -/
noncomputable def nextA (S : ℕ) (α : ℝ → ℂ) : ℝ → ℂ := fun p => -(1 / 2) * (S / 2 + 1 + p * I) * α p
noncomputable def nextB (S : ℕ) (β : ℝ → ℂ) : ℝ → ℂ := fun p => -(1 / 2) * (S / 2 + 1 - p * I) * β p

/-- At a late site the cut is not seen. -/
lemma raise_late {g : Fun} (hpar : (dn - S) % 2 = 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) {i k : ℤ} (hi : |m| + |dn| + S + 2 ≤ i) (hk : |m| + |dn| + S + 2 ≤ k) :
    cut (S + 2) m dn (raise (off S) m (dn / 2) g) i k = raise (off S) m (dn / 2) g i k := by
  by_cases h : OnGrid (S + 2) m dn i k
  · exact cut_on h
  · rw [cut_off h]
    have h1 := abs_nonneg m
    have h2 := abs_nonneg dn
    have far : (S : ℤ) + 2 < |2 * i - (2 * k + S % 2)| := by
      by_contra h3
      refine h ⟨by omega, by push_cast; omega, ?_, by push_cast; omega⟩
      push_cast
      rw [Int.add_emod_right]
      exact not_lt.1 h3
    have z : ∀ i' k', |2 * i' - (2 * k' + S % 2) - (2 * i - (2 * k + S % 2))| ≤ 2 → g i' k' = 0 := fun i' k' h4 => hs _ _ fun h5 => by
      have h6 := h5.2.2.1
      grind
    rw [raise, z (i - 1) k (by grind), z (i + 1) k (by grind), z i (k - 1) (by grind), z i (k + 1) (by grind)]
    ring

/-- The lowering operator on the raised function. -/
lemma low_late {g : Fun} {x : ℂ} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) {i k : ℤ} (hi : |m| + |dn| + S + 3 ≤ i) (hk : |m| + |dn| + S + 3 ≤ k) :
    lower' (off S) (S / 2 + 1) m (dn / 2) (cut (S + 2) m dn (raise (off S) m (dn / 2) g)) i k =
      ((S + 2 : ℂ) ^ 2 - R ^ 2) * ((S / 2 + 1) ^ 2 - x ^ 2) * g i k := by
  have h1 := abs_nonneg m
  have h2 := abs_nonneg dn
  have c : ∀ i' k', i - 1 ≤ i' → k - 1 ≤ k' → cut (S + 2) m dn (raise (off S) m (dn / 2) g) i' k' = raise (off S) m (dn / 2) g i' k' := fun i' k' a b =>
    raise_late hpar h.support (by omega) (by omega)
  have ne : ∀ c : ℤ, -4 ≤ c → 2 * (off S + k) + c ≠ 0 := fun c hc h0 => by
    rw [snd_eq (S := S) (k := k) rfl] at h0
    have : ((2 * k + S % 2 + c : ℤ) : ℂ) = 0 := by push_cast at h0 ⊢; linear_combination h0
    have := Int.cast_eq_zero.1 this
    omega
  have L := low_raise (J := S / 2) (m := m) (n := dn / 2) (off S) g i k (by exact_mod_cast ne 1 (by norm_num)) (by have := ne (-1) (by norm_num); push_cast at this; rwa [← sub_eq_add_neg] at this)
    (by exact_mod_cast ne 3 (by norm_num))
  have M : ∀ i' k', i - 1 ≤ i' → k - 1 ≤ k' → opM (off S) (S / 2) m (dn / 2) g i' k' = R * x * g i' k' := fun i' k' a b => (late_eq hpar h (by omega) (by omega)).1
  have MM : opM (off S) (S / 2) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i k = R * x * (R * x * g i k) := by
    rw [← M i k (by omega) (by omega)]
    conv_lhs => rw [opM]
    rw [M (i - 1) k (by omega) (by omega), M (i + 1) k (by omega) (by omega), M i (k - 1) (by omega) (by omega), M i (k + 1) (by omega) (by omega), opM]
    ring
  rw [lower'] at L ⊢
  rw [c (i - 1) k (by omega) (by omega), c (i + 1) k (by omega) (by omega), c i (k - 1) (by omega) (by omega), c i (k + 1) (by omega) (by omega), L, MM,
    (late_eq hpar h (by omega) (by omega)).2]
  ring

end TwoReflections.Left
