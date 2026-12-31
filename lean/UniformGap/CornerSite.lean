/-
"A Uniform Volume Gap at Equal Weights", Sections 5 to 8: elementary facts about a site of the lower set
`c.low`, its neighbouring sources, and the weight `W`. Used for Lemmas 6.1 and 6.2 and meant for
Sections 7 and 8 too.
-/
import UniformGap.Diagonal
import UniformGap.CornerReal

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-! ### Coordinates of a site -/

lemma m_le_el {p : ℤ × ℤ} (hp : p ∈ c.sites) : c.m ≤ el p := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := mem_gridSite.1 hp
  have h1' : (c.a₂ : ℝ) - c.a₃ ≤ p.1 := by exact_mod_cast h1
  have h2' : (c.a₃ : ℝ) - c.a₂ ≤ p.1 := by exact_mod_cast h2
  unfold Spins.m el
  have : |(c.a₂ : ℝ) - c.a₃| ≤ p.1 := abs_le.2 ⟨by linarith, h1'⟩
  linarith

lemma n_le_ek {p : ℤ × ℤ} (hp : p ∈ c.sites) : c.n ≤ ek p := by
  obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := mem_gridSite.1 hp
  have h1' : (c.a₄ : ℝ) - c.a₅ ≤ p.2 := by exact_mod_cast h1
  have h2' : (c.a₅ : ℝ) - c.a₄ ≤ p.2 := by exact_mod_cast h2
  unfold Spins.n ek
  have : |(c.a₄ : ℝ) - c.a₅| ≤ p.2 := abs_le.2 ⟨by linarith, h1'⟩
  linarith

/-- The triangle bounds `|d| ≤ J ≤ u`. -/
lemma site_triangle {p : ℤ × ℤ} (hp : p ∈ c.sites) : -c.J ≤ ed p ∧ ed p ≤ c.J ∧ c.J ≤ eu p := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := mem_gridSite.1 hp
  have h1' : (p.1 : ℝ) - p.2 ≤ c.S := by exact_mod_cast h1
  have h2' : (p.2 : ℝ) - p.1 ≤ c.S := by exact_mod_cast h2
  have h3' : (c.S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h3
  unfold ed eu el ek Spins.J
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma ez_eq (p : ℤ × ℤ) : ez p = ex p - 1 / 2 := by unfold ez ex; ring

/-- A source has `u ≥ J + 1`. -/
lemma src_eu {p : ℤ × ℤ} (hp : p ∈ c.src) : p ∈ c.sites ∧ c.J + 1 ≤ eu p := by
  obtain ⟨h, h'⟩ := mem_filter.1 hp
  refine ⟨h, ?_⟩
  obtain ⟨-, -, -, -, h3, h4⟩ := mem_gridSite.1 h
  simp only [gridColour, decide_eq_false_iff_not] at h'
  have h5 : (c.S : ℤ) + 2 ≤ p.1 + p.2 := by omega
  have h5' : (c.S : ℝ) + 2 ≤ p.1 + p.2 := by exact_mod_cast h5
  unfold eu el ek Spins.J
  linarith

/-- The second coordinate is `1` or at least `3/2`. -/
lemma ew_one_or (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : ew p = 1 ∨ 3 / 2 ≤ ew p := by
  have h1 := n_le_ek hp
  have h2 : 1 / 2 ≤ c.n := (pairing_basic hc).2.2.1
  have h3 : (1 : ℝ) ≤ p.2 := by unfold ek at h1; linarith
  have h4 : (1 : ℤ) ≤ p.2 := by exact_mod_cast h3
  rcases h4.eq_or_lt with h | h
  · left; unfold ew ek; rw [← h]; norm_num
  · right
    have h5 : (2 : ℝ) ≤ p.2 := by exact_mod_cast h
    unfold ew ek; linarith

lemma one_le_ew (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : 1 ≤ ew p := by
  rcases ew_one_or hc hp with h | h <;> linarith

lemma three_half_le_ez (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : 3 / 2 ≤ ez p := by
  have h1 := m_le_el hp
  have h2 : 1 ≤ c.m := (pairing_basic hc).2.1
  unfold ez; linarith

/-- The coordinates of a lower input. -/
lemma low_facts (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    i ∈ c.sites ∧ ex i ≤ c.A ∧ 0 ≤ c.del i ∧ c.del i = c.A - ex i ∧ c.m + 1 ≤ ex i ∧
      c.n + 1 / 2 ≤ ew i ∧ 1 ≤ ew i ∧ 1 ≤ ex i + ew i - c.h ∧ ed i ≤ c.J - 1 ∧
      ed i = ex i - ew i - 1 / 2 ∧ -c.J ≤ ed i := by
  classical
  simp only [Spins.low, mem_filter] at hi
  obtain ⟨h1, h2, h3⟩ := hi
  have hs : i ∈ c.sites := (mem_filter.1 h1).1
  obtain ⟨t1, t2, t3⟩ := site_triangle hs
  have hm := m_le_el hs
  have hn := n_le_ek hs
  have hw := one_le_ew hc hs
  refine ⟨hs, ?_⟩
  simp only [Spins.del, Spins.A, Spins.h, ex, ew, ez, ed, eu] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma one_le_h (hc : c.Pairing) : 1 ≤ c.h := by
  have := (pairing_basic hc).2.2.2.2.2.1
  unfold Spins.h; linarith

/-! ### Neighbours -/

/-- The neighbour cost is bounded by a bound at the neighbouring sources. -/
lemma nbrCost_le {f : ℤ × ℤ → ℝ} {i : ℤ × ℤ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ j ∈ c.src, |el j - el i| ≤ 1 → |ek j - ek i| ≤ 1 → |eu j - eu i| ≤ 1 → -f j ≤ R) :
    c.nbrCost f i ≤ R := by
  have key : ∀ j : ℤ × ℤ, |el j - el i| ≤ 1 → |ek j - ek i| ≤ 1 → |eu j - eu i| ≤ 1 →
      (if j ∈ c.src then max 0 (-f j) else 0) ≤ R := by
    intro j h1 h2 h3
    split_ifs with hj
    · exact max_le hR (h j hj h1 h2 h3)
    · exact hR
  unfold Spins.nbrCost
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> apply key <;>
    simp only [eu, el, ek] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

lemma nbrCost_nonneg (f : ℤ × ℤ → ℝ) (i : ℤ × ℤ) : 0 ≤ c.nbrCost f i := by
  unfold Spins.nbrCost
  refine le_max_of_le_left (le_max_of_le_left ?_)
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- Without the simultaneous addition `N_i` is the cost of the base coefficients. -/
lemma N_eq_N₀ (h : ¬ c.ShiftCond) (i : ℤ × ℤ) : c.N i = c.N₀ i := by
  have hs : c.shift = 0 := by unfold Spins.shift; simp [h]
  have h1 : c.WP = c.W₀ := by
    funext p
    simp only [Spins.WP, Spins.W₀, Spins.W, Spins.alphaP, Spins.betaP, hs, add_zero]
  unfold Spins.N Spins.N₀
  rw [h1]

/-! ### The weight -/

/-- The weight through `𝒟`, `X`, `Y` and the centred averages and slopes of the coefficients. -/
lemma two_W (α β : ℝ → ℝ) (p : ℤ × ℤ) :
    2 * c.W α β p =
      -((α (eu p + 1) - α (eu p - 1)) / 2 + (β (ed p + 1) - β (ed p - 1)) / 2) * c.DD p -
        ((α (eu p + 1) + α (eu p - 1)) / 2 + (β (ed p + 1) + β (ed p - 1)) / 2) * c.X p +
        ((α (eu p + 1) + α (eu p - 1)) / 2 - (β (ed p + 1) + β (ed p - 1)) / 2) * c.Y p := by
  unfold Spins.W Spins.DD Spins.X Spins.Y
  ring

/-- Subtracting `F` from `β` adds `(f' 𝒟 + f (X + Y)) / 2` to the weight, `f` and `f'` the centred
average and slope of `F`. -/
lemma W_sub_beta (α β F : ℝ → ℝ) (p : ℤ × ℤ) :
    c.W α (fun d => β d - F d) p = c.W α β p +
      ((F (ed p + 1) - F (ed p - 1)) / 2 * c.DD p +
        (F (ed p + 1) + F (ed p - 1)) / 2 * (c.X p + c.Y p)) / 2 := by
  unfold Spins.W Spins.DD Spins.X Spins.Y
  ring

/-- `X ≥ 0` below the cut. -/
lemma X_nonneg (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) : 0 ≤ c.X i := by
  obtain ⟨hs, -, h2, -⟩ := low_facts hc hi
  rw [X_eq_profile hc hs]
  exact profile_nonneg (by linarith [three_half_le_ez hc hs]) (by unfold Spins.del at h2; linarith)

lemma one_le_Q (hc : c.Pairing) : 1 ≤ c.Q := by
  have hn : 1 / 2 ≤ c.n := (pairing_basic hc).2.2.1
  have hb : c.n ≤ c.b := by
    unfold Spins.n Spins.b
    have h4 : (0 : ℝ) ≤ c.a₄ := by positivity
    have h5 : (0 : ℝ) ≤ c.a₅ := by positivity
    have : |(c.a₄ : ℝ) - c.a₅| ≤ c.a₄ + c.a₅ := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  exact (root_spec (mul_nonneg (by nlinarith) (by nlinarith))).1

/-- `Y ≥ -w`. -/
lemma neg_ew_le_Y (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : -ew p ≤ c.Y p := by
  rcases Y_eq_profile hc hp with ⟨h1, h2⟩ | ⟨h1, -, -, h2⟩
  · rw [h2]; exact neg_le_profile h1 (one_le_Q hc)
  · linarith

/-- The second coordinate of `𝒟`, equation (23) on both kinds of sites. -/
lemma second_coord_ge (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    (ew p - c.Q ^ 2 / ew p) ^ 2 - 1 ≤ 2 * (ew p ^ 2 - c.Q ^ 2) + ew p * c.Y p := by
  rcases Y_eq_profile hc hp with ⟨h1, h2⟩ | ⟨h1, -, h3, h2⟩
  · rw [h2]
    rcases ew_one_or hc hp with h | h
    · linarith
    · exact second_ge h
  · rw [h1, h3]; linarith

/-- `ρ ≥ (x + h)/2` at a lower input, and equation (5) with a lower bound for the minimum. -/
lemma low_rho_ge (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) {t : ℝ} (h1 : t ≤ ex i) (h2 : t ≤ ew i)
    (h3 : t ≤ c.h) : 1 / 2 * (ex i + c.h) * √t ≤ c.rho i := by
  obtain ⟨hs, -, -, -, h4, -⟩ := low_facts hc hi
  have hm := (pairing_basic hc).2.1
  have hh := one_le_h hc
  refine le_trans ?_ (rho_lower c hc.S_pos hs)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_min h1 (le_min h2 h3))) (by linarith)

end UniformGap
