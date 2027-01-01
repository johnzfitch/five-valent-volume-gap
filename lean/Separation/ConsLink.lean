/-
The forward half of "Completeness of Separation": the second order operator `Q` of the grid tends to a differential operator. This file: the limits of the weights and of the
differences, along sequences of points.
-/
import HalfStrip.SamplingLimit

namespace Separation.Cons

open Filter Topology HalfStrip.Sampling UniformGap

/-- The parameters of a sequence of grids. -/
structure Par (K a b : ℕ → ℝ) (lam c : ℝ) : Prop where
  c0 : 0 < c
  K0 : ∀ k, 0 < K k
  a0 : ∀ k, 0 < a k
  hK : Tendsto K atTop atTop
  ha : Tendsto a atTop atTop
  hb : ∀ k, b k = a k - lam / 2
  hKa : Tendsto (fun k => K k ^ 2 / a k) atTop (𝓝 (c ^ 2))

/-- The weight of a link of `Q` without the last root. -/
noncomputable def lk (K a b m n L M : ℝ) : ℝ := K ^ 2 / a ^ 2 * (√(linkSq a m L) * √(linkSq b n M))

/-- The constant of the weight. -/
noncomputable def kap (m n lam c l r : ℝ) : ℝ :=
  c ^ 2 / 2 * (((1 - 4 * m ^ 2) / (16 * (l ^ 2 * c ^ 2)) - l ^ 2 * c ^ 2 / 4) + ((1 - 4 * n ^ 2) / (16 * (r ^ 2 * c ^ 2)) - r ^ 2 * c ^ 2 / 4)) - lam * c ^ 2 / 8

variable {K a b : ℕ → ℝ} {lam c m n : ℝ} (hp : Par K a b lam c)
include hp

lemma inv_lim : Tendsto (fun k => (a k)⁻¹) atTop (𝓝 0) := hp.ha.inv_tendsto_atTop

lemma b_lim : Tendsto b atTop atTop := by
  have := tendsto_atTop_add_const_right atTop (-(lam / 2)) hp.ha
  exact this.congr fun k => by rw [hp.hb]; ring

lemma Kb_lim : Tendsto (fun k => K k ^ 2 / b k) atTop (𝓝 (c ^ 2)) := by
  have h1 := hp.hKa.div (((inv_lim hp).const_mul (lam / 2)).const_sub 1) (by norm_num)
  rw [mul_zero, sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [(b_lim hp).eventually_gt_atTop 0] with k hk
  have := hp.a0 k
  rw [hp.hb] at hk ⊢
  simp only [Pi.div_apply]
  field_simp

/-- The limit of the weight. -/
theorem lk_lim {L M : ℕ → ℝ} {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hL : Tendsto (fun k => L k / K k) atTop (𝓝 l)) (hM : Tendsto (fun k => M k / K k) atTop (𝓝 r)) :
    Tendsto (fun k => lk (K k) (a k) (b k) m n (L k) (M k) - K k ^ 2 / 4) atTop (𝓝 (kap m n lam c l r)) := by
  have h1 := link_lim (n := m) hp.c0 hp.hK hp.ha hp.hKa hl hL
  have h2 := link_lim (n := n) hp.c0 hp.hK (b_lim hp) (Kb_lim hp) hr hM
  have h3 := hp.hKa.mul ((((h1.div_const 2).mul (((inv_lim hp).const_mul (lam / 2)).const_sub 1)).add (h2.div_const 2)).add (((inv_lim hp).mul (h1.mul h2))) |>.sub_const (lam / 8))
  refine (h3.congr fun k => ?_).trans (le_of_eq ?_)
  · have := hp.a0 k
    unfold lk
    generalize √(linkSq (a k) m (L k)) = u
    generalize √(linkSq (b k) n (M k)) = v
    rw [hp.hb]
    field_simp
    ring
  · congr 1; unfold kap; ring

omit hp in
/-- The last root. -/
theorem root_lim {R w : ℕ → ℝ} {w₀ r : ℝ} (hK : Tendsto K atTop atTop) (hw₀ : 0 < w₀) (hw : Tendsto w atTop (𝓝 w₀))
    (hR : Tendsto (fun k => K k ^ 2 * (R k - w k ^ 2)) atTop (𝓝 r)) :
    Tendsto (fun k => √(R k)) atTop (𝓝 w₀) ∧ Tendsto (fun k => K k ^ 2 * (√(R k) - w k)) atTop (𝓝 (r / (2 * w₀))) := by
  have h1 : Tendsto R atTop (𝓝 (w₀ ^ 2)) := by
    have h2 : Tendsto (fun k => (K k ^ 2)⁻¹) atTop (𝓝 0) := ((tendsto_pow_atTop two_ne_zero).comp hK).inv_tendsto_atTop
    have h3 := (h2.mul hR).add (hw.pow 2)
    rw [zero_mul, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with k hk
    field_simp; ring
  have h2 : Tendsto (fun k => √(R k)) atTop (𝓝 w₀) := by
    have := h1.sqrt; rwa [Real.sqrt_sq hw₀.le] at this
  refine ⟨h2, ?_⟩
  have h3 := hR.div (h2.add hw) (by positivity)
  rw [← two_mul] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_const_lt (pow_pos hw₀ 2), hw.eventually_const_lt hw₀] with k h4 h5
  have h6 := Real.sq_sqrt h4.le
  have h7 : 0 < √(R k) + w k := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff h7.ne']
  linear_combination -K k ^ 2 * h6

/-- The whole weight. -/
theorem weight_lim {V R w : ℕ → ℝ} {w₀ r κ : ℝ} (hw₀ : 0 < w₀) (hw : Tendsto w atTop (𝓝 w₀)) (hR : Tendsto (fun k => K k ^ 2 * (R k - w k ^ 2)) atTop (𝓝 r))
    (hV : Tendsto (fun k => V k - K k ^ 2 / 4) atTop (𝓝 κ)) :
    Tendsto (fun k => V k * √(R k) - K k ^ 2 / 4 * w k) atTop (𝓝 (κ * w₀ + r / (8 * w₀))) := by
  obtain ⟨h1, h2⟩ := root_lim hp.hK hw₀ hw hR
  refine (((hV.mul h1).add (h2.div_const 4)).congr fun k => ?_).trans (le_of_eq ?_)
  · ring
  · congr 2; field_simp; ring

omit hp in
/-- A second difference is a second derivative at a point near by. -/
theorem second_diff {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, |y - x| ≤ δ ∧ g (x + δ) + g (x - δ) - 2 * g x = δ ^ 2 * g'' y := by
  have e1 : ∀ u, HasDerivAt (fun u => g (u + δ) - g u) (g' (u + δ) - g' u) u := fun u => ((h1 (u + δ)).comp_add_const u δ).sub (h1 u)
  obtain ⟨u, hu, e2⟩ := exists_hasDerivAt_eq_slope _ _ (show x - δ < x by linarith) (fun u _ => (e1 u).continuousAt.continuousWithinAt) fun u _ => e1 u
  obtain ⟨y, hy, e3⟩ := exists_hasDerivAt_eq_slope _ _ (show u < u + δ by linarith) (fun u _ => (h2 u).continuousAt.continuousWithinAt) fun u _ => h2 u
  refine ⟨y, abs_le.2 ⟨by linarith [hy.1, hu.1], by linarith [hy.2, hu.2]⟩, ?_⟩
  rw [eq_div_iff (by linarith)] at e2 e3
  simp only [sub_add_cancel] at e2
  have : g'' y * δ = g' (u + δ) - g' u := by rw [← e3]; ring
  rw [← this] at e2
  linear_combination -e2

omit hp in
/-- A first difference. -/
theorem first_diff {g g' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, |y - x| ≤ δ ∧ g (x + δ) - g (x - δ) = 2 * δ * g' y := by
  obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_slope _ _ (show x - δ < x + δ by linarith) (fun u _ => (h1 u).continuousAt.continuousWithinAt) fun u _ => h1 u
  refine ⟨y, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [eq_div_iff (by linarith)] at e
  linear_combination -e

omit hp in
/-- The central difference with a quadratic weight `w = α + ε x²`, `ε = ± 1`: the values `G k` depend on the index. -/
theorem central_lim {g g' g'' : ℕ → ℝ → ℝ} {x : ℕ → ℝ} {x₀ v v' v'' α ε : ℝ} (h1 : ∀ k x, HasDerivAt (g k) (g' k x) x) (h2 : ∀ k x, HasDerivAt (g' k) (g'' k x) x)
    (hK : Tendsto K atTop atTop) (hx : Tendsto x atTop (𝓝 x₀)) (hv : ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x₀) → Tendsto (fun k => g k (y k)) atTop (𝓝 v))
    (hv' : ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x₀) → Tendsto (fun k => g' k (y k)) atTop (𝓝 v'))
    (hv'' : ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x₀) → Tendsto (fun k => g'' k (y k)) atTop (𝓝 v'')) :
    Tendsto (fun k => K k ^ 2 / 4 * ((α + ε * (x k + 1 / K k) ^ 2) * g k (x k + 2 / K k) + (α + ε * (x k - 1 / K k) ^ 2) * g k (x k - 2 / K k) - 2 * (α + ε * x k ^ 2) * g k (x k))) atTop
      (𝓝 ((α + ε * x₀ ^ 2) * v'' + 2 * ε * x₀ * v' + ε / 2 * v)) := by
  have hd : Tendsto (fun k => 2 / K k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hK
  have key : ∀ y : ℕ → ℝ, (∀ᶠ k in atTop, |y k - x k| ≤ 2 / K k) → Tendsto y atTop (𝓝 x₀) := fun y hy => by
    have : Tendsto (fun k => y k - x k) atTop (𝓝 0) := squeeze_zero_norm' hy hd
    simpa using this.add hx
  have hch : ∀ k, ∃ y z, 0 < K k → (|y - x k| ≤ 2 / K k ∧ g k (x k + 2 / K k) + g k (x k - 2 / K k) - 2 * g k (x k) = (2 / K k) ^ 2 * g'' k y) ∧
      |z - x k| ≤ 2 / K k ∧ g k (x k + 2 / K k) - g k (x k - 2 / K k) = 2 * (2 / K k) * g' k z := fun k => by
    by_cases hk : 0 < K k
    · have hk' : 0 < 2 / K k := by positivity
      obtain ⟨y, hy⟩ := second_diff (h1 k) (h2 k) (x k) hk'
      obtain ⟨z, hz⟩ := first_diff (h1 k) (x k) hk'
      exact ⟨y, z, fun _ => ⟨hy, hz⟩⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose y z hyz using hch
  have hK0 := hK.eventually_gt_atTop 0
  have l1 := hv'' y (key y (hK0.mono fun k hk => (hyz k hk).1.1))
  have l2 := hv' z (key z (hK0.mono fun k hk => (hyz k hk).2.1))
  have l3 := hv (fun k => x k + 2 / K k) (by simpa using hx.add hd)
  have l4 := hv (fun k => x k - 2 / K k) (by simpa using hx.sub hd)
  have l5 := (((hx.pow 2).const_mul ε).const_add α).mul l1 |>.add ((hx.const_mul (2 * ε)).mul l2) |>.add ((l3.add l4).const_mul (ε / 4))
  refine (l5.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [hK0] with k hk
    obtain ⟨⟨-, e1⟩, -, e2⟩ := hyz k hk
    have e1' : g'' k (y k) = K k ^ 2 / 4 * (g k (x k + 2 / K k) + g k (x k - 2 / K k) - 2 * g k (x k)) := by rw [e1]; field_simp; ring
    have e2' : g' k (z k) = K k / 4 * (g k (x k + 2 / K k) - g k (x k - 2 / K k)) := by rw [e2]; field_simp; ring
    rw [e1', e2']
    field_simp
    ring
  · congr 1; ring

end Separation.Cons
