/-
"Two Reflections at Fixed Common Spin", the low levels, part 19: families of vectors `F` with `A² F = σ² F`, `σ log M / (2M) → X`, along an ultrafilter on the
outer spins; the limits of their amplitudes and of their pairings.
-/
import TwoReflections.LowOsc
import TwoReflections.LowTail
import TwoReflections.LowPair
import TwoReflections.LowSites

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology Count HalfStrip

variable {S m dn : ℕ} {lam : ℤ} {U : Ultrafilter Quad}

/-- The sites. -/
abbrev Gr (S : ℕ) (o : Quad) : Finset (ℤ × ℤ) := gridSite S o.1 o.2.1 o.2.2.1 o.2.2.2

/-- The matrix. -/
noncomputable abbrev Ma (S : ℕ) (o : Quad) : Matrix (Gr S o) (Gr S o) ℝ := gridMatrix 2 2 S o.1 o.2.1 o.2.2.1 o.2.2.2

lemma Ma_symm (S : ℕ) (o : Quad) (i j : Gr S o) : Ma S o i j = Ma S o j i := by
  have := (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := o.1) (a₃ := o.2.1) (a₄ := o.2.2.1) (a₅ := o.2.2.2)).apply j i; rwa [star_trivial] at this

/-- A family of vectors with `‖F‖² = log M`. -/
structure Fam (S : ℕ) (U : Ultrafilter Quad) (F : Quad → ℤ × ℤ → ℝ) (σ : Quad → ℝ) (X : ℝ) : Prop where
  src : ∀ᶠ o in (U : Filter Quad), IsSrc S o.1 o.2.1 o.2.2.1 o.2.2.2 (F o)
  norm : ∀ᶠ o in (U : Filter Quad), ∑ q : Gr S o, F o q.1 ^ 2 = log (size o)
  pos : ∀ᶠ o in (U : Filter Quad), 0 ≤ σ o
  eig : ∀ᶠ o in (U : Filter Quad), ∀ s : Gr S o, ∑ t : Gr S o, Ma S o s t *
    ∑ u : Gr S o, Ma S o t u * F o u.1 = σ o ^ 2 * F o s.1
  lim : Tendsto (fun o => σ o / (2 * size o) * log (size o)) U (𝓝 X)

/-- The row `M / 2`. -/
noncomputable def Ko (S : ℕ) (o : Quad) : ℕ := ⌈size o / 2 - S / 4 - 1⌉₊

/-- A row above the grid. -/
noncomputable def No (o : Quad) : ℕ := ⌊3 * size o⌋₊

lemma lt_Ko {o : Quad} {k : ℕ} (h : k < Ko S o) : rk S k ≤ size o / 2 := by
  have := Nat.lt_ceil.1 h
  unfold rk; linarith

lemma size_lim (hU : ↑U ≤ patt m dn lam) : Tendsto size U atTop :=
  (tendsto_exp_atTop.comp (tendsto_len.mono_left hU)).congr fun o => exp_log (size_pos o)

lemma Ko_facts (S : ℕ) (hU : ↑U ≤ patt m dn lam) : (∀ᶠ o in (U : Filter Quad), size o / 2 ≤ rk S (Ko S o) ∧ rk S (Ko S o) ≤ size o) ∧ ∀ᶠ o in (U : Filter Quad), Ko S o ≤ No o := by
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have h : ∀ᶠ o in (U : Filter Quad), size o / 2 ≤ rk S (Ko S o) ∧ rk S (Ko S o) ≤ size o := by
    filter_upwards [(size_lim hU).eventually_ge_atTop (S + 4)] with o h
    have h1 := Nat.le_ceil (size o / 2 - S / 4 - 1)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ size o / 2 - S / 4 - 1 by linarith)
    unfold rk Ko; exact ⟨by linarith, by linarith⟩
  refine ⟨h, ?_⟩
  filter_upwards [h] with o h1
  refine Nat.le_floor ?_
  have := rk_ge S (Ko S o); linarith [size_pos o, h1.2]

lemma patt_ev (hU : ↑U ≤ patt m dn lam) : ∀ᶠ o in (U : Filter Quad), HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 := by
    have h : ∀ᶠ o in patt m dn lam, HalfStrip.HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 := eventually_patt.2 ⟨0, fun _ _ _ _ h _ => h⟩
    exact h.filter_mono hU

/-- The size of the pattern. -/
noncomputable def Do (S m dn : ℕ) (lam : ℤ) : ℝ := S + 2 * m + 2 * dn + |(lam : ℝ)| + 1

lemma Do_one (S m dn : ℕ) (lam : ℤ) : 1 ≤ Do S m dn lam := by
  unfold Do; linarith [abs_nonneg (lam : ℝ), (Nat.cast_nonneg S : (0 : ℝ) ≤ S), (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg dn : (0 : ℝ) ≤ dn)]

lemma pat_o {o : Quad} (h : HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2) : Pat S lam o.1 o.2.1 o.2.2.1 o.2.2.2 (size o) (Do S m dn lam) := by
  have := pat_of_pattern (S := S) h
  push_cast at this; exact this

lemma Fam.small (hS : 0 < S) (hn : dn % 2 = S % 2) (hU : ↑U ≤ patt m dn lam) {F : Quad → ℤ × ℤ → ℝ} {σ : Quad → ℝ} {X : ℝ} (H : Fam S U F σ X) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ o in (U : Filter Quad), Small S o.1 o.2.1 o.2.2.1 o.2.2.2 (size o) A (F o) ⌊2 * size o⌋₊ := by
  refine ⟨(S + 1) * 2 ^ S * (1 + 4 * (X + 1) ^ 2), by positivity, ?_⟩
  filter_upwards [H.src, H.norm, H.pos, H.eig, H.lim.eventually (gt_mem_nhds (lt_add_one X)), patt_ev hU, (size_lim hU).eventually_ge_atTop (8 * Do S m dn lam),
    (tendsto_len.mono_left hU).eventually_gt_atTop 0] with o h1 h2 h3 h4 h5 h6 h7 h8
  have hd : S % 2 = (o.2.2.1 + o.2.2.2) % 2 := by
    have := h6.2.1
    rcases abs_cases ((o.2.2.1 : ℤ) - o.2.2.2) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hM0 := size_pos o
  refine small_of hS hd (pat_o h6) h7 h8 h1 h2 ?_
  have hA := Ma_symm S o
  set A := Ma S o
  have e : ∑ p, (∑ q, A p q * F o q) ^ 2 = σ o ^ 2 * ∑ q : Gr S o, F o q ^ 2 := by
    have e1 : ∑ p, (∑ q, A p q * F o q) * (∑ q, A p q * F o q) = ∑ q : Gr S o, F o q * ∑ p, A q p * ∑ u, A p u * F o u := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
      rw [hA q p]; ring
    simp only [sq (∑ q, A _ q * F o q)]
    rw [e1, mul_sum]
    exact sum_congr rfl fun q _ => by rw [h4 q]; ring
  rw [e, h2]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h3 ?_ 2) h8.le
  rw [← mul_div_assoc, le_div_iff₀ h8]
  have h9 : σ o / (2 * size o) * log (size o) * (2 * size o) = σ o * log (size o) := by field_simp
  have := mul_le_mul_of_nonneg_right h5.le (show 0 ≤ 2 * size o by linarith)
  linarith

/-- The amplitudes of a family with their limits. -/
structure Amp (S : ℕ) (U : Ultrafilter Quad) (a : Quad → ℕ → ℝ) (g : ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous g
  lim : Lim U S size a g
  bd : ∀ᶠ o in (U : Filter Quad), ∀ k < Ko S o, |a o k| ≤ C
  tail : ∀ᶠ o in (U : Filter Quad), ∑ k ∈ Ico (Ko S o) (No o), a o k ^ 2 / rk S k ≤ C

lemma Amp.mono {a : Quad → ℕ → ℝ} {g : ℝ → ℝ} {C C' : ℝ} (h : Amp S U a g C) (hC : C ≤ C') : Amp S U a g C' :=
  ⟨h.cont, h.lim, h.bd.mono fun _ h k hk => (h k hk).trans hC, h.tail.mono fun _ h => h.trans hC⟩

theorem Amp.pair (hU : ↑U ≤ patt m dn lam) {a b : Quad → ℕ → ℝ} {g h : ℝ → ℝ} {C C' : ℝ} (ha : Amp S U a g C) (hb : Amp S U b h C') :
    Tendsto (fun o => ∑ k ∈ range (No o), a o k * b o k / (rk S k * log (size o))) U (𝓝 (∫ t in (0 : ℝ)..1, g t * h t)) := by
  have ha' := ha.mono (le_max_left C C')
  have hb' := hb.mono (le_max_right C C')
  exact pair_limit (size_lim hU) (Ko_facts S hU).1 (Ko_facts S hU).2 ha'.bd hb'.bd ha.lim hb.lim ha.cont hb.cont ha'.tail hb'.tail

/-- **The limits of the amplitudes.** -/
theorem Fam.exists_amp (hS : 0 < S) (hn : dn % 2 = S % 2) (hU : ↑U ≤ patt m dn lam) {F : Quad → ℤ × ℤ → ℝ} {σ : Quad → ℝ} {X : ℝ} (H : Fam S U F σ X) :
    ∃ (g : ℕ → ℝ → ℝ) (C : ℝ), (∀ n, n % 2 = 0 → g n = 0) ∧ (∀ n ≤ S, Amp S U (fun o => amp S (F o) n) (g n) C) ∧
      ∀ᶠ o in (U : Filter Quad), ∀ n ≤ S, ∀ k, No o ≤ k → amp S (F o) n k = 0 := by
  obtain ⟨A, hA, hs⟩ := H.small hS hn hU
  have hM := size_lim hU
  have h1 : ∀ n, ∃ g : ℝ → ℝ, (n % 2 = 0 → g = 0) ∧ (n ≤ S → Continuous g ∧ Lim U S size (fun o => amp S (F o) n) g) := fun n => by
    by_cases h2 : n % 2 = 0
    · refine ⟨0, fun _ => rfl, fun _ => ⟨continuous_zero, fun ε hε η _ => ?_⟩⟩
      filter_upwards [H.src, patt_ev hU] with o h3 h4 k _ _
      rw [amp_even h4 h3 h2]; simpa using hε.le
    · by_cases h3 : n ≤ S
      · obtain ⟨g, h4, h5⟩ := (amp_slow hS hn hU hA hs h3).exists_limit hM
        exact ⟨g, fun h => absurd h h2, fun _ => ⟨h4, h5⟩⟩
      · exact ⟨0, fun _ => rfl, fun h => absurd h h3⟩
  choose g hg1 hg2 using h1
  obtain ⟨B, M₁, hB⟩ := tail_mass S m dn hS hn (Do_one S m dn lam) hA
  obtain ⟨C, -, M₂, hC⟩ := amp_bound S m dn hS hn (Do_one S m dn lam) (θ := 1 / 4) (by norm_num) le_rfl hA
  refine ⟨g, max B C, hg1, fun n hn' => ⟨(hg2 n hn').1, (hg2 n hn').2, ?_, ?_⟩, ?_⟩
  · filter_upwards [hs, patt_ev hU, hM.eventually_ge_atTop M₂] with o h2 h3 h4 k hk
    refine ((le_T _ hn' k).trans (hC _ _ _ _ _ _ h4 h3 (pat_o h3) _ _ h2 k ?_)).trans (le_max_right _ _)
    linarith [lt_Ko hk, size_pos o]
  · filter_upwards [hs, patt_ev hU, hM.eventually_ge_atTop M₁, (Ko_facts S hU).1] with o h2 h3 h4 h5
    exact (hB _ _ _ _ _ _ h4 h3 (pat_o h3) _ _ h2 _ h5.1 n hn').trans (le_max_left _ _)
  · filter_upwards [hs] with o h2 n hn' k hk
    exact h2.zero n hn' k ((Nat.floor_le_floor (by linarith [size_pos o])).trans hk)

/-- **The limit of an inner product of two families.** -/
theorem gram (hS : 0 < S) (hU : ↑U ≤ patt m dn lam) {F F' : Quad → ℤ × ℤ → ℝ} {σ σ' : Quad → ℝ} {X X' : ℝ} (H : Fam S U F σ X) (_H' : Fam S U F' σ' X')
    {g g' : ℕ → ℝ → ℝ} {C C' : ℝ} (hg : ∀ n ≤ S, Amp S U (fun o => amp S (F o) n) (g n) C) (hg' : ∀ n ≤ S, Amp S U (fun o => amp S (F' o) n) (g' n) C')
    (hz : ∀ᶠ o in (U : Filter Quad), ∀ n ≤ S, ∀ k, No o ≤ k → amp S (F o) n k = 0) {c : ℝ}
    (h : ∀ᶠ o in (U : Filter Quad), ∑ q : Gr S o, F o q * F' o q = c * log (size o)) :
    ∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g n t * g' n t) / S.choose n = c := by
  have h1 : Tendsto (fun o => ∑ n ∈ range (S + 1), (∑ k ∈ range (No o), amp S (F o) n k * amp S (F' o) n k / (rk S k * log (size o))) / S.choose n) U
      (𝓝 (∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g n t * g' n t) / S.choose n)) :=
    tendsto_finset_sum _ fun n hn => by
      have hn' := Nat.lt_succ_iff.1 (mem_range.1 hn)
      exact ((hg n hn').pair hU (hg' n hn')).div_const _
  refine tendsto_nhds_unique (h1.congr' ?_) (tendsto_const_nhds (x := c))
  filter_upwards [H.src, hz, h, (tendsto_len.mono_left hU).eventually_gt_atTop 0] with o h2 h3 h4 h5
  have key : ∀ n ≤ S, ∀ k, F o (srcSite S n k) * F' o (srcSite S n k) = amp S (F o) n k * amp S (F' o) n k / rk S k / S.choose n := fun n hn k => by
    have p1 := rk_pos S k
    have p2 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos hn
    have p3 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    unfold amp
    rw [show (-1) ^ k * (√(rk S k) * √(S.choose n)) * F o (srcSite S n k) * ((-1) ^ k * (√(rk S k) * √(S.choose n)) * F' o (srcSite S n k)) =
      ((-1 : ℝ) ^ k * (-1) ^ k) * ((√(rk S k) * √(rk S k)) * (√(S.choose n) * √(S.choose n))) * (F o (srcSite S n k) * F' o (srcSite S n k)) by ring,
      p3, mul_self_sqrt p1.le, mul_self_sqrt p2.le]
    field_simp
  rw [sum_src (H := fun q => F o q * F' o q) hS (fun q hq => by rw [h2 q hq, zero_mul]) (Z := No o) fun n hn k hk => by rw [key n hn, h3 n hn k hk]; simp] at h4
  have e : ∀ n ∈ range (S + 1), (∑ k ∈ range (No o), amp S (F o) n k * amp S (F' o) n k / (rk S k * log (size o))) / S.choose n =
      (∑ k ∈ range (No o), F o (srcSite S n k) * F' o (srcSite S n k)) / log (size o) := fun n hn => by
    rw [sum_div, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [key n (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    simp only [div_div]; congr 1; ring
  rw [sum_congr rfl e, ← sum_div, h4, mul_div_cancel_right₀ _ h5.ne']

end TwoReflections.Low
