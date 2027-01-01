/-
"Two Reflections at Fixed Common Spin", the low levels, part 23: the lower bound, and the leading term of every level.
-/
import TwoReflections.LowZero
import TwoReflections.LowComplete
import TwoReflections.LowUpper
import TwoReflections.LowAlg
import TwoReflections.NullFixed

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology Count HalfStrip PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ} {U : Ultrafilter Quad}

lemma levelCount_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {x y : ℝ} (h : x ≤ y) :
    SquareRootGrowth.levelCount M x ≤ SquareRootGrowth.levelCount M y := by
  classical
  unfold SquareRootGrowth.levelCount
  split_ifs
  · refine card_le_card fun j hj => ?_
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hj.2.2.trans h⟩
  · exact le_rfl

/-- The vectors of the low levels at one grid, as functions on the plane. -/
lemma vectors (S : ℕ) {ν n : ℕ} {o : Quad} (hν : FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν) {C : ℝ} (hC : 0 ≤ C) (hn : n ≤ SquareRootGrowth.levelCount (Ma S o) C) :
    ∃ (F : Fin (ν + n) → ℤ × ℤ → ℝ) (σ : Fin (ν + n) → ℝ), (∀ a, IsSrc S o.1 o.2.1 o.2.2.1 o.2.2.2 (F a)) ∧
      (∀ a a', ∑ q : Gr S o, F a q.1 * F a' q.1 = if a = a' then 1 else 0) ∧ (∀ a, 0 ≤ σ a ∧ σ a ≤ C) ∧
      ∀ a, ∀ s : Gr S o, ∑ t : Gr S o, Ma S o s t * ∑ u : Gr S o, Ma S o t u * F a u.1 = σ a ^ 2 * F a s.1 := by
  subst hν
  obtain ⟨F, σ, h1, h2, h3, h4⟩ := exists_family (M := Ma S o) (gridMatrix_isHermitian (α := 2) (β := 2)) (col := Op.siteCol S o.1 o.2.1 o.2.2.1 o.2.2.2) Op.grid_colour hC hn
  refine ⟨fun a q => if h : q ∈ Gr S o then F a ⟨q, h⟩ else 0, σ, fun a p hp => ?_, fun a a' => ?_, h3, fun a s => ?_⟩
  · dsimp only
    split_ifs with h
    · refine h1 a ⟨p, h⟩ ?_
      unfold Op.siteCol
      have : ¬isSource S p = true := fun h' => hp ⟨h, h'⟩
      simpa using this
    · rfl
  · simp only [coe_mem, Subtype.coe_eta, ↓reduceDIte]
    exact h2 a a'
  · simp only [coe_mem, Subtype.coe_eta, ↓reduceDIte]
    have := congrFun (h4 a) s
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this

/-- The families along an ultrafilter on which a level is too low. -/
lemma families {ν n : ℕ} {Λ : ℝ} (hU : ↑U ≤ patt m dn lam) (hν : ∀ᶠ o in (U : Filter Quad), FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν)
    (h : ∀ᶠ o in (U : Filter Quad), 0 ≤ Λ ∧ n ≤ SquareRootGrowth.levelCount (Ma S o) (Λ * (2 * size o) / log (size o))) :
    ∃ (F : Fin (ν + n) → Quad → ℤ × ℤ → ℝ) (σ : Fin (ν + n) → Quad → ℝ) (X : Fin (ν + n) → ℝ), (∀ a, X a ≤ Λ) ∧ (∀ a, Fam S U (F a) (σ a) (X a)) ∧
      ∀ a a', ∀ᶠ o in (U : Filter Quad), ∑ q : Gr S o, F a o q.1 * F a' o q.1 = (if a = a' then 1 else 0) * log (size o) := by
  have hL := (tendsto_len (m := m) (dn := dn) (lam := lam)).mono_left hU
  have h1 : ∀ o : Quad, ∃ (F : Fin (ν + n) → ℤ × ℤ → ℝ) (σ : Fin (ν + n) → ℝ), 0 < log (size o) → FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν →
      (0 ≤ Λ ∧ n ≤ SquareRootGrowth.levelCount (Ma S o) (Λ * (2 * size o) / log (size o))) → (∀ a, IsSrc S o.1 o.2.1 o.2.2.1 o.2.2.2 (F a)) ∧
      (∀ a a', ∑ q : Gr S o, F a q.1 * F a' q.1 = if a = a' then 1 else 0) ∧ (∀ a, 0 ≤ σ a ∧ σ a ≤ Λ * (2 * size o) / log (size o)) ∧
      ∀ a, ∀ s : Gr S o, ∑ t : Gr S o, Ma S o s t * ∑ u : Gr S o, Ma S o t u * F a u.1 = σ a ^ 2 * F a s.1 := fun o => by
    by_cases h2 : 0 < log (size o) ∧ FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν ∧
        (0 ≤ Λ ∧ n ≤ SquareRootGrowth.levelCount (Ma S o) (Λ * (2 * size o) / log (size o)))
    · have hs := size_pos o
      obtain ⟨F, σ, h3⟩ := vectors S h2.2.1 (div_nonneg (mul_nonneg h2.2.2.1 (by linarith)) h2.1.le) h2.2.2.2
      exact ⟨F, σ, fun _ _ _ => h3⟩
    · exact ⟨0, 0, fun a b c => absurd ⟨a, b, c⟩ h2⟩
  choose F σ hF using h1
  have hall : ∀ᶠ o in (U : Filter Quad), 0 < log (size o) ∧ (∀ a, IsSrc S o.1 o.2.1 o.2.2.1 o.2.2.2 (F o a)) ∧
      (∀ a a', ∑ q : Gr S o, F o a q.1 * F o a' q.1 = if a = a' then 1 else 0) ∧ (∀ a, 0 ≤ σ o a ∧ σ o a ≤ Λ * (2 * size o) / log (size o)) ∧
      ∀ a, ∀ s : Gr S o, ∑ t : Gr S o, Ma S o s t * ∑ u : Gr S o, Ma S o t u * F o a u.1 = σ o a ^ 2 * F o a s.1 := by
    filter_upwards [hν, h, hL.eventually_gt_atTop 0] with o a b c
    exact ⟨c, hF o c a b⟩
  have hX : ∀ a, ∃ X ∈ Set.Icc 0 Λ, Tendsto (fun o => σ o a / (2 * size o) * log (size o)) U (𝓝 X) := fun a => by
    have h2 : ∀ᶠ o in (U : Filter Quad), σ o a / (2 * size o) * log (size o) ∈ Set.Icc 0 Λ := by
      filter_upwards [hall] with o h3
      obtain ⟨h4, -, -, h5, -⟩ := h3
      have hs := size_pos o
      refine ⟨mul_nonneg (div_nonneg (h5 a).1 (by linarith)) h4.le, ?_⟩
      have h6 := (le_div_iff₀ h4).1 (h5 a).2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact h6
    obtain ⟨y, h3, h4⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun o => σ o a / (2 * size o) * log (size o)) (le_principal_iff.2 h2)
    exact ⟨y, h3, h4⟩
  choose X hX1 hX2 using hX
  refine ⟨fun a o q => √(log (size o)) * F o a q, fun a o => σ o a, X, fun a => (hX1 a).2, fun a => ⟨?_, ?_, ?_, ?_, hX2 a⟩, fun a a' => ?_⟩
  · filter_upwards [hall] with o h2 p hp
    dsimp only
    rw [h2.2.1 a p hp, mul_zero]
  · filter_upwards [hall] with o h2
    have h3 := h2.2.2.1 a a
    rw [ite_eq_left rfl] at h3
    simp only [mul_pow, sq_sqrt h2.1.le, ← mul_sum, sq (F o a _)]
    rw [h3, mul_one]
  · exact hall.mono fun o h2 => (h2.2.2.2.1 a).1
  · filter_upwards [hall] with o h2 s
    have h3 := h2.2.2.2.2 a s
    have e : ∀ t : Gr S o, ∑ u : Gr S o, Ma S o t u * (√(log (size o)) * F o a u.1) = √(log (size o)) * ∑ u : Gr S o, Ma S o t u * F o a u.1 := fun t => by
      rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    simp only [e]
    rw [show ∑ t : Gr S o, Ma S o s t * (√(log (size o)) * ∑ u : Gr S o, Ma S o t u * F o a u.1) = √(log (size o)) * ∑ t : Gr S o, Ma S o s t * ∑ u : Gr S o, Ma S o t u * F o a u.1 by
      rw [mul_sum]; exact sum_congr rfl fun u _ => by ring, h3]
    ring
  · filter_upwards [hall] with o h2
    rw [← h2.2.2.1 a a', sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [show √(log (size o)) * F o a q.1 * (√(log (size o)) * F o a' q.1) = (√(log (size o)) * √(log (size o))) * (F o a q.1 * F o a' q.1) by ring, mul_self_sqrt h2.1.le]
    ring

lemma target_del {l r : Prop} [Decidable l] [Decidable r] (j : ℕ) (hj : 2 * j + FreeEnd.Lower.Basis.del l r ≠ 0) :
    ∃ i : ℕ, π * ((i : ℝ) + 1 - ((if Xor l r then 1 else 0 : ℕ) : ℝ) / 2) = π * (j + FreeEnd.Lower.Basis.del l r / 2) := by
  by_cases hl : l <;> by_cases hr : r
  · have h1 : (if Xor l r then 1 else 0 : ℕ) = 0 := ite_eq_right (by rintro (h | h); exacts [h.2 hr, h.2 hl])
    have h2 : FreeEnd.Lower.Basis.del l r = 0 := by unfold FreeEnd.Lower.Basis.del; rw [ite_eq_left ⟨hl, hr⟩]
    rw [h2] at hj
    refine ⟨j - 1, ?_⟩
    rw [h1, h2, Nat.cast_sub (by omega)]; push_cast; ring
  · have h1 : (if Xor l r then 1 else 0 : ℕ) = 1 := ite_eq_left (Or.inl ⟨hl, hr⟩)
    have h2 : FreeEnd.Lower.Basis.del l r = 1 := by unfold FreeEnd.Lower.Basis.del; rw [ite_eq_right (fun h => hr h.2), ite_eq_left (Or.inl hl)]
    refine ⟨j, ?_⟩
    rw [h1, h2]; push_cast; ring
  · have h1 : (if Xor l r then 1 else 0 : ℕ) = 1 := ite_eq_left (Or.inr ⟨hr, hl⟩)
    have h2 : FreeEnd.Lower.Basis.del l r = 1 := by unfold FreeEnd.Lower.Basis.del; rw [ite_eq_right (fun h => hl h.1), ite_eq_left (Or.inr hr)]
    refine ⟨j, ?_⟩
    rw [h1, h2]; push_cast; ring
  · have h1 : (if Xor l r then 1 else 0 : ℕ) = 0 := ite_eq_right (by rintro (h | h); exacts [hl h.1, hr h.1])
    have h2 : FreeEnd.Lower.Basis.del l r = 2 := by unfold FreeEnd.Lower.Basis.del; rw [ite_eq_right (fun h => hl h.1), ite_eq_right (fun h => h.elim hl hr)]
    refine ⟨j, ?_⟩
    rw [h1, h2]; push_cast; ring

lemma int_sum {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n)) (N : ℕ) : ∫ t in (0 : ℝ)..1, ∑ n ∈ range N, f n t = ∑ n ∈ range N, ∫ t in (0 : ℝ)..1, f n t :=
  intervalIntegral.integral_finset_sum fun n _ => (hf n).intervalIntegrable _ _

/-- **The limits are determined** by their pairings with the waves of the records and with the constants. -/
theorem determined {G : ℕ → ℝ → ℝ} (hG : ∀ n, Continuous (G n)) (h0 : ∀ n, n % 2 = 0 → G n = 0)
    (h1 : ∀ q : ℕ × ℕ, IsFixedRecord S q → ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, G n t * (Left.profile S q.1 n / S.choose n *
      wv (FreeEnd.rightFree lam q.1) (target m dn lam q * (t - 1))) = 0)
    (h2 : ∀ R, R ≤ S → 0 < R → R % 2 = S % 2 → FreeEnd.leftFree m dn R → FreeEnd.rightFree lam R →
      ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, G n t * (Left.profile S R n / S.choose n) = 0) : ∀ n ≤ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, G n t = 0 := by
  classical
  have hwv : ∀ r : Prop, Continuous (wv r) := fun r => by unfold wv; split_ifs <;> fun_prop
  have key : ∀ R, 0 < R → R ≤ S → R % 2 = S % 2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ n ∈ range (S + 1), G n t * (Left.profile S R n / S.choose n) = 0 := fun R hR0 hRS hR => by
    refine wave_complete (FreeEnd.leftFree m dn R) (FreeEnd.rightFree lam R) (continuous_finset_sum _ fun n _ => (hG n).mul continuous_const) (fun h => ?_) fun j hj => ?_
    · exact (int_sum (f := fun n t => G n t * (Left.profile S R n / S.choose n)) (fun n => (hG n).mul continuous_const) _).trans (h2 R hRS hR0 hR h.1 h.2)
    · obtain ⟨i, hi⟩ := target_del j hj
      have h3 := h1 (R, i) ⟨hR0, hRS, hR⟩
      have e : target m dn lam (R, i) = π * (j + FreeEnd.Lower.Basis.del (FreeEnd.leftFree m dn R) (FreeEnd.rightFree lam R) / 2) := by
        rw [← hi]; unfold target delta
        congr
      rw [← e]
      have h4 := int_sum (f := fun n t => G n t * (Left.profile S R n / S.choose n * wv (FreeEnd.rightFree lam R) (target m dn lam (R, i) * (t - 1))))
        (fun n => (hG n).mul (continuous_const.mul ((hwv _).comp (by fun_prop)))) (S + 1)
      refine Eq.trans (intervalIntegral.integral_congr fun t _ => ?_) (h4.trans h3)
      rw [sum_mul]
      exact sum_congr rfl fun n _ => by ring
  intro n hn t ht
  have h3 := profile_complete (S := S) (u := fun n => G n t / S.choose n) (fun n h => by simp [h0 n h]) (fun R hR0 hRS hR => by
    rw [← key R hR0 hRS hR t ht]
    exact sum_congr rfl fun n _ => by ring) n hn
  have h4 : (S.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  exact (div_eq_zero_iff.1 h3).resolve_right h4

lemma int_comb {N : ℕ} {g : Fin N → ℝ → ℝ} (hg : ∀ a, Continuous (g a)) {w : ℝ → ℝ} (hw : Continuous w) (c : Fin N → ℝ) :
    ∫ t in (0 : ℝ)..1, (∑ a, c a * g a t) * w t = ∑ a, (∫ t in (0 : ℝ)..1, g a t * w t) * c a := by
  have h1 : ∀ a, IntervalIntegrable (fun t => g a t * w t * c a) MeasureTheory.volume 0 1 := fun a => (((hg a).mul hw).mul continuous_const).intervalIntegrable _ _
  have h2 := intervalIntegral.integral_finset_sum (s := univ) (f := fun a t => g a t * w t * c a) fun a _ => h1 a
  simp only [intervalIntegral.integral_mul_const] at h2
  rw [← h2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a _ => by ring

/-- More unknowns than equations. -/
lemma exists_comb {κ : Type*} [Fintype κ] {N : ℕ} (hκ : Fintype.card κ < N) (Φ : κ → Fin N → ℝ) : ∃ c : Fin N → ℝ, c ≠ 0 ∧ ∀ k, ∑ a, Φ k a * c a = 0 := by
  have h1 : LinearMap.ker (Matrix.of Φ).mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hκ)
  obtain ⟨c, h2, h3⟩ := (Submodule.ne_bot_iff _).1 h1
  exact ⟨c, h3, fun k => congrFun (LinearMap.mem_ker.1 h2) k⟩

/-- **The lower bound.** -/
theorem lower (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {e : ℕ → {q // IsFixedRecord S q}} (he : Function.Bijective e)
    (hm : Monotone fun i => lead m dn lam (e i)) (hsep : ∀ i j, i < j → Sep (fun L k => pred S m dn lam L (e k)) i j) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ o in patt m dn lam, lead m dn lam (e i) - ε ≤ lv S i o := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  have hne : (patt m dn lam ⊓ 𝓟 {o | ¬lead m dn lam (e i) - ε ≤ lv S i o}).NeBot := frequently_mem_iff_neBot.1 hcon
  set U : Ultrafilter Quad := Ultrafilter.of (patt m dn lam ⊓ 𝓟 {o | ¬lead m dn lam (e i) - ε ≤ lv S i o}) with hUdef
  have hU0 : (U : Filter Quad) ≤ patt m dn lam ⊓ 𝓟 {o | ¬lead m dn lam (e i) - ε ≤ lv S i o} := Ultrafilter.of_le _
  have hU : (U : Filter Quad) ≤ patt m dn lam := hU0.trans inf_le_left
  have hbad : ∀ᶠ o in (U : Filter Quad), lv S i o < lead m dn lam (e i) - ε := by
    have h : ∀ᶠ o in (U : Filter Quad), ¬lead m dn lam (e i) - ε ≤ lv S i o := le_principal_iff.1 (hU0.trans inf_le_right)
    exact h.mono fun o h => not_le.1 h
  set Zf := {R | R ≤ S ∧ FreeEnd.leftFree m dn R ∧ FreeEnd.rightFree lam R} with hZf
  have hZfin : Zf.Finite := (Set.finite_Iic S).subset fun R hR => hR.1
  set ν := Zf.ncard with hν
  have hnull : ∀ᶠ o in (U : Filter Quad), FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν := by
    obtain ⟨B₀, h⟩ := Null.nullity_fixed (S := S) (lam := lam) hn hpar hmn
    have : ∀ᶠ o in patt m dn lam, FreeEnd.Nullity.srcNull S o.1 o.2.1 o.2.2.1 o.2.2.2 = ν := eventually_patt.2 ⟨B₀, h⟩
    exact this.filter_mono hU
  set Λ := lead m dn lam (e i) - ε with hΛ
  have hcount : ∀ᶠ o in (U : Filter Quad), 0 ≤ Λ ∧ i + 1 ≤ SquareRootGrowth.levelCount (Ma S o) (Λ * (2 * size o) / log (size o)) := by
    filter_upwards [hbad, (upper hS hn hpar hmn hm hsep i one_pos).filter_mono hU, ((tendsto_len (m := m) (dn := dn) (lam := lam)).mono_left hU).eventually_gt_atTop 0]
      with o h1 h2 h3
    have hs := size_pos o
    obtain ⟨x, hx⟩ := h2.2
    have hbdd : BddBelow {x | i < SquareRootGrowth.levelCount (Ma S o) x} := ⟨0, fun x hx => (levelCount_pos (pos_of_gt hx)).le⟩
    have h4 : 0 ≤ level (Ma S o) i := Real.sInf_nonneg fun x hx => (levelCount_pos (pos_of_gt hx)).le
    have h5 : 0 ≤ lv S i o := mul_nonneg h3.le (div_nonneg h4 (by linarith))
    refine ⟨h5.trans h1.le, ?_⟩
    have h6 : level (Ma S o) i < Λ * (2 * size o) / log (size o) := by
      rw [lt_div_iff₀ h3]
      have : lv S i o * (2 * size o) < Λ * (2 * size o) := mul_lt_mul_of_pos_right h1 (by linarith)
      refine lt_of_eq_of_lt ?_ this
      unfold lv; field_simp
    obtain ⟨y, hy, hyx⟩ := (csInf_lt_iff hbdd ⟨x, hx⟩).1 h6
    exact lt_of_lt_of_le hy (levelCount_mono hyx.le)
  obtain ⟨F, σ, X, hX, hF, hgram⟩ := families hU hnull hcount
  have hamp := fun a => (hF a).exists_amp hS hn hU
  choose g C hg0 hg hgz using hamp
  have hchoose : ∀ n ∈ range (S + 1), (0 : ℝ) < S.choose n := fun n hn => by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hn))
  -- continuity on all diagonals
  set g' : Fin (ν + (i + 1)) → ℕ → ℝ → ℝ := fun a n => if n ≤ S then g a n else 0 with hg'
  have hgc : ∀ a n, Continuous (g' a n) := fun a n => by
    simp only [hg']; split_ifs with h
    · exact (hg a n h).cont
    · exact continuous_zero
  have hgg : ∀ a, ∀ n ∈ range (S + 1), g' a n = g a n := fun a n hn => by simp only [hg']; rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hn))]
  -- the functionals
  let W : ℕ × ℕ → ℕ → ℝ → ℝ := fun q n t => Left.profile S q.1 n / S.choose n * wv (FreeEnd.rightFree lam q.1) (target m dn lam q * (t - 1))
  have hWc : ∀ q n, Continuous (W q n) := fun q n => by
    have : Continuous (wv (FreeEnd.rightFree lam q.1)) := by unfold wv; split_ifs <;> fun_prop
    exact continuous_const.mul (this.comp (by fun_prop))
  let Φ : Fin i ⊕ hZfin.toFinset → Fin (ν + (i + 1)) → ℝ := fun k a => k.elim (fun k : Fin i => ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, g' a n t * W (e k) n t)
    fun R : hZfin.toFinset => ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, g' a n t * (Left.profile S R n / S.choose n)
  obtain ⟨c, hc0, hc⟩ := exists_comb (N := ν + (i + 1)) (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hZfin]; omega) Φ
  set G : ℕ → ℝ → ℝ := fun n t => ∑ a, c a * g' a n t with hGdef
  have hGc : ∀ n, Continuous (G n) := fun n => continuous_finset_sum _ fun a _ => continuous_const.mul (hgc a n)
  have lin : ∀ (n : ℕ) (w : ℝ → ℝ), Continuous w → ∫ t in (0 : ℝ)..1, G n t * w t = ∑ a, (∫ t in (0 : ℝ)..1, g' a n t * w t) * c a := fun n w hw => int_comb (fun a => hgc a n) hw c
  have linS : ∀ w : ℕ → ℝ → ℝ, (∀ n, Continuous (w n)) → ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, G n t * w n t = ∑ a, (∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, g' a n t * w n t) * c a := fun w hw => by
    simp only [lin _ _ (hw _), sum_mul]; rw [sum_comm]
  have hGz := determined (S := S) (m := m) (dn := dn) (lam := lam) hGc (fun n h => funext fun t => by
      simp only [hGdef, hg']; refine sum_eq_zero fun a _ => ?_
      split_ifs
      · rw [hg0 a n h]; simp
      · simp) (fun q hq => by
      obtain ⟨k, hk⟩ := he.2 ⟨q, hq⟩
      have hkq : (e k : ℕ × ℕ) = q := by rw [hk]
      refine (linS (W q) (hWc q)).trans ?_
      by_cases hki : k < i
      · have := hc (Sum.inl ⟨k, hki⟩)
        simp only [Φ, Sum.elim_inl, hkq] at this
        exact this
      · refine sum_eq_zero fun a _ => ?_
        have h3 : lead m dn lam (e i) ≤ lead m dn lam q := by rw [← hkq]; exact hm (not_lt.1 hki)
        have h4 := coef_zero hS hn hpar hmn hU (hF a) (hg a) (hgz a) hq (by have := hX a; intro h; linarith)
        rw [show ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, g' a n t * W q n t = 0 by
          refine Eq.trans (sum_congr rfl fun n hn => ?_) h4; rw [hgg a n hn], zero_mul])
    fun R h1 h2 h3 h4 h5 => by
      refine (linS (fun n _ => Left.profile S R n / S.choose n) fun n => continuous_const).trans ?_
      exact hc (Sum.inr ⟨R, hZfin.mem_toFinset.2 ⟨h1, h4, h5⟩⟩)
  -- the norm of the combination
  have hgr : ∀ a a', ∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g' a n t * g' a' n t) / S.choose n = if a = a' then 1 else 0 := fun a a' => by
    rw [← gram hS hU (hF a) (hF a') (hg a) (hg a') (hgz a) (hgram a a')]
    exact sum_congr rfl fun n hn => by rw [hgg a n hn, hgg a' n hn]
  have hsum : ∑ a, c a ^ 2 = 0 := by
    have h1 : ∑ a, ∑ a', (∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g' a n t * g' a' n t) / S.choose n) * c a * c a' = ∑ a, c a ^ 2 := by
      simp only [hgr]
      refine sum_congr rfl fun a _ => ?_
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      ring
    rw [← h1]
    refine sum_eq_zero fun a _ => ?_
    have h2 : ∑ a', (∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g' a n t * g' a' n t) / S.choose n) * c a * c a' =
        c a * ∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, G n t * g' a n t) / S.choose n := by
      have e1 : ∀ a', (∑ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, g' a n t * g' a' n t) / S.choose n) * c a * c a' =
          ∑ n ∈ range (S + 1), c a * (((∫ t in (0 : ℝ)..1, g' a' n t * g' a n t) * c a') / S.choose n) := fun a' => by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun n _ => ?_
        rw [show (fun t => g' a n t * g' a' n t) = fun t => g' a' n t * g' a n t from funext fun t => mul_comm _ _]
        ring
      rw [sum_congr rfl fun a' _ => e1 a', sum_comm, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_sum, ← sum_div, lin n (g' a n) (hgc a n)]
    rw [h2]
    have h3 : ∀ n ∈ range (S + 1), (∫ t in (0 : ℝ)..1, G n t * g' a n t) / S.choose n = 0 := fun n hn => by
      have h4 : ∫ t in (0 : ℝ)..1, G n t * g' a n t = ∫ t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [hGz n (Nat.lt_succ_iff.1 (mem_range.1 hn)) t ht, zero_mul]
      rw [h4]; simp
    rw [sum_eq_zero h3, mul_zero]
  refine hc0 (funext fun a => ?_)
  have := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (c a)).1 hsum a (mem_univ a)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- **The leading term of every level.** -/
theorem fixed_low_levels (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∀ ε > (0 : ℝ), ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      |Real.log ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) *
          (level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1))) -
        2 * Real.pi * leadingLevel S m dn lam i| ≤ ε := fun ε hε => by
  obtain ⟨e, he, hm, hsep⟩ := exists_records (m := m) (lam := lam) hS hn hpar
  rw [leadingLevel_eq he hm i]
  suffices key : ∀ᶠ o in patt m dn lam, |lv S i o - lead m dn lam (e i)| ≤ ε from eventually_patt.1 key
  filter_upwards [upper hS hn hpar hmn hm hsep i hε, lower hS hn hpar hmn he hm hsep i hε] with o h1 h2
  exact abs_le.2 ⟨by linarith, by linarith [h1.1]⟩

end TwoReflections.Low
