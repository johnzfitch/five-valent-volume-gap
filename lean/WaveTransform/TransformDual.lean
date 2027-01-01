/-
The transform, part 10: the test pairs `(∑ a_R(y) sin (R t / 2), ∑ b_R(y) cos (R t / 2) + b₀(y))` beyond `n`, and the bound of a pair beyond `n` by its pairings with them.
-/
import WaveTransform.TransformSum

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {n d : ℝ} {S : Finset ℕ} {α β : ℕ → ℝ → ℝ}

abbrev P2 (E : End) : Type := WithLp 2 (Cyl E.rad × Cyl E.rad)

/-- Profiles for all frequencies, zero outside the finite set `S`. -/
structure Full (E : End) (n d : ℝ) (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : Prop where
  tst : ∀ R, Tst E (α R) n d
  zero : ∀ R ∉ S, α R = 0

theorem tst_zero (hn : n ∈ E.rad) (h : n < d) : Tst E 0 n d := ⟨contDiff_const, h, hn, fun _ _ => rfl⟩

theorem tst_mono {η : ℝ → ℝ} {d d' : ℝ} (h : Tst E η n d) (hd : d ≤ d') : Tst E η n d' :=
  ⟨h.smooth, h.lt.trans_le hd, h.mem, fun y hy => h.zero y fun h' => hy ⟨h'.1, h'.2.trans_le hd⟩⟩

theorem tst_comb {η η' : ℝ → ℝ} (h : Tst E η n d) (h' : Tst E η' n d) (x y : ℝ) : Tst E (fun s => x * η s + y * η' s) n d :=
  ⟨(contDiff_const.mul h.smooth).add (contDiff_const.mul h'.smooth), h.lt, h.mem, fun s hs => by rw [h.zero s hs, h'.zero s hs]; ring⟩

theorem vec_comb {η η' b : ℝ → ℝ} (h : Tst E η n d) (h' : Tst E η' n d) (hb : Continuous b) (x y : ℝ) :
    vec E.rad (fun s => x * η s + y * η' s) b = x • vec E.rad η b + y • vec E.rad η' b := by
  refine Lp.ext ?_
  filter_upwards [vec_ae E.rad (tst_comb h h' x y).smooth.continuous (zero_Icc (tst_comb h h' x y)) hb, vec_ae E.rad h.smooth.continuous (zero_Icc h) hb,
    vec_ae E.rad h'.smooth.continuous (zero_Icc h') hb, Lp.coeFn_add (x • vec E.rad η b) (y • vec E.rad η' b), Lp.coeFn_smul x (vec E.rad η b), Lp.coeFn_smul y (vec E.rad η' b)]
    with p e1 e2 e3 e4 e5 e6
  rw [e1, e4, Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, e2, e3, smul_eq_mul, smul_eq_mul]; ring

theorem vec_zero (I : Set ℝ) (b : ℝ → ℝ) (hb : Continuous b) : vec I 0 b = 0 := by
  refine Lp.ext ?_
  filter_upwards [vec_ae I (c := 0) (d := 0) (η := 0) continuous_const (fun _ _ => rfl) hb, Lp.coeFn_zero ℝ 2 (volume.restrict (cyl I))] with p e1 e2
  rw [e1, e2]; simp

theorem Full.comb (h : Full E n d S α) (h' : Full E n d S β) (x y : ℝ) : Full E n d S (fun R s => x * α R s + y * β R s) :=
  ⟨fun R => tst_comb (h.tst R) (h'.tst R) x y, fun R hR => by rw [h.zero R hR, h'.zero R hR]; ext s; simp⟩

theorem Full.mono {d' : ℝ} {S' : Finset ℕ} (h : Full E n d S α) (hd : d ≤ d') (hS : S ⊆ S') : Full E n d' S' α :=
  ⟨fun R => tst_mono (h.tst R) hd, fun R hR => h.zero R fun h' => hR (hS h')⟩

theorem sum_comb (h : Full E n d S α) (h' : Full E n d S β) (x y : ℝ) : SF E S (fun R s => x * α R s + y * β R s) = x • SF E S α + y • SF E S β ∧
    SC E S (fun R s => x * α R s + y * β R s) = x • SC E S α + y • SC E S β := by
  constructor
  · unfold SF; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => vec_comb (h.tst R) (h'.tst R) (sn_cont R) x y
  · unfold SC; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => vec_comb (h.tst R) (h'.tst R) (cs_cont R) x y

theorem Full.ext (h : Full E n d S α) {S' : Finset ℕ} (hS : S ⊆ S') : SF E S α = SF E S' α ∧ SC E S α = SC E S' α :=
  ⟨Finset.sum_subset hS fun R _ hR => by rw [h.zero R hR]; exact vec_zero _ _ (sn_cont R), Finset.sum_subset hS fun R _ hR => by rw [h.zero R hR]; exact vec_zero _ _ (cs_cont R)⟩

/-- The normal form of a test pair. -/
structure Rep (E : End) (n d : ℝ) (S : Finset ℕ) (a b : ℕ → ℝ → ℝ) (e : ℝ → ℝ) (v : P2 E) : Prop where
  freq : ∀ R ∈ S, E.Freq R
  fa : Full E n d S a
  fb : Full E n d S b
  fe : Tst E e n d
  e0 : ¬E.Integral → e = 0
  fst : v.fst = SF E S a
  snd : v.snd = SC E S b + vec E.rad e (cs 0)

theorem Rep.comb {d d' : ℝ} {S S' : Finset ℕ} {a b a' b' : ℕ → ℝ → ℝ} {e e' : ℝ → ℝ} {v v' : P2 E} (h : Rep E n d S a b e v) (h' : Rep E n d' S' a' b' e' v') (x y : ℝ) :
    ∃ d S a b e, Rep E n d S a b e (x • v + y • v') := by
  classical
  have k1 := h.fa.mono (le_max_left d d') (Finset.subset_union_left (s₂ := S'))
  have k2 := h.fb.mono (le_max_left d d') (Finset.subset_union_left (s₂ := S'))
  have k3 := h'.fa.mono (le_max_right d d') (Finset.subset_union_right (s₁ := S))
  have k4 := h'.fb.mono (le_max_right d d') (Finset.subset_union_right (s₁ := S))
  have k5 := tst_mono h.fe (le_max_left d d')
  have k6 := tst_mono h'.fe (le_max_right d d')
  refine ⟨max d d', S ∪ S', _, _, _, ⟨fun R hR => ?_, k1.comb k3 x y, k2.comb k4 x y, tst_comb k5 k6 x y, fun hI => ?_, ?_, ?_⟩⟩
  · rcases Finset.mem_union.1 hR with hR | hR
    · exact h.freq R hR
    · exact h'.freq R hR
  · rw [h.e0 hI, h'.e0 hI]; ext s; simp
  · rw [(sum_comb k1 k3 x y).1, ← (h.fa.ext Finset.subset_union_left).1, ← (h'.fa.ext Finset.subset_union_right).1, ← h.fst, ← h'.fst]; rfl
  · rw [(sum_comb k2 k4 x y).2, ← (h.fb.ext Finset.subset_union_left).2, ← (h'.fb.ext Finset.subset_union_right).2, vec_comb k5 k6 (cs_cont 0)]
    rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd, h.snd, h'.snd, smul_add, smul_add]
    abel

/-- The space of the test pairs. -/
def tests (E : End) {n : ℝ} (hn : n ∈ E.rad) : Submodule ℝ (P2 E) where
  carrier := {v | ∃ d S a b e, Rep E n d S a b e v}
  add_mem' := fun {v v'} ⟨_, _, _, _, _, h⟩ ⟨_, _, _, _, _, h'⟩ => by simpa using h.comb h' 1 1
  smul_mem' := fun c v ⟨_, _, _, _, _, h⟩ => by simpa using h.comb h c 0
  zero_mem' := ⟨n + 1, ∅, 0, 0, 0, ⟨by simp, ⟨fun _ => tst_zero hn (by linarith), fun _ _ => rfl⟩, ⟨fun _ => tst_zero hn (by linarith), fun _ _ => rfl⟩, tst_zero hn (by linarith), fun _ => rfl,
    by simp [SF], by simp [SC, vec_zero _ _ (cs_cont 0)]⟩⟩

theorem full_single (hn : n ∈ E.rad) {η : ℝ → ℝ} (h : Tst E η n d) (R : ℕ) : Full E n d {R} (fun L => if L = R then η else 0) :=
  ⟨fun L => by split_ifs; exacts [h, tst_zero hn h.lt], fun L hL => ite_eq_right fun e => hL (by simp [e])⟩

theorem full_zero (hn : n ∈ E.rad) (h : n < d) (S : Finset ℕ) : Full E n d S 0 := ⟨fun _ => tst_zero hn h, fun _ _ => rfl⟩

theorem sums_zero (S : Finset ℕ) : SF E S 0 = 0 ∧ SC E S 0 = 0 :=
  ⟨Finset.sum_eq_zero fun R _ => vec_zero _ _ (sn_cont R), Finset.sum_eq_zero fun R _ => vec_zero _ _ (cs_cont R)⟩

theorem mem_sn (hn : n ∈ E.rad) {η : ℝ → ℝ} (h : Tst E η n d) {R : ℕ} (hR : E.Freq R) : (WithLp.toLp 2 (vec E.rad η (sn R), 0) : P2 E) ∈ tests E hn :=
  ⟨d, {R}, _, 0, 0, ⟨by simpa using hR, full_single hn h R, full_zero hn h.lt _, tst_zero hn h.lt, fun _ => rfl, by simp [SF], by simp [sums_zero, vec_zero _ _ (cs_cont 0)]⟩⟩

theorem mem_cs (hn : n ∈ E.rad) {η : ℝ → ℝ} (h : Tst E η n d) {R : ℕ} (hR : Even R ↔ E.Integral) : (WithLp.toLp 2 (0, vec E.rad η (cs R)) : P2 E) ∈ tests E hn := by
  rcases Nat.eq_zero_or_pos R with rfl | h0
  · exact ⟨d, ∅, 0, 0, η, ⟨by simp, full_zero hn h.lt _, full_zero hn h.lt _, h, fun hI => absurd (hR.1 (by simp)) hI, by simp [SF], by simp [SC]⟩⟩
  · exact ⟨d, {R}, 0, _, 0, ⟨by simpa using ⟨h0, hR⟩, full_zero hn h.lt _, full_single hn h R, tst_zero hn h.lt, fun _ => rfl, by simp [sums_zero], by simp [SC, vec_zero _ _ (cs_cont 0)]⟩⟩

/-- The part beyond `n`. -/
theorem exists_part (n : ℝ) (z : Cyl E.rad) : ∃ y : Cyl E.rad, y =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z :=
  ⟨((Lp.memLp z).indicator (measurableSet_Ioi.prod .univ).nullMeasurableSet).toLp _, MemLp.coeFn_toLp _⟩

theorem inner_ind {z y x : Cyl E.rad} (hy : y =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z)
    (hx : ∀ᵐ p ∂volume.restrict (cyl E.rad), ¬n < p.1 → x p = 0) : inner ℝ y x = inner ℝ z x := by
  rw [Pair.inner_int hy (Eventually.of_forall fun _ => rfl : x =ᵐ[_] x), inner_fun (Eventually.of_forall fun _ => rfl : x =ᵐ[_] x)]
  refine integral_congr_ae ?_
  filter_upwards [hx] with p h1
  by_cases h : n < p.1
  · simp only [indicator_of_mem (show p ∈ Ioi n ×ˢ (univ : Set ℝ) from ⟨h, trivial⟩)]
  · simp only [h1 h, mul_zero]

theorem vec_off {η b : ℝ → ℝ} {c : ℝ} (h : Tst E η c d) (hc : n ≤ c) (hb : Continuous b) : ∀ᵐ p ∂volume.restrict (cyl E.rad), ¬n < p.1 → vec E.rad η b p = 0 := by
  filter_upwards [vec_ae E.rad h.smooth.continuous (zero_Icc h) hb] with p h1 h2
  rw [h1, h.zero _ fun h' => h2 (hc.trans_lt h'.1), zero_mul]

theorem sum_off (h : Full E n d S α) : (∀ᵐ p ∂volume.restrict (cyl E.rad), ¬n < p.1 → SF E S α p = 0) ∧ ∀ᵐ p ∂volume.restrict (cyl E.rad), ¬n < p.1 → SC E S α p = 0 := by
  constructor
  · filter_upwards [ae_sum (S := S) sn_cont fun R _ => h.tst R] with p h1 h2
    exact h1.trans (Finset.sum_eq_zero fun R _ => by rw [(h.tst R).zero _ fun h' => h2 h'.1, zero_mul])
  · filter_upwards [ae_sum (S := S) cs_cont fun R _ => h.tst R] with p h1 h2
    exact h1.trans (Finset.sum_eq_zero fun R _ => by rw [(h.tst R).zero _ fun h' => h2 h'.1, zero_mul])

/-- **Duality**: the norm beyond `n` is bounded by the pairings with the test pairs. -/
theorem dual (hn : n ∈ E.rad) {z y : P2 E} (h1 : y.fst =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.fst)
    (h2 : y.snd =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.snd) {C : ℝ} (hC : 0 ≤ C) (h : ∀ v ∈ tests E hn, inner ℝ z v ≤ C * ‖v‖) : ‖y‖ ≤ C := by
  have hm : y ∈ (tests E hn).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have z1 : ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → x.fst p = 0 := sin_complete hn _ fun R hR η d hT => by
      have := hx _ (mem_sn hn hT hR)
      rw [real_inner_comm, inner_pair] at this
      change inner ℝ x.fst (vec E.rad η (sn R)) + inner ℝ x.snd (0 : Cyl E.rad) = 0 at this
      rw [inner_zero_right, add_zero] at this
      exact (inner_fun (ae_sn hT R)).symm.trans this
    have z2 : ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → x.snd p = 0 := cos_complete hn _ fun R hR η d hT => by
      have := hx _ (mem_cs hn hT hR)
      rw [real_inner_comm, inner_pair] at this
      change inner ℝ x.fst (0 : Cyl E.rad) + inner ℝ x.snd (vec E.rad η (cs R)) = 0 at this
      rw [inner_zero_right, zero_add] at this
      exact (inner_fun (ae_cs hT R)).symm.trans this
    rw [inner_pair, inner_fun h1, inner_fun h2, integral_eq_zero_of_ae, integral_eq_zero_of_ae, add_zero]
    · filter_upwards [z2] with p hp
      by_cases h : n < p.1
      · simp only [hp h, zero_mul, Pi.zero_apply]
      · simp [indicator_of_notMem (show p ∉ Ioi n ×ˢ (univ : Set ℝ) from fun h' => h h'.1)]
    · filter_upwards [z1] with p hp
      by_cases h : n < p.1
      · simp only [hp h, zero_mul, Pi.zero_apply]
      · simp [indicator_of_notMem (show p ∉ Ioi n ×ˢ (univ : Set ℝ) from fun h' => h h'.1)]
  have h3 : ∀ v ∈ (tests E hn).topologicalClosure, inner ℝ z v ≤ C * ‖v‖ := fun v hv =>
    closure_minimal (s := (tests E hn : Set (P2 E))) (t := {v | inner ℝ z v ≤ C * ‖v‖}) h (isClosed_le (by fun_prop) (by fun_prop)) hv
  have o : ∀ (y z : Cyl E.rad), y =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z → ∀ᵐ p ∂volume.restrict (cyl E.rad), ¬n < p.1 → y p = 0 := fun y z h => by
    filter_upwards [h] with p h1 h2
    rw [h1, indicator_of_notMem fun h' => h2 h'.1]
  have h4 : inner ℝ z y = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_pair, inner_pair, inner_ind h1 (o _ _ h1), inner_ind h2 (o _ _ h2)]
  have h5 := h3 y hm
  rw [h4] at h5
  rcases (norm_nonneg y).eq_or_lt with h6 | h6
  · rw [← h6]; exact hC
  · nlinarith

end WaveTransform.Mover
