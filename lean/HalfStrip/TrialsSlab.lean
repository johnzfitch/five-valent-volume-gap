/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): functions that are sums of modes on each slab `x_i < e^(-s) ≤ x_(i+1)`, and
their integrals over the strip, which are rational multiples of `π / 2` for rational coefficients.
-/
import HalfStrip.TrialsMode

namespace HalfStrip.Trial

open MeasureTheory Set Corner

/-! ### The integrals over `s` and over `t` -/

theorem integral_cos_int (k : ℤ) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t) = if k = 0 then Real.pi else 0 := by
  split_ifs with h
  · simp [h]
  · have hk : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk, integral_cos, Real.sin_int_mul_pi]
    simp

/-- The two families of modes are orthogonal, with squared norm `π / 2`. -/
def IsOrth (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Continuous (φ n)) ∧ ∀ m n, ∫ t in Ioo 0 Real.pi, φ m t * φ n t = if m = n then Real.pi / 2 else 0

theorem orth_aux {φ : ℕ → ℝ → ℝ} (r : ℝ) (h : ∀ m n t, φ m t * φ n t = 1 / 2 * Real.cos (((m : ℤ) - n : ℤ) * t) + r * Real.cos (((m : ℤ) + n + 1 : ℤ) * t))
    (m n : ℕ) : ∫ t in Ioo 0 Real.pi, φ m t * φ n t = if m = n then Real.pi / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp only [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_int, integral_cos_int, ite_eq_right (by omega : ¬ (m : ℤ) + n + 1 = 0),
    mul_zero, add_zero]
  by_cases hmn : m = n
  · simp [hmn]; ring
  · rw [ite_eq_right (by omega), ite_eq_right hmn, mul_zero]

theorem orth_sn : IsOrth sn := ⟨fun n => (sn_smooth n).continuous, orth_aux (-1 / 2) fun m n t => by
  unfold sn; push_cast
  rw [show ((m : ℝ) - n) * t = (m + 1 / 2) * t - (n + 1 / 2) * t by ring, show ((m : ℝ) + n + 1) * t = (m + 1 / 2) * t + (n + 1 / 2) * t by ring,
    Real.cos_add, Real.cos_sub]
  ring⟩

theorem orth_cs : IsOrth cs := ⟨fun n => (cs_smooth n).continuous, orth_aux (1 / 2) fun m n t => by
  unfold cs; push_cast
  rw [show ((m : ℝ) - n) * t = (m + 1 / 2) * t - (n + 1 / 2) * t by ring, show ((m : ℝ) + n + 1) * t = (m + 1 / 2) * t + (n + 1 / 2) * t by ring,
    Real.cos_add, Real.cos_sub]
  ring⟩

/-- The values `s > 0` with `e^(-s) ≤ b`. -/
def ray (b : ℝ) : Set ℝ := {s | 0 < s ∧ Real.exp (-s) ≤ b}

theorem measurableSet_ray (b : ℝ) : MeasurableSet (ray b) :=
  measurableSet_Ioi.inter (measurableSet_le (Real.measurable_exp.comp measurable_neg) measurable_const)

theorem integrableOn_ray (b : ℝ) {m : ℕ} (hm : 0 < m) : IntegrableOn (fun s => Real.exp (-s) ^ m) (ray b) := by
  have h := integrableOn_exp_mul_Ioi (a := -m) (by simpa using hm) 0
  refine (h.congr_fun (fun s _ => ?_) measurableSet_Ioi).mono_set fun s hs => hs.1
  rw [← Real.exp_nat_mul]; ring_nf

theorem integral_ray {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) {m : ℕ} (hm : 0 < m) : ∫ s in ray b, Real.exp (-s) ^ m = b ^ m / m := by
  rcases h0.eq_or_lt with rfl | hb
  · have : ray 0 = ∅ := eq_empty_of_forall_notMem fun s hs => absurd hs.2 (not_le.2 (Real.exp_pos _))
    rw [this, setIntegral_empty, zero_pow hm.ne', zero_div]
  · have hl : 0 ≤ -Real.log b := neg_nonneg.2 (Real.log_nonpos hb.le h1)
    have e1 : ray b =ᵐ[volume] Ioi (-Real.log b) := by
      refine Filter.EventuallyLE.antisymm ?_ (LE.le.eventuallyLE fun s hs => ⟨hl.trans_lt hs, ?_⟩)
      · refine (LE.le.eventuallyLE fun s hs => ?_ : ray b ≤ᵐ[volume] Ici (-Real.log b)).trans Ioi_ae_eq_Ici.symm.le
        have := (Real.le_log_iff_exp_le hb).2 hs.2
        exact mem_Ici.2 (by linarith)
      · refine (Real.le_log_iff_exp_le hb).1 ?_
        have := mem_Ioi.1 hs
        linarith
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [setIntegral_congr_set e1, show (fun s => Real.exp (-s) ^ m) = fun s => Real.exp (-m * s) from funext fun s => by
      rw [← Real.exp_nat_mul]; ring_nf, integral_exp_mul_Ioi (by linarith), show -(m : ℝ) * -Real.log b = m * Real.log b by ring, Real.exp_nat_mul,
      Real.exp_log hb]
    field_simp

/-- The part of the strip with `a < e^(-s) ≤ b`. -/
def slab (a b : ℝ) : Set (ℝ × ℝ) := (ray b \ ray a) ×ˢ Ioo 0 Real.pi

theorem measurableSet_slab (a b : ℝ) : MeasurableSet (slab a b) := ((measurableSet_ray b).diff (measurableSet_ray a)).prod measurableSet_Ioo

theorem slab_subset (a b : ℝ) : slab a b ⊆ strip := fun _ hp => ⟨hp.1.1.1, hp.2⟩

theorem slab_mem {a b : ℝ} {p : ℝ × ℝ} (hp : p ∈ slab a b) : a < Real.exp (-p.1) ∧ Real.exp (-p.1) ≤ b :=
  ⟨not_le.1 fun h => hp.1.2 ⟨hp.1.1.1, h⟩, hp.1.1.2⟩

theorem slab_union {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : slab a b ∪ slab b c = slab a c := by
  unfold slab
  rw [← union_prod]
  congr 1
  ext s
  simp only [ray, mem_union, mem_sdiff, mem_ofPred_eq, not_and, not_le]
  constructor
  · rintro (⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩)
    · exact ⟨⟨a1, a2.trans h2⟩, a3⟩
    · exact ⟨⟨a1, a2⟩, fun h => h1.trans_lt (a3 h)⟩
  · rintro ⟨⟨a1, a2⟩, a3⟩
    rcases le_or_gt (Real.exp (-s)) b with h | h
    · exact .inl ⟨⟨a1, h⟩, a3⟩
    · exact .inr ⟨⟨a1, a2⟩, fun _ => h⟩

theorem slab_disjoint (a b c : ℝ) : Disjoint (slab a b) (slab b c) :=
  disjoint_left.2 fun _ hp hq => absurd (slab_mem hp).2 (not_le.2 (slab_mem hq).1)

theorem slab_strip : slab 0 1 = strip := by
  refine (slab_subset _ _).antisymm fun p hp => ⟨⟨⟨hp.1, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hp.1))⟩, fun h => ?_⟩, hp.2⟩
  exact absurd h.2 (not_le.2 (Real.exp_pos _))

theorem integral_slab {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) {m : ℕ} (hm : 0 < m) (w : ℝ → ℝ) :
    ∫ p in slab a b, Real.exp (-p.1) ^ m * w p.2 = (b ^ m - a ^ m) / m * ∫ t in Ioo 0 Real.pi, w t := by
  unfold slab
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun s => Real.exp (-s) ^ m) w,
    setIntegral_sdiff (measurableSet_ray a) (integrableOn_ray b hm) fun s hs => ⟨hs.1, hs.2.trans hab⟩, integral_ray (h0.trans hab) h1 hm,
    integral_ray h0 (hab.trans h1) hm, sub_div]

/-! ### Bounded functions of `x` and `t` -/

theorem up_bound {f : ℝ × ℝ → ℝ} (hf : Continuous f) : ∃ C, 0 ≤ C ∧ ∀ p ∈ closedStrip, |up f p| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi) hf.continuousOn
  exact ⟨|C|, abs_nonneg _, fun p hp => (hC (Real.exp (-p.1), p.2) ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hp.1)⟩, hp.2⟩).trans (le_abs_self _)⟩

theorem up_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Continuous (up f) := by unfold up; fun_prop

theorem integrable_sq_exp : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1) ^ 2) strip := by
  have h1 : IntegrableOn (fun s : ℝ => Real.exp (-s) ^ 2) (Ioi 0) := by
    refine (integrableOn_ray 1 two_pos).mono_set fun s hs => ⟨hs, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hs))⟩
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const measure_Ioo_lt_top.ne
  have h3 := h1.integrable.mul_prod h2.integrable
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h3
  exact h3.congr (.of_forall fun p => mul_one _)

theorem integrable_up {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun p => Real.exp (-p.1) ^ 2 * up f p) strip := by
  obtain ⟨C, -, hC⟩ := up_bound hf
  refine Integrable.mul_bdd (c := C) integrable_sq_exp (up_continuous hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
  exact hC p (strip_subset_closedStrip hp)

/-! ### Rational integrals -/

/-- A rational multiple of `π / 2`. -/
def IsRat (y : ℝ) : Prop := ∃ q : ℚ, y = q * (Real.pi / 2)

theorem IsRat.add {y z : ℝ} (h1 : IsRat y) (h2 : IsRat z) : IsRat (y + z) := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; exact ⟨a + b, by push_cast; ring⟩

theorem IsRat.smul {y : ℝ} (h1 : IsRat y) (r : ℚ) : IsRat (r * y) := by
  obtain ⟨a, rfl⟩ := h1; exact ⟨r * a, by push_cast; ring⟩

variable {φ : ℕ → ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

theorem mode_cont {K : Type*} [Field K] [Algebra K ℝ] (hφ : IsOrth φ) (hf : f ∈ Mode K φ) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact (continuous_fst.pow _).mul ((hφ.1 _).comp continuous_snd)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx =>
    have : r • x = fun p => algebraMap K ℝ r * x p := by ext p; simp [Algebra.smul_def]
    rw [this]; exact continuous_const.mul hx

/-- Linearity in one factor. -/
theorem rat_linear (hφ : IsOrth φ) {S : Set (ℝ × ℝ)} (hS : S ⊆ strip) (hg : Continuous g)
    (h : ∀ j n, IsRat (∫ p in S, Real.exp (-p.1) ^ 2 * up (fun p => p.1 ^ j * φ n p.2 * g p) p)) (hf : f ∈ Mode ℚ φ) :
    IsRat (∫ p in S, Real.exp (-p.1) ^ 2 * up (fun p => f p * g p) p) := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact h _ _
  | zero => exact ⟨0, by simp [up]⟩
  | add x y hx hy h1 h2 =>
    have i1 : IntegrableOn (fun p => Real.exp (-p.1) ^ 2 * up (fun p => x p * g p) p) S := (integrable_up ((mode_cont hφ hx).mul hg)).mono_set hS
    have i2 : IntegrableOn (fun p => Real.exp (-p.1) ^ 2 * up (fun p => y p * g p) p) S := (integrable_up ((mode_cont hφ hy).mul hg)).mono_set hS
    have e : (fun p => Real.exp (-p.1) ^ 2 * up (fun p => (x + y) p * g p) p) = fun p => Real.exp (-p.1) ^ 2 * up (fun p => x p * g p) p +
        Real.exp (-p.1) ^ 2 * up (fun p => y p * g p) p := by ext p; simp only [up, Pi.add_apply]; ring
    rw [e, integral_add i1 i2]
    exact h1.add h2
  | smul r x hx h1 =>
    have e : (fun p => Real.exp (-p.1) ^ 2 * up (fun p => (r • x) p * g p) p) = fun p => (r : ℝ) * (Real.exp (-p.1) ^ 2 * up (fun p => x p * g p) p) := by
      ext p; simp only [up, Pi.smul_apply, Rat.smul_def]; ring
    rw [e, integral_const_mul]
    exact h1.smul r

theorem slab_rational (hφ : IsOrth φ) {a b : ℚ} (h0 : 0 ≤ (a : ℝ)) (hab : (a : ℝ) ≤ b) (h1 : (b : ℝ) ≤ 1) (hf : f ∈ Mode ℚ φ) (hg : g ∈ Mode ℚ φ) :
    IsRat (∫ p in slab a b, Real.exp (-p.1) ^ 2 * up (fun p => f p * g p) p) := by
  refine rat_linear hφ (slab_subset _ _) (mode_cont hφ hg) (fun j m => ?_) hf
  have h2 := rat_linear hφ (slab_subset a b) (f := g) (g := fun p => p.1 ^ j * φ m p.2) ((continuous_fst.pow _).mul ((hφ.1 _).comp continuous_snd))
    (fun i n => ?_) hg
  · simpa only [mul_comm (g _)] using h2
  · have e : (fun p : ℝ × ℝ => Real.exp (-p.1) ^ 2 * up (fun p => p.1 ^ i * φ n p.2 * (p.1 ^ j * φ m p.2)) p) =
        fun p => Real.exp (-p.1) ^ (i + j + 2) * (fun t => φ n t * φ m t) p.2 := by ext p; simp only [up]; ring
    rw [e, integral_slab h0 hab h1 (by omega) fun t => φ n t * φ m t, hφ.2]
    refine ⟨(b ^ (i + j + 2) - a ^ (i + j + 2)) / ((i + j + 2 : ℕ) : ℚ) * if n = m then 1 else 0, ?_⟩
    split_ifs <;> push_cast <;> ring

/-! ### Functions with modes on each slab -/

/-- On each slab `F` is `x` times a sum of modes, almost everywhere. -/
def Pw (K : Type*) [Field K] [Algebra K ℝ] (φ : ℕ → ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ i < N, ∃ f ∈ Mode K φ, ∀ᵐ p ∂volume.restrict (slab (x i) (x (i + 1))), F p = Real.exp (-p.1) * up f p

/-- The breakpoints of a partition. -/
def Part (N : ℕ) (x : ℕ → ℝ) : Prop := x 0 = 0 ∧ x N = 1 ∧ ∀ i < N, x i < x (i + 1)

theorem Part.mono {N : ℕ} {x : ℕ → ℝ} (h : Part N x) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2.2 j (by omega)).le

theorem Part.nonneg {N : ℕ} {x : ℕ → ℝ} (h : Part N x) {i : ℕ} (hi : i ≤ N) : 0 ≤ x i := h.1 ▸ h.mono (Nat.zero_le i) hi

theorem Part.le_one {N : ℕ} {x : ℕ → ℝ} (h : Part N x) {i : ℕ} (hi : i ≤ N) : x i ≤ 1 := h.2.1 ▸ h.mono hi le_rfl

/-- Induction over the slabs. -/
theorem Part.induct {N : ℕ} {x : ℕ → ℝ} (h : Part N x) {P : Set (ℝ × ℝ) → Prop} (h0 : P ∅)
    (hs : ∀ i < N, P (slab 0 (x i)) → P (slab 0 (x i) ∪ slab (x i) (x (i + 1)))) : P strip := by
  have key : ∀ n ≤ N, P (slab 0 (x n)) := fun n => by
    induction n with
    | zero => intro _; rw [h.1]; simpa [slab] using h0
    | succ n ih =>
      intro hn
      have := hs n hn (ih (by omega))
      rwa [slab_union (h.nonneg (by omega)) (h.2.2 n hn).le] at this
  have := key N le_rfl
  rwa [h.2.1, slab_strip] at this

theorem pw_rational (hφ : IsOrth φ) {N : ℕ} {x : ℕ → ℝ} (h : Part N x) (hq : ∀ i ≤ N, ∃ q : ℚ, x i = q) {F G : ℝ × ℝ → ℝ}
    (hF : Pw ℚ φ N x F) (hG : Pw ℚ φ N x G) : ∃ q : ℚ, ∫ p in strip, F p * G p = q * (Real.pi / 2) := by
  refine (h.induct (P := fun S => IntegrableOn (fun p => F p * G p) S ∧ IsRat (∫ p in S, F p * G p)) ⟨integrableOn_empty, 0, by simp⟩ ?_).2
  rintro i hi ⟨h1, h2⟩
  obtain ⟨f, hf, h3⟩ := hF i hi
  obtain ⟨g, hg, h4⟩ := hG i hi
  have h5 : (fun p => Real.exp (-p.1) ^ 2 * up (fun p => f p * g p) p) =ᵐ[volume.restrict (slab (x i) (x (i + 1)))] fun p => F p * G p := by
    filter_upwards [h3, h4] with p a b
    rw [a, b]; simp only [up]; ring
  have h6 := ((integrable_up ((mode_cont hφ hf).mul (mode_cont hφ hg))).mono_set (slab_subset (x i) (x (i + 1)))).congr h5
  refine ⟨h1.union h6, ?_⟩
  rw [setIntegral_union (slab_disjoint _ _ _) (measurableSet_slab _ _) h1 h6]
  refine h2.add ?_
  rw [← integral_congr_ae h5]
  obtain ⟨a, ha⟩ := hq i hi.le
  obtain ⟨b, hb⟩ := hq (i + 1) hi
  have h7 := h.nonneg hi.le
  have h8 := (h.2.2 i hi).le
  have h9 := h.le_one (Nat.succ_le_of_lt hi)
  rw [ha, hb] at h8 ⊢
  rw [ha] at h7
  rw [Nat.succ_eq_add_one, hb] at h9
  exact slab_rational hφ h7 h8 h9 hf hg

/-- Such functions are bounded by a multiple of `x`. -/
theorem pw_bound {K : Type*} [Field K] [Algebra K ℝ] (hφ : IsOrth φ) {N : ℕ} {x : ℕ → ℝ} (h : Part N x) {F : ℝ × ℝ → ℝ} (hF : Pw K φ N x F) :
    AEStronglyMeasurable F (volume.restrict strip) ∧ ∃ C, 0 ≤ C ∧ ∀ᵐ p ∂volume.restrict strip, |F p| ≤ C * Real.exp (-p.1) := by
  refine h.induct (P := fun S => AEStronglyMeasurable F (volume.restrict S) ∧ ∃ C, 0 ≤ C ∧ ∀ᵐ p ∂volume.restrict S, |F p| ≤ C * Real.exp (-p.1))
    ⟨by simp, 0, le_rfl, by simp⟩ ?_
  rintro i hi ⟨h1, C, hC, h2⟩
  obtain ⟨f, hf, h3⟩ := hF i hi
  obtain ⟨B, hB, h4⟩ := up_bound (mode_cont hφ hf)
  have h5 : Continuous fun p : ℝ × ℝ => Real.exp (-p.1) * up f p := (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-p.1)).mul (up_continuous (mode_cont hφ hf))
  refine ⟨aestronglyMeasurable_union_iff.2 ⟨h1, h5.aestronglyMeasurable.congr (h3.mono fun p hp => hp.symm)⟩, max C B, hC.trans (le_max_left _ _),
    ae_restrict_union_iff _ _ _ |>.2 ⟨h2.mono fun p hp => hp.trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · filter_upwards [h3, ae_restrict_mem (measurableSet_slab _ _)] with p a b
    rw [a, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((h4 p (strip_subset_closedStrip (slab_subset _ _ b))).trans (le_max_right _ _)) (Real.exp_pos _).le

theorem memLp_of_bound {F : ℝ × ℝ → ℝ} (h1 : AEStronglyMeasurable F (volume.restrict strip)) {C : ℝ}
    (h2 : ∀ᵐ p ∂volume.restrict strip, |F p| ≤ C * Real.exp (-p.1)) : MemLp F 2 (volume.restrict strip) := by
  have h3 : MemLp (fun p : ℝ × ℝ => Real.exp (-p.1)) 2 (volume.restrict strip) :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-p.1)).aestronglyMeasurable).2 integrable_sq_exp
  refine h3.of_le_mul h1 (c := C) (h2.mono fun p hp => ?_)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end HalfStrip.Trial
