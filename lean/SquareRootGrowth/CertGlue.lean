/-
"Square-root growth in the five-spin crossover", Section 9: functions of class `C²` that are polynomials on each cell.
-/
import SquareRootGrowth.CertPoly
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace SquareRootGrowth.Cert

open Filter Topology Set

/-! ### Gluing two functions -/

noncomputable def glue (a : ℝ) (f q : ℝ → ℝ) (z : ℝ) : ℝ := if z ≤ a then f z else q z

theorem glue_continuous {a : ℝ} {f q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous q) (h : f a = q a) :
    Continuous (glue a f q) :=
  hf.if_le hq continuous_id continuous_const fun z hz => by rw [show z = a from hz]; exact h

theorem glue_hasDerivAt {a : ℝ} {f q : ℝ → ℝ} (hf : Differentiable ℝ f) (hq : Differentiable ℝ q) (h : f a = q a)
    (h' : deriv f a = deriv q a) (z : ℝ) : HasDerivAt (glue a f q) (glue a (deriv f) (deriv q) z) z := by
  rcases lt_trichotomy z a with hz | rfl | hz
  · rw [show glue a (deriv f) (deriv q) z = deriv f z from ite_eq_left hz.le]
    refine (hf z).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with y hy
    exact ite_eq_left (le_of_lt hy)
  · rw [show glue z (deriv f) (deriv q) z = deriv f z from ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt (glue z f q) (deriv f z) (Iic z) z :=
      (hf z).hasDerivAt.hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have h2 : HasDerivWithinAt (glue z f q) (deriv f z) (Ici z) z := by
      rw [h']
      have e : ∀ y ∈ Ici z, glue z f q y = q y := fun y hy => by
        unfold glue
        split_ifs with hy'
        · rw [le_antisymm hy' hy, h]
        · rfl
      exact (hq z).hasDerivAt.hasDerivWithinAt.congr e (e z self_mem_Ici)
    have := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [show glue a (deriv f) (deriv q) z = deriv q z from ite_eq_right (not_le.2 hz)]
    refine (hq z).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact ite_eq_right (not_le.2 hy)

theorem contDiff_two_iff' {f : ℝ → ℝ} :
    ContDiff ℝ 2 f ↔ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
  simp

theorem glue_contDiff {a : ℝ} {f q : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hq : ContDiff ℝ 2 q) (h : f a = q a)
    (h' : deriv f a = deriv q a) (h'' : deriv (deriv f) a = deriv (deriv q) a) : ContDiff ℝ 2 (glue a f q) := by
  rw [contDiff_two_iff'] at hf hq ⊢
  have e1 : deriv (glue a f q) = glue a (deriv f) (deriv q) := funext fun z => (glue_hasDerivAt hf.1 hq.1 h h' z).deriv
  have e2 : deriv (glue a (deriv f) (deriv q)) = glue a (deriv (deriv f)) (deriv (deriv q)) :=
    funext fun z => (glue_hasDerivAt hf.2.1 hq.2.1 h' h'' z).deriv
  refine ⟨fun z => (glue_hasDerivAt hf.1 hq.1 h h' z).differentiableAt, ?_, ?_⟩
  · rw [e1]; exact fun z => (glue_hasDerivAt hf.2.1 hq.2.1 h' h'' z).differentiableAt
  · rw [e1, e2]; exact glue_continuous hf.2.2 hq.2.2 h''

/-! ### The checks of the joins -/

theorem ieq_sound {a b : ℤ} (h : ieq a b = true) : a = b := by
  have e : ieq a b = Int.rec (fun n => Nat.beq n 0) (fun _ => false) (a + -b) := by unfold ieq; rw [iadd_eq, ineg_eq]
  rw [e] at h
  rcases hc : a + -b with n | n
  · rw [hc] at h
    have : n = 0 := Nat.eq_of_beq_eq_true h
    subst this
    have : a + -b = 0 := hc
    linarith
  · rw [hc] at h; exact absurd h (by simp)

theorem sm_eq (p : P) : ((sm p : ℤ) : ℝ) = pv p 1 := by
  induction p with
  | nil => simp [sm]
  | cons a p ih =>
    change ((iadd a (sm p) : ℤ) : ℝ) = _
    rw [iadd_eq]; push_cast; rw [ih, pv_cons]; ring

theorem h0_eq (p : P) : ((h0 p : ℤ) : ℝ) = pv p 0 := by
  cases p with
  | nil => simp [h0]
  | cons a p => simp [h0]

/-- the join of two polynomials -/
def Jn (h' h : ℕ) (p q : P) : Prop := pv p 1 = pv q 0 ∧ h * pv (pder p) 1 = h' * pv (pder q) 0 ∧
  (h : ℝ) ^ 2 * pv (pder (pder p)) 1 = (h' : ℝ) ^ 2 * pv (pder (pder q)) 0

theorem j1_sound {h' h : ℕ} {p q : P} (H : j1 h' h p q = true) : Jn h' h p q := by
  unfold j1 at H
  obtain ⟨H1, H2⟩ := ThreeSpin.Sh.cond_true H
  simp only [ThreeSpin.Sh.fL_eq] at H2
  obtain ⟨H2, H3⟩ := ThreeSpin.Sh.cond_true H2
  have H1 := congrArg (Int.cast (R := ℝ)) (ieq_sound H1)
  have H2 := congrArg (Int.cast (R := ℝ)) (ieq_sound H2)
  have H3 := congrArg (Int.cast (R := ℝ)) (ieq_sound H3)
  simp only [imul_eq, Int.cast_mul, sm_eq, h0_eq] at H1 H2 H3
  refine ⟨H1, by simpa using H2, ?_⟩
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at H3
  have e : ∀ n : ℕ, ((Nat.mul n n : ℕ) : ℝ) = (n : ℝ) ^ 2 := fun n => by rw [pow_two]; exact Nat.cast_mul n n
  rwa [e, e] at H3

theorem Jn_nil (h' h : ℕ) : Jn h' h [] [] := by simp [Jn, pder]

theorem jn_sound {h' h : ℕ} (L : List P) : ∀ M : List P, jn h' h L M = true → ∀ n, Jn h' h (L.getD n []) (M.getD n []) := by
  have h0 : ∀ M : List P, jn h' h [] M = true → ∀ n, Jn h' h [] (M.getD n []) := by
    intro M
    induction M with
    | nil => intro _ n; simpa using Jn_nil h' h
    | cons q M ih =>
      intro H n
      obtain ⟨H1, H2⟩ := ThreeSpin.Sh.cond_true (b := j1 h' h [] q) (c := jn h' h [] M) H
      cases n with
      | zero => simpa using j1_sound H1
      | succ n => simpa using ih H2 n
  induction L with
  | nil => intro M H n; simpa using h0 M H n
  | cons p L ih =>
    intro M H n
    cases M with
    | nil =>
      obtain ⟨H1, H2⟩ := ThreeSpin.Sh.cond_true (b := j1 h' h p []) (c := jn h' h L []) H
      cases n with
      | zero => simpa using j1_sound H1
      | succ n => simpa using ih [] H2 n
    | cons q M =>
      obtain ⟨H1, H2⟩ := ThreeSpin.Sh.cond_true (b := j1 h' h p q) (c := jn h' h L M) H
      cases n with
      | zero => simpa using j1_sound H1
      | succ n => simpa using ih M H2 n

theorem jz_sound (L : List P) (H : jz L = true) : ∀ n, pv (L.getD n []) 1 = 0 := by
  induction L with
  | nil => intro n; simp
  | cons p L ih =>
    intro n
    obtain ⟨H1, H2⟩ := ThreeSpin.Sh.cond_true (b := ieq (sm p) (Int.ofNat 0)) (c := jz L) H
    cases n with
    | zero =>
      have := congrArg (Int.cast (R := ℝ)) (ieq_sound H1)
      rw [sm_eq] at this; simpa using this
    | succ n => simpa using ih H2 n

/-! ### The cells -/

/-- the cell `a ≤ Z ≤ a + h`, its modes and the bounds of its two integrals -/
structure Cl where
  a : ℕ
  h : ℕ
  M : ℤ
  K : ℤ
  T : List P

/-- the mode `n` on one cell -/
noncomputable def lc (c : Cl) (n : ℕ) (z : ℝ) : ℝ := pv (c.T.getD n []) ((z - c.a) / c.h)

/-- the mode `n`; the cells in descending order -/
noncomputable def md : List Cl → ℕ → ℝ → ℝ
  | [], _ => fun _ => 0
  | c :: r, n => glue c.a (md r n) (lc c n)

/-- the cells are consecutive, below `b`, and join smoothly -/
def Ch : ℕ → List Cl → Prop
  | _, [] => True
  | b, c :: r => 0 < c.a ∧ 0 < c.h ∧ c.a + c.h = b ∧ Ch c.a r ∧
    ∀ n, match r with
      | [] => Jn 1 c.h [] (c.T.getD n [])
      | c' :: _ => Jn c'.h c.h (c'.T.getD n []) (c.T.getD n [])

theorem hasDerivAt_lc (p : P) (a h z : ℝ) :
    HasDerivAt (fun z => pv p ((z - a) / h)) (pv (pder p) ((z - a) / h) / h) z := by
  have := (hasDerivAt_pv p ((z - a) / h)).comp z (((hasDerivAt_id z).sub_const a).div_const h)
  refine this.congr_deriv ?_; ring

theorem deriv_lc (p : P) (a h : ℝ) : deriv (fun z => pv p ((z - a) / h)) = fun z => pv (pder p) ((z - a) / h) / h :=
  funext fun z => (hasDerivAt_lc p a h z).deriv

theorem deriv2_lc (p : P) (a h : ℝ) :
    deriv (deriv fun z => pv p ((z - a) / h)) = fun z => pv (pder (pder p)) ((z - a) / h) / h / h := by
  rw [deriv_lc]; funext z; exact ((hasDerivAt_lc (pder p) a h z).div_const h).deriv

theorem dlc (c : Cl) (n : ℕ) : deriv (lc c n) = fun z => pv (pder (c.T.getD n [])) ((z - c.a) / c.h) / c.h := deriv_lc _ _ _
theorem d2lc (c : Cl) (n : ℕ) :
    deriv (deriv (lc c n)) = fun z => pv (pder (pder (c.T.getD n []))) ((z - c.a) / c.h) / c.h / c.h := deriv2_lc _ _ _

theorem contDiff_lc (p : P) (a h : ℝ) : ContDiff ℝ 2 fun z => pv p ((z - a) / h) := by
  rw [contDiff_two_iff', deriv2_lc, deriv_lc]
  refine ⟨fun z => (hasDerivAt_lc p a h z).differentiableAt,
    fun z => ((hasDerivAt_lc (pder p) a h z).div_const h).differentiableAt, ?_⟩
  have : Continuous fun z => pv (pder (pder p)) ((z - a) / h) :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_lc _ a h z).continuousAt
  exact (this.div_const h).div_const h

/-- the polynomial below the point `b` -/
noncomputable def tp : List Cl → ℕ → ℝ → ℝ
  | [], _ => fun _ => 0
  | c :: _, n => lc c n

theorem md_near {b : ℕ} {L : List Cl} (h : Ch b L) (n : ℕ) : md L n =ᶠ[𝓝 (b : ℝ)] tp L n := by
  cases L with
  | nil => exact EventuallyEq.rfl
  | cons c r =>
    obtain ⟨_, h1, h2, _⟩ := h
    have : (c.a : ℝ) < b := by exact_mod_cast (by omega : c.a < b)
    filter_upwards [Ioi_mem_nhds this] with z hz
    exact ite_eq_right (not_le.2 hz)

theorem md_contDiff : ∀ {b : ℕ} {L : List Cl}, Ch b L → ∀ n, ContDiff ℝ 2 (md L n)
  | _, [], _, _ => contDiff_const
  | b, c :: r, h, n => by
    obtain ⟨ha, hh, hb, hr, hj⟩ := h
    have hh' : (c.h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    have e0 := (md_near hr n)
    have e1 := e0.deriv
    have e2 := e1.deriv
    refine glue_contDiff (md_contDiff hr n) (contDiff_lc _ _ _) ?_ ?_ ?_
    · rw [e0.eq_of_nhds]
      cases r with
      | nil => have := (hj n).1; simp only [tp, lc]; simpa using this
      | cons c' r' =>
        have h1 := (hj n).1
        obtain ⟨_, h2, h3, _⟩ := hr
        have h2' : (c'.h : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
        have h3' : (c'.a : ℝ) + c'.h = c.a := by exact_mod_cast h3
        simp only [tp, lc]
        rw [← h3', show ((c'.a : ℝ) + c'.h - c'.a) / c'.h = 1 by field_simp; ring, h1]; simp
    · rw [e1.eq_of_nhds]
      cases r with
      | nil =>
        have := (hj n).2.1
        rw [show pder [] = [] from rfl, pv_nil, mul_zero, Nat.cast_one, one_mul] at this
        simp only [tp, dlc, sub_self, zero_div, ← this, deriv_const]
      | cons c' r' =>
        have h1 := (hj n).2.1
        obtain ⟨_, h2, h3, _⟩ := hr
        have h2' : (c'.h : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
        have h3' : (c'.a : ℝ) + c'.h = c.a := by exact_mod_cast h3
        simp only [tp, dlc]
        rw [← h3', show ((c'.a : ℝ) + c'.h - c'.a) / c'.h = 1 by field_simp; ring]
        simp only [sub_self, zero_div]
        rw [div_eq_div_iff h2' hh']; linarith
    · rw [e2.eq_of_nhds]
      cases r with
      | nil =>
        have := (hj n).2.2
        rw [show pder (pder []) = [] from rfl, pv_nil, mul_zero, Nat.cast_one, one_pow, one_mul] at this
        simp only [tp, d2lc, sub_self, zero_div, ← this, deriv_const']
      | cons c' r' =>
        have h1 := (hj n).2.2
        obtain ⟨_, h2, h3, _⟩ := hr
        have h2' : (c'.h : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
        have h3' : (c'.a : ℝ) + c'.h = c.a := by exact_mod_cast h3
        simp only [tp, d2lc]
        rw [← h3', show ((c'.a : ℝ) + c'.h - c'.a) / c'.h = 1 by field_simp; ring]
        simp only [sub_self, zero_div]
        rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]; linarith

theorem md_zero {z : ℝ} : ∀ {L : List Cl}, (∀ c ∈ L, z ≤ c.a) → ∀ n, md L n z = 0
  | [], _, _ => rfl
  | c :: r, h, n => by
    rw [md, glue, ite_eq_left (h c List.mem_cons_self)]
    exact md_zero (fun c' hc => h c' (List.mem_cons_of_mem _ hc)) n

end SquareRootGrowth.Cert
