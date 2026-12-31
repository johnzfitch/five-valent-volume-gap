/-
"Square-root growth in the five-spin crossover", Section 9: what the program of `CertCode` computes (`cell_sound`), as
identities between polynomials in the local variable `x` and half-odd trigonometric series in `t`.
-/
import SquareRootGrowth.CertCode
import ThreeSpin.ShellsWedge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace SquareRootGrowth.Cert

open ThreeSpin.Sh

/-! ### Integers -/

@[simp] theorem pos_eq (n : ℕ) : pos n = (n : ℤ) := by unfold pos; rw [fN_eq]; rfl

theorem isub_eq (a b : ℕ) : isub a b = (a : ℤ) - b := by
  unfold isub
  rw [fN_eq, pos_eq]
  by_cases h : b ≤ a
  · rw [show Nat.ble b a = true from Nat.ble_eq_true_of_le h]
    change ((a - b : ℕ) : ℤ) = _
    omega
  · rw [show Nat.ble b a = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]
    change Int.negSucc ((b - a) - 1) = _
    omega

@[simp] theorem iadd_eq (a b : ℤ) : iadd a b = a + b := by
  cases a with
  | ofNat a => cases b with
    | ofNat b => change pos (a + b) = _; rw [pos_eq]; push_cast; rfl
    | negSucc b => change isub a (b + 1) = _; rw [isub_eq, Int.negSucc_eq]; push_cast; rfl
  | negSucc a => cases b with
    | ofNat b => change isub b (a + 1) = _; rw [isub_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc b =>
      change fN (a + b + 1) Int.negSucc = _
      rw [fN_eq, Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

@[simp] theorem ineg_eq (a : ℤ) : ineg a = -a := by
  cases a with
  | ofNat a => change isub 0 a = _; rw [isub_eq]; simp
  | negSucc a => change pos (a + 1) = _; rw [pos_eq, Int.negSucc_eq]; push_cast; ring

@[simp] theorem imul_eq (a b : ℤ) : imul a b = a * b := by
  cases a with
  | ofNat a => cases b with
    | ofNat b => change pos (a * b) = _; rw [pos_eq]; push_cast; rfl
    | negSucc b =>
      change isub 0 (a * (b + 1)) = _
      rw [isub_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc a => cases b with
    | ofNat b =>
      change isub 0 ((a + 1) * b) = _
      rw [isub_eq, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc b =>
      change pos ((a + 1) * (b + 1)) = _
      rw [pos_eq, Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

theorem ile_sound {a b : ℤ} (h : ile a b = true) : a ≤ b := by
  have e : ile a b = Int.rec (fun _ => true) (fun _ => false) (b + -a) := by unfold ile; rw [iadd_eq, ineg_eq]
  rw [e] at h
  rcases hc : b + -a with n | n
  · have : (0 : ℤ) ≤ b + -a := by rw [hc]; exact Int.natCast_nonneg n
    linarith
  · rw [hc] at h; exact absurd h (by simp)

/-! ### Polynomials -/

/-- the value of a polynomial -/
noncomputable def pv : P → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * pv p x

@[simp] theorem pv_nil (x : ℝ) : pv [] x = 0 := rfl
@[simp] theorem pv_cons (a : ℤ) (p : P) (x : ℝ) : pv (a :: p) x = a + x * pv p x := rfl

@[simp] theorem pv_padd (p q : P) (x : ℝ) : pv (padd p q) x = pv p x + pv q x := by
  induction p generalizing q with
  | nil => change pv q x = _; simp
  | cons a p ih => cases q with
    | nil => change pv (a :: p) x = _; simp
    | cons b q =>
      change pv (iadd a b :: padd p q) x = _
      rw [pv_cons, ih, iadd_eq]; push_cast; simp only [pv_cons]; ring

@[simp] theorem pv_psc (c : ℤ) (p : P) (x : ℝ) : pv (psc c p) x = c * pv p x := by
  induction p with
  | nil => change pv [] x = _; simp
  | cons a p ih =>
    change pv (imul c a :: psc c p) x = _
    rw [pv_cons, ih, imul_eq]; push_cast; simp only [pv_cons]; ring

@[simp] theorem pv_pmul (p q : P) (x : ℝ) : pv (pmul p q) x = pv p x * pv q x := by
  induction p with
  | nil => change pv [] x = _; simp
  | cons a p ih =>
    change pv (fL (pmul p q) fun r => padd (psc a q) (Int.ofNat 0 :: r)) x = _
    rw [fL_eq, pv_padd, pv_psc, pv_cons, ih]; simp only [pv_cons]; simp; ring

theorem pv_pxd (p : P) (x : ℝ) : ∀ k : ℕ, HasDerivAt (fun y => y ^ (k + 1) * pv p y) (x ^ k * pv (pxd p (k + 1)) x) x := by
  induction p with
  | nil => intro k; simpa [pxd] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    intro k
    have h1 := ((hasDerivAt_pow (k + 1) x).mul_const (a : ℝ)).add (ih (k + 1))
    have e : (fun y => y ^ (k + 1) * pv (a :: p) y) = (fun y => y ^ (k + 1) * (a : ℝ)) + fun y => y ^ (k + 1 + 1) * pv p y := by
      funext y; simp only [Pi.add_apply, pv_cons]; ring
    rw [e]
    refine h1.congr_deriv ?_
    change _ = x ^ k * pv (imul (Int.ofNat (k + 1)) a :: pxd p (k + 1 + 1)) x
    rw [pv_cons, imul_eq]
    push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; push_cast; ring

/-- the derivative -/
theorem hasDerivAt_pv (p : P) (x : ℝ) : HasDerivAt (pv p) (pv (pder p) x) x := by
  cases p with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons a p =>
    have h := (pv_pxd p x 0).const_add (a : ℝ)
    simp only [zero_add, pow_one, pow_zero, one_mul] at h
    exact h

/-- `∑ a_k x^{i + k} / (i + k)` -/
noncomputable def pJ : P → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | a :: p, i, x => a * x ^ i / i + pJ p (i + 1) x

theorem hasDerivAt_pJ (p : P) (x : ℝ) : ∀ i : ℕ, HasDerivAt (pJ p (i + 1)) (x ^ i * pv p x) x := by
  induction p with
  | nil => intro i; simpa [pJ] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    intro i
    have h1 := (((hasDerivAt_pow (i + 1) x).const_mul (a : ℝ)).div_const ((i + 1 : ℕ) : ℝ)).add (ih (i + 1))
    refine h1.congr_deriv ?_
    have : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, pv_cons]
    field_simp
    ring

theorem pJ_zero (p : P) : ∀ i : ℕ, pJ p (i + 1) 0 = 0 := by
  induction p with
  | nil => intro i; rfl
  | cons a p ih => intro i; simp [pJ, ih]

theorem itg_sound (l : ℕ) (p : P) (k : ℤ → Bool) : ∀ (i : ℕ) (acc : ℤ), itg l p (i + 1) acc k = true →
    ∃ v : ℤ, k v = true ∧ (v : ℝ) = acc + l * pJ p (i + 1) 1 := by
  induction p with
  | nil => intro i acc h; exact ⟨acc, h, by simp [pJ]⟩
  | cons a p ih =>
    intro i acc h
    have e : itg l (a :: p) (i + 1) acc k = cond (Nat.beq (l % (i + 1)) 0)
      (fI (iadd acc (imul a (Int.ofNat (l / (i + 1))))) fun acc => itg l p (i + 1 + 1) acc k) false := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true h
    rw [fI_eq] at h2
    obtain ⟨v, hv, hv2⟩ := ih _ _ h2
    refine ⟨v, hv, ?_⟩
    have hd : (i + 1) ∣ l := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1)
    rw [hv2, iadd_eq, imul_eq]
    push_cast
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, pJ]
    rw [Nat.cast_div hd (by positivity)]
    push_cast; ring

/-! ### Series -/

/-- `∑ L_n(x) f_n` -/
noncomputable def ser : (ℕ → ℝ) → List P → ℝ → ℝ
  | _, [], _ => 0
  | f, a :: L, x => pv a x * f 0 + ser (fun n => f (n + 1)) L x

/-- `∑ L_n'(x) f_n` -/
noncomputable def serd : (ℕ → ℝ) → List P → ℝ → ℝ
  | _, [], _ => 0
  | f, a :: L, x => pv (pder a) x * f 0 + serd (fun n => f (n + 1)) L x

/-- `∑ L_n(x)²` -/
noncomputable def sq2 : List P → ℝ → ℝ
  | [], _ => 0
  | a :: L, x => pv a x ^ 2 + sq2 L x

theorem ser_smul (c : ℝ) (L : List P) (x : ℝ) : ∀ f : ℕ → ℝ, ser (fun n => c * f n) L x = c * ser f L x := by
  induction L with
  | nil => intro f; simp [ser]
  | cons a L ih => intro f; simp only [ser]; rw [ih fun n => f (n + 1)]; ring

theorem serd_smul (c : ℝ) (L : List P) (x : ℝ) : ∀ f : ℕ → ℝ, serd (fun n => c * f n) L x = c * serd f L x := by
  induction L with
  | nil => intro f; simp [serd]
  | cons a L ih => intro f; simp only [serd]; rw [ih fun n => f (n + 1)]; ring

theorem hasDerivAt_ser (L : List P) (x : ℝ) : ∀ f : ℕ → ℝ, HasDerivAt (ser f L) (serd f L x) x := by
  induction L with
  | nil => intro f; exact hasDerivAt_const x (0 : ℝ)
  | cons a L ih => intro f; exact ((hasDerivAt_pv a x).mul_const (f 0)).add (ih _)

theorem hasDerivAt_ser' (L : List P) (x : ℝ) {t : ℝ} : ∀ {f : ℕ → ℝ → ℝ} {f' : ℕ → ℝ},
    (∀ n, HasDerivAt (f n) (f' n) t) → HasDerivAt (fun t => ser (fun n => f n t) L x) (ser f' L x) t := by
  induction L with
  | nil => intro f f' _; exact hasDerivAt_const t (0 : ℝ)
  | cons a L ih => intro f f' h; exact ((h 0).const_mul (pv a x)).add (ih fun n => h (n + 1))

theorem fLL_eq {α : Type} (L : List P) : ∀ k : List P → α, fLL L k = k L := by
  induction L with
  | nil => intro k; rfl
  | cons p L ih =>
    intro k
    have e : fLL (p :: L) k = fL p fun p => fLL L fun L => k (p :: L) := rfl
    rw [e, fL_eq, ih]

theorem ser_hop (α β : P) (x c : ℝ) (L : List P) : ∀ (pr : P) (f : ℕ → ℝ) (e : ℝ), c * f 0 = f 1 + e →
    (∀ n, c * f (n + 1) = f (n + 2) + f n) → ser f (hop α β L pr) x =
      pv α x * ser f L x + pv β x * (c * ser f L x + pv pr x * f 0 - pv (hd L) x * e) := by
  induction L with
  | nil => intro pr f e _ _; change pv (pmul β pr) x * f 0 + 0 = _; simp [ser, hd]; ring
  | cons a L ih =>
    intro pr f e h0 h
    change pv (padd (pmul α a) (pmul β (padd pr (hd L)))) x * f 0 + ser (fun n => f (n + 1)) (hop α β L a) x = _
    rw [ih a (fun n => f (n + 1)) (f 0) (h 0) fun n => h (n + 1)]
    simp only [pv_padd, pv_pmul, ser, show hd (a :: L) = a from rfl]
    linear_combination (-(pv β x * pv a x)) * h0

theorem ser_sop (x d : ℝ) (L : List P) : ∀ (pr : P) (f g : ℕ → ℝ) (e : ℝ), d * f 0 = e - g 1 →
    (∀ n, d * f (n + 1) = g n - g (n + 2)) → ser g (sop L pr) x = d * ser f L x - pv pr x * g 0 - pv (hd L) x * e := by
  induction L with
  | nil =>
    intro pr f g e _ _
    change pv (psc (Int.negSucc 0) pr) x * g 0 + 0 = _
    simp [ser, hd]
  | cons a L ih =>
    intro pr f g e h0 h
    change pv (padd (hd L) (psc (Int.negSucc 0) pr)) x * g 0 + ser (fun n => g (n + 1)) (sop L a) x = _
    rw [ih a (fun n => f (n + 1)) (fun n => g (n + 1)) (g 0) (h 0) fun n => h (n + 1)]
    simp only [pv_padd, pv_psc, ser, show hd (a :: L) = a from rfl]
    simp
    linear_combination (-pv a x) * h0

theorem ser_madd (γ δ : P) (x : ℝ) (L : List P) : ∀ (M : List P) (f : ℕ → ℝ),
    ser f (madd γ δ L M) x = pv γ x * ser f L x + pv δ x * ser f M x := by
  have h0 : ∀ (M : List P) (f : ℕ → ℝ), ser f (madd γ δ [] M) x = pv δ x * ser f M x := by
    intro M
    induction M with
    | nil => intro f; simp [madd, ser]
    | cons b M ih =>
      intro f
      change pv (pmul δ b) x * f 0 + ser (fun n => f (n + 1)) (madd γ δ [] M) x = _
      rw [ih]; simp only [pv_pmul, ser]; ring
  induction L with
  | nil => intro M f; rw [h0]; simp [ser]
  | cons a L ih =>
    intro M f
    cases M with
    | nil =>
      change pv (pmul γ a) x * f 0 + ser (fun n => f (n + 1)) (madd γ δ L []) x = _
      rw [ih]; simp only [pv_pmul, ser]; ring
    | cons b M =>
      change pv (padd (pmul γ a) (pmul δ b)) x * f 0 + ser (fun n => f (n + 1)) (madd γ δ L M) x = _
      rw [ih]; simp only [pv_padd, pv_pmul, ser]; ring

theorem ser_wop (ε ζ : P) (x : ℝ) (L : List P) : ∀ (j : ℕ) (g : ℕ → ℝ), ser g (wop ε ζ L j) x =
    pv ε x * ser (fun n => ((j : ℝ) + 2 * n) * g n) L x + pv ζ x * serd (fun n => ((j : ℝ) + 2 * n) * g n) L x := by
  induction L with
  | nil => intro j g; change (0 : ℝ) = _; simp [ser, serd]
  | cons a L ih =>
    intro j g
    change pv (psc (Int.ofNat j) (padd (pmul ε a) (pmul ζ (pder a)))) x * g 0 +
      ser (fun n => g (n + 1)) (wop ε ζ L (j + 2)) x = _
    rw [ih]
    have e : (fun n : ℕ => (((j + 2 : ℕ) : ℝ) + 2 * n) * g (n + 1)) = fun n : ℕ => ((j : ℝ) + 2 * ((n + 1 : ℕ) : ℝ)) * g (n + 1) := by
      funext n; push_cast; ring
    rw [e]
    simp only [pv_psc, pv_padd, pv_pmul, ser, serd, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast; ring

theorem sqs_sound (L : List P) (k : P → Bool) : ∀ acc : P, sqs L acc k = true →
    ∃ q, k q = true ∧ ∀ x, pv q x = pv acc x + sq2 L x := by
  induction L with
  | nil => intro acc h; exact ⟨acc, h, fun x => by simp [sq2]⟩
  | cons a L ih =>
    intro acc h
    have e : sqs (a :: L) acc k = fL (pmul a a) fun q => fL (padd acc q) fun acc => sqs L acc k := rfl
    rw [e, fL_eq, fL_eq] at h
    obtain ⟨q, hq, hx⟩ := ih _ h
    exact ⟨q, hq, fun x => by rw [hx, pv_padd, pv_pmul, sq2]; ring⟩

/-! ### Half-odd series -/

noncomputable def sn (t : ℝ) (n : ℕ) : ℝ := Real.sin ((n + 1 / 2) * t)
noncomputable def cn (t : ℝ) (n : ℕ) : ℝ := Real.cos ((n + 1 / 2) * t)

theorem hop_sn (α β : P) (L : List P) (x t : ℝ) :
    ser (sn t) (hop α β L (neg1 L)) x = (pv α x + 2 * Real.cos t * pv β x) * ser (sn t) L x := by
  have h := ser_hop α β x (2 * Real.cos t) L (neg1 L) (sn t) (-sn t 0) (by
    unfold sn
    have e1 : (((1 : ℕ) : ℝ) + 1 / 2) * t = t + (((0 : ℕ) : ℝ) + 1 / 2) * t := by push_cast; ring
    have e2 : -Real.sin ((((0 : ℕ) : ℝ) + 1 / 2) * t) = Real.sin ((((0 : ℕ) : ℝ) + 1 / 2) * t - t) := by
      rw [← Real.sin_neg]; congr 1; push_cast; ring
    rw [e2, e1, Real.sin_sub, Real.sin_add]; ring) fun n => by
    unfold sn
    have e1 : (((n + 2 : ℕ) : ℝ) + 1 / 2) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t + t := by push_cast; ring
    have e2 : ((n : ℝ) + 1 / 2) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t - t := by push_cast; ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]; ring
  rw [h, neg1, pv_psc]; simp; ring

theorem sop_sn (L : List P) (x t : ℝ) :
    ser (cn t) (sop L (neg1 L)) x = 2 * Real.sin t * ser (sn t) L x := by
  have h := ser_sop x (2 * Real.sin t) L (neg1 L) (sn t) (cn t) (cn t 0) (by
    unfold sn cn
    have e1 : (((1 : ℕ) : ℝ) + 1 / 2) * t = t + (((0 : ℕ) : ℝ) + 1 / 2) * t := by push_cast; ring
    have e2 : Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * t) = Real.cos ((((0 : ℕ) : ℝ) + 1 / 2) * t - t) := by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [e2, e1, Real.cos_sub, Real.cos_add]; ring) fun n => by
    unfold sn cn
    have e1 : (((n + 2 : ℕ) : ℝ) + 1 / 2) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t + t := by push_cast; ring
    have e2 : ((n : ℝ) + 1 / 2) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t - t := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  rw [h, neg1, pv_psc]; simp

/-- the frequencies `2n + 1` -/
noncomputable def fr (t : ℝ) (n : ℕ) : ℝ := (((1 : ℕ) : ℝ) + 2 * n) * cn t n

/-- **What a successful run of `cell` proves.** -/
theorem cell_sound {U a h l : ℕ} {M K : ℤ} {u : List P} (H : cell U a h l M K u = true) :
    ∃ (f g : List P) (m c : P),
      (∀ x t, ser (sn t) f x = ((U : ℝ) ^ 2 + (a + h * x) ^ 2 - 2 * U * (a + h * x) * Real.cos t) ^ 2 * ser (sn t) u x) ∧
      (∀ x t, ser (cn t) g x = h * ((U : ℝ) ^ 2 - (a + h * x) ^ 2) * (2 * Real.sin t *
        (2 * U * (a + h * x) * ser (sn t) f x + ((U : ℝ) ^ 2 + (a + h * x) ^ 2) * (2 * Real.cos t * ser (sn t) f x) +
          4 * (U : ℝ) ^ 3 * (a + h * x) ^ 3 * ser (sn t) u x)) -
        8 * (U : ℝ) ^ 2 * (a + h * x) ^ 2 * (3 * h * ser (fr t) f x + (a + h * x) * serd (fr t) f x)) ∧
      (∀ x, pv m x = ((a : ℝ) + h * x) ^ 5 * sq2 f x) ∧ (∀ x, pv c x = ((a : ℝ) + h * x) * sq2 g x) ∧
      (M : ℝ) ≤ l * pJ m 1 1 ∧ l * pJ c 1 1 ≤ (K : ℝ) := by
  unfold cell at H
  simp only [fN_eq, fI_eq, fL_eq, fLL_eq] at H
  set Z : P := [Int.ofNat a, Int.ofNat h] with hZ
  have vZ : ∀ x, pv Z x = a + h * x := fun x => by rw [hZ]; simp [mul_comm]
  set α := padd [Int.ofNat (Nat.mul U U)] (pmul Z Z) with hα
  have vα : ∀ x, pv α x = (U : ℝ) ^ 2 + (a + h * x) ^ 2 := fun x => by rw [hα]; simp [vZ]; ring
  set β := psc (ineg (Int.ofNat U)) Z with hβ
  have vβ : ∀ x, pv β x = -(U : ℝ) * (a + h * x) := fun x => by rw [hβ]; simp [vZ]
  set f1 := hop α β u (neg1 u) with hf1
  set f := hop α β f1 (neg1 f1) with hf
  set w0 := hop (psc (Int.ofNat (Nat.mul 2 U)) Z) α f (neg1 f) with hw0
  set w := madd [1] (psc (Int.ofNat (Nat.mul 4 (Nat.pow U 3))) (pmul (pmul Z Z) Z)) w0 u with hw
  set s := sop w (neg1 w) with hs
  set d := wop [Int.ofNat (Nat.mul 3 h)] Z f 1 with hd
  set g := madd (psc (Int.ofNat h) (padd [Int.ofNat (Nat.mul U U)] (psc (Int.negSucc 0) (pmul Z Z))))
    (psc (imul (Int.negSucc 7) (Int.ofNat (Nat.mul U U))) (pmul Z Z)) s d with hg
  obtain ⟨m, H, hm⟩ := sqs_sound _ _ _ H
  obtain ⟨c, H, hc⟩ := sqs_sound _ _ _ H
  obtain ⟨v, H, hv⟩ := itg_sound _ _ _ 0 0 H
  obtain ⟨v', H, hv'⟩ := itg_sound _ _ _ 0 0 H
  obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true H
  have h1 : (M : ℝ) ≤ v := by exact_mod_cast ile_sound h1
  have h2 : (v' : ℝ) ≤ K := by exact_mod_cast ile_sound h2
  have vf : ∀ x t, ser (sn t) f x =
      ((U : ℝ) ^ 2 + (a + h * x) ^ 2 - 2 * U * (a + h * x) * Real.cos t) ^ 2 * ser (sn t) u x := fun x t => by
    rw [hf, hop_sn, hf1, hop_sn, vα, vβ]; ring
  refine ⟨f, g, pmul (pmul (pmul Z Z) (pmul (pmul Z Z) Z)) m, pmul Z c, vf, fun x t => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have vfr : (fun n : ℕ => (((1 : ℕ) : ℝ) + 2 * n) * cn t n) = fr t := rfl
    rw [hg, ser_madd, hs, sop_sn, hw, ser_madd, hw0, hop_sn, hd, ser_wop, vfr, vα]
    simp [vZ]
    ring
  · rw [pv_pmul, hm]; simp only [pv_pmul, vZ, pv_nil]; ring
  · rw [pv_pmul, hc]; simp only [vZ, pv_nil]; ring
  · rw [hv] at h1; simpa using h1
  · rw [hv'] at h2; simpa using h2

end SquareRootGrowth.Cert
