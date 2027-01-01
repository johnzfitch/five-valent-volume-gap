/-
"The Spectrum on the Half-Strip", Section "A convergent family of upper bounds": what the program of `NumberCode` computes (`pcell_sound`).
-/
import HalfStrip.NumberCode
import SquareRootGrowth.CertGlue

namespace HalfStrip.Number

open ThreeSpin.Sh hiding hd
open SquareRootGrowth.Cert

/-! ### The value at `b` -/

@[simp] theorem ev_nil (b : ℤ) : ev b [] = 0 := rfl
theorem ev_cons (b a : ℤ) (p : P) : ev b (a :: p) = a + b * ev b p := by
  change iadd a (imul b (ev b p)) = _; simp

theorem ev_eq (b : ℤ) (p : P) : (ev b p : ℝ) = pv p b := by
  induction p with
  | nil => simp
  | cons a p ih => rw [ev_cons]; push_cast; rw [ih, pv_cons]

theorem ev_padd (b : ℤ) (p q : P) : ev b (padd p q) = ev b p + ev b q := by
  have : (ev b (padd p q) : ℝ) = ev b p + ev b q := by simp only [ev_eq, pv_padd]
  exact_mod_cast this
theorem ev_psc (b c : ℤ) (p : P) : ev b (psc c p) = c * ev b p := by
  have : (ev b (psc c p) : ℝ) = c * ev b p := by simp only [ev_eq, pv_psc]
  exact_mod_cast this
theorem ev_pmul (b : ℤ) (p q : P) : ev b (pmul p q) = ev b p * ev b q := by
  have : (ev b (pmul p q) : ℝ) = ev b p * ev b q := by simp only [ev_eq, pv_pmul]
  exact_mod_cast this
theorem ev_const (b c : ℤ) : ev b [c] = c := by rw [ev_cons]; simp

theorem evs_eq (b : ℤ) (L : List P) : evs b L = L.map (ev b) := by
  induction L with
  | nil => rfl
  | cons p L ih => change ev b p :: evs b L = _; rw [ih]; rfl

theorem phd_eq (b : ℤ) (L : List P) : phd (L.map (ev b)) = ev b (hd L) := by cases L <;> rfl

theorem phop_eq (b : ℤ) (α β : P) (L : List P) : ∀ pr : P,
    phop (ev b α) (ev b β) (L.map (ev b)) (ev b pr) = (hop α β L pr).map (ev b) := by
  induction L with
  | nil => intro pr; change [imul (ev b β) (ev b pr)] = [ev b (pmul β pr)]; rw [ev_pmul, imul_eq]
  | cons a L ih =>
    intro pr
    change iadd (imul (ev b α) (ev b a)) (imul (ev b β) (iadd (ev b pr) (phd (L.map (ev b))))) ::
      phop (ev b α) (ev b β) (L.map (ev b)) (ev b a) = ev b (padd (pmul α a) (pmul β (padd pr (hd L)))) :: (hop α β L a).map (ev b)
    rw [ih, phd_eq]; simp only [ev_padd, ev_pmul, iadd_eq, imul_eq]

theorem ev_neg1 (b : ℤ) (L : List P) : ineg (phd (L.map (ev b))) = ev b (neg1 L) := by
  rw [phd_eq, neg1, ev_psc, ineg_eq]; simp

theorem phop'_eq (b : ℤ) (α β : P) (L : List P) :
    phop' (ev b α) (ev b β) (L.map (ev b)) = (hop α β L (neg1 L)).map (ev b) := by
  unfold phop'; rw [ev_neg1, phop_eq]

theorem psop_eq (b : ℤ) (L : List P) : ∀ pr : P, psop (L.map (ev b)) (ev b pr) = (sop L pr).map (ev b) := by
  induction L with
  | nil => intro pr; change [ineg (ev b pr)] = [ev b (psc (Int.negSucc 0) pr)]; rw [ev_psc, ineg_eq]; simp
  | cons a L ih =>
    intro pr
    change iadd (phd (L.map (ev b))) (ineg (ev b pr)) :: psop (L.map (ev b)) (ev b a) =
      ev b (padd (hd L) (psc (Int.negSucc 0) pr)) :: (sop L a).map (ev b)
    rw [ih, phd_eq, ev_padd, ev_psc, ineg_eq, iadd_eq]; simp

theorem pmadd_eq (b : ℤ) (γ δ : P) (L : List P) : ∀ M : List P,
    pmadd (ev b γ) (ev b δ) (L.map (ev b)) (M.map (ev b)) = (madd γ δ L M).map (ev b) := by
  have h0 : ∀ M : List P, pmadd (ev b γ) (ev b δ) [] (M.map (ev b)) = (madd γ δ [] M).map (ev b) := by
    intro M
    induction M with
    | nil => rfl
    | cons c M ih =>
      change imul (ev b δ) (ev b c) :: pmadd (ev b γ) (ev b δ) [] (M.map (ev b)) = ev b (pmul δ c) :: (madd γ δ [] M).map (ev b)
      rw [ih, ev_pmul, imul_eq]
  induction L with
  | nil => exact h0
  | cons a L ih =>
    intro M
    cases M with
    | nil =>
      change imul (ev b γ) (ev b a) :: pmadd (ev b γ) (ev b δ) (L.map (ev b)) (([] : List P).map (ev b)) =
        ev b (pmul γ a) :: (madd γ δ L []).map (ev b)
      rw [ih, ev_pmul, imul_eq]
    | cons c M =>
      change iadd (imul (ev b γ) (ev b a)) (imul (ev b δ) (ev b c)) :: pmadd (ev b γ) (ev b δ) (L.map (ev b)) (M.map (ev b)) =
        ev b (padd (pmul γ a) (pmul δ c)) :: (madd γ δ L M).map (ev b)
      rw [ih, ev_padd, ev_pmul, ev_pmul, imul_eq, imul_eq, iadd_eq]

/-- `(2n + j) L_n` -/
noncomputable def frl : List P → ℕ → List P
  | [], _ => []
  | a :: L, j => psc (Int.ofNat j) a :: frl L (j + 2)

theorem pfr_eq (b : ℤ) (L : List P) : ∀ j : ℕ, pfr (L.map (ev b)) j = (frl L j).map (ev b) := by
  induction L with
  | nil => intro j; rfl
  | cons a L ih =>
    intro j
    change imul (Int.ofNat j) (ev b a) :: pfr (L.map (ev b)) (j + 2) = ev b (psc (Int.ofNat j) a) :: (frl L (j + 2)).map (ev b)
    rw [ih, ev_psc, imul_eq]

/-- the sum of the squares, unpacked -/
noncomputable def sqL : List P → P
  | [] => []
  | a :: L => padd (pmul a a) (sqL L)

theorem psq_eq (b : ℤ) (L : List P) : psq (L.map (ev b)) = ev b (sqL L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change iadd (imul (ev b a) (ev b a)) (psq (L.map (ev b))) = ev b (padd (pmul a a) (sqL L))
    rw [ih, ev_padd, ev_pmul, iadd_eq, imul_eq]

theorem pv_sqL (L : List P) (x : ℝ) : pv (sqL L) x = sq2 L x := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [sqL, pv_padd, pv_pmul, ih, sq2]; ring

/-! ### The sum of the absolute values -/

theorem nab_eq (a : ℤ) : nab a = a.natAbs := by cases a <;> rfl

@[simp] theorem n1_nil : n1 [] = 0 := rfl
@[simp] theorem n1_cons (a : ℤ) (p : P) : n1 (a :: p) = a.natAbs + n1 p := by
  change nab a + n1 p = _; rw [nab_eq]
@[simp] theorem nn_nil : nn [] = 0 := rfl
@[simp] theorem nn_cons (a : P) (L : List P) : nn (a :: L) = n1 a + nn L := rfl

theorem n1_padd (p : P) : ∀ q : P, n1 (padd p q) ≤ n1 p + n1 q := by
  induction p with
  | nil => intro q; change n1 q ≤ _; simp
  | cons a p ih =>
    intro q
    cases q with
    | nil => change n1 (a :: p) ≤ _; simp
    | cons b q =>
      change n1 (iadd a b :: padd p q) ≤ _
      have := ih q
      have := Int.natAbs_add_le a b
      simp only [n1_cons, iadd_eq]; omega

theorem n1_psc (c : ℤ) (p : P) : n1 (psc c p) = c.natAbs * n1 p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change n1 (imul c a :: psc c p) = _
    rw [n1_cons, n1_cons, ih, imul_eq, Int.natAbs_mul]; ring

theorem n1_pmul (p q : P) : n1 (pmul p q) ≤ n1 p * n1 q := by
  induction p with
  | nil => simp [pmul]
  | cons a p ih =>
    change n1 (fL (pmul p q) fun r => padd (psc a q) (Int.ofNat 0 :: r)) ≤ _
    rw [fL_eq]
    refine (n1_padd _ _).trans ?_
    rw [n1_psc, n1_cons, n1_cons, add_mul]
    simpa using ih

theorem n1_hd (L : List P) : n1 (hd L) ≤ nn L := by cases L <;> simp [hd]

theorem n1_neg1 (L : List P) : n1 (neg1 L) = n1 (hd L) := by rw [neg1, n1_psc]; simp

theorem nn_hop (α β : P) (L : List P) : ∀ pr : P,
    nn (hop α β L pr) + n1 β * n1 (hd L) ≤ n1 α * nn L + n1 β * (2 * nn L + n1 pr) := by
  induction L with
  | nil =>
    intro pr
    change (n1 (pmul β pr) + 0) + n1 β * 0 ≤ _
    simpa using n1_pmul β pr
  | cons a L ih =>
    intro pr
    change (n1 (padd (pmul α a) (pmul β (padd pr (hd L)))) + nn (hop α β L a)) + n1 β * n1 a ≤ _
    have h1 := ih a
    have h2 := n1_padd (pmul α a) (pmul β (padd pr (hd L)))
    have h3 := n1_pmul α a
    have h4 : n1 (pmul β (padd pr (hd L))) ≤ n1 β * (n1 pr + n1 (hd L)) :=
      (n1_pmul _ _).trans (Nat.mul_le_mul_left _ (n1_padd _ _))
    rw [nn_cons]
    nlinarith

theorem nn_hop' {α β : P} {L : List P} {a b n : ℕ} (ha : n1 α ≤ a) (hb : n1 β ≤ b) (hn : nn L ≤ n) :
    nn (hop α β L (neg1 L)) ≤ bh a b n := by
  have h := nn_hop α β L (neg1 L)
  rw [n1_neg1] at h
  have h1 := n1_hd L
  have h2 : n1 α * nn L ≤ a * n := Nat.mul_le_mul ha hn
  have h3 : n1 β * nn L ≤ b * n := Nat.mul_le_mul hb hn
  change _ ≤ (a + 3 * b) * n
  nlinarith

theorem nn_sop (L : List P) : ∀ pr : P, nn (sop L pr) + n1 (hd L) ≤ 2 * nn L + n1 pr := by
  induction L with
  | nil => intro pr; change (n1 (psc (Int.negSucc 0) pr) + 0) + 0 ≤ _; rw [n1_psc]; simp
  | cons a L ih =>
    intro pr
    change (n1 (padd (hd L) (psc (Int.negSucc 0) pr)) + nn (sop L a)) + n1 a ≤ _
    have h1 := ih a
    have h2 := n1_padd (hd L) (psc (Int.negSucc 0) pr)
    rw [n1_psc] at h2
    simp only [Int.natAbs_negSucc, zero_add, Nat.succ_eq_add_one, one_mul] at h2
    rw [nn_cons]; omega

theorem nn_madd {γ δ : P} {c d : ℕ} (hc : n1 γ ≤ c) (hd : n1 δ ≤ d) (L : List P) : ∀ M : List P,
    nn (madd γ δ L M) ≤ c * nn L + d * nn M := by
  have h1 : ∀ a, n1 (pmul γ a) ≤ c * n1 a := fun a => (n1_pmul _ _).trans (Nat.mul_le_mul_right _ hc)
  have h2 : ∀ a, n1 (pmul δ a) ≤ d * n1 a := fun a => (n1_pmul _ _).trans (Nat.mul_le_mul_right _ hd)
  have h0 : ∀ M : List P, nn (madd γ δ [] M) ≤ d * nn M := by
    intro M
    induction M with
    | nil => simp [madd]
    | cons b M ih =>
      change n1 (pmul δ b) + nn (madd γ δ [] M) ≤ _
      have := h2 b; rw [nn_cons]; nlinarith
  induction L with
  | nil => intro M; simpa using h0 M
  | cons a L ih =>
    intro M
    cases M with
    | nil =>
      change n1 (pmul γ a) + nn (madd γ δ L []) ≤ _
      have := h1 a; have := ih []; rw [nn_cons]; nlinarith
    | cons b M =>
      change n1 (padd (pmul γ a) (pmul δ b)) + nn (madd γ δ L M) ≤ _
      have := h1 a; have := h2 b; have := ih M; have := n1_padd (pmul γ a) (pmul δ b)
      rw [nn_cons, nn_cons]; nlinarith

theorem frl_length (L : List P) : ∀ j, (frl L j).length = L.length := by
  induction L with
  | nil => intro j; rfl
  | cons a L ih => intro j; simp [frl, ih]

theorem nn_frl (L : List P) : ∀ j, nn (frl L j) ≤ (j + 2 * L.length) * nn L := by
  induction L with
  | nil => intro j; simp [frl]
  | cons a L ih =>
    intro j
    have h := ih (j + 2)
    simp only [frl, nn_cons, n1_psc, List.length_cons, Int.ofNat_eq_natCast, Int.natAbs_natCast]
    have : j + 2 * (L.length + 1) = j + 2 + 2 * L.length := by ring
    rw [this]
    nlinarith [Nat.zero_le (n1 a * (2 + 2 * L.length))]

theorem n1_sqL (L : List P) : n1 (sqL L) ≤ nn L * nn L := by
  induction L with
  | nil => simp [sqL]
  | cons a L ih =>
    have h1 := n1_padd (pmul a a) (sqL L)
    have h2 := n1_pmul a a
    rw [sqL, nn_cons]; nlinarith [Nat.zero_le (n1 a * nn L)]

/-! ### The digits -/

theorem lt1_sound {H : ℕ} (p : P) (h : lt1 H p = true) : ∀ a ∈ p, a.natAbs < H := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true (b := Nat.ble (Nat.succ (nab a)) H) (c := lt1 H p) h
    have h1 := Nat.le_of_ble_eq_true h1
    rw [nab_eq] at h1
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h1
    · exact ih h2 c hc

theorem lt_of_n1 {H : ℕ} (p : P) (h : n1 p < H) : ∀ a ∈ p, a.natAbs < H := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [n1_cons] at h
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · exact ih (by omega) c hc

/-- a value `a + 2H e` determines `a` and `e` -/
theorem digit {H : ℕ} {a c e e' : ℤ} (ha : a.natAbs < H) (hc : c.natAbs < H)
    (h : a + (2 * H : ℕ) * e = c + (2 * H : ℕ) * e') : a = c ∧ e = e' := by
  have h0 : a - c = (2 * H : ℕ) * (e' - e) := by linarith
  have h1 : (a - c).natAbs < 2 * H := by omega
  have h2 : e' - e = 0 := by
    by_contra hne
    have : 1 ≤ (e' - e).natAbs := by omega
    rw [h0, Int.natAbs_mul, Int.natAbs_natCast] at h1
    nlinarith
  rw [h2, mul_zero] at h0
  omega

theorem digits {H : ℕ} (hH : 0 < H) (p : P) : ∀ q : P, (∀ a ∈ p, a.natAbs < H) → (∀ a ∈ q, a.natAbs < H) →
    ev ((2 * H : ℕ) : ℤ) p = ev ((2 * H : ℕ) : ℤ) q → ∀ x, pv p x = pv q x := by
  have h0 : ∀ q : P, (∀ a ∈ q, a.natAbs < H) → 0 = ev ((2 * H : ℕ) : ℤ) q → ∀ x, 0 = pv q x := by
    intro q
    induction q with
    | nil => intros; rfl
    | cons c q ih =>
      intro hq h x
      rw [ev_cons] at h
      obtain ⟨h1, h2⟩ := digit (H := H) (a := 0) (e := 0) (by simpa using hH) (hq c List.mem_cons_self) (by simpa using h)
      rw [pv_cons, ← h1, ← ih (fun a ha => hq a (List.mem_cons_of_mem _ ha)) h2 x]; simp
  induction p with
  | nil => intro q _ hq h x; exact h0 q hq h x
  | cons a p ih =>
    intro q hp hq h x
    cases q with
    | nil => exact (h0 (a :: p) hp h.symm x).symm
    | cons c q =>
      rw [ev_cons, ev_cons] at h
      obtain ⟨h1, h2⟩ := digit (hp a List.mem_cons_self) (hq c List.mem_cons_self) h
      rw [pv_cons, pv_cons, h1, ih q (fun a ha => hp a (List.mem_cons_of_mem _ ha)) (fun a ha => hq a (List.mem_cons_of_mem _ ha)) h2 x]

theorem okq_sound {H n : ℕ} {q : P} {L : List P} (hn : nn L ≤ n)
    (h : okq H ((2 * H : ℕ) : ℤ) q (ev ((2 * H : ℕ) : ℤ) (sqL L)) n = true) (x : ℝ) : pv q x = sq2 L x := by
  obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true h
  obtain ⟨h2, h3⟩ := ThreeSpin.Sh.cond_true h2
  have h3 : n * n < H := Nat.le_of_ble_eq_true h3
  have h4 : n1 (sqL L) < H := ((n1_sqL L).trans (Nat.mul_le_mul hn hn)).trans_lt h3
  rw [digits (by omega) q (sqL L) (lt1_sound q h2) (lt_of_n1 _ h4) (ieq_sound h1), pv_sqL]

/-! ### The derivative of the series -/

/-- the indicator of the index 0 -/
def e0 : ℕ → ℝ | 0 => 1 | _ + 1 => 0
/-- the sequence moved up by one -/
def up (φ : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | n + 1 => φ n

theorem ser_zero (L : List P) (x : ℝ) : ser (fun _ => 0) L x = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [ser, ih]; ring

theorem ser_e0 (L : List P) (x : ℝ) : ser e0 L x = pv (hd L) x := by
  cases L with
  | nil => rfl
  | cons a L => change pv a x * 1 + ser (fun _ => 0) L x = pv a x; rw [ser_zero]; ring

theorem ser_split (L : List P) (x : ℝ) (φ : ℕ → ℝ) : ser φ L x = pv (hd L) x * φ 0 + ser (up fun n => φ (n + 1)) L x := by
  cases L with
  | nil => simp [ser, hd]
  | cons a L => change pv a x * φ 0 + ser (fun n => φ (n + 1)) L x = pv a x * φ 0 + (pv a x * 0 + ser (fun n => φ (n + 1)) L x); ring

theorem ser_hop_gen (α β : P) (x : ℝ) (L : List P) : ∀ (pr : P) (φ : ℕ → ℝ), ser φ (hop α β L pr) x =
    pv α x * ser φ L x + pv β x * (pv pr x * φ 0 + ser (fun n => φ (n + 1)) L x + ser (up φ) L x) := by
  induction L with
  | nil => intro pr φ; change pv (pmul β pr) x * φ 0 + 0 = _; simp [ser]; ring
  | cons a L ih =>
    intro pr φ
    change pv (padd (pmul α a) (pmul β (padd pr (hd L)))) x * φ 0 + ser (fun n => φ (n + 1)) (hop α β L a) x = _
    rw [ih]
    have h1 := ser_split L x φ
    have h2 : ser (up φ) (a :: L) x = ser φ L x := by change pv a x * 0 + ser φ L x = _; ring
    rw [h2, h1]
    simp only [pv_padd, pv_pmul, ser]; ring

/-- `M` is the derivative of `L` -/
def Der (L M : List P) : Prop := ∀ (φ : ℕ → ℝ) (x : ℝ), serd φ L x = ser φ M x

theorem der_ders (L : List P) : Der L (ders L) := by
  induction L with
  | nil => intro φ x; rfl
  | cons a L ih => intro φ x; change _ + serd _ L x = _ + ser _ (ders L) x; rw [ih]

theorem pv_neg1 (L : List P) (x : ℝ) : pv (neg1 L) x = -ser e0 L x := by rw [ser_e0, neg1, pv_psc]; simp

theorem der_hop (α β : P) {L M : List P} (h : Der L M) : Der (hop α β L (neg1 L))
    (madd [1] [1] (hop (pder α) (pder β) L (neg1 L)) (hop α β M (neg1 M))) := by
  intro φ x
  have h1 := hasDerivAt_ser (hop α β L (neg1 L)) x φ
  have e : ser φ (hop α β L (neg1 L)) = fun x => pv α x * ser φ L x + pv β x *
      (-ser e0 L x * φ 0 + ser (fun n => φ (n + 1)) L x + ser (up φ) L x) := by
    funext x; rw [ser_hop_gen, pv_neg1]
  rw [e] at h1
  have h2 := ((hasDerivAt_pv α x).mul (hasDerivAt_ser L x φ)).add ((hasDerivAt_pv β x).mul
    (((((hasDerivAt_ser L x e0).neg).mul_const (φ 0)).add (hasDerivAt_ser L x fun n => φ (n + 1))).add
      (hasDerivAt_ser L x (up φ))))
  rw [h1.unique h2, ser_madd, ser_hop_gen, ser_hop_gen, pv_neg1, pv_neg1]
  simp only [h φ x, h e0 x, h (fun n => φ (n + 1)) x, h (up φ) x, pv_cons, pv_nil, Pi.add_apply, Pi.neg_apply]
  push_cast; ring

theorem ser_frl (x : ℝ) (L : List P) : ∀ (j : ℕ) (g : ℕ → ℝ),
    ser g (frl L j) x = ser (fun n => ((j : ℝ) + 2 * n) * g n) L x := by
  induction L with
  | nil => intros; rfl
  | cons a L ih =>
    intro j g
    simp only [frl, ser, ih, pv_psc, Int.ofNat_eq_natCast, Int.cast_natCast]
    have e : (fun n : ℕ => (((j + 2 : ℕ) : ℝ) + 2 * n) * g (n + 1)) = fun n : ℕ => ((j : ℝ) + 2 * ((n + 1 : ℕ) : ℝ)) * g (n + 1) := by
      funext n; push_cast; ring
    rw [e]; push_cast; ring

/-! ### The cell -/

/-- the data of a cell: the series `f` and `g` of the function and of its image, and their energy densities `m` and `c` -/
def Sound (U a h l : ℕ) (M K : ℤ) (u : List P) : Prop :=
  ∃ (f g : List P) (m c : P),
    (∀ x t, ser (sn t) f x = ((U : ℝ) ^ 2 + (a + h * x) ^ 2 - 2 * U * (a + h * x) * Real.cos t) ^ 2 * ser (sn t) u x) ∧
    (∀ x t, ser (cn t) g x = h * ((U : ℝ) ^ 2 - (a + h * x) ^ 2) * (2 * Real.sin t *
      (2 * U * (a + h * x) * ser (sn t) f x + ((U : ℝ) ^ 2 + (a + h * x) ^ 2) * (2 * Real.cos t * ser (sn t) f x) +
        4 * (U : ℝ) ^ 3 * (a + h * x) ^ 3 * ser (sn t) u x)) -
      8 * (U : ℝ) ^ 2 * (a + h * x) ^ 2 * (3 * h * ser (fr t) f x + (a + h * x) * serd (fr t) f x)) ∧
    (∀ x, pv m x = ((a : ℝ) + h * x) ^ 5 * sq2 f x) ∧ (∀ x, pv c x = ((a : ℝ) + h * x) * sq2 g x) ∧
    (M : ℝ) ≤ l * pJ m 1 1 ∧ l * pJ c 1 1 ≤ (K : ℝ)

theorem ders_eq (b : ℤ) (L : List P) : evs b (ders L) = (ders L).map (ev b) := evs_eq b _

theorem pmadd_c (b : ℤ) (n : ℕ) (δ : P) (L M : List P) :
    pmadd (Int.ofNat n) (ev b δ) (L.map (ev b)) (M.map (ev b)) = (madd [Int.ofNat n] δ L M).map (ev b) := by
  rw [← pmadd_eq, ev_const]
theorem pmadd_cc (b : ℤ) (n n' : ℕ) (L M : List P) :
    pmadd (Int.ofNat n) (Int.ofNat n') (L.map (ev b)) (M.map (ev b)) = (madd [Int.ofNat n] [Int.ofNat n'] L M).map (ev b) := by
  rw [← pmadd_eq, ev_const, ev_const]

/-- **What a successful run of `pcell` proves.** -/
theorem pcell_sound {U a h l w k k' : ℕ} {M K : ℤ} {u : List P} (H : pcell U a h l w k k' M K u = true) :
    Sound U a h l M K u := by
  unfold pcell at H
  simp only [fN_eq, fI_eq, fL_eq, fLL_eq] at H
  set H0 := Nat.pow 2 w with hH0
  have eB : Int.ofNat (Nat.mul 2 H0) = ((2 * H0 : ℕ) : ℤ) := rfl
  rw [eB] at H
  set b : ℤ := ((2 * H0 : ℕ) : ℤ) with hb
  set Z : P := [Int.ofNat a, Int.ofNat h] with hZ
  have vZ : ∀ x, pv Z x = a + h * x := fun x => by rw [hZ]; simp [mul_comm]
  set α := padd [Int.ofNat (Nat.mul U U)] (pmul Z Z) with hα
  have vα : ∀ x, pv α x = (U : ℝ) ^ 2 + (a + h * x) ^ 2 := fun x => by rw [hα]; simp [vZ]; ring
  set β := psc (ineg (Int.ofNat U)) Z with hβ
  have vβ : ∀ x, pv β x = -(U : ℝ) * (a + h * x) := fun x => by rw [hβ]; simp [vZ]
  set γ := psc (Int.ofNat (Nat.mul 2 U)) Z with hγ
  set δ := psc (Int.ofNat (Nat.mul 4 (Nat.pow U 3))) (pmul (pmul Z Z) Z) with hδ
  set κ := psc (Int.ofNat h) (padd [Int.ofNat (Nat.mul U U)] (psc (Int.negSucc 0) (pmul Z Z))) with hκ
  set ν := psc (imul (Int.negSucc 7) (Int.ofNat (Nat.mul U U))) (pmul Z Z) with hν
  simp only [evs_eq, phop'_eq, pmadd_cc, pmadd_c] at H
  set f1 := hop α β u (neg1 u) with hf1
  set f := hop α β f1 (neg1 f1) with hf
  set d1 := madd [Int.ofNat 1] [Int.ofNat 1] (hop (pder α) (pder β) u (neg1 u)) (hop α β (ders u) (neg1 (ders u))) with hd1
  set d2 := madd [Int.ofNat 1] [Int.ofNat 1] (hop (pder α) (pder β) f1 (neg1 f1)) (hop α β d1 (neg1 d1)) with hd2
  set w0 := hop γ α f (neg1 f) with hw0
  set w1 := madd [Int.ofNat 1] δ w0 u with hw1
  set e0' := madd [Int.ofNat (Nat.mul 3 h)] Z f d2 with he0
  rw [ev_neg1, psop_eq, pfr_eq, pmadd_eq] at H
  set s := sop w1 (neg1 w1) with hs
  set e := frl e0' 1 with he
  set g := madd κ ν s e with hg
  simp only [psq_eq, List.length_map] at H
  set m := dg H0 (Nat.mul 2 H0) k (ev b (sqL f)) with hm
  set c := dg H0 (Nat.mul 2 H0) k' (ev b (sqL g)) with hc
  obtain ⟨H1, H⟩ := ThreeSpin.Sh.cond_true H
  obtain ⟨H2, H⟩ := ThreeSpin.Sh.cond_true H
  obtain ⟨v, H, hv⟩ := itg_sound _ _ _ 0 0 H
  obtain ⟨v', H, hv'⟩ := itg_sound _ _ _ 0 0 H
  obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true H
  have h1 : (M : ℝ) ≤ v := by exact_mod_cast ile_sound h1
  have h2 : (v' : ℝ) ≤ K := by exact_mod_cast ile_sound h2
  -- the bounds of the coefficients
  have n1c : ∀ n : ℕ, n1 [Int.ofNat n] ≤ n := fun n => by simp
  have b1 : nn f1 ≤ bh (n1 α) (n1 β) (nn u) := nn_hop' le_rfl le_rfl le_rfl
  have bf : nn f ≤ bh (n1 α) (n1 β) (bh (n1 α) (n1 β) (nn u)) := nn_hop' le_rfl le_rfl b1
  have bd1 : nn d1 ≤ Nat.add (bh (n1 (pder α)) (n1 (pder β)) (nn u)) (bh (n1 α) (n1 β) (nn (ders u))) := by
    refine (nn_madd (n1c 1) (n1c 1) _ _).trans ?_
    rw [one_mul, one_mul]
    exact Nat.add_le_add (nn_hop' le_rfl le_rfl le_rfl) (nn_hop' le_rfl le_rfl le_rfl)
  have bd2 : nn d2 ≤ Nat.add (bh (n1 (pder α)) (n1 (pder β)) (bh (n1 α) (n1 β) (nn u))) (bh (n1 α) (n1 β)
      (Nat.add (bh (n1 (pder α)) (n1 (pder β)) (nn u)) (bh (n1 α) (n1 β) (nn (ders u))))) := by
    refine (nn_madd (n1c 1) (n1c 1) _ _).trans ?_
    rw [one_mul, one_mul]
    exact Nat.add_le_add (nn_hop' le_rfl le_rfl b1) (nn_hop' le_rfl le_rfl bd1)
  have bw : nn w1 ≤ Nat.add (bh (n1 γ) (n1 α) (bh (n1 α) (n1 β) (bh (n1 α) (n1 β) (nn u)))) (Nat.mul (n1 δ) (nn u)) := by
    refine (nn_madd (n1c 1) (le_refl (n1 δ)) _ _).trans ?_
    rw [one_mul]
    exact Nat.add_le_add (nn_hop' le_rfl le_rfl bf) le_rfl
  have bs : nn s ≤ 3 * nn w1 := by
    have h1 := nn_sop w1 (neg1 w1)
    rw [n1_neg1, ← hs] at h1
    omega
  have be := (nn_frl e0' 1).trans (Nat.mul_le_mul_left _ ((nn_madd (n1c (Nat.mul 3 h)) (le_refl (n1 Z)) f d2).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ bf) (Nat.mul_le_mul_left _ bd2))))
  rw [← frl_length e0' 1] at be
  have bg := (nn_madd (le_refl (n1 κ)) (le_refl (n1 ν)) s e).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (bs.trans (Nat.mul_le_mul_left _ bw))) (Nat.mul_le_mul_left _ be))
  have qm := fun x => okq_sound (L := f) bf H1 x
  have qc := fun x => okq_sound (L := g) bg H2 x
  -- the series
  have D1 : Der f1 d1 := der_hop α β (der_ders u)
  have D2 : Der f d2 := der_hop α β D1
  have vf : ∀ x t, ser (sn t) f x =
      ((U : ℝ) ^ 2 + (a + h * x) ^ 2 - 2 * U * (a + h * x) * Real.cos t) ^ 2 * ser (sn t) u x := fun x t => by
    rw [hf, hop_sn, hf1, hop_sn, vα, vβ]; ring
  refine ⟨f, g, pmul (pmul (pmul Z Z) (pmul (pmul Z Z) Z)) m, pmul Z c, vf, fun x t => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have vfr : (fun n : ℕ => (((1 : ℕ) : ℝ) + 2 * n) * cn t n) = fr t := rfl
    rw [hg, ser_madd, hs, sop_sn, hw1, ser_madd, hw0, hop_sn, he, ser_frl, vfr, he0, ser_madd, ← D2, vα]
    simp [vZ, hκ, hν, hγ, hδ]
    ring
  · rw [pv_pmul, qm]; simp only [pv_pmul, vZ]; ring
  · rw [pv_pmul, qc]; simp only [vZ]
  · rw [hv] at h1; simpa using h1
  · rw [hv'] at h2; simpa using h2

theorem unps_length (v r k : ℕ) (L : List ℕ) : (unps v r k L).length = L.length := by
  unfold unps
  simp only [fN_eq]
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg Nat.succ ih

end HalfStrip.Number
