/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the soundness of the main loop of the
checker, from the recurrence of `ShellsLift` and the passes of `ShellsPass`.
-/
import ThreeSpin.ShellsLift
import ThreeSpin.ShellsPass

namespace ThreeSpin.Sh

open Finset

/-- The data of one triple `(a, b, m)`: `P y i`, `Q y i`, `F y i` are the values at `y`; `uu` lists `U u_i`. -/
structure Ctx (a U : ℕ) (uu : List ℕ) (P Q F : ℤ → ℕ → ℚ) (h g d u v : ℕ → ℚ) : Prop where
  hP : ∀ y : ℤ, Chain y (P y) h u (a / 2)
  hQ : ∀ y : ℤ, Chain y (Q y) g v a
  one : ∀ y : ℤ, F y 1 = y * F y 0
  rec' : ∀ (y : ℤ) (i : ℕ), F y (i + 2) = y * F y (i + 1) - d (i + 1) / d i * F y i
  hu0 : u 0 = 0
  hU : 0 < U
  huu : ∀ i ≤ a / 2, gd uu i = U * u i
  hv : ∀ j, 1 ≤ j → j ≤ a → v j = (vv a j : ℕ)

/-- The links of `F`. -/
def ww (d : ℕ → ℚ) (i : ℕ) : ℚ := d i / d (i - 1)

variable {a m U R : ℕ} {uu : List ℕ} {P Q F : ℤ → ℕ → ℚ} {h g d u v : ℕ → ℚ}

theorem Ctx.hF (X : Ctx a U uu P Q F h g d u v) {L : ℕ} (hd : ∀ i ≤ L, 0 < d i) (y : ℤ) :
    Chain y (F y) d (ww d) L where
  one := X.one y
  rec' i := by rw [X.rec']; rfl
  norm i hi := by
    have := (hd i (by omega)).ne'
    unfold ww; rw [Nat.add_sub_cancel]; field_simp
  pos := hd

theorem Ctx.u_pos (X : Ctx a U uu P Q F h g d u v) {i : ℕ} (hi : i < a / 2) : 0 < u (i + 1) := by
  have h1 := (X.hP 0).pos i (by omega)
  have h2 := (X.hP 0).pos (i + 1) (by omega)
  rw [(X.hP 0).norm i hi] at h2
  exact pos_of_mul_pos_left h2 h1.le

/-- What is proved for one degree: the list and the energy. -/
def ResOK (m R : ℕ) (P Q F : ℤ → ℕ → ℚ) (h g d : ℕ → ℚ) (r : ℕ) : Prop :=
  0 < d r ∧ ∃ z : ℕ → ℚ, (∀ y, Rep (P y) (Q y) (F y) h g d r z) ∧
    (d r * ∑ i ∈ range (r / 2 + 1), ((m : ℚ) + i) * (m + i + 1) * z i ^ 2 / (h i * g (r - i))) ^ 4 ≤ R

theorem res_of_ener (X : Ctx a U uu P Q F h g d u v) {r L : ℕ} (hr : r ≤ a) (hd : 0 < d r) (hL : 0 < L)
    {Z : List ℕ} (hZ : Z.length = r / 2 + 1) (hrep : ∀ y, Rep (P y) (Q y) (F y) h g d r (fun i => gd Z i / L))
    (he : ener a U R L Z uu r m 0 0 1 = true) : ResOK m R P Q F h g d r := by
  refine ⟨hd, _, hrep, ?_⟩
  have hpos := (X.hP 0).pos
  have gpos := (X.hQ 0).pos
  have hU : (0 : ℚ) < U := by exact_mod_cast X.hU
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have E := ener_sound a U R L uu (fun i => 1 / (h i * g (r - i))) r m (r / 2) (fun i hi => by
      obtain ⟨j, hj⟩ : ∃ j, r = i + (j + 1) := ⟨r - i - 1, by omega⟩
      have a1 : r - i = j + 1 := by omega
      have a2 : r - (i + 1) = j := by omega
      have h0 := hpos i (by omega)
      have h1 := X.u_pos (i := i) (by omega)
      have g0 := gpos j (by omega)
      have g1 := gpos (j + 1) (by omega)
      have e := (X.hQ 0).norm j (by omega)
      rw [e] at g1
      have v1 : 0 < v (j + 1) := pos_of_mul_pos_left g1 g0.le
      rw [a1, a2, X.huu _ (by omega), (X.hP 0).norm i (by omega), e, ← X.hv (j + 1) (by omega) (by omega)]
      field_simp)
    (fun i hi => by
      rw [X.huu _ (by omega)]
      exact mul_pos hU (X.u_pos (by omega)))
    (by have := hpos 0 (by omega); have := gpos r hr; simp only [Nat.sub_zero]; positivity) Z hZ he
  have o := (hrep 0).one
  have o' : ∑ l ∈ range (r / 2 + 1), gd Z l * (1 / (h l * g (r - l))) = L / d r := by
    rw [eq_div_iff hd.ne', mul_comm]
    calc _ = L * (d r * ∑ i ∈ range (r / 2 + 1), gd Z i / L / (h i * g (r - i))) := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          field_simp
      _ = L := by rw [o, mul_one]
  rw [o'] at E
  have e1 : d r * ∑ i ∈ range (r / 2 + 1), ((m : ℚ) + i) * (m + i + 1) * (gd Z i / L) ^ 2 / (h i * g (r - i)) =
      d r / L ^ 2 * ∑ l ∈ range (r / 2 + 1), ((m : ℚ) + l) * (m + l + 1) * gd Z l ^ 2 * (1 / (h l * g (r - l))) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [e1, mul_pow]
  calc _ ≤ (d r / (L : ℚ) ^ 2) ^ 4 * ((L / d r * L) ^ 4 * R) := by gcongr
    _ = R := by field_simp

/-- The reduction of a new list. -/
theorem finL_sound {r wn M : ℕ} {l : List ℕ} {cont : List ℕ → ℕ → Bool}
    (hc : finL a m U R uu r wn M l cont = true) :
    0 < wn ∧ ∃ (Z : List ℕ) (L : ℕ), 0 < L ∧ Z.length = l.length ∧
      (∀ i, gd Z i / L = gd l i / (wn * (M * U))) ∧ ener a U R L Z uu r m 0 0 1 = true ∧ cont Z L = true := by
  unfold finL at hc
  simp only [fN_eq, fLN_eq] at hc
  obtain ⟨h1, hc⟩ := cond_true hc
  obtain ⟨h2, h3⟩ := cond_true hc
  have h1 := Nat.le_of_ble_eq_true h1
  change 1 ≤ wn * (M * U) / gcdL l (wn * (M * U)) at h1
  set N := wn * (M * U) with hN
  have hdv := gcdL_dvd l N
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.zero_div] at h1; omega
    · exact h0
  have hw : 0 < wn := Nat.pos_of_mul_pos_right hN0
  have hg0 : 0 < gcdL l N := Nat.pos_of_dvd_of_pos hdv.1 hN0
  refine ⟨hw, _, _, h1, by simp, fun i => ?_, h2, h3⟩
  have e1 := divL_gd hdv.2 i
  have e2 : ((N / gcdL l N : ℕ) : ℚ) * gcdL l N = N := by exact_mod_cast Nat.div_mul_cancel hdv.1
  have hgq : (0 : ℚ) < gcdL l N := by exact_mod_cast hg0
  have hLq : (0 : ℚ) < ((N / gcdL l N : ℕ) : ℚ) := by exact_mod_cast h1
  have e3 : (wn : ℚ) * (M * U) = N := by rw [hN]; push_cast; ring
  change gd (divL (gcdL l N) l) i / ((N / gcdL l N : ℕ) : ℚ) = _
  rw [e3, ← e1, ← e2, mul_div_mul_right _ _ hgq.ne']

/-- The auxiliary list `(Cp - Cn) / Cd` before the odd degree `2 k + 3`: nothing for `k = 0`. -/
def AuxOK (P Q : ℤ → ℕ → ℚ) (h g : ℕ → ℚ) (k : ℕ) (Cp Cn : List ℕ) (Cd : ℕ) : Prop :=
  Cp.length = k ∧ Cn.length = k ∧ 0 < Cd ∧
    ∀ k', k = k' + 1 → ∀ y, Aux (P y) (Q y) h g k' (fun i => (gd Cp i - gd Cn i) / Cd)

theorem d_pos_next {r wn wd : ℕ} (hd : 0 < d r) (hw : 0 < wn) (hl : d (r + 1) * wd = wn * d r)
    (hn : 0 ≤ d (r + 1)) : 0 < d (r + 1) ∧ (0 : ℚ) < wd ∧ ww d (r + 1) * wd = wn := by
  have hwq : (0 : ℚ) < wn := by exact_mod_cast hw
  have h1 : 0 < d (r + 1) * wd := by rw [hl]; positivity
  refine ⟨pos_of_mul_pos_left h1 (by positivity), pos_of_mul_pos_right h1 hn, ?_⟩
  unfold ww
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, hl]
  field_simp

/-- The output of the main pass is the new list. -/
theorem out_eq (X : Ctx a U uu P Q F h g d u v) {r k wn wd M L1 A : ℕ} (hr : r ≤ a) (hk : 2 * k + 2 ≤ r)
    (hw : 0 < wn) (hwd : (0 : ℚ) < wd) (hl : ww d r * wd = wn) (hM : M = L1 * A) (hM0 : 0 < M)
    {l Z1 : List ℕ} {K : ℕ → ℚ}
    (h0 : gd l 0 = wd * ((vv a r : ℕ) * U * (gd Z1 0 * A - K 0) + gd uu 0 * (((0 : ℕ) : ℚ) - (0 : ℕ))))
    (h1 : ∀ i < k + 1, gd l (i + 1) =
        wd * ((vv a (r - (i + 1)) : ℕ) * U * (gd Z1 (i + 1) * A - K (i + 1)) + gd uu (i + 1) * K i)) :
    ∀ i ≤ k + 1, gd l i / (wn * (M * U)) * ww d r =
      v (r - i) * (gd Z1 i / L1 - K i / M) + u i * (K (i - 1) / M) := by
  have hU : (0 : ℚ) < U := by exact_mod_cast X.hU
  have hwq : (0 : ℚ) < wn := by exact_mod_cast hw
  have hMq : (M : ℚ) = L1 * A := by rw [hM]; push_cast; ring
  have hM0q : (0 : ℚ) < M := by exact_mod_cast hM0
  have hLA : (0 : ℚ) < (L1 : ℚ) * A := by rw [← hMq]; exact hM0q
  have hA : (A : ℚ) ≠ 0 := fun h => by rw [h, mul_zero] at hLA; exact hLA.false
  have hL : (L1 : ℚ) ≠ 0 := fun h => by rw [h, zero_mul] at hLA; exact hLA.false
  have hw' : ww d r = wn / wd := by rw [← hl]; field_simp
  intro i hi
  cases i with
  | zero =>
    rw [hw', h0, X.hu0, Nat.sub_zero, X.hv r (by omega) hr, hMq]
    field_simp
    ring
  | succ i =>
    rw [hw', h1 i (by omega), X.huu _ (by omega), X.hv (r - (i + 1)) (by omega) (by omega), hMq,
      Nat.add_sub_cancel]
    field_simp

/-- `L1 (L2 / g) = L2 (L1 / g)`, and the scales of the two lists. -/
theorem scale_eq {L1 L2 : ℕ} (h1 : 0 < L1) (h2 : 0 < L2) :
    L1 * (L2 / Nat.gcd L1 L2) = L2 * (L1 / Nat.gcd L1 L2) ∧ 0 < L2 / Nat.gcd L1 L2 := by
  refine ⟨?_, Nat.div_pos (Nat.le_of_dvd h2 (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ h1)⟩
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm]

/-- The result of a step. -/
def StepOK (a m U R : ℕ) (uu : List ℕ) (P Q F : ℤ → ℕ → ℚ) (h g d : ℕ → ℚ) (r : ℕ) (Z : List ℕ) (L : ℕ) : Prop :=
  0 < d r ∧ 0 < L ∧ Z.length = r / 2 + 1 ∧ (∀ y, Rep (P y) (Q y) (F y) h g d r fun i => gd Z i / L) ∧
    ener a U R L Z uu r m 0 0 1 = true

theorem stepE_sound (X : Ctx a U uu P Q F h g d u v) {k wn wd L1 L2 : ℕ} (hr : 2 * k + 2 ≤ a)
    (hd : ∀ i ≤ 2 * k + 1, 0 < d i) (hd0 : 0 ≤ d (2 * k + 2)) (hl : d (2 * k + 2) * wd = wn * d (2 * k + 1))
    {Z1 Z2 : List ℕ} (h1 : 0 < L1) (h2 : 0 < L2) (n1 : Z1.length = k + 1) (n2 : Z2.length = k + 1)
    (R1 : ∀ y, Rep (P y) (Q y) (F y) h g d (2 * k + 1) fun i => gd Z1 i / L1)
    (R2 : ∀ y, Rep (P y) (Q y) (F y) h g d (2 * k) fun i => gd Z2 i / L2) {cont : List ℕ → ℕ → Bool}
    (hc : stepE a m U R uu wn wd (2 * k + 2) Z1 L1 Z2 L2 cont = true) :
    0 < wn ∧ ∃ Z L, StepOK a m U R uu P Q F h g d (2 * k + 2) Z L ∧ cont Z L = true := by
  unfold stepE at hc
  simp only [fN_eq] at hc
  obtain ⟨e1, e2⟩ := scale_eq h1 h2
  change pass a (L2 / Nat.gcd L1 L2) (L1 / Nat.gcd L1 L2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ = true at hc
  set A := L2 / Nat.gcd L1 L2
  set B := L1 / Nat.gcd L1 L2
  obtain ⟨l, K, k1, k2, -, k4, k5, k6, k7⟩ := pass_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc
  obtain ⟨hw, Z, L, z1, z2, z3, z4, z5⟩ := finL_sound k1
  obtain ⟨d1, d2, d3⟩ := d_pos_next (hd (2 * k + 1) le_rfl) hw hl hd0
  rw [n2] at k2 k4 k5 k7
  have hM0 : 0 < L1 * A := Nat.mul_pos h1 e2
  have O := out_eq X hr le_rfl hw d2 d3 rfl hM0 k6 k7
  refine ⟨hw, Z, L, ⟨d1, z1, by rw [z2, k2]; omega, fun y => ?_, z4⟩, z5⟩
  have hd' : ∀ i ≤ 2 * k + 2, 0 < d i := fun i hi => by
    rcases Nat.lt_or_ge i (2 * k + 2) with h | h
    · exact hd i (by omega)
    · rw [show i = 2 * k + 2 by omega]; exact d1
  have hL1 : (0 : ℚ) < L1 := by exact_mod_cast h1
  have hL2 : (0 : ℚ) < L2 := by exact_mod_cast h2
  have hA : (0 : ℚ) < A := by exact_mod_cast e2
  have e1q : (L1 : ℚ) * A = L2 * B := by exact_mod_cast e1
  refine Rep.even (K := fun i => K i / (L1 * A : ℕ)) (X.hP y) (X.hQ y) (X.hF hd' y) X.hu0 k (by omega) hr le_rfl
    (R1 y) (R2 y) ?_ ?_ ?_ ?_
  · rw [gd_out (by omega), zero_div]
  · simp only [k4, zero_div]
  · intro i hi
    have hB : (B : ℚ) = L1 * A / L2 := by rw [e1q]; field_simp
    rw [k5 i (by omega), hB]
    push_cast
    field_simp
    simp only [gd_nil, zero_mul, add_zero, mul_zero, sub_zero]
    ring
  · intro i hi
    have z := z3 i
    change gd Z i / (L : ℚ) = gd l i / (wn * ((L1 * A : ℕ) * U)) at z
    rw [z]
    exact O i hi

theorem auxStep_sound (X : Ctx a U uu P Q F h g d u v) {k : ℕ} (hr : 2 * k + 3 ≤ a) {Cp Cn : List ℕ} {Cd : ℕ}
    (hA : AuxOK P Q h g k Cp Cn Cd) {cont : List ℕ → List ℕ → Bool}
    (hc : passC a U Cd Cp Cn uu (2 * k + 1) 0 (Nat.add Cd (sumN Cn)) (sumN Cp) cont = true) :
    ∃ p n : List ℕ, cont p n = true ∧ p.length = k + 1 ∧ n.length = k + 1 ∧
      ∀ y, Aux (P y) (Q y) h g k (fun i => (gd p i - gd n i) / (U * u (k + 1) * Cd)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨p, n, s, k1, k2, k3, -, k5, k6, k7, k8⟩ := passC_sound _ _ _ _ _ _ _ _ _ _ _ hc
  rw [a1] at k2 k3 k5 k6 k8
  refine ⟨p, n, k1, k2, k3, fun y => ?_⟩
  have hU : (0 : ℚ) < U := by exact_mod_cast X.hU
  have hCd : (0 : ℚ) < Cd := by exact_mod_cast a3
  have hu1 := X.u_pos (i := k) (by omega)
  cases k with
  | zero =>
    refine Aux.zero (X.hP y) (X.hQ y) (by omega) (by omega) _ ?_
    rw [k7, k5, X.hv 1 le_rfl (by omega), Nat.cast_zero]
    simp only [zero_add, mul_zero, sub_zero] at hu1 ⊢
    field_simp
  | succ k =>
    refine Aux.succ (K := fun i => if i = k + 1 then 0 else s i / Cd) (X.hP y) (X.hQ y) X.hu0 k (by omega) (by omega)
      (a4 k rfl y) (by simp) ?_ ?_
    · intro i hi
      rw [ite_eq_right (by omega), k6 i (by omega)]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl, ite_eq_left rfl, k5]
        field_simp; ring
      · rw [ite_eq_right hik, ite_eq_right (by omega)]
        field_simp; ring
    · intro i hi
      cases i with
      | zero =>
        rw [k7, X.hu0, ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_zero,
          X.hv (2 * k + 3) (by omega) (by omega), Nat.cast_zero, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
        field_simp
        ring
      | succ i =>
        rw [k8 i (by omega), X.huu (i + 1) (by omega), show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
          ← X.hv (2 * k + 3 - (i + 1)) (by omega) (by omega), Nat.add_sub_cancel, ite_eq_right (show i ≠ k + 1 by omega)]
        by_cases hik : i = k
        · subst hik
          rw [ite_eq_left rfl, ite_eq_left rfl, k5, show 2 * i + 3 - (i + 1) = i + 2 by omega]
          field_simp
          ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          field_simp
          ring

theorem stepO_sound (X : Ctx a U uu P Q F h g d u v) {k wn wd L1 L2 w : ℕ} (hr : 2 * k + 3 ≤ a)
    (hd : ∀ i ≤ 2 * k + 2, 0 < d i) (hd0 : 0 ≤ d (2 * k + 3)) (hl : d (2 * k + 3) * wd = wn * d (2 * k + 2))
    {Z1 Z2 Cp Cn : List ℕ} {Cd : ℕ} (h1 : 0 < L1) (h2 : 0 < L2) (n1 : Z1.length = k + 2) (n2 : Z2.length = k + 1)
    (R1 : ∀ y, Rep (P y) (Q y) (F y) h g d (2 * k + 2) fun i => gd Z1 i / L1)
    (R2 : ∀ y, Rep (P y) (Q y) (F y) h g d (2 * k + 1) fun i => gd Z2 i / L2)
    (hA : AuxOK P Q h g k Cp Cn Cd) (hwu : (w : ℚ) = gd uu (k + 1))
    {cont : List ℕ → List ℕ → ℕ → List ℕ → ℕ → Bool}
    (hc : stepO a m U R uu wn wd (2 * k + 3) Z1 L1 Z2 L2 Cp Cn Cd w cont = true) :
    0 < wn ∧ ∃ Cp Cn Cd Z L, AuxOK P Q h g (k + 1) Cp Cn Cd ∧
      StepOK a m U R uu P Q F h g d (2 * k + 3) Z L ∧ cont Cp Cn Cd Z L = true := by
  unfold stepO at hc
  simp only [fN_eq, fLN_eq] at hc
  obtain ⟨e1, e2⟩ := scale_eq h1 h2
  obtain ⟨p, n, c1, c2, c3, c4⟩ := auxStep_sound X hr hA hc
  clear hc
  change pass a (L2 / Nat.gcd L1 L2 * _) (L1 / Nat.gcd L1 L2 * _) (_ * (L2 / Nat.gcd L1 L2)) _ _ _ _ _ _
    _ _ _ _ _ _ _ = true at c1
  set A := L2 / Nat.gcd L1 L2
  set B := L1 / Nat.gcd L1 L2
  have hU : (0 : ℚ) < U := by exact_mod_cast X.hU
  have hu1 := X.u_pos (i := k) (by omega)
  rw [X.huu _ (by omega)] at hwu
  have hDq : ((Nat.mul w Cd : ℕ) : ℚ) = U * u (k + 1) * Cd := by
    rw [Nat.mul_eq, Nat.cast_mul, hwu]
  have hCd : (0 : ℚ) < Cd := by exact_mod_cast hA.2.2.1
  have hD0 : 0 < Nat.mul w Cd := by
    have : (0 : ℚ) < (Nat.mul w Cd : ℕ) := by rw [hDq]; positivity
    exact_mod_cast this
  generalize Nat.mul w Cd = D at *
  have g1 := gcdL_dvd p (gcdL n D)
  have g2 := gcdL_dvd n D
  set G := gcdL p (gcdL n D)
  have gD : G ∣ D := g1.1.trans g2.1
  have hG0 : 0 < G := Nat.pos_of_dvd_of_pos gD hD0
  have hGq : (0 : ℚ) < G := by exact_mod_cast hG0
  have dv : ∀ x y, Nat.div x y = x / y := fun _ _ => rfl
  simp only [dv, Nat.mul_eq] at c1
  change pass a (A * (D / G)) (B * (D / G)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ = true at c1
  have hC0 : 0 < D / G := Nat.div_pos (Nat.le_of_dvd hD0 gD) hG0
  have hC : ((D / G : ℕ) : ℚ) * G = D := by exact_mod_cast Nat.div_mul_cancel gD
  have hCq : (0 : ℚ) < ((D / G : ℕ) : ℚ) := by exact_mod_cast hC0
  have p1 := divL_gd g1.2
  have p2 := divL_gd (fun i => g1.1.trans (g2.2 i))
  have lp := divL_length G p
  have ln := divL_length G n
  generalize D / G = Cd' at *
  generalize divL G p = p' at *
  generalize divL G n = n' at *
  have hAux : ∀ y, Aux (P y) (Q y) h g k (fun i => (gd p' i - gd n' i) / Cd') := by
    intro y
    have e : (fun i => (gd p' i - gd n' i) / (Cd' : ℚ)) = fun i => (gd p i - gd n i) / (U * u (k + 1) * Cd) := by
      funext i
      rw [← hDq, ← p1, ← p2, ← hC]
      field_simp
    rw [e]; exact c4 y
  obtain ⟨l, K, k1, k2, -, k4, k5, k6, k7⟩ := pass_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c1
  obtain ⟨hw, Z, L, z1, z2, z3, z4, z5⟩ := finL_sound k1
  obtain ⟨d1, d2, d3⟩ := d_pos_next (hd (2 * k + 2) le_rfl) hw hl hd0
  rw [n2] at k2 k4 k5 k7
  have hM0 : 0 < L1 * (A * Cd') := Nat.mul_pos h1 (Nat.mul_pos e2 hC0)
  have O := out_eq X hr (by omega) hw d2 d3 rfl hM0 k6 k7
  refine ⟨hw, p', n', Cd', Z, L, ⟨by omega, by omega, hC0, fun k' hk' => ?_⟩,
    ⟨d1, z1, by rw [z2, k2]; omega, fun y => ?_, z4⟩, z5⟩
  · obtain rfl : k = k' := by omega
    exact hAux
  have hd' : ∀ i ≤ 2 * k + 3, 0 < d i := fun i hi => by
    rcases Nat.lt_or_ge i (2 * k + 3) with h | h
    · exact hd i (by omega)
    · rw [show i = 2 * k + 3 by omega]; exact d1
  have hL1 : (0 : ℚ) < L1 := by exact_mod_cast h1
  have hL2 : (0 : ℚ) < L2 := by exact_mod_cast h2
  have hA' : (0 : ℚ) < A := by exact_mod_cast e2
  have e1q : (L1 : ℚ) * A = L2 * B := by exact_mod_cast e1
  have hlast : ((lastL Z1 0 : ℕ) : ℚ) = gd Z1 (k + 1) := by
    rw [lastL_gd _ _ (by omega), n1]; rfl
  refine Rep.odd (K := fun i => K i / (L1 * (A * Cd') : ℕ)) (X.hP y) (X.hQ y) (X.hF hd' y) X.hu0 k (by omega) hr
    le_rfl (R1 y) (R2 y) (hAux y) ?_ ?_ ?_
  · simp only [k4, zero_div]
  · intro i hi
    have hB : (B : ℚ) = L1 * A / L2 := by rw [e1q]; field_simp
    rw [k5 i (by omega)]
    push_cast
    rw [hB, hlast]
    field_simp
    ring
  · intro i hi
    have z := z3 i
    change gd Z i / (L : ℚ) = gd l i / (wn * ((L1 * (A * Cd') : ℕ) * U)) at z
    rw [z]
    exact O i hi

theorem mainL_sound (X : Ctx a U uu P Q F h g d u v) (hd0 : ∀ i, 0 ≤ d i) : ∀ (ws : List (ℕ × ℕ)) (k par r : ℕ)
    (Z1 : List ℕ) (L1 : ℕ) (Z2 : List ℕ) (L2 : ℕ) (Cp Cn : List ℕ) (Cd : ℕ) (us : List ℕ),
    mainL a m U R uu ws par r Z1 L1 Z2 L2 Cp Cn Cd us = true → (par = 0 ∨ par = 1) → r = 2 * k + 2 + par →
    r + ws.length = a + 1 → (∀ i ≤ 2 * k + 1 + par, 0 < d i) → LinksOK d (2 * k + 1 + par) ws →
    0 < L1 → 0 < L2 → Z1.length = k + 1 + par → Z2.length = k + 1 →
    (∀ y, Rep (P y) (Q y) (F y) h g d (2 * k + 1 + par) fun i => gd Z1 i / L1) →
    (∀ y, Rep (P y) (Q y) (F y) h g d (2 * k + par) fun i => gd Z2 i / L2) →
    AuxOK P Q h g k Cp Cn Cd → (∀ i, gd us i = gd uu (k + 1 + i)) →
    ∀ r', r ≤ r' → r' ≤ a → ResOK m R P Q F h g d r' := by
  intro ws
  induction ws with
  | nil =>
    intro k par r Z1 L1 Z2 L2 Cp Cn Cd us _ _ _ hr _ _ _ _ _ _ _ _ _ _ r' h1 h2
    simp only [List.length_nil] at hr
    omega
  | cons w ws ih =>
    intro k par r Z1 L1 Z2 L2 Cp Cn Cd us hc hpar hr hlen hd hlinks h1 h2 n1 n2 R1 R2 hA hus r' hr1 hr2
    simp only [List.length_cons] at hlen
    rcases hpar with rfl | rfl
    · subst hr
      have e : mainL a m U R uu (w :: ws) 0 (2 * k + 2) Z1 L1 Z2 L2 Cp Cn Cd us =
        stepE a m U R uu w.1 w.2 (2 * k + 2) Z1 L1 Z2 L2 fun Z L =>
          mainL a m U R uu ws 1 (2 * k + 3) Z L Z1 L1 Cp Cn Cd us := rfl
      rw [show 2 * k + 2 + 0 = 2 * k + 2 from rfl, e] at hc
      obtain ⟨hw, Z, L, ⟨s1, s2, s3, s4, s5⟩, s6⟩ := stepE_sound X (by omega) hd (hd0 _) hlinks.1 h1 h2 n1 n2 R1 R2 hc
      rcases Nat.eq_or_lt_of_le hr1 with h | h
      · rw [← h]
        exact res_of_ener X (by omega) s1 s2 s3 s4 s5
      · exact ih k 1 _ _ _ _ _ _ _ _ _ s6 (.inr rfl) rfl (by omega) (fun i hi => by
          rcases Nat.lt_or_ge i (2 * k + 2) with h | h
          · exact hd i (by omega)
          · rw [show i = 2 * k + 2 by omega]; exact s1) (hlinks.2 hw) s2 h1 (by rw [s3]; omega) n1 s4 R1 hA hus r'
          (by omega) hr2
    · subst hr
      have e : mainL a m U R uu (w :: ws) 1 (2 * k + 3) Z1 L1 Z2 L2 Cp Cn Cd us =
        stepO a m U R uu w.1 w.2 (2 * k + 3) Z1 L1 Z2 L2 Cp Cn Cd (Sh.hd us) fun Cp Cn Cd Z L =>
          mainL a m U R uu ws 0 (2 * k + 4) Z L Z1 L1 Cp Cn Cd (tl us) := rfl
      rw [show 2 * k + 2 + 1 = 2 * k + 3 from rfl, e] at hc
      obtain ⟨hw, Cp', Cn', Cd', Z, L, c1, ⟨s1, s2, s3, s4, s5⟩, s6⟩ :=
        stepO_sound X (by omega) hd (hd0 _) hlinks.1 h1 h2 n1 n2 R1 R2 hA (by rw [gd_hd, hus]) hc
      rcases Nat.eq_or_lt_of_le hr1 with h | h
      · rw [← h]
        exact res_of_ener X (by omega) s1 s2 s3 s4 s5
      · exact ih (k + 1) 0 _ _ _ _ _ _ _ _ _ s6 (.inl rfl) (by ring) (by omega) (fun i hi => by
          rcases Nat.lt_or_ge i (2 * k + 3) with h | h
          · exact hd i (by omega)
          · rw [show i = 2 * k + 3 by omega]; exact s1) (hlinks.2 hw) s2 h1 (by rw [s3]; omega) n1 s4 R1 c1
          (fun i => by rw [gd_tl, hus]; congr 1; ring) r' (by omega) hr2

end ThreeSpin.Sh
