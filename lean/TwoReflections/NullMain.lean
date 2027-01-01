/-
"Two Reflections at Fixed Common Spin", Section 5: the exact number of the zero singular values at a fixed common spin. The nullity of the matrix does
not depend on the pairing, the pairing of the free first row gives its value, and the count of the sites gives the source nullity of every pairing.
-/
import TwoReflections.NullLists
import TwoReflections.NullCount
import FreeEnd.NullityCases
import FreeEnd.NullityMat

namespace TwoReflections.Null

open Finset FreeEnd FreeEnd.Nullity HalfStrip VolumeGap UniformGap NullFree NullLists

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- Outer spins that are large against the common spin and against their differences. -/
structure Far (S x y z w : ℕ) : Prop where
  even : (S + x + y + z + w) % 2 = 0
  ex : ∃ t D : ℕ, (t ≤ x ∧ t ≤ y ∧ t ≤ z ∧ t ≤ w) ∧ (x ≤ t + D ∧ y ≤ t + D ∧ z ≤ t + D ∧ w ≤ t + D) ∧ 4 * D + 2 * S + 5 ≤ t

theorem Far.bounds (h : Far S x y z w) (hp : HasPattern m dn lam x y z w) :
    2 * (2 * m + dn + |lam|) + 4 * S + 10 ≤ x + y ∧ 2 * m + S ≤ z + w := by
  obtain ⟨t, D, h1, h2, h3⟩ := h.ex
  obtain ⟨h5, h6⟩ := pattern_abs hp
  have h7 := hp.2.2
  have h8 : |lam| ≤ 2 * D := abs_le.2 ⟨by omega, by omega⟩
  omega

/-- The sources minus the outputs for an integral common spin. -/
def cntEven (m n k q A : ℤ) : ℤ :=
  -(min A (A - k - q) + 1 - max m (n - q)) + (q - max 0 (min q (max ((m - n + q) / 2) (q - n))) - max 0 (min q ((k + q) / 2)))

/-- The sources minus the outputs for a half-odd common spin, `S = 2 q + 1`, `dn = 2 n + 1`, `lam = 2 k + 1`. -/
def cntOdd (m n k q : ℤ) : ℤ := max 0 (min (q + 1) (min m ((m - n + q + 1) / 2))) + max 0 (min (q + 1) ((k + q + 2) / 2)) - (q + 1)

theorem two_srcNull_even {n q : ℕ} {k A : ℤ} (h : Far (2 * q) x y z w) (hp : HasPattern m (2 * n) (2 * k) x y z w) (hA : (x : ℤ) + y = 2 * A) :
    2 * (srcNull (2 * q) x y z w : ℤ) = matNull (2 * q) x y z w + cntEven m n k q A := by
  have h1 := (h.bounds hp).1
  have h2 := hp.2.2
  have h3 := NullCount.count_even (A := A) (B := A - k - q) hp (by exact_mod_cast h1) hA (by omega)
  have h4 := srcNull_matNull (2 * q) x y z w
  rw [show A - (A - k - q) = k + q by ring] at h3
  unfold cntEven
  omega

theorem two_srcNull_odd {n q : ℕ} {k : ℤ} (h : Far (2 * q + 1) x y z w) (hp : HasPattern m (2 * n + 1) (2 * k + 1) x y z w) :
    2 * (srcNull (2 * q + 1) x y z w : ℤ) = matNull (2 * q + 1) x y z w + cntOdd m n k q := by
  have h1 := (h.bounds hp).1
  have h2 := hp.2.2
  obtain ⟨h5, h6⟩ := pattern_abs hp
  have h3 := NullCount.count_odd (A := (x + y) / 2) (B := (x + y) / 2 - k - q - 1) hp (by exact_mod_cast h1) (by omega) (by omega)
  have h4 := srcNull_matNull (2 * q + 1) x y z w
  rw [show ((x : ℤ) + y) / 2 - ((x + y) / 2 - k - q - 1) + 1 = k + q + 2 by ring] at h3
  unfold cntOdd
  omega

/-- The common frequencies for an integral common spin and one residue. -/
def comEven (m n k q : ℤ) : ℤ := max 0 (min m ((q - n + m + 1) / 2) - max 0 ((|k| - n + m) / 2))

theorem cntEven_eq {m n k q A : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n) (hq : 0 ≤ q) :
    cntEven m n k q A = n - A - 1 + max k 0 + max 0 (min m ((q - n + m + 1) / 2)) + max 0 ((q - |k| + 1) / 2) := by
  have h1 : max m (n - q) + q - max 0 (min q (max ((m - n + q) / 2) (q - n))) = n + max 0 (min m ((q - n + m + 1) / 2)) := by
    rcases le_total q (n - m) with h | h
    · omega
    · rw [max_eq_left (by omega : n - q ≤ m)]
      rcases le_total (n + m) q with h' | h'
      · rw [max_eq_right (by omega : (m - n + q) / 2 ≤ q - n)]; omega
      · rw [max_eq_left (by omega : q - n ≤ (m - n + q) / 2)]; omega
  have h2 : -min A (A - k - q) - max 0 (min q ((k + q) / 2)) = -A + max k 0 + max 0 ((q - |k| + 1) / 2) := by
    have := abs_cases k
    omega
  unfold cntEven
  linarith

theorem comEven_full {m n k q : ℤ} (h : |k| ≤ n - m) : comEven m n k q = max 0 (min m ((q - n + m + 1) / 2)) := by
  unfold comEven
  rw [max_eq_left (by omega : (|k| - n + m) / 2 ≤ 0), sub_zero]

theorem comEven_zero {m n k q : ℤ} (hm : 0 ≤ m) (h : n + m ≤ |k|) : comEven m n k q = 0 := by
  unfold comEven
  rw [max_eq_right (by omega : 0 ≤ (|k| - n + m) / 2)]
  omega

/-- The arithmetic of the pairings of sorted spins with the halved gaps `u`, `v`, `e`, integral common spin: the function of the pairing that has to
be constant. -/
def valEven (m n k q A : ℤ) : ℤ := 2 * comEven m n k q - cntEven m n k q A

theorem val_ref {u v e q a : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e) (hq : 0 ≤ q) :
    valEven v (u + v + e) (u - e) q (a + 2 * u + v) =
      max 0 (min v ((q - u - e + 1) / 2)) - max 0 ((q - |u - e| + 1) / 2) - (u + v + e) + (a + 2 * u + v) + 1 - max (u - e) 0 := by
  have := abs_cases (u - e)
  unfold valEven
  rw [cntEven_eq hv (by omega) hq, comEven_full (by omega), show q - (u + v + e) + v + 1 = q - u - e + 1 by ring]
  ring

theorem val_one {u v e q a k A : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (h : u ≤ e) (hk : k = -(u + 2 * v + e)) (hA : A = a + u) :
    valEven u e k q A = valEven v (u + v + e) (u - e) q (a + 2 * u + v) := by
  rw [val_ref hu hv (by omega) hq]
  unfold valEven
  have h1 : |k| = u + 2 * v + e := by rw [abs_of_nonpos (by omega)]; omega
  have h2 : |u - e| = e - u := by rw [abs_of_nonpos (by omega)]; omega
  rw [cntEven_eq hu h hq, comEven_zero hu (by omega), h1, h2, max_eq_right (by omega : k ≤ 0), max_eq_right (by omega : u - e ≤ 0), hA]
  omega

theorem val_one' {u v e q a k A : ℤ} (hv : 0 ≤ v) (he : 0 ≤ e) (hq : 0 ≤ q) (h : e ≤ u) (hk : k = u + 2 * v + e)
    (hA : A = a + 2 * u + 2 * v + e) : valEven e u k q A = valEven v (u + v + e) (u - e) q (a + 2 * u + v) := by
  rw [val_ref (by omega) hv he hq]
  unfold valEven
  have h1 : |k| = u + 2 * v + e := by rw [abs_of_nonneg (by omega)]; omega
  have h2 : |u - e| = u - e := by rw [abs_of_nonneg (by omega)]
  rw [cntEven_eq he h hq, comEven_zero he (by omega), h1, h2, max_eq_left (by omega : 0 ≤ k), max_eq_left (by omega : 0 ≤ u - e), hA, hk]
  omega

theorem val_two {u v e q a k A : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q) (h : u ≤ e) (hk : k = -(u + e)) (hA : A = a + u + v) :
    valEven (u + v) (v + e) k q A = valEven v (u + v + e) (u - e) q (a + 2 * u + v) := by
  rw [val_ref hu hv (by omega) hq]
  unfold valEven
  have h1 : |k| = u + e := by rw [abs_of_nonpos (by omega)]; omega
  have h2 : |u - e| = e - u := by rw [abs_of_nonpos (by omega)]; omega
  rw [cntEven_eq (by omega) (by omega) hq, h1, h2, max_eq_right (by omega : k ≤ 0), max_eq_right (by omega : u - e ≤ 0), hA]
  unfold comEven
  rw [h1, show (u + e - (v + e) + (u + v)) / 2 = u by omega, max_eq_right hu, show q - (v + e) + (u + v) + 1 = (q - u - e + 1) + 2 * u by ring,
    Int.add_mul_ediv_left _ _ two_ne_zero, show q - (e - u) + 1 = (q - u - e + 1) + 2 * u by ring, Int.add_mul_ediv_left _ _ two_ne_zero]
  rw [show q - (u + e) + 1 = q - u - e + 1 by ring]
  generalize (q - u - e + 1) / 2 = X
  omega

theorem val_two' {u v e q a k A : ℤ} (hv : 0 ≤ v) (he : 0 ≤ e) (hq : 0 ≤ q) (h : e ≤ u) (hk : k = u + e) (hA : A = a + 2 * u + v + e) :
    valEven (v + e) (u + v) k q A = valEven v (u + v + e) (u - e) q (a + 2 * u + v) := by
  rw [val_ref (by omega) hv he hq]
  unfold valEven
  have h1 : |k| = u + e := by rw [abs_of_nonneg (by omega)]; omega
  have h2 : |u - e| = u - e := by rw [abs_of_nonneg (by omega)]
  rw [cntEven_eq (by omega) (by omega) hq, h1, h2, max_eq_left (by omega : 0 ≤ k), max_eq_left (by omega : 0 ≤ u - e), hA]
  unfold comEven
  rw [h1, show (u + e - (u + v) + (v + e)) / 2 = e by omega, max_eq_right he, show q - (u + v) + (v + e) + 1 = (q - u - e + 1) + 2 * e by ring,
    Int.add_mul_ediv_left _ _ two_ne_zero, show q - (u - e) + 1 = (q - u - e + 1) + 2 * e by ring, Int.add_mul_ediv_left _ _ two_ne_zero]
  rw [show q - (u + e) + 1 = q - u - e + 1 by ring]
  generalize (q - u - e + 1) / 2 = X
  omega

/-- The common frequencies for a half-odd common spin; `δ` is a sign of `dn`. -/
def comOdd (m δ lam q : ℤ) : ℤ := max 0 (min m (min ((lam - δ + 2 * m) / 4) ((2 * q + 1 - δ + 2 * m + 2) / 4)) - max 0 ((2 * m - δ - (2 * q + 1) + 1) / 4))

/-- One residue, integral common spin. -/
theorem even_one {q : ℕ} (h : Far (2 * q) x y z w) (hp : HasPattern m dn lam x y z w) (hr : x % 2 = z % 2) (hmn : 2 * m ≤ dn) :
    ∃ n k A : ℤ, 2 * n = dn ∧ 2 * k = lam ∧ 2 * A = x + y ∧
      2 * ((srcNull (2 * q) x y z w : ℤ) - (common (2 * q) m dn lam).ncard) = matNull (2 * q) x y z w - valEven m n k q A := by
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  have hpar := h.even
  obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n := ⟨dn / 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, lam = 2 * k := ⟨lam / 2, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (x : ℤ) + y = 2 * A := ⟨((x : ℤ) + y) / 2, by omega⟩
  refine ⟨n, k, A, by push_cast; ring, rfl, hA.symm, ?_⟩
  have h1 := two_srcNull_even h hp hA
  have h2 : ((common (2 * q) m (2 * n) (2 * k)).ncard : ℤ) = comEven m n k q :=
    common_even (by push_cast; ring) rfl (by push_cast; ring) (by omega) (by omega)
  rw [h2, mul_sub, h1]
  unfold valEven
  ring

/-- The pairing of the free first row. -/
theorem ref_even {q a b c d : ℕ} (h : Far (2 * q) b c a d) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (p1 : a % 2 = b % 2) (p2 : b % 2 = c % 2)
    (p3 : c % 2 = d % 2) : (matNull (2 * q) b c a d : ℤ) =
      valEven (((c : ℤ) - b) / 2) (((d : ℤ) - a) / 2) (((b : ℤ) + c - a - d) / 2) q (((b : ℤ) + c) / 2) := by
  have hp : HasPattern ((c - b) / 2) (d - a) ((b : ℤ) + c - (a + d)) b c a d :=
    pattern_le' (by omega) (by omega) (by omega)
  obtain ⟨n, k, A, e1, e2, e3, e4⟩ := even_one h hp p1.symm (by omega)
  have hfree : NullFree.Free ⟨2 * q, b, c, a, d⟩ := ⟨h1, h2, p1, p2, fun ho => by rcases ho with ⟨r, hr⟩; dsimp only at hr; omega, fun _ => ⟨by dsimp only; omega, h3⟩⟩
  have h5 := NullKer.gridKer_free hfree (m := (c - b) / 2) (by dsimp only; omega)
  have h6 : srcNull (2 * q) b c a d = (NullKer.firstRow ⟨2 * q, b, c, a, d⟩ ((c - b) / 2)).card := h5
  have h7 := card_firstRow (S := 2 * q) (dn := d - a) (x := b) (y := c) (z := a) (w := d) (m := (c - b) / 2) (by omega)
    (by rw [abs_of_nonpos (by omega)]; omega) (h.bounds hp).2 h.even
  obtain ⟨n', hn'⟩ : ∃ n' : ℤ, ((d - a : ℕ) : ℤ) = 2 * n' := ⟨n, e1.symm⟩
  have h8 : ((common (2 * q) ((c - b) / 2) (d - a) ((b : ℤ) + c - (a + d))).ncard : ℤ) = comEven ((c - b) / 2 : ℕ) n k q :=
    common_even e1.symm e2.symm (by push_cast; ring) (by omega) (by omega)
  have h9 : |k| ≤ n - ((c - b) / 2 : ℕ) := abs_le.2 ⟨by omega, by omega⟩
  rw [comEven_full h9] at h8
  have h10 : (srcNull (2 * q) b c a d : ℤ) = (common (2 * q) ((c - b) / 2) (d - a) ((b : ℤ) + c - (a + d))).ncard := by
    rw [h6, h7, h8]
    omega
  rw [h10, sub_self, mul_zero] at e4
  rw [show ((c : ℤ) - b) / 2 = ((c - b) / 2 : ℕ) by omega, show ((d : ℤ) - a) / 2 = n by omega, show ((b : ℤ) + c - a - d) / 2 = k by omega,
    show ((b : ℤ) + c) / 2 = A by omega]
  linarith

theorem Far.perm {o : Fin 4 → ℕ} (h : Far S (o 0) (o 1) (o 2) (o 3)) (f : Fin 4 → Fin 4) (hf : Function.Bijective f) :
    Far S (o (f 0)) (o (f 1)) (o (f 2)) (o (f 3)) := by
  obtain ⟨t, D, h1, h2, h3⟩ := h.ex
  have h4 : ∀ i, t ≤ o i ∧ o i ≤ t + D := fun i => by fin_cases i <;> simp <;> omega
  refine ⟨?_, t, D, ⟨(h4 _).1, (h4 _).1, (h4 _).1, (h4 _).1⟩, ⟨(h4 _).2, (h4 _).2, (h4 _).2, (h4 _).2⟩, h3⟩
  have h5 := (Equiv.ofBijective f hf).sum_comp o
  simp only [Fin.sum_univ_four, Equiv.ofBijective_apply] at h5
  have := h.even
  omega

/-- The nullity of the matrix for sorted pairs, integral common spin and one residue. -/
theorem mat_even {q : ℕ} (h : Far (2 * q) x y z w) (h1 : x ≤ y) (h2 : z ≤ w) (p1 : x % 2 = y % 2) (p2 : y % 2 = z % 2) (p3 : z % 2 = w % 2)
    (hd : y - x ≤ w - z) : (matNull (2 * q) x y z w : ℤ) =
      valEven (((y : ℤ) - x) / 2) (((w : ℤ) - z) / 2) (((x : ℤ) + y - z - w) / 2) q (((x : ℤ) + y) / 2) := by
  have ho : (x ≤ y ∧ y ≤ z ∧ z ≤ w) ∨ (x ≤ z ∧ z ≤ y ∧ y ≤ w) ∨ (z ≤ x ∧ x ≤ y ∧ y ≤ w) ∨ (z ≤ x ∧ x ≤ w ∧ w ≤ y) ∨ (z ≤ w ∧ w ≤ x ∧ x ≤ y) := by omega
  rcases ho with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · obtain ⟨u, rfl⟩ : ∃ u, y = x + 2 * u := ⟨(y - x) / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, z = x + 2 * u + 2 * v := ⟨(z - (x + 2 * u)) / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, w = x + 2 * u + 2 * v + 2 * e := ⟨(w - (x + 2 * u + 2 * v)) / 2, by omega⟩
    have e1 : matNull (2 * q) (x + 2 * u) (x + 2 * u + 2 * v) x (x + 2 * u + 2 * v + 2 * e) = _ :=
      matNull_order (2 * q) ![x, x + 2 * u, x + 2 * u + 2 * v, x + 2 * u + 2 * v + 2 * e] ![1, 2, 0, 3] (by decide)
    have e2 : Far (2 * q) (x + 2 * u) (x + 2 * u + 2 * v) x (x + 2 * u + 2 * v + 2 * e) :=
      Far.perm (o := ![x, x + 2 * u, x + 2 * u + 2 * v, x + 2 * u + 2 * v + 2 * e]) h ![1, 2, 0, 3] (by decide)
    refine (congrArg Nat.cast e1.symm).trans ((ref_even e2 a1 a2 a3 p1 p2 p3).trans ?_)
    have e3 := val_one (u := u) (v := v) (e := e) (q := q) (a := x) (k := -(u + 2 * v + e)) (A := x + u) (by omega) (by omega) (by omega) (by omega) rfl rfl
    convert e3.symm using 2 <;> omega
  · obtain ⟨u, rfl⟩ : ∃ u, z = x + 2 * u := ⟨(z - x) / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, y = x + 2 * u + 2 * v := ⟨(y - (x + 2 * u)) / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, w = x + 2 * u + 2 * v + 2 * e := ⟨(w - (x + 2 * u + 2 * v)) / 2, by omega⟩
    have e1 : matNull (2 * q) (x + 2 * u) (x + 2 * u + 2 * v) x (x + 2 * u + 2 * v + 2 * e) = _ :=
      matNull_order (2 * q) ![x, x + 2 * u + 2 * v, x + 2 * u, x + 2 * u + 2 * v + 2 * e] ![2, 1, 0, 3] (by decide)
    have e2 : Far (2 * q) (x + 2 * u) (x + 2 * u + 2 * v) x (x + 2 * u + 2 * v + 2 * e) :=
      Far.perm (o := ![x, x + 2 * u + 2 * v, x + 2 * u, x + 2 * u + 2 * v + 2 * e]) h ![2, 1, 0, 3] (by decide)
    refine (congrArg Nat.cast e1.symm).trans ((ref_even e2 a1 a2 a3 (by omega) (by omega) (by omega)).trans ?_)
    have e3 := val_two (u := u) (v := v) (e := e) (q := q) (a := x) (k := -(u + e)) (A := x + u + v) (by omega) (by omega) (by omega) (by omega) rfl rfl
    convert e3.symm using 2 <;> omega
  · exact ref_even h a1 a2 a3 (by omega) (by omega) (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, x = z + 2 * u := ⟨(x - z) / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = z + 2 * u + 2 * v := ⟨(w - (z + 2 * u)) / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, y = z + 2 * u + 2 * v + 2 * e := ⟨(y - (z + 2 * u + 2 * v)) / 2, by omega⟩
    have e1 : matNull (2 * q) (z + 2 * u) (z + 2 * u + 2 * v) z (z + 2 * u + 2 * v + 2 * e) = _ :=
      matNull_order (2 * q) ![z + 2 * u, z + 2 * u + 2 * v + 2 * e, z, z + 2 * u + 2 * v] ![0, 3, 2, 1] (by decide)
    have e2 : Far (2 * q) (z + 2 * u) (z + 2 * u + 2 * v) z (z + 2 * u + 2 * v + 2 * e) :=
      Far.perm (o := ![z + 2 * u, z + 2 * u + 2 * v + 2 * e, z, z + 2 * u + 2 * v]) h ![0, 3, 2, 1] (by decide)
    refine (congrArg Nat.cast e1.symm).trans ((ref_even e2 a1 a2 a3 (by omega) (by omega) (by omega)).trans ?_)
    have e3 := val_two' (u := u) (v := v) (e := e) (q := q) (a := z) (k := u + e) (A := z + 2 * u + v + e) (by omega) (by omega) (by omega) (by omega) rfl rfl
    convert e3.symm using 2 <;> omega
  · obtain ⟨u, rfl⟩ : ∃ u, w = z + 2 * u := ⟨(w - z) / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, x = z + 2 * u + 2 * v := ⟨(x - (z + 2 * u)) / 2, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, y = z + 2 * u + 2 * v + 2 * e := ⟨(y - (z + 2 * u + 2 * v)) / 2, by omega⟩
    have e1 : matNull (2 * q) (z + 2 * u) (z + 2 * u + 2 * v) z (z + 2 * u + 2 * v + 2 * e) = _ :=
      matNull_order (2 * q) ![z + 2 * u + 2 * v, z + 2 * u + 2 * v + 2 * e, z, z + 2 * u] ![3, 0, 2, 1] (by decide)
    have e2 : Far (2 * q) (z + 2 * u) (z + 2 * u + 2 * v) z (z + 2 * u + 2 * v + 2 * e) :=
      Far.perm (o := ![z + 2 * u + 2 * v, z + 2 * u + 2 * v + 2 * e, z, z + 2 * u]) h ![3, 0, 2, 1] (by decide)
    refine (congrArg Nat.cast e1.symm).trans ((ref_even e2 a1 a2 a3 (by omega) (by omega) (by omega)).trans ?_)
    have e3 := val_one' (u := u) (v := v) (e := e) (q := q) (a := z) (k := u + 2 * v + e) (A := z + 2 * u + 2 * v + e) (by omega) (by omega) (by omega) (by omega)
      rfl rfl
    convert e3.symm using 2 <;> omega

/-- Integral common spin: the source nullity of a grid with large outer spins. -/
theorem srcNull_even {q : ℕ} (h : Far (2 * q) x y z w) (hp : HasPattern m dn lam x y z w) (hmn : 2 * m ≤ dn) :
    srcNull (2 * q) x y z w = (common (2 * q) m dn lam).ncard := by
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  have hpar := h.even
  by_cases hr : x % 2 = z % 2
  · obtain ⟨n, k, A, e1, e2, e3, e4⟩ := even_one h hp hr hmn
    have key : ∀ x' y' z' w' : ℕ, matNull (2 * q) x' y' z' w' = matNull (2 * q) x y z w → (y' : ℤ) - x' = 2 * m → (w' : ℤ) - z' = dn →
        (x' : ℤ) + y' = x + y → (z' : ℤ) + w' = z + w → Far (2 * q) x' y' z' w' → x' % 2 = z' % 2 →
          srcNull (2 * q) x y z w = (common (2 * q) m dn lam).ncard := fun x' y' z' w' r1 r2 r3 r4 r5 r6 r7 => by
      have h1 := mat_even r6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show ((y' : ℤ) - x') / 2 = m by omega, show ((w' : ℤ) - z') / 2 = n by omega, show ((x' : ℤ) + y' - z' - w') / 2 = k by omega,
        show ((x' : ℤ) + y') / 2 = A by omega, r1] at h1
      omega
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2
    · exact key y x w z (by rw [matNull_swap, matNull_swap']) q1 q2 (by ring) (by ring)
        (Far.perm (o := ![x, y, z, w]) h ![1, 0, 3, 2] (by decide)) (by omega)
    · exact key y x z w (by rw [matNull_swap]) q1 q2 (by ring) rfl (Far.perm (o := ![x, y, z, w]) h ![1, 0, 2, 3] (by decide)) (by omega)
    · exact key x y w z (by rw [matNull_swap']) q1 q2 rfl (by ring) (Far.perm (o := ![x, y, z, w]) h ![0, 1, 3, 2] (by decide)) (by omega)
    · exact key x y z w rfl q1 q2 rfl rfl h hr
  · rw [common_mixed (n := (dn : ℤ) / 2) (k := lam / 2) (by omega) (by omega) (by omega) (by omega)]
    exact gridKer_mixed (c := ⟨2 * q, x, y, z, w⟩) (by simp) (Nat.even_iff.2 (by dsimp only; omega)) (Nat.even_iff.2 (by dsimp only; omega))
      (by dsimp only; omega)

end TwoReflections.Null
