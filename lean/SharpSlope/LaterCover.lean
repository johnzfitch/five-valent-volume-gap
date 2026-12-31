/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: bisection trees of boxes. The box
`(cn, rn, cx, rx, cz, rz)` is `|n - cn| ≤ rn`, `|x - cx| ≤ rx`, `|z - cz| ≤ rz` in the unit `1 / 2^40`.
-/
import SharpSlope.LaterAlg

namespace SharpSlope.Later

open ThreeSpin.Sh

/-- A bisection tree. Leaves: `e` no admissible point, `a` the tests with `0 < N₀`, `b` the tests with (5.8);
nodes: halve the interval of `n`, `x` or `z`. -/
inductive Tr where
  | e | a | b
  | n (l r : Tr)
  | x (l r : Tr)
  | z (l r : Tr)

noncomputable section

/-- No point of the box has `3 w < 2` and `(2 + 43 n) w ≤ 2`; `l`, `m`, `k` are the lower ends of `n`, `x`, `z`. -/
def exc (l m k : Nat) : Bool :=
  fN (Nat.mul (Nat.mul m m) (Nat.mul (Nat.mul k k) (Nat.mul k k))) fun w =>
    cond (Nat.ble (Nat.mul 2 (Nat.pow U 6)) (Nat.mul 3 w)) true
      (Nat.blt (Nat.mul 2 (Nat.pow U 7)) (Nat.mul (Nat.add (Nat.mul 2 U) (Nat.mul 43 l)) w))

/-- `r` is twice its half, and `r ≤ c`; then go on with the half. -/
def half (c r : Nat) (k : Nat → Bool) : Bool :=
  fN (Nat.div r 2) fun s => cond (Nat.beq (Nat.mul 2 s) r) (cond (Nat.ble r c) (k s) false) false

def lf (fb : Bool) (cn rn cx rx cz rz : Nat) : Bool :=
  prog tmOps fb ⟨Int.ofNat cn, Int.ofNat rn, 0, 0, 0⟩ ⟨Int.ofNat cx, 0, Int.ofNat rx, 0, 0⟩
    ⟨Int.ofNat cz, 0, 0, Int.ofNat rz, 0⟩

/-- The checker of a tree on a box. -/
def chk (t : Tr) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Tr.rec (fun cn rn cx rx cz rz => exc (Nat.sub cn rn) (Nat.sub cx rx) (Nat.sub cz rz)) (lf false) (lf true)
    (fun _ _ L R cn rn cx rx cz rz => half cn rn fun s => fN (Nat.sub cn s) fun u => fN (Nat.add cn s) fun v =>
      cond (L u s cx rx cz rz) (R v s cx rx cz rz) false)
    (fun _ _ L R cn rn cx rx cz rz => half cx rx fun s => fN (Nat.sub cx s) fun u => fN (Nat.add cx s) fun v =>
      cond (L cn rn u s cz rz) (R cn rn v s cz rz) false)
    (fun _ _ L R cn rn cx rx cz rz => half cz rz fun s => fN (Nat.sub cz s) fun u => fN (Nat.add cz s) fun v =>
      cond (L cn rn cx rx u s) (R cn rn cx rx v s) false) t

end

/-- `t` lies in the interval with centre `c` and radius `r`. -/
def In (t : ℝ) (c r : ℕ) : Prop := |t * U - c| ≤ r

/-- The assertion of `LaterStepsCheck` on a box. -/
def Ok (cn rn cx rx cz rz : ℕ) : Prop := ∀ n x z : ℝ, In n cn rn → In x cx rx → In z cz rz →
  0 < n → n < 1 → 0 < x → 0 < z → 3 * (x ^ 2 * z ^ 4) < 2 → (2 + 43 * n) * (x ^ 2 * z ^ 4) ≤ 2 → Concl n x z

theorem half_sound {c r : ℕ} {k : ℕ → Bool} (h : half c r k = true) : ∃ s, r = 2 * s ∧ r ≤ c ∧ k s = true := by
  unfold half at h
  rw [fN_eq] at h
  obtain ⟨h1, h⟩ := ThreeSpin.Sh.cond_true h
  obtain ⟨h2, h⟩ := ThreeSpin.Sh.cond_true h
  exact ⟨_, (Nat.eq_of_beq_eq_true h1).symm, Nat.le_of_ble_eq_true h2, h⟩

theorem In.split {t : ℝ} {c s : ℕ} (h : In t c (2 * s)) (hc : 2 * s ≤ c) : In t (c - s) s ∨ In t (c + s) s := by
  unfold In at *
  have hs : s ≤ c := by omega
  rw [abs_le] at h
  push_cast [Nat.cast_sub hs] at *
  rcases le_total (t * U) c with g | g
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

theorem In.low {t : ℝ} {c r : ℕ} (h : In t c r) (ht : 0 < t) : ((c - r : ℕ) : ℝ) / U ≤ t := by
  rw [div_le_iff₀ U_pos]
  unfold In at h
  rcases le_total r c with g | g
  · rw [Nat.cast_sub g]; linarith [(abs_le.1 h).1]
  · rw [Nat.sub_eq_zero_of_le g, Nat.cast_zero]; exact (mul_pos ht U_pos).le

theorem eps_of {t : ℝ} {c r : ℕ} (h : In t c r) : ∃ p : ℝ, |p| ≤ 1 ∧ t * U = c + r * p := by
  unfold In at h
  rcases Nat.eq_zero_or_pos r with g | g
  · subst g
    refine ⟨0, by simp, ?_⟩
    have := abs_nonpos_iff.1 (h.trans (by simp))
    push_cast; linarith
  · have hr : (0 : ℝ) < r := by exact_mod_cast g
    refine ⟨(t * U - c) / r, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hr, div_le_one hr]; exact h

theorem lf_sound {fb : Bool} {cn rn cx rx cz rz : ℕ} (h : lf fb cn rn cx rx cz rz = true) : Ok cn rn cx rx cz rz := by
  intro n x z hn hx hz n0 n1 x0 z0 w1 _
  obtain ⟨p, hp, ep⟩ := eps_of hn
  obtain ⟨q, hq, eq⟩ := eps_of hx
  obtain ⟨r, hr, er⟩ := eps_of hz
  have := prog_sound (ε := ⟨p, q, r, hp, hq, hr⟩) fb (n' := n) (x' := x) (z' := z)
    (by unfold Rel lin; rw [ep]; simp) (by unfold Rel lin; rw [eq]; simp) (by unfold Rel lin; rw [er]; simp) h
  obtain ⟨V⟩ := vals this
  exact concl_of_vals V n0 n1 x0 z0 (by linarith)

theorem exc_sound {cn rn cx rx cz rz : ℕ} (h : exc (cn - rn) (cx - rx) (cz - rz) = true) : Ok cn rn cx rx cz rz := by
  intro n x z hn hx hz n0 n1 x0 z0 w1 w2
  exfalso
  have ln := hn.low n0
  have lx := hx.low x0
  have lz := hz.low z0
  unfold exc at h
  rw [fN_eq] at h
  generalize cn - rn = l at *
  generalize cx - rx = m at *
  generalize cz - rz = k at *
  have hU := U_pos
  have e1 : ((Nat.mul (Nat.mul m m) (Nat.mul (Nat.mul k k) (Nat.mul k k)) : ℕ) : ℝ) / U ^ 6 =
      ((m : ℝ) / U) ^ 2 * ((k : ℝ) / U) ^ 4 := by
    simp only [Nat.mul_eq]; push_cast; field_simp
  have hw : ((Nat.mul (Nat.mul m m) (Nat.mul (Nat.mul k k) (Nat.mul k k)) : ℕ) : ℝ) / U ^ 6 ≤ x ^ 2 * z ^ 4 := by
    rw [e1]; gcongr
  generalize Nat.mul (Nat.mul m m) (Nat.mul (Nat.mul k k) (Nat.mul k k)) = w at *
  rw [div_le_iff₀ (by positivity)] at hw
  by_cases g : Nat.ble (Nat.mul 2 (Nat.pow U 6)) (Nat.mul 3 w) = true
  · have g : 2 * U ^ 6 ≤ 3 * w := Nat.le_of_ble_eq_true g
    have g : (2 : ℝ) * U ^ 6 ≤ 3 * w := by exact_mod_cast g
    have : 0 < (2 - 3 * (x ^ 2 * z ^ 4)) * (U : ℝ) ^ 6 := mul_pos (by linarith) (by positivity)
    linarith
  · rw [Bool.not_eq_true] at g
    rw [g] at h
    have g : 2 * U ^ 7 < (2 * U + 43 * l) * w := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h)
    have g : (2 : ℝ) * U ^ 7 < (2 * U + 43 * l) * w := by exact_mod_cast g
    rw [div_le_iff₀ hU] at ln
    have : (2 * (U : ℝ) + 43 * l) * w ≤ (2 * U + 43 * (n * U)) * (x ^ 2 * z ^ 4 * U ^ 6) := by gcongr
    have t : (2 + 43 * n) * (x ^ 2 * z ^ 4) * (U : ℝ) ^ 7 ≤ 2 * U ^ 7 := by gcongr
    have t2 : (2 * (U : ℝ) + 43 * (n * U)) * (x ^ 2 * z ^ 4 * U ^ 6) = (2 + 43 * n) * (x ^ 2 * z ^ 4) * U ^ 7 := by ring
    linarith

theorem chk_a : chk .a = lf false := rfl
theorem chk_b : chk .b = lf true := rfl

/-- **The checker is sound.** -/
theorem chk_sound (t : Tr) : ∀ {cn rn cx rx cz rz : ℕ}, chk t cn rn cx rx cz rz = true → Ok cn rn cx rx cz rz := by
  induction t with
  | e => exact fun h => exc_sound h
  | a => rw [chk_a]; exact fun h => lf_sound h
  | b => rw [chk_b]; exact fun h => lf_sound h
  | n L R hL hR =>
    intro cn rn cx rx cz rz h
    obtain ⟨s, rfl, h1, h⟩ := half_sound h
    rw [fN_eq, fN_eq] at h
    obtain ⟨h2, h3⟩ := ThreeSpin.Sh.cond_true h
    intro n x z hn hx hz
    rcases hn.split h1 with g | g
    · exact hL h2 n x z g hx hz
    · exact hR h3 n x z g hx hz
  | x L R hL hR =>
    intro cn rn cx rx cz rz h
    obtain ⟨s, rfl, h1, h⟩ := half_sound h
    rw [fN_eq, fN_eq] at h
    obtain ⟨h2, h3⟩ := ThreeSpin.Sh.cond_true h
    intro n x z hn hx hz
    rcases hx.split h1 with g | g
    · exact hL h2 n x z hn g hz
    · exact hR h3 n x z hn g hz
  | z L R hL hR =>
    intro cn rn cx rx cz rz h
    obtain ⟨s, rfl, h1, h⟩ := half_sound h
    rw [fN_eq, fN_eq] at h
    obtain ⟨h2, h3⟩ := ThreeSpin.Sh.cond_true h
    intro n x z hn hx hz
    rcases hz.split h1 with g | g
    · exact hL h2 n x z hn hx g
    · exact hR h3 n x z hn hx g

/-! ### Boxes put together -/

theorem Ok.n {c r s u v cx rx cz rz : ℕ} (h1 : Ok u s cx rx cz rz)
    (h2 : Ok v s cx rx cz rz) (e : u + s = c ∧ c + s = v ∧ 2 * s = r ∧ r ≤ c) :
    Ok c r cx rx cz rz := by
  obtain ⟨rfl, rfl, rfl, h⟩ := e
  intro n x z hn hx hz
  rcases hn.split h with g | g
  · rw [Nat.add_sub_cancel] at g; exact h1 n x z g hx hz
  · exact h2 n x z g hx hz
theorem Ok.x {c r s u v cn rn cz rz : ℕ} (h1 : Ok cn rn u s cz rz)
    (h2 : Ok cn rn v s cz rz) (e : u + s = c ∧ c + s = v ∧ 2 * s = r ∧ r ≤ c) :
    Ok cn rn c r cz rz := by
  obtain ⟨rfl, rfl, rfl, h⟩ := e
  intro n x z hn hx hz
  rcases hx.split h with g | g
  · rw [Nat.add_sub_cancel] at g; exact h1 n x z hn g hz
  · exact h2 n x z hn g hz
theorem Ok.z {c r s u v cn rn cx rx : ℕ} (h1 : Ok cn rn cx rx u s)
    (h2 : Ok cn rn cx rx v s) (e : u + s = c ∧ c + s = v ∧ 2 * s = r ∧ r ≤ c) :
    Ok cn rn cx rx c r := by
  obtain ⟨rfl, rfl, rfl, h⟩ := e
  intro n x z hn hx hz
  rcases hz.split h with g | g
  · rw [Nat.add_sub_cancel] at g; exact h1 n x z hn hx g
  · exact h2 n x z hn hx g

/-- The box `0 ≤ n ≤ 1/2`, `0 ≤ x ≤ 1`, `0 ≤ z ≤ 5/2` gives the check. -/
theorem of_root (h : Ok 274877906944 274877906944 549755813888 549755813888 1374389534720 1374389534720) :
    LaterStepsCheck := by
  intro k x z hk x0 x1 z0 z1 w1 w2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have n0 : 0 < 1 / (k : ℝ) := by positivity
  have n1 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk'
  refine h (1 / k) x z ?_ ?_ ?_ n0 (by linarith) x0 z0 w1 w2 <;> unfold In <;>
    norm_num only [U] <;> rw [abs_le] <;> constructor <;> linarith

end SharpSlope.Later
