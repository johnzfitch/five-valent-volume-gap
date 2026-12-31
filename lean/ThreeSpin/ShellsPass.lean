/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: what the passes of the checker over the
lists compute, as statements on rational numbers.
-/
import ThreeSpin.ShellsChain

namespace ThreeSpin.Sh

open Finset

/-- The entry `i` of a list, `0` outside. -/
def gd (l : List ℕ) (i : ℕ) : ℚ := ((l.getD i 0 : ℕ) : ℚ)

@[simp] theorem gd_nil (i : ℕ) : gd [] i = 0 := by simp [gd]
@[simp] theorem gd_cons_zero (x : ℕ) (l : List ℕ) : gd (x :: l) 0 = x := by simp [gd]
@[simp] theorem gd_cons_succ (x : ℕ) (l : List ℕ) (i : ℕ) : gd (x :: l) (i + 1) = gd l i := by simp [gd]
theorem gd_hd (l : List ℕ) : ((hd l : ℕ) : ℚ) = gd l 0 := by cases l <;> simp [hd]
theorem gd_tl (l : List ℕ) (i : ℕ) : gd (tl l) i = gd l (i + 1) := by cases l <;> simp [tl]
theorem gd_nonneg (l : List ℕ) (i : ℕ) : 0 ≤ gd l i := by unfold gd; positivity
theorem gd_out {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : gd l i = 0 := by
  unfold gd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem sumN_gd (l : List ℕ) : ((sumN l : ℕ) : ℚ) = ∑ i ∈ range l.length, gd l i := by
  induction l with
  | nil => simp [sumN]
  | cons x l ih =>
    have e : sumN (x :: l) = x + sumN l := rfl
    rw [e, List.length_cons, sum_range_succ', Nat.cast_add, ih, add_comm]
    simp

theorem lastL_gd (l : List ℕ) : ∀ d, 0 < l.length → ((lastL l d : ℕ) : ℚ) = gd l (l.length - 1) := by
  induction l with
  | nil => intro d h; simp at h
  | cons x l ih =>
    intro d _
    have e : lastL (x :: l) d = lastL l x := rfl
    rw [e]
    cases l with
    | nil => simp [lastL]
    | cons y l => rw [ih x (by simp)]; simp

theorem gcdL_dvd (l : List ℕ) : ∀ g, gcdL l g ∣ g ∧ ∀ i, gcdL l g ∣ l.getD i 0 := by
  induction l with
  | nil => intro g; exact ⟨dvd_rfl, fun i => by simp⟩
  | cons x l ih =>
    intro g
    have e : gcdL (x :: l) g = gcdL l (Nat.gcd x g) := rfl
    rw [e]
    refine ⟨(ih _).1.trans (Nat.gcd_dvd_right _ _), fun i => ?_⟩
    cases i with
    | zero => simpa using (ih _).1.trans (Nat.gcd_dvd_left _ _)
    | succ i => simpa using (ih _).2 i

theorem divL_eq (g : ℕ) (l : List ℕ) : divL g l = l.map (· / g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : divL g (x :: l) = (x / g) :: divL g l := rfl
    rw [e, ih]; rfl

theorem divL_gd {g : ℕ} {l : List ℕ} (h : ∀ i, g ∣ l.getD i 0) (i : ℕ) : gd (divL g l) i * g = gd l i := by
  have : (divL g l).getD i 0 = l.getD i 0 / g := by
    rw [divL_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases l[i]? <;> simp
  unfold gd
  rw [this]
  exact_mod_cast Nat.div_mul_cancel (h i)

@[simp] theorem divL_length (g : ℕ) (l : List ℕ) : (divL g l).length = l.length := by rw [divL_eq]; simp

/-! ### The main pass -/

theorem pass_sound (a A B c U wd : ℕ) : ∀ (Z2 Z1 Cp Cn uu : List ℕ) (j Pp Pn Kp Kn : ℕ) (k : List ℕ → Bool),
    pass a A B c U wd Z2 Z1 Cp Cn uu j Pp Pn Kp Kn k = true →
    ∃ (l : List ℕ) (K : ℕ → ℚ), k l = true ∧ l.length = Z2.length + 1 ∧ K 0 = (Kp : ℚ) - Kn ∧ K Z2.length = 0 ∧
      (∀ i < Z2.length, K i = gd Z1 i * A + gd Cp i * c - gd Z2 i * B - gd Cn i * c + K (i + 1)) ∧
      gd l 0 = wd * ((vv a j : ℕ) * U * (gd Z1 0 * A - K 0) + gd uu 0 * ((Pp : ℚ) - Pn)) ∧
      ∀ i < Z2.length, gd l (i + 1) =
        wd * ((vv a (j - (i + 1)) : ℕ) * U * (gd Z1 (i + 1) * A - K (i + 1)) + gd uu (i + 1) * K i) := by
  intro Z2
  induction Z2 with
  | nil =>
    intro Z1 Cp Cn uu j Pp Pn Kp Kn k h
    have e : pass a A B c U wd [] Z1 Cp Cn uu j Pp Pn Kp Kn k =
      fN (vv a j * U * (hd Z1 * A) + hd uu * Pp) fun p => fN (hd uu * Pn) fun n =>
        cond (Nat.beq Kp Kn) (cond (Nat.ble n p) (fN (wd * (p - n)) fun o => k [o]) false) false := rfl
    rw [e] at h
    simp only [fN_eq] at h
    obtain ⟨h1, h⟩ := cond_true h
    obtain ⟨h2, h⟩ := cond_true h
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    refine ⟨_, fun _ => 0, h, rfl, by rw [h1]; simp, rfl, by simp, ?_, by simp⟩
    rw [gd_cons_zero, Nat.cast_mul, Nat.cast_sub h2]
    push_cast
    rw [gd_hd, gd_hd]; ring
  | cons z2 Z2 ih =>
    intro Z1 Cp Cn uu j Pp Pn Kp Kn k h
    have e : pass a A B c U wd (z2 :: Z2) Z1 Cp Cn uu j Pp Pn Kp Kn k =
      fN (hd Z1 * A) fun za => fN (vv a j * U) fun vU => fN (hd uu) fun u =>
      fN (vU * (za + Kn) + u * Pp) fun p => fN (vU * Kp + u * Pn) fun n =>
      cond (Nat.ble n p) (fN (wd * (p - n)) fun o => fN (Kp + (z2 * B + hd Cn * c)) fun Kp' =>
        fN (Kn + (za + hd Cp * c)) fun Kn' =>
        pass a A B c U wd Z2 (tl Z1) (tl Cp) (tl Cn) (tl uu) (Nat.pred j) Kp Kn Kp' Kn' fun l => k (o :: l))
          false := rfl
    rw [e] at h
    simp only [fN_eq] at h
    obtain ⟨h1, h⟩ := cond_true h
    have h1 := Nat.le_of_ble_eq_true h1
    obtain ⟨l, K, k1, k2, k3, k4, k5, k6, k7⟩ := ih _ _ _ _ _ _ _ _ _ _ h
    refine ⟨_, fun i => Nat.casesOn i ((Kp : ℚ) - Kn) K, k1, by simp [k2], rfl, k4, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        show (Kp : ℚ) - Kn = _ + K 0
        rw [k3]; push_cast
        rw [gd_hd, gd_hd, gd_hd, gd_cons_zero]; ring
      | succ i =>
        have := k5 i (by simpa using hi)
        simp only [gd_tl] at this
        simpa using this
    · show _ = (wd : ℚ) * ((vv a j : ℕ) * U * (gd Z1 0 * A - ((Kp : ℚ) - Kn)) + gd uu 0 * ((Pp : ℚ) - Pn))
      rw [gd_cons_zero, Nat.cast_mul, Nat.cast_sub h1]
      push_cast
      rw [gd_hd, gd_hd]; ring
    · intro i hi
      cases i with
      | zero =>
        simp only [gd_tl] at k6
        simpa [Nat.pred_eq_sub_one] using k6
      | succ i =>
        have := k7 i (by simpa using hi)
        simp only [gd_tl] at this
        rw [show Nat.pred j - (i + 1) = j - (i + 1 + 1) by rw [Nat.pred_eq_sub_one]; omega] at this
        simpa using this

/-- The auxiliary pass; `s` are the tails, with the value `Cd` after the last entry. -/
theorem passC_sound (a U Cd : ℕ) : ∀ (Cp Cn uu : List ℕ) (j P Kp Kn : ℕ) (k : List ℕ → List ℕ → Bool),
    passC a U Cd Cp Cn uu j P Kp Kn k = true →
    ∃ (p n : List ℕ) (s : ℕ → ℚ), k p n = true ∧ p.length = Cp.length + 1 ∧ n.length = Cp.length + 1 ∧
      s 0 = (Kp : ℚ) - Kn ∧ s Cp.length = Cd ∧ (∀ i < Cp.length, s i = gd Cn i - gd Cp i + s (i + 1)) ∧
      gd p 0 - gd n 0 = (vv a j : ℕ) * U * s 0 - gd uu 0 * P ∧
      ∀ i < Cp.length, gd p (i + 1) - gd n (i + 1) =
        (vv a (j - (i + 1)) : ℕ) * U * s (i + 1) - gd uu (i + 1) * s i := by
  have T : ∀ x y : ℕ, (((x - y : ℕ) : ℚ) - ((y - x : ℕ) : ℚ)) = x - y := by
    intro x y
    rcases le_total x y with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  intro Cp
  induction Cp with
  | nil =>
    intro Cn uu j P Kp Kn k h
    have e : passC a U Cd [] Cn uu j P Kp Kn k =
      fN (vv a j * U * Cd) fun p => fN (hd uu * P) fun n =>
        cond (Nat.beq Kp (Kn + Cd)) (fN (p - n) fun x => fN (n - p) fun y => k [x] [y]) false := rfl
    rw [e] at h
    simp only [fN_eq] at h
    obtain ⟨h1, h⟩ := cond_true h
    have h1 := Nat.eq_of_beq_eq_true h1
    refine ⟨_, _, fun _ => Cd, h, rfl, rfl, by rw [h1]; push_cast; ring, rfl, by simp, ?_, by simp⟩
    rw [gd_cons_zero, gd_cons_zero, T]; push_cast; rw [gd_hd]
  | cons cp Cp ih =>
    intro Cn uu j P Kp Kn k h
    have e : passC a U Cd (cp :: Cp) Cn uu j P Kp Kn k = cond (Nat.ble Kn Kp) (fN (Kp - Kn) fun K =>
      fN (vv a j * U * K) fun p => fN (hd uu * P) fun n => fN (p - n) fun x => fN (n - p) fun y =>
      fN (Kp + cp) fun Kp' => fN (Kn + hd Cn) fun Kn' =>
      passC a U Cd Cp (tl Cn) (tl uu) (Nat.pred j) K Kp' Kn' fun l l' => k (x :: l) (y :: l')) false := rfl
    rw [e] at h
    simp only [fN_eq] at h
    obtain ⟨h1, h⟩ := cond_true h
    have h1 := Nat.le_of_ble_eq_true h1
    obtain ⟨p, n, s, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ih _ _ _ _ _ _ _ h
    refine ⟨_, _, fun i => Nat.casesOn i ((Kp : ℚ) - Kn) s, k1, by simp [k2], by simp [k3], rfl, k5, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        show (Kp : ℚ) - Kn = _ + s 0
        rw [k4]; push_cast
        rw [gd_hd, gd_cons_zero]; ring
      | succ i =>
        have := k6 i (by simpa using hi)
        simp only [gd_tl] at this
        simpa using this
    · show _ = ((vv a j : ℕ) : ℚ) * U * ((Kp : ℚ) - Kn) - gd uu 0 * P
      rw [gd_cons_zero, gd_cons_zero, T]; push_cast [Nat.cast_sub h1]; rw [gd_hd]
    · intro i hi
      cases i with
      | zero =>
        simp only [gd_tl] at k7
        rw [Nat.cast_sub h1] at k7
        simpa [Nat.pred_eq_sub_one] using k7
      | succ i =>
        have := k8 i (by simpa using hi)
        simp only [gd_tl] at this
        rw [show Nat.pred j - (i + 1) = j - (i + 1 + 1) by rw [Nat.pred_eq_sub_one]; omega] at this
        simpa using this

/-! ### The energy -/

/-- `q i` are the factors `1 / (h i * g (r - i))` up to the scale `s`. -/
theorem ener_aux (a U R L : ℕ) (uu : List ℕ) (q : ℕ → ℚ) (r m K : ℕ)
    (hq : ∀ i < K, gd uu (i + 1) * q (i + 1) = (vv a (r - i) : ℕ) * U * q i) (hu : ∀ i < K, 0 < gd uu (i + 1)) :
    ∀ (Z : List ℕ) (z : ℕ) (vs : List ℕ) (i A S B : ℕ) (s Aq Sq : ℚ), i + Z.length ≤ K → 0 < s →
      (∀ j, gd vs j = gd uu (i + j)) →
      (A : ℚ) * gd uu i = s * Aq → (S : ℚ) * gd uu i = s * Sq → (B : ℚ) = s * q i →
      ener a U R L (z :: Z) vs (r - i) (m + i) A S B = true →
      (Aq + ∑ l ∈ range (Z.length + 1), ((m : ℚ) + (i + l : ℕ)) * (m + (i + l : ℕ) + 1) * gd (z :: Z) l ^ 2 * q (i + l)) ^ 4 ≤
        ((Sq + ∑ l ∈ range (Z.length + 1), gd (z :: Z) l * q (i + l)) * L) ^ 4 * R := by
  intro Z
  induction Z with
  | nil =>
    intro z vs i A S B s Aq Sq hK hs hvs hA hS hB h
    have e : ener a U R L [z] vs (r - i) (m + i) A S B = fN (hd vs) fun u => fN (z * B) fun zB =>
      fN (A * u + (m + i) * (m + i + 1) * (z * zB)) fun A => fN (S * u + zB) fun S =>
      fN (B * (vv a (r - i) * U)) fun B => Nat.ble (A ^ 4) ((S * L) ^ 4 * R) := rfl
    rw [e] at h
    simp only [fN_eq] at h
    have h := (Nat.cast_le (α := ℚ)).2 (Nat.le_of_ble_eq_true h)
    push_cast at h
    have h0 : ((hd vs : ℕ) : ℚ) = gd uu i := by rw [gd_hd, hvs]; rfl
    rw [h0, hA, hS, hB] at h
    simp only [List.length_nil, zero_add, sum_range_one, gd_cons_zero, add_zero]
    refine le_of_mul_le_mul_left ?_ (show 0 < s ^ 4 by positivity)
    calc _ = (s * Aq + ((m : ℚ) + i) * (m + i + 1) * (z * (z * (s * q i)))) ^ 4 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  | cons z' Z ih =>
    intro z vs i A S B s Aq Sq hK hs hvs hA hS hB h
    have e : ener a U R L (z :: z' :: Z) vs (r - i) (m + i) A S B = fN (hd vs) fun u => fN (z * B) fun zB =>
      fN (A * u + (m + i) * (m + i + 1) * (z * zB)) fun A => fN (S * u + zB) fun S =>
      fN (B * (vv a (r - i) * U)) fun B =>
        ener a U R L (z' :: Z) (tl vs) (Nat.pred (r - i)) (m + i + 1) A S B := rfl
    rw [e] at h
    simp only [fN_eq] at h
    have h0 : ((hd vs : ℕ) : ℚ) = gd uu i := by rw [gd_hd, hvs]; rfl
    simp only [List.length_cons] at hK
    rw [show Nat.pred (r - i) = r - (i + 1) by rw [Nat.pred_eq_sub_one]; omega, add_assoc m i 1] at h
    have hui := hu i (by omega)
    have := ih z' (tl vs) (i + 1) _ _ _ (s * gd uu (i + 1))
      (Aq + ((m : ℚ) + i) * (m + i + 1) * z ^ 2 * q i) (Sq + z * q i) (by omega) (by positivity)
      (fun j => by rw [gd_tl, hvs]; congr 1; ring)
      (by push_cast; rw [h0, hA, hB]; ring) (by push_cast; rw [h0, hS, hB]; ring)
      (by push_cast; rw [hB]; linear_combination (-s) * hq i (by omega)) h
    rw [List.length_cons, sum_range_succ' _ (Z.length + 1), sum_range_succ' _ (Z.length + 1)]
    simp only [gd_cons_succ, gd_cons_zero, add_zero]
    have e1 : ∀ l, i + 1 + l = i + (l + 1) := fun l => by ring
    simp only [e1] at this
    rw [← add_assoc, ← add_assoc, add_right_comm, add_right_comm Sq]
    exact this

theorem ener_sound (a U R L : ℕ) (uu : List ℕ) (q : ℕ → ℚ) (r m K : ℕ)
    (hq : ∀ i < K, gd uu (i + 1) * q (i + 1) = (vv a (r - i) : ℕ) * U * q i) (hu : ∀ i < K, 0 < gd uu (i + 1))
    (hq0 : 0 < q 0) (Z : List ℕ) (hZ : Z.length = K + 1) (h : ener a U R L Z uu r m 0 0 1 = true) :
    (∑ l ∈ range (K + 1), ((m : ℚ) + l) * (m + l + 1) * gd Z l ^ 2 * q l) ^ 4 ≤
      ((∑ l ∈ range (K + 1), gd Z l * q l) * L) ^ 4 * R := by
  cases Z with
  | nil => simp at hZ
  | cons z Z =>
    have hZ : Z.length = K := by simpa using hZ
    have := ener_aux a U R L uu q r m K hq hu Z z uu 0 0 0 1 (1 / q 0) 0 0 (by omega) (by positivity)
      (fun j => by rw [zero_add]) (by simp) (by simp) (by field_simp; simp) h
    subst hZ
    simpa only [zero_add] using this

end ThreeSpin.Sh
