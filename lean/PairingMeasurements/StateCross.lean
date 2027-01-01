/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: errors that are small in the bands of `l_A` and have the energy of a wave in `l_B` are small in the
bands of `l_B` (`cross_bands`). So a vector that is near a wave in one pairing is near a wave in the other one (`near_cross`).
-/
import PairingMeasurements.StateDual

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow

lemma ep_half {θ X : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hX : 0 ≤ X) {j : ℕ} (hj : (j : ℝ) ≤ X + 4) : ep θ X j ≤ Real.exp 2 * ep (θ / 2) X j := by
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  unfold ep
  rw [mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith [mul_nonneg hj0 h0.le, mul_nonneg hX h0.le]

/-- A smaller exponent. -/
lemma ep_anti {η η' X : ℝ} (h0 : 0 ≤ η') (h1 : η' ≤ η) (hX : 0 ≤ X) {k : ℕ} (hk : (k : ℝ) ≤ X + 4) : ep η X k ≤ Real.exp (4 * η) * ep η' X k := by
  have hj0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h2 : 0 ≤ η - η' := by linarith
  unfold ep
  rw [mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine add_le_add (add_le_add ?_ ?_) ?_ <;> refine Real.exp_le_exp.2 ?_
  · nlinarith [mul_nonneg hj0 h2]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ X + 4 - k) h2]
  · nlinarith [mul_nonneg hX h2]

/-- The distance of two bands is paid by the overlap. -/
lemma ep_move {η X s : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 8) {j k : ℕ} (hs : s = j - (X - k)) : ep η X j * Real.exp (-|s| / 4) ≤ ep η X k * Real.exp (-|s| / 8) := by
  have a1 := le_abs_self s
  have a2 := neg_le_abs s
  have a3 := abs_nonneg s
  unfold ep
  rw [add_mul, add_mul, add_mul, add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  have b1 : Real.exp (-(j : ℝ) * η + -|s| / 4) ≤ Real.exp ((k - X) * η + -|s| / 8) := Real.exp_le_exp.2 (by
    have : -(j : ℝ) * η = (k - X) * η - s * η := by rw [hs]; ring
    rw [this]; nlinarith)
  have b2 : Real.exp ((j - X) * η + -|s| / 4) ≤ Real.exp (-(k : ℝ) * η + -|s| / 8) := Real.exp_le_exp.2 (by
    have : (j - X) * η = -(k : ℝ) * η + s * η := by rw [hs]; ring
    rw [this]; nlinarith)
  have b3 : Real.exp (-X * (η / 4) + -|s| / 4) ≤ Real.exp (-X * (η / 4) + -|s| / 8) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The bands between the two ends. -/
lemma ep_mid {θ X : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 4) {j k : ℕ} (hk : (k : ℝ) ≤ X + 4) (hj : (j : ℝ) ≤ X + 4) (h2 : X - k ≤ j) (h3 : (j : ℝ) - (X - k) < 2 * (X - j)) :
    ep θ X j ≤ Real.exp 1 * ep (θ / 6) X k * (ep (θ / 8) X j + ep (θ / 2) X j) := by
  have hX : (k : ℝ) < 3 * (X - j) := by linarith
  have e : ∀ x y z w : ℝ, x ≤ 1 + y + z → w = Real.exp y * Real.exp z → Real.exp x ≤ Real.exp 1 * w := fun x y z w h hw => by
    rw [hw, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have b1 := e (-(j : ℝ) * θ) ((k - X) * (θ / 6)) (-(j : ℝ) * (θ / 8)) _ (by nlinarith [mul_nonneg hj0 h0.le, mul_nonneg (by linarith : 0 ≤ (j : ℝ) - (X - k)) h0.le, mul_nonneg (by linarith : 0 ≤ X + 4 - k) h0.le]) rfl
  have b2 := e ((j - X) * θ) (-(k : ℝ) * (θ / 6)) ((j - X) * (θ / 2)) _ (by nlinarith [mul_pos (by linarith : 0 < 3 * (X - j) - k) h0]) rfl
  have b3 := e (-X * (θ / 4)) (-X * (θ / 6 / 4)) (-(j : ℝ) * (θ / 8)) _ (by nlinarith [mul_nonneg (by linarith : 0 ≤ X + 4 - j) h0.le, mul_nonneg (by linarith : 0 ≤ X) h0.le]) rfl
  have pp := fun x : ℝ => Real.exp_pos x
  have p1 := pp 1
  unfold ep
  obtain ⟨A₁, hA₁⟩ : ∃ A, A = Real.exp (-(k : ℝ) * (θ / 6)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A, A = Real.exp ((k - X) * (θ / 6)) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A, A = Real.exp (-X * (θ / 6 / 4)) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ A, A = Real.exp (-(j : ℝ) * (θ / 8)) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ A, A = Real.exp ((j - X) * (θ / 2)) := ⟨_, rfl⟩
  have r1 : 0 < A₁ := by rw [hA₁]; exact pp _
  have r2 : 0 < A₂ := by rw [hA₂]; exact pp _
  have r3 : 0 < A₃ := by rw [hA₃]; exact pp _
  have r4 : 0 < B₁ := by rw [hB₁]; exact pp _
  have r5 : 0 < B₂ := by rw [hB₂]; exact pp _
  rw [← hA₂, ← hB₁] at b1
  rw [← hA₁, ← hB₂] at b2
  rw [← hA₃, ← hB₁] at b3
  rw [← hA₁, ← hA₂, ← hA₃, ← hB₁, ← hB₂]
  have p2 := pp ((j - X) * (θ / 8)); have p3 := pp (-X * (θ / 8 / 4)); have p4 := pp (-(j : ℝ) * (θ / 2)); have p5 := pp (-X * (θ / 2 / 4))
  refine (add_le_add (add_le_add b1 b2) b3).trans ?_
  calc _ = Real.exp 1 * (A₂ * B₁ + A₁ * B₂ + A₃ * B₁) := by ring
    _ ≤ Real.exp 1 * ((A₁ + A₂ + A₃) * (B₁ + B₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ p1.le
        nlinarith [mul_pos r1 r4, mul_pos r2 r5, mul_pos r3 r5]
    _ ≤ Real.exp 1 * ((A₁ + A₂ + A₃) * (B₁ + Real.exp ((j - X) * (θ / 8)) + Real.exp (-X * (θ / 8 / 4)) + (Real.exp (-(j : ℝ) * (θ / 2)) + B₂ + Real.exp (-X * (θ / 2 / 4))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) p1.le
        linarith
    _ = _ := by ring

/-- A geometric sum in both directions. -/
lemma two_sided (m : ℝ) (N : ℕ) : ∑ j ∈ range N, Real.exp (-|(j : ℝ) - m| / 8) ≤ 36 := by
  set p := ⌊m⌋₊ with hp
  have h1 : ∀ j : ℕ, Real.exp (-|(j : ℝ) - m| / 8) ≤ Real.exp (1 / 8) * Real.exp (-|(j : ℝ) - p| / 8) := fun j => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h2 : |(j : ℝ) - p| ≤ |(j : ℝ) - m| + 1 := by
      rcases le_total 0 m with h | h
      · have a1 := Nat.floor_le h
        have a2 := Nat.lt_floor_add_one m
        have := abs_sub_le (j : ℝ) m p
        have : |m - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        linarith
      · have : p = 0 := Nat.floor_of_nonpos h
        rw [this, Nat.cast_zero, sub_zero, abs_of_nonneg hj, abs_of_nonneg (by linarith)]; linarith
    linarith
  have h3 : ∑ j ∈ range N, Real.exp (-|(j : ℝ) - p| / 8) ≤ 9 + 9 := by
    have h4 : ∑ j ∈ range N, Real.exp (-|(j : ℝ) - p| / 8) ≤ ∑ j ∈ range (p + N), Real.exp (-|(j : ℝ) - p| / 8) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_add_left _ _)) fun _ _ _ => (Real.exp_pos _).le
    refine h4.trans ?_
    rw [sum_range_add]
    refine add_le_add ?_ ?_
    · rw [← sum_range_reflect]
      refine (sum_le_sum fun j hj => ?_).trans ((geom_sum (by norm_num : (0 : ℝ) < 1 / 8) p).trans (by norm_num))
      have hj' := mem_range.1 hj
      refine Real.exp_le_exp.2 ?_
      have : ((p - 1 - j : ℕ) : ℝ) = p - 1 - j := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, abs_sub_comm]
      have := le_abs_self ((p : ℝ) - (p - 1 - j))
      linarith
    · refine (sum_le_sum fun j _ => ?_).trans ((geom_sum (by norm_num : (0 : ℝ) < 1 / 8) N).trans (by norm_num))
      refine Real.exp_le_exp.2 ?_
      push_cast
      have := le_abs_self ((p : ℝ) + j - p)
      linarith
  have h5 : Real.exp (1 / 8) ≤ 2 := by
    refine (Real.exp_le_exp.2 (by norm_num : (1 : ℝ) / 8 ≤ 1 / 4)).trans ?_
    have h7 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h8 := Real.exp_one_lt_d9
    by_contra h9
    push Not at h9
    have : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 := pow_lt_pow_left₀ h9 (by norm_num) (by norm_num)
    rw [h7] at this; linarith
  calc _ ≤ ∑ j ∈ range N, Real.exp (1 / 8) * Real.exp (-|(j : ℝ) - p| / 8) := sum_le_sum fun j _ => h1 j
    _ = Real.exp (1 / 8) * ∑ j ∈ range N, Real.exp (-|(j : ℝ) - p| / 8) := (mul_sum _ _ _).symm
    _ ≤ 2 * (9 + 9) := mul_le_mul h5 h3 (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)
    _ = 36 := by norm_num

variable {a : Fin 5 → ℕ} {y : ℕ} {I K L : Fin 5} {D D' : Dat} {e : ℕ → SpinIndex a → ℂ} {P P' : ℕ → ℕ → ℝ}

/-- One band of `A` seen in one band of `B`. -/
lemma cross_one (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {X δ G E : ℝ} (hX : Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1)) (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hG : 1 ≤ G) (j k : ℕ)
    {r : EuclideanSpace ℂ (SpinIndex a)} (h1 : ‖op a I K (hat j) r‖ ≤ δ * E) (h2 : ‖op a K L (fun l => 1 + l) (op a I K (hat j) r)‖ ≤ δ * (G * Real.exp (2 * (X - j)))) :
    ‖op a K L (hat k) (op a I K (hat j) r)‖ ≤ δ * (40 * G * (√E + E) * Real.exp (-|(j : ℝ) - (X - k)| / 4)) + δ * (if X - k ≤ j ∧ (j : ℝ) - (X - k) < 2 * (X - j) then E else 0) := by
  have e1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have rt : ∀ t : ℝ, Real.exp t = Real.exp (t / 2) ^ 2 := fun t => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set u := op a I K (hat j) r with hu
  set T := ‖op a K L (hat k) u‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have t1 : T ≤ δ * E := by
    have := op_le_const hKL zero_le_one (f := hat k) (fun l _ => by rw [abs_of_nonneg (hat_nonneg k l)]; exact hat_le_one k l) u
    rw [one_mul] at this
    exact this.trans h1
  have hz : 0 ≤ δ * (40 * G * (√E + E) * Real.exp (-|(j : ℝ) - (X - k)| / 4)) := by have := Real.sqrt_nonneg E; positivity
  by_cases hmid : X - k ≤ j ∧ (j : ℝ) - (X - k) < 2 * (X - j)
  · rw [ite_eq_left hmid]; linarith
  rw [ite_eq_right hmid, mul_zero, add_zero]
  rcases le_total (X - k) j with h | h
  · -- the energy
    have hs : 2 * (X - j) ≤ (j : ℝ) - (X - k) := not_lt.1 fun h' => hmid ⟨h, h'⟩
    have t2 : T ≤ 3 * Real.exp (-k) * ‖op a K L (fun l => 1 + l) u‖ := by
      have h3 : ‖op a K L (hat k) u‖ ≤ ‖op a K L (fun l => 3 * Real.exp (-k) * (1 + l)) u‖ := op_le hKL (fun l hl => by
        rw [abs_of_nonneg (hat_nonneg k l), abs_of_nonneg (by positivity)]
        by_cases h0 : hat k l = 0
        · rw [h0]; positivity
        · refine (hat_le_one k l).trans ?_
          have h4 := (abs_lt.1 (hat_supp h0)).1
          have h5 : Real.exp (k - 1) ≤ 1 + l := (Real.le_log_iff_exp_le (by linarith)).1 (by linarith)
          have h6 : 1 = Real.exp 1 * Real.exp (-k) * Real.exp (k - 1) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
          calc 1 = Real.exp 1 * Real.exp (-k) * Real.exp (k - 1) := h6
            _ ≤ 3 * Real.exp (-k) * (1 + l) := by gcongr) u
      rw [← op_mul, op_const] at h3
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
      exact h3
    rw [abs_of_nonneg (by linarith)]
    have t3 : T ≤ 3 * δ * G * Real.exp (-(j - (X - k)) / 2) := by
      refine (t2.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
      have h3 : Real.exp (-k) * Real.exp (2 * (X - j)) ≤ Real.exp (-(j - (X - k)) / 2) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      calc _ = 3 * δ * G * (Real.exp (-k) * Real.exp (2 * (X - j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have t4 : T ^ 2 ≤ (δ * (2 * G * √E * Real.exp (-(j - (X - k)) / 4))) ^ 2 := by
      have h5 := mul_le_mul t1 t3 hT0 (by positivity)
      rw [rt (-((j : ℝ) - (X - k)) / 2), show -((j : ℝ) - (X - k)) / 2 / 2 = -(j - (X - k)) / 4 by ring] at h5
      have h6 := Real.sq_sqrt hE
      have h7 : (δ * (2 * G * √E * Real.exp (-(j - (X - k)) / 4))) ^ 2 = 4 * (G * G) * (δ ^ 2 * E * Real.exp (-(j - (X - k)) / 4) ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, h6]; ring
      rw [h7]
      have h8 : 0 ≤ δ ^ 2 * E * Real.exp (-(j - (X - k)) / 4) ^ 2 := by positivity
      have h9 : 3 * G ≤ 4 * (G * G) := by nlinarith
      have h10 := mul_le_mul_of_nonneg_right h9 h8
      nlinarith
    refine (le_of_sq_le_sq t4 (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hδ
    have h5 := Real.sqrt_nonneg E
    nlinarith [mul_nonneg (by linarith : 0 ≤ G) h5, mul_nonneg (by linarith : 0 ≤ G) hE]
  · -- the overlap
    rw [abs_of_nonpos (by linarith)]
    set f : ℝ → ℝ := fun l => if |Real.log (1 + l) - j| < 1 then 1 else 0 with hf
    have e2 : op a I K f u = u := by
      rw [hu, op_mul]
      congr 1
      funext l
      by_cases h0 : hat j l = 0
      · rw [h0, mul_zero]
      · rw [hf]; simp only [hat_supp h0, ite_true, one_mul]
    have h3 := step_low hIK hKL hIL (x := j + 1) (y := k + 1) (by positivity) (by positivity) hX (f := f) (g := hat k)
      (fun l => by rw [hf]; dsimp only; split_ifs <;> norm_num) (fun l => by rw [abs_of_nonneg (hat_nonneg k l)]; exact hat_le_one k l)
      (fun l hl h' => by
        have h2 : |Real.log (1 + l) - j| < 1 := by by_contra h3; exact h' (ite_eq_right h3)
        rw [← Real.log_le_iff_le_exp (by linarith)]; linarith [(abs_lt.1 h2).2])
      (fun l hl h' => by rw [← Real.log_le_iff_le_exp (by linarith)]; linarith [(abs_lt.1 (hat_supp h')).2]) u
    rw [e2] at h3
    have h4 : Real.exp ((j : ℝ) + 1 + (k + 1) - X) ≤ 9 * Real.exp (- -((j : ℝ) - (X - k)) / 4) := by
      have h5 : Real.exp ((j : ℝ) + 1 + (k + 1) - X) = Real.exp 1 * Real.exp 1 * Real.exp (j - (X - k)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h5]
      refine mul_le_mul (by nlinarith [Real.exp_pos 1]) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
    refine h3.trans ?_
    have h5 := mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4)) h1 (norm_nonneg _) (by positivity)
    refine h5.trans ?_
    rw [show 4 * (9 * Real.exp (- -((j : ℝ) - (X - k)) / 4)) * (δ * E) = δ * (36 * E * Real.exp (- -((j : ℝ) - (X - k)) / 4)) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hδ
    have h6 := Real.sqrt_nonneg E
    nlinarith [mul_nonneg (by linarith : 0 ≤ G - 1) hE, mul_nonneg (by linarith : 0 ≤ G) h6]

/-- **From the bands of `A` to the bands of `B`.** -/
theorem cross_bands {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Fin 5 → ℕ} {I K L : Fin 5}, I ≠ K → K ≠ L → I ≠ L → ∀ {n : ℕ} {C₀ X δ G : ℝ}, Size a I K L n C₀ X → 0 ≤ δ → 1 ≤ G → ∀ {r : EuclideanSpace ℂ (SpinIndex a)},
    (∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a I K (hat k) r‖ ≤ δ * ep θ X k) → (∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a K L (fun l => 1 + l) (op a I K (hat k) r)‖ ≤ δ * (G * Real.exp (2 * (X - k)))) →
      ∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a K L (hat k) r‖ ≤ C * G * δ * ep (θ / 6) X k := by
  obtain ⟨C₁, hC₁, g1⟩ := ep_sum (by positivity : 0 < θ / 8)
  obtain ⟨C₂, hC₂, g2⟩ := ep_sum (by positivity : 0 < θ / 2)
  refine ⟨40 * (9 * (Real.exp 1 * 36)) + Real.exp 1 * (C₁ + C₂), by positivity, fun {a I K L} hIK hKL hIL {n C₀ X δ G} hS hδ hG {r} hr hE k hk => ?_⟩
  obtain ⟨N, hN1, hN2⟩ := exists_top hS.pos
  have h2 := sum_hat hIK (a := a) (by linarith [hS.high] : Real.log (1 + ((a I : ℝ) + a K) / 2) + 1 < N) r
  have h3 : op a K L (hat k) r = ∑ j ∈ range N, op a K L (hat k) (op a I K (hat j) r) := by
    conv_lhs => rw [← h2]
    unfold op; rw [map_sum]
  rw [h3]
  have hG0 : 0 ≤ G := by linarith
  have h4 : ∀ j ∈ range N, ‖op a K L (hat k) (op a I K (hat j) r)‖ ≤ 40 * 9 * G * δ * ep (θ / 2) X k * Real.exp (-|(j : ℝ) - (X - k)| / 8) + δ * (Real.exp 1 * ep (θ / 6) X k * (ep (θ / 8) X j + ep (θ / 2) X j)) := fun j hj => by
    have hj' : (j : ℝ) ≤ X + 4 := by have : (j : ℝ) < N := by exact_mod_cast mem_range.1 hj
                                     linarith
    refine (cross_one hIK hKL hIL hS.low (ep_pos θ X j).le hδ hG j k (hr j hj') (hE j hj')).trans (add_le_add ?_ ?_)
    · have h5 := ep_sqrt θ X j
      have h6 := ep_half h0 (by linarith) hS.pos hj'
      have h7 : Real.exp 2 ≤ 8 := by
        have h8 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h8]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h9 := ep_pos (θ / 2) X j
      have h10 : √(ep θ X j) + ep θ X j ≤ 9 * ep (θ / 2) X j := by nlinarith
      have h11 := ep_move (X := X) (by positivity : 0 < θ / 2) (by linarith) (rfl : (j : ℝ) - (X - k) = j - (X - k))
      calc _ ≤ δ * (40 * G * (9 * ep (θ / 2) X j) * Real.exp (-|(j : ℝ) - (X - k)| / 4)) := by gcongr
        _ = 40 * 9 * G * δ * (ep (θ / 2) X j * Real.exp (-|(j : ℝ) - (X - k)| / 4)) := by ring
        _ ≤ 40 * 9 * G * δ * (ep (θ / 2) X k * Real.exp (-|(j : ℝ) - (X - k)| / 8)) := by gcongr
        _ = _ := by ring
    · refine mul_le_mul_of_nonneg_left ?_ hδ
      split_ifs with h
      · exact ep_mid h0 h1 hk hj' h.1 h.2
      · have p1 := ep_pos (θ / 6) X k; have p2 := ep_pos (θ / 8) X j; have p3 := ep_pos (θ / 2) X j
        positivity
  refine (norm_sum_le _ _).trans ((sum_le_sum h4).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib]
  have h5 := two_sided (X - k) N
  have h6 := ep_pos (θ / 6) X k
  have h7 := (g1 X N hS.pos (by linarith)).1
  have h8 := (g2 X N hS.pos (by linarith)).1
  have h9 : ep (θ / 2) X k ≤ Real.exp 1 * ep (θ / 6) X k := (ep_anti (by positivity) (by linarith) hS.pos hk).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h6.le)
  have h10 := ep_pos (θ / 2) X k
  have h11 : δ * (Real.exp 1 * ep (θ / 6) X k * (C₁ + C₂)) ≤ G * (δ * (Real.exp 1 * ep (θ / 6) X k * (C₁ + C₂))) := le_mul_of_one_le_left (by positivity) hG
  have h12 : δ * (Real.exp 1 * ep (θ / 6) X k * (∑ i ∈ range N, ep (θ / 8) X i + ∑ i ∈ range N, ep (θ / 2) X i)) ≤ δ * (Real.exp 1 * ep (θ / 6) X k * (C₁ + C₂)) := by gcongr
  have h13 : 40 * 9 * G * δ * ep (θ / 2) X k * ∑ j ∈ range N, Real.exp (-|(j : ℝ) - (X - k)| / 8) ≤ 40 * 9 * G * δ * (Real.exp 1 * ep (θ / 6) X k) * 36 := by gcongr
  linarith

/-- The energy of the rest. -/
lemma rest_energy {X C₀ C₃ δ t : ℝ} {c : ℂ} {v : EuclideanSpace ℂ (SpinIndex a)} (hC₀ : 0 ≤ C₀) (hC₃ : 0 ≤ C₃) (hS : Size a I K L D.n C₀ X) (hδ : 0 ≤ δ) (hc : ‖c‖ ≤ δ) (hE : Energy a I K L X δ v)
    (h3 : ∀ k : ℕ, Real.exp k ≤ Real.exp (C₀ + 4) * D.n → ‖op a K L (fun l => 1 + l) (op a I K (hat k) (SectorRow.vec D e (ew D t)))‖ ≤ C₃ * D.n * Real.exp (-k)) (k : ℕ) (hk : (k : ℝ) ≤ X + 4) :
    ‖op a K L (fun l => 1 + l) (op a I K (hat k) (v - c • SectorRow.vec D e (ew D t)))‖ ≤ δ * ((1 + C₃ * Real.exp C₀ * Real.exp 4) * Real.exp (2 * (X - k))) := by
  have hnpos : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have h6 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hnpos
  have h5 := abs_le.1 hS.near
  have hX1 : Real.exp X ≤ Real.exp C₀ * D.n := by
    calc Real.exp X ≤ Real.exp (C₀ + Real.log D.n) := Real.exp_le_exp.2 (by linarith [h5.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]
  have hX2 : (D.n : ℝ) ≤ Real.exp C₀ * Real.exp X := by
    rw [← Real.exp_add]
    calc (D.n : ℝ) = Real.exp (Real.log D.n) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [h5.1])
  have b3 := h3 k (by
    rw [Real.exp_add, mul_comm (Real.exp C₀), mul_assoc]
    refine (Real.exp_le_exp.2 hk).trans ?_
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hX1 (Real.exp_pos _).le)
  have b4 : op a K L (fun l => 1 + l) (op a I K (hat k) (v - c • SectorRow.vec D e (ew D t))) =
      op a K L (fun l => 1 + l) (op a I K (hat k) v) - c • op a K L (fun l => 1 + l) (op a I K (hat k) (SectorRow.vec D e (ew D t))) := by
    unfold op; rw [map_sub, map_sub, map_smul, map_smul]
  rw [b4]
  refine (norm_sub_le _ _).trans ((add_le_add (hE k hk) ((norm_smul_le _ _).trans (mul_le_mul hc b3 (norm_nonneg _) hδ))).trans ?_)
  have b5' : Real.exp (X - k) ≤ Real.exp 4 * Real.exp (2 * (X - k)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have b5 : C₃ * D.n * Real.exp (-k) ≤ C₃ * Real.exp C₀ * Real.exp 4 * Real.exp (2 * (X - k)) := by
    rw [mul_assoc (C₃ * Real.exp C₀)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b5' (by positivity))
    rw [sub_eq_add_neg X, Real.exp_add]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX2 hC₃) (Real.exp_pos (-(k : ℝ))).le
    linarith
  have := mul_le_mul_of_nonneg_left b5 hδ
  linarith

/-- **A vector near a wave in one pairing is near a wave in the other pairing.** -/
theorem near_cross {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (al be Δ C₀ A : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K L : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y I K K L D D' P P' e → I ≠ L → Par al be Δ D → n₀ ≤ D.n →
      ∀ X, Size a I K L D.n C₀ X → ∀ t, |t| ≤ A → ∀ (δ : ℝ) (c : ℂ) (v : EuclideanSpace ℂ (SpinIndex a)), 0 ≤ δ → Near a I K D e θ X δ t c v → Energy a I K L X δ v →
        ∃ c', (c = 0 → c' = 0) ∧ Near a K L D' (dualF D P e) (θ / 6) X (C * δ) (-t) c' v := by
  obtain ⟨C₃, hC₃, h3⟩ := wave_energy al be Δ hbe hΔ hA (Real.exp (C₀ + 4))
  obtain ⟨C₁, n₀, hC₁, h1⟩ := dual_wave al be Δ A hbe hΔ
  obtain ⟨C₆, hC₆, h6⟩ := cross_bands hθ hθ1
  set G : ℝ := 1 + C₃ * Real.exp C₀ * Real.exp 4 with hG
  have hG1 : 1 ≤ G := le_add_of_nonneg_right (by positivity)
  refine ⟨C₁ + C₆ * G + 1, n₀, by linarith [mul_nonneg hC₆ (by linarith : 0 ≤ G)], fun a y I K L D D' P P' e h hIL hD hn X hS t ht δ c v hδ hv hE => ?_⟩
  obtain ⟨χ, hχ, hw⟩ := h1 a y I K K L D D' P P' e h hD hn t ht
  refine ⟨c * χ, fun h0 => by rw [h0, zero_mul], ?_, fun k hk => ?_⟩
  · rw [norm_mul]
    have := mul_le_mul hv.1 hχ (norm_nonneg _) hδ
    have h2 : 0 ≤ (C₆ * G + 1) * δ := by positivity
    linarith
  · rw [mul_smul, ← hw]
    refine (h6 h.ne h.ne' hIL hS hδ hG1 hv.2 (rest_energy hC₀ hC₃ hS hδ hv.1 hE (h3 a y I K K L D D' P P' e h hD t ht)) k hk).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (ep_pos _ _ _).le
    have h2 : 0 ≤ (C₁ + 1) * δ := by positivity
    linarith

end PairingMeasurements.State
