/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the ratios of the weights `ν_s`, one quadratic
factor after the other, and the induction on the steps of the transfer for a weight `ν` whose own ratios
satisfy `EndsBase`.
-/
import LowerDegrees.Profile
import LowerDegrees.EndsStage
import LowerDegrees.EndsNear
import SharpSlope.ExtLink

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

variable {ν : ℤ → ℚ} {a b m : ℕ}

theorem evenW_restWeightV (hν : EvenW (nodes a) ν) (hab : a ≤ b) (m k : ℕ) :
    EvenW (nodes a) (restWeightV ν b m k) := by
  refine ⟨hν.neg_mem, fun y hy => ?_, fun y hy => ?_⟩
  · unfold restWeightV
    rw [hν.even y hy]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  · unfold restWeightV
    refine mul_pos (hν.pos y hy) (prod_pos fun j hj => ?_)
    rw [mem_Ioc] at hj
    exact quad_pos hab (by omega) hy

theorem restWeightV_pred {k : ℕ} (hk : k < m) (y : ℤ) : restWeightV ν b m k y =
    (((b : ℚ) + 2 * (k + 1 : ℕ)) ^ 2 - (y : ℚ) ^ 2) * restWeightV ν b m (k + 1) y := by
  unfold restWeightV
  rw [← Finset.insert_Ioc_add_one_left_eq_Ioc hk, prod_insert (by simp)]
  push_cast; ring

theorem restWeightV_self (y : ℤ) : restWeightV ν b m m y = ν y := by simp [restWeightV]

theorem quadStep_restV (hν : EvenW (nodes a) ν) (hab : a < b) {k : ℕ} (hk : k < m) :
    QuadStep (nodes a) (restWeightV ν b m (k + 1)) (restWeightV ν b m k) (b + 2 * (k + 1 : ℕ)) := by
  have h : (a : ℚ) < b := by exact_mod_cast hab
  have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hk0 : (0 : ℚ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
  exact ⟨evenW_restWeightV hν hab.le m _, evenW_restWeightV hν hab.le m _, by linarith,
    lt_of_mem_nodes (by linarith), fun y _ => restWeightV_pred hk y⟩

/-- The ratio of the weight `ν ∏_{l < j ≤ m}` at the argument `b + 2k`. -/
noncomputable def endsB (ν : ℤ → ℚ) (b m a l k j : ℕ) : ℝ :=
  ((rat (nodes a) (restWeightV ν b m l) (b + 2 * k) j / (b + 2 * k) : ℚ) : ℝ)

noncomputable def endsV (ν : ℤ → ℚ) (b m a l j : ℕ) : ℝ :=
  ((normOP (nodes a) (restWeightV ν b m l) (j + 1) / normOP (nodes a) (restWeightV ν b m l) j : ℚ) : ℝ)

theorem betaV_eq (ν : ℤ → ℚ) (b m a k j : ℕ) : betaV ν b m a k j = endsB ν b m a k k j := by
  unfold betaV endsB; rw [ratioOP_eq]; push_cast; rfl

theorem ends_ratio (hν : EvenW (nodes a) ν) (hab : a < b) (l k : ℕ) :
    EndsRatio ((b : ℝ) + 2 * k) (endsV ν b m a l) (endsB ν b m a l k) := by
  have h : (a : ℚ) < b := by exact_mod_cast hab
  have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hW := evenW_restWeightV hν hab.le m l
  have q : QuadStep (nodes a) (restWeightV ν b m l)
      (fun y => (((b : ℚ) + 2 * k) ^ 2 - (y : ℚ) ^ 2) * restWeightV ν b m l y) (b + 2 * k) := by
    have hl : ∀ y ∈ nodes a, (y : ℚ) < b + 2 * k := lt_of_mem_nodes (by linarith)
    refine ⟨hW, ⟨hW.neg_mem, fun y hy => ?_, fun y hy => mul_pos ?_ (hW.pos y hy)⟩, by linarith, hl, fun y _ => rfl⟩
    · rw [hW.even y hy]; push_cast; ring
    · have h1 := hl y hy
      have h2 := hl (-y) (hW.neg_mem y hy)
      push_cast at h2; nlinarith
  have s0 := q.spos
  refine ⟨?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · unfold endsB; rw [rat_zero, div_self s0.ne']; simp
  · unfold endsB; exact_mod_cast div_pos (q.rat_pos j) s0
  · unfold endsB; exact_mod_cast (div_le_one s0).2 (q.rat_le j)
  · unfold endsV endsB
    rw [q.link j]
    have : ((b : ℝ) + 2 * k) ≠ 0 := by exact_mod_cast s0.ne'
    push_cast; field_simp

theorem endsB_last (hν : EvenW (nodes a) ν) (hab : a < b) (l k : ℕ) : endsB ν b m a l k (a + 1) = 1 := by
  have h := ends_ratio (m := m) hν hab l k
  have e := h.link a
  have z : endsV ν b m a l a = 0 := by
    unfold endsV
    rw [(evenW_restWeightV hν hab.le m l).norm_zero (by rw [card_nodes])]; simp
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have p := h.pos a
  rw [z, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd e (by positivity)
  · linarith

theorem ends_link_new (hν : EvenW (nodes a) ν) (hab : a < b) {k : ℕ} (hk : k < m) : ∀ j < a,
    endsV ν b m a k j * endsB ν b m a (k + 1) (k + 1) j =
      endsV ν b m a (k + 1) j * endsB ν b m a (k + 1) (k + 1) (j + 2) := by
  intro j hj
  have q := quadStep_restV hν hab hk
  have p0 := (q.rat_pos j).ne'
  have p1 := (q.rat_pos (j + 1)).ne'
  have n0 := (q.old.norm_pos (i := j) (by rw [card_nodes]; omega)).ne'
  have s0 := q.spos.ne'
  unfold endsV endsB
  rw [q.norm (j := j + 1) (by rw [card_nodes]; omega), q.norm (j := j) (by rw [card_nodes]; omega)]
  norm_cast
  push_cast at *
  field_simp

/-- What is needed of the weight `ν` itself. `q k` is the quotient `(1 - β)/β` at `s = B + k`. -/
structure EndsBase (ν : ℤ → ℚ) (a b m : ℕ) (ρ : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (Λ R K c : ℝ) : Prop where
  even : EvenW (nodes a) ν
  hab : a + 2 ≤ b
  scale : EndsScale a ρ Λ R
  root : ∀ j ≤ a + 1, 1 / (b : ℝ) ≤ (R * ρ j) ^ 2
  state : ∀ k, 1 ≤ k → k ≤ m → EndsState a ρ (q k) 0 K (endsB ν b m a m k)
  rate : ∀ k, 1 ≤ k → k ≤ m → ∀ j < a, 0 ≤ q k (j + 1) ∧
    q k (j + 1) * (max 1 (ρ (j + 1) / ρ j) * max 1 (ρ j / ρ (j + 1))) ^ (2 * m) ≤ Real.exp (-(2 * (c * ρ (j + 1))))

theorem ends_exp_le {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) : Real.exp (-x) ≤ 1 - x / (1 + X) := by
  have h := Real.add_one_le_exp x
  have : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine this.trans ?_
  have e : 1 / (1 + x) = 1 - x / (1 + x) := by field_simp; ring
  rw [e]
  have : x / (1 + X) ≤ x / (1 + x) := div_le_div_of_nonneg_left hx (by linarith) (by linarith)
  linarith

/-- **The ratios after `i` factors.** -/
theorem ends_stages (m : ℕ) {Λ R K c : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 ≤ R) (hK : 1 ≤ K) (hc : 0 < c) (i : ℕ) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ (ν : ℤ → ℚ) (a b : ℕ) (ρ : ℕ → ℝ) (q : ℕ → ℕ → ℝ), EndsBase ν a b m ρ q Λ R K c →
      i < m → ∀ k, 1 ≤ k → k ≤ m - i → EndsState a ρ (q k) i K' (endsB ν b m a (m - i) k) := by
  induction i with
  | zero => exact ⟨K, hK, fun ν a b ρ q h _ k k1 k2 => h.state k k1 k2⟩
  | succ i ih =>
    obtain ⟨K₁, h1, H⟩ := ih
    have c' : 0 < 2 * c / (1 + 2 * c * R) := by positivity
    obtain ⟨K₂, h2, H2⟩ := ends_stage i hΛ hR h1 c'
    refine ⟨K₂, h2, fun ν a b ρ q h hi k k1 k2 => ?_⟩
    have hab : a < b := by have := h.hab; omega
    obtain ⟨l, hl⟩ : ∃ l, l = m - (i + 1) := ⟨_, rfl⟩
    have hl' : m - i = l + 1 := by omega
    have S := H ν a b ρ q h (by omega)
    rw [hl'] at S
    rw [← hl] at k2 ⊢
    have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have kl : (k : ℝ) < (l + 1 : ℕ) := by exact_mod_cast (by omega : k < l + 1)
    refine H2 a ρ (q k) (q (l + 1)) _ _ _ _ _ _ _ h.scale (by positivity) (by linarith : (b : ℝ) + 2 * k < b + 2 * (l + 1 : ℕ))
      (ends_ratio h.even hab (l + 1) k) (ends_ratio h.even hab (l + 1) (l + 1)) (ends_ratio h.even hab l k)
      (ends_link_new h.even hab (by omega)) (endsB_last h.even hab l k) (S k k1 (by omega))
      (S (l + 1) (by omega) le_rfl) fun j hj => ?_
    obtain ⟨r0, r1⟩ := h.rate k k1 (by omega) j hj
    have p0 := h.scale.pos j (by omega)
    have p1 := h.scale.pos (j + 1) (by omega)
    have pR := h.scale.le (j + 1) (by omega)
    refine ⟨r0, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x = ρ (j + 1) / ρ j := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = max 1 (ρ (j + 1) / ρ j) * max 1 (ρ j / ρ (j + 1)) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have X1 : 1 ≤ X := by rw [hX]; exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have xX : x ≤ X := by
      rw [hx, hX]
      exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _))
    rw [← hx]
    rw [← hX] at r1
    calc q k (j + 1) * x ^ (2 * i + 1) ≤ q k (j + 1) * X ^ (2 * m) := by
          refine mul_le_mul_of_nonneg_left ?_ r0
          exact (pow_le_pow_left₀ x0 xX _).trans (pow_le_pow_right₀ X1 (by omega))
      _ ≤ _ := r1
      _ ≤ 1 - 2 * (c * ρ (j + 1)) / (1 + 2 * c * R) := by
          refine ends_exp_le (by positivity) ?_
          have := mul_le_mul_of_nonneg_left pR (by positivity : 0 ≤ 2 * c)
          linarith
      _ = _ := by ring

/-- The bounds of `EndsStep` at the step `k + 1`. -/
theorem ends_isStep (m k : ℕ) {Λ R K c : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 ≤ R) (hK : 1 ≤ K) (hc : 0 < c) (hk : k < m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ν : ℤ → ℚ) (a b : ℕ) (ρ : ℕ → ℝ) (q : ℕ → ℕ → ℝ), EndsBase ν a b m ρ q Λ R K c → ∀ r ≤ a,
      ∃ (σ : ℝ) (Q Φ : ℕ → ℝ), EndsStep m k (m - (k + 1)) r C c σ (fun i => ρ (r - i)) (stepA b (k + 1))
        (fun i => betaV ν b m a (k + 1) (r + 1 - i)) Q Φ ∧
        EndsClose r C Λ (fun i => ρ (r - i)) (fun i => betaV ν b m a (k + 1) (r + 1 - i)) := by
  obtain ⟨K', h1, H⟩ := ends_stages m hΛ hR hK hc (m - (k + 1))
  obtain ⟨C, hC⟩ : ∃ C, C = K' * (1 + Λ * R) + R := ⟨_, rfl⟩
  have ΛR : 0 ≤ Λ * R := by positivity
  have CK : K' ≤ C := by rw [hC]; nlinarith
  have CR : R ≤ C := by rw [hC]; have : 0 ≤ K' * (1 + Λ * R) := by positivity
                        linarith
  have CK' : K' * (1 + Λ * R) ≤ C := by rw [hC]; linarith
  have C1 : 1 ≤ C := h1.trans CK
  refine ⟨C, C1, fun ν a b ρ q h r hr => ?_⟩
  have hab : a < b := by have := h.hab; omega
  have hb1 : 1 ≤ b := by omega
  have b0 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have S := H ν a b ρ q h (by omega) (k + 1) (by omega) (by omega)
  rw [show m - (m - (k + 1)) = k + 1 by omega] at S
  have Rt := ends_ratio (m := m) h.even hab (k + 1) (k + 1)
  have eB : betaV ν b m a (k + 1) = endsB ν b m a (k + 1) (k + 1) := funext fun j => betaV_eq ν b m a (k + 1) j
  rw [eB]
  obtain ⟨Ω, hΩ, hq⟩ := S.quot
  have Aeq : ∀ i ≤ r + 1, stepA b (k + 1) i - ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) =
      i * ((i + (2 * k + 1)) / (2 * i + (2 * k + 1))) / (b + 2 * (k + 1)) := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [stepA_closed hb1 k (by omega), show (2 : ℝ) * k + 2 * i + 1 = 2 * i + (2 * k + 1) by ring]
    field_simp; ring
  have A0 : ∀ i : ℕ, 0 ≤ ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) ∧
      ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) ≤ 1 := fun i => by
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  refine ⟨1 / b, fun i => q (k + 1) (r - i), fun i => Ω (r - i), ?_, ?_⟩
  · constructor
    · exact C1
    · omega
    · exact fun i _ => h.scale.pos _ (by omega)
    · exact fun i _ => (h.scale.le _ (by omega)).trans CR
    · intro i hi
      have := Aeq i hi
      have a0 := A0 i
      have : 0 ≤ i * (((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1))) / (b + 2 * (k + 1)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg i) a0.1) (by positivity)
      exact ⟨by linarith, (stepA_bounds hb1 k i).2⟩
    · intro i hi
      have := Aeq i hi
      have a0 := A0 i
      have : i * (((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1))) / (b + 2 * (k + 1)) ≤ i * (1 / (b : ℝ)) := by
        rw [mul_one_div]
        refine div_le_div₀ (Nat.cast_nonneg i) (mul_le_of_le_one_right (Nat.cast_nonneg i) a0.2) (by linarith) (by linarith)
      linarith
    · positivity
    · rw [div_le_one (by linarith)]; exact b0
    · intro i _
      have p := h.scale.pos (r - i) (by omega)
      refine (h.root (r - i) (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_right CR p.le
    · intro i _
      exact ⟨(one_div_le_one_div_of_le (by linarith) CK).trans (S.floor _ (by omega)), Rt.le_one _⟩
    · intro i hi
      rw [show r + 1 - (i + 1) = r - i by omega]
      exact (S.near _ (by omega)).trans (mul_le_mul_of_nonneg_right CK (h.scale.pos _ (by omega)).le)
    · rw [Nat.sub_self]; exact Rt.zero
    · intro i hi
      have := hq (r - i - 1) (by omega)
      rw [show r - i - 1 + 1 = r - i by omega] at this
      rw [show r + 1 - (i + 1) = r - i by omega, show r - (i + 1) = r - i - 1 by omega]
      exact this
    · intro i hi
      obtain ⟨o1, o2⟩ := hΩ (r - i) (by omega)
      have p := h.scale.pos (r - i) (by omega)
      constructor
      · refine le_trans ?_ o1
        rw [div_pow, ← pow_mul, mul_comm (m - (k + 1)) 2]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (CK.trans (le_self_pow₀ C1 two_ne_zero))
      · refine o2.trans ?_
        rw [mul_pow, ← pow_mul, mul_comm (m - (k + 1)) 2]
        exact mul_le_mul_of_nonneg_right (CK.trans (le_self_pow₀ C1 two_ne_zero)) (by positivity)
    · intro i hi
      obtain ⟨r0, r1⟩ := h.rate (k + 1) (by omega) (by omega) (r - i - 1) (by omega)
      rw [show r - i - 1 + 1 = r - i by omega] at r0 r1
      rw [show r - (i + 1) = r - i - 1 by omega]
      refine ⟨r0, ?_⟩
      have X1 : 0 < max 1 (ρ (r - i) / ρ (r - i - 1)) * max 1 (ρ (r - i - 1) / ρ (r - i)) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm m 2, sq, ← Real.exp_add]
      refine r1.trans (le_of_eq ?_)
      congr 1; ring
  · constructor
    · exact hΛ
    · rw [Nat.sub_zero, Nat.sub_zero]
      have p := h.scale.pos r (by omega)
      have a1 := (h.scale.adj hr).1
      refine (S.near (r + 1) (by omega)).trans ?_
      calc _ ≤ K' * ((1 + Λ * R) * ρ r) := by gcongr
        _ = K' * (1 + Λ * R) * ρ r := by ring
        _ ≤ _ := by gcongr
    · have : ∀ i ≤ r, 1 / ρ r ≤ 1 / ρ (r - i) + Λ * i := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih =>
          intro hi
          have i1 := ih (by omega)
          have l := (abs_le.1 (h.scale.lip (r - (i + 1)) (by omega))).2
          rw [show r - (i + 1) + 1 = r - i by omega] at l
          push_cast; linarith
      exact this

/-- **The transfer** for a weight with `EndsBase`. -/
theorem ends_transfer (m : ℕ) {Λ R K c : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 ≤ R) (hK : 1 ≤ K) (hc : 0 < c) :
    ∀ k ≤ m, ∃ M ε : ℝ, 0 ≤ M ∧ 0 < ε ∧ ε ≤ c ∧ ∀ (ν : ℤ → ℚ) (a b : ℕ) (ρ : ℕ → ℝ) (q : ℕ → ℕ → ℝ),
      EndsBase ν a b m ρ q Λ R K c → ∀ r ≤ a,
        (∀ i ≤ r, |transferV ν b m a r k i| ≤
          M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH (fun i => ρ (r - i)) (m - k) ε i) ∧
        ∀ i ≤ r, |transferV ν b m a r k i - firstO k i| ≤ M * firstP i * ρ r := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, c, zero_le_one, hc, le_rfl, fun ν a b ρ q h r hr => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · have p := firstP_pos i
      have H := endsH_pos (fun i => ρ (r - i)) (m - 0) c i
      simp only [transferV]
      split_ifs with h0
      · subst h0
        simp [firstP, endsH, endsDn, endsUp, endsSum]
      · rw [abs_zero]; positivity
    · have p := firstP_pos i
      have p1 := h.scale.pos r (by omega)
      simp only [transferV, firstO, sub_self, abs_zero]; positivity
  | succ k ih =>
    intro hk
    obtain ⟨M, ε, hM, hε, hεc, H⟩ := ih (by omega)
    obtain ⟨C, C1, HS⟩ := ends_isStep m k hΛ hR hK hc (by omega)
    obtain ⟨M', hM', HN⟩ := ends_step m k (m - (k + 1)) C1 hΛ hM hε hεc
    refine ⟨M', ε / 2, hM', by linarith, by linarith, fun ν a b ρ q h r hr => ?_⟩
    obtain ⟨o1, o2⟩ := H ν a b ρ q h r hr
    obtain ⟨σ, Q, Φ, s1, s2⟩ := HS ν a b ρ q h r hr
    rw [show m - k = m - (k + 1) + 1 by omega] at o1
    have N := HN r σ _ _ _ Q Φ (transferV ν b m a r k) s1 s2 o1 (by simpa using o2) (fun h0 i hi => by
      subst h0; simp only [transferV]; exact ite_eq_right (by omega))
    have e : ∀ i ≤ r, transferV ν b m a r (k + 1) i =
        fstOut (stepA b (k + 1)) (fun i => betaV ν b m a (k + 1) (r + 1 - i)) r (transferV ν b m a r k) i :=
      fun i hi => by simp only [transferV]; rw [ite_eq_left hi]; rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [e i hi]; exact N.1 i hi
    · rw [e i hi]; simpa using N.2 i hi

end LowerDegrees
