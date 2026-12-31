/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: the correction of the first layer under the
hypotheses (5)-(8), coefficient by coefficient: (4.3)-(4.5) and (4.9).
-/
import LowerDegrees.Profile
import LowerDegrees.SimPhi

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

/-- The array `C_h a_{h,l}` of (4.2), `n = h - l + 1`, with the cutoff `g`. -/
noncomputable def simA (m : ℕ) (g : ℝ) (n l : ℕ) : ℝ := simX g n * simE (simPhi m) n l

/-- The change (4.3) of the coefficient at the horizontal index `i` and the layer `l`. -/
noncomputable def simCorr (ν : ℤ → ℚ) (b m a : ℕ) (g : ℝ) (r i l : ℕ) : ℝ :=
  simP b m i * simA m g i l - linkV ν b m a (r - i - 2 * l) * simA m g (i + 1) l +
    if 1 ≤ l then simP b m (i + 1) * simA m g (i + 2) (l - 1) -
      linkV ν b m a (r - i - 2 * l + 1) * simA m g (i + 1) (l - 1) else 0

theorem simPhi_one (m : ℕ) : (simPhi m).eval 1 = 0 := by simp [simPhi]

theorem simE_ge (m : ℕ) {n l : ℕ} (h : n ≤ l) : simE (simPhi m) n l = 0 := by
  rcases h.eq_or_lt with rfl | h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact simE_zero _ _
    · rw [simE, ite_eq_left le_rfl, div_self (by positivity), simPhi_one, mul_zero]
  · exact simE_of_lt _ h

theorem simA_ge (m : ℕ) (g : ℝ) {n l : ℕ} (h : n ≤ l) : simA m g n l = 0 := by
  rw [simA, simE_ge m h, mul_zero]

theorem simA_cut (m : ℕ) {g : ℝ} {n : ℕ} (l : ℕ) (h : 1 ≤ g * (n : ℝ) ^ 2) : simA m g n l = 0 := by
  rw [simA, simX_zero h, zero_mul]

section
variable {ν : ℤ → ℚ} {b m a : ℕ} {N : ℕ → ℝ} {K c ε : ℝ}

theorem Profile.simN_pos (h : Profile ν b m a N K c ε) (hK : 0 < K) {r : ℕ} (hr : r ≤ a) : 0 < N r := by
  have := h.one_le r hr
  by_contra h0
  nlinarith [mul_nonneg hK.le (by linarith : 0 ≤ -N r)]

/-- The constant of a profile is positive. -/
theorem Profile.simK_pos (h : Profile ν b m a N K c ε) (hb : 1 ≤ b) : 0 < K := by
  have h1 := h.one_le 0 (Nat.zero_le _)
  have h2 := h.sq_le 0 (Nat.zero_le _)
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  by_contra h0
  rcases (not_lt.1 h0).eq_or_lt with h3 | h3
  · rw [h3] at h1; linarith
  · nlinarith [sq_nonneg (N 0)]

/-- The hypotheses on the size `δ` of the cutoff. -/
structure SimDelta (K c δ : ℝ) : Prop where
  K0 : 0 < K
  pos : 0 < δ
  le_c : 4 * δ ≤ c
  le_K : 8 * K * δ ≤ 1

variable {δ : ℝ}

/-- `g = 1/(δ N)²`. -/
noncomputable def simCutG (δ : ℝ) (N : ℕ → ℝ) (r : ℕ) : ℝ := 1 / (δ * N r) ^ 2

theorem simCutG_lt (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) {r n : ℕ} (hr : r ≤ a)
    (hg : ¬ 1 ≤ simCutG δ N r * (n : ℝ) ^ 2) : (n : ℝ) < δ * N r := by
  have p : 0 < δ * N r := mul_pos hδ.pos (h.simN_pos hδ.K0 hr)
  rw [simCutG, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul, not_le] at hg
  exact lt_of_pow_lt_pow_left₀ 2 p.le hg

/-- The vertical links that occur with a nonzero entry. -/
theorem simQ_near (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) {r n t : ℕ} (hr : r ≤ a)
    (hn : 1 ≤ n) (ht : t ≤ 4 * n) :
    (t < r ∨ 1 ≤ simCutG δ N r * (n : ℝ) ^ 2) ∧
      |simX (simCutG δ N r) n * (linkV ν b m a (r - t) - 1)| ≤ K * δ ^ 2 * simCutG δ N r := by
  have Np := h.simN_pos hδ.K0 hr
  have hK := hδ.K0
  have hd := hδ.pos
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  by_cases hg : 1 ≤ simCutG δ N r * (n : ℝ) ^ 2
  · refine ⟨Or.inr hg, ?_⟩
    rw [simX_zero hg, zero_mul, abs_zero]; positivity
  · have hlt := simCutG_lt hδ h hr hg
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have t4 : (t : ℝ) ≤ 4 * n := by exact_mod_cast ht
    have h1 : 8 * (n : ℝ) < r + 1 := by
      have a1 := mul_le_mul_of_nonneg_left (h.le_succ r hr) hd.le
      have a2 : 8 * (δ * (K * (r + 1))) ≤ r + 1 := by
        have := mul_le_mul_of_nonneg_right hδ.le_K (by positivity : (0 : ℝ) ≤ r + 1)
        linarith
      linarith
    have h2 : 8 * n < r + 1 := by exact_mod_cast h1
    have h3 : t < r := by omega
    refine ⟨Or.inl h3, ?_⟩
    have h4 := h.links r hr (r - t) (by omega) (by omega) (by
      rw [Nat.cast_sub h3.le, sub_sub_cancel_left, abs_neg, Nat.abs_cast]
      have := mul_le_mul_of_nonneg_right hδ.le_c Np.le
      linarith)
    rw [abs_mul, abs_of_nonneg (simX_nonneg _ _), abs_sub_comm]
    have e : K * δ ^ 2 * simCutG δ N r = K / N r ^ 2 := by unfold simCutG; field_simp
    rw [e]
    exact (mul_le_of_le_one_left (abs_nonneg _) (simX_le g0 n)).trans h4

/-- `1/R² ≲ 1/N⁴`: the horizontal scale is larger. -/
theorem sim_b_bound (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) (hb : 1 ≤ b) {r : ℕ} (hr : r ≤ a)
    {x : ℝ} (hx : simCutG δ N r * x ^ 2 ≤ 4) : (x / b) ^ 2 ≤ 4 * δ ^ 4 * K ^ 2 * simCutG δ N r := by
  have Np := h.simN_pos hδ.K0 hr
  have hd := hδ.pos
  have b1 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := h.sq_le r hr
  have h2 : x ^ 2 ≤ 4 * (δ * N r) ^ 2 := by
    rwa [simCutG, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hx
  have h3 : N r ^ 4 ≤ K ^ 2 * (b : ℝ) ^ 2 := by
    calc N r ^ 4 = (N r ^ 2) ^ 2 := by ring
      _ ≤ (K * b) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  rw [simCutG, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc x ^ 2 * (δ * N r) ^ 2 ≤ 4 * (δ * N r) ^ 2 * (δ * N r) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 4 * δ ^ 4 * N r ^ 4 := by ring
    _ ≤ 4 * δ ^ 4 * (K ^ 2 * (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The horizontal links that occur with a nonzero entry: `n' = i` is the row of the entry. -/
theorem simP_cut (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b →
    ∀ r ≤ a, ∀ n, 1 ≤ n → n ≤ a + 1 →
    |simX (simCutG δ N r) (n - 1) * (simP b m (n - 1) -
      (1 - ((m : ℝ) ^ 2 - 1 / 4) / 2 * (1 / (n : ℝ)) ^ 2))| ≤ C * ((1 / (n : ℝ)) ^ 3 + simCutG δ N r) ∧
    |simX (simCutG δ N r) (n + 1) * (simP b m n -
      (1 - ((m : ℝ) ^ 2 - 1 / 4) / 2 * (1 / (n : ℝ)) ^ 2))| ≤ C * ((1 / (n : ℝ)) ^ 3 + simCutG δ N r) := by
  obtain ⟨T, hT, hp⟩ := simP_near hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨T + T * (4 * δ ^ 4 * K ^ 2) + (2 + (m : ℝ) ^ 2), by positivity,
    fun {ν b a N} hδ h hab r hr n hn hna => ?_⟩
  have hb : 1 ≤ b := by omega
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  set g := simCutG δ N r
  have v3 : 0 ≤ (1 / (n : ℝ)) ^ 3 := by positivity
  have main : ∀ i k : ℕ, 1 ≤ i → i ≤ b → (n = i + 1 ∨ n = i) → (¬ 1 ≤ g * (k : ℝ) ^ 2 → g * (n : ℝ) ^ 2 ≤ 4) →
      |simX g k * (simP b m i - (1 - ((m : ℝ) ^ 2 - 1 / 4) / 2 * (1 / (n : ℝ)) ^ 2))| ≤
        (T + T * (4 * δ ^ 4 * K ^ 2) + (2 + (m : ℝ) ^ 2)) * ((1 / (n : ℝ)) ^ 3 + g) := by
    intro i k hi hib hin hk
    by_cases hg : 1 ≤ g * (k : ℝ) ^ 2
    · rw [simX_zero hg, zero_mul, abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg (simX_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (simX_le g0 k)).trans ((hp b n i hb hi hib hin).trans ?_)
      have h1 := mul_le_mul_of_nonneg_left (sim_b_bound hδ h hb hr (hk hg)) hT
      have h2 : 0 ≤ T * (4 * δ ^ 4 * K ^ 2) * (1 / (n : ℝ)) ^ 3 + T * g +
        (2 + (m : ℝ) ^ 2) * ((1 / (n : ℝ)) ^ 3 + g) := by positivity
      linarith
  constructor
  · rcases hn.eq_or_lt with rfl | hn2
    · have h0 : |simP b m 0| ≤ 1 := by
        rw [simP, abs_of_nonneg (by positivity), div_le_one (by positivity)]
        have : normOP (nodes b) (rayW b m) 0 / normOP (nodes b) (rayW b m) (0 - 1) = 1 :=
          div_self ((evenW_rayW b m).norm_pos (by rw [card_nodes]; omega)).ne'
        rw [this, Rat.cast_one, Real.sqrt_one]
        have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        linarith
      rw [Nat.sub_self, abs_mul, abs_of_nonneg (simX_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (simX_le g0 0)).trans ?_
      simp only [Nat.cast_one, div_one, one_pow, mul_one]
      have a1 : |simP b m 0 - (1 - ((m : ℝ) ^ 2 - 1 / 4) / 2)| ≤ 2 + (m : ℝ) ^ 2 := by
        rw [abs_le] at h0 ⊢; constructor <;> nlinarith
      have a2 : 0 ≤ (T + T * (4 * δ ^ 4 * K ^ 2)) * (1 + g) + (2 + (m : ℝ) ^ 2) * g := by positivity
      linarith
    · refine main (n - 1) (n - 1) (by omega) (by omega) (Or.inl (by omega)) fun hk => ?_
      have h2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      have h3 : (n : ℝ) ^ 2 ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have := mul_le_mul_of_nonneg_left h3 g0
      linarith [not_le.1 hk]
  · refine main n (n + 1) hn (by omega) (Or.inr rfl) fun hk => ?_
    have h3 : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
    have := mul_le_mul_of_nonneg_left h3 g0
    linarith [not_le.1 hk]

/-- The leading part of the coefficient, `n^{-3/2} ψ_n(l)`, `l < n`. -/
noncomputable def simLead (m n l : ℕ) : ℝ :=
  if l < n then 1 / √(n : ℝ) * (1 / n) * simPsi m n l else 0

/-- The limit of the leading coefficient. -/
theorem simLead_near {S κ : ℝ} (hS : 0 ≤ S) {n l : ℕ}
    (hs : ∀ l : ℕ, 1 ≤ n → l < n → |simPsi m n l - 1 / n * (simF m).eval ((l : ℝ) / n)| ≤ S * (1 / n) ^ 2)
    (hκ : κ = ((m : ℝ) ^ 2 - 1 / 4) / 2) (n1 : 1 ≤ n) :
    |1 / √(n : ℝ) * (1 / n) ^ 2 * simGE (simPhi m) n l - 2 * κ * (1 / n) ^ 2 * simE (simPhi m) n l -
      simLead m n l| ≤ S * (1 / √(n : ℝ) * (1 / n) ^ 3) := by
  rcases lt_or_ge l n with hlt | hge
  · have e : 1 / √(n : ℝ) * (1 / n) ^ 2 * simGE (simPhi m) n l -
        2 * κ * (1 / n) ^ 2 * simE (simPhi m) n l - simLead m n l =
        -(1 / √(n : ℝ) * (1 / n) * (simPsi m n l - 1 / n * (simF m).eval ((l : ℝ) / n))) := by
      rw [simGE, ite_eq_left hlt.le, simE, ite_eq_left hlt.le, simLead, ite_eq_left hlt, simF, eval_sub,
        eval_mul, eval_C, hκ]
      ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √(n : ℝ) * (1 / n))]
    refine (mul_le_mul_of_nonneg_left (hs l n1 hlt) (by positivity)).trans (le_of_eq ?_)
    ring
  · have hG : simGE (simPhi m) n l = 0 := by
      unfold simGE
      split_ifs with hh
      · obtain rfl : l = n := le_antisymm hh hge
        rw [div_self (by positivity)]
        have := simF_one m
        rw [simF, eval_sub, eval_mul, simPhi_one, mul_zero, sub_zero] at this
        exact this
      · rfl
    rw [hG, simE_ge m hge, simLead, ite_eq_right (by omega)]
    simp only [mul_zero, sub_zero, abs_zero]; positivity

set_option maxHeartbeats 800000 in
/-- The coefficient in the layers `l ≥ 1`. -/
theorem simCorr_pos (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b →
    ∀ r ≤ a, ∀ i l : ℕ, 1 ≤ l → i + 2 * l ≤ r →
    |simCorr ν b m a (simCutG δ N r) r i l - simLead m (i + 1) l| ≤
      C * (1 / √((i + 1 : ℕ) : ℝ) * ((1 / ((i + 1 : ℕ) : ℝ)) ^ 3 + simCutG δ N r)) := by
  obtain ⟨E, hE⟩ := simLocal_exists (φ := simPhi m) rfl
  obtain ⟨P, hP, hp⟩ := simP_cut (c := c) (ε := ε) hm hK hd
  obtain ⟨S, hS, hs⟩ := simPsi_kernel hm
  have S0 := hS.pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have E0 := hE.nonneg
  set κ : ℝ := ((m : ℝ) ^ 2 - 1 / 4) / 2 with hκ
  have κ0 : 0 ≤ κ := by rw [hκ]; nlinarith
  set T : ℝ := E + P + K * δ ^ 2 + 100
  have T0 : 0 ≤ T := by positivity
  refine ⟨(8 * T ^ 2 + T + 4 * κ * T ^ 2 + 2 * κ * T) + S, by positivity,
    fun {ν b a N} hδ h hab r hr i l hl hir => ?_⟩
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  obtain ⟨n, hn⟩ : ∃ n, n = i + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by omega
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  rcases le_or_gt l (n + 1) with hln | hln
  swap
  · rw [simCorr, simA_ge m _ (by omega : i ≤ l), simA_ge m _ (by omega : i + 1 ≤ l),
      simA_ge m _ (by omega : i + 2 ≤ l - 1), simA_ge m _ (by omega : i + 1 ≤ l - 1), simLead,
      ite_eq_right (by omega : ¬ l < i + 1)]
    simp only [mul_zero, sub_self, ite_self, add_zero, abs_zero]
    positivity
  have q0 := (simQ_near (n := n) (t := i + 2 * l) hδ h hr n1 (by omega)).2
  have q1 := (simQ_near (n := n) (t := i + 2 * l - 1) hδ h hr n1 (by omega)).2
  obtain ⟨p0, p1⟩ := hp hδ h hab r hr n n1 (by omega)
  have ei : i = n - 1 := by omega
  have ej0 : r - i - 2 * l = r - (i + 2 * l) := by omega
  have ej1 : r - i - 2 * l + 1 = r - (i + 2 * l - 1) := by omega
  rw [simCorr, ite_eq_left hl, ← hn, show i + 2 = n + 1 by omega, ej1, ej0]
  set Q0 := linkV ν b m a (r - (i + 2 * l))
  set Q1 := linkV ν b m a (r - (i + 2 * l - 1))
  rw [ei]
  simp only [simA]
  set g := simCutG δ N r
  set v := 1 / (n : ℝ) with hv
  have v0 : 0 < v := by positivity
  have nv : (n : ℝ) * v = 1 := by rw [hv]; field_simp
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by linarith)]; exact nR
  set w := 1 / √(n : ℝ) with hw
  have w0 : 0 < w := by positivity
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ E * y → x ≤ T * y := fun hy hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by simp only [T]; nlinarith [mul_pos hK (pow_pos hd 2)]) hy)
  have upg : ∀ {x : ℝ}, x ≤ 100 * g → x ≤ T * g := fun hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by simp only [T]; nlinarith [mul_pos hK (pow_pos hd 2)]) g0)
  have xdiff : ∀ k : ℕ, |simX g k - 1| ≤ 2 * g * (k : ℝ) ^ 2 := by
    intro k
    rw [abs_sub_comm, abs_of_nonneg (by linarith [simX_le g0 k])]
    exact simX_one g0 k
  have cut : ∀ k : ℕ, (k : ℝ) ≤ 2 * n → v ^ 2 * |simX g k - 1| ≤ T * g := by
    intro k hk
    refine upg ?_
    have h1 : (k : ℝ) * v ≤ 2 := by nlinarith
    have h2 : ((k : ℝ) * v) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc v ^ 2 * |simX g k - 1| ≤ v ^ 2 * (2 * g * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (xdiff k) (by positivity)
      _ = 2 * g * (k * v) ^ 2 := by ring
      _ ≤ 2 * g * 2 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by linarith
  have lipc : ∀ {x : ℝ}, x ≤ 6 * g * n → v * x ≤ T * g := by
    intro x hx
    refine upg ?_
    calc v * x ≤ v * (6 * g * n) := mul_le_mul_of_nonneg_left hx v0.le
      _ = 6 * g * (n * v) := by ring
      _ ≤ _ := by rw [nv]; linarith
  have comb := sim_combine (K := T) (κ := κ) (w := w) (v := v) (u := g) (G := simGE (simPhi m) n l)
    (e0 := simE (simPhi m) n l) (em := simE (simPhi m) (n - 1) l) (ep := simE (simPhi m) (n + 1) (l - 1))
    (e1 := simE (simPhi m) n (l - 1)) (x0 := simX g n) (xm := simX g (n - 1)) (xp := simX g (n + 1))
    (p := simP b m (n - 1)) (p' := simP b m n) (q := Q0) (q' := Q1)
    κ0 w0.le v0.le g0 (by rw [abs_of_nonneg (simX_nonneg _ _)]; exact simX_le g0 n)
    (up w0.le (hE.size n l)) (up w0.le (hE.pred_size n l n1)) (up w0.le (hE.succ_size n _ n1))
    (up w0.le (hE.size n _)) (by simpa using up zero_le_one (by simpa using hE.sizeG n l))
    (up (by positivity) (hE.pred n l n1)) (up (by positivity) (hE.succ n l n1 hl))
    (up (by positivity) (hE.second n l n1 hl))
    (cut n (by linarith)) (cut (n - 1) (by rw [Nat.cast_sub n1]; push_cast; linarith))
    (cut (n + 1) (by push_cast; linarith))
    (lipc (simX_pred g0 n1)) (lipc (simX_succ g0 n1)) (upg (simX_second g0 n1))
    (p0.trans (mul_le_mul_of_nonneg_right (by simp only [T]; nlinarith [mul_pos hK (pow_pos hd 2)])
      (by positivity)))
    (p1.trans (mul_le_mul_of_nonneg_right (by simp only [T]; nlinarith [mul_pos hK (pow_pos hd 2)])
      (by positivity)))
    (q0.trans (mul_le_mul_of_nonneg_right (by simp only [T]; linarith) g0))
    (q1.trans (mul_le_mul_of_nonneg_right (by simp only [T]; linarith) g0))
  have lead := simLead_near (S := S) S0.le (hs n) (κ := κ) hκ (l := l) n1
  have fin := (abs_add_le _ _).trans (add_le_add comb lead)
  refine (le_of_eq (congrArg _ (by ring))).trans (fin.trans ?_)
  have : 0 ≤ S * (w * g) := by positivity
  linarith

end

end LowerDegrees
