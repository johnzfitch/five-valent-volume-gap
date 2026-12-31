/-
"A Uniform Volume Gap at Equal Weights", Section 3.2: the weights of the two lines of the table, inequality (13)
for a large difference `E` of the pair sums, and a repeated spin for half-odd `J`.
-/
import UniformGap.ReductionPair
import UniformGap.Scales

namespace UniformGap

open VolumeGap Finset Matrix Module.End

/-! ### One chain -/

/-- `2 (x_ℓ² - x_{ℓ+1}²)` explicitly, equation (9). -/
lemma red_drop {a m l : ℝ} (hl : 1 / 2 < l) :
    2 * (linkSq a m l - linkSq a m (l + 1)) = l + 1 / 2 -
      (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4) / ((l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1)) := by
  have h1 : 2 * l - 1 ≠ 0 := by linarith
  have h2 : 2 * l + 1 ≠ 0 := by linarith
  have h3 : 2 * l + 3 ≠ 0 := by linarith
  unfold linkSq
  rw [show 4 * (l + 1) ^ 2 - 1 = (2 * l + 1) * (2 * l + 3) by ring,
    show 4 * l ^ 2 - 1 = (2 * l - 1) * (2 * l + 1) by ring,
    show (l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1) = (2 * l + 1) * ((2 * l - 1) * (2 * l + 3)) / 8 by ring]
  field_simp
  ring

/-- `2 v_y ≤ w` if `n ≥ 1/2`. -/
lemma red_drop_le {b n k : ℝ} (hn : 1 / 2 ≤ n) (hnk : n ≤ k) (hkb : k + 1 ≤ b)
    (hk : k = 1 / 2 ∨ 1 ≤ k) : 2 * (linkSq b n k - linkSq b n (k + 1)) ≤ k + 1 / 2 := by
  rcases hk with hk | hk
  · have hn' : n = 1 / 2 := le_antisymm (hk ▸ hnk) hn
    unfold linkSq
    rw [hk, hn']
    rw [hk] at hkb
    norm_num
    nlinarith
  · rw [red_drop (by linarith)]
    have h1 : 0 ≤ (b ^ 2 - 1 / 4) * (n ^ 2 - 1 / 4) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    have h2 : 0 < (k + 1 / 2) * ((k + 1 / 2) ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
    have := div_nonneg h1 h2.le
    linarith

/-- The moment identity (10) at every label that occurs. -/
lemma red_moment {b n k : ℝ} (hk : k = 1 / 2 ∧ n = 1 / 2 ∨ k = 0 ∧ n = 0 ∨ 1 ≤ k) :
    (2 * k - 1) * linkSq b n k - (2 * k + 3) * linkSq b n (k + 1) =
      2 * k * (k + 1) + 1 - b ^ 2 - n ^ 2 := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hk
  · unfold linkSq; ring
  · unfold linkSq; ring
  · exact link_moment (by linarith)

/-! ### Sites -/

variable {c : Spins}

/-- The numerical facts of a retained site, for all spins. -/
structure RedSite (c : Spins) (p : ℤ × ℤ) : Prop where
  J_half : 1 / 2 ≤ c.J
  m_nonneg : 0 ≤ c.m
  m_le : c.m ≤ el p
  el_le : el p + 1 ≤ c.a
  n_nonneg : 0 ≤ c.n
  n_le : c.n ≤ ek p
  ek_le : ek p + 1 ≤ c.b
  ed_le : ed p ≤ c.J
  neg_le : -c.J ≤ ed p
  J_le : c.J ≤ eu p
  ek_cases : ek p = 0 ∨ ek p = 1 / 2 ∨ 1 ≤ ek p

lemma red_site (hS : 1 ≤ c.S) {p : ℤ × ℤ} (hp : p ∈ c.sites) : RedSite c p := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ := mem_gridSite.1 hp
  have g0 : (1 : ℝ) ≤ c.S := by exact_mod_cast hS
  have g1 : (c.a₂ : ℝ) - c.a₃ ≤ p.1 := by exact_mod_cast h1
  have g2 : (c.a₃ : ℝ) - c.a₂ ≤ p.1 := by exact_mod_cast h2
  have g3 : (p.1 : ℝ) ≤ c.a₂ + c.a₃ := by exact_mod_cast h3
  have g5 : (c.a₄ : ℝ) - c.a₅ ≤ p.2 := by exact_mod_cast h5
  have g6 : (c.a₅ : ℝ) - c.a₄ ≤ p.2 := by exact_mod_cast h6
  have g7 : (p.2 : ℝ) ≤ c.a₄ + c.a₅ := by exact_mod_cast h7
  have g9 : (p.1 : ℝ) - p.2 ≤ c.S := by exact_mod_cast h9
  have g10 : (p.2 : ℝ) - p.1 ≤ c.S := by exact_mod_cast h10
  have g11 : (c.S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h11
  have k1 : |(c.a₂ : ℝ) - c.a₃| ≤ p.1 := abs_le.2 ⟨by linarith, by linarith⟩
  have k2 : |(c.a₄ : ℝ) - c.a₅| ≤ p.2 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Spins.J; linarith
  · unfold Spins.m; positivity
  · unfold Spins.m el; linarith
  · unfold Spins.a el; linarith
  · unfold Spins.n; positivity
  · unfold Spins.n ek; linarith
  · unfold Spins.b ek; linarith
  · unfold ed el ek Spins.J; linarith
  · unfold ed el ek Spins.J; linarith
  · unfold eu el ek Spins.J; linarith
  · rcases (show p.2 = 0 ∨ p.2 = 1 ∨ 2 ≤ p.2 by omega) with h | h | h
    · left; unfold ek; rw [h]; norm_num
    · right; left; unfold ek; rw [h]; norm_num
    · right; right
      have : (2 : ℝ) ≤ p.2 := by exact_mod_cast h
      unfold ek; linarith

lemma red_el_cases (h2 : Even (c.a₂ + c.a₃)) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    el p = 0 ∨ 1 ≤ el p := by
  have h := (mem_gridSite.1 hp).1
  obtain ⟨r, hr⟩ := h2
  rcases (show p.1 = 0 ∨ 2 ≤ p.1 by omega) with h | h
  · left; unfold el; rw [h]; norm_num
  · right
    have : (2 : ℝ) ≤ p.1 := by exact_mod_cast h
    unfold el; linarith

/-- `E = b² + n² - a² - m²`. -/
noncomputable def redE (c : Spins) : ℝ := c.b ^ 2 + c.n ^ 2 - c.a ^ 2 - c.m ^ 2

/-- The real part of both lines: the weight is at least `H N` if `|E| ≥ 4 H N`. -/
lemma red_line_bound {E J l k a b y : ℝ} (hJ : 1 / 2 ≤ J) (hl : 0 ≤ l) (hla : l + 1 ≤ a)
    (hk : 0 ≤ k) (hkb : k + 1 ≤ b) (hd : l - k ≤ J) (hd' : -J ≤ l - k)
    (hy : 2 * y ≤ k + 1 / 2) (hE : 4 * ((J + 1) * (a + b)) ≤ |E|) :
    (0 ≤ E → (J + 1) * (a + b) ≤ E + 2 * (l - k) * (l + k + 1) - 2 * (J + 1) * y) ∧
      ∀ x, 2 * x ≤ l + 1 / 2 → E ≤ 0 →
        (J + 1) * (a + b) ≤ -E - 2 * (l - k) * (l + k + 1) - x - (2 * J + 1) * y := by
  have h1 : 0 ≤ l + k + 1 := by linarith
  have h2 : J * (l + k + 1) ≤ J * (a + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (J + 1) * (2 * y) ≤ (J + 1) * (a + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor
  · intro h0
    rw [abs_of_nonneg h0] at hE
    nlinarith [mul_le_mul_of_nonneg_right hd' h1]
  · intro x hx h0
    rw [abs_of_nonpos h0] at hE
    have h4 : (2 * J + 1) * (2 * y) ≤ (2 * J + 1) * (a + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hd h1]

lemma red_weight_D (hS : 1 ≤ c.S) {p : ℤ × ℤ} (hp : p ∈ c.sites) {W : ℝ}
    (h : c.H * (c.a + c.b) ≤ W) : c.H * (c.a + c.b) / 312 ≤ W * c.Dsq p := by
  have h1 := red_HN c
  have h2 := (diag_bounds c hS hp).2.2.1
  have h3 := (red_site hS hp).J_half
  nlinarith

/-- **The first line of the table**: `E ≥ 4 H N` excludes a small singular value. -/
lemma red_first {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ)
    (h0 : μ ≠ 0) (hS : 1 ≤ c.S) (h2 : Even (c.a₂ + c.a₃)) (hn : 1 / 2 ≤ c.n)
    (hE : 4 * (c.H * (c.a + c.b)) ≤ redE c) : 1 / 10 ^ 5 ≤ |μ| := by
  have hH : c.H = c.J + 1 := rfl
  refine red_src (α := fun u => u + c.J + 2) (β := fun d => d - c.J - 1) hμ h0 hS h2 ?_ ?_ ?_
  · intro _
    have hJ : 0 ≤ c.J := by unfold Spins.J; positivity
    exact ⟨by ring, fun u hu => by linarith⟩
  · intro q hq
    have hq := (mem_filter.1 hq).1
    have hs := red_site hS hq
    obtain ⟨-, -, -, -, f1, f2⟩ := diag_bounds c hS hq
    rw [abs_of_nonneg (by linarith [hs.J_half]), abs_of_nonpos (by linarith [hs.ed_le])]
    linarith [hs.neg_le]
  · intro p hp
    have hp := (mem_filter.1 hp).1
    have hs := red_site hS hp
    refine red_weight_D hS hp ?_
    have hkc : ek p = 1 / 2 ∨ 1 ≤ ek p := hs.ek_cases.resolve_left fun h => by linarith [hs.n_le]
    have mx := red_moment (b := c.a) (n := c.m) (k := el p) (by
      rcases red_el_cases h2 hp with h | h
      · exact Or.inr (Or.inl ⟨h, le_antisymm (h ▸ hs.m_le) hs.m_nonneg⟩)
      · exact Or.inr (Or.inr h))
    have my := red_moment (b := c.b) (n := c.n) (k := ek p) (by
      rcases hkc with h | h
      · exact Or.inl ⟨h, le_antisymm (h ▸ hs.n_le) hn⟩
      · exact Or.inr (Or.inr h))
    have hdy := red_drop_le hn hs.n_le hs.ek_le hkc
    have hE0 : 0 ≤ redE c := le_trans (by linarith [red_HN c]) hE
    refine ((red_line_bound (E := redE c) hs.J_half (hs.m_nonneg.trans hs.m_le) hs.el_le
      (hs.n_nonneg.trans hs.n_le) hs.ek_le hs.ed_le hs.neg_le hdy
      (hE.trans (le_abs_self _))).1 hE0).trans (le_of_eq ?_)
    unfold Spins.W eu ed redE
    linear_combination -mx + my

/-- **The second line of the table**: `E ≤ -4 H N` excludes a small singular value, half-odd `J`. -/
lemma red_second {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ)
    (h0 : μ ≠ 0) (hS : Odd c.S) (h2 : Even (c.a₂ + c.a₃)) (hm : 1 ≤ c.m) (hn : 1 / 2 ≤ c.n)
    (hE : 4 * (c.H * (c.a + c.b)) ≤ -redE c) : 1 / 10 ^ 5 ≤ |μ| := by
  have hH : c.H = c.J + 1 := rfl
  have hS1 : 1 ≤ c.S := hS.pos
  refine red_tgt (α := fun u => -(u - c.J + 1)) (β := fun d => -(d + c.J + 1)) hμ h0 hS h2 ?_ ?_ ?_
  · exact ⟨by ring, by ring, fun u hu => by linarith, fun d hd _ => by linarith⟩
  · intro q hq
    have hq := (mem_filter.1 hq).1
    have hs := red_site hS1 hq
    obtain ⟨-, -, -, -, f1, f2⟩ := diag_bounds c hS1 hq
    have h3 : |-(eu q - c.J + 1) - (-1) * c.fU (eu q)| ≤ c.J + 1 :=
      abs_le.2 ⟨by linarith [hs.J_half], by linarith⟩
    have h4 : |-(ed q + c.J + 1)| ≤ 2 * c.J + 1 :=
      abs_le.2 ⟨by linarith [hs.ed_le], by linarith [hs.neg_le, hs.J_half]⟩
    exact (add_le_add h3 h4).trans (by linarith [hs.J_half])
  · intro p hp
    have hp := (mem_filter.1 hp).1
    have hs := red_site hS1 hp
    refine red_weight_D hS1 hp ?_
    have hkc : ek p = 1 / 2 ∨ 1 ≤ ek p := hs.ek_cases.resolve_left fun h => by linarith [hs.n_le]
    have hl1 : 1 ≤ el p := hm.trans hs.m_le
    have mx := red_moment (b := c.a) (n := c.m) (k := el p) (Or.inr (Or.inr hl1))
    have my := red_moment (b := c.b) (n := c.n) (k := ek p) (by
      rcases hkc with h | h
      · exact Or.inl ⟨h, le_antisymm (h ▸ hs.n_le) hn⟩
      · exact Or.inr (Or.inr h))
    have hdy := red_drop_le hn hs.n_le hs.ek_le hkc
    have hdx := red_drop_le (by linarith) hs.m_le hs.el_le (Or.inr hl1)
    have hE0 : redE c ≤ 0 := by linarith [red_HN c]
    refine ((red_line_bound (E := redE c) hs.J_half (hs.m_nonneg.trans hs.m_le) hs.el_le
      (hs.n_nonneg.trans hs.n_le) hs.ek_le hs.ed_le hs.neg_le hdy
      (hE.trans (neg_le_abs _))).2 _ hdx hE0).trans (le_of_eq ?_)
    unfold Spins.W eu ed redE
    linear_combination mx - my

/-! ### A repeated spin for half-odd `J` -/

/-- The weight of `α = u + J + 1`, `β = H - d` for `m = 0`. -/
lemma red_rep_weight {J a l k v y W D N : ℝ} (hJ : 1 / 2 ≤ J) (ha : 2 ≤ a) (hl : 1 ≤ l)
    (hk : 0 ≤ k) (hd : l - k ≤ J) (hy : 2 * y ≤ k + 1 / 2)
    (hv : 2 * v = l + 1 / 2 - (a ^ 2 - 1 / 4) * (0 ^ 2 - 1 / 4) /
      ((l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1)))
    (hW : W = 2 * (k + (J + 1)) * v - 2 * l * y) (hD1 : J ≤ D) (hD2 : (l + k + 1) / 2 ≤ D)
    (hN : N ≤ 13 * (a + (J + 1))) : (J + 1) * N / 312 ≤ W * D := by
  obtain ⟨T, hT⟩ : ∃ T, T = (a ^ 2 - 1 / 4) / (4 * ((l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1))) := ⟨_, rfl⟩
  have hz : 0 < (l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
  have hv' : 2 * v = l + 1 / 2 + T := by rw [hv, hT]; field_simp; ring
  have ha2 : 15 / 16 * a ^ 2 ≤ a ^ 2 - 1 / 4 := by nlinarith
  have hT0 : a ^ 2 / (32 * l ^ 2) ≤ (l + 1) * T := by
    rw [hT, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1) ≤ 3 / 2 * l ^ 2 * (l + 1) := by
      have : 0 ≤ l ^ 3 := by positivity
      linarith
    calc a ^ 2 * (4 * ((l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1)))
        ≤ a ^ 2 * (4 * (3 / 2 * l ^ 2 * (l + 1))) := by gcongr
      _ ≤ (l + 1) * (15 / 16 * a ^ 2) * (32 * l ^ 2) := by
        have : 0 ≤ a ^ 2 * l ^ 2 * (l + 1) := by positivity
        linarith
      _ ≤ _ := by gcongr
  have hTp : 0 ≤ T := by rw [hT]; exact div_nonneg (by nlinarith) (by positivity)
  have hly : l * (2 * y) ≤ l * (k + 1 / 2) := by gcongr
  have hkT : (l + 1) * T ≤ (k + (J + 1)) * T :=
    mul_le_mul_of_nonneg_right (by linarith) hTp
  have hWe : W = (k + (J + 1)) * (l + 1 / 2) + (k + (J + 1)) * T - l * (2 * y) := by
    rw [hW]; linear_combination (k + (J + 1)) * hv'
  have hW1 : J * l + a ^ 2 / (32 * l ^ 2) ≤ W := by rw [hWe]; linarith
  have hJl : 0 ≤ J * l := mul_nonneg (by linarith) (by linarith)
  have hW2 : (J + 1) / 2 ≤ W := by
    have := mul_nonneg (by linarith : 0 ≤ k + (J + 1)) hTp
    rw [hWe]; linarith
  have hW0 : 0 ≤ W := by linarith
  have hD0 : 0 ≤ D := by linarith
  -- the geometric mean
  have hG : J * a / 4 ≤ W * D := by
    have s1 : J * a ^ 2 / (8 * l) ≤ W ^ 2 := by
      have : 4 * ((J * l) * (a ^ 2 / (32 * l ^ 2))) ≤ (J * l + a ^ 2 / (32 * l ^ 2)) ^ 2 := by
        generalize a ^ 2 / (32 * l ^ 2) = X
        generalize J * l = Y
        nlinarith [sq_nonneg (Y - X)]
      have h0 : 0 ≤ J * l + a ^ 2 / (32 * l ^ 2) := by positivity
      calc J * a ^ 2 / (8 * l) = 4 * ((J * l) * (a ^ 2 / (32 * l ^ 2))) := by field_simp; ring
        _ ≤ _ := this
        _ ≤ _ := by gcongr
    have s2 : J * l / 2 ≤ D ^ 2 := by
      have := mul_le_mul hD1 hD2 (by linarith) hD0
      have := mul_nonneg (by linarith : 0 ≤ J) hk
      linarith
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hW0 hD0)).2
    calc (J * a / 4) ^ 2 = (J * a ^ 2 / (8 * l)) * (J * l / 2) := by field_simp; ring
      _ ≤ W ^ 2 * D ^ 2 := by gcongr
      _ = _ := by ring
  have hH : (J + 1) / 2 * J ≤ W * D := mul_le_mul hW2 hD1 (by linarith) hW0
  have h3 : J * (a + (J + 1)) / 8 ≤ W * D := by
    have : 0 ≤ J * J := mul_self_nonneg J
    linarith
  calc (J + 1) * N / 312 ≤ (J + 1) * (13 * (a + (J + 1))) / 312 := by gcongr
    _ ≤ J * (a + (J + 1)) / 8 := by
      have := mul_nonneg (by linarith : 0 ≤ 2 * J - 1) (by linarith : 0 ≤ a + (J + 1))
      linarith
    _ ≤ _ := h3

/-- **A repeated spin for half-odd `J`** excludes a small singular value. -/
lemma red_rep_odd {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ)
    (h0 : μ ≠ 0) (hS : Odd c.S) (h23 : c.a₂ = c.a₃) (ha₂ : 1 ≤ c.a₂) (hn : 1 / 2 ≤ c.n) :
    1 / 10 ^ 5 ≤ |μ| := by
  have hH : c.H = c.J + 1 := rfl
  have hS1 : 1 ≤ c.S := hS.pos
  have h2 : Even (c.a₂ + c.a₃) := ⟨c.a₂, by omega⟩
  have hm : c.m = 0 := by unfold Spins.m; rw [h23]; simp
  have ha : 2 ≤ c.a := by
    have : (1 : ℝ) ≤ c.a₂ := by exact_mod_cast ha₂
    unfold Spins.a; rw [← h23]; linarith
  have hJ : 0 ≤ c.J := by unfold Spins.J; positivity
  rcases lt_or_ge (12 * (c.a + c.H)) c.b with hb | hb
  · refine red_first hμ h0 hS1 h2 hn ?_
    unfold redE
    rw [hm]
    have k1 : c.H ≤ c.b / 12 - c.a := by linarith
    have k2 : c.H * (c.a + c.b) ≤ (c.b / 12 - c.a) * (c.a + c.b) := by gcongr; linarith
    nlinarith [sq_nonneg c.n]
  refine red_src (α := fun u => u + c.J + 1) (β := fun d => c.H - d) hμ h0 hS1 h2 ?_ ?_ ?_
  · exact fun _ => ⟨by rw [hH]; ring, fun u hu => by linarith⟩
  · intro q hq
    have hq := (mem_filter.1 hq).1
    have hs := red_site hS1 hq
    obtain ⟨-, -, -, -, f1, f2⟩ := diag_bounds c hS1 hq
    have h3 : |eu q + c.J + 1 - 1 * c.fU (eu q)| ≤ 2 * c.J + 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (by linarith [hs.ed_le] : 0 ≤ c.H - ed q)]
    linarith [hs.neg_le]
  · intro p hp
    obtain ⟨hp, hcol⟩ := mem_filter.1 hp
    have hs := red_site hS1 hp
    have hkc : ek p = 1 / 2 ∨ 1 ≤ ek p := hs.ek_cases.resolve_left fun h => by linarith [hs.n_le]
    have hdy := red_drop_le hn hs.n_le hs.ek_le hkc
    have hl : 1 ≤ el p := by
      refine (red_el_cases h2 hp).resolve_left fun h => ?_
      have h1 : p.1 = 0 := by
        have : (p.1 : ℝ) = 0 := by unfold el at h; linarith
        exact_mod_cast this
      have h3 := (mem_gridSite.1 hp).2.2
      simp only [gridColour, decide_eq_false_iff_not] at hcol
      omega
    have hdx := red_drop (a := c.a) (m := c.m) (l := el p) (by linarith)
    rw [hm] at hdx
    obtain ⟨-, -, d1, d2, -, -⟩ := diag_bounds c hS1 hp
    refine red_rep_weight (a := c.a) hs.J_half ha hl (hs.n_nonneg.trans hs.n_le) hs.ed_le hdy hdx ?_
      d1 d2 (by linarith)
    unfold Spins.W eu ed
    rw [hm, hH]
    ring

end UniformGap
