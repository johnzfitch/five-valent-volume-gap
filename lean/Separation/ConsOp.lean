/-
The forward half of "Completeness of Separation": the operator `Q` in the coordinates `X = (ℓ + k + 1) / K`, `Y = (k - ℓ) / K`, and its limit.
-/
import Separation.ConsLink

namespace Separation.Cons

open Filter Topology HalfStrip.Sampling UniformGap

/-- A function of two variables with its derivatives. -/
structure Jet (ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ) : Prop where
  c0 : Continuous ψ
  c1 : Continuous p1
  c11 : Continuous p11
  c2 : Continuous p2
  c22 : Continuous p22
  d1 : ∀ x y, HasDerivAt (fun x => ψ (x, y)) (p1 (x, y)) x
  d11 : ∀ x y, HasDerivAt (fun x => p1 (x, y)) (p11 (x, y)) x
  d2 : ∀ x y, HasDerivAt (fun y => ψ (x, y)) (p2 (x, y)) y
  d22 : ∀ x y, HasDerivAt (fun y => p2 (x, y)) (p22 (x, y)) y

/-- The weight of a link that changes `X`, at its middle. -/
noncomputable def vS (K a b m n X Y : ℝ) : ℝ :=
  lk K a b m n (K * (X - Y) / 2) (K * (X + Y) / 2) * √((X ^ 2 - 1 + (1 / K) ^ 2 / 4) ^ 2 - (1 / K) ^ 2 * X ^ 2)

/-- The weight of a link that changes `Y`, at its middle. -/
noncomputable def vO (K a b m n X Y : ℝ) : ℝ :=
  lk K a b m n (K * (X - Y) / 2) (K * (X + Y) / 2) * √((1 - Y ^ 2 - (1 / K) ^ 2 / 4) ^ 2 - (1 / K) ^ 2 * Y ^ 2)

/-- `j₂(j₂+1) + j₃(j₃+1)`. -/
noncomputable def ca (a m : ℝ) : ℝ := (a ^ 2 + m ^ 2) / 2 - 1 / 4

/-- The constant that is subtracted. -/
noncomputable def sh (K a b m n : ℝ) : ℝ := 2 / a ^ 2 * (ca a m * ca b n) - K ^ 2

/-- `(8 / a²) Q - const` in the coordinates. -/
noncomputable def dOp (K a b m n : ℝ) (ψ : ℝ × ℝ → ℝ) (X Y : ℝ) : ℝ :=
  (2 / a ^ 2 * (((K * (X - Y) / 2) ^ 2 - ca a m) * ((K * (X + Y) / 2) ^ 2 - ca b n)) - sh K a b m n) * ψ (X, Y) +
    (vS K a b m n (X + 1 / K) Y * ψ (X + 2 / K, Y) + vS K a b m n (X - 1 / K) Y * ψ (X - 2 / K, Y)) -
    (vO K a b m n X (Y + 1 / K) * ψ (X, Y + 2 / K) + vO K a b m n X (Y - 1 / K) * ψ (X, Y - 2 / K))

/-- The factor of `ψ` in the limit. -/
noncomputable def pot (m n lam c X Y : ℝ) : ℝ :=
  2 * (kap m n lam c ((X - Y) / 2) ((X + Y) / 2) * (X ^ 2 - 1) + ((X ^ 2 - 1) / 2 - X ^ 2) / (8 * (X ^ 2 - 1))) -
    2 * (kap m n lam c ((X - Y) / 2) ((X + Y) / 2) * (1 - Y ^ 2) + (-(1 - Y ^ 2) / 2 - Y ^ 2) / (8 * (1 - Y ^ 2))) + 1 +
    lam * c ^ 2 * ((X - Y) / 2) ^ 2 + 2 * c ^ 4 * ((X - Y) / 2) ^ 2 * ((X + Y) / 2) ^ 2

/-- The limit operator. -/
noncomputable def dLim (m n lam c : ℝ) (ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 ^ 2 - 1) * p11 z + 2 * z.1 * p1 z - ((1 - z.2 ^ 2) * p22 z - 2 * z.2 * p2 z) + pot m n lam c z.1 z.2 * ψ z

variable {K a b X Y : ℕ → ℝ} {lam c m n X₀ Y₀ : ℝ} (hp : Par K a b lam c)
include hp

lemma one_div_lim : Tendsto (fun k => 1 / K k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp.hK

section
variable (hX : Tendsto X atTop (𝓝 X₀)) (hY : Tendsto Y atTop (𝓝 Y₀)) (hX₀ : 1 < X₀) (hY₀ : |Y₀| < 1)
include hX hY hX₀ hY₀

lemma lkc_lim : Tendsto (fun k => lk (K k) (a k) (b k) m n (K k * (X k - Y k) / 2) (K k * (X k + Y k) / 2) - K k ^ 2 / 4) atTop
    (𝓝 (kap m n lam c ((X₀ - Y₀) / 2) ((X₀ + Y₀) / 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hY₀
  refine lk_lim hp (by linarith) (by linarith) (((hX.sub hY).div_const 2).congr fun k => ?_) (((hX.add hY).div_const 2).congr fun k => ?_) <;>
  · have := hp.K0 k; field_simp

lemma vS_lim : Tendsto (fun k => vS (K k) (a k) (b k) m n (X k) (Y k) - K k ^ 2 / 4 * (X k ^ 2 - 1)) atTop
    (𝓝 (kap m n lam c ((X₀ - Y₀) / 2) ((X₀ + Y₀) / 2) * (X₀ ^ 2 - 1) + ((X₀ ^ 2 - 1) / 2 - X₀ ^ 2) / (8 * (X₀ ^ 2 - 1)))) := by
  have hw : Tendsto (fun k => X k ^ 2 - 1) atTop (𝓝 (X₀ ^ 2 - 1)) := (hX.pow 2).sub_const 1
  refine weight_lim hp (by nlinarith) hw ?_ (lkc_lim hp hX hY hX₀ hY₀)
  have h := ((hw.div_const 2).add (((one_div_lim hp).pow 2).div_const 16)).sub (hX.pow 2)
  refine (h.congr fun k => ?_).trans (le_of_eq (by norm_num))
  have := hp.K0 k
  field_simp; ring

lemma vO_lim : Tendsto (fun k => vO (K k) (a k) (b k) m n (X k) (Y k) - K k ^ 2 / 4 * (1 - Y k ^ 2)) atTop
    (𝓝 (kap m n lam c ((X₀ - Y₀) / 2) ((X₀ + Y₀) / 2) * (1 - Y₀ ^ 2) + (-(1 - Y₀ ^ 2) / 2 - Y₀ ^ 2) / (8 * (1 - Y₀ ^ 2)))) := by
  have hw : Tendsto (fun k => 1 - Y k ^ 2) atTop (𝓝 (1 - Y₀ ^ 2)) := (hY.pow 2).const_sub 1
  refine weight_lim hp (by nlinarith [abs_lt.1 hY₀]) hw ?_ (lkc_lim hp hX hY hX₀ hY₀)
  have h := (((hw.neg).div_const 2).add (((one_div_lim hp).pow 2).div_const 16)).sub (hY.pow 2)
  refine (h.congr fun k => ?_).trans (le_of_eq (by norm_num))
  have := hp.K0 k
  field_simp; ring

omit hX₀ hY₀ in
/-- The diagonal. -/
lemma diag_lim : Tendsto (fun k => 2 / a k ^ 2 * (((K k * (X k - Y k) / 2) ^ 2 - ca (a k) m) * ((K k * (X k + Y k) / 2) ^ 2 - ca (b k) n)) - sh (K k) (a k) (b k) m n +
      K k ^ 2 / 2 * ((X k ^ 2 - 1) - (1 - Y k ^ 2))) atTop
    (𝓝 (lam * c ^ 2 * ((X₀ - Y₀) / 2) ^ 2 + 2 * c ^ 4 * ((X₀ - Y₀) / 2) ^ 2 * ((X₀ + Y₀) / 2) ^ 2)) := by
  have hl := ((hX.sub hY).div_const 2).pow 2
  have hr := ((hX.add hY).div_const 2).pow 2
  have hi := inv_lim hp
  have h1 := ((hp.hKa.mul (hl.mul hr)).mul hp.hKa).const_mul 2
  have h2 := (hp.hKa.mul hl).mul ((hi.const_mul (-(lam ^ 2 / 4 + n ^ 2 - 1 / 2))).const_add lam)
  have h3 := (hp.hKa.mul hr).mul (hi.const_mul (m ^ 2 - 1 / 2))
  refine (((h1.add h2).sub h3).congr fun k => ?_).trans (le_of_eq ?_)
  · have := hp.a0 k
    unfold sh ca
    rw [hp.hb]
    field_simp
    ring
  · congr 1; ring

/-- **The limit of the operator `Q`.** -/
theorem dOp_lim {ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ} (hj : Jet ψ p1 p11 p2 p22) :
    Tendsto (fun k => dOp (K k) (a k) (b k) m n ψ (X k) (Y k)) atTop (𝓝 (dLim m n lam c ψ p1 p11 p2 p22 (X₀, Y₀))) := by
  have hi := one_div_lim hp
  have hd : Tendsto (fun k => 2 / K k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp.hK
  have tx : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 X₀) → Tendsto (fun k => f (y k, Y k)) atTop (𝓝 (f (X₀, Y₀))) :=
    fun hf y hy => (hf.tendsto (X₀, Y₀)).comp (hy.prodMk_nhds hY)
  have ty : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 Y₀) → Tendsto (fun k => f (X k, y k)) atTop (𝓝 (f (X₀, Y₀))) :=
    fun hf y hy => (hf.tendsto (X₀, Y₀)).comp (hX.prodMk_nhds hy)
  have x1 : Tendsto (fun k => X k + 1 / K k) atTop (𝓝 X₀) := by simpa using hX.add hi
  have x2 : Tendsto (fun k => X k - 1 / K k) atTop (𝓝 X₀) := by simpa using hX.sub hi
  have y1 : Tendsto (fun k => Y k + 1 / K k) atTop (𝓝 Y₀) := by simpa using hY.add hi
  have y2 : Tendsto (fun k => Y k - 1 / K k) atTop (𝓝 Y₀) := by simpa using hY.sub hi
  have x1' := tx hj.c0 (fun k => X k + 2 / K k) (by simpa using hX.add hd)
  have x2' := tx hj.c0 (fun k => X k - 2 / K k) (by simpa using hX.sub hd)
  have y1' := ty hj.c0 (fun k => Y k + 2 / K k) (by simpa using hY.add hd)
  have y2' := ty hj.c0 (fun k => Y k - 2 / K k) (by simpa using hY.sub hd)
  have cX := central_lim (α := -1) (ε := 1) (fun k x => hj.d1 x (Y k)) (fun k x => hj.d11 x (Y k)) hp.hK hX (tx hj.c0) (tx hj.c1) (tx hj.c11)
  have cY := central_lim (α := 1) (ε := -1) (fun k y => hj.d2 (X k) y) (fun k y => hj.d22 (X k) y) hp.hK hY (ty hj.c0) (ty hj.c2) (ty hj.c22)
  have e1 := ((vS_lim (m := m) (n := n) hp x1 hY hX₀ hY₀).mul x1').add ((vS_lim (m := m) (n := n) hp x2 hY hX₀ hY₀).mul x2')
  have e2 := ((vO_lim (m := m) (n := n) hp hX y1 hX₀ hY₀).mul y1').add ((vO_lim (m := m) (n := n) hp hX y2 hX₀ hY₀).mul y2')
  have e3 := (diag_lim (m := m) (n := n) hp hX hY).mul (tx hj.c0 X hX)
  refine ((((cX.sub cY).add (e1.sub e2)).add e3).congr fun k => ?_).trans (le_of_eq ?_)
  · unfold dOp; ring
  · congr 1; unfold dLim pot; ring

end

end Separation.Cons
