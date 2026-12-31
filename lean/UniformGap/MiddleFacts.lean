/-
"A Uniform Volume Gap at Equal Weights", Section 7: every lower site of a pairing in the middle range satisfies the hypotheses
`MidSite`, and every source next to it satisfies `MidNbr`.
-/
import UniformGap.Corner
import UniformGap.MiddleSite
import UniformGap.MiddleNbr

namespace UniformGap

open VolumeGap Finset

/-- The sign `σ` of Section 7: `1` for `Q ≥ h`, else `-1`. -/
noncomputable def midSign (c : Spins) : ℝ := open Classical in if c.h ≤ c.Q then 1 else -1

/-- The profile in the form used in `MidSite`. -/
lemma profile_split {U t : ℝ} (ht : 1 < t) :
    ∃ c, c * (t ^ 2 - 1) = (U / t) ^ 2 * ((U / t) ^ 2 - 1) * t ^ 2 ∧
      profile U t = (U - t) * ((1 + U / t) * (1 + (U / t) ^ 2)) + c / t := by
  have h1 : 0 < t ^ 2 - 1 := by nlinarith
  have h0 : 0 < t := by linarith
  refine ⟨(U / t) ^ 2 * ((U / t) ^ 2 - 1) * t ^ 2 / (t ^ 2 - 1), by field_simp, ?_⟩
  have h2 : t ^ 2 - 1 ≠ 0 := h1.ne'
  unfold profile
  field_simp
  ring

variable {c : Spins}

/-- The values of `w`: `w = 1` or `w ≥ 2`. -/
lemma ew_one_or_two (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : ew p = 1 ∨ 2 ≤ ew p := by
  obtain ⟨-, ⟨h1, h2, -, h3⟩, -⟩ := mem_gridSite.1 hp
  have k1 := hc.lt₁; have k2 := hc.lt₂; have k3 := hc.mod₁; have k4 := hc.mod₂
  have key : p.2 = 1 ∨ 3 ≤ p.2 := by
    rcases Nat.even_or_odd c.S with h | h
    · obtain ⟨h4, h5⟩ := hc.integral h
      omega
    · have h4 := hc.half_odd h
      omega
  unfold ew ek
  rcases key with h | h
  · left; rw [h]; norm_num
  · right
    have : (3 : ℝ) ≤ p.2 := by exact_mod_cast h
    linarith

lemma midSign_cases (c : Spins) : midSign c = 1 ∧ c.h ≤ c.Q ∨ midSign c = -1 ∧ c.Q < c.h := by
  unfold midSign
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, not_le.1 h⟩

/-- A lower site of the middle range satisfies `MidSite`. -/
theorem midSite (hc : c.Pairing) (hmid : |c.Q - c.h| ≤ c.A) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    ∃ e R et r s a ds Cy X₂ Y₂ E T p q c₁ c₂, MidSite c.A c.h c.Q (ex i) (ew i) (midSign c) |c.Q - c.h| c.M (c.X i) (c.Y i)
      (c.DD i) e R (c.del i) et r s a ds Cy X₂ Y₂ (c.V i) E T (ez i) c.P p q c₁ c₂ := by
  obtain ⟨his, hxA, hd0, hdx, hmx, hnw, hw1, htri, hed, hedx, hedJ⟩ := low_facts hc hi
  obtain ⟨hB, hm, -⟩ := pairing_basic hc
  obtain ⟨-, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  have hh := one_le_h hc; have hQ := one_le_Q hc
  have hz : ez i = ex i - 1 / 2 := ez_eq i
  have hx2 : 2 ≤ ex i := by linarith
  have hz1 : 1 < ez i := by linarith
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hA0 : 0 < c.A := by linarith
  have hσ := midSign_cases c
  obtain ⟨c₁, hc₁, hX⟩ := profile_split (U := c.P) hz1
  rw [← X_eq_profile hc his] at hX
  have hY : ∃ c₂, (2 ≤ ew i ∧ c₂ * (ew i ^ 2 - 1) = (c.Q / ew i) ^ 2 * ((c.Q / ew i) ^ 2 - 1) * ew i ^ 2 ∨
      ew i = 1 ∧ c.Q = 1 ∧ 0 ≤ c₂) ∧
      c.Y i = (c.Q - ew i) * ((1 + c.Q / ew i) * (1 + (c.Q / ew i) ^ 2)) + c₂ / ew i := by
    rcases ew_one_or_two hc his with h | h
    · rcases Y_eq_profile hc his with ⟨h1, -⟩ | ⟨-, -, h2, h3⟩
      · linarith
      · exact ⟨c.Y i, Or.inr ⟨h, h2, h3⟩, by rw [h, h2]; ring⟩
    · obtain ⟨c₂, h1, h2⟩ := profile_split (U := c.Q) (by linarith : 1 < ew i)
      rcases Y_eq_profile hc his with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact ⟨c₂, Or.inl ⟨h, h1⟩, by rw [h3, h2]⟩
      · linarith
  obtain ⟨c₂, hc₂, hY⟩ := hY
  have hw0 : ew i ≠ 0 := by positivity
  have hz0 : ez i ≠ 0 := by positivity
  have hcσ : |c.Q - c.h| = midSign c * (c.Q - c.h) := by
    rcases hσ with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rw [h]
    · rw [abs_of_nonneg (by linarith), one_mul]
    · rw [abs_of_neg (by linarith)]; ring
  have hσσ : midSign c ^ 2 = 1 := by rcases hσ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hc0 := abs_nonneg (c.Q - c.h)
  have hpos : 0 < c.A + |c.Q - c.h| := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ex i + midSign c * (ew i - c.h) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ex i - midSign c * (ew i - c.h) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * |c.Q - c.h| / (c.A + |c.Q - c.h|) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ds, hds⟩ : ∃ ds, ds = 2 * (1 - a * r) := ⟨_, rfl⟩
  obtain ⟨Cy, hCy⟩ : ∃ Cy, Cy = c.h * ds + midSign c * a * r * s := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = c.X i - 4 * c.del i := ⟨_, rfl⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂, Y₂ = c.Y i - 4 * (c.Q - ew i) := ⟨_, rfl⟩
  refine ⟨c.A - |c.Q - c.h|, c.A + |c.Q - c.h|, midSign c * (c.Q - ew i), r, s, a, ds, Cy, X₂, Y₂,
    _, _, c.P / ez i, c.Q / ew i, c₁, c₂, ⟨?hσ, ?hc, ?c0, ?cA, ?h1, ?Q1, ?x2, ?xA, ?r1, ?s1, ?hxw, ?M8, rfl, rfl, ?hdel, rfl,
      hr, hs, ?ha, hds, hCy, ?hz, ?hP, ?hp, ?hq, ?hc₁, ?hc₂, ?hX, ?hY, ?hD, hX₂, hY₂, ?hV, rfl, rfl⟩⟩
  case hσ => exact hσ.imp And.left And.left
  case hc => exact hcσ
  case c0 => exact hc0
  case cA => exact hmid
  case h1 => exact hh
  case Q1 => exact hQ
  case x2 => exact hx2
  case xA => exact hxA
  case r1 => rw [hr]; rcases hσ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  case s1 => rw [hs]; rcases hσ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  case hxw => linarith
  case M8 => linarith
  case hdel => exact hdx
  case ha => rw [ha]; field_simp
  case hz => exact hz
  case hP => unfold Spins.A; ring
  case hp => field_simp
  case hq => field_simp
  case hc₁ => exact hc₁
  case hc₂ => exact hc₂
  case hX => rw [hX]; rfl
  case hY => exact hY
  case hD =>
    have h1 : ez i * c.X i = (c.P - ez i) * ez i * ((1 + c.P / ez i) * (1 + (c.P / ez i) ^ 2)) + c₁ := by
      rw [hX]; field_simp
    have h2 : ew i * c.Y i = (c.Q - ew i) * ew i * ((1 + c.Q / ew i) * (1 + (c.Q / ew i) ^ 2)) + c₂ := by
      rw [hY]; field_simp
    rw [(DD_profile hc his).1, h1, h2, mul_pow, hσσ]
    unfold Spins.del
    field_simp
    ring
  case hV => unfold Spins.V; rw [div_pow]; ring

/-- Equation (28) at a source next to a lower site. -/
theorem midNbr (hc : c.Pairing) {i j : ℤ × ℤ} (hi : i ∈ c.low) (hj : j ∈ c.src) (hu : |eu j - eu i| ≤ 1) :
    ∃ θ ab, MidNbr c.A c.h c.P c.Q c.M c.tau (ez j) (ew j) (c.X j) (c.Y j) (c.DD j) θ ab (c.beta₀ (ed j))
      (c.line (eu j + 1)) (2 * c.W₀ j) := by
  obtain ⟨hjs, hju⟩ := src_eu hj
  obtain ⟨his, hxA, hd0, hdx, hmx, hnw, hw1, htri, hed, hedx, hedJ⟩ := low_facts hc hi
  obtain ⟨t1, t2, t3⟩ := site_triangle hjs
  obtain ⟨-, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  obtain ⟨hB, -⟩ := pairing_basic hc
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hHJ : c.H = c.J + 1 := rfl
  have hA : c.A = c.P + 1 / 2 := rfl
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have ezj : ez j = el j + 1 / 2 := rfl
  have ewj : ew j = ek j + 1 / 2 := rfl
  have exi : ex i = el i + 1 := rfl
  have euj : eu j = el j + ek j := rfl
  have edj : ed j = el j - ek j := rfl
  have eui : eu i = el i + ek i := rfl
  have edi : ed i = el i - ek i := rfl
  have hτ : 1 / 2 ≤ c.tau ∧ c.tau ≤ 1 := by rcases tau_cases c with h | h <;> rw [h] <;> norm_num
  have ea : c.alpha₀ (eu j + 1) = max 0 (c.line (eu j + 1) + c.tau) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; congr 1; ring
  have eb : c.alpha₀ (eu j - 1) = max 0 (c.line (eu j + 1) - c.tau) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; congr 1; ring
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clip_facts (c₀ := c.line (eu j + 1)) (by linarith) hτ.2
  have hW := two_W (c := c) c.alpha₀ c.beta₀ j
  have e1 : (c.beta₀ (ed j + 1) - c.beta₀ (ed j - 1)) / 2 = -1 := by unfold Spins.beta₀; ring
  have e2 : (c.beta₀ (ed j + 1) + c.beta₀ (ed j - 1)) / 2 = c.beta₀ (ed j) := by
    unfold Spins.beta₀; ring
  rw [e1, e2, ea, eb] at hW
  refine ⟨(max 0 (c.line (eu j + 1) + c.tau) - max 0 (c.line (eu j + 1) - c.tau)) / 2,
    (max 0 (c.line (eu j + 1) + c.tau) + max 0 (c.line (eu j + 1) - c.tau)) / 2, ?_⟩
  constructor
  case hW => change 2 * c.W c.alpha₀ c.beta₀ j = _; rw [hW]; ring
  case hP => linarith
  case hτ => exact hτ.1
  case hτ1 => exact hτ.2
  case hz => exact three_half_le_ez hc hjs
  case hw =>
    rcases Y_eq_profile hc hjs with ⟨h1, h2⟩ | ⟨h1, -, h2, h3⟩
    · left
      rcases ew_one_or hc hjs with h | h
      · linarith
      · exact ⟨h, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  case hX => exact X_eq_profile hc hjs
  case hD => exact (DD_profile hc hjs).1
  case hzw => exact abs_le.2 ⟨by linarith, by linarith⟩
  case hzw' => linarith
  case hbe => unfold Spins.beta₀; linarith
  case hbe1 => unfold Spins.beta₀; linarith
  case hbe2 => unfold Spins.beta₀; linarith
  case hL => exact line_center c j
  case θ0 => exact c1
  case θ1 => linarith
  case θab => exact c6
  case hab =>
    have h1 : max 0 (c.line (eu j + 1) - c.tau) ≤ max 0 (c.line (eu j + 1) + c.tau) :=
      max_le_max le_rfl (by linarith)
    linarith
  case hQ => exact one_le_Q hc
  case hM => linarith

end UniformGap
