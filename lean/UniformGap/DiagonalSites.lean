/-
"A Uniform Volume Gap at Equal Weights", Section 2.2: integer coordinates of a retained site, `u - J = r`,
`J + d = s`, `J - d = t` with `s + t = 2J`, and `D²` in these coordinates.
-/
import UniformGap.DiagonalGamma

namespace UniformGap

open VolumeGap Finset

/-- `D²` at `u - J = r`, `J + d = s`, `J - d = t`. -/
noncomputable def dd (r s t : ℕ) : ℝ :=
  4 * (gam (r / 2) * gam ((r + s + t + 1 : ℕ) / 2) * (gam (s / 2) * gam (t / 2)))

lemma gam_half_nat_pos (n : ℕ) : 0 < gam ((n : ℝ) / 2) := gam_pos (by positivity)

lemma gam_nat_le (n : ℕ) : gam ((n : ℝ) / 2) ≤ gam ((n + 1 : ℕ) / 2) := by
  have := gam_le_half_step (t := (n : ℝ) / 2) (by positivity)
  rwa [← add_div, ← Nat.cast_add_one] at this

lemma gam_nat_succ_le (n : ℕ) : gam ((n + 1 : ℕ) / 2) ≤ Real.pi / 2 * gam ((n : ℝ) / 2) := by
  have := half_step_le n
  rwa [← add_div, ← Nat.cast_add_one] at this

lemma gam_nat_mul (n : ℕ) : gam ((n : ℝ) / 2) * gam ((n + 1 : ℕ) / 2) = (n + 1) / 2 := by
  have := gam_mul_gam_half (t := (n : ℝ) / 2) (by positivity)
  rw [← add_div] at this
  rw [Nat.cast_add_one, this]

lemma dd_pos (r s t : ℕ) : 0 < dd r s t := by
  have := gam_half_nat_pos r
  have := gam_half_nat_pos (r + s + t + 1)
  have := gam_half_nat_pos s
  have := gam_half_nat_pos t
  unfold dd; positivity

/-- The product of two neighbouring `D²`, first link. -/
lemma dd_mul_x (r s t : ℕ) :
    dd (r + 1) (s + 1) t * dd r s (t + 1) = (r + 1) * (r + s + t + 3) * (s + 1) * (t + 1) := by
  have h1 := gam_nat_mul r
  have h2 := gam_nat_mul (r + s + t + 2)
  have h3 := gam_nat_mul s
  have h4 := gam_nat_mul t
  unfold dd
  rw [show r + 1 + (s + 1) + t + 1 = r + s + t + 2 + 1 by ring,
    show r + s + (t + 1) + 1 = r + s + t + 2 by ring]
  calc _ = 16 * (gam ((r : ℝ) / 2) * gam ((r + 1 : ℕ) / 2)) *
        (gam ((r + s + t + 2 : ℕ) / 2) * gam ((r + s + t + 2 + 1 : ℕ) / 2)) *
        (gam ((s : ℝ) / 2) * gam ((s + 1 : ℕ) / 2)) *
        (gam ((t : ℝ) / 2) * gam ((t + 1 : ℕ) / 2)) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; push_cast; ring

/-- The symmetry `d → -d`. -/
lemma dd_swap (r s t : ℕ) : dd r s t = dd r t s := by
  unfold dd
  rw [show r + s + t + 1 = r + t + s + 1 by ring]; ring

variable (c : Spins)

/-- The integer coordinates of a retained site. -/
lemma site_coords {c : Spins} {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    ∃ r s t : ℕ, s + t = c.S ∧ p.1 + p.2 = c.S + 2 * r ∧ p.1 - p.2 = s - t := by
  have h := mem_gridSite.1 hp
  exact ⟨((p.1 + p.2 - c.S) / 2).toNat, ((c.S + p.1 - p.2) / 2).toNat,
    ((c.S - p.1 + p.2) / 2).toNat, by omega, by omega, by omega⟩

lemma eu_of_coords {c : Spins} {p : ℤ × ℤ} {r : ℕ} (h : p.1 + p.2 = c.S + 2 * r) :
    eu p = c.J + r := by
  have h' : (p.1 : ℝ) + p.2 = c.S + 2 * r := by exact_mod_cast h
  unfold eu el ek Spins.J; linarith

lemma ed_of_coords {p : ℤ × ℤ} {s t : ℕ} (h : p.1 - p.2 = s - t) :
    ed p = ((s : ℝ) - t) / 2 := by
  have h' : (p.1 : ℝ) - p.2 = s - t := by exact_mod_cast h
  unfold ed el ek; linarith

lemma J_of_coords {c : Spins} {s t : ℕ} (h : s + t = c.S) : c.J = ((s : ℝ) + t) / 2 := by
  unfold Spins.J; rw [← h]; push_cast; ring

lemma fU_of_coords {c : Spins} {p : ℤ × ℤ} {r s t : ℕ} (hst : s + t = c.S)
    (h : p.1 + p.2 = c.S + 2 * r) :
    c.fU (eu p) = 2 * gam ((r : ℝ) / 2) * gam ((r + s + t + 1 : ℕ) / 2) := by
  unfold Spins.fU
  rw [eu_of_coords h, J_of_coords hst]
  congr 3
  · ring
  · push_cast; ring

lemma gD_of_coords {c : Spins} {p : ℤ × ℤ} {s t : ℕ} (hst : s + t = c.S)
    (h : p.1 - p.2 = s - t) : c.gD (ed p) = 2 * gam ((s : ℝ) / 2) * gam ((t : ℝ) / 2) := by
  unfold Spins.gD
  rw [ed_of_coords h, J_of_coords hst]
  congr 3 <;> ring

lemma Dsq_of_coords {c : Spins} {p : ℤ × ℤ} {r s t : ℕ} (hst : s + t = c.S)
    (h : p.1 + p.2 = c.S + 2 * r) (h' : p.1 - p.2 = s - t) : c.Dsq p = dd r s t := by
  unfold Spins.Dsq
  rw [fU_of_coords hst h, gD_of_coords hst h']; unfold dd; ring

lemma Dsq_pos {c : Spins} {p : ℤ × ℤ} (hp : p ∈ c.sites) : 0 < c.Dsq p := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := site_coords hp
  rw [Dsq_of_coords h1 h2 h3]; exact dd_pos _ _ _

lemma fU_pos {c : Spins} {p : ℤ × ℤ} (hp : p ∈ c.sites) : 0 < c.fU (eu p) := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := site_coords hp
  rw [fU_of_coords h1 h2]
  have := gam_half_nat_pos r
  have := gam_half_nat_pos (r + s + t + 1)
  positivity

lemma gD_pos {c : Spins} {d : ℝ} (h1 : -c.J ≤ d) (h2 : d ≤ c.J) : 0 < c.gD d := by
  have := gam_pos (t := (c.J + d) / 2) (by linarith)
  have := gam_pos (t := (c.J - d) / 2) (by linarith)
  unfold Spins.gD; positivity

/-- `g₀(d)² ≥ h² - d²`. -/
lemma gD_sq_ge {c : Spins} {d : ℝ} (h1 : -c.J ≤ d) (h2 : d ≤ c.J) :
    c.h ^ 2 - d ^ 2 ≤ c.gD d ^ 2 := by
  have h3 := le_gam_sq (t := (c.J + d) / 2) (by linarith)
  have h4 := le_gam_sq (t := (c.J - d) / 2) (by linarith)
  have h5 := mul_le_mul h3 h4 (by linarith) (sq_nonneg _)
  unfold Spins.gD Spins.h
  nlinarith

/-- `ρ²` in the integer coordinates. -/
lemma rho_of_coords {c : Spins} {p : ℤ × ℤ} {r s t : ℕ} (hst : s + t = c.S)
    (h : p.1 + p.2 = c.S + 2 * r) (h' : p.1 - p.2 = s - t) :
    c.rho p = √(((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1)) := by
  have h1 := eu_of_coords h
  have h2 := ed_of_coords h'
  have h3 := J_of_coords hst
  unfold Spins.rho ex ew Spins.h
  unfold eu at h1
  unfold ed at h2
  rw [show el p + 1 + (ek p + 1 / 2) - (c.J + 1 / 2) = r + 1 by linarith,
    show el p + 1 + (ek p + 1 / 2) + (c.J + 1 / 2) = r + s + t + 2 by linarith,
    show el p + 1 - (ek p + 1 / 2) + (c.J + 1 / 2) = s + 1 by linarith,
    show ek p + 1 / 2 + (c.J + 1 / 2) - (el p + 1) + 1 = t + 1 by linarith]

end UniformGap
