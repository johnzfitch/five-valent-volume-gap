/-
"The Spectrum on the Half-Strip", Section "A convergent family of upper bounds": the certificate from successful runs of the program `pcell`.
The two proofs are those of `SquareRootGrowth.CertNorm`, with the hypothesis `Sound` for a cell and the bound `309/100`.
-/
import HalfStrip.NumberSound
import SquareRootGrowth.CertNorm

namespace HalfStrip.Number

open SquareRootGrowth SquareRootGrowth.Cert MeasureTheory Set Filter Topology Finset

/-- what a run of the program on a cell gives -/
def GoodP (U l N : ℕ) (c : Cl) : Prop := Sound U c.a c.h l c.M c.K c.T ∧ c.T.length ≤ N

/-- **The two norms, from below and from above.** -/
theorem energy {U l N : ℕ} (hU : 0 < U) (hl : 0 < l) : ∀ {b : ℕ} (L : List Cl), Ch b L → 0 < b → b ≤ U → (∀ c ∈ L, GoodP U l N c) →
    IntegrableOn (fun p => TF U N L p ^ 2) (tail (sg U b)) ∧ IntegrableOn (fun p => stripOp (√2) (TF U N L) p ^ 2) (tail (sg U b)) ∧
      Real.pi / 2 * (eM L / l) ≤ ∫ p in tail (sg U b), TF U N L p ^ 2 ∧
      ∫ p in tail (sg U b), stripOp (√2) (TF U N L) p ^ 2 ≤ Real.pi / 2 * (eK L / (64 * (U : ℝ) ^ 4 * l))
  | b, [], _, _, _, _ => by
    have h0 : TF U N [] = fun _ => 0 := by funext p; simp [TF, md]
    have h1 : stripOp (√2) (TF U N []) = fun _ => 0 := by rw [h0]; funext p; simp [stripOp]
    rw [h1, h0]; simp [eM, eK]
  | b, c :: r, h, hb0, hb, hg => by
    obtain ⟨ha, hh, hab, hr, _⟩ := h
    have hU' : (0 : ℝ) < U := by exact_mod_cast hU
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have ha' : (0 : ℝ) < c.a := by exact_mod_cast ha
    have hh' : (0 : ℝ) < c.h := by exact_mod_cast hh
    have hb' : (b : ℝ) = c.a + c.h := by exact_mod_cast hab.symm
    have hpi : 0 < Real.pi / 2 := by have := Real.pi_pos; positivity
    have hbU : (b : ℝ) ≤ U := by exact_mod_cast hb
    obtain ⟨i1, i2, i3, i4⟩ := energy (l := l) hU hl r hr ha (by omega) fun c' hc => hg c' (List.mem_cons_of_mem _ hc)
    obtain ⟨hcell, hlen⟩ := hg c List.mem_cons_self
    obtain ⟨f, g, m, q, hf, hgg, hm, hq, hM, hK⟩ := hcell
    have hle : sg U b ≤ sg U c.a := by
      unfold sg; exact Real.log_le_log (by rw [hb']; positivity) (by rw [hb']; gcongr; linarith)
    have hs0 : 0 ≤ sg U b := Real.log_nonneg (by rw [le_div_iff₀ (by rw [hb']; positivity)]; linarith)
    -- the function on the cell and beyond
    have e1 : ∀ s, sg U b < s → s < sg U c.a → ∀ t, TF U N (c :: r) (s, t) = cF U c.a c.h f (s, t) := by
      intro s _ h2 t
      have hz : (c.a : ℝ) < zz U s := (lt_zz hU' ha').2 h2
      have : ∀ n, md (c :: r) n (zz U s) = pv (c.T.getD n []) ((zz U s - c.a) / c.h) := fun n => ite_eq_right (not_le.2 hz)
      unfold TF cF
      simp only [this]
      rw [hf, ← ser_sum _ _ N _ hlen]
      have hx : (c.a : ℝ) + c.h * ((zz U s - c.a) / c.h) = zz U s := by field_simp; ring
      rw [hx]
    have e2 : ∀ s, sg U c.a < s → ∀ t, TF U N (c :: r) (s, t) = TF U N r (s, t) := by
      intro s h2 t
      have hz : zz U s < c.a := (zz_lt hU' ha').2 h2
      have : ∀ n, md (c :: r) n (zz U s) = md r n (zz U s) := fun n => ite_eq_left hz.le
      unfold TF; simp only [this]
    have o1 : ∀ s, sg U b < s → s < sg U c.a → ∀ t, stripOp (√2) (TF U N (c :: r)) (s, t) =
        zz U s / (8 * U ^ 2 * c.h) * ser (cn t) g ((zz U s - c.a) / c.h) := by
      intro s h1 h2 t
      rw [stripOp_congr (√2) (G := cF U c.a c.h f) (by
        filter_upwards [Ioo_mem_nhds h1 h2] with s' hs' using e1 s' hs'.1 hs'.2) t]
      exact stripOp_cell hU' hh' hf hgg (hs0.trans_lt h1) t
    have o2 : ∀ s, sg U c.a < s → ∀ t, stripOp (√2) (TF U N (c :: r)) (s, t) = stripOp (√2) (TF U N r) (s, t) :=
      fun s h2 t => stripOp_congr (√2) (by filter_upwards [Ioi_mem_nhds h2] with s' hs' using e2 s' hs') t
    have hxz : ∀ s, (c.a : ℝ) + c.h * ((zz U s - c.a) / c.h) = zz U s := fun s => by field_simp; ring
    -- the cell
    obtain ⟨c1, c2⟩ := cell_energy ortho_sn (κ := 1) hU' ha' hh' f m (ρ := fun s => zz U s ^ 3) ((continuous_zz U).pow 3)
      fun s => by rw [hm, hxz]; ring
    obtain ⟨d1, d2⟩ := cell_energy ortho_cn (κ := (1 / (8 * (U : ℝ) ^ 2 * c.h)) ^ 2) hU' ha' hh' g q
      (ρ := fun s => zz U s / (8 * U ^ 2 * c.h)) ((continuous_zz U).div_const _) fun s => by rw [hq, hxz]; ring
    rw [← hb'] at c1 c2 d1 d2
    have k1 : EqOn (fun p : ℝ × ℝ => (zz U p.1 ^ 3 * ser (sn p.2) f ((zz U p.1 - c.a) / c.h)) ^ 2)
        (fun p => TF U N (c :: r) p ^ 2) (box (sg U b) (sg U c.a)) := fun p hp => by
      change _ = TF U N (c :: r) (p.1, p.2) ^ 2
      rw [e1 p.1 hp.1.1 hp.1.2]; rfl
    have k2 : EqOn (fun p : ℝ × ℝ => (zz U p.1 / (8 * U ^ 2 * c.h) * ser (cn p.2) g ((zz U p.1 - c.a) / c.h)) ^ 2)
        (fun p => stripOp (√2) (TF U N (c :: r)) p ^ 2) (box (sg U b) (sg U c.a)) := fun p hp => by
      change _ = stripOp (√2) (TF U N (c :: r)) (p.1, p.2) ^ 2
      rw [o1 p.1 hp.1.1 hp.1.2]
    have k3 : EqOn (fun p => TF U N r p ^ 2) (fun p => TF U N (c :: r) p ^ 2) (tail (sg U c.a)) := fun p hp => by
      change _ = TF U N (c :: r) (p.1, p.2) ^ 2
      rw [e2 p.1 hp.1]
    have k4 : EqOn (fun p => stripOp (√2) (TF U N r) p ^ 2) (fun p => stripOp (√2) (TF U N (c :: r)) p ^ 2) (tail (sg U c.a)) :=
      fun p hp => by
        change _ = stripOp (√2) (TF U N (c :: r)) (p.1, p.2) ^ 2
        rw [o2 p.1 hp.1]
    have mb := meas_box (sg U b) (sg U c.a)
    have mt := meas_tail (sg U c.a)
    obtain ⟨s1, s2⟩ := split hle (c1.congr_fun k1 mb) (i1.congr_fun k3 mt)
    obtain ⟨s3, s4⟩ := split hle (d1.congr_fun k2 mb) (i2.congr_fun k4 mt)
    refine ⟨s1, s3, ?_, ?_⟩
    · rw [s2, ← setIntegral_congr_fun mb k1, ← setIntegral_congr_fun mt k3, c2]
      have p1 : Real.pi / 2 * (c.h * c.M / l) ≤ Real.pi / 2 * (1 * (c.h * pJ m 1 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpi.le
        rw [one_mul, div_le_iff₀ hl']
        calc (c.h : ℝ) * c.M ≤ c.h * (l * pJ m 1 1) := mul_le_mul_of_nonneg_left hM hh'.le
          _ = _ := by ring
      have p2 : Real.pi / 2 * (eM (c :: r) / l) = Real.pi / 2 * (c.h * c.M / l) + Real.pi / 2 * (eM r / l) := by
        rw [eM]; ring
      rw [p2]; exact add_le_add p1 i3
    · rw [s4, ← setIntegral_congr_fun mb k2, ← setIntegral_congr_fun mt k4, d2]
      have p1 : Real.pi / 2 * ((1 / (8 * (U : ℝ) ^ 2 * c.h)) ^ 2 * (c.h * pJ q 1 1)) ≤
          Real.pi / 2 * (c.K / c.h / (64 * (U : ℝ) ^ 4 * l)) := by
        refine mul_le_mul_of_nonneg_left ?_ hpi.le
        have e : (1 / (8 * (U : ℝ) ^ 2 * c.h)) ^ 2 * (c.h * pJ q 1 1) =
            l * pJ q 1 1 / c.h / (64 * (U : ℝ) ^ 4 * l) := by field_simp; ring
        rw [e]; gcongr
      have p2 : Real.pi / 2 * (eK (c :: r) / (64 * (U : ℝ) ^ 4 * l)) =
          Real.pi / 2 * (c.K / c.h / (64 * (U : ℝ) ^ 4 * l)) + Real.pi / 2 * (eK r / (64 * (U : ℝ) ^ 4 * l)) := by
        rw [eK]; ring
      rw [p2]; exact add_le_add p1 i4

/-- **The certificate from the runs of the program.** -/
theorem certificate {U l N z₀ : ℕ} {c : Cl} {r : List Cl} (hU : 0 < U) (hl : 0 < l) (hz : 0 < z₀) (h : Ch U (c :: r))
    (h1 : ∀ n, pv (c.T.getD n []) 1 = 0) (hmin : ∀ d ∈ c :: r, z₀ ≤ d.a) (hg : ∀ d ∈ c :: r, GoodP U l N d)
    (hpos : 0 < eM (c :: r)) (hK : 4 * (eK (c :: r) / (64 * (U : ℝ) ^ 4)) < (309 / 100) ^ 2 * eM (c :: r)) :
    ∃ F, IsTrial F ∧ 2 * stripNorm (stripOp (√2) F) / stripNorm F < 309 / 100 := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hz' : (0 : ℝ) < z₀ := by exact_mod_cast hz
  obtain ⟨_, _, e1, e2⟩ := energy (l := l) (N := N) hU hl (c :: r) h hU le_rfl hg
  have hs : sg U U = 0 := by unfold sg; rw [div_self hU'.ne', Real.log_one]
  rw [hs] at e1 e2
  have hB : 0 < Real.pi / 2 * (eM (c :: r) / l) := by have := Real.pi_pos; positivity
  refine ⟨TF U N (c :: r), ⟨TF_contDiff h, ⟨sg U z₀, fun s t hs _ _ => ?_⟩, fun t _ _ => ?_, fun s _ => ?_, ?_⟩, ?_⟩
  · have : zz U s ≤ z₀ := by
      by_contra h2; exact absurd ((lt_zz hU' hz').1 (not_le.1 h2)) (not_lt.2 hs)
    have h3 : ∀ n, md (c :: r) n (zz U s) = 0 := md_zero fun d hd => this.trans (by exact_mod_cast hmin d hd)
    unfold TF; simp [h3]
  · obtain ⟨ha, hh, hab, _⟩ := h
    have hh' : (0 : ℝ) < c.h := by exact_mod_cast hh
    have hz0 : zz U 0 = c.a + c.h := by unfold zz; simp; exact_mod_cast hab.symm
    have h3 : ∀ n, md (c :: r) n (zz U 0) = 0 := fun n => by
      have : md (c :: r) n (zz U 0) = lc c n (zz U 0) := ite_eq_right (by rw [hz0]; linarith)
      rw [this, lc, hz0, show ((c.a : ℝ) + c.h - c.a) / c.h = 1 by field_simp; ring, h1]
    unfold TF; simp only [h3]; simp
  · have : ∀ n, sn 0 n = 0 := fun n => by simp [sn]
    unfold TF; simp [this]
  · by_contra hne
    push Not at hne
    have : ∫ p in tail 0, TF U N (c :: r) p ^ 2 = 0 := by
      rw [setIntegral_congr_fun (g := fun _ => 0) (meas_tail 0) fun p hp => ?_]
      · simp
      · have := hne p.1 p.2 hp.1 hp.2.1 hp.2.2
        simp only [Prod.mk.eta] at this
        simp [this]
    rw [this] at e1; linarith
  · set A := Real.pi / 2 * (eK (c :: r) / (64 * (U : ℝ) ^ 4 * l)) with hA
    set B := Real.pi / 2 * (eM (c :: r) / l) with hBd
    have n1 : stripNorm (stripOp (√2) (TF U N (c :: r))) ≤ √A := Real.sqrt_le_sqrt e2
    have n2 : √B ≤ stripNorm (TF U N (c :: r)) := Real.sqrt_le_sqrt e1
    have hB' : 0 < √B := Real.sqrt_pos.2 hB
    have hAB : 4 * A < (309 / 100) ^ 2 * B := by
      have hc : 0 < Real.pi / 2 / l := by have := Real.pi_pos; positivity
      have := mul_lt_mul_of_pos_left hK hc
      rw [hA, hBd]
      calc _ = Real.pi / 2 / l * (4 * (eK (c :: r) / (64 * (U : ℝ) ^ 4))) := by field_simp
        _ < _ := this
        _ = _ := by ring
    have n3 : 2 * √A < 309 / 100 * √B := by
      rw [mul_sqrt' (by norm_num), mul_sqrt' (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact Real.sqrt_lt_sqrt_iff_of_pos (by positivity) |>.2 hAB
    rw [div_lt_iff₀ (hB'.trans_le n2)]
    nlinarith

end HalfStrip.Number
