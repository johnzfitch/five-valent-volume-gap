/-
"What the Three Pairings Measure" (`digammas.tex`): every level has one record.
-/
import ConservedQuantity.ShareMain
import ThreePairings.Levels
import ThreePairings.WaveBase

namespace PairingMeasurements.Record

open ThreePairings

theorem exists_record {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) (i : ℕ) : ∃! r, IsRecordOf S d m dn lam i r := by
  obtain ⟨hS, -, hn, hmn, π, hπ⟩ := hp
  have hpar := (pattern_parity hπ).1
  obtain ⟨r, hr⟩ := ConservedQuantity.Share.exists_record_of d hS hn hpar hmn i
  exact ⟨r, hr, fun r' hr' => ThreePairings.Wave.record_unique hn hpar hr' hr⟩

end PairingMeasurements.Record
