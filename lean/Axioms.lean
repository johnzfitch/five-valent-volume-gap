/-
Checks the axioms behind every theorem of the libraries in this folder. Run it with
`lake env lean Axioms.lean`. It fails if a theorem depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. To see the axioms of a
single theorem, add for example `#print axioms VolumeGap.four_valent_law` at the end.

There are two tests. The first asks Lean for the axioms of each declaration. The second does not trust the
lists that Lean stores in the compiled files: it walks through everything that the libraries use, down to
the foundations of Mathlib, and looks for axioms on the way.
-/
import Lean
import VolumeGap
import UniformGap
import SharpHalfGap
import ThreeSpin
import SharpSlope
import LowerDegrees
import SquareRootGrowth
import SixCoefficients
import TwoReflections
import ThreePairings
import ConservedQuantity
import PairingMeasurements
import HalfStrip
import FixedDifferences
import ZeroWaves
import HarmonicGap
import AngularModes
import FreeEnd
import PhaseRule
import Separation
import ThreeHarmonic
import PrescribedMean
import WaveTransform
import HearingSpins
import LevelCrossing
import Papers

open Lean Elab Command

/-- The libraries of this project. -/
def libraries : List Name :=
  [`VolumeGap, `SharpHalfGap, `UniformGap, `ThreeSpin, `SharpSlope, `LowerDegrees, `SquareRootGrowth,
    `SixCoefficients, `TwoReflections, `ThreePairings, `ConservedQuantity, `PairingMeasurements, `HalfStrip, `FixedDifferences,
    `ZeroWaves, `HarmonicGap, `AngularModes, `FreeEnd, `PhaseRule, `Separation, `ThreeHarmonic,
    `PrescribedMean, `HearingSpins, `LevelCrossing, `WaveTransform, `Papers]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Everything that the constants in `todo` use, directly or not; returns the axioms, the number of
constants visited, and the constants that are used but were not found. -/
partial def reachableAxioms (env : Environment) (todo : Array Name) (seen : Std.HashSet Name)
    (axs : Array Name) : Array Name × Nat × Array Name := Id.run do
  let mut todo := todo
  let mut seen := seen
  let mut axs := axs
  let mut missing := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | missing := missing.push c; continue
    if let .axiomInfo _ := info then axs := axs.push c
    let mut next := info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then next := next ++ v.getUsedConstants
    if let .inductInfo v := info then next := next ++ v.ctors.toArray
    for d in next do
      unless seen.contains d do todo := todo.push d
  return (axs, seen.size, missing)

run_cmd do
  let env ← getEnv
  let mut used : NameSet := {}
  let mut all : Array Name := #[]
  for lib in libraries do
    let mut theorems : Nat := 0
    for (module, data) in env.header.moduleNames.zip env.header.moduleData do
      unless module.getRoot == lib do continue
      for name in data.constNames do
        let some info := env.find? name | throwError "{name} is not in the environment"
        all := all.push name
        if info.isTheorem && !name.isInternalDetail then theorems := theorems + 1
        for ax in ← collectAxioms name do
          used := used.insert ax
          unless allowed.contains ax do
            throwError "{name} depends on the axiom {ax}"
    if theorems == 0 then throwError "no theorem found in {lib}"
    logInfo m!"{lib}: {theorems} theorems"
  logInfo m!"Axioms: {used.toList}"
  let (axs, n, missing) := reachableAxioms env all {} #[]
  unless missing.isEmpty do throwError "used but not found: {missing.toList}"
  for ax in axs do
    unless allowed.contains ax do throwError "the libraries use the axiom {ax}"
  logInfo m!"Independent walk through {n} declarations: axioms {axs.toList}"
