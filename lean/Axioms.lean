/-
Checks the axioms behind every theorem of the libraries in this folder. Run it with
`lake env lean Axioms.lean`. It fails if a theorem depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. To see the axioms of a
single theorem, add for example `#print axioms VolumeGap.four_valent_law` at the end.
-/
import Lean
import VolumeGap

open Lean Elab Command

/-- The libraries of this project. -/
def libraries : List Name :=
  [`VolumeGap]

run_cmd do
  let env ← getEnv
  let mut used : NameSet := {}
  for lib in libraries do
    let mut theorems : Nat := 0
    for (module, data) in env.header.moduleNames.zip env.header.moduleData do
      unless module.getRoot == lib do continue
      for name in data.constNames do
        let some info := env.find? name | throwError "{name} is not in the environment"
        if info.isTheorem && !name.isInternalDetail then theorems := theorems + 1
        for ax in ← collectAxioms name do
          used := used.insert ax
          unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
            throwError "{name} depends on the axiom {ax}"
    if theorems == 0 then throwError "no theorem found in {lib}"
    logInfo m!"{lib}: {theorems} theorems"
  logInfo m!"Axioms: {used.toList}"
