# `interior_defect`: the proof

`J : L²(K) → L²(I × (0, π))` is the lift `h ↦ h(s) / √π` (zero outside `K`), `P` the projection to the zero modes, `Q = 1 - P`. The mean on `K` of the zero modes is `A = J* P`, so
`B = 1 - A A* = J* Q J = (Q J)* (Q J)`. No wave transform is used.

1. **Form** (`Defect.lean`). `⟨h, B h⟩ = ‖Q J h‖² = dist (J h, zero modes)²`.
2. **Norm below one** (`Defect.lean`, `DefectLift.lean`). A finite cost gives `Z` with the mean `h` and `‖Z‖ ≤ C ‖h‖`. Then `‖h‖² = ⟨Z, P J h⟩ ≤ C ‖h‖ ‖P J h‖`, so `‖Q J h‖² ≤ (1 - C⁻²) ‖h‖²`.
3. **Compactness, left end** (`DefectLeft.lean`). The mean is compact on the closed range of `H` (`PrescribedMean/LeftComp.lean`), that is `J* Q` is compact. This holds for every measurable `K` in `(0, ∞)`.
4. **Compactness, right end** (`DefectRight.lean`, `DefectMode.lean`, `DefectCompact.lean`). `Q R = 0` for every map `R` into the zero modes, so `Q J = Q (J - R)`: it is enough that `J - R` is small up to
   finitely many functionals, and the domination of `1 - A A*` by a compact operator is not needed. For `f` continuous with support in `[a₀, b₁]` an explicit zero mode `R f` with the leading coefficient
   `f(s) / √π` satisfies `|J f - R f|(s, t) ≤ C sup_r |∫_r^{b₁} w f| · e^{2s} 1_{s ≤ b₁}`. The supremum is at most `ε ‖f‖` plus finitely many of the integrals. This holds for every bounded measurable `K`.
5. **Both ends** (`DefectMain.lean`). `right_defect`, `left_defect_of_cost` (from a finite cost) and `defect`, which uses `PrescribedMean.left_interior`.

## `remaining_cylinder` (Theorem 8.1)

The proof is in `TRANSFORM.md`.
