# Archive

These eighteen drafts are superseded. Five papers of 31 December 2026 replace them, with their own numbers for sections and statements. Read and cite those. The drafts stay here for two reasons: the Lean proofs were written against their text, and [`concordance.md`](../concordance.md) says where each of their statements went.

Nothing here is corrected or kept up to date. The texts are those of commit `d31697e`.

| Draft | Replaced by | Lean library |
|---|---|---|
| *The Three-Spin Limit of the Five-Valent Volume Operator*: [`chirality.pdf`](chirality.pdf), [`chirality.tex`](chirality.tex) | [*Growth with the Common Spin*](../common_spin/README.md) | `ThreeSpin` |
| *The Sharp Slope on Every Fixed-Difference Ray*: [`slope.pdf`](slope.pdf), [`slope.tex`](slope.tex) | [*Growth with the Common Spin*](../common_spin/README.md) | `SharpSlope` |
| *The Cost of Lower Degrees in the Five-Spin Problem*: [`layers.pdf`](layers.pdf), [`layers.tex`](layers.tex) | [*Growth with the Common Spin*](../common_spin/README.md) | `LowerDegrees` |
| *Square-Root Growth on the Half-Step Family*: [`growth.pdf`](growth.pdf), [`growth.tex`](growth.tex) | [*The Square-Root Law*](../square_root_law/README.md) | `SquareRootGrowth` |
| *The Crossover for Four Spins of Bounded Diameter*: [`diameter.pdf`](diameter.pdf), [`diameter.tex`](diameter.tex) | [*The Square-Root Law*](../square_root_law/README.md) | `SquareRootGrowth` |
| *The Spectrum on the Half-Strip*: [`strip.pdf`](strip.pdf), [`strip.tex`](strip.tex) | [*The Square-Root Law*](../square_root_law/README.md) | `HalfStrip` |
| *Four Outer Spins at Fixed Differences*: [`patterns.pdf`](patterns.pdf), [`patterns.tex`](patterns.tex) | [*The Square-Root Law*](../square_root_law/README.md) | `FixedDifferences` |
| *Which Angular Modes Reach the Far End?*: [`modes.pdf`](modes.pdf), [`modes.tex`](modes.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `AngularModes` |
| *Harmonic Numbers in the Five-Spin Gap*: [`harmonic.pdf`](harmonic.pdf), [`harmonic.tex`](harmonic.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `HarmonicGap` |
| *Which End Is Free?*: [`ends.pdf`](ends.pdf), [`ends.tex`](ends.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `FreeEnd` |
| *Three Harmonic Numbers*: [`three.pdf`](three.pdf), [`three.tex`](three.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `ThreeHarmonic` |
| *One Equation for the Five-Spin Strip*: [`phase.pdf`](phase.pdf), [`phase.tex`](phase.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `PhaseRule` |
| *Completeness of Separation*: [`complete.pdf`](complete.pdf), [`complete.tex`](complete.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `Separation` |
| *A Crossing at the Bottom of the Strip*: [`crossing.pdf`](crossing.pdf), [`crossing.tex`](crossing.tex) | [*One Phase for the Low Levels*](../one_phase/README.md) | `LevelCrossing` |
| *Hearing the Four Outer Spins*: [`inverse.pdf`](inverse.pdf), [`inverse.tex`](inverse.tex) with [`plot.tex`](plot.tex) | [*Hearing the Spins*](../hearing/README.md) | `HearingSpins` |
| *Six Coefficients of One Level*: [`six.pdf`](six.pdf), [`six.tex`](six.tex) | [*Hearing the Spins*](../hearing/README.md) | `SixCoefficients` |
| *Which Wave at Zero?*: [`masses.pdf`](masses.pdf), [`masses.tex`](masses.tex) | [*Waves at the Ends*](../waves/README.md) | `ZeroWaves` |
| *All the Waves of One End*: [`transform.pdf`](transform.pdf), [`transform.tex`](transform.tex) | [*Waves at the Ends*](../waves/README.md) | `WaveTransform` |

[`statements.md`](../statements.md) has the state of the Lean proofs, statement by statement, with the numbers of the new papers.

**Where the files were.** The texts that now lie in this folder came from `chirality/`, `slope/`, `layers/`, `growth/`, `growth/strip/`, `growth/patterns/`, `growth/patterns/phase/` and `growth/patterns/waves/`, all in `uniform_gap/`. Older notes and the guides in [`lean/`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/README.md) still use those paths. The programs of the drafts are still there, because the new papers use them. Some of them name a `.tex` file in their first line, and that file is now here.
