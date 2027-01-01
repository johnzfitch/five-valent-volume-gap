# Scripts that wrote the tables

Several Lean files contain large tables: certificates that the kernel checks. These scripts wrote them. They are kept as a record
and **no proof depends on them**: the kernel checks each table, wherever it came from. The scripts are as they were used, with fixed
paths and intermediate files that are not included, so they are not meant to run as they stand.

| Folder | Tables |
|---|---|
| `VolumeGap` | `BoundedLegsKernel1` to `11`: three bounded legs (Theorem 7.3), from `blk_…`; `SmallRangeKernel1` to `83`: all spins at most 19 (Theorem 6.1 (h)), from `sr_…` (`sr_cnt5.cpp` counts the work, `sr_gen.py` and `sr_patch.py` divide it into files, `sr_em4.cpp` runs the same integer elimination outside Lean) |
| `SharpHalfGap` | `CrossUp0` to `5`, `CrossDn0` to `5`: the crossing at `M = 10844` |
| `ThreeSpin` | `ShellsTab`, `ShellsKernel…`: smallest spin at most 20 |
| `SharpSlope` | `SmallTab`, `SmallKernel…`: the 11 270 triples; `LaterKernel…`: the later steps |
| `LowerDegrees` | `DiskKernelLow…`, `DiskLower`: the constant `2.471 < ℰ₁ < 2.485` |
| `SquareRootGrowth` | `CertTab…`, `CertRun…`: the trial function for `3.137237` |
| `HalfStrip` | `NumberTab…`, `NumberRun…`, `Number`: the trial function below `3.09`; `number.py` runs as it stands |
| `LevelCrossing` | `Wide`, `Run…`, `Data`, `Inverse`: the crossing, `python cross_cert.py FOLDER` writes them |

`correspondence.py` in this folder is different: it runs as it stands, and writes the `CORRESPONDENCE.md` of each library from
`../COVERAGE.md` and the Lean sources (`python -X utf8 generators/correspondence.py`, from `lean/`).
