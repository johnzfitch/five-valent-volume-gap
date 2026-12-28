# Lean proofs for *The Volume Gap at Five-Valent Vertices*

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper in this repository. They were
written by Anthropic's Claude, through Claude Code, in December 2026.

| Library | What is proved |
|---|---|
| [`VolumeGap`](VolumeGap/README.md) | a beginning, for the explicit matrices of the paper: the sharp four-valent law (Theorem 3.1), the gap for one triple product (Theorem 5.4) and the recoupling grid with one of its identities. That these matrices are the volume operator is not proved, and the other theorems are not formalized |

In each library `README.md` lists the results of the paper with their Lean names, says where the formal
statement differs from the paper, and names what is not formalized. `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), which fetches the Lean version named in `lean-toolchain`. Then, in this folder:

```sh
lake exe cache get          # downloads the compiled Mathlib
lake build                  # checks every proof
lake env lean Axioms.lean   # fails if a theorem uses more than Lean's three standard axioms
```

There is no `sorry`, and no check is delegated to compiled code.

## License

MIT, like the other code in this repository. See [`LICENSE`](../LICENSE).
