# Floating-point tests of the main inequalities

Section 10 of the paper mentions these tests. They are not part of the proof. They need Python 3, NumPy and mpmath.

- `python qrun.py exh 0 1 18` tests all 34,272 assignments with outer spins up to 9 (doubled spins up to 18) that have the pairing of Section 3.3 and a spread below 8H. It takes about 20 seconds and prints its result, which is stored in `exhaustive_results.json`. In 216 of them the invariant space is zero.
- `python qrun.py adv KIND LOG10B SEED SECONDS` looks for counterexamples among larger spins, with `KIND` one of `half`, `eq` and `int`. `adversarial_results.json` has the 24 runs, with 454,491 assignments together. Each run has a time limit, so the number of assignments depends on the computer.

For each inequality `tot` has the largest ratio of the side that should be smaller to the other side, and `wh` the spins `J, p1, p, p3, p0` where it occurred. No ratio is larger than 1.

`uni.py` has the multipliers of the paper, `quant.py` the inequalities with the printed constants, and `uhunt.py` the search.
