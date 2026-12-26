# Ordered Ramsey numbers of a three-vertex star versus alternating paths

Lean proof and check programs for the note of the same title.
For a plain-language explanation of the proof, see [WALKTHROUGH.md](WALKTHROUGH.md).

S_3^sc is the star on three ordered vertices centered at the smallest one, and R_ord is the ordered Ramsey number. P_b^alt visits 1, b, 2, b-1, ..., and P_b^ralt is its mirror image.

- R_ord(S_3^sc, P_b^alt)  = b + floor(1/2 + sqrt(b))   for b >= 2
- R_ord(S_3^sc, P_b^ralt) = b + floor(1/2 + sqrt(b-1)) for b >= 1

## Lean proof (`lean/`)

Lean 4.36.0 with Mathlib v4.36.0. The build prints the axioms used: `propext`, `Classical.choice`, `Quot.sound`.

    cd lean && lake exe cache get && lake build

The definitions and the four final theorems (`ordRamsey_star_alt`, `ordRamsey_star_revAlt`, `alt_path_form`, `revAlt_path_form`) are in `OrdRam/Main.lean`.

## Checks (`check/`)

Run these inside `check/`. The first three do not use the proof.

- `bf_definition.c` goes through all colorings without a red S_3^sc for 2 <= N <= 9, straight from the definition.
  `cc -O2 -o bf bf_definition.c -lm && ./bf`
- `published_rows.py` compares the formulas with the 64 values in the first rows of Tables 4, 7, 12 and 13 of arXiv:2604.16188.
  `python3 published_rows.py`
- `sat.py` checks both formulas from the definition with the SAT solver CaDiCaL that ships with Lean 4.36.0. They hold for 2 <= b <= 20 (`sat.log`, `sat2.log`; `?` marks a time limit for larger b, where only the lower bound was confirmed).
  `python3 sat.py 2 20`
- `lower.c` computes the longest blue paths of the explicit colorings of the proof and prints only failures.
  `cc -O2 -o lower lower.c && ./lower 120`

## Licence

Code: Apache 2.0 (`LICENSE`). The note: CC BY 4.0. Tools used, including AI, are disclosed in the note.
