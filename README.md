# Early measurement and truncation of QAOA light cones

Code and formal proofs for the paper *Early measurement and truncation of QAOA light cones: exact rules and worst-case error bounds* by Quoc Chuong Nguyen (Duy Tan University).

The paper asks which nodes of a Max-Cut QAOA light cone can be replaced by classical bits without error, and proves worst-case bounds for the error when this is done too early. The main theorems are verified in Lean 4. The Python scripts test the stated results on sampled instances and produce the numbers, tables and figures. Numerical tests do not replace the proofs, and they cannot confirm every constant in Theorem 14.

## Python
Tested with Python 3.13 and the versions in `requirements.txt`.
```bash
pip install -r requirements.txt
python verify_theorems.py
python registers.py
python usefulness.py
python test_registers.py
```

| Script | What it does | Time on a laptop |
|---|---|---|
| `verify_theorems.py` | tests of the theorems, searches for violations, exact check of the examples that attain the bounds, both figures | about 15 minutes |
| `registers.py` | register sizes at p = 2 and p = 3, regular trees, truncation test on the co-authorship network | about 1 minute |
| `usefulness.py` | errors and bounds at p = 3, ranking of nodes, readout errors, truncation test on a hub graph | about 3 minutes |
| `test_registers.py` | late schedule against all orders; p = 3 schedule run gate by gate | under a minute |

`registers.py` needs two public network files; see `data/README.md`. The expected output of all scripts is in `results/`. All random seeds are fixed, but small numerical differences between library versions are possible.

## Lean
`lean/QAOA.lean` contains Lemma 1, Lemma 9 (for diagonal unitaries) and Theorems 3, 8, 14 and 15, starting from the circuit as a density matrix. Not formalised: Corollary 4, Proposition 5, Theorem 6, Corollaries 10 to 12, Eq. (3) (readout errors) and Proposition 13. Checked with Lean 4.37.0 and Mathlib v4.37.0.

With [elan](https://github.com/leanprover/elan) installed:
```bash
cd lean
lake exe cache get
lake build
```
The first command downloads Lean and the prebuilt Mathlib. This needs about 11.5 GB of free disk space (Lean 3.3 GB, Mathlib 7.6 GB, download cache 0.5 GB). The build itself takes about half a minute. `lake-manifest.json` fixes the exact versions of all dependencies.
The commands at the end of the file print the axioms used by each theorem. They should be `propext`, `Classical.choice` and `Quot.sound` only.

## Citation
Please cite the paper (reference to be added).

## AI disclosure
See the Acknowledgements of the paper.
