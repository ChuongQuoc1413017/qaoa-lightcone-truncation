# Early measurement and truncation of QAOA light cones

Code and formal proofs for the paper *Early measurement and truncation of QAOA light cones: exact rules and worst-case error bounds* by Quoc Chuong Nguyen (Duy Tan University), [arXiv:2612.26572](https://arxiv.org/abs/2612.26572).

The paper asks which nodes of a Max-Cut QAOA light cone can be replaced by classical bits without error, and proves worst-case bounds for the error when this is done too early. All theorems, propositions and corollaries are verified in Lean 4. The Python scripts test the stated results on sampled instances and produce the numbers, tables and figures. Numerical tests do not replace the proofs, and they cannot confirm every constant in Theorem 14.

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
The folder `lean/` contains formal proofs of all theorems, propositions and corollaries of the paper, starting from the circuit as a density matrix.

| File | Content |
|---|---|
| `QAOA.lean` | Lemma 1, Lemma 9 (for diagonal unitaries), Theorems 3, 8, 14 and 15 |
| `QAOAMore.lean` | Corollary 4, Proposition 5, Eq. (3), Theorem 6, Corollaries 10 to 12 |
| `QAOASharp.lean` | Proposition 13 |
| `QAOACircuit.lean` | Lemma 2, Lemma 7, the reduced circuit (Lemma 1, Theorem 3), and the random bits of the deletion rule |
| `STATEMENTS.md` | which formal statement belongs to which statement and equation of the paper |
| `axioms.txt` | expected output of the `#print axioms` commands |

Not formalised: Lemma 9 for general unitaries, the remarks on unbiased sampling, and all numerical results. Checked with Lean 4.37.0 and Mathlib v4.37.0 (commit `b19a33d`). The release `v1.0` belongs to the submitted version of the paper.

With [elan](https://github.com/leanprover/elan) installed:
```bash
cd lean
lake exe cache get Mathlib.Analysis.CStarAlgebra.Matrix Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
lake build
```
The first command downloads Lean and the needed part of the prebuilt Mathlib, about 6.5 GB of disk space in total. (Without the two module names it downloads all of Mathlib, about 11.5 GB.) The build itself takes about a minute. `lake-manifest.json` fixes the exact versions of all dependencies.
The commands at the end of each file print the axioms used by each theorem. They should be `propext`, `Classical.choice` and `Quot.sound` only, as in `axioms.txt`. Lean checks the proofs, not that the formal statements say the same as the paper; use `STATEMENTS.md` to compare them.

## Citation
Please cite the paper, [arXiv:2612.26572](https://arxiv.org/abs/2612.26572):
```bibtex
@misc{nguyen2026early,
  title         = {Early measurement and truncation of {QAOA} light cones: exact rules and worst-case error bounds},
  author        = {Nguyen, Quoc Chuong},
  year          = {2026},
  eprint        = {2612.26572},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://arxiv.org/abs/2612.26572}
}
```

## AI disclosure
See the Acknowledgements of the paper.
