# Early measurement and truncation of QAOA light cones

Code for the paper *Early measurement and truncation of QAOA light cones: exact rules and worst-case error bounds* by Quoc Chuong Nguyen (Duy Tan University).

The paper asks which nodes of a Max-Cut QAOA light cone can be replaced by classical bits without error, and proves worst-case bounds for the error when this is done too early. The scripts check every statement numerically and reproduce the tables and figures. They do not replace the proofs.

## Run
```bash
pip install -r requirements.txt
python verify_theorems.py
python registers.py
```

| Script | What it does | Time on a laptop |
|---|---|---|
| `verify_theorems.py` | checks of all theorems, searches for violations, exact check of the examples that attain the bounds, Figures 1 and 2 | about 15 minutes |
| `registers.py` | register sizes (Table 1), regular trees (Table 2), truncation test on the co-authorship network | under a minute |

`registers.py` needs two public network files for the full Table 1; see `data/README.md`. The expected output of both scripts is in `results/`. All random seeds are fixed, but small numerical differences between library versions are possible.

## Citation
Please cite the paper (arXiv number to be added).

## AI disclosure
The original idea of this work, including the two questions in the introduction, belongs to the authors. We used Claude Opus 5.5 (developed by Anthropic) interactively and collaboratively to provide proof ideas and strategies, which we verified and refined. This tool was also used to assist in sketching figures, verifying code, and improving the overall presentation and readability of the manuscript. We take full responsibility for the results we have.
