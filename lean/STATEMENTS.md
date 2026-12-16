# From the paper to the Lean files

Lean checks the proofs. It does not check that a formal statement says the same as the paper. This table is meant for that comparison: each line names the formal statement and says where it differs in form from the text.

## Definitions to read first (all in `QAOA.lean`)
| Paper | Lean |
|---|---|
| link angle J_ab gamma_k | `W k a b`, any symmetric weights that vanish without a link (`Model`); `unitW` for unit weights |
| cost layer, mixer layer | `cost (phase (W k))`, `mixer (β k)` |
| dephasing map | `deph T` |
| L_r | `ball Adj u v r` |
| state after k layers, with extra measurements | `rho W β T E k`: `T k` is measured between cost layer k and mixer k, `E k` right after mixer k |
| cut probability f | `cutProb W β T E p u v`; without extra measurements `T` and `E` are empty |
| sin(min(pi/2, x)) | `arc x` |
| distance to a multiple of t | `near t x` |
| c_w, d_w, l_w | `inner`, `deg`, `nPriv` |
| kappa_k, S_k, C_k, tau_1, Eq. (9) | `kap`, `S`, `C`, `tau1`, `eps` |
| recursions (8) for zeta, omega and the recursion for tau | `Consts` |

## Statements
| Paper | Lean | File | Remarks |
|---|---|---|---|
| Lemma 1 | `support`, `reduced_circuit`, `reduced_mixer` | `QAOA`, `QAOACircuit` | also with extra measurements |
| Lemma 2 | `deferred` | `QAOACircuit` | |
| Theorem 3, first statement | `early_measurement` | `QAOA` | all measurements at once; a node may also be measured later |
| Theorem 3, second statement | `links_after_measurement` | `QAOACircuit` | |
| Corollary 4 | `classical_shell` | `QAOAMore` | `shellProb` is f(s) |
| Proposition 5 | `schedule_correct`, `schedule_width`, `register_upper`, `register_exact` | `QAOAMore` | the schedule is a list of gates; `pw` is defined by path decompositions |
| Eq. (3) | `readout_bound` | `QAOAMore` | |
| Theorem 6 | `exact_decomposition` | `QAOAMore` | `Phi` is the state of the qubits K, `amp` the weight a_xy |
| Lemma 7 | `markov_terms` | `QAOACircuit` | first statement; the second one (Pauli strings) is the identity `deph1_eq` |
| Theorem 8, Eq. (5) | `markov_bound` | `QAOA` | the Markov rule is the measurement of Lemma 7 |
| Theorem 8, Eq. (6) | `deletion_bound`, `deletion_bound'` | `QAOA` | first and second inequality; `deleted_bits` shows that the node is then a random bit |
| Lemma 9 | `arc_lemma` | `QAOA` | diagonal g only; A need not be Hermitian; applied to O - 1/2 |
| Corollary 10 | `markov_le_deletion`, `markov_small` | `QAOAMore` | |
| Corollary 11 | `markov_last_mixer`, `deletion_last_mixer` | `QAOAMore` | |
| Corollary 12 | `cut_fraction` | `QAOAMore` | |
| Proposition 13 | `markov_attained`, `deletion_attained`, `no_smaller_constant`, `markov_small_attained`, `markov_small_sharp` | `QAOASharp` | |
| Theorem 14 | `markov_rule` | `QAOA` | `m w = p - r`; `Consts` fixes the sequences by (8) |
| Theorem 15 | `deletion_rule`, `deleted_bits` | `QAOA`, `QAOACircuit` | `deleted_bits`: the node is not needed after layer s_w |
| Eqs. (11) to (14) and the state bounds of Appendix A | `one_measurement`, `obs_bounds`, `back_cost`, `back_mixer`, `state_tau`, `state_off` | `QAOA` | same constants; `state_tau` uses expectation values instead of trace norms |

Not formalised: Lemma 9 for general unitaries, the remarks on unbiased sampling after Corollaries 4 and 12, and all numerical results.

The axioms used by each main theorem are listed in `axioms.txt`, the output of the `#print axioms` commands at the end of the four files.
