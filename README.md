# Lieb’s permanental dominance conjecture for immanants in Lean 4

[![Build and verify](https://github.com/tkunisky/lean-lieb/actions/workflows/build.yml/badge.svg)](https://github.com/tkunisky/lean-lieb/actions/workflows/build.yml)
[![Comparators](https://github.com/tkunisky/lean-lieb/actions/workflows/comparators.yml/badge.svg)](https://github.com/tkunisky/lean-lieb/actions/workflows/comparators.yml)

For every $n \ge 1$, complex Hermitian positive semidefinite matrix $A$ of order $n$, and partition $\lambda \vdash n$, the normalized immanant and the permanent are real and satisfy

$$
\frac{1}{\chi^\lambda(e)}
  \sum_{\sigma \in S_n} \chi^\lambda(\sigma) \prod_{i=1}^n A_{i,\sigma(i)}
  \le \mathrm{per}(A).
$$

Here $\chi^\lambda$ is the irreducible character of the symmetric group indexed by $\lambda$.
The [theorem](LiebAll/Frozen/Dominance.lean) uses the original definitions of the [Young symmetrizer](Lieb/Frozen/YoungSymmetrizer.lean), [character](Lieb/Frozen/SpechtChar.lean) and [normalized immanant](Lieb/Frozen/NormImmanant.lean).
Only the lower bound on $n$ changes from the [earlier statement](Lieb/Frozen/DominanceLargeOrder.lean).

```lean
import LiebAll.Frozen.Dominance

#check Lieb.normImmanant_le_permanent
#print axioms Lieb.normImmanant_le_permanent
```

The result concerns immanants for the full symmetric group.
The version of the conjecture for arbitrary subgroups is a separate question that we do not resolve.

The [all-orders paper](paper/paper-all-orders.pdf) gives the proof, with links to the corresponding Lean declarations.
In Section 11 (“Orchestrator’s notes”), I (Dmitriy Kunisky) describe how AI agents found and formalized the proof and report the resources they used.
The [LaTeX source](paper/paper-all-orders.tex) and a [description of the two paper versions](paper/README.md) are in the same directory.
The [original paper](paper/paper.pdf) treats the earlier partial results.
[Release v1.0.0](https://github.com/tkunisky/lean-lieb/releases/tag/v1.0.0) preserves the paper, its formalization and the 237 rational certificates used for its finite results.

## Build and check

The project pins [Lean 4.34.1](lean-toolchain) and [Mathlib at `d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
The [Lake manifest](lake-manifest.json) pins the transitive dependencies.
With elan installed, run these commands in this directory.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean scripts/AxiomsAudit.lean > .lake/axioms.log
python3 scripts/check_axioms.py .lake/axioms.log scripts/AxiomsAudit.lean
```

The finite calculations are part of the Lean proof.
Some files take several minutes and several gigabytes of memory to check.
A full build can take hours.
Use `LEAN_NUM_THREADS=1` to reduce peak memory use.
The Python script checks Lean’s axiom reports against the list `propext`, `Classical.choice`, `Quot.sound`.
The all-orders proof needs no external numerical files or solvers.
The [certificate verifiers](certificates/README.md) reproduce parts of the earlier paper.

### Compare the statements and proofs

The [challenge](LiebChallenges/Challenge.lean) defines the mathematical objects using only Mathlib and states the all-orders theorem and four earlier theorems.
Its five deliberate `sorry` proofs are confined to the challenge.
The [solution](LiebChallenges/Solution.lean) proves each statement by applying the corresponding library theorem.

```sh
python3 scripts/build_challenge.py --check
LEAN_NUM_THREADS=2 lake build LiebChallenges
scripts/verify_comparator.sh
```

The last command uses [Comparator](https://github.com/leanprover/comparator) and the independent [NanoDa kernel](https://github.com/robsimmons/nanoda_lib).
It requires `landrun` and `nanoda_bin` on the path or the environment variables `COMPARATOR_LANDRUN` and `COMPARATOR_NANODA`.
See the [workflow](.github/workflows/comparators.yml) for the tool versions and setup.

## Guide to the proof

The original library `Lieb` supplies the representation theory and several reduction and comparison lemmas.
The proof for all orders is in `LiebAll`.
Start with [Dominance](LiebAll/Assembly/Dominance.lean) and the [case split](LiebAll/Assembly/Finish.lean).

1. [Reduction](LiebAll/Assembly/Reduction.lean) turns a counterexample into a correlation matrix and a maximizing partition of least height.
   The [rank bound](LiebAll/Rank/Eleven.lean) and the shape of this partition force its height to be at least twelve and its order to be at least 144.
2. [Width](LiebAll/Assembly/Width.lean) bounds the first row.
   [Certificates](LiebAll/Assembly/Certificates.lean) matches the verified integer weights with the regions needed in this argument.
3. [Permanent](LiebAll/Assembly/Permanent.lean) combines several lower bounds for the permanent.
   The upper bound for the immanant uses [signed cycle sums](LiebAll/Bounds/Signed.lean) and [tableau estimates](LiebAll/Tableau/Bridge.lean).
4. The comparison splits into [orders 144–528](LiebAll/Assembly/Small.lean), [529–960](LiebAll/Assembly/Permanent.lean), and [961 onward](LiebAll/Assembly/Infinite.lean).
   From [order 6400](LiebAll/Assembly/Threshold.lean) onward the original width estimate suffices.

## Errata and deviations

The [comparison with the first paper](docs/ERRATA-AND-DEVIATIONS.md) records three changes in scope and proof method and no errata.

## Citation and license

See [CITATION.cff](CITATION.cff) for citation metadata.
Please specify the release or commit you used.

All Lean source files, verification scripts, and certificate archives are released under the Apache 2.0 license ([`LICENSE`](LICENSE)).
Both the [original manuscript](paper/paper.pdf) and the [all-orders manuscript](paper/paper-all-orders.pdf) are copyright Dmitriy Kunisky (2026) and are available under CC BY 4.0.
