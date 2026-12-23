# Ancient solutions to the Kähler Ricci flow in Lean 4

[![Lean verification](https://github.com/Riccioverflow/Ancient-Kahler-Ricci-Flow/actions/workflows/lean.yml/badge.svg)](https://github.com/Riccioverflow/Ancient-Kahler-Ricci-Flow/actions/workflows/lean.yml)

A Lean 4 formalization of the **[revised version](https://riccioverflow.github.io/files/research/ancient-solutions-kahler-ricci-flow-revised.pdf)** of Yu Li’s [*Ancient solutions to the Kähler Ricci flow*](https://doi.org/10.2140/gt.2024.28.3257), *Geometry & Topology* **28** (2024), no. 7, 3257–3283.

[Paper → Lean](docs/paper.md) · [Mathematical conventions](docs/scope.md) · [Verification guide](docs/verification.md) · [Axiom audit](Audit.lean)

The main Kähler theorem classifies complete ancient κ-noncollapsed Kähler–Ricci flows with nonnegative holomorphic bisectional curvature. One biholomorphism identifies the flow at every time with a product of a compact Hermitian symmetric factor and complex Euclidean space. The starting hypotheses do not include a uniform curvature bound. The Riemannian classification under weak PIC₂ and Type I allows a finite quotient.

## Read the proofs

The [index](docs/paper.md) links all **35 numbered items** to 70 distinct Lean declarations, their types, and their axiom reports. It includes definitions and remarks. The [expanded definitions](docs/signatures.txt) make the assumptions inside bundled structures inspectable.

| Paper | Lean declaration | Content |
|---|---|---|
| Theorem 1.1 | [`AncientKRF.theorem_1_1`](src/FullKRF/Paper11.lean#L72) | Kähler classification |
| Theorem 1.2 | [`AncientKRF.Paper.theorem_1_2`](src/FullKRF/Paper12.lean#L79) | Riemannian classification |
| Lemma 3.2 | [`AncientKRF.Paper.lemma_3_2_all`](src/FullKRF/ComponentDecay.lean#L96) | Type I estimate |
| Theorem 3.3 | [`AncientKRF.theorem_3_3`](src/KRFRank/Paper33.lean#L45) | Splitting of Kähler κ-solutions |
| Theorem 3.15 | [`AncientKRF.Paper.theorem_3_15`](src/FullKRF/Paper315.lean#L48) | Parabolic comparison, including [mixed derivatives](src/FullKRF/ParabolicChart.lean#L142) |
| Proposition 3.16 | [`AncientKRF.proposition_3_16`](src/FullKRF/Paper11.lean#L46) | Uniform curvature bound |

## Build and audit

Use a fresh Linux checkout with [Elan](https://github.com/leanprover/elan), Node.js 22 or later, Git, Bash, curl, GNU tar, zstd and the usual C build tools. Allow about 40 GiB of free disk space and several hours. The [toolchain](lean-toolchain) fixes Lean 4.36.0. The [Lake manifest](lake-manifest.json) pins all ten packages, including DifferentialGeometry v1.0.0 and Mathlib v4.36.0.

```sh
bash scripts/setup.sh
node scripts/build.mjs
```

The first command fetches the locked dependencies and their upstream caches. The second compiles all local proofs from source in dependency order, runs 74 check files and executes the joint axiom audit. It writes results to `.lake/build/verification/`. The [verification guide](docs/verification.md) explains how to inspect or resume a build and how CI checks every part.

After building, use `lake env lean Example.lean` on a file containing

```lean
import AncientKRF

#check AncientKRF.theorem_1_1
#print axioms AncientKRF.theorem_1_1
#check AncientKRF.Paper.ParabolicChart.mixed_derivatives
```

## What the checks cover

The audited snapshot contains **3,188 proof modules** and **41,151 declaration entries**. The [joint audit](Audit.lean) checks private and generated declarations, including each copy of a shared auxiliary theorem. It rejects local axioms and any transitive dependency outside `propext`, `Classical.choice` and `Quot.sound`. The [paper checks](checks/Paper/Audit.lean) also print 914 types with their axiom dependencies and expand 82 definitions and structures.

Lean verifies the formal statements. The [scope notes](docs/scope.md) explain how they correspond to the revised manuscript, where connectedness is assumed and which conventions enter the estimates.

## Acknowledgments and license

The formalization was developed with AI assistance, including OpenAI Codex. It builds on [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.36.0).

The Lean code and verification tools are released under the [Apache License 2.0](LICENSE). See the [upstream notice](NOTICE) and [attributions](docs/attribution.md). The manuscript is linked separately.
