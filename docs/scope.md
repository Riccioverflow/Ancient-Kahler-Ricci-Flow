# Mathematical scope

The reference is Yu Li’s [revised manuscript with the revision note](https://riccioverflow.github.io/files/research/ancient-solutions-kahler-ricci-flow-revised.pdf). The page numbers in the [index](paper.md) are the printed numbers in the body of that version. Its PDF has SHA-256

```text
bd81888caeb14a04c8ddf89f3aadbe526a868872941bcc04882eff0370736b1c
```

The index contains seven definitions, fifteen lemmas, seven theorems, two propositions, two corollaries and two remarks. Some items use several declarations. Some proofs establish related claims simultaneously. The index records the mathematical statements, including the changes on the cover sheet. Background citations, open questions and narrative discussion are outside the count. The Lean proofs sometimes take a different route.

## Which version is formalized?

[Theorem 1.1](../src/FullKRF/Paper11.lean#L72) and [Theorem 3.3](../src/KRFRank/Paper33.lean#L45) give an all-time product on the original Kähler manifold. The [revision results](../src/FullKRF/RevisedCover.lean) include simple connectedness and triviality of the deck group. [Theorem 1.2](../src/FullKRF/Paper12.lean#L79) allows a finite quotient in the real case. The argument does not use the withdrawn implication from nonnegative bisectional curvature to weak PIC₂ without the κ hypothesis.

## Manifolds and curvature

* Manifolds are smooth, Hausdorff, second countable and without boundary. The global classification results use the connected-manifold convention. In particular, the noncompact cases of Theorem 3.15 and Proposition 3.16 are understood on connected manifolds. [Lemma 3.2](../src/FullKRF/ComponentDecay.lean#L96) gives a common estimate across components.
* In the Kähler case the real dimension is twice the complex dimension. A smooth parallel orthogonal complex structure acts on the real tangent bundle and squares to minus the identity. Holomorphicity is expressed through the differential. The [flow definitions](../src/KRFExperiment/Flow.lean) specify the curvature convention, time direction, and metric evolution.
* Noncollapsing uses a scalar curvature bound on the entire ball in a single time slice. The Type I bound uses the denominator $1+|t|$ for $t\le 0$. The [proof of Proposition 3.16](../src/FullKRF/Paper11.lean#L46) supplies the uniform curvature bound used later in the classification.

## How to inspect quantitative statements

**Lemma 2.9(ii).** The [mixed convergence declaration](../src/FullKRF/Paper29.lean#L42) uses a single subsequence, limit and family of comparison maps. [MixedBlowdown](../src/FullKRF/RealMixedLimit.lean#L49) describes convergence on compact spatial sets and compact time intervals strictly before time zero.

**Lemmas 3.8–3.11.** The [marked estimates](../src/FullKRF/MarkedEstimates.lean) and [joint matching](../src/FullKRF/JointMatching.lean) retain the same leaves and identifications when comparing periods, homotopy classes and homology maps.

**Theorem 3.15.** For $p=\lfloor\epsilon^{-1}\rfloor$, the spatial and time orders independently range from zero through $p$. This includes both the ordinary and parabolic total-order ranges. The [chart](../src/FullKRF/ParabolicChart.lean#L77) uses one comparison map throughout a closed time interval. [MixedMetricBound](../src/FullKRF/MixedMetricBound.lean#L32) includes derivative witnesses and one-sided endpoint derivatives. The [mixed derivative estimate](../src/FullKRF/ParabolicChart.lean#L142) bounds their summed norms. The [complex structure estimate](../src/FullKRF/ParabolicChart.lean#L132) uses a Hilbert–Schmidt norm in an orthonormal frame.

## Reference

Yu Li, [*Ancient solutions to the Kähler Ricci flow*](https://doi.org/10.2140/gt.2024.28.3257), *Geometry & Topology* **28** (2024), no. 7, 3257–3283. See also [arXiv:2008.06951](https://arxiv.org/abs/2008.06951).
