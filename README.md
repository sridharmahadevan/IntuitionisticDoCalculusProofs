# IntuitionisticDoCalculusProofs

Lean 4 formalization accompanying the paper:

- Sridhar Mahadevan, [*Intuitionistic j-Do-Calculus in Topos Causal Models*](https://arxiv.org/abs/2510.17944), arXiv:2510.17944, 2025.

This repository packages the Lean verification of the core theorem schema behind
the paper's internal-logic presentation of `j`-do-calculus. It formalizes the
site/topology semantics of local truth, the Grothendieck-to-Lawvere--Tierney
bridge, the three `j`-do rules, a finite-support probabilistic semantics using
`PMF`, and the RN+Kan reweighting bridge for absolutely continuous
interventional laws.

## Repository layout

- `IntuitionisticDoCalculus/Sites.lean`
  Grothendieck sites and the sieve-valued presheaf subobject classifier.
- `IntuitionisticDoCalculus/LawvereTierney.lean`
  Lawvere--Tierney topologies, `j`-stable truth, `j`-closed formulas, and the
  induced closure operator on sieves.
- `IntuitionisticDoCalculus/JDoCalculus.lean`
  Lean statements and proofs of the three `j`-do-calculus rules.
- `IntuitionisticDoCalculus/Probabilistic.lean`
  Finite-support probabilistic semantics for kernels, intervention policies,
  and probabilistic forms of Rules 1--3 using `PMF`.
- `IntuitionisticDoCalculus/RNKan.lean`
  Radon--Nikodym density recovery and reweighted expectation identities for
  absolutely continuous interventional laws.
- `lean-verification.tex`
  Short TeX supplement summarizing the paper-to-Lean map.
- `lean-verification.pdf`
  Compiled version of the verification supplement.

## Verified results

The current formalization covers the following manuscript-aligned results:

- `grothendieckToLawvereTierney`
- `JStable`
- `JClosed`
- `J1`, `J2`, `J3`
- `rule1_insertionDeletionObservations`
- `rule2_actionObservationExchange`
- `rule3_insertionDeletionActions`
- `doIntervention`, `observeValue`, `CondIndepGiven`
- `rule1_probabilistic`, `rule2_probabilistic`, `rule3_probabilistic`
- `differentialCausalDensity`
- `interventionalLaw_eq_withDensity`
- `interventionalExpectation_eq_lintegral_density`
- `identityLawvereTierney`, `jStable_identity_iff`, `J1_identity`, `J2_identity`, `J3_identity`

## Build

From the repository root:

```bash
lake update
lake build IntuitionisticDoCalculus
```

To rebuild the TeX supplement:

```bash
lualatex -interaction=nonstopmode -halt-on-error lean-verification.tex
lualatex -interaction=nonstopmode -halt-on-error lean-verification.tex
```

## Scope

This repository is intended as a focused formal companion to the paper, not as
an exhaustive formalization of every construction mentioned there.

Included:

- site/topology and Heyting-algebra semantics of local truth,
- the three `j`-do rules in the internal-logic setting,
- a finite-support probabilistic kernel semantics,
- the RN+Kan bridge for absolutely continuous interventional laws,
- classical specialization through the identity topology.

Not yet included:

- the full internal distribution monad and co-Kleisli/Markov-category
  development,
- the exchangeability section,
- the entire manuscript end to end as a single formal object.
