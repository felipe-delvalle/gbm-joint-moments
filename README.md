# Geometric Brownian motion is not determined by its joint moments

Formal proofs and scripts for the paper of this title by Felipe Del Valle Saragoni (ORCID 0009-0002-0014-3653).

The paper shows that there are processes, not geometric Brownian motion, with the same joint moments of all orders at all finite sets of dates. This answers a question printed by D. Filipović and M. Larsson, *Polynomial diffusions and applications in finance*, Finance and Stochastics 20 (2016), p. 939, footnote 2.

## Formal proof (`lean/`)

Lean 4.36.0 with Mathlib v4.36.0.

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms behind every theorem; the expected output is in `audit.txt`. Only the three standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`).

`Statements/Headline.lean` imports Mathlib only and holds the statements, so it can be read without the proofs. They cover the construction by a change of law:

- the product of signs `Z` is 1 or -1 almost surely, and `E[Z M] = 0` for every product `M` of prices;
- for `0 < |eps| < 1` the new law is a probability measure equivalent to the old one, paths stay continuous, and all joint moments agree;
- its finite-dimensional laws are not those of any geometric Brownian motion with constant parameters;
- if the original price is a martingale, it is not a martingale under the new law.

**Not formalised:** the case `eps = 1` or `-1`, the other two examples, the uniqueness results, the results on several powers and the numerical values. They rest on the written proofs in the paper.

## Scripts (`scripts/`)

Python with NumPy, SciPy, mpmath and SymPy. Run each from its own folder.

- `values/`: the numerical values in the paper
- `checks/`: numerical tests of the statements
- `several-powers/`: tests for the results on several powers of one price
- `exploration/`: earlier experiments, and the check of the example with a density

No written proof depends on these scripts.

## Use of AI

The proofs and the scripts were produced largely with AI-assisted tools (Claude models of Anthropic) under the author's direction. The paper describes this in its Methodology section.
