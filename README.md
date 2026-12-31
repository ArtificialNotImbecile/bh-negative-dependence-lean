# A two-test counterexample to the BH conjecture for negative dependence

**The proposed bound fails even with a positive definite Gaussian correlation matrix.**
At nominal level $q=0.05$, with one true null among two hypotheses, the conjectured
upper bound is below $0.028$. The exact FDR at correlation $-1$ is $0.0375$.
For a whole interval of correlations strictly between $-1$ and $0$, the FDR exceeds $0.035$.

[Two-page proof](note.pdf) · [Main theorems](BH.lean) · [Formal statement](BH/Model.lean) · [Kernel audit](Audit.lean)

## Which conjecture?

Chi, Ramdas and Wang propose in [§7 of *Multiple testing under negative dependence*](https://arxiv.org/pdf/2212.09706v4#page=21)
that the Benjamini–Hochberg procedure on $K$ negatively Gaussian dependent p-values
with $K_0$ true nulls satisfies

```math
\mathrm{FDR}(\mathrm{BH}_q) \le \frac{K_0}{K} \widetilde{s}_K(q).
```

The function is defined in [equation (26)](https://arxiv.org/pdf/2212.09706v4#page=9).
For $0<q<1/e$ it is

```math
\widetilde{s}_K(q)=\min\left(1, q+2q^2+\frac{9}{2}q^3+\frac{(eq)^4}{\sqrt{8\pi}(1-eq)}\right).
```

For $q\ge 1/e$ it equals 1. We use the [Gaussian dependence definition (11)](https://arxiv.org/pdf/2212.09706v4#page=5)
and the [uniform true-null marginals of §5.1](https://arxiv.org/pdf/2212.09706v4#page=15).
The factor $K_0/K$ matters. In this example the FDR stays below $q$ itself.
The global-null Simes bound and Theorem 19 are unaffected. The same example
answers [Q478 in the Open Problems Catalog](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/problems/mathematics/mathematical-statistics.md#q478),
which allows super-uniform true-null p-values.

## Contribution and priority

To the best of our knowledge, **this is the first public Lean 4 refutation of the
§7 inequality above**. The [formal proof](BH.lean) also shows that the violation
persists on an open interval of strictly negative correlations and proves the
sharp two-test supremum for positive definite correlation matrices at every
level $0<q\le 1/10$.

[Roquain and Villers (2011), §4.1.2](https://arxiv.org/pdf/1002.2845#page=17)
gave the two-test Gaussian construction at correlation $-1$ and computed its FDR
as $3q/4$. [Lyu and Wang, §5.2](https://arxiv.org/pdf/2611.19589#page=10)
also credit them for this result. Our priority claim is limited to the Lean
formalization, based on searches of GitHub, arXiv and the citing literature
through 31 December 2026.

**Suggested citation**

ArtificialNotImbecile (2026). [*A two-test counterexample to the BH conjecture for negative dependence*](https://github.com/ArtificialNotImbecile/bh-negative-dependence-lean/tree/8b3ae0d09ad98f608d50b8f0709e4e6d607a3b9d).
Lean 4 proof, [commit `8b3ae0d`](https://github.com/ArtificialNotImbecile/bh-negative-dependence-lean/commit/8b3ae0d09ad98f608d50b8f0709e4e6d607a3b9d), 31 December 2026.

## The counterexample

Fix $0<q\le 1/10$. Write $\Phi$ for the standard normal CDF. Take independent
standard normal variables $Z,W$ and define

```math
a=\Phi^{-1}(q/2),\qquad b=\Phi^{-1}(q),\qquad c=a+b<0.
```

The one-sided p-values are

```math
P_1=\Phi(Z),\qquad P_2=\Phi\left(c+\rho Z+\sqrt{1-\rho^2} W\right).
```

The first null is true and $P_1$ is exactly uniform. The second mean is $c$.
At $\rho=-1$ the comparison $P_2\le q$ is equivalent to $Z\ge a$.
This makes the BH decisions especially simple.

| Region | BH decision | False discovery proportion | Probability |
| --- | --- | --- | --- |
| $Z<a$ | Reject the first hypothesis only | $1$ | $q/2$ |
| $a\le Z\le b$ | Reject both | $1/2$ | $q/2$ |
| $Z>b$ | Keep the true null | $0$ | $1-q$ |

Hence the FDR is $3q/4$. For this range of levels, $e<3$ and $\pi>3$ give
$\widetilde{s}_K(q)<13q/10$, so the proposed two-test upper bound is below $13q/20$.

As $\rho$ approaches $-1$ from above, the second comparison stabilizes except
on the null event $Z=a$. Dominated convergence gives the same limiting FDR.
Thus for each $q$ there exists $r\in(-1,0]$ such that **every** $\rho\in(-1,r)$
violates the bound, with the same mean shift $c$. The interval endpoint is existential.

There is also a matching upper bound. For any pair with exactly one true null
and super-uniform null p-value $U$, the false discovery proportion satisfies

```math
\mathrm{FDP} \le \frac{1}{2}\left(\mathbf{1}_{U\le q/2}+\mathbf{1}_{U\le q}\right).
```

Consequently $3q/4$ is the exact supremum even over the nonsingular class.
A bound of the form $C(K_0/K)q$ valid in general would require $C\ge 3/2$.

## Reproduce the Lean checks

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean [4.19.0](lean-toolchain) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).
The first command fetches Mathlib build artifacts. The proof uses exact inequalities
and probability measures throughout.

| Where | What is checked |
| --- | --- |
| [StepUp](BH/StepUp.lean) | General BH rank, rejection set and FDR, the two-test reduction, and `upper_two` |
| [Bound](BH/Bound.lean) | Equation (26), the polynomial estimate and `five_percent_bound` |
| [Normal](BH/Normal.lean) | Uniformity via the normal CDF and projection laws via characteristic functions |
| [Model](BH/Model.lean) | `conjecture`, its hypotheses and the Gaussian location family |
| [Limit](BH/Limit.lean) | Exact endpoint integral and dominated convergence |
| [BH](BH.lean) | `not_conjecture`, `not_conjecture_posdef`, `exact_counterexample`, `open_interval` and `sharp_posdef` |

[Audit.lean](Audit.lean) prints the main theorem dependencies and replays all project
declarations through Lean's kernel in an environment containing only the imported
dependencies. It checks for project axioms, unsafe or partial declarations, and
transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`.
The reference run checked 90 declarations across six modules. This count includes
Lean-generated declarations.
