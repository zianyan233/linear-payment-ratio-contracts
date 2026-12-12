# The exact price of non-discrimination near a linear payment ratio

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25136820.svg)](https://doi.org/10.5281/zenodo.25136820)

**Yuanhongde Wang** · [Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof audit](AUDIT.md) · [Verification record](RESULT.json)

In the binary-effort contract model of [Ding, Li and Sun](https://doi.org/10.24963/ijcai.2026/376), a project succeeds with probability determined by the workers. How much profit can the principal lose by limiting the ratio of the largest to smallest worker bonus to $\beta$?

## Result

Let $N=n-1$, where $n\ge2$ is the number of agents. If $\beta\ge1$ and $\beta^2\ge (N-1)\lceil N/2\rceil$, the exact price is

$$
\mathrm{PoND}_n(\beta)=\max_{0\le j<N}
\frac{1+(r_j-2j-1)/N}{1+\beta/r_j},\qquad
r_j=j+\frac{N+1+\sqrt{(N+1)^2+4N(j+\beta)}}2.
$$

The maximum runs over integers. The upper bound applies to every monotone submodular project. Additive projects with one expert and $N$ identical ordinary workers approach this bound using strictly positive costs.

For **every** sequence $\beta/n\to\rho\in(0,\infty)$, let $z>1$ be the unique root of $z^4-z^3-\rho z-\rho-\rho^2=0$. The price converges to

$$
\Phi(\rho)=(1+2z-z^2+\rho)(1-\rho/z^2).
$$

Thus at $\beta=n$ the limit is $\Phi(1)=1.642827245\ldots$, not a bound inferred from numerical tests. When $\beta=o(n)$ with $\beta^2\ge n-2$ eventually, the price tends to two. For superlinear $\beta$ it tends to one.

**Scope.** This answers the [near-$n$ question in Section 6](https://www.ijcai.org/proceedings/2026/0376.pdf#page=7), with the same pure effort choices, positive costs and non-discrimination among workers. It is not a finite formula for every smaller payment ratio, an optimization algorithm for a supplied project, or a theorem for arbitrary subadditive success probabilities.

## Reproduce

Lean 4.33.1, the pinned Mathlib revision, and Python 3.11 or later (standard library only):

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake build Contracts
lake env python3 -B ../verification/replay.py
```

The [replay](verification/replay.py) compiles 18 local modules from source in a fresh temporary directory, rejects warnings, checks 86 named dependency reports, and compares both exact arithmetic runs with their archived outputs. See the [Lake transcript](verification/build.log) and [fresh replay](verification/replay.txt).

| Evidence | What it checks |
| :--- | :--- |
| [Price](lean/DPrice.lean#L45), [all-ratio lower bound](lean/DExtent.lean) | Supremum over actual principal profit ratios, finite equality and sandwich. |
| [Proportional profile](lean/DLimit.lean#L50), [both tails](lean/DSides.lean) | Convergence for sequences, including the exact endpoint. |
| [Markets](verification/markets.py) · [output](verification/markets.json) | 3,604 projects, 35,712 teams and 288,832 effort profiles for canonical offers. |
| [Frontier](verification/frontier.py) · [output](verification/frontier.json) | 11,482 algebraic crossings and 208 strictly positive rational-cost projects, plus certified quartic enclosures. |

The finite tests are diagnostics. The inequalities and convergence statements are proved in Lean, not fitted to data.

## Citation and license

[CITATION.cff](CITATION.cff) · [MIT license](LICENSE). The manuscript discloses AI assistance and is a preprint, not a peer-reviewed publication.
