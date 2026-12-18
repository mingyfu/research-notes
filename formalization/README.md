# Lean formalization of Research Notes

The source is the pair of public PDFs at repository commit
[`83cd82b`](https://github.com/mingyfu/research-notes/tree/83cd82b956ce52010bec4e3bc6d843304ad5fd33).
A newer Distributive Power PDF was published on main at [`0a85b6b`](https://github.com/mingyfu/research-notes/commit/0a85b6b030008a95239b73f04bf4a4c4e72d0363). The Distributive Power coverage below is still for the earlier snapshot; that paper is paused while Countervailing Power is prioritized.

The common-rank result below was checked against Lemma A.2 in the newer
Countervailing Power PDF at the same `0a85b6b` commit (PDF blob `31ec364`).

The project pins Lean and Mathlib to v4.28.1. From this directory:

```sh
lake exe cache get
lake build
```

## Shared foundations

- `ResearchNotes.Pricing`: posterior-free posted-price revenue and its supremum
  on a bounded price interval, with a bound from horizontal and vertical shifts
  in the demand curve. There is no assumption of a best response attaining this supremum.
- `ResearchNotes.ProbabilityPricing`: weak and strict acceptance tails on a
  probability space, equality of the two supremal revenues, and a Lipschitz bound
  when coupled valuations differ almost surely by at most a given tolerance.
- `ResearchNotes.FiniteChoice` and `ResearchNotes.ConditionalChoice`: a
  measurable maximizer among finitely many scores, and the identity equating
  its expected conditional score with the expected realized reward.
- `ResearchNotes.PosteriorMeans`: conditional means preserve the unconditional
  mean and contract all integrated stop-loss payoffs, for integrable real values.
  The converse implementability of a contracted law is not asserted.

## Verified scope

| Paper | Manuscript location | Lean coverage |
| --- | --- | --- |
| Countervailing Power through Task Assignment and Information Design | Section 3.1, pricing calculation before Lemma 1 | For the specified capped equal-revenue tail, including purchase at the cap, revenue is bounded above by the floor and is constant on the floor-to-cap interval. The floor price clears the market. Posterior mean preservation, the stop-loss inequalities and the one-service posted-price surplus bound are also checked. |
| The Distributive Power of Platforms | Lemma 1, Appendix C.1 | `ResearchNotes.SecureProfit` proves the quantitative secure-profit bound and its exact-equilibrium limit on an arbitrary probability space for a **fixed seller information set**, taking buyer/seller deviation inequalities as hypotheses. `ResearchNotes.SecureGrid` combines different seller information sets for a finite quote grid under an explicit ex ante safe-deviation hypothesis. It does not yet derive that hypothesis from the full equilibrium definition or pass to unrestricted prices or matching limits. |

`ResearchNotes.RevenueFloor` verifies the necessary direction of Lemma 1(ii):
every posterior for a nonnegative service yields a posted-price revenue
supremum satisfying the prior's truncated-mean constraints. It also checks
the closed-form tail area (including zero revenue), and the cap
`r * exp (m / r - 1)` that gives the target mean.

`ResearchNotes.CappedLaw` constructs the capped equal-revenue random variable
on a uniform probability space. It verifies its weak tail, posted-price
revenue, mean and all truncated moments, and proves that its marginal
truncated-mean comparison against the prior is equivalent to the paper's
floor constraints. This does not yet construct a joint law or information
policy implementing that marginal distribution for a given prior.

`ResearchNotes.FloorMinimum` proves a least feasible revenue floor exists.
For a bounded nonnegative prior of positive mean, the constructed capped
law attains that floor, stays within the prior's value cap, and meets every
truncated-mean comparison. The floor also lower-bounds posted-price revenue
for every nonnegative stop-loss contraction on the prior's probability space.
The law-level result does not yet implement the law by a signal.

`ResearchNotes.MenuPricing` proves that for a single nonnegative service,
any weakly IC menu on the whole bounded type interval, with a nonnegative
utility at type zero and integrable payments, earns no more than the
posted-price supremum. A finite grid bounds each menu payment by a mixture
of weak-acceptance posted prices plus the mesh width. The capped law
therefore admits an optimal floor-price offer that serves everyone.
The separate extension of menus defined only on the realized support
and posterior signal implementation are not yet included.

`ResearchNotes.CommonRank` checks the revenue bound of Lemma A.2(i) for
the capped common-rank curves, including positive shifts and negative
continuations. It takes the rank-path IC inequalities on the closed unit
interval as hypotheses, and bounds expected payments plus an explicit
allocation deficit by the separate-price benchmark minus endpoint utility.
It also checks the per-service weak-acceptance calculation attaining that
benchmark. The proof integrates a finite secant bound and does not use an
envelope derivative. Equality in the benchmark implies zero endpoint
utility and zero allocation deficits almost everywhere: positive shift
forces full service in the positive bloc and a strictly negative continuation
forces no service there (ii). The unshifted full-bloc bundle serves all ranks
and earns the benchmark (iii). Implementing the rank curves by a signal
is not asserted by this module.

`ResearchNotes.FiniteMartingale` constructs a finite joint distribution
from convex-order comparisons (indeed finite maxima of affine tests suffice).
It verifies both marginals, the martingale row moments, and a normalized
finite signal kernel conditional on the prior state, including states
with zero mass. This uses separation of the compact convex image of the
finite simplex. Deriving the convex-order hypothesis directly from the
truncated-mean constraints, extending to general bounded distributions, and
implementing the general signal on the relevant task space are separate steps.

## Main-result coverage

| Manuscript | Main result | Status and open mathematical steps |
| --- | --- | --- |
| Countervailing Power | Theorem 1(i)–(iii), value of the firm's problem | Not yet formalized. Capped-tail pricing, posterior stop-loss contraction, the revenue-floor inequalities, the minimizing floor and its capped marginal law, and single-service welfare accounting are checked; posterior implementability, support-only menu extension, the comonotone simultaneous signal construction, and the optimization over sortings remain. Lemma A.2(i)–(iii) is checked at the rank-menu level. |
| Distributive Power | Theorem 1, no private information | Local seller lower bound available; the signal construction and fixed/limiting matching arguments remain. |
| Distributive Power | Theorem 2, informed sellers | Uniform secure-deviation step available; seller imitation, achievability and equilibrium robustness remain. |
| Distributive Power | Theorem 3, informed buyers | Unconditional pricing supremum and local deviation bound available; fixed-matching and free-matching achievability remain. |
| Distributive Power | Theorem 4, both sides informed | Conditional choice across seller information sets is checked for finite quote grids; unrestricted prices, weak-limit passage and achievability remain. |
| Distributive Power | Theorem 5, welfare cost of favoring buyers | Not yet formalized; depends on the attainable-region result and optimizing over matchings. |
| Distributive Power | Theorem 6, communication requirements | Not yet formalized; signal sufficiency and message-count lower bounds remain. |

This project does not formalize numerical experiments or numerical examples.
