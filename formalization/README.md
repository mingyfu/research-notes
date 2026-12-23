# Lean formalization of Research Notes

The launch snapshot was the pair of public PDFs at repository commit
[`83cd82b`](https://github.com/mingyfu/research-notes/tree/83cd82b956ce52010bec4e3bc6d843304ad5fd33).
Distributive Power now follows the [revised paper on main at `0a85b6b`](https://github.com/mingyfu/research-notes/blob/0a85b6b030008a95239b73f04bf4a4c4e72d0363/distributive-power/distributive-power-of-platforms.pdf)
(PDF blob `da4b8ba064f79612d01bf6daae959c3c4bf23e85`). The main result numbers
now distinguish instruments, not information settings. The common-rank
result was checked against Lemma A.2 in the Countervailing Power PDF at the
same `0a85b6b` commit (PDF blob `31ec364`).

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
  The general bounded-support converse for convex-test order is verified separately
  in `ResearchNotes.ScalarMartingale` (the stop-loss-to-convex-test bridge is
  still separate).

## Verified scope

| Paper | Manuscript location | Lean coverage |
| --- | --- | --- |
| Countervailing Power through Task Assignment and Information Design | Section 3.1, pricing calculation before Lemma 1 | For the specified capped equal-revenue tail, including purchase at the cap, revenue is bounded above by the floor and is constant on the floor-to-cap interval. The floor price clears the market. Posterior mean preservation, the stop-loss inequalities and the one-service posted-price surplus bound are also checked. |
| The Distributive Power of Platforms | Lemma 1, Appendix B.1 | `ResearchNotes.SecureProfit` proves the quantitative secure-profit bound and its exact-equilibrium limit on an arbitrary probability space for a **fixed seller information set**, taking buyer/seller deviation inequalities as hypotheses. `ResearchNotes.SecureGrid` combines different seller information sets for a finite quote grid under an explicit ex ante safe-deviation hypothesis. It does not yet derive that hypothesis from the full equilibrium definition or pass to unrestricted prices or matching limits. |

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
`ResearchNotes.SupportMenu` extends the result to menus defined only
on a full-mass set of realized types. The utility envelope includes the
outside option; slopes at original types are preserved even at kinks and
atoms. The extension is monotone and agrees with original payments on
those types, so its expected-payment bound also applies to the original
menu. It includes the capped equal-revenue law and does not require the
original payment to be separately assumed integrable. Posterior signal
implementation remains open.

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

`ResearchNotes.FiniteEquilibrium` encodes exact E1–E4 for finite
seller and buyer observations, with finite-support equilibrium prices but
**unrestricted nonnegative real deviations**. On-path trade and rejection
follow from the sign of the unnormalized Bayesian net-value moment.
E1 and E4 together force acceptance strictly below the column lower bound;
E2 then gives the summed secure-revenue bound for arbitrary row-specific
deviations. Every quote used by an occupied row is individually optimal.
These are equilibrium consequences, not existence or full implementation
for any signal construction. The module does not introduce a price-grid
restriction on deviations or imply robustness to approximate play.

`ResearchNotes.PoolingEquilibrium` gives a necessary-and-sufficient
finite test for an exact common-price equilibrium in the same
posterior-mean game. On-path revenue with acceptance at indifference is
compared to each positive occupied-column minimum times inclusive demand.
Necessity approaches those cutoffs from below without assuming tie
acceptance in the original equilibrium. Sufficiency uses pessimistic
off-path means and rejects off-path ties. The tests cover all real
nonnegative deviations, not just a grid. This is an existence criterion
at a proposed pooled price, not uniqueness or an all-equilibrium guarantee.

`ResearchNotes.TaggedEquilibrium` checks the public-lottery step for
the finite posterior-mean E1–E4 model. With positive lottery weights and
both sides observing the tag, exact joint equilibria restrict to exact
branch equilibria, and any two branch equilibria glue using the union
of their finite price supports. The buyer and seller ex-ante payoffs
are the probability-weighted branch payoffs, independently of the
equilibrium conditions. The argument leaves all nonnegative real
deviations available. Approximate restriction is checked separately below; a lifting theorem
for arbitrary observation spaces remains open.

`ResearchNotes.InterimEquilibrium` verifies the same restriction for
positive interim tolerance: E1 and E2 may have error, while E3 and E4
stay exact. In a publicly tagged game, each branch inherits the **same**
tolerance, not tolerance divided by its weight, and the joint policy
inherits the minimum branch cutoff for its all-equilibrium payoff
guarantee. Exact feasibility is preserved. Also, when cell values lie
in `[0,V]`, a buyer's expected payment at every quote is at most
`V + δ`, even for arbitrarily large off-path deviations. A strict margin below
all compatible cell means yields a quantitative secure-revenue bound.
These results
are for finite observations and finite-support equilibrium prices, not
the full observation spaces or the manuscript's signal construction.

`ResearchNotes.SilentUninformed` and `ResearchNotes.SilentMatchingCompact`
prove Distributive Power Theorem 3(a). With neither side informed and no
messages, E4 fixes the posterior mean at the matching welfare after every
quote, and E3 is automatic. All exact equilibria give buyer surplus zero
and seller revenue equal to that mean; charging the mean gives exact
existence. For every interim tolerance `0 ≤ δ ≤ 1`, both payoffs are within
`(H + 2) * sqrt δ` of those exact payoffs. The quote law is an arbitrary
probability measure on the nonnegative real line, not necessarily finitely
supported; integrability follows from buyer obedience and bounded values.
For compact metric type spaces and a continuous nonnegative value function,
the fixed-marginal matching set is compact in the weak topology, its minimum
and maximum welfare are attained, and mixtures preserving the two marginals
fill the interval. Definition 2 then gives exactly `{0} × [W₋, W*]`.
No atomlessness, full-support, or monotonicity assumption is needed for
this uninformed case.

`ResearchNotes.SilentSellerInformed` checks major steps of Theorem 3(b)
(§7 and Supplement S5.1, public PDF at `0a85b6b`). In the reduced quote
game, each quote in the interval from the essential lower seller mean to
the prior mean has an exact full-trade pooling witness. The two endpoint
payoffs force any robust implementation to give buyers zero and force
these means to converge together. Equal essential endpoints yield robust
full extraction by the arbitrary-quote-law proof for part (a). The
conditional moment estimate and compact limit argument verify why
continuous centered moments vanish along an implementing limit, and the
matching moments themselves are shown continuous for weak convergence.
`ResearchNotes.SilentSellerIdentification` now constructs the seller's
conditional mean as the density of the value-weighted quality marginal,
identifies it from bounded continuous tests, and instantiates the region
theorem on the compact space of matchings with the given marginals. The
result `theorem3b_reduced_silent_matching` proves the exact characterization
within the reduced quote game, without additional moment-identification
or compactness hypotheses.

In `ResearchNotes.SilentSellerKernel`,
`SilentSellerInformed.theorem3b_silent_matching` proves Theorem 3(b) for the public PDF
at `0a85b6b`, §7 and S5.1. Sellers can choose arbitrary measurable Markov
price kernels supported on nonnegative quotes almost surely. The seller
regret condition is interim, and Bayes is expressed as the posterior
conditional-mean identity against bounded measurable price tests. Buyer
payoffs use realized match values and are shown equal to the reduced
payoffs. No bounded-price or finite mean price assumption is needed.
The closed E4 interval allows both exact pooled quotes used in the
necessity proof. The formal result uses Definition 2 (exact existence
plus small-error robustness) of that public version.

`ResearchNotes.SilentBuyerPricing`, `ResearchNotes.SilentBuyerRegion`, and
`ResearchNotes.SilentBuyerMatching` prove Theorem 3(c) for the public PDF
at `0a85b6b`, §7, Definition 6, and Supplement S5.1. The inclusive-tail
monopoly objective is upper semicontinuous and attains its maximum on the
bounded nonnegative price interval (atoms allowed). Prices above the value
bound add no monopoly outcome, even if optimum revenue is zero. Every maximizing
price supports an exact equilibrium; every exact equilibrium earns
monopoly revenue and uses optimal prices almost surely. For approximate
equilibria, undercutting gives a uniform seller revenue bound, and the
revenue deficit of the clipped undercut converges to zero. Compactness
and the Lipschitz stop-loss surplus give uniform all-equilibrium buyer
payoff bounds at a fixed matching with arbitrary slack around the range
of monopoly surpluses. The closure/intersection in Definition 6 follows
from the exact pure-price witnesses and these bounds. The conditional
buyer forecast is constructed by weighting the matching by realized
value and projecting to the buyer marginal, then taking a bounded
Radon–Nikodym density. The full matching game has jointly measurable
acceptance/beliefs, E1 and E4 on a common almost-everywhere buyer set
for all nonnegative prices, E2 against every such deviation, and E3
in bounded test-function form. A measurable null-row repair transfers
every approximate payoff to the reduced game; actual product-law
payments and net buyer surplus are integrable without a first moment
of the quote itself. The proof transfers the sufficiency bound in one
direction and lifts all exact monopoly-price witnesses in the other,
rather than claiming equality of the equilibrium strategy spaces.

## Main-result coverage

| Manuscript | Main result | Status and open mathematical steps |
| --- | --- | --- |
| Countervailing Power | Lemma A.1, bounded-interval martingale coupling | Proved in `scalar_martingale_iff_convex_order` for arbitrary probability measures on the same compact interval, with actual marginal laws and almost-everywhere row conditional means. `scalar_signal_of_convex_order` reverses the law into an experiment. |
| Countervailing Power | Lemma A.3, regrouping | Value-level two-slot construction checked in `two_slot_value_regrouping`; the common signal may be arbitrary, and the joint prior over slots is constructed, not fixed. General finite-slot induction, task-characteristic lift and across-cell relabeling remain. |
| Countervailing Power | Theorem 1(i)–(iii), value of the firm's problem | Not yet formalized. Capped-tail pricing, posterior stop-loss contraction, the revenue-floor inequalities, the minimizing floor and its capped marginal law, and single-service welfare accounting are checked; the capped-law truncated-mean-to-convex-test bridge, general simultaneous task-level regrouping, and the optimization over sortings remain. Scalar posterior implementation from convex order is now checked (Lemma A.1), including reversal into a signal; two-slot value regrouping is checked. Lemma A.2(i)–(iii) is checked at the rank-menu level. |
| Distributive Power | Theorem 1(a)–(d), matching and messages | The geometric assembly from the relevant conditional regions is checked in `ResearchNotes.DistributiveRegions`. The seven-cell signal construction for (a) is checked; exact equilibrium existence and the uniform all-equilibrium payoff bound for that construction remain. Other outstanding parts include fixed-matching implementation or approximation, full PBE lower bounds, and verifying the model-specific frontier and full-model public-tag hypotheses. Not yet a proof of Theorem 1. |
| Distributive Power | Theorem 2(a)–(d), messages alone | Not yet formalized. Secure-profit primitives are shared with Theorem 1. Exact implementation at the fixed positive-density matching, including the buyer-informed region and ties, remains. |
| Distributive Power | Theorem 3(a), matching alone with neither side informed | Proved in `SilentUninformed.theorem3a_silent_matching` (module `ResearchNotes.SilentMatchingCompact`), including exact existence, all-equilibrium square-root robustness, and both attained welfare endpoints. |
| Distributive Power | Theorem 3(b), matching alone with only sellers informed | Checked for public PDF `0a85b6b`: row-wise Markov price kernels, E1–E4 (posterior-mean interval), payoffs from realized values, exact pooling witnesses and robustness of full extraction. |
| Distributive Power | Theorem 3(c), matching alone with only buyers informed | Proved for public PDF `0a85b6b` in `SilentBuyerPricing.theorem3c_silent_matching`: E1–E4, actual payoffs, monopoly attainment and pure witnesses, arbitrary quote-law robustness, and Definition 6 closure/vanishing payoff spread. |
| Distributive Power | Theorem 3(d), matching alone with both sides informed | Not yet formalized. Silent encoding and its uniform equilibrium guarantee remain. |

For Theorem 1(a) and (b), the assembly uses a constant floor and the whole
triangle at an efficient matching. For (c), it explicitly expresses any
point of the triangle as a public lottery between the independent-matching
floor vertex and one point on the efficient full-trade edge, including the
degenerate triangle. `ResearchNotes.PublicLottery` then derives closure
of the robust implementation region from Definition 2, assuming that
exact equilibria glue and positive-probability branches of any approximate
equilibrium restrict with at most inverse-weight tolerance. These
assumptions are stated on policy payoff sets; their derivation from
tagged strategies and E1–E4 in the full trading model remains open;
finite-observation gluing, same-tolerance restriction and payoff aggregation
are checked in `ResearchNotes.TaggedEquilibrium` and
`ResearchNotes.InterimEquilibrium`. For
(d), it identifies the union of matching-specific triangles with the
frontier region assuming the frontier maximum is attained. The module also
checks the compact-sublevel maximum step of Lemma 2 and derives
monotonicity and concavity from attained optima and feasible mixing; it
does not yet verify these hypotheses for the actual space of couplings or
derive continuity. The local secure-profit proofs do not presume existence
of a monopoly price and remain reusable across the three instruments.

`ResearchNotes.ThreeMessages` verifies the seven-cell distribution in
Appendix A.2, equation (13): normalization, aggregate first moment,
positivity of the large cells for small positive τ, and a measurable
three-by-three message rule on the original probability space. The rule
preserves the prior and gives each cell its specified mass and first
moment, from the two threshold groups. The parameter choice permits v to be
strictly above and arbitrarily close to the prior mean, as required
by the construction. This is signal feasibility only;
it does not assert that a particular payoff is implemented or verify
Appendix A.3's limiting-menu equilibrium argument.

This project does not formalize numerical experiments or numerical examples.

### Bounded-interval scalar signals (Lemma A.1)

`ResearchNotes.ScalarMartingale` formalizes Strassen's theorem in the
bounded real interval setting used in the Countervailing Power paper
(public PDF at `0a85b6b`, blob `31ec364`). Convex order is tested against
all real-valued convex functions on the real line. A continuous-dual
separation argument uses the supremum of affine minorants, then finite
intersection compactness of probability laws, giving exact marginal
laws and continuous martingale tests. Disintegration and identification
of nonnegative densities turn those tests into an a.e. row-mean identity.
Jensen gives the converse. The reverse conditional kernel is a genuine
experiment with the prescribed signal law. No finite support, density,
or absence of atoms is assumed. Both signs of service values are covered
by arbitrary real interval endpoints.

The common-signal pullback and binary product in
`scalar_rank_kernel` and `two_slot_value_regrouping` verify part of the
value-space construction of Lemma A.3. They preserve each marginal and
conditional mean, not an arbitrary exogenous joint bundle prior.
Equation (13), i.e. sufficiency of truncated-mean comparisons for convex
order, is not yet formalized; neither the full task-space implementation
nor Theorem 1 is asserted.
