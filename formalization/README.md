# Lean formalization of Research Notes

The launch snapshot was the pair of public PDFs at repository commit
[`83cd82b`](https://github.com/mingyfu/research-notes/tree/83cd82b956ce52010bec4e3bc6d843304ad5fd33).
Distributive Power now follows the [revised paper on main at `0a85b6b`](https://github.com/mingyfu/research-notes/blob/0a85b6b030008a95239b73f04bf4a4c4e72d0363/distributive-power/distributive-power-of-platforms.pdf)
(PDF blob `da4b8ba064f79612d01bf6daae959c3c4bf23e85`). The main result numbers
now distinguish instruments, not information settings. The common-rank
result was checked against Lemma A.2 in the Countervailing Power PDF at the
same `0a85b6b` commit (PDF blob `31ec364`).

**Current Countervailing Power snapshot:** [28 December 2026, main
`c5add25`](https://github.com/mingyfu/research-notes/blob/c5add25ddf05d10eb91cf44492540e27d4247a3f/countervailing-power/countervailing_power.pdf)
(PDF blob `b7ca8a8f95dc61a4aeb5835d109a84d73ce96136`). The revised
Theorem 1 is the same economic value result, and its full three-part
statement is now **Theorem A.5(i)--(iii)** (pp. 26--28); equation (8) is
unchanged. Earlier checkpoints below retain their numbering from the
older manuscript. The revised main Lemma 1 is the nonnegative-input
result, the signed extension is Lemma A.3, the common-rank lemma is A.2,
and regrouping is A.4. Separate pricing is now Proposition 2; the
central purchasing comparison is Proposition 1. The output-sacrifice
result is now Proposition 3 and the gains/losses comparison is
Corollary 1; two and many qualities are Propositions 4 and 5. These
comparative-statics propositions have not all been separately formalized.
The new exact approximate-menu value and sharp loss bound in S5.1--S5.2
are new targets; the old exact-optimizer theorem does not prove them.
Distributive Power's PDF is unchanged. Both public PDF blobs were rechecked
at main revision `35ef3ed7933a420858eee5928be64761dfc6c498` on 1 January 2027;
although main advanced, neither manuscript blob changed.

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
  in `ResearchNotes.ScalarMartingale`; the exact stop-loss/truncated-mean
  equivalence is now proved in `ResearchNotes.StopLossOrder`.

## Verified scope

| Paper | Manuscript location | Lean coverage |
| --- | --- | --- |
| Countervailing Power through Task Assignment and Information Design | Section 3.1, pricing calculation before Lemma 1 | For the specified capped equal-revenue tail, including purchase at the cap, revenue is bounded above by the floor and is constant on the floor-to-cap interval. The floor price clears the market. Posterior mean preservation, the stop-loss inequalities and the one-service posted-price surplus bound are also checked. |
| The Distributive Power of Platforms | Lemma 1, Appendix B.1 | `SecureKernel` derives the unconditional and conditional secure floor for arbitrary Markov quote laws from the interim best response and joint-a.e. floor/obedience conditions. `PayoffOuter` proves the buyer and welfare bounds with the explicit Bayes moment identity. `ContinuousSecure` verifies the continuous strict-price representation, lower semicontinuity in the actual joint law and all three weak-limit inequalities (including continuous projections). Full model-specific equilibrium/observation-law construction remains. |
| The Distributive Power of Platforms | Lemma 2, Appendix B.1 | `SecureFrontier` verifies convexity of secure profit, the minimum at independence, the upper bound by the lower-value mean and its attainment by a deterministic matching for atomless seller marginals, and the actual attained continuous/nondecreasing/concave surplus frontier. The identification of the unique welfare-maximizing PAM coupling under strict supermodularity is not yet formalized. |

`ResearchNotes.RevenueFloor` verifies the necessary direction of Lemma 1(ii):
every posterior for a nonnegative service yields a posted-price revenue
supremum satisfying the prior's truncated-mean constraints. It also checks
the closed-form tail area (including zero revenue), and the cap
`r * exp (m / r - 1)` that gives the target mean.

`ResearchNotes.CappedLaw` constructs the capped equal-revenue random variable
on a uniform probability space. It verifies its weak tail, posted-price
revenue, mean and all truncated moments, and proves that its marginal
truncated-mean comparison against the prior is equivalent to the paper's
floor constraints. This module constructs the marginal only; `ResearchNotes.FloorSignal`
now implements it by a signal for an arbitrary bounded nonnegative prior.

`ResearchNotes.FloorMinimum` proves a least feasible revenue floor exists.
For a bounded nonnegative prior of positive mean, the constructed capped
law attains that floor, stays within the prior's value cap, and meets every
truncated-mean comparison. The floor also lower-bounds posted-price revenue
for every nonnegative stop-loss contraction on the prior's probability space.
The signal attaining this least floor is now constructed in
`ResearchNotes.FloorSignal`.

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
original payment to be separately assumed integrable. The same support-menu inequality is applied to the implemented posterior
law in `ResearchNotes.FloorSignal.floor_signal_menu_optimal`.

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
finite simplex. The general bounded-interval and truncated-mean steps are now separately
verified in `ScalarMartingale` and `StopLossOrder`; fixed-cell task
implementation is in `TaskRegrouping`.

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
| Countervailing Power | Lemma 1(i), signed single service | Proved for bounded priors on an interval containing zero: attained maximum in (4), optimal capped equal-revenue positive component plus pooled nonpositive component (or degenerate zero-surplus law), actual martingale experiment and optimal posted quote (weak acceptance at equality), with unrestricted support-defined IC/IR menu revenue bound and corresponding procurement surplus upper bound. See `SignedService`, `SignedMixture`. |
| Countervailing Power | Lemma 2, mixture inequality | Concavity of the attained value in (4) for finite mixtures and arbitrary measurable families of bounded signed priors, including atoms. See the subsequent SignedMixture and measurable-mixture sections. |
| Countervailing Power | Lemma 1(ii), nonnegative single service; Eq. (13) | Proved for bounded nonnegative prior laws: exact truncated-mean/convex-order equivalence; least floor attained by its capped posterior law and an actual signal for positive mean; lower bound against every contracted law; zero-mean case; IC/IR support-menu bound and full acceptance at the floor. See `StopLossOrder`, `FloorSignal`. |
| Countervailing Power | Lemma A.3, regrouping | Fixed-cell iff proved in `finite_task_regrouping_iff` for arbitrary finite slots on a common standard Borel task space: preserves whole task marginals and simultaneous posterior means given a common signal. No fixed exogenous joint bundle law. Jointly measurable tagged finite-slot coupling is proved in `conditional_finite_task_regrouping`; exact hidden-shift population assignment and variable-workload slot aggregation are also proved as separate modules. Their connection to the complete sorting policy remains. |
| Countervailing Power | Theorem 1(i)–(iii), value of the firm's problem | Theorem 1(i)–(iii) and equation (8) verified for exact characteristic-population policies, including arbitrary measurable SP maximizers, an attaining policy, and the guaranteed-value supremum. The individual-copy matching bridge is verified modulo null sets (see final status below). |
| Distributive Power | Theorem 1(a)–(d), matching and messages | For (a), the complete efficient triangle is verified for actual silent and seven-cell policies: prior-preserving signal rules, exact measurable-law PBE witness, positive tolerance over arbitrary nonnegative quote laws, hidden independent matching perturbation, degenerate case, and both inclusion proofs. The actual seller-quote kernel preserves the cell mean conditional on both observations and the quote; interim E2 row pricing gives the joint conditional-expectation E2 inequalities. The general row-product exact outer bound is verified with actual-state posterior E3. The remaining full-model glue is the identification of these two joint-law representations and arbitrary policy observation laws. Parts (b)–(d) remain open: private-information constructions and full-model public-tag properties. |
| Distributive Power | Theorem 2(a)–(d), messages alone | Part (a): the complete fixed-matching triangle is verified for actual silent and seven-cell policies, including the positive-density case, exact existence and a positive tolerance over arbitrary nonnegative quote laws. Part (b)–(d) implementations remain open. Appendix D.2 finite equal-revenue segmentation is verified including feasible label probabilities and exact revenue additivity; parametric measurability and private-information market construction remain. |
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
by the construction.

`ResearchNotes.ThreeMessageEquilibrium` now gives an explicit mixed two-price
PBE for the actual seven-cell table, using every real nonnegative price as
an available deviation. It takes the manuscript's prescribed high-quote
frequency parameter f in (0,1) without an additional small-f restriction.
Bayes determines the two mixing probabilities, and the buyer's acceptance
probabilities at the high quote make the L and M rows indifferent. The
G row optimally posts the high price. The result holds for all sufficiently
small positive τ and composes with the measurable signal rule preserving
the original prior.

`ResearchNotes.ThreeMessageBounds` verifies the decisive all-equilibrium
comparison of Appendix A.3 in the exact finite-support observation game,
rather than restricting the competing equilibria to the two-price witness.
The anchor row's used quote and payment from A are bounded below by
T = b − v(1+c)τ. The X column's maximal price times acceptance is exactly p;
M must use p, earns its secure revenue, and can use a high quote only jointly
with G. At those quotes J is indifferent. Summing the resulting Bayes
identities bounds the total high-quote probability between f and
c(v−T)/(j(T−p)). Buyer surplus in X is exactly
m(1−H)(v−p), where H is that high-quote probability; the remaining columns
have nonnegative surplus bounded by their total cell values. Seller and
buyer payoffs therefore converge uniformly to p and (w−p)(1−f), respectively.
`SevenParameters.fixed_prior_exact_implementation` combines exact existence
and this uniform bound with the original prior's measurable signal rule.
The original finite proof applies to any finite set of real prices with
unrestricted nonnegative deviations.

`ResearchNotes.SevenMenuBounds` verifies the entire same comparison over
an arbitrary measurable offer space, with a common reference measure and
integrable row densities. Offers need not have distinct prices: deviations
are compared to the same menu, and every price in the bounded interval has
a copy. The proof derives exact X revenue, the main row's secure revenue,
the two integrated high-frequency bounds and the exact large-column
buyer surplus, including multiple different offers at the low price.
`paper_menu_uniform_payoffs` chooses parameters uniformly over *all*
such offer spaces and laws, and provides the two-price exact witness.

`ResearchNotes.SevenMenuLaw` derives the common-reference densities from
actual arbitrary row probability laws, proves row-law a.e. optimality
transfers to positive-density offers, and simultaneously modifies the
densities on a null set without removing any deviation from the menu.
`paper_rowlaw_uniform_payoffs` verifies Appendix A.3 in its limiting-menu
form for the seven-cell game, and `fixed_prior_rowlaw_implementation`
composes it with the original prior-preserving signal rule and exact
equilibrium existence. Seller and buyer payoff definitions are verified
as the sum of integrals against the actual row laws.

`ResearchNotes.ContinuousObedience` proves the a.e. sign of an integrable
measurable function from continuous nonnegative tests on a compact metric
space, via compact inner regularity and dominated convergence. The
weak-limit weighted tests and finite-column buyer obedience of Supplement
S1.2 pass to arbitrary row probability laws under weak convergence and
vanishing test errors.

**31 December evening: positive-tolerance implementation for the
nondegenerate fixed-prior triangle.** `ResearchNotes.SevenCompactLimit`
proves simultaneous subsequential compactness of the closed response
graphs and three arbitrary row laws, preservation of full price
projection, a.e. limit support, and exact seller maximization over the
limit menu. It constructs an actual `RowLawMenu` with the limit payoffs
and establishes the positive tolerance in S1.3. Distinct copies of
identical prices remain distinct throughout.
`ResearchNotes.SevenPriceCopies` closes the actual measurable response
graph and pushes forward the row laws, preserving the clipped payoffs.
`ResearchNotes.SevenUnboundedPrices` defines the compact copy space
and the full-price measurable E1--E4 profile (E2 uses joint row-payoff
units; E3 is the unnormalized Radon--Nikodym Bayes identity). It proves
clipping at v+1 changes each total payoff by at most (v+1)δ, verifies
the buyer tests and seller regret from the original profiles, and
derives a positive tolerance for **every** original row probability
law on the nonnegative real quote domain, including unbounded quotes.
`fixed_prior_raw_implementation` combines the prior-preserving signal,
the separately verified exact finite-support witness with unrestricted
real deviations, and uniform positive-tolerance guarantees.
`fixed_prior_triangle_approx` extends the guarantee to boundary targets
of the nondegenerate fixed-prior triangle, given positive lower-tail
probability for every price strictly above the minimum and below the mean.
This is the substantive fixed-prior part of Theorem 1(a), including
S1.2--S1.3 for the seven-cell finite-observation game. The formal exact
witness is still stated in the finite-support `Game.Exact` representation;
its measurable-law representation, the final hidden independent mixture
for free matching and the degenerate triangle assembly remain separate
from this result. No claim about the general infinite-observation limit
or the remaining private-information cases is made.

**1 January morning: complete uninformed constructive region.**
The public PDFs are unchanged (main `35ef3ed7933a420858eee5928be64761dfc6c498`,
CP blob `b7ca8a8f95dc61a4aeb5835d109a84d73ce96136`,
DP blob `da4b8ba064f79612d01bf6daae959c3c4bf23e85`).
- `SevenParameters.exact_raw_witness` (module `SevenExactLaw`)
  packages the exact two-quote finite witness as actual row probability
  laws on the nonnegative real price domain. Off-support beliefs are
  the compatible lower means, with minimal exactly obedient acceptance;
  each deviation is no more profitable than in the finite witness.
  Bayes holds for the true Radon–Nikodym densities, by testing the
  singleton atom and multiplying by its common mass, including
  zero joint mass. The error weakening lemma retains all laws and payoffs.
- `SevenFreeMatching` verifies that hidden positive independent mixing
  preserves the marginals and supplies all needed positive lower tails
  (continuous value and full-support marginals). The smaller welfare
  ceiling can approximate any original target. It constructs the actual
  joint signal rule and fixes the matching and policy before the
  tolerance, for every error from zero through that tolerance.
  The degenerate triangle is covered by the one-message silent game with
  exact existence and arbitrary-price robustness.
  `SilentUninformed.theorem1a_inner` combines this with the attained
  efficient matching.
- `SevenOuter` derives exact buyer participation, seller floor and joint
  welfare for arbitrary row probability laws in the actual signal game;
  prior moment preservation yields the actual matching welfare and its
  global minimum bound. `SilentUninformed.theorem1a_constructed_region`
  proves equality of the efficient triangle and the robustly implemented
  region of concrete silent and seven-cell policies (both inclusions,
  without imposing equilibrium selection).
- `uninformed_exact_outer` (module `UninformedOuter`) proves the exact outer
  inequality for arbitrary observations on an actual joint probability
  space from E1–E4 in conditional-expectation form. The E3 buyer-payoff
  identity follows by pull-out; the price-independent conditional
  cell-mean property gives the tower-property bridge from E3.
  `robust_outer_of_exact` then uses existence at zero tolerance to
  establish the outer inclusion, so no approximate-equilibrium
  compactness assumption is needed for that direction.

This verifies the complete constructive triangle in Theorem 1(a), and
the unrestricted-observation outer inequality in conditional-expectation
form. The remaining distinction from the fully general policy model is
the joint-law factorization relating arbitrary measurable message/quote
kernels to those conditional-expectation hypotheses; the exact witness
and all approximate equilibria of the specific signal construction no
longer rely on a finite-support encoding. The general private-information
implementations in Theorems 1(b)–(d), 2 and 3(d) are separate. CP is unchanged.


**1 January evening: fixed-matching triangle, price-kernel bridges, and
finite segmentation.** Main and both public PDF blobs were rechecked and
are unchanged.
- `QuoteKernelBridge`: `quote_preserves_condExp` proves the conditional
  mean identity on an actual composition-product probability law by
  Fubini, bounded observation/quote tests and uniqueness of conditional
  expectation. `seller_quote_bayes` specializes to both observations with
  a price kernel depending only on the seller and identifies the E3
  cell-mean posterior with actual-value Bayes updating. No disintegration
  of the latent state with respect to the realized quote or finite-support
  assumption is needed. `condExp_first_compProd` identifies the row
  integral as the conditional expectation on a composition product;
  `seller_payment_fubini`, `seller_payment_condExp`,
  `seller_deviation_condExp` and `seller_e2_condExp` connect row pricing
  and every deterministic deviation to interim E2 in the actual
  independent seller-row product law. `uninformed_product_outer` derives
  the exact outer triangle with row E2 and actual-value E3, deriving
  integrability of realized payments from obedience (not a price moment).
  The arbitrary full policy-law assembly must still identify the two
  product-law representations with the appropriate observation maps.
- `SevenFixedMatching`: at an unchanged matching with an essential
  lower value endpoint, all triangle targets including boundaries are
  robustly implemented by the actual signal rules, with exact equilibrium
  existence and one positive tolerance covering every approximate profile.
  `theorem2a_constructed_region` proves both inclusions for those policies,
  and `theorem2a_positive_density` supplies the paper's positive-density
  case (a positive lower density relative to the full-support product
  law suffices). `SevenOuter` now retains the actual matching in its
  exact outer bound. Theorem 2(a)'s constructive part no longer requires
  any matching perturbation.
- `EqualRevenueSplit`: Appendix D.2's finite equal-revenue segmentation
  on positive support is proved by constructing the unit-revenue vector,
  peeling the maximal feasible multiple, and recursing on the strictly
  smaller residual support. `finite_equalRevenue_split_exists` proves
  actual optimal-price attainment over **all** nonnegative real prices,
  exact reconstruction, additivity of monopoly revenue, and at most as
  many markets as support points. `ERSegment.normalized_tail` proves
  equation (17), `equalRevenue_label_weights` verifies the normalized
  mass-split label probabilities, and `discreteRevenue_remove_zero`
  verifies the separate zero-value case. The dependence of a selected
  segmentation on an arbitrary probability vector is not yet proved
  measurable; Appendix D's private-information auxiliary-row and residual
  market constructions remain to be completed.

Distributive Power Theorem 3(a)--(c) remains verified. For Theorems 1(a)
and 2(a), both explicit policy-class regions and actual-law outer
inequalities are verified, with the general observation-law assembly
as described above. Theorems 1(b)--(d), 2(b)--(d), and 3(d) remain open.
Countervailing Power is unchanged. No original PDF, numerical experiment
or example was modified.


**2 January morning: private-information residual markets and the
high-extraction vertex.** Main remains `35ef3ed7933a420858eee5928be64761dfc6c498`;
CP PDF `b7ca8a8f95dc61a4aeb5835d109a84d73ce96136`, DP PDF
`da4b8ba064f79612d01bf6daae959c3c4bf23e85`, both unchanged.
- `ResidualMarket`: the proof of Lemma S5.2 is developed for the
  continuous compact type model with pointwise bounded positive
  residual density. `posterior_lower` proves the density-independent
  lower mean; `lowerMean_continuous` and `lowerMean_strict` establish
  continuity and the positive gap almost everywhere. `residual_labels_exist`
  obtains a finite measurable label rule by compact inner regularity and
  finite open covers, with one positive-mass good core absorbing the
  exceptional tails. `pooled_row_optimal`, `uniform_label_pooling`,
  and `residual_market_uniform` construct the same posted prices for
  every residual density within the bounds; buyers reoptimize against
  the density-specific posterior. `decision_obedient` proves exact buyer
  obedience including at ties. `posterior_bayes_test` and `row_revenue_test`
  prove the actual joint-density conditional moment and row revenue
  identities against arbitrary measurable taste/quality events;
  `lower_endpoint_supported` verifies support arbitrarily near the
  minimum for every positive-density conditional quality law.
  The normalized seller comparison on each non-null row is unchanged
  by dividing both revenues by the same row mass.
- `RectangularCarving`: `density_carve`, `carved_matching`, and
  `carved_probability` implement the public main/residual split of
  Lemma S5.1 as actual submeasures and a joint probability law,
  retaining the original matching exactly. `retained_grid` constructs
  finite measurable quality/taste partitions by compactness and
  uniform continuity, retaining a constant density on each rectangle
  and leaving residual density at least `σ*c`. No boundary trim is
  needed for the high-extraction vertex alone. `retained_rectangle_product`
  proves the actual restricted retained measure is a scalar multiple of
  a product of restricted marginals. `independent_cell_pool` obtains
  exact pooled monopoly prices on normalized product cells. The
  residual mass and lost value are quantitatively bounded, and
  `high_vertex_design_arbitrary_accuracy` proves the existence of an
  actual fixed-matching finite-cell design with arbitrarily small
  expected gap between value and the publicly known label floor.
  `labelled_high_extraction` proves the all-profile quantitative
  full-extraction estimate, with arbitrary quote distributions,
  given E1/E3 and the integrated E2 deviation at the public-label
  undercut. Its error is at most the expected floor gap plus
  `(H+1)*η+δ` for buyer surplus and an additional `δ` for seller profit
  when `δ ≤ η²`.
  These are the actual carving/residual and high-extraction components
  of D.1/S5.2. The single full-game implementation theorem combining
  the public rectangular labels, exact product-cell and residual
  witnesses, and the E1--E4 observation-law bridge remains to be
  assembled; the other two informed-buyer vertices (D.3--D.5),
  seller-informed S2, and general obedient-law construction (S5.2
  Proposition 7) are still open. No new full main region is claimed.
  CP is unchanged. Original PDFs and numerical experiments are untouched.

**2 January evening: D.1 high-extraction vertex assembled.** The public
PDFs on main at `35ef3ed7933a420858eee5928be64761dfc6c498` remain unchanged
(CP `b7ca8a8f95dc61a4aeb5835d109a84d73ce96136`, DP
`da4b8ba064f79612d01bf6daae959c3c4bf23e85`).

- `HighExtraction`: `retained_law` and `residual_law` identify each
  actual public-label cell law on the carved state, not merely its mass.
  `product_cell`, `finite_product_cell`, and `residual_cell` construct
  exact pooled witnesses on finite unnormalized submeasures, including
  null cells. The witnesses are jointly measurable in quote and taste.
  They verify buyer obedience, seller optimality against every quality
  event, Bayes against every taste event, and the support condition
  against arbitrary measurable almost-sure lower and upper valuation
  bounds. For residual off-path beliefs the quality minimum is attained
  and remains in conditional support by the positive density and
  full-support quality law. The exception set is common to all quotes.
- `glue_pooled_bayes`, `glue_pooled_seller`, and
  `glue_pooled_support` assemble the finite public labels. Since a
  pooled quote is determined by the label, its observed value adds no
  information to the buyer's on-path observation. The full buyer
  observation test runs over every measurable taste/label/quote event;
  the seller test runs over every measurable quality/label event at
  every constant deviation. `exact_public_profile` combines these
  conditions with jointly measurable strategies. `bayes_weighted`
  obtains the acceptance-weighted Bayes moment via conditional
  expectation uniqueness and pull-out. `exact_realization` makes that
  profile an actual zero-tolerance realization of the same policy.
- `labelled_deviation` partitions the actual law by the finite public
  label, so the error of the label-dependent undercut is at most
  `δ`, not the number of cells times `δ`.
  `public_high_tolerance` and `PublicRealization.high_bound` allow
  arbitrary joint state/quote laws with the correct state marginal,
  bounded actual payoff but no bound on the first moment of prices.
  `high_vertex_implementation` constructs a finite policy at the
  original positive-density matching, gives a nonempty exact pooled
  observation-test profile and a zero-tolerance realization, and
  uniformly bounds all approximate realizations within `ε` of
  `(0,W)` for one strictly positive tolerance. The required
  E1--E4 moment and event inequalities are necessary conditions of a
  PBE. The exact witness's seller optimality is represented in
  event-test form; a separate universal equivalence to all pointwise
  regular conditional versions is not claimed.

This closes the D.1 high-extraction construction in the
observation-test representation, with positive-tolerance robustness
for the actual joint law. It does not prove the other two vertices
(D.3--D.5), the seller-informed S2 construction, the general S5.2
obedient-law result, or the entire main region. CP is unchanged.
No manuscript, numerical experiment, or example was modified.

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

### Truncated-mean order, least floor, and finite task regrouping

`ResearchNotes.StopLossOrder.scalar_convex_order_iff_truncated_mean` proves
equation (13) in both directions for arbitrary probability laws on the same
compact interval. The proof approximates every continuous convex test
uniformly by an affine term plus nonnegative weighted hinge terms, with
exact interpolation on each grid cell; no finite-support assumption on
either law is used. Equal means and truncated-mean inequalities now
suffice for a genuine martingale experiment.

`ResearchNotes.FloorSignal.capped_floor_signal` uses the existing least-floor
certificate and that equivalence to build a probability law with the exact
capped equal-revenue tail on the prior interval `[0,M]`, and a Markov signal
from the prior to that posterior (the reverse kernel certifies the posterior
mean). It proves the minimum of posted-price revenue over all compact-interval
convex-order contractions. `zero_mean_floor` treats the degenerate case.
`floor_signal_menu_optimal` bounds arbitrary weakly IC/IR menus on a
full-mass support set for the implemented posterior and verifies that
the floor sells to everyone. These close the bounded nonnegative
single-service steps of Lemma 1(ii); the signed-value optimization is
checked separately below.

`ResearchNotes.TaskRegrouping.finite_task_regrouping_iff` proves the iff
in Lemma A.3 within a fixed public type/workload cell. A deterministic
value map from the original standard Borel task population admits a
posterior kernel; composing it with the scalar rank kernel preserves the
whole task law and recovers the value row almost surely.
A finite-product induction preserves every task coordinate kernel
simultaneously, and Jensen supplies necessity. The signal law can be
arbitrary, and the joint portfolio law is constructed rather than fixed.
The across-cell conditional coupling is now addressed below; the exact
randomized population assignment and workload assembly in Supplement S2
remain. These results do not assert
Countervailing Power Theorem 1.


### Signed single-service optimum and mixture concavity (Lemmas 1(i), 2)

`ResearchNotes.SignedService` extends support-defined single-service IC/IR
menus to signed types. Clipping the value to its nonnegative part and
subtracting the utility at zero weakly increases menu revenue; strictly
positive quote demand is unchanged. Bounded support provides integrability
of the extension, and it agrees with the original realized menu even at
kinks. Thus arbitrary real menu payments on the support obey the posted-price
upper bound. The strict-tail revenue representation is weakly lower
semicontinuous by Portmanteau, and the feasible convex-order set of bounded
probability laws is weakly compact. The signed objective (4) attains its
maximum (`signed_surplus_attained`).

`ResearchNotes.SignedMixture` splits any bounded law at zero using normalized
restrictions, with precise zero-weight conventions. Its positive conditional
law is replaced by a capped equal-revenue law at **its own** monopoly revenue
with exactly the same mean and a convex-order contraction (not merely the
least-revenue floor). The nonpositive component is pooled at its conditional
mean. Their mixture preserves the objective (4), with exact positive-part
value and revenue accounting; if the positive mass is zero the pooled
nonpositive prior has zero surplus. On an interval containing zero (which
can be chosen to enclose any bounded service-value support),
`signed_optimal_signal` constructs an optimal experiment using the bounded
martingale kernel theorem, and `signed_optimal_posted_signal` certifies the
actual posted-price response, revenue optimality over support-defined IC/IR
menus, and attainment of the value in (4). The positive component buys at
the floor with weak acceptance; in the degenerate case a prohibitive quote
induces no purchase. `signed_service_surplus_upper_support` bounds the buyer
surplus of every support-defined IC/IR seller best response that achieves at
least the posted-price benchmark. No additional integrability assumptions
on its original off-support menu are required.

`scalarValue_mix_ge` verifies the finite two-prior mixture concavity in
Lemma 2 by mixing attained optimal laws. The measurable-family version is
now checked separately in ValueConcavity below.

### Conditional martingale coupling and tagged task regrouping (Supplement S2.1)

`ResearchNotes.ConditionalMartingale.finite_conditional_martingale_kernel`
proves Lemma S2.1 on a compact metric public-cell space and a compact
interval of service values, for any finite measure of public cells
(including zero mass). The prior and posterior families are Markov
kernels and convex order is required on a common full-measure set.
The resulting law on (cell, posterior mean, true value) preserves **both
joint** cell/value marginals, and the disintegrated row has mean exactly
the posterior mean almost everywhere. The proof uses finite-dimensional
separation and compactness, applying the already verified scalar dual
inequality cell by cell and integrating it; no measurable selection of
individual Strassen couplings is assumed. The kernel form also gives the
conditional expectation certificate.

`ResearchNotes.ConditionalRegrouping.conditional_finite_task_regrouping`
pulls this coupling back to an arbitrary common measurable signal and
lifts each scalar law to the full standard Borel task characteristic,
carrying the public tag in the deterministic value map. A finite
conditional product preserves every slot's entire tagged-task marginal,
its public tag almost surely, and all posterior means simultaneously.
It does not require equality merely of unconditional value marginals.
This establishes the jointly measurable conditional-kernel construction
in Lemma A.3/S2.1 for finitely many slots, with a common probability base;
variable workloads can be handled by restricting to the relevant cells
but their population-level assembly is not yet formalized. Exact
randomized population implementation with hidden uniform shifts in S2
remains distinct, as does sorting maximization in Theorem 1.

`ResearchNotes.ValueRegularity.scalar_convexOrder_closed` proves joint
closedness in prior and posterior law. `scalarValue_usc` proves that
the attained signed optimal value is upper semicontinuous in the prior
by closed projection along the compact posterior-law coordinate;
`scalarValue_borel` proves its Borel measurability for the weak topology.
### Measurable optimal shapes, prices, and common-rank portfolios (Supplement S2)

`ResearchNotes.CompactSelection.compact_measurable_selection` proves a
general closed-family selection theorem: every nonempty closed-valued
family in a compact metric range whose closed-set hits are measurable
has a measurable selector. It chooses the first compatible closed ball
of a countable dense sequence at each shrinking radius; nested compact
intersection and convergence of the centers produce the selector.
`ValueSelection.scalar_optimal_posterior_borel` applies it to a closed
threshold graph on prior, surplus threshold, and posterior laws.
`LawMeasurability` proves that continuous test integrals generate the
weak Borel sigma algebra and evaluations are weak-Borel measurable
(Portmanteau plus a pi-system argument); a Markov kernel and a
weak-Borel probability-law family can be converted in both directions.
`ConditionalOptimization` combines optimal scalar law selection with
the conditional martingale coupling, with exact value in every row.

`ShapeSelection.scalar_optimal_shape_borel` proves a measurable choice
of the paper's compact signed capped equal-revenue shape parameters
(weight, nonpositive atom, floor and cap), including zero-mass or
zero-floor degeneracies. The floor is parameterized as the minimum of
two nonnegative bounded coordinates; the weakly continuous shape-law
map is verified by dominated convergence and the mixture integral
identity. The representation covers a scalar maximizing law by the
signed-mixture replacement, and the floor quote attains its monopoly
revenue and buyer-surplus objective. `conditional_optimal_shape`
provides actual measurable prior-dependent shape/price maps and a
Markov kernel of maximizing posterior means.

`ShapeRank.shapeRank_law` identifies the exact law of the unshifted
common-rank curve from Lemma A.2, with the floor times the positive
mass as its scaled numerator. It includes ties and the cap atom,
and the equality is lifted to every public label by
`taggedShapeRank_law`. No independent ranks are needed across slots.
`OptimalRegrouping.optimal_conditional_finite_regrouping` assembles
these maximizing shapes, jointly measurable floor prices, and actual
tagged task characteristics using one shared uniform rank for a
fixed finite workload; the exact full task marginals and simultaneous
conditional means are verified. `shape_menu_bound` specializes the
rank IC bound to these selected shapes. This establishes the
kernel-level optimal fixed-workload construction, not the full
variable-workload exact population implementation via hidden shifts.

`ValueConcavity.scalarValue_measurable_mixture_ge` proves Lemma 2's
Jensen inequality for an arbitrary measurable family of prior laws
on a common bounded closed interval: the value of the mixture is
at least the average of the values. It mixes the measurably selected
optimal posterior kernels, proves convex order by integrating row
inequalities, and bounds the mixture monopoly revenue by average
row revenue for every admissible real price. This is not merely the
binary-mixture result, and does not assume a finite public type set.

### Variable workloads and exact population distributions (Appendix S2)

- `VariableRegrouping` generalizes conditional rank and task lifts to finite
  measures, including zero mass. The active slot $j$ uses the **restricted**
  public-rank measure on its own active cells, rather than the entire padded
  population. `optimal_variable_regrouping` constructs a common-rank portfolio
  with maximizing scalar shapes, actual task-characteristic marginals and
  simultaneous conditional means. No strictly positive active mass is required.
- `KernelSampler.standardBorel_kernel_sampler` proves the jointly measurable
  randomization of an arbitrary Markov kernel on a nonempty standard Borel
  target. The real quantile is treated directly, using Stieltjes CDF right
  continuity and rational sublevel tests for joint measurability. Exact
  marginal laws include atoms and unbounded real support. The measurable
  embedding into the real line and total measurable left inverse give the
  standard Borel version; no compactness of the task type is assumed.
- `PopulationShift` proves both Haar rotation identities for the (0,1] rank
  convention (equivalent to [0,1) up to null endpoints): for each fixed seed,
  population labels induce the uniform law; for each fixed office label,
  randomized seeds induce that same law. `ExactPopulation.twoStage_population`
  composes the workload and portfolio samplers, proving the **joint** law
  for every fixed pair of seeds and for every fixed pair of labels.
  `exact_population_active_slots` verifies the entire public-cell/rank/task
  law and exact active-slot task consumption for every fixed seed pair.
- `WorkloadSelection.measurable_workload_weights` proves measurable shares
  from pointwise membership in the convex hull of the finite admissible
  workload vectors. Admissible sets need only be measurable; a finite mask
  and compact closed equality graph yield the selector.
  `measurable_workload_kernel` turns these weights into an actual Markov
  kernel with exact mean workload and zero mass on inadmissible labels.
  A support-cardinality bound is not asserted here.
- `SortingSlots` constructs the slot submeasures from the conditional sorting
  kernels and the workload lottery. `sortedSlot_values` supplies the tagged
  value-law equality. `sorting_slot_sum_given_mean` proves that summing all
  active slots in a category recovers the prescribed type-task sorting,
  given the prescribed expected workload and slot counts.
  `optimal_sorted_population` assembles optimal scalar shapes depending
  only on category and office type (not the workload), active-slot
  conditional means, and an exact measurable hidden-shift assignment at
  the level of joint population distributions.

### The economic bounds and positive-bloc perturbation (Theorem 1)

The following modules use the same public CP PDF at commit `0a85b6b`.
They address the main argument rather than numerical illustrations.

- **Part (i), cell upper bound and mixing.**
  `PortfolioUpper.portfolio_surplus_upper` allows arbitrary correlated
  posterior values on one private type space, with any finite set of active
  slots and arbitrary integrable seller menus. A seller best response
  dominates all separate-quote deviations; the supremum of strict-
  acceptance revenues suffices, so no favorable tie-breaking or attainment
  of each scalar quote is necessary. It bounds office utility by the sum
  of scalar values of the individual prior laws. The weighted aggregation
  `finite_weighted_value_upper` proves precisely the finite category
  mixture inequality with arbitrary nonnegative weights (including zero
  category mass) when the aggregate prior is the normalized weighted
  **measure**, not just equal in mean. `aggregate_cell_surplus_upper`
  also handles an arbitrary measurable family of probability rows.
- **Realized-support IC/IR bridge.** `RankSupport.portfolio_support_extension`
  completes a genuinely IC/IR rank menu on a common full-measure support
  (not merely pairwise almost-everywhere incentive inequalities).
  The compact closure of selected bounded contracts and the outside option
  preserves all original selected contracts and ties, then chooses a
  maximizing contract at omitted ranks. The extension is pointwise IC/IR;
  the original integrals are unchanged by AE equality.
  `commonRank_payment_bound_support` and
  `commonRank_bloc_optimal_support` establish the unrestricted rank-menu
  revenue ceiling and the exact equality/rigidity conclusions of Lemma A.2
  without requiring the original menu to specify synthetic endpoints.
- **Part (ii), actual floor response.** `RankEconomics.separate_floor_portfolio`
  constructs additive posted-floor allocation, payment and utility rules,
  proves pointwise IC and IR, and derives their precise expected payoffs,
  including zero prices and zero-valued services. The matching upper bound
  `shifted_cell_revenue_bound` applies to every integrable IC/IR portfolio
  menu on its realized support. Take epsilon = 0 for the unshifted
  maximizing scalar shapes: the explicit separate-price response earns the
  maximum cell revenue and the sum of the original scalar surpluses.
- **Part (iii), shifted posterior implementation.**
  `ShiftedShape.shiftedLaw_contraction` proves the affine contraction
  of the positive capped component toward its own mean by convexity and
  Jensen, leaving the nonpositive atom unchanged. It includes zero floors
  and atoms at zero. The shifted law has the exact comonotone rank
  representation almost everywhere, has measurable common-rank kernels
  and retains the exact finite tagged law.
  `ShiftedSorting.shifted_sorted_population` chooses the unshifted
  maximizing shapes once per category/type, constructs the contracted
  posterior law and common-rank assignment, and realizes the actual
  active-slot task-characteristic measure in every hidden-seed realization.
  `RankEconomics.shifted_cell_surplus` proves that for every positive shift
  (up to and including one), **every** revenue-maximizing realized-support
  menu earns exactly the sum of shifted floor revenues, supplies efficiently
  almost everywhere, and leaves precisely `(1-epsilon)` times the sum of
  the unshifted scalar surpluses. Zero-valued services need not be served.

### Actual direct mechanisms, variable workloads, and the sorting LP

The next layer aligns the verified rank economics with the supplier's actual
problem (SP), and proves the compact optimization and the rowwise upper
bound used in Appendix A and Supplement S2 of the public CP PDF
(blob `31ec3645891743ec50ab7a51949a3b967fb8e407`).

- **CellMechanism:** `CellMenu` defines measurable direct allocation and
  payment rules over the full bounded vector of reports with pointwise IC,
  IR and allocation feasibility. Integrability of all payments and utilities
  follows from IC/IR and bounded values, even if the original payment is
  negative. `cellPostedMenu` is a genuine direct IC/IR separate-price
  response, with inclusive-tail revenue for every real quote. Consequently
  `cell_SP_upper` derives the cell upper bound from the actual (SP)
  optimality condition and joint convex order, taking marginal convex order
  and the separate-deviation inequalities as **conclusions**, not assumptions.
- **CellAssembly:** `ActiveSlots` has exactly the declared category counts
  in each workload, including empty portfolios. `public_type_SP_upper`
  averages the actual joint-law SP bound over positive-mass workload cells
  and applies the finite exact-measure mixture inequality by category.
  `integrated_SP_upper` integrates the bound across arbitrary public types,
  given the actual row prior-mixture equalities and integrable aggregate
  payoff functions.
- **RankDirect:** constructs the full **joint** posterior vector law from a
  common rank and the actual separate-floor direct menu on the entire type
  interval. `rank_direct_cell` pulls every direct IC/IR menu back to the
  common-rank path, deriving the support and integrability assumptions
  and passing the revenue ceiling and positive-shift surplus rigidity to
  the actual seller problem. `rank_direct_floor_optimal` verifies optimality
  of the explicit floor menu even at epsilon zero.
- **JointMPC:** `joint_MPC_from_kernel` proves the complete multivariate
  mean-preserving contraction constraint by Jensen in the finite real
  vector space, using the actual conditional task-vector means.
  `shifted_joint_MPC` instantiates this for the shifted joint rank law.
- **FixedSortingEconomics:** `sorting_floor_integrated` and
  `sorting_guaranteed_integrated` establish the unshifted selected-menu
  and strictly shifted *every* optimal-menu payoff identities after
  averaging all active category slots and workloads and integrating over
  public types. These have payoffs B+(1-epsilon)S for the selected
  category-specific optimal shapes; the perturbation can approximate B+S
  arbitrarily closely. The separate menus are actual direct mechanisms,
  not just rank-specific allocations.
- **FiniteMeasureOrder:** continuous nonnegative tests characterize finite
  measure domination on compact metric spaces. In particular,
  `workload_mask_closed` proves that domination by a fixed measure
  restricted to an admissibility set is weakly closed even when the
  measurable admissibility set itself is not topologically closed.
- **SortingCompact:** `sortingLP_exists_max` constructs the compact
  auxiliary finite-measure LP with workload submeasures, full characteristic
  marginals on each category's own compact metric space, tagged posterior
  means, and dominated revenue cap measures. All marginal, convex-test,
  and rational-price-ramp inequalities are weakly closed. All feasible
  variables have a common finite mass bound derived from their marginals.
  Full revelation and the bounded revenue cap give a feasible LP point
  from any feasible sorting/workload assignment. The continuous objective
  attains its maximum; no externally assumed compact feasible set, no
  finite price grid, and no atomlessness assumption.
- **SortingRowPrices, SortingRowConvex:** continuous-test measure
  domination localizes to row inequalities almost everywhere. Countably
  many rational quote ramps imply **every real inclusive-tail price cap**,
  even at atoms: for q<p a sufficiently steep ramp at q equals q on the
  inclusive p-tail. Rational hinges and two affine tests imply row convex
  order on a single full-measure set. No uncountable union of null sets.
- **SortingRowDisintegration:** `sorting_tagged_row_upper` disintegrates
  actual tagged prior and posterior finite measures with the same public
  marginal, uses the Radon--Nikodym density of the dominated revenue
  measure, recovers row convex order and the unrestricted monopoly cap,
  and proves that the positive posterior welfare minus the cap is at most
  the integral of the scalar optimal value under the type marginal.
  It includes zero-mass categories.

- **SortingRowAttainment:** constructs the actual tagged posterior measure
  and a revenue measure with density equal to the measurably selected
  row's monopoly revenue. All continuous convex tests and price ramps
  hold (including unrestricted inclusive-tail prices and zero-mass
  categories), and the row objective attains the scalar optimum.
- **SortingAttainment:** identifies the actual tagged prior as the value
  pushforward of the characteristic sorting. Conditional prior laws
  are unique almost everywhere under the category's type marginal.
  `sort_to_LP` and `LP_to_sort` prove both directions of the auxiliary
  LP equivalence, and `sorting_exists_max` proves existence of an
  optimal feasible measure-valued sorting with actual conditional prior
  laws, rather than merely an auxiliary LP optimizer.
- **SortingValueIdentity:** `sorting_value_output_gap` verifies the
  identity of the category-measure objective with efficient output
  minus aggregate single-service gap: each row gap is its positive-part
  prior welfare minus its scalar value, as in (5). The prior welfare
  integral is exactly the corresponding characteristic-measure integral.

- **SortingConcavity:** `sortingLP_mix_feasible` and
  `sortingLP_mix_objective` prove that componentwise nonnegative mixtures
  of the four unnormalized measures preserve all eight LP constraints and
  that the objective is affine. Using both LP equivalence directions,
  `sorting_value_concave` proves the concavity claim for actual feasible
  sortings in Appendix A, p. 27, with the mixed sorting's own disintegrated
  prior, including zero-load rows.
- **SortingDensity:** for any feasible workload measures summing to the
  office law, Radon--Nikodym shares sum to one almost everywhere, obey the
  admissible workload masks, and induce a genuine measurable workload
  lottery. `loadMeasure_density`, `loadMeasure_integral_mean` and
  `sortValue_meanLoad` identify the category marginal and sorting objective
  with the paper's expected-workload weighted integrals. A row property
  holds under the category marginal exactly when it holds on positive-load
  rows under the office law. Null types are harmless, with a fixed fallback
  workload in the constructed lottery.
- **SortingConditionals:** disintegrates the actual category characteristic
  measures (nonempty compact metric characteristic spaces), and
  `sorting_characteristic_prior` proves that their measurable value
  pushforwards are the exact tagged conditional priors used in the LP.
- **SortingRowMixture:** `weighted_tagged_rows_ae` proves a general
  finite weighted-kernel identification lemma by equality of composition
  products, without dividing by a possibly zero row mass. The cell prior
  mixture follows from tagged population-law equality via
  `sorting_cell_prior_mixture`. `sorting_integrated_SP_tagged` derives the
  integrated SP upper bound in the actual category-marginal form, rather
  than assuming the pointwise prior mixture or right-hand-side
  integrability. Its remaining economic hypotheses are tagged prior
  population equality, joint MPC and seller optimality on occupied
  cells, and integrability of the aggregate realized utility.

- **CellOptimalBounds:** proves nonnegative and uniformly bounded expected
  utility of every optimal direct cell menu, even with signed payments;
  IC bounds the pointwise utility oscillation. Jointly measurable optimal
  response families have integrable weighted aggregate utility, requiring
  optimality only on occupied cells.
- **CellPolicyLaws:** disintegrates the actual finite joint signal and
  true-value portfolio laws, constructs the conditional mean by integration,
  and proves exact tagged prior and posterior identities and joint MPC.
  Zero-mass cells are allowed. **ActualPolicyUpper** uses those identities
  and the aggregate integrability theorem to remove separate row MPC,
  prior-mixture and utility-integrability assumptions.
- **PopulationSorting:** recovers the sorting from actual heterogeneous
  characteristic-cell population laws, with each active category slot
  counted exactly once. Office and task conservation and workload
  admissibility imply sorting feasibility; the expected-load marginal
  constraint is derived. The value-tagged law is the pushforward of the
  same actual characteristic measure. `population_policy_upper` proves
  the firm payoff bound by this recovered sorting, given its actual
  disintegrated kernels and a jointly measurable optimizing SP response.
- **DependentSlots / DependentSorting:** construct measurable joint kernels
  of dependent characteristic types with all prescribed slot marginals.
  The scalar shifted shape is implemented at the real office type;
  repeated office tags are removed using their almost-sure identity.
  The joint workload-cell population laws recover exactly both the
  original workload measures and the category sorting, without assuming
  a common characteristic space or treating padded slots as tasks.
- **RankCellPolicies:** `feasible_sort_rank_cells` takes a feasible sorting,
  disintegrates its characteristics, selects category-optimal scalar
  shapes, and constructs the actual joint rank-cell laws. The complete
  posterior vector is its actual conditional mean; its distribution is
  the common-rank law almost everywhere on occupied cells.
  `actual_rank_floor` gives a jointly measurable posted-floor maximizer
  at every shift, including zero, and the exact perturbed value;
  `actual_rank_guarantee` gives the same value for every optimal response
  at a strictly positive shift. `rank_weighted_value` identifies the
  weighted integral with the category-marginal sorting objective.
- **DependentPopulation:** `dependent_exact_population` uses two hidden
  rotations (Supplement S2, p. 44) to give each fixed office label the
  correct workload/portfolio law and exactly preserve each complete
  heterogeneous characteristic/rank cell population for every fixed
  seed, not only in expectation. Task-copy divisibility is modeled at
  the characteristic-measure level, not by an explicit injective
  matching of individual copy labels.
- **CompactArgmax:** a reusable Borel maximizing selection theorem for
  jointly upper-semicontinuous objectives with compact metric decision
  space, using closed-set projection and the existing constructive
  compact selector. This is a component of, not yet a proof of, the
  general compact-menu supplier best-response result.

Previous checkpoint (28 December morning): the actual policy upper bound and the rank-policy lower
construction and its economic payoff are now linked to the sorting
through the actual heterogeneous characteristic and conditional laws.
The precise remaining steps are general measurable maximizing supplier
response existence for arbitrary policies (the rank construction already
has an explicit optimal measurable response); package the proved upper,
attainment, exact population and perturbation results into a single
firm/guaranteed value theorem using the paper's quantifiers; relate exact
characteristic consumption to the paper's unused copy-label coordinate
if requiring an explicit individual physical-copy matching. No claim
is made that every arbitrary policy already has a measurable optimal
response, nor that Theorem 1 is a completed end-to-end Lean declaration.
No manuscript PDF has been modified.

### Countervailing Power: measurable SP and the population-level firm theorem

- **USCIntegral:** `usc_lipschitz_majorants` constructs continuous
  distance-penalized upper approximations to a bounded USC objective on
  a compact metric space. `usc_probability_integral` proves joint
  upper semicontinuity when both the probability measure (weak topology)
  and the compact decision vary. The proof uses dominated convergence,
  not a finite action or finite support restriction.
- **CompactMenus:** compact nonempty contract sets have a closed
  membership graph and continuous indirect utility. A jointly Borel
  utility-maximizing contract can be selected to maximize its payment
  among utility maximizers; the selected payment is jointly USC.
- **CellSellerExistence:** `signed_menu_dominated` shows that closing
  the nonnegative-payment outcomes of an arbitrary IC/IR direct menu
  with the outside option weakly dominates its profit pointwise,
  including at atom types. `measurable_cell_seller` proves existence of
  a jointly measurable exact maximizing SP response to **every**
  Markov portfolio-law kernel; payments, allocations and utilities are
  jointly measurable. The compact maximization is over continuous
  allocation and payment choices, not a price grid. Tie selection here
  establishes existence of an optimal SP response, not a tie-breaking
  assumption on the guaranteed value.
- **PolicySolutions:** `policy_from_population` derives genuine
  workload, signal and conditional-value kernels from any conserving
  characteristic population with standard Borel signals.
  `sortValue_prior_independent` proves that the objective is independent
  of versions of the disintegrated priors. `policy_solution_exists`
  and `policy_upper_fixed` establish nonvacuity and the upper bound
  against all measurable SP maximizers. `policy_rank_attainment`
  constructs actual policies for each feasible sorting with a chosen
  exact optimizing response for all shifts, and the specified
  payoff for **every** maximizing response at positive shifts. Its
  witness includes exact full characteristic-cell conservation for
  every hidden seed and the workload/portfolio law for every fixed
  office label. `population_firm_optimum` combines the existence of a
  maximal sorting, the upper bound for arbitrary signal spaces, an
  attaining policy/response, and nonvacuous policies guaranteeing
  arbitrarily close to the optimal value against all SP maximizers.
  Together with `sorting_value_output_gap`, this verifies Theorem 1(i)--(iii)
  and equation (8) in the exact characteristic-population formulation
  of the public CP PDF (p. 12, Appendix A and Supplement S2).
  Scope: the measure-valued population model counts and conserves all
  active slots and their characteristic masses exactly, including the
  full joint law in every hidden-seed realization. It does not separately
  construct an injective matching to a pre-labelled continuum of
  individual identical task copies (the unused third label in S2).
  Therefore the literal individual-copy implementation remains an
  additional modeling/implementation bridge, not a proved bijection.
  No change to the paper, no numerical example, no new axioms.

### 29 December morning: physical copy labels and aggregate tolerance duality

- **AtomlessRank:** `kernel_cdf_joint_measurable` proves joint Borel
  measurability of the CDF by rational upper cuts. `atomless_cdf_quantile`
  excludes a positive-length flat quantile interval by the exact
  quantile law and singleton mass zero. `atomless_rank_inverse` gives
  the uniform pushforward and almost-everywhere inverse, without a
  separate continuity assumption. `standardBorel_atomless_rank` lifts
  this through a measurable real embedding to atomless conditional
  kernels on standard Borel spaces.
- **CopyLabels:** `conditional_copy_labels` makes any conditional
  slot law atomless by adding an independent spare uniform label,
  even if the original slot law is atomic. `physical_copy_map`
  disintegrates the graph of the actual characteristic function,
  codes the entire slot-plus-spare-label, and pushes the finite
  population to its exact characteristic-times-uniform copy law.
  The decoder recovers the original labelled slot almost everywhere.
  `transported_copy_map` uses one disintegration and jointly measurable
  transport by the hidden seed; it does not need a jointly selected
  disintegration for each seed.
- **ExactPopulation / DependentPopulation / PolicySolutions:** the
  strengthened hidden-shift witness explicitly factors the assignment
  through the two office-label rotations; this is now retained by
  `policyExactPopulation` for the actual rank-policy construction.
- **SlotCopyPolicy:** `taggedSlotMeasure` represents every actual
  active slot of a category (workload and within-category slot have
  distinct tags), then `taggedSlot_transport` preserves the full
  measure under the concrete two rotations. The characteristic marginal
  is exactly the original population sorting's task marginal.
  `policy_physical_copy_implementation` attaches the copy assignment
  to the same policy witness as `population_firm_optimum`, for every
  category and every fixed hidden seed, including zero-mass categories.
  The constructed assignment is jointly measurable, exactly consumes
  the prescribed task characteristic-times-uniform copy population,
  and has a measurable left inverse almost everywhere (hence is
  injective on a full-measure subset for each seed). This resolves the
  physical-copy implementation bridge **modulo null sets**, consistent
  with the measure-valued population model and the unused third label
  in Supplement S2 (revised pp. 47--48). It does not prove a pointwise
  bijection including arbitrary null-copy labels, nor simultaneous
  pointwise injectivity for every seed on a common full-measure set.
  Together with the previous economic optimum, this verifies the revised
  Theorem 1 / Theorem A.5 and (8) in the continuum model up to null sets.
- **PayoffDuality / CellToleranceDuality / AggregateTolerance:** exact
  one-constraint duality over convex attainable (nonnegative revenue
  shortfall, nonnegative buyer surplus) pairs. Strict feasibility
  comes from an exact optimal menu. No closure, compactness, or
  attainment of the adversarial surplus infimum is required. The
  direct IC/IR cell menus and jointly measurable integrable families
  are closed under actual pointwise mixing, with affine payoffs.
  `aggregate_best_admissible` constructs an admissible jointly
  measurable exact maximizing family, and `aggregate_tolerance_tau`
  proves the fixed-policy identity in (S2) with strictly positive
  multipliers reparametrized by one common tilt `tau`. Shortfall is
  integrated across the entire population before imposing the tolerance.
  This is the duality component of **Theorem S5.1**, not its full
  tilted-law value characterization. The optimization over information
  policies, tilted-law contraction/implementation, and S5.2 sharp loss
  asymptotic remain unverified.

No numerical examples were formalized or manuscript files edited.

### 29 December evening: separate/central procurement and the conditional secure-profit bound

The reference PDFs are still the 28 December CP version at main `c5add25`
and the DP version at `0a85b6b`; the PDF blobs above are unchanged.

- **CentralPurchasing / PolicySolutions:** `central_purchasing` and
  `proposition1_central_purchasing` prove the revised CP Proposition 1
  for the characteristic-population sorting. The seller's whole-firm
  bundle permits use on every strictly positive input. Every feasible
  allocation (including randomized/fractional use) gives no more than
  the integral of positive values, and participation caps its price
  by that gross value. The explicit bundle attains this cap; every
  maximizing contract extracts the same payment and leaves zero
  procurement surplus. Adding the actual sorting's base return gives
  its central-purchasing payoff. The aggregate characteristic measure
  is fixed, as in the paper; the seller need not observe individual labels.
- **PolicySolutions:** `policy_rank_attainment_with_prices` strengthens
  the existing fixed-sorting result to retain the actual measurable
  category/public-type price schedule. Prices do not depend on the
  workload or the office's private rank. The optimal SP response is
  explicitly the direct posted-price menu, rather than merely an
  existential optimizer. `proposition2_separate_purchasing` sets the
  shift to zero and proves revised CP Proposition 2 at every feasible
  sorting, with the same exact-population witness and its attained
  `SortValue`. The separately proved physical-copy implementation
  applies to this witness as well. The old theorem API is preserved.
- **SecureKernel:** for an arbitrary Markov law of buyer variables
  conditional on the seller's refined information, the conditional
  inclusive-tail monopoly supremum equals the supremum over clipped
  rational prices (including atoms) and is measurable. The
  initial-information conditional law is the composition of the
  refinement and buyer kernels. `conditionalSecure_refinement` and
  `integratedSecure_refinement` show that additional seller information
  cannot lower expected secure profit. `secureKernel_initial_exact`
  derives the seller's exact lower bound from the common-a.e. buyer
  floor and obedience inequality and interim seller best response to
  arbitrary pure price deviations. `secureKernel_initial_bound`
  gives the quantitative positive-tolerance bound for the same composed
  law and arbitrary Markov quote kernels; `secureKernel_initial_sqrt`
  gives loss at most `(H+1) * sqrt δ` for `0 ≤ δ ≤ 1`.
  The hypotheses explicitly include integrability of actual interim
  seller earnings and the joint-law factorization. This is the
  conditional seller-profit part of DP Lemma 1, not yet the full
  matching-limit lemma. It does not assume any extra ex ante
  safe-deviation inequality, finite price support, or finite message set.
- **PayoffOuter:** `payoff_outer_bounds` proves integrability of actual
  traded payment and buyer payoff even when the quote distribution has
  no finite first moment. With the E3 conditional-moment identity
  tested against the acceptance decision, it proves `B ≥ -δ` and
  `B+S ≤ W`. At zero tolerance these are the remaining two inequalities
  of Lemma 1 for the actual joint law. The full weak-matching-limit
  argument, model-specific construction of the relevant conditional
  kernels and E3 identities, and implementation regions (Theorems 1,
  2 and 3(d)) remain unverified.

**Final sprint coverage:** CP revised main Theorem 1 / full A.5(i)--(iii),
equation (8), Lemmas 1 and 2 and Propositions 1 and 2 are verified in the
characteristic-population model (physical copies modulo null sets).
CP Propositions 3--5 and Corollary 1 have not been verified in full;
S5.1 fixed-policy duality is verified but the tilted-law characterization
and optimization are open, as is S5.2. DP Theorem 3(a)--(c) is verified;
Theorems 1, 2 and 3(d) remain open. This closes the scheduled two-week
sprint, not the entire mathematical project. Numerical examples and
experiments were excluded throughout.

### 30 December morning: continuous secure-profit tests and the actual matching frontier

The remote main was checked again at `c5add25ddf05d10eb91cf44492540e27d4247a3f`;
the CP and DP PDF blobs remain exactly the ones listed above.

- **ContinuousSecure:** `finite_strict_approx` constructs a finite
  measurable near-optimal quote rule for every bounded-price conditional
  monopoly problem. `finite_price_continuous_approx` uses finitely many
  compact inner approximations and Urysohn's lemma to approximate that
  rule by a bounded continuous quote, agreeing outside arbitrarily small
  marginal probability. `continuous_test_approx` and
  `continuous_test_le` prove the continuous strict-price representation
  in Appendix B.1, without assuming atomless conditional laws. Continuous
  ramps approximate each strict-price payoff from below, including at
  ties, proving `jointSecure_lsc` for the true disintegration of a joint
  probability law, even with varying marginals. `jointSecure_compProd`
  identifies it with any actual Markov factorization.
  `initial_joint_seller_bound` connects this representation to the
  interim equilibrium deviation and obedience inequalities; the
  initial-information law must be the composition of the actual kernels.
  `weak_limit_outer` and `weak_limit_outer_projected` pass buyer
  participation, seller secure profit and joint welfare inequalities to
  weak matching limits with vanishing equilibrium tolerance, with no
  continuity assumption on conditional kernels. The projected version
  keeps welfare on the original state space while the lower-value law is
  a continuous observation projection (including an uninformed seller).
  These are the integrated outer inequalities of Lemma 1; the stronger
  conditional-on-price limit inequalities in Appendix B.1 and the
  full-model E1--E4/Bayes factorization bridge are still separate targets.
- **SecureFrontier:** `jointSecure_mix` proves convexity under genuine
  probability-law mixtures; `independent_secure` and
  `jointSecure_ge_floor` identify the minimum at independence, while
  `jointSecure_le_mean`, `revealing_matching_secure`, and
  `secure_max_attained` verify the upper bound by the lower-value mean,
  equality for every revealing deterministic coupling, and attainment
  for atomless seller marginals. `actual_frontier_continuous` proves
  the attained continuous, nondecreasing and concave surplus frontier
  on the full compact fixed-marginal matching set, including continuity
  at the minimal feasible seller-profit budget, its lower bound by the
  lower-value mean (when the true value dominates that lower value), and
  saturation at the unrestricted welfare maximum. This supplies the
  frontier optimization part of Lemma 2; the specific identification
  of the efficient matching as PAM under strict supermodularity still
  needs a separate rearrangement argument.

No change to either paper PDF. CP coverage is unchanged. DP Theorem
3(a)--(c) remains verified; Theorems 1, 2 and 3(d) still require their
actual robust implementation constructions, not merely the region
assembly and outer bounds. No numerical examples were formalized.
