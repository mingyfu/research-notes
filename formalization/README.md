# Lean formalization of Research Notes

The source is the pair of public PDFs at repository commit
[`83cd82b`](https://github.com/mingyfu/research-notes/tree/83cd82b956ce52010bec4e3bc6d843304ad5fd33).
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

## Verified scope

| Paper | Manuscript location | Lean coverage |
| --- | --- | --- |
| Countervailing Power through Task Assignment and Information Design | Section 3.1, pricing calculation before Lemma 1 | For the specified capped equal-revenue tail, including purchase at the cap, revenue is bounded above by the floor and is constant on the floor-to-cap interval. The floor price clears the market. |
| The Distributive Power of Platforms | Lemma 1, Appendix C.1 | The finite weighted threshold-deviation bound with buyer and seller regret, for a fixed initial seller information set. |

Neither file proves the corresponding full manuscript lemma. In particular, the
first does not construct a posterior experiment or prove the existence or
optimality of a convex-order contraction. The second does not yet take a
conditional supremum across seller information sets or pass to weak limits.
