# From a simultaneous confidence event to a cumulative gap bound

Work with a finite set of arms and a fixed comparator b. At a particular outcome, all empirical means through rounds t < T lie in their two-sided confidence bands. At every such round the selected score is at least the comparator's score. The sum of the radii at the selected arms is at most B.

Prove that the sum of the mean gaps against b is at most 2B. Derive the per-round inequality, aggregate it over exactly the first T rounds and apply the budget. This is pathwise. You have no independence, probability bound or global optimality hypothesis on b. T may be zero.

Use the supplied fixed Lean statement, the search and Lean tools, and the allowed proof fragment. Return only a proof body. The task does not permit changing the signature or imports. The relevant project lemmas are searchable under BanditRLProof.UCB. Basic finite sums and real inequalities are available.
