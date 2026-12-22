# Scope of the formalization

All nine compared statements have Lean proofs. They use no external proof
certificates or additional mathematical hypotheses beyond their signatures.

## What the matching reduction proves

C4 counts the perfect matchings above each 2-factor. Its positive count implies
that every such factor occurs. The converse fact that each perfect matching
projects to a 2-factor is also part of C4. It follows from the library lemma `tutteProject_is_two_factor`
in `PaletteIndexBiregular/TutteProjection.lean`. It has an explicit axiom query
in `PaletteIndexBiregular/Verify.lean`. The bound on the matching potential
follows from the per-vertex bound of four. No polynomial running time for
decision or construction is formalized.

## Local stopping and the number of exchanges

For (3,5), `claim_1_2_of_no_exchange` proves the cut inequality when no
admissible alternating exchange in the reduced graph decreases the potential.
Threshold zero tests all unmatched starting vertices. Threshold four tests
only vertices whose removal gain is at least four. The latter condition
suffices even if a move from a lower-gain vertex could improve the matching.
`claim_1_2_of_no_gain_exchange` allows one arbitrary shortest path per
eligible reachable pair. The cut gives an MF-subgraph for the same matching.

For simple graphs with degrees 2r−1 and 2r+1 at r equal to three or four,
`claim_3_1_of_no_exchange` gives the first-layer cut at a local minimum.
The exchange proofs in `PaletteIndexBiregular/LocalExchange.lean` start
from any admissible matching in the first case and any matching saturating
the higher-degree side in the second. Every improving run has length at
most its starting potential. A terminal run exists in each case. The bounds
are four times the number of unfixed vertices on the degree-five side, and
13 or 38 times the size of the higher-degree side, respectively.

## T2.4 remains outside Lean

The polynomial running time claim covers the five-versus-six decision,
cyclic interval coloring and palette-optimal coloring. It is the one claim
excluded from the nine proved claims out of ten assessed. Counting improving
moves leaves the work per search open. The formalization contains no
costed breadth-first search, matching, circulation or coloring algorithms.
The argument uses bipartite augmenting paths, Edmonds’ matching algorithm,
integral flow and alternating-path coloring. Applying their time bounds
would also require a representation of the reductions and an accounting
of their costs. No runtime assumption enters the nine Lean proofs.

## What the examples test

The H1 and H2 examples in `PaletteIndexBiregular/Sanity.lean` test the entire
three-vertex part of the complete bipartite graph with parts of sizes three
and two. At k = 2 there are no regular parts to remove. C9 gives the general
condition after removing k−2 regular parts.

## Other degree pairs

The general cyclic interval and palette-index conjectures for arbitrary degree
pairs remain outside these statements. In C7, the first-layer bound uses simplicity
and r equal to three or four. In C8, the factor bound concerns exactly 2r+1
available colors. The 32-vertex example shows why extending this bound to every
color budget would fail. C9 gives gap and equality criteria under the stated
arithmetic conditions on the degrees.

AI systems carried out the mathematical research and Lean formalization. No human mathematician has yet refereed the proof.
