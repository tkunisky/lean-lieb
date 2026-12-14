# Comparing the all-orders proof with the first paper

The [paper in v1.0.0](https://github.com/tkunisky/lean-lieb/blob/v1.0.0/paper/paper.pdf) describes the earlier partial results.
The new theorem extends and supersedes them.
This comparison records three differences and no errata.
It covers the relationship between the two proofs, without assessing every claim in the paper.

1. **Order.** The [earlier theorem](../Lieb/Frozen/DominanceLargeOrder.lean) assumes $10^{132} \le n$.
   The [new statement](../LiebAll/Frozen/Dominance.lean) replaces that hypothesis by $1 \le n$ and uses the same character and immanant.
2. **Small orders.** The first paper uses external rational certificates for its results through Durfee rank 13 and order 211.
   The new proof establishes the [rank-eleven bound](../LiebAll/Rank/Eleven.lean) entirely in Lean, then starts the [cycle comparison](../LiebAll/Assembly/Small.lean) argument for large orders at order 144.
3. **Large orders.** The original [large-order argument](../Lieb/Assembly/ExplicitDominance.lean) and its refinements remain available.
   The [new comparison](../LiebAll/Assembly/Infinite.lean) uses signed cycle sums and a common lower bound for the permanent.
   From [order 6400](../LiebAll/Assembly/Threshold.lean) onward it needs only the original general width estimate.
