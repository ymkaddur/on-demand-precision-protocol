# Marginal restoration receipts and optional batch selection

Each accepted request `i` demands a finite list `D(i)` of immutable objects. An object identity includes its version and acquisition granule. A base receipt `P` contains only objects already paid for and readable for the complete chosen batch. Costs `c(g)` are nonnegative and additive for each transfer under the fixed granularity. There is enough lawful residence to purchase and keep every marginal object during the batch. Define

```
E(S) = (union of D(i) for i in S) \ P.
```

A complete receipt `R` has `D(i) ⊆ P ∪ R` for all selected `i`. Taking an object in `E(S)` and a request that needs it proves `E(S) ⊆ R`. Buying `E(S)` supplies every request. Therefore `sum c(g)` over `E(S)` is the exact marginal price in this model. If valid object prices are vectors of nonnegative natural numbers, the same receipt minimizes each component. This conclusion uses price additivity and a common choice of granularity for all components. Critical-path time, overlap between transfers and peak memory need separate models.

Let `K` be the number of accepted outputs, `B0` a paid base cost, `M` a mean cost budget, `b > 0` a uniform lower price, and `F` the number of distinct marginal objects. Then `b·F ≤ K·M − B0` follows from the cost bound. Dividing by `b·K` requires `K > 0`. Counting failed attempts, repeated eviction faults, kernel work and synchronous restore overhead can strengthen the lower bound. One immutable page repeated by 19 requests can contribute only once to this receipt; a page acquired twice after eviction must contribute twice to physical traffic. The string `ABAB` needs four reads with one slot and two with two slots under LRU. Changing the revision of a resource also invalidates the paid base entry for its old version.

## Optional, revealed batch

Give each offered request a scalar credit `r(i)` and charge a fixed startup `h` whenever any request is chosen. The exact optimum minimizes the sum of forfeited credits, startup and the marginal price. Put edges from the source to each request of capacity `r(i)`. Give each request edges to every one of its marginal objects and to one startup node. Each dependency edge has capacity `1 + sum r(i)`. Give the object-to-sink edge capacity `c(g)` and the startup-to-sink edge capacity `h`.

The empty selection costs `sum r(i)`. Hence no minimum cut crosses even one dependency edge. A cut keeping the requests `S` on the source side must also keep `E(S)` and the startup node if active. Conversely the cut with only those activated nodes reaches exactly the stated cost for `S`. A standard max-flow min-cut algorithm solves the optional problem. Lean checks the complete-cut contract, the penalty dominance and the optimum receipt for fixed selection. The executable verifier checks the actual network and compares it with enumeration over both request sets and all possible purchase receipts. Network construction requires access to the explicit demand incidence and its cost is part of an implementation.

This is a specialization of maximal closure. A mandatory target count changes the problem. Given a simple graph and `r ≥ 2`, make each edge an offered request for its two endpoints, with a unit price per endpoint. Accept at least `r(r−1)/2` requests with budget `r` exactly when the graph has an `r`-clique. A single scalar credit also does not generally identify every feasible point under a vector of simultaneous physical budgets. [Picard, Maximal Closure of a Graph and Applications to Combinatorial Problems](https://pubsonline.informs.org/doi/10.1287/mnsc.22.11.1268).

## Falsifiers and nonvacuity

The three requests `{a,b}`, `{a,c}`, `{a,d}` with prices `9,3,3,3`, credit 7 each and startup 1 jointly cost 19 versus lost credits of 21. Every singleton costs 13 and every pair 16. Group selection can be economical even when all independent decisions reject. If `a` is not actually reusable under capacity or changes revision, the three purchases of it cost 27 before private objects and startup. Successful amortization depends on actual common receipt validity.

An aligned block purchase can cover several logical ranges. Counting the ranges in that case overstates the minimum number of physical transfers. Use the physical block as the object, credit only the immutable chunks contained in the valid receipt and price the measured operation. If the implementation chooses between overlapping block sizes, the identity proves a lower bound inside each declared layout. The outer problem must optimize over permitted covers and respect their residency, version and timing constraints.
