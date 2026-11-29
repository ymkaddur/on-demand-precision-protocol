# A finite certificate for normalized scalar summaries

Let `z,w > 0` be masses and `n,m` their signed numerators. A common future contributes mass `s ≥ 0` and mean mark `u ∈ [a,b]`. Its updated reads are `(n+su)/(z+s)` and `(m+su)/(w+s)`. Multiple future atoms reduce to these two descriptors at a fixed query.

For a positive tolerance `e`, define `A=nw−mz` and `B(u)=n−m+(w−z)u`. For each endpoint and each sign `σ ∈ {−1,1}` form

```text
c = ezw − σA
b₁ = e(z+w) − σB(u)
```

**[L]** Every future read differs by at most `e` exactly when all four pairs satisfy `c ≥ 0` and either `b₁ ≥ 0` or `b₁² ≤ 4ec`. The sign test multiplies by the positive common denominator and gives the quadratic `es²+b₁s+c`. Its minimum on the nonnegative half-line occurs at zero or at `−b₁/(2e)`. At fixed mass the signed difference is affine in the mark, so the endpoints suffice. A failed test provides a mass and endpoint attaining a strict violation. All predicates can be evaluated by rational arithmetic on rational input.

**[L]** For zero tolerance and a nondegenerate mark interval, universal equality recovers both the masses and numerators. Equal normalized reads alone can have error `1/3` after a common append. Take masses 1 and 4, both numerators zero, appended mass 2 and mark 1. A one-point allowed interval can admit distinct masses giving identical reads for every append.

**[L]** Writing `z=p²,w=r²` with positive roots, the sensitivity factor `s/((z+s)(w+s))` attains its maximum `1/(p+r)²` at `s=pr`. Clearing denominators leaves `(s−pr)² ≥ 0`. The identity `centered_transport` separates a centered numerator discrepancy from this scale term. These statements specialize the quadratic minimum and linear fractional interpolation to a constructive decision procedure for a shared continuation.

A change of query, asymmetric erasure or a feedback policy with different future inputs needs its own relation. The module assumes exact real arithmetic. The verifier evaluates 7,200 rational instances, including zero tolerance and equal endpoints.

```sh
lake build
lake env lean scripts/ContinuationPins.lean
python scripts/continuation_witness.py
```
