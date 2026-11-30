# Observable acquisition and normalized updates

For an admissible family of inputs, the value a consumer observes, the state a subsequent write needs, and the information that proves either property give different equivalence relations. This note characterizes two of them and gives a local factorization of integer products.

## Exact finite certificates

Fix an input ω, a family Ω of compatible inputs, observations aᵢ for acquired objects i, and a consequence f. A set S determines f at ω if any ω′ with the same observations on S has f(ω′) = f(ω). For each ω′ with f(ω′) ≠ f(ω), let D(ω′) be the indices where the observations differ. Then S is a certificate exactly when it intersects every D(ω′). The forward implication follows by contradiction using a missed D. The reverse implication applies a witness to any counterexample. For nonnegative additive acquisition costs wᵢ, the minimum certificate is the weighted hitting-set optimum. This is a certificate at the given input. A causal algorithm may have to acquire additional information to find or validate it. Nonadditive window costs require a different objective.

A joint certificate determines each component, and any set that determines every component determines the tuple. Thus its difference family is the union of the individual families. Parity on independent bits needs every bit even if someone proposes the correct output. For the pair (a or b, a or c), seeing a = 1 settles both consumers with a single read.

## Projective action

Fix a common finite dyadic grid and a partition of input coordinates. For each nonzero group, divide its integer vector by the signed GCD chosen to make the first nonzero entry positive. The resulting primitive vector p is unique within a rational proportionality class. The original group acts as (a p) · x = a (p · x), where a is the signed GCD. An exact realization may share storage of p across incidence sites. It may share the dot product when the selected coordinates supply equal x or when an independently verified relation supplies an equivalent product. The result holds over integer arithmetic. A machine implementation must still prove its treatment of overflow, rounding, ordering and accumulators. Gain in storage depends on the frequency and encoding cost of the atoms and multipliers.

## Cross-convolution and a common insertion

For a finite memory of key/value pairs in Euclidean space, write D for the atomic counting measure on keys and N for the vector-valued measure with the values as marks. At any query q, d(q) = L(D)(q) and n(q) = L(N)(q) are their finite exponential sums with L(μ)(q) = ∫ exp(q·k) dμ(k). The readout is n(q)/d(q). For a nonempty memory the denominator is positive. Equality of readouts on an open set is equivalent to

    N₁ * D₂ = N₂ * D₁.

Convolution multiplies finite Laplace sums. For the converse, expand the cross-product difference as a finite sum over distinct keys. Choose a direction outside the finite union of hyperplanes that identify two keys. Along a short line segment in the open set, the exponents are distinct. The first m derivatives at an interior point, for m support points, form a Vandermonde matrix with nonzero diagonal scaling. Every coefficient vanishes, coordinate by coordinate. This proves the equality of marked cross-convolutions. The proof requires a full-dimensional open set in the ambient space or the corresponding projected equality in a restricted subspace.

One construction convolves both measures with the same positive finite atomic measure C. The ratio cancels L(C)(q). On an integer lattice the same identity can be expressed in Laurent polynomials. Dividing out a common factor does not in general guarantee a positive integer memory.

An insertion of a fixed mark m at a chosen key changes a read r to (d r + w m)/(d + w), with w the exponential weight of the new key. If w > 0 and m ≠ r, two different original masses force different new readouts. Cross-multiplication gives the nonzero factor w (m - r) (d₂ - d₁). Consequently a statistic sufficient for all the current reads may be insufficient for even one shared insertion. Uniform duplication is a simple example. An update that inserts the current read itself at the given query is a degenerate case.

The Lean module proves the cross-product step and the scalar insertion result. Finite Laplace injectivity is the mathematical argument above. The independent verifier exhausts small truth tables and compares exact rational Laurent expansions and inserts. It also checks signed integer factorizations. These results concern the declared finite observations and arithmetic. Learned certificate availability, future-state completeness and hardware equivalence each require additional hypotheses.

## Transfer to finite-cost verification

For accepted blocks j let Cⱼ be all its actual acquisition and correction bytes and gⱼ the useful confirmed outputs, counting failed blocks even when gⱼ = 0. The sustainable aggregate cost is ∑Cⱼ / ∑gⱼ, when the denominator is positive. A candidate correct in isolation can still lose after the costs of discovering the needed set, reading the common producers, and resolving an alternate outcome. A host-to-device budget and the requests to a storage reader measure different interfaces.
