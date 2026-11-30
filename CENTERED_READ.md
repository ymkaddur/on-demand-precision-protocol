# Centered residual bounds for a normalized read

Consider a finite causal read with scores sᵢ and values vᵢ. Partition the visible indices into blocks. For an unopened block C, let n be its size, μ its mean score and m its mean value. The centered scores δᵢ = sᵢ − μ and values νᵢ = vᵢ − m each sum to zero. Write w = n exp(μ), a = mean exp(δᵢ), and c = mean exp(δᵢ)νᵢ. This block contributes wa to the denominator and w(am + c) to the numerator. The stored representative uses w and wm. Exact blocks can contribute their measured mass and weighted mean.

## Two bounds per block

Suppose |δᵢ| ≤ r, ‖νᵢ‖ ≤ R, mean δᵢ² ≤ K₂ and mean ‖νᵢ‖² ≤ V₂. Jensen and the secant of the exponential give 1 ≤ a ≤ cosh(r). The identity exp(x) = 1 + x + x²∫₀¹(1−t)exp(tx)dt gives a−1 ≤ β(r)K₂, where β(r) = (exp(r)−1−r)/r² and β(0) = 1/2. The integral coefficient increases with x.

Since mean νᵢ = 0, we can subtract any scalar from its weight. Subtracting cosh(r) gives ‖c‖ ≤ sinh(r)R. Subtracting 1 and applying Cauchy–Schwarz gives ‖c‖ ≤ exp(r)√(K₂V₂). The reader can use the smaller bound in each pair. For a dot-product query, ‖q‖ times the maximum key residual gives r, and ‖q‖² times the mean squared key residual gives K₂. A linear consumer may use the residuals of its projected values.

## Certificate at the reader

Let Z₀ and A₀ be the mass and normalized output using representatives for the remaining closed blocks. Then Z ≥ Z₀ > 0 and

`Z(A − A₀) = Σ_closed w[(a−1)(m−A₀) + c]`.

The first term is centered at the candidate reading itself. This makes the bound invariant under a common translation of the values. For a scalar consumer, with d = m − A₀, the interval for (a−1)d is `[min(0,d) U, max(0,d) U]`, where U is the mass bound. Add the signed intervals and the symmetric bounds for c, dividing by Z₀ after obtaining an interval that contains zero. For a vector read, sum the L2 contributions and divide by Z₀. A bound B ≤ τ‖A₀‖/(1+τ) certifies relative L2 error at most τ when ‖A‖ is positive. The case B = ‖A₀‖ = 0 gives equality.

The proof is in real arithmetic. An implementation needs either outward-rounded bounds or a separate rounding proof to turn floating-point decisions into certificates. Masking must precede the partition. Updates that split a block, such as removing one of its positions, can invalidate its mean. For example, two equal-score values 1 and 3 summarize to 2, and exposing only the first gives 1. In a block with scores 0 and 14, a rare large value on the second position can force expansion. With uniformly broad heterogeneous blocks the reader can open all groups, paying for the summary and the original read.

[RefineKV](https://arxiv.org/html/2611.28171v1#A1) gives the representative construction, Jensen–secant mass control and a decomposition of mass and within-cluster distortion. [Attained signed envelopes](https://github.com/ymkaddur/on-demand-precision-protocol/pull/8) gives prior signed bounds for normalized reads. The contribution here is the centered residual identity with a candidate-relative signed interval, the paired second-moment bounds and the candidate-only relative test. `CenteredRead.lean` checks the algebraic shift, scalar residual, signed normalization and relative test. The exponential and norm inequalities above are proved here in prose. The development addresses a single read, with all remaining backing bytes charged when opened.
