# Signed envelopes for normalized finite measures

Let each weight $w_i$ lie in the closed real interval $[a_i,b_i]$. Assume all lower bounds are nonnegative and at least one is positive. For real marks $v_i$, every admissible normalized mean exceeds $t$ exactly when

```math
\sum_i \min\{a_i(v_i-t),\ b_i(v_i-t)\} > 0.
```

Each term is affine in its weight. Choosing the left endpoint when its coefficient is nonnegative and the right endpoint otherwise attains the sum. Multiplication by the positive mass converts the normalized comparison into this signed test. Zero-width intervals at zero allow a mask. For a vector read, apply the statement to its scalar projections. A margin for every coordinate is sufficient for a box of output coordinates. Strict threshold comparisons assign ties to the false branch.

A group constrained to use a common weight can sum its signed coefficients before selecting an endpoint. With weights in `[1,3]` and coefficients `1,-1`, the tied minimum is zero and the independent minimum is minus two. For a cell with only its mean and range available, the chord of the positive-part function bounds its total positive mass. The identity in `endpoint_positive_part` turns this chord into a conservative bound on the signed numerator.

A feedback state may store positions, masks, earlier observations and an arbitrary state transition. At each reachable state the true branch requires a strictly positive lower bound. The false branch requires a nonnegative lower bound on the reversed coefficients. The induction in `follow_of_separation` proves equality of both runs at every finite horizon. Its obligations apply along the region closed under the proposed policy. With marks `(0,1)` and `(1,0)` the uniform-weight means agree. Changing the weights to `(1,2)` gives the distinct means `2/3` and `1/3`.

The interval test attains the exact worst case over the rectangular weight set. A chosen weight parametrization can realize a proper subset of that set. Functional bounds through later continuous calculations require their own propagation estimates. The formal results concern real arithmetic.

The construction combines finite affine minimization on a box, the positive denominator test for a mean and the secant bound for a convex function. Its contribution here is the attainable certificate together with mask handling, the effect of tying weights and induction through a state-dependent choice of the next test. A single pass over the signed coefficients evaluates the minimum and constructs an attaining weight vector. The rational verifier enumerates corners independently and compares normalized means, including ties at the attained optimum. Run `python3 scripts/check_signed_envelope.py` to reproduce this finite check.

Build the package with the versions in `lean-toolchain` and `lake-manifest.json`. Run `lake build` and `lake env lean scripts/AuditSignedEnvelope.lean` from the repository root.
