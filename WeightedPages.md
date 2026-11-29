# Enclosures for weighted observations

Let a fixed part of an observation contribute a marked sum $n$ and a mass $z$. The remaining marks are $v_i$. Their weights vary independently in closed intervals $[l_i,h_i]$. Assume that the total mass is positive at every admissible vector.

**Sharp threshold.** The normalized read is at least $t$ throughout the box precisely when

$$
n-tz+\sum_i c_i(v_i-t)\geq 0,\qquad
c_i=\begin{cases}l_i & v_i\geq t,\\h_i&v_i<t.\end{cases}
$$

Multiplication by the positive mass gives a linear expression. Its minimizing endpoint in each coordinate depends on the sign of the centered mark. The box contains the combination of all those endpoints. With one weight in $[1,2]$ and one mark equal to one, the normalized read is always one. Independent bounds on the numerator and denominator give a lower bound of one half.

**Centered page.** Choose a representative $m$. Suppose $R$ bounds all $|v_i-m|$ and $K$ bounds $|\sum_i(v_i-m)|$. Every real pivot $r$ satisfies

$$
\left|\sum_i w_iv_i-m\sum_iw_i\right|
\le R\sum_i|w_i-r|+|r|K .
$$

Expand the expression into $\sum_i(w_i-r)(v_i-m)+r\sum_i(v_i-m)$ and apply the triangle inequality. The same page can use different pivots for different reads. Constant weights and an exact page mean give zero error. The empty page satisfies both identities.

The first theorem is sharp over independent boxes. The second also applies to dependent weights. It bounds one coordinate at a specified read. If two histories have one marked value of one with masses one and two, both initially read one. Appending the same zero mark of unit mass changes the reads to one half and two thirds.

The additional lemmas give one-sided enclosures when total weight, total mark and scalar bounds are supplied. Every declaration concerns finite sums over the reals. The module includes an axiom query for each theorem.
