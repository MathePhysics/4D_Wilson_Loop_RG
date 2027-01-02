# Testing convergence by changing the reflection margin

This is a fixed-geometry alternative to the [short-interval criterion](OPE_PAIR_CRITERION.md). The relative positions of the input fields and the shapes of all Wilson contours stay fixed. We compare the errors of the best single-field approximations at two positive distances from the reflection plane. The tests here concern **normalised residuals** and require no estimate on each constant of the marked recursion.

Use the common periodic infinite-volume reflection representation and the hypotheses of [the fixed-separation note](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity). We write $T(h)=\exp(-hH)$, $H\geq0$, for translation further into the positive half. The identity is in every output space. Scalar products are linear in the second entry.

## 1. Translating the inputs and the approximation space

Fix a finite admissible input $X$, possibly mixed, and one output point. Translate them together along the time normal. Write $v(s)$ for the input vector when the output point is at $se_0$, and let $s$ range over an open interval where the entire list and the point have positive margins. One can include finite linear combinations of alternatives. A registered Wilson list is translated as a whole with its numerical divisions. For real translations use the action on the reflection space. Only its matrix elements with polynomial lists are needed.

Let $U_D(s)$ send a coefficient column to the corresponding combination of single polynomial vectors through weight $D$ at $se_0$. Take the same independent physical basis at every $s$. Use
$$
 G_D(s)=U_D(s)^* U_D(s)\;,\qquad b_D(s)=U_D(s)^*v(s)\;,\qquad
 c_D(s)=G_D(s)^{-1}b_D(s)\; .
$$
For the projection $P_D(s)$ onto the range of $U_D(s)$ put
$$
 r_D(s)=v(s)-U_D(s)c_D(s)\;,\qquad
 E_D(s)^2=\|r_D(s)\|^2=\|v(s)\|^2-b_D(s)^*G_D(s)^{-1}b_D(s)\; .
 \tag{1}
$$
These matrices are finite and invertible by the rank result of P and the positive-time translation argument. By [the single-field translation lemma](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) the closed range over all weights has the same projection $P$ at every $s$. It reduces $T(h)$ because the translates of single fields belong to the same closed space and $T(h)$ is self-adjoint. In particular $P$ commutes with spectral functions of $H$.

Write $r(s)=(1-P)v(s)$ and $\delta(s)=\|r(s)\|$. Then
$$
 \begin{aligned}
 r(s+h)&=T(h)r(s)\;,\\
 r_D(s+h)&=(1-P_D(s+h))T(h)r_D(s)\;,\\
 E_D(s)&\downarrow\delta(s)\quad(D\to\infty)\; .
 \end{aligned}
 \tag{2}
$$
The middle line uses $U_D(s+h)=T(h)U_D(s)$, including all lower weights. The projection itself need not commute with $T(h)$. By injectivity of positive-time translation, $\delta$ either vanishes identically or is positive everywhere on the interval. Likewise if any $E_D$ vanishes at one point the input is already represented at that same finite order throughout the interval. In the sequel exclude this trivial case for expressions involving division by $E_D$.

## 2. The energy identity

At every interior $s$ the columns and $v(s)$ belong to the domain of every power of $H$ and are differentiable with derivative $-H$ applied to the corresponding vector. Indeed take a smaller common margin first, then use the bounded operators $H^j T(\epsilon)$ for $\epsilon>0$. The finite normal equations give differentiability of the coefficient column. Orthogonality of $r_D$ to $U_D$ now gives
$$
 \begin{aligned}
 r_D'(s)&=-H r_D(s)-U_D(s)c_D'(s)\;,\\
 -\frac{1}{2}\frac{d}{ds}E_D(s)^2
      &=\|H^{1/2}r_D(s)\|^2\; .
 \end{aligned}
 \tag{3}
$$
The changing coefficients introduce no error in this identity. One can compute the right hand side by differentiating (1) alone, without defining an equal-time point operator. For $s_0<s_1$ in the interval, write
$$
 \mathcal E_D(s)=\frac{\|H^{1/2}r_D(s)\|^2}{E_D(s)^2}\;,\qquad
 \int_{s_0}^{s_1}\mathcal E_D(s)\,ds
       =\log\frac{E_D(s_0)}{E_D(s_1)}\; .
 \tag{4}
$$

**Sufficient test.** If along any sequence $D\to\infty$ the integral in (4) is unbounded on one fixed compact interval of positive length, the fixed-separation OPE is exact for $X$ against every opposite list. Indeed $E_D(s_0)\leq\|v(s_0)\|$, so $E_D(s_1)$ tends to zero on a subsequence, and (2) proves the assertion. Any rate of divergence suffices. For instance a lower bound tending to infinity on measurable subsets of length bounded below would suffice. This is a condition on the actual residual for the chosen product. A lower spectral bound on the entire orthogonal complement of a finite-dimensional space is not required.

**Necessary behaviour if a component is missing.** If $\delta>0$, the functions $\mathcal E_D$ converge in $L^1([s_0,s_1])$ to the finite nonincreasing function
$$
 \mathcal E_\infty(s)=\frac{\|H^{1/2}r(s)\|^2}{\delta(s)^2}\; .
$$
To prove this put $u_D=r_D-r$. This lies in the range of $P$, so both its scalar product and its energy pairing with $r$ vanish. Subtract (3) for $r$ from (3) for $r_D$. One obtains the exact tail identity
$$
 2\int_{s_0}^{s_1}\|H^{1/2}u_D(s)\|^2\,ds
       =\|u_D(s_0)\|^2-\|u_D(s_1)\|^2\longrightarrow0\; .
 \tag{5}
$$
In particular $\|u_D(s)\|$ is uniformly small on this interval. Divide the energy decomposition by $E_D(s)^2\geq\delta(s_1)^2>0$ to get the claimed convergence. Finally differentiation of the spectral integrals gives $\mathcal E_\infty'=-2\operatorname{Var}_{r/\delta}(H)\leq0$. No monotonicity of the finite-order mean energies is assumed.

## 3. A test with just two finite Gram systems

Let $h=s_1-s_0$ and define the error incurred by retaining the old coefficient column at the later margin,
$$
 F_D=\|T(h)r_D(s_0)\|\; .
$$
The cost of retaining those coefficients has the exact decomposition
$$
 F_D^2=E_D(s_1)^2+
     \|G_D(s_1)^{1/2}(c_D(s_1)-c_D(s_0))\|^2\; .
 \tag{6}
$$
Indeed $T(h)r_D(s_0)=r_D(s_1)+U_D(s_1)(c_D(s_1)-c_D(s_0))$, an orthogonal sum. All terms can be calculated from finite Gram matrices at the two margins and the respective input norms.

**Second sufficient test.** Exact saturation for $X$ follows if
$$
 \limsup_{D\to\infty}
 \frac{\|G_D(s_1)^{1/2}(c_D(s_1)-c_D(s_0))\|^2}
      {E_D(s_1)^2+\|G_D(s_1)^{1/2}(c_D(s_1)-c_D(s_0))\|^2}>0\; .
 \tag{7}
$$
In words, it suffices that recomputing the best coefficients removes a positive fraction of the squared transported error infinitely often. If $\delta>0$, then $T(h)r_D(s_0)$ and $r_D(s_1)$ tend to the same nonzero vector by (2). The numerator tends to zero and the denominator tends to $\delta(s_1)^2$. This proves the test. Raw Euclidean norms of coefficient differences cannot replace the metric in (6). For instance a poorly conditioned basis can have large coordinate changes with negligible vector change.

Both tests are sufficient. If the errors tend to zero together at both margins, (4) could still stay bounded. Likewise (7) need not follow just from strong convergence. The advantage of (7) is that the required fraction is dimensionless and may be arbitrarily small as long as it has positive upper limit. Neither test requires taking an input gap to zero.

## 4. An exact calculation at the Maxwell limit

Take the limiting bilinear $B_{II}=\sum_\alpha\mathcal N(F_I^\alpha F_I^\alpha)$ of [the coefficient note](OPE_UV_COEFFICIENTS.md#5-a-polynomial-check). Write $v_x=[B_{II}(xe_0)]$ and $K_0>0$ for the constant such that $\langle v_x,v_y\rangle=K_0(x+y)^{-8}$. Use the centre $se_0$ and input $v(s)=v_{s+t}$ with a fixed $t>0$. This example is a single translated bilinear. It tests the sensitivity of the criteria even when the exact expansion is known.

For $x>0$ put $z_s(x)=(x-s)/(x+s)$ and $\rho_s=z_s(s+t)$. For $D\geq4$ put $m=D-3$, the first omitted excess weight above four. Then
$$
 \langle v_x,r_D(s)\rangle
 =K_0(2s)^{-8}(1-z_s(x))^8(1-\rho_s)^8
       \sum_{j\geq m}\binom{j+7}{7}\big(z_s(x)\rho_s\big)^j\; .
 \tag{8}
$$
To check this, use the ball coordinates of [the coefficient calculation](OPE_UV_COEFFICIENTS.md#1-passing-to-the-ball). The two points are collinear with the centre, with signed ball coordinates $-z_s(x)$ and $-\rho_s$ along the time axis. The two-form Jacobian on this axis is scalar on the components in that convention. The homogeneous series of the bilinear has orthogonal weight $4+j$ at order $j$. The cross kernel is therefore obtained by expanding
$$
 (x+s+t)^{-8}
  =(2s)^{-8}(1-z_s(x))^8(1-\rho_s)^8
                      (1-z_s(x)\rho_s)^{-8}
$$
in the product of the two ball coordinates and keeping the indicated orders. This also follows by polarising the one-leg computation there and taking the two Wick contractions.

Taking $x=s+t$ gives, uniformly on compact intervals of positive margins,
$$
 E_D(s)^2\asymp_{s_0,s_1,t} m^7 \rho_s^{2m}\; .
 \tag{9}
$$
Indeed the first omitted term is a lower bound, and the ratio of the $m+j$ binomial coefficient to that at $m$ is at most $(1+j)^7$. Thus the integral in (4) is
$$
 m\log(\rho_{s_0}/\rho_{s_1})+O(1)\; ,
$$
which tends to infinity.

For the second test take $x$ so large that $z_{s_0}(x+h)>\rho_{s_1}/\rho_{s_0}$. This is possible since that ratio is strictly less than one. By self-adjointness of $T(h)$, Cauchy–Schwarz and (8),
$$
 F_D\geq\frac{|\langle v_{x+h},r_D(s_0)\rangle|}{\|v_x\|}
      \geq c\,m^7\big(z_{s_0}(x+h)\rho_{s_0}\big)^m\; .
$$
Here all the terms have the same sign. Equation (9) yields $E_D(s_1)/F_D\to0$. Thus the fraction in (7) tends to **one** for any fixed positive change of margin. This example uses the exact homogeneous weight decomposition in the limiting Maxwell theory. Its finite-block convergence from Yang–Mills does not prove the same ratio for arbitrarily large $D$ at a fixed Yang–Mills separation.

## 5. Application to the question of completeness

In the infinite-volume representation it would suffice to establish either test for every pair of basis labels, including physical derivatives, at one common pair of distinct positions. The choice between the two tests and the interval of margins can depend on the labels. The pair geometry relative to the expansion point is kept fixed under each test. By (2) a result on any one interval carries back to the original margin. The [single-pair reduction](OPE_PAIR_CRITERION.md#1-a-single-pair-of-positions-suffices) gives the full four-point identity and [the interval argument](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) then gives every polynomial product.

For an individual Wilson list the same tests give exact identification of its expansion against every opposite list. If the polynomial four-point identity also holds, the [vacuum test for Wilson intervals](OPE_WILSON_INTERVALS.md) then applies. Shape differentiation is unnecessary here.

The [fixed-weight margin transfer](OPE_MARGIN_TRANSFER.md) treats a different limit, where the cluster itself shrinks. It gives no large-$D$ lower bound in (4) or (7) for a product at fixed positive diameter. These are new sufficient tests, not an assertion that the interacting correlators pass them.
