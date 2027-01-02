# A uniform estimate for the leading Gaussian evolution of a mark

The [fixed-length word estimate](OPE_WEIGHT_BOUNDS.md#5-fixed-word-length-for-every-output-weight) applies to the deterministic diagonal on each ordinary Taylor degree. In fluctuation units the leading map in [P, equation (13.1)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1860) also makes Gaussian contractions between legs of a mark. We give a choice of the leading equation corrections for which the **whole leading map** is diagonal by particle number after a single Wick change of coordinates. We also bound the change in the tree norms.

Use the common limiting Hessian $K$ and the infinite-grid covariance $\Sigma$ on linear tree variables of [P, Section 23.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2985). The statement concerns the leading map in those units. A change of strength, the nonlinear remainder of the saddle calculation and the mandatory part of the original history all require additional estimates.

## 1. Cost of rewriting the polynomial

For a polynomial $P(v)=\sum_{r=0}^N a_r[v^{\otimes r}]$ in tree variables, use P's Taylor coefficient convention, including the factorial. Put
$$
 \mathcal W_\Sigma P(v)=\mathbb E P(v+\phi)\;,\qquad
 \mathbb E \phi\otimes\phi=\Sigma\; .
$$
This is the polynomial of coefficients of the normal products in $P$. The operation with covariance $-\Sigma$ means the signed contraction formula. It is the inverse of $\mathcal W_\Sigma$, by the finite series for the exponential of the second derivative operator. We work with finite polynomials first and extend by the bounds below. The same operation on a vector polynomial acts on its components.

**A covariance bound.** For a nontree bond at distance $s$ its tree variable is the sum over a strip of at most $s$ elementary plaquettes by [the coordinate-order rectangle count](OPE_WEIGHT_BOUNDS.md#1-the-tree-quotient). The covariance on elementary curls is bounded on $\ell^2$ by the bounded Fourier multiplier in [P, line 1905](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1905), or by the lower curl bound for the energy. The plaquettes of a strip do not repeat. Thus the variance of one tree variable costs at most $C(1+s)$. By Cauchy–Schwarz, for two bonds of maximum distance $s$,
$$
 |\Sigma_{ef}|\leq C(1+s)\; .
 \tag{1}
$$
The colour covariance is diagonal. The linear power in (1) matters when the degree grows.

Let $0<\kappa'<\kappa\leq\kappa_*$ and put $\delta=\kappa-\kappa'$. For either sign in the Wick change and $0\leq 2j\leq r$ the piece taking degree $r$ to degree $r-2j$ satisfies
$$
 \boxed{\displaystyle
 \|(\mathcal W_{\pm\Sigma}a_r)_{r-2j}\|_{E_{r-2j,\kappa'}}
    \leq
      \frac{r!}{(r-2j)!}
      \left(\frac{C}{\delta}\right)^j
      \|a_r\|_{E_{r,\kappa}}\; .}
 \tag{2}
$$
For $j=0$ use the inclusion of exponents. Otherwise the number of choices of $j$ disjoint pairs is $r!/(2^j j!(r-2j)!)$. Each product of entries costs $C^j(1+s)^j$ at maximum radius $s$. If using Euclidean colour tensors, each pair contraction costs at most a further $\sqrt{\dim\mathfrak g}$. The remaining support weight is bounded by $e^{\kappa' s}$. Now
$$
 \sup_{s\geq0}(1+s)^j e^{-\delta s}
       \leq e^\delta \delta^{-j} j!\; .
$$
This cancels the pairing factorial in the denominator. Absolute summation over the old tuple proves (2), including the fully contracted constant.

For clarity, with a fixed exponent loss the sum of the new coefficient norms from a single degree is at most $C_1^{r+1}r!$ times the old norm. On inputs of ordinary degree at most $\lfloor D/2\rfloor$ this is at most $C_2^{D+1}\sqrt{D!}$ since $(r!)^2\leq(2r)!$. This restriction on the **input degree** is genuine. Contractions to low weights may start in degrees far above $D/2$.

An alternative estimate uses the norm
$$
 \|a\|_{\kappa,b}=\sum_{r\geq0}r!\,b^r\|a_r\|_{E_{r,\kappa}}\; .
$$
For $b^2\geq2C/\delta$, summing (2) gives
$$
 \|\mathcal W_{\pm\Sigma}a\|_{\kappa',b}
       \leq2\|a\|_{\kappa,b}\; .
 \tag{3}
$$
This is uniform in the upper degree $N$. Completion works on this weighted space, but the original ladder of P is not assumed bounded in this norm.

## 2. An exact identity in every degree

Let $\mathcal L$ be the Gaussian conditional map $P\mapsto \mathbb E_Z P(B_{\rm tr}v+Z)$ and $A$ the deterministic substitution $P\mapsto P(B_{\rm tr}v)$. Include the corresponding tree coordinate changes in the covariance of $Z$. By [P, lines 2994–3007](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2994),
$$
 \operatorname{Cov}Z+B_{\rm tr}\Sigma B_{\rm tr}^{\,t}=\Sigma
$$
on tree variables. Consequently
$$
 \mathcal W_\Sigma\mathcal L = A\mathcal W_\Sigma\; .
 \tag{4}
$$
Indeed the two independent Gaussian contributions on the left have just the summed covariance above. This holds as a polynomial identity, before taking the physical readings. Translation with regauging preserves the covariance on the linear closed currents by translation invariance of the full Gaussian. Thus (4) holds for the displaced elementary maps, and by composition for every displacement word. A loss of exponent can be taken for a tree conversion as in [P, line 2442](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2442). The composition with the lifted step has spare exponent. At each fixed finite word the identities follow by truncation of the coefficient sums and the exponential and polynomial bounds in P.

For a finitely supported leading vector polynomial $u$ in the linear tree coordinates use the full scalar expression
$$
 \mathcal C(u)(v)=\langle u(v),K\mathsf J v\rangle-
                                      \operatorname{div} u(v)\; .
$$
Here the divergence is on the original links before tree gauge, as in [P, lines 3139–3145](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3139). The leading vector in the original frame is invariant under adding a gradient to its linear input. The frame-dependent higher terms in the actual gauge-covariant vector are not part of $\mathcal C$. One has
$$
 \mathcal W_\Sigma \mathcal C(u)(v)
       =\langle (\mathcal W_\Sigma u)(v),K\mathsf J v\rangle\; .
 \tag{5}
$$
In fact the contraction between the $K$ leg and the Gaussian in $u$ acts by the transverse projection on the differentiated vector. Its complementary projection has gradient range and the derivative kills gradients, so the trace of this contraction equals the full divergence. It cancels the second term. Equivalently take the lifted Gaussian in the original link variables throughout. The mean is arbitrary and need not solve the field equation. The calculation with the transverse covariance in P therefore gives the identity for **all** tree arguments. The sums on the $K$ leg converge by its exponential bound. Both scalar expressions retain the full contraction over link and colour.

For a desired homogeneous degree-$r$ equation direction $U_r(v)=\langle u_{r-1}(v),K\mathsf Jv\rangle$, choose the controlling vector polynomial
$$
 u=\mathcal W_{-\Sigma}u_{r-1}\; .
 \tag{6}
$$
Then (5) gives $U_r$ alone in Wick coordinates. The finitely many lower components remove the unwanted lower Wick degrees. They are still equivariant since the covariance is invariant, and their variables lie in the original finite support. This is a choice of allowed controls for analysing the leading map. It changes no physical insertion, since the realisation at a step uses the invariant zero integral [P, lines 990–1002](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990).

More explicitly, in fluctuation units with fixed $g$ over the word, an output vector term of degree $h$ uses coefficient $g^{-h-1}$ times its desired scaled coefficient in the original control. Its product with the leading chord then has the required degree-$h+1$ scaled term. The divergence has the corresponding degree-$h-1$ term since $1/(xg^2)=1$ at leading order. The numerical coefficient of a degree-$r$ correction is computed from the Wick-rewritten input of degree $r$. A contribution to it from an ordinary input of degree $l\geq r$ has its factor $g^l$, so the net power in the control is $g^{l-h-1}$ with $h\leq r-1$. There is no negative power remaining on an ordinary input coefficient. The numerical parameters are fixed before the integration, including in the divergence. Only the leading identity is exact in (5). The actual chord, transport and divergence errors retain the dependence on the chosen vector polynomials in [P, lines 1008–1014](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1008).

## 3. Uniformity in the jet cutoff for the leading map

Fix $D$ and an arbitrary finite jet cutoff $N$. On the Wick coefficient of each degree $1\leq r\leq N$ use the adjustment of [the fixed-length proposition](OPE_WEIGHT_BOUNDS.md#5-fixed-word-length-for-every-output-weight) at exponent $\kappa'$. Leave the constant unchanged. Use the same word length $l_0$ on all degrees. For a displacement word $W$ let $\widetilde{\mathcal L}_W$ be the leading Gaussian transfer over that word with the controls (6) added at the last step, using the degree functionals just specified at the word input. Denote the corresponding adjusted linear maps on degree $r$ by $\widetilde A_{W,r}$. Equations (4) and (5) give
$$
 \mathcal W_\Sigma\widetilde{\mathcal L}_W P
      =\bigoplus_{r=0}^N
               \widetilde A_{W,r}(\mathcal W_\Sigma P)_r\; .
 \tag{7}
$$
The maps on the right preserve the kernel of the physical reading through $D$ separately in each degree. This is stronger than the equality of the physical readings after substitution. The choice (6) is necessary for this argument on the other components.

Write $\mathcal Q_D P$ for the ordinary reading of $\mathcal W_\Sigma P$ as in [P, equation (24.1)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3129). For $\mathcal Q_D P=0$ and any prescribed sequence of $j\geq1$ words, put $P_j=\widetilde{\mathcal L}_{W_j}\cdots\widetilde{\mathcal L}_{W_1}P$. Then
$$
 \boxed{\displaystyle
 \|\mathcal W_\Sigma P_j\|_{\kappa',b}
       \leq C^{D+1}M^{-j l_0(D+1)}
                       \|\mathcal W_\Sigma P\|_{\kappa',b}\; .}
 \tag{8}
$$
This bound holds for any positive $b$ at finite cutoff and is uniform in $N$. Indeed the vanishing of the reading means the vanishing of its separate ordinary-degree parts in the independent Maxwell coordinates. Apply (11) of the weight note in each degree and sum with the indicated weights. It is the estimate for the whole product which is used, with one prefactor $C^{D+1}$.

For $0<\kappa''<\kappa'<\kappa$ choose $b$ large enough in (3) for both exponent losses. Equations (3) and (8) imply
$$
 \|P_j\|_{\kappa'',b}
       \leq 4 C^{D+1}M^{-j l_0(D+1)}\|P\|_{\kappa,b}\; .
 \tag{9}
$$
One Wick change is made at the entrance and one at the exit. For clarity, (7) can first be realised in coefficient spaces of a slightly smaller exponent at any finite number of steps. Equivalently define the leading maps on polynomials in Wick coordinates and conjugate the **entire** product by the finite signed contraction formula. Consecutive inverse changes cancel termwise by the binomial identity. No repeated loss of a fixed spatial exponent is used in (8) or (9).

In the unweighted degree sum, for input degree at most $m$, (9) gives a cost at most $4 C^{D+1}m!\max(1,b)^m$ when $b\geq1$. The output degree has not increased. For $m\leq D/2$ this is subfactorial in $D$. In particular Gaussian contraction and the leading linear evolution together do not force a factorial in the **weight** on this part of the input.

## 4. The difficulty with a general analytic mark

The [deterministic compactness calculation](OPE_RG_COMPACTNESS.md) gives a quantitative sufficient cutoff at fixed accuracy. The [stationary-field example](OPE_RG_JET_OBSTRUCTION.md) explains why one cannot simply identify this cutoff with the physical weight bound on the full record class.

The uniformity of (8) in $N$ is in the stated norm. The following quantitative observation prevents the use of a Cauchy estimate on a fixed chart as a substitute for (3). For a single regular record whose support of size $s$ uses at most $C s$ link and colour coordinates and whose physical chart at the identity contains a fixed polydisc of radius $a>0$, let $B_s$ be its supremum there. Set tree links to identity. Using the convention of [P, line 867](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L867), the sum of absolute ordinary Taylor coefficients of degree $r$ is bounded by
$$
 B_s a^{-r}\binom{C s+r-1}{r}\; ,
$$
enlarging $C$ to an integer as needed. The multinomial repetitions in a symmetric coefficient tensor are divided out by the Taylor convention. With any spare support exponent $\xi>0$, choose $0<t<1$ with $-C\log(1-t)<\xi$. The coefficient of $t^r$ in $(1-t)^{-Cs}$ is at most $e^{\xi s}t^{-r}$ after removing the power $t^r$. Thus the ordinary jets have an exponential bound $C_0 C_1^r$ after summing records when the spatial weight and $\xi$ fit inside the available exponent. This argument is only for the ordinary analytic records on the indicated chart. Mandatory terms have no Taylor jet on a passing field.

In fluctuation units the estimate from this bound in the factorial norm of Section 1 is proportional to
$$
 \sum_{r=0}^N r!\,(b C_1 g)^r\; .
 \tag{10}
$$
For fixed positive $g$ these upper bounds are unbounded as $N\to\infty$. There is a real distinction between the two analytic classes. For example the scalar power series $(1-x)^{-1}$ is bounded on $|x|\leq1/2$ but has all Taylor coefficients one. This example only tests the inference from a chart bound. It is not a claim about the coefficients of a Wilson insertion.

For $N b C_1 g\leq1/2$ the sum in (10) is at most two, by the ratio of successive terms. This suffices for each fixed $N$ at large strength. At a gap of order $1/D$ at fixed physical margin, [P, Lemma 4.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L254) at an index comparable to $\log D$ gives $g=(\log D)^{-1/2}(\log\log D)^{O(1)}$. The simple smallness condition for (10) then fails even for $N$ proportional to $D$. A bound on the entire sum independent of $D$ is stronger than needed for [the time-axis criterion](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders), but that criterion still needs a suitable bound on the orders which actually enter and on the part beyond the cutoff.

In applying (9) to a genuine marked trajectory, the unscaled prices and support radii of the finite equation corrections, their higher-degree terms, and the error of the non-Gaussian step remain to be controlled. In particular the constants in (8) do not provide a uniform estimate on the difference between that step and the leading transfer. The fixed-geometry saturation assertion has not been established.
