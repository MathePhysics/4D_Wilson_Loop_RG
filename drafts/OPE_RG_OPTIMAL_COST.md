# Optimal coefficient cost in a prescribed interval of short gaps

We improve the upper bound on the cost of detecting a missing pair component in [the gap calculation](OPE_GAP_SUPPORT.md#6-how-much-cancellation-can-reveal-a-missing-component). We also give the matching lower bound when the scalar multiplier has subexponential $L^2$ norm. The improvement comes from the choice of times. The optimising distribution for the coefficient cost is different from the one which approaches the smallest possible number of times.

Take $0<\alpha<\beta$ fixed. In this note the allowed times are $t_i=x_i/j$ with $\alpha\leq x_i\leq\beta$. Use the pair $A,B$, support distance $S=S_{AB}$ and vectors of [the placement-count theorem](OPE_RG_NUMBER_OF_GAPS.md). Write
$$
   f_j(E)=\sum_i c_{j,i}e^{-t_i E}\;,\qquad
   V_j=\sum_i c_{j,i}v_a(t_i)\;,\qquad
   C_j=\sum_i|c_{j,i}|\; .
$$
For $0\leq k<1$ use the positive integral
$$
       \mathsf K(k)=\int_0^{\pi/2}
                       \frac{d\theta}{\sqrt{1-k^2\sin^2\theta}}
                                      \; .
$$
Here $\mathsf K$ has the modulus convention. It is unrelated to the cutoff $K$.

## 1. The two infima

Among sequences with $\sup_j\|V_j\|<\infty$, $\limsup_j\|Q V_j\|>0$, and $\log(1+\|f_j\|_2)=o(j)$, define $\gamma_2$ to be the infimum of $\limsup_j j^{-1}\log(1+C_j)$. The scalar norm is on the whole positive energy axis with Lebesgue measure. Then
$$
                \boxed{\displaystyle
              \gamma_2=\frac{S^2}{4\beta}\mathsf K(\alpha/\beta)\; .}
 \tag{1}
$$
Use $\gamma_2=\infty$ for an empty class. The upper bound can be realised to arbitrary fixed slack using $O(j)$ native times with bounded $\|f_j\|_2$. For a fixed nonzero compact even smooth test of support radius $R$, the infimum of the same coefficient rate for approximating $h_\varphi$ in $L^2$ equals
$$
                       \frac{R^2}{4\beta}\mathsf K(\alpha/\beta)\; .
 \tag{2}
$$
It is unchanged if one requires simultaneous convergence in every fixed polynomially weighted positive band norm as well.

For the original physical test **without** the condition on $\|f_j\|_2$, the proof gives only the upper bound of (1). A bound on the reflection norm of a vector alone does not give the scalar norm estimate used below. For example in the window $[2/j,3/j]$ we obtain
$$
              \frac{S^2}{12}\leq\Gamma_a\leq
                       \frac{S^2}{12}\mathsf K(2/3)\; .
 \tag{3}
$$
The upper constant here is strictly smaller than $\log(3+\sqrt8)/4$ of the earlier construction. Indeed $\mathsf K(2/3)\leq3\pi/(2\sqrt5)<3\log(3+\sqrt8)$. The lower bound in (3) is the scalar-pairing obstruction proved there.

## 2. A measure on the interval of allowed scaled times

Define a probability measure by
$$
 Z_0=\int_\alpha^\beta
        \frac{dy}{\sqrt{(y^2-\alpha^2)(\beta^2-y^2)}}\;,\qquad
 d\mu(y)=\frac{dy}{Z_0\sqrt{(y^2-\alpha^2)(\beta^2-y^2)}}\; .
$$
For $x,y$ in this interval put $G(x,y)=\log((x+y)/|x-y|)$ with value $+\infty$ at equality. We need two numbers
$$
     M_1=\int y\,d\mu(y)=\frac{\pi}{2Z_0}\;,\qquad
     V=\int G(x,y)\,d\mu(y)=\frac{\pi}{\beta Z_0}\mathsf K(\alpha/\beta)\; .
 \tag{4}
$$
In particular $V$ is independent of the choice of $x$ in the interval.

For the first identity substitute $v=y^2$. For the second consider the same potential at $x>\beta$, temporarily omitting $Z_0^{-1}$. Its derivative is
$$
    -\int_{\alpha^2}^{\beta^2}
      \frac{dv}{(x^2-v)\sqrt{(v-\alpha^2)(\beta^2-v)}}
       =-\frac{\pi}{\sqrt{(x^2-\alpha^2)(x^2-\beta^2)}}\; .
$$
Indeed put $v=(\alpha^2+\beta^2)/2+(\beta^2-\alpha^2)\cos\theta/2$ and integrate using $\tan(\theta/2)$. In the interior of the interval the same integral in principal value is zero. The substitution gives the principal value of a constant multiple of $(u^2-u_0^2)^{-1}$ from zero to infinity for $u_0>0$, whose logarithmic primitive has equal limiting values at the two endpoints. Differentiating the potential in the interior is justified by splitting off the constant density on a fixed small neighbourhood of the singular point and integrating that logarithm explicitly. The remaining density difference vanishes to first order there. The two changes of variable have nonzero derivative at the interior pole and preserve the principal value.

The potential is continuous up to the endpoints. Indeed $\mu([x-h,x+h])\leq C\sqrt h$ uniformly, so the contribution from $|x-y|<h$ is at most $C\sqrt h(1+|\log h|)$. The potential tends to zero as $x\to\infty$. Integrating the derivative from $\beta$ outwards and putting $x=\beta/\sin\theta$ gives (4).

## 3. A finite grid with the same two bounds

Fix $\lambda>0$ and $N=\lfloor\lambda j\rfloor$. Take $x_k$ at the midpoint quantiles $(k-1/2)/N$ of $\mu$, and $t_k=x_k/j$. We may round the times on a compatible mesh of index $4\log_L j+O(1)$. The changes in $x_k$ are $O(j^{-3})$. The interval mass estimate in Section 2 gives
$$
             |x_k-x_i|\geq c |k-i|^2/N^2
$$
before and after rounding, and the distance to the nearest endpoint for the extreme nodes is at least $c/N^2$. Thus all rounded nodes remain distinct and inside the interval for large $j$. In particular the scaled empirical measures converge to $\mu$ and $\sum_k t_k\to\lambda M_1$.

The following two estimates use the same $V$,
$$
 \begin{aligned}
 \inf_{x\in[\alpha,\beta]} \sum_{i=1}^N G(x,x_i)
                         &\geq N(V-o(1))\;,\\
 \max_{1\leq k\leq N}\sum_{i\ne k}G(x_k,x_i)
                         &\leq N(V+o(1))\; .
 \end{aligned}
 \tag{5}
$$
For the first replace $G$ by $\min(G,H)$. For fixed $H$ this is continuous on the compact square, so weak convergence gives uniform convergence of the potentials by finite nets. Let $H$ increase, using the uniform small-interval bound in Section 2. For the second bound the omitted tail around $x_k$ directly. Within distance $h$ there are at most $C N\sqrt h$ indices on each side, and at index distance $r$ the summand is at most $C+2\log(N/r)$. Their sum divided by $N$ is bounded by $C'\sqrt h(1+|\log h|)$ by the factorial bound on the sum of logarithms. Truncation and then $h\downarrow0$ prove the second assertion. No separation constant uniform in $\lambda$ is claimed.

## 4. Approximation of the entire interval by these columns

Write $\Pi_j$ for the $L^2$ projection onto the chosen $N$ exponentials and $e_t(E)=e^{-tE}$. By [the Cauchy matrix identity (6)](OPE_RG_NUMBER_OF_GAPS.md#3-the-exact-limiting-scalar-projection),
$$
   \|(1-\Pi_j)e_{x/j}\|_2
        =(2x/j)^{-1/2}\exp\left(-\sum_{i=1}^N G(x,x_i)\right)
        \leq \exp(-\lambda V j+o(j))
 \tag{6}
$$
uniformly on the allowed interval. At a chosen node the residual is zero. When projecting any $f\in L^2$ onto this span, the coefficient of $e_{t_k}$ is at most
$$
       \|f\|_2\sqrt{2t_k}\exp\left(\sum_{i\ne k}G(x_k,x_i)\right)
$$
in modulus, by the distance of that column from the others. Hence the sum for the projection costs at most $\|f\|_2\exp(\lambda Vj+o(j))$.

For transferring (6) to vectors use the band norm $\|v\|_B=\sum_{l\geq0}(1+l)^B\sup_{l\leq E\leq l+1}|v(E)|$. On the span of any distinct exponentials of rates $s_i$, evaluation at zero has squared norm $2\sum_i s_i$, by the integration-by-parts trace calculation in [the tail estimate](OPE_RG_NUMBER_OF_GAPS.md#4-a-uniform-tail-estimate-below-the-detection-threshold). Evaluation at $E\geq0$ costs no more by right translation. For (6) the residual belongs to the chosen span enlarged by at most one column. The sum of rates on that span is bounded independently of $j,x$. Thus (6) holds in supremum norm up to a fixed multiplier. Through $E=j^3$ only a polynomial additional loss is needed in the band norm. On the remaining tail use the projection coefficient bound on $e_{x/j}$ and the exponential factor $e^{-\alpha E/j}$. This proves, for every fixed $B$,
$$
      \sup_{\alpha\leq x\leq\beta}
         \|(1-\Pi_j)e_{x/j}\|_B \leq \exp(-\lambda Vj+o(j))\; .
 \tag{7}
$$
The uniform bound remains valid when an extra gap is arbitrarily close to a chosen node.

## 5. Lower and upper bounds for the cost

For the lower bound suppose a sequence has coefficient rate strictly below $\lambda V$. The triangle inequality with (6)–(7) shows $f_j-\Pi_j f_j$ tends exponentially to zero in $L^2$ and in each fixed band norm. The number of terms in the original sequence is irrelevant. If (1) of the placement-count note holds, the projected multipliers still satisfy it by orthogonal contraction. If $2\lambda M_1<S^2/4$, [the uniform tail argument](OPE_RG_NUMBER_OF_GAPS.md#4-a-uniform-tail-estimate-below-the-detection-threshold) shows that the projected vectors have vanishing complement. The difference from the original vector tends to zero by (7) and [the intermediate energy bound](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation). This rules out detection. Letting $\lambda$ approach $S^2/(8M_1)$ from below gives the cost lower bound $S^2 V/(8M_1)$, with the zero case immediate. For the prescribed scalar target replace the tail argument by [the projection error (7)](OPE_RG_NUMBER_OF_GAPS.md#3-the-exact-limiting-scalar-projection). If $2\lambda M_1<R^2/4$ that error has a strictly positive limit, which rules out scalar convergence.

Conversely take $\lambda>S^2/(8M_1)$ with $S<\infty$. Choose a detecting compact test of radius $R$ with $R^2/4<2\lambda M_1$. The projections $\Pi_j h_\varphi$ have bounded $L^2$ norm. They converge to $h_\varphi$ faster than any inverse power of $j$ in that norm by [the projection accuracy proof](OPE_RG_NUMBER_OF_GAPS.md#5-accuracy-of-the-projection-above-threshold). They also converge in each fixed band norm. Indeed the derivative norm on the exponential span costs at most $3\sum_i t_i=O(1)$ times its $L^2$ norm by the same triangular calculation as for evaluation. Apply the half-line Sobolev bound to the error and use the projection coefficient estimate beyond $j^3$ as in Section 4. Hence the vectors tend in norm to $\mathcal R_a(h_\varphi)$ with nonzero complement. For the prescription with given $\varphi$ use any $\lambda>R^2/(8M_1)$. The cost of both constructions is at most $\lambda V$ in the exponential rate. Let $\lambda$ decrease to the corresponding threshold. Substitution of $V/M_1=2\mathsf K(\alpha/\beta)/\beta$ proves (1)–(2). $\square$

## 6. Consequence for the actual retained mean cost

For two nonconstant labels of weights $d_A,d_B$ use the fitted single representatives at the rounded times of Section 3 and form the signed sum $Z_j^*$ with the coefficients of $\Pi_j h_\varphi$. The comparison grid in the replacement estimate can be taken of index $4\log_L j+O(1)$, since the spacings **inside** each pair exceed $\alpha/j$. The power of $j$ in the crude continuation still fits the fixed accuracy. Take accuracy $P>\lambda V/\log L+1$ to absorb the coefficient sum, using the [uniform-period argument](OPE_RG_UNIFORM_PATCHES.md). The construction therefore carries over to the retained reflection vectors.

Conversely, for a common fitted first label, and accurate single representatives of the second label at polynomially separated locations, the double-centred component on each pair is its scalar coefficient times the product of the two centred factors in the product marginal law. The [signed mean lower bound](OPE_RG_SIGNED_MEAN.md#5-the-coefficient-loss-is-realised-in-the-chebyshev-observation) therefore applies, with only a polynomial change of the number-of-positions factor whenever that number is polynomial. For the nodes in Section 3 the minimum separation is at least $c j^{-3}$, so the required small-subset estimates hold by [the polynomial-spacing comparison](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate).

Consequently in this class the infimum of the exponential rate of the true mean absolute size of a retained detecting sum equals
$$
                  (d_A+d_B)\log L+
                      \frac{S^2}{4\beta}\mathsf K(\alpha/\beta)\; .
 \tag{8}
$$
More precisely take the upper limit in $j$ of $j^{-1}\log(1+\mathbb E|Z_j^*|)$ after the cutoff and volume upper limits. The class requires a detecting scalar sequence satisfying the norm condition in Section 1, polynomially many distinct positions with inverse-polynomial minimum separation, uniformly accurate individual representatives on fixed stencils, and a vanishing total replacement error in reflection norm. For the lower bound when $S=0$ one needs a subsequence with coefficient sum at least $e^{-o(j)}$. This follows already by testing on the nonzero complement, since the uncombined pair norms grow at most polynomially in $j$. The upper construction uses one fixed choice of stencils for each positive slack. Formula (8) does not bound the cost of arbitrary functions of two patches or of a different choice of input labels. In particular it does not establish that the ordinary single-field expansion fails.
