# A convergent expansion at one spacetime point for separated polynomial inputs

In a common periodic infinite-volume limit take the reflection space of I containing the detecting contours of P. Fix an interval of width $\ell$ and write $X_\ell(\mathbf x)$ for its operator with a finite list of polynomial labels $A_1,\ldots,A_m$ at pairwise distinct points $x_i=(s_i,\mathbf x_i)$ in $0<s_i<\ell$. Equal times are allowed. Choose any expansion point $(a,\mathbf y)$ with $0<a<\ell$. Write $T(t)=e^{-tH}$.

**Proposition.** For $m\geq2$ there are finite linear combinations $Y_n$ of the [common-time forms](OPE_FILTERED_PRODUCTS.md#1-input-and-statement) with all spatial arguments equal to $\mathbf y$ such that
$$
 \boxed{\displaystyle
 \|X_\ell(\mathbf x)-T(a)Y_n T(\ell-a)\|
                       \leq C e^{-c n^{1/32}}\; .}
 \tag{1}
$$
Each term of $Y_n$ uses $m$ inputs, physical derivatives of the original labels of total order at most $\lfloor n^{1/32}\rfloor$ before filtering, and at each gap $h(z/n^{1/12})$ times a polynomial of degree at most $n+\lfloor n^{1/16}\rfloor$. The coefficients are given below. The constants and auxiliary geometry may be chosen in common on compact subsets of the separated configurations for fixed labels, $\ell,a,\mathbf y$. An interval contained strictly inside a larger one suffices, since extra heat margins are contractions. The exterior states play no role in the construction.

The differences of consecutive approximations give an absolutely convergent series of grouped terms in operator norm. This gives the corresponding positive-time vector assertion by applying to $\Omega$, and correlations with any allowed exterior states by pairing. After real time smearing the outputs have the [local algebra assignment of the point](OPE_FILTERED_LOCALITY.md#4-passing-to-the-local-graph-algebra). The proposition concerns the enlarged class of fields with infinitely many relative derivatives. The integer $n$ in (1) is not a cutoff in the ordinary weight filtration of P.

## 1. Analyticity in interval operator norm

We give the norm argument because analyticity of individual matrix elements without a common bound would not suffice. First consider a group of points with room on both sides inside a time slab of width $b=uL^j$, and with room in a common spatial cube of side $d=uL^k$. Take a real neighbourhood of their configuration where the same margins and a positive minimum pair distance persist. Allow each member of the list to vary independently within this neighbourhood. For a finite linear combination $Z$ of such lists let $X_b(Z)$ denote the corresponding combination of interval operators.

Use [the interval power argument of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1152). Apply the spatial reflections to the **whole** middle slab. Shorten to a fixed large cube of side $T_0$ with $2b,2d$ dividing $T_0$ and put $N=T_0^4/(bd^3)$. Denote by $M(Z_1,\ldots,Z_N)$ the finite-volume continuum expectation of the fully reflected array on this cube, with the prescribed reflections and conjugations applied in each slot. The labels in each slot include the entire list in that slab. Then
$$
 \|X_b(Z)\|\leq C_{b,d,T_0}\,
                         |M(Z,\ldots,Z)|^{1/N}\; .
 \tag{2}
$$
Here the pressure cost is fixed independently of the combination. For native Wilson combinations the normalised Schatten factor of every middle slab is bounded by the right hand side after shortening. In the power of $X_b(Z)^*X_b(Z)$ the two end factors disappear on taking the root and letting the power increase. In this use of I the intervals at the two ends may contain arbitrary Wilson test vectors.

For point lists first work at fixed native centres with the approximating sums of Wilson lists of [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3401). Use their prescribed numerical divisions on both periods. In (2) expand the fixed array before passing to the point limits. Each choice of terms has strictly disjoint copies and distinct positions inside each copy. The simultaneous replacement estimate of [P, lines 3395–3399](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3395) gives the pure point array on the right. Applied to differences of approximations the same expansion tends to zero, so the left side has a norm limit. Approximate other real positions by native positions, using continuity of the finite array in exactly this difference argument. The identities for padding and for composition across vacant cuts pass to these limits. This is the fixed-geometry construction of [the interval estimate](OPE_YM4.md#8-operator-interpretation-with-a-positive-time-margin). In particular only the pure polynomial moment on the fixed cube will need to be differentiated.

Let $Z$ be the difference of a coordinate difference quotient of the list and the same list with that label replaced by its physical derivative. The array in (2) tends to zero. Indeed, expand the difference in each slot and apply [P, Sections 14.3–14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) to the independently displaced copies. Reflections act on the displacement as well as the label, as follows by differentiating the reflected list. This proves norm differentiation with the stated replacement. Repeating at each fixed order gives the same conclusion for every derivative.

For the factorial estimate take a real affine path in the neighbourhood and use one independent scalar path parameter in each copy. The resulting moment of the original fixed labels is real analytic in these $N$ parameters by [P, lines 2082–2084](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2082). Extend from the real variables, with any conjugations already applied there. On a smaller compact path segment its extension is bounded by $M_0$ in polydiscs of a common radius $r>0$. Insert the $p$th path derivative in **every** slot of (2). Differentiation and the independent Cauchy bounds give
$$
 \left\|\frac{d^p}{dz^p}X_b(\mathbf x(z))\right\|
       \leq C_{b,d,T_0}
                \big(M_0(p!)^N r^{-pN}\big)^{1/N}\; .
 \tag{3}
$$
No constant depending on a family of labels of increasing weight entered before the root. Taylor's theorem in the space of bounded operators now gives local norm analyticity.

For a general configuration, group the points at each distinct time into a single slab as above. Choose its allowed width sufficiently small to leave positive margins between the finitely many slabs and at both ends. Use fixed slabs on a neighbourhood, so points at a common time can separate in either order within their slab. The full interval operator is the product of these slab operators and the fixed empty transfers. This proves the required norm analyticity also at distinct points of equal time. The radii can be chosen uniformly for paths through a compact family with bounded velocities, by finite covering and the polydisc estimate on the underlying position variables.

## 2. An interpolation without collisions

Order the targets by nondecreasing time, resolving ties by any fixed rule. Choose fixed reference times
$$
                  a=a_1<a_2<\cdots<a_m<\ell\; .
$$
Put $p_i=(a_i,\mathbf y)$, $v_i=x_i-p_i$ and $x_i(z)=p_i+zv_i$. For $0\leq z<1$ the times are strictly ordered, since each successive difference is at least $(1-z)(a_{i+1}-a_i)$. At $z=1$ the positions remain distinct. Thus
$$
                    V(z)=X_\ell((x_i(z))_{i=1}^m)
$$
has a bounded holomorphic extension to a complex neighbourhood of $[0,1]$ by Section 1. The local extensions agree by uniqueness. For a compact target family use the finitely many possible orderings, with each nondecreasing order imposed as a closed condition. The real paths then lie in a compact set away from the diagonals.

Choose $\rho,\eta>0$ small enough that the rectangle
$$
 -\eta\log 2\leq\operatorname{Re}z\leq1+\rho\;,\qquad
 |\operatorname{Im}z|\leq\eta\pi/2
$$
is in that neighbourhood. Set
$$
 \theta=1-e^{-(1+\rho)/\eta}\;,\qquad
 z(w)=-\eta\log(1-\theta w)\;,\qquad
 w_*=\frac{1-e^{-1/\eta}}{\theta}\; .
 \tag{4}
$$
The closed unit disc maps into the rectangle, $z(0)=0$, $0<w_*<1$ and $z(w_*)=1$. The Taylor sum of $V(z(w))$ through degree $K$, evaluated at $w_*$, therefore differs from $X_\ell(\mathbf x)$ by at most $M w_*^{K+1}/(1-w_*)$ where $M$ bounds $V$ on the rectangle.

Write $D_i=v_i\cdot\partial^{\rm phys}$ for the directional derivative of label $i$ and let $\mathbf l=(l_1,\ldots,l_m)$ have nonnegative integer entries. The sum just obtained is
$$
 \begin{aligned}
 S_K &= \sum_{|\mathbf l|\leq K} c_{K,\mathbf l}
      X_\ell\big((D_i^{l_i} A_i)(p_i)\,,\,1\leq i\leq m\big)\;,\\
 c_{K,\mathbf l} &=
 \frac{1}{\prod_i l_i!}\sum_{q=|\mathbf l|}^K
                w_*^q [w^q]z(w)^{|\mathbf l|}\; .
 \end{aligned}
 \tag{5}
$$
This follows by differentiating the independent positions at the reference list. Only Taylor coefficients at zero are used. In particular one need not assume the original Taylor series in $z$ converges at $1$. Cauchy on $|w|=1/2$ in (5) and the count of the multiindices give $\sum_{\mathbf l}|c_{K,\mathbf l}|\leq C^{K+1}$ at fixed $m$.

## 3. The cost of differentiating a block

Let $C_{jk}(A)$ be the time-zero block from band $k\leq H<k+1$ to band $j\leq H<j+1$ of [the ordered-product argument](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain). Fix translations with spatial action $U(\mathbf u)=e^{i\mathbf u\cdot\mathbf P}$ carrying an insertion to its translate. On these bands, writing $C=C_{jk}(A)$, we have
$$
 \begin{aligned}
 C_{jk}(\partial_0^{\rm phys}A)&=-HC+CH\;,\\
 C_{jk}(\partial_\mu^{\rm phys}A)&=iP_\mu C-iCP_\mu
                                      \qquad (1\leq\mu\leq3)\; .
 \end{aligned}
 \tag{6}
$$
For the first line translate inside a fixed positive interval, increasing the left margin and decreasing the right. For the second use conjugation by the spatial translations. Section 1 identifies each norm derivative with the physical label on the full space. The positive heat factors can be removed on bounded bands. By [the joint spectrum estimate of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1134) the norm of each momentum component on band $j$ is at most $j+1$. Consequently, uniformly for bounded $v_i$,
$$
 \|C_{jk}(D_i^l A_i)\|
          \leq \big(C(2+j+k)\big)^l \|C_{jk}(A_i)\|\; .
 \tag{7}
$$
This procedure estimates the differentiated insertion as one combination. It avoids taking absolute values of the coordinate changes in P at arbitrarily high weight.

Set $\delta=4/5$. Maximising $l\log(Cx)-x^\delta$ for $x\geq1$ bounds the power in (7) by $\exp(C' l\log(2+l)+(2+j+k)^\delta)$, with the constant enlarged if needed. Hence the block bound (5) of the ordered-product note holds with a **fixed** exponent coefficient and an extra scalar factor $\exp(C' l\log(2+l))$ outside. The strip parameters in [its multilinear estimate (9)](OPE_FILTERED_PRODUCTS.md#4-transport-of-the-scalar-approximation) can therefore be fixed independently of $K$. For a product in (5) the additional scalar cost is at most $\exp(C' K\log(2+K))$.

## 4. The output formula

In (5) keep the coefficients and replace every product at the reference positions by the explicit common-time approximation with gaps $t_i=a_{i+1}-a_i$ and margins $a,\ell-a_m$. More precisely take $K=\lfloor n^{1/32}\rfloor$ and
$$
 Y_n=\sum_{|\mathbf l|\leq K} c_{K,\mathbf l}\,
    D_{\mathbf F_n}\big((D_i^{l_i}A_i)(\mathbf y)\,,\,1\leq i\leq m\big)\;,\qquad
             (\mathbf F_n)_i=F_{n,t_i}\; ,
 \tag{8}
$$
using [the explicit scalar factors](OPE_FILTERED_RATE.md#1-formula). The incoming margin becomes $\ell-a_m+\sum_i t_i=\ell-a$. The [rate at fixed gaps](OPE_FILTERED_RATE.md#4-products-of-any-fixed-length) with (7) gives
$$
 \|S_K-T(a)Y_n T(\ell-a)\|
        \leq C\exp\big(C'(1+K)\log(2+K)-c n^{1/16}\big)\; .
$$
Since $K\log(2+K)=o(n^{1/16})$, adding the interpolation error after (4) proves (1). $\square$

One can also insist on the **same unscaled filter** $h$ for all $n$. Replace each $F_{n,t_i}$ by $hP_{t_i,n}$ of [the fixed-filter approximation](OPE_ENERGY_FILTER.md#3-a-sequence-independent-of-the-exterior-observation). The last estimate then has $-(\log 2)n$ in place of $-c n^{1/16}$. For example $K=\lfloor n^{1/2}\rfloor$ gives total error $C e^{-c\sqrt n}$, without a bound on the degrees of those polynomial factors. The reduction of these factors to derivatives of input labels is given in [the single-filter criterion](OPE_FILTERED_PRODUCTS.md#6-relation-to-the-original-completeness-problem).

For a single input one may use the interpolation alone with $p_1=(a,\mathbf y)$. All terms are then ordinary polynomial labels, with a geometric bound in derivative order. The new question starts with two inputs. Neither the simultaneous location of the outputs in (8) nor their graph affiliation identifies them with single labels in P.
