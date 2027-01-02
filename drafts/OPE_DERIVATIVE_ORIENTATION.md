# The two orientations of the derivative test

A point about the [one-gap criterion](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field) is decisive for its use in the marked RG. The test is bounded in every fixed energy norm when applied to the vacuum in the specified orientation. Its adjoint applied to the vacuum at the **same shrinking margin** grows exponentially. This can be seen for the actual polynomial sequence of that criterion. It requires no choice of an arbitrary analytic record from a norm ball.

The exponential lower bound uses the fixed-window two-point comparison of [the running-basis note](OPE_RUNNING_BASIS.md#3-a-spectral-consequence-for-the-physical-fields). The upper bound and the ordered limit in Section 4 need only the polynomial interval estimates. All norms can be taken on the polynomial cyclic space. For the same operator upper estimates on the full Wilson space use [the corresponding block estimate](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#point-fields-on-the-wilson-reflection-space).

## 1. Signs and margins

Use units $u=1$. Fix a nonconstant polynomial $B$ of exact highest weight $d$, reduced by the equation convention. Choose a smooth compactly supported, real, nonnegative, even test $\varphi\ne0$ and put $R=\max\{|s|\,|\,s\in\operatorname{supp}\varphi\}>0$. This choice of sign is for the lower bound. It does not restrict the detection test for an even distribution, since any real even test is a difference of two such nonnegative tests by using an even bump equal to one on its support.

Fix $\lambda>e R^2/2$ with $e$ Euler's number. Write $m_n=\lceil\lambda n\rceil$, $r_n=1/(2n)$ and
$$
 c_k=\frac{1}{(2k)!}\int s^{2k}\varphi(s)\,ds\;,\qquad
 p_n(z)=\sum_{k=0}^{m_n}c_k(-z)^k\;,\qquad
 B_n=\sum_{k=0}^{m_n} c_k(\partial_0^{\rm phys})^k B\; .
$$
These are finite fields, using [P's physical differentiation](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042). Write $C_{jk}(B)$ for the time-zero blocks of [the common-time note](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain). In a block with outgoing energy $E$ and incoming energy $E'$ the formal multiplier for $B_n$ is $p_n(E-E')$. Indeed translating the insertion forward within a fixed interval increases the left heat margin and decreases the right one. The derivative on the block is $-H C_{jk}(B)+C_{jk}(B)H$. This identity on the polynomial space follows by testing against polynomial lists, using P's separated derivative identity and then removing the margins on bounded bands. On the full space the same identity follows from [the reflected-array estimate for norm derivatives](OPE_FILTERED_SPATIAL.md#1-analyticity-in-interval-operator-norm).

Let $U_n$ be the operator for $B_n$ at the centre of an interval of width $2r_n$. Let $B^\sharp$ be the conjugate reflected label, and $\mu_{B^\sharp}$ its undamped positive spectral measure as in [the running-basis calculation](OPE_RUNNING_BASIS.md#3-a-spectral-consequence-for-the-physical-fields). There are two different formulas,
$$
 \begin{aligned}
 \|U_n\Omega\|^2&=\int_0^\infty e^{-E/n}|p_n(E)|^2\,d\mu_B(E)\;,\\
 \|U_n^*\Omega\|^2&=\int_0^\infty e^{-E/n}|p_n(-E)|^2\,d\mu_{B^\sharp}(E)\; .
 \end{aligned}
 \tag{1}
$$
Reflection reverses the derivative of each odd order. The sign also follows by interchanging the two block indices before taking the adjoint. In the first line the series approximates a cosine. In the second it approximates a hyperbolic cosine. Equating these two norms by reflection would be incorrect.

## 2. Sharp growth

The estimate (13) of [the gap note](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field) bounds $(1+H)^l U_n\Omega$ uniformly for every fixed $l$. In contrast,
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\frac{1}{n}\log\|U_n^*\Omega\|
     =\lim_{n\to\infty}\frac{1}{n}\log\|U_n\|
     =\frac{R^2}{2}\; .}
 \tag{2}
$$

**Upper bound.** On the complex strip $|\operatorname{Im}z|\leq4$ the absolute coefficient sum through $m_n$ is at most $\|\varphi\|_1 e^{R\sqrt{|z|}}$. On the polydiscs of [the band estimate (6)](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain), the polynomial bound on $C_{jk}(B)$ therefore gives
$$
 \|P_j U_n P_k\|
      \leq C(2+j+k)^{d+1}
          \exp\!\left(R\sqrt{j+k+4}-\frac{j+k}{2n}\right)\; .
$$
For $x\geq0$ the identity
$$
 R\sqrt x-\frac{x}{2n}
     =\frac{R^2 n}{2}
          -\frac{(\sqrt x-Rn)^2}{2n}
 \tag{3}
$$
shows that the double sum costs at most a polynomial in $n$ times $e^{R^2 n/2}$. For example split at $j+k=16(1+R)^2 n^2$. Below it use the maximum, and beyond it retain a fixed fraction of the heat exponent. This proves the upper bound.

**Lower bound.** Fix $0<R'<R$ sufficiently close to $R$. The test has positive integral on $|s|\geq R'$. On the energy band $(R')^2 n^2\leq E\leq R^2n^2$, keep only the term $k=\lfloor (R')^2 n/2\rfloor$ of $p_n(-E)$. All terms are nonnegative and this one lies below $m_n$. Stirling's estimate gives
$$
 p_n(-E)\geq
  \left(\int_{|s|\geq R'}\varphi(s)\,ds\right)
   \frac{((R')^2 n)^{2k}}{(2k)!}
      \geq\exp\big((R')^2 n-O_{R'}(\log n)\big)\; .
$$
By the [spectral mass formula (6)](OPE_RUNNING_BASIS.md#3-a-spectral-consequence-for-the-physical-fields) the undamped mass of this band grows as $n^{4d+o(1)}$. This is the only use here of the fixed-window short-distance calculation. The square root of the second integral of (1) consequently has lower logarithmic rate at least $(R')^2-R^2/2$. Let $R'$ increase to $R$ and use $\|U_n^*\Omega\|\leq\|U_n\|$. $\square$

The same argument localises the normalised adjoint vector $y_n=U_n^*\Omega/\|U_n^*\Omega\|$. For every fixed $\epsilon>0$,
$$
 \|\mathbf1_{\{|H/n^2-R^2|\geq\epsilon\}}y_n\|\longrightarrow0\; .
 \tag{4}
$$
Indeed outside that window the maximum of the exponent in (3) is smaller by a positive multiple of $n$, and the spectral mass on unit bands grows only polynomially. The tail above a sufficiently large multiple of $n^2$ can be estimated as in the upper bound. Divide by the lower estimate in (2).

## 3. What finite subtraction can achieve on the reversed side

Let $V_D(r_n)$ be the single-field space through a fixed weight $D$ at $r_n e_0$, with projection $P_D(r_n)$. Under the same single-field Gram comparison one has
$$
 \lim_{n\to\infty}
       \frac{\|(1-P_D(r_n))U_n^*\Omega\|}{\|U_n^*\Omega\|}=1\; .
 \tag{5}
$$
To see this, translate a unit vector of $V_D(r_n)$ back to $r_n/2$ using the inverse between these finite-dimensional spaces. The norm there is at most $C_D$ uniformly for small $r_n$, by [the finite-window dilation bound](OPE_MARGIN_TRANSFER.md#6-propagating-a-lower-bound-outwards), or directly from the two limiting Gram matrices at a ratio two. Its energy projection above $R^2 n^2/2$ at time $r_n$ has norm at most $C_D e^{-R^2 n/8}$. By (4) the part of $y_n$ below that threshold tends to zero. Pairing with arbitrary unit vectors of $V_D(r_n)$ proves (5).

In particular if $U_{r_n}(Y)$ denotes the symmetric interval for any one field through weight $D$, then
$$
 \lim_{n\to\infty}\frac{1}{n}
    \log\inf_{Y\in\mathscr P_D}\|U_n-U_{r_n}(Y)\|
       =\frac{R^2}{2}\; .
 \tag{6}
$$
The adjoint of the subtracting operator on the vacuum belongs to $V_D(r_n)$. This gives the lower bound, and the zero choice gives the upper one. The estimates also apply to some cutoffs $D(n)\to\infty$ chosen sufficiently slowly by a diagonal argument. They make no assertion for $D(n)$ of order $n$.

This is a bound on the **symmetric interval containing the second field alone**. A cell estimate which dominates that operator norm cannot make this intermediate quantity small at those cutoffs. The signed physical error tested in (14) of the gap note is a different quantity. It applies the second field to the vacuum in the other orientation.

## 4. Positive incoming margin and the ordered pair limit

The same coefficients have a much better limit when the later margin is left positive. Define
$$
 f(z)=\int_{\mathbb R}\cos(s\sqrt z)\varphi(s)\,ds\; .
$$
For this paragraph $\varphi$ can be any smooth even compactly supported test. On the strip $|\operatorname{Im} z|\leq4$, the function $f$ decreases more rapidly than any power on the positive end, by integration by parts at frequency $\sqrt z$. At the negative end it is bounded by $C e^{R\sqrt{|z|}}$. For polynomial fields the energy blocks have only polynomial growth, so these estimates suffice for absolute summation of the interior bands in [the product construction](OPE_FILTERED_PRODUCTS.md#3-the-common-time-form). The resulting two-field form is denoted by $D_f(A,B)$. The [smearing and graph proof](OPE_FILTERED_LOCALITY.md) applies also in this case because the Taylor sums have absolute growth $C e^{R\sqrt{|z|}}$, and after their summation one uses an arbitrarily large inverse power for the high interior band, to sum the polynomial cost. In this variant both fields need polynomial energy bounds.

For any fixed $a,b>0$ and any fixed polynomial label $A$, in the polynomial reflection space or in the joint space with the indicated block bounds,
$$
 \boxed{\displaystyle
   T(a)A T(1/n) B_n T(b)
          \longrightarrow T(a)D_f(A,B)T(b)
                  \quad\text{in operator norm, with error }O(1/n)\; .}
 \tag{7}
$$
As usual the left side is realised with strictly positive margins around each field. In particular the two external time margins are held fixed. The $1/n$ between the two fields disappears in the limit.

**Proof.** Put $z=E_1-E_2$ for the intermediate minus the incoming energy. The multiplier on the left between the end factors is $e^{-E_1/n}p_n(z)$. Work on the band polydiscs of radius two. We estimate the difference as
$$
 e^{-E_1/n}(p_n(z)-f(z))+(e^{-E_1/n}-1) f(z)\; .
$$
For the second term $|e^{-E_1/n}-1|\leq C(1+j_1)/n$ on the intermediate band $j_1$. The positive-end decrease of $f$ and the incoming heat factor absorb all the polynomial and negative-end costs.

For the first term, Taylor's integral remainder for the cosine, of order $2k-1$ with $k=m_n+1$, gives
$$
 |p_n(z)-f(z)|\leq C e^{R|\operatorname{Im}\sqrt z|}
                    \frac{R^{2k}|z|^k}{(2k)!}\; .
$$
On the chain with $j_2$ the incoming band, $|\operatorname{Im}\sqrt z|\leq C+\sqrt{j_2}$ and $|z|\leq j_1+j_2+4$. For large $n$ use half of the two available heat factors to pay $\exp(-(j_1+j_2+4)/(2n))$ up to a bounded constant. By the maximisation in [the derivative estimate](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field), the factorial term with this payment is bounded by $(eR^2n/(2k))^k$, exponentially small in $n$. The remaining factors $e^{-j_1/(2n)}$ and $e^{-b j_2/2}$ absorb the other costs with only a polynomial loss in $n$. The left factor $e^{-a j_0}$ pays the outgoing band. Apply (6) of the product note and sum. $\square$

Taking the right vector to be the vacuum gives exactly the limit in (14) of the gap note. In particular the energy-bounded derivative test has a well-defined ordered common-time operator interpretation. Equations (2) and (6) explain why estimating its second factor separately on a symmetric shrinking interval loses the cancellations which make (7) possible. None of these estimates identifies $D_f(A,B)$ with an ordinary single field in P's filtration.
