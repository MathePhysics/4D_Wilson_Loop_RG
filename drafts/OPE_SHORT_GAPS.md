# Reconstructing a fixed gap from a shrinking interval of gaps

This argument works in the interacting periodic infinite-volume reflection space. It uses the positive time semigroup of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1102), interval composition and the fixed-label polynomial bounds of P. It does **not** use the proposed single-point fusion estimate, the increasing-period comparison or the simultaneous probe construction.

We keep two fixed input labels. We approximate their vector at gap one, in units of $u$, by a signed sum of vectors of the **same** labels at gaps between $2/n$ and $3/n$. The error can be made smaller than any prescribed inverse power of $n$. We give two representations of the sum. One uses actual products with no coincident points. The other uses bounded functions of a short heat step. Their conditioning is quite different.

## 1. The transfer identity

Take $u=1$, a first point at $ae_0$ with $a>0$, and ordinary polynomial fields $A,B$ through fixed weights $d_A,d_B$. Let $T(s)=e^{-sH}$ and put
$$
 v(t)=[A(ae_0)B((a+t)e_0)]\;,\qquad t>0\; .
$$
Write $U_r$ for the interval operator for $A$ at $a$ in an interval of width $a+r$, and $\psi_B(r)=[B(re_0)]$. For small $r>0$ and $t\geq2r$ the interval rule gives
$$
 v(t)=U_r T(t-2r)\psi_B(r)\; .
 \tag{1}
$$
All the vectors and operators in (1) may be restricted to the polynomial cyclic space. By [the alternating-copy argument](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane) from [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152), for any $\epsilon>0$,
$$
 \|U_r\|\,\|\psi_B(r)\|\leq C_\epsilon r^{-p}\;,\qquad
                         p=d_A+d_B+\epsilon\; .
 \tag{2}
$$
There is no assumption that either field exists as a bounded time-zero operator.

Fix an integer $n>3$ large enough for (2) at $r=1/n$. Use positive integers $l,N,K$ and a time step $h$ with
$$
 h=\frac{1}{l n^2}\;,\qquad N=l n(n-2)\;,\qquad
 K=l n\; .
$$
Thus $Nh=1-2/n$, $Kh=1/n$. For native differences one may take both $n$ and $l$ powers of the lattice factor $L$, using the smallest permitted power above each required lower bound. In that case the time differences are native. The continuum limit is taken first at each finite choice.

Let $\mathsf T_k$ denote the Chebyshev polynomial of the first kind. Define
$$
 \begin{aligned}
 b_{N,j}&=4^{-N}\binom{2N}{N+j}\quad(-N\leq j\leq N)\;,\\
 P_{N,K}(x)&=\sum_{|j|\leq K} b_{N,j}\mathsf T_{|j|}(2x-1)
                         =\sum_{j=0}^{K} c_{N,K,j}x^j\; .
 \end{aligned}
$$
For $x\in[0,1]$ put $2x-1=\cos\theta$. Expanding $\cos^{2N}(\theta/2)$ gives the exact polynomial identity
$$
 x^N=\sum_{|j|\leq N} b_{N,j}\mathsf T_{|j|}(2x-1)\; .
$$
The weights $b_{N,j}$ are the law of half a sum of $2N$ independent symmetric signs. Its exponential moment at $\lambda$ is $\cosh(\lambda/2)^{2N}\leq e^{N\lambda^2/4}$. Applying the exponential bound to both tails with $\lambda=2K/N$ gives
$$
 \max_{0\leq x\leq1}|x^N-P_{N,K}(x)|
       \leq 2e^{-K^2/N}\leq 2 e^{-l}\;,\qquad
 \max_{0\leq x\leq1}|P_{N,K}(x)|\leq 1\; .
 \tag{3}
$$
Apply (3) by spectral calculus to $T(h)$ and use (1). The vector
$$
 \boxed{\displaystyle
 Z_{n,l}=\sum_{j=0}^{K} c_{N,K,j}\,v(2/n+jh)
        = U_{1/n} P_{N,K}(T(h))\,\psi_B(1/n)}
 \tag{4}
$$
satisfies
$$
 \|Z_{n,l}-v(1)\|\leq 2C_\epsilon n^p e^{-l}\; .
 \tag{5}
$$
For any fixed $m>0$, taking $l\geq(p+m+1)\log n$ gives $O(n^{-m-1})$. With rounding as above there are $O_m(n\log n)$ different gaps. Neither the labels nor their derivative orders change. The bound holds against any opposite vector after multiplication by its norm.

For a fixed target gap $t_0$ other than one replace $1/n$ by $t_0/n$ and $h$ by $t_0/(ln^2)$, keeping $N,K$ unchanged. An alternative version uses a product of two bounded Wilson or polynomial interval operators with a variable empty interval between them. Namely for $v(t)=U T(t)\xi$ take $U_r=U T(r)$ and $\psi(r)=T(r)\xi$ in (1). Then (2) holds with $p=0$. This version keeps the contours and the margins **inside** each interval fixed. Only the empty interval shrinks. It does not approximate a contour by a point.

## 2. A finite Gram test with the signed sums

For the polynomial pair fix one output point, for instance $ae_0$, and let $P_D$ project onto the single fields through weight $D$ there. Put $P=\lim_D P_D$. In (4) take $l=l(n)$ as above for one positive $m$ and abbreviate $Z_n=Z_{n,l(n)}$. Define the best error of the **whole sum**
$$
 d_{n,D}=\|(1-P_D)Z_n\|\; .
$$
It is determined by the finite matrix of reflected four-point functions of the sampled pairs, its columns against single fields, and the single-field Gram matrix. If $H_n$ is the matrix of sampled pairs, $B_{D,n}$ the matrix with single fields in the first argument and pairs in the second, and $G_D$ the single-field Gram matrix, then for $c=(c_{N,K,j})_{0\leq j\leq K}$,
$$
 d_{n,D}^2=c^*(H_n-B_{D,n}^*G_D^{-1}B_{D,n})c\; .
 \tag{6}
$$
Use independent single fields or the quotient by null directions.

For **any** sequence $D(n)\to\infty$,
$$
 \lim_{n\to\infty} d_{n,D(n)}=\|(1-P)v(1)\|\; .
 \tag{7}
$$
Contractivity bounds the difference from $\|(1-P_{D(n)})v(1)\|$ by (5), then strong convergence gives (7). In particular exact identification for all polynomial products is equivalent to $d_{n,D(n)}\to0$ for every fixed pair of basis labels including derivatives, by [the fixed-position test](OPE_PAIR_CRITERION.md#1-a-single-pair-of-positions-suffices). One may take the growth of $D(n)$ arbitrarily slow. More generally if a bound is proved only on a subsequence, vanishing of $d_{n,D}$ there already suffices for that pair, since $\|(1-P)v(1)\|\leq\|v(1)-Z_n\|+d_{n,D}$.

The content of (7) is a change of the input that must be estimated. A small error for each individual shrinking pair gives no such estimate by itself. Section 4 quantifies this distinction.

## 3. Which cancellations a direct argument would have to keep

[The orientation calculation](OPE_DERIVATIVE_ORIENTATION.md) quantifies a related loss for a signed sum of actual derivative labels. The [ordered energy expansion](OPE_FILTERED_PRODUCTS.md) gives a different approximation with a grouped operator norm bound and common-time composite outputs.

Put $S_h=2T(h)-1$ and $w_k=\mathsf T_k(S_h)\psi_B(1/n)$. Then
$$
 w_0=\psi_B(1/n)\;,\qquad w_1=S_h w_0\;,\qquad
 w_{k+1}=2S_h w_k-w_{k-1}\; .
 \tag{8}
$$
All the $w_k$ are bounded by $\|\psi_B(1/n)\|$. Each is a finite combination of translates of a single field and therefore already belongs to $\mathcal V$. The nontrivial operation is applying **one fixed polynomial interval** $U_{1/n}$ to these states. The coefficients $b_{N,j}$ multiplying $U_{1/n}w_{|j|}$ are nonnegative with sum at most one. Consequently the following estimate along any sequence of orders would suffice for (7) to vanish,
$$
 \sum_{|j|\leq K} b_{N,j}
       \|(1-P_{D(n)})U_{1/n}w_{|j|}\|^2=o(1)\; .
 \tag{9}
$$
This follows by Cauchy–Schwarz. Conversely, if the fixed-gap deficit is positive, the lower limit of the left side for every choice of $D(n)$ is at least that deficit. The criterion asks for a bound on a specified average of the **operator on a family of input vectors**, not the modulus of each raw displacement coefficient.

For a perturbation of (8) before applying $U_{1/n}$, let $\eta_j$ be the additive error in producing $w_{j+1}$, $j\geq1$, and $e_0,e_1$ the initial vector errors. The propagated error for $k\geq1$ equals
$$
 \mathsf U_{k-1}(S_h)e_1-\mathsf U_{k-2}(S_h)e_0+
       \sum_{j=1}^{k-1}\mathsf U_{k-1-j}(S_h)\eta_j\; ,
$$
where $\mathsf U_{-1}=0$ and $\mathsf U_j$ are the Chebyshev polynomials of the second kind. This follows by substitution in the recurrence. The bound $|\sin((j+1)\theta)|\leq(j+1)|\sin\theta|$ gives $\|\mathsf U_j(S_h)\|\leq j+1$. Thus the errors of the input recursion cost at most
$$
 k\|e_1\|+(k-1)\|e_0\|
        +\tfrac12 k(k-1)\max_{1\leq j<k}\|\eta_j\|
$$
with the last term taken zero at $k=1$. Errors in the final sum after applying $U_{1/n}$ cost at most its norm times the largest such error, provided the perturbed vectors stay in the space where (2) holds.

This calculation does not make (9) automatic. The heat polynomial in (8) is **between the fields**. The projection onto single fields commutes with the heat semigroup, but its commutation with a polynomial interval on the polynomial space would already entail the desired invariance. Moving the recurrence through $U_{1/n}$ and then projecting would miss that issue.

## 4. Cost of expansion into ordinary products

For $k\geq1$ the roots of $\mathsf T_k(2x-1)$ are in $(0,1)$, so its coefficients alternate in sign. Their absolute sum equals $|\mathsf T_k(-3)|\leq(3+\sqrt8)^k$. The triangle inequality for (4) therefore yields
$$
 \sum_{j=0}^K|c_{N,K,j}|\leq (3+\sqrt8)^K\; .
 \tag{10}
$$
For the prescribed accuracy $n^{-m}$ this is $\exp(O_m(n\log n))$. A direct estimate multiplying this quantity by the individual fixed-order OPE errors would not be useful.

There is a matching lower bound in the universal scalar heat problem, allowing **arbitrary** real gaps in the window and arbitrary complex coefficients. Fix $m>0$ and suppose that for all large $n$,
$$
 \sup_{E\geq0}\left|e^{-E}-\sum_j a_{n,j}e^{-t_{n,j}E}\right|
          \leq C n^{-m}\;,\qquad 2/n\leq t_{n,j}\leq3/n\; .
$$
Then for some $c_m>0$ and all sufficiently large $n$,
$$
 \boxed{\displaystyle \sum_j |a_{n,j}|\geq \exp(c_m n\log n)\; .}
 \tag{11}
$$

**Proof.** For $\lambda>0$ use the analytic function in the unit disc
$$
 f_\lambda(z)=(1-z)^2
        \exp\left(-\lambda\frac{1+z}{1-z}\right)
            =\sum_{k\geq0} d_k z^k\; .
$$
The exponential has modulus at most one. Differentiation cancels the double pole, so $\sup|f_\lambda'|\leq4+2\lambda$. Orthogonality on circles and passage to the limit give $\sum_{k\geq1}k^2|d_k|^2\leq (4+2\lambda)^2$. Hence $\sum_k|d_k|\leq C_1(1+\lambda)$ by Cauchy–Schwarz. The functional on bounded scalar functions of energy given by $\sum_k d_k g(k)$ takes $g(E)=e^{-tE}$ to $f_\lambda(e^{-t})$.

At $t=1$ the latter equals $c_*e^{-\lambda C_*}$ with $c_*=(1-e^{-1})^2$ and $C_*=(1+e^{-1})/(1-e^{-1})$. For $0<t\leq 3/n$ it is at most $e^{-2\lambda n/3}$ since $\coth(t/2)\geq 2/t$. Testing the approximation gives
$$
 c_* e^{-\lambda C_*}\leq
 C C_1(1+\lambda)n^{-m}
       +e^{-2\lambda n/3}\sum_j |a_{n,j}|\; .
$$
Take $\lambda=m\log n/(2C_*)$. The first term is smaller than half the left side for all large $n$, proving (11). $\square$

The construction (4) attains the corresponding upper order for the scalar problem by (3), including the two outer heat factors. The same dual test with $\lambda$ fixed arbitrarily large shows that any scalar approximation with error tending to zero has $\log(\sum_j|a_{n,j}|)/n\to\infty$. This is a uniform approximation statement on all nonnegative energies. We do not infer a lower bound on the coefficients needed for a particular Yang–Mills state with a special spectral measure.

Thus the bounded recurrence (8) and the large cost (11) are consistent. An estimate on the actual signed observable would have to use cancellation before charging the absolute coefficients. The [two-boundary formula](OPE_MIRROR_QUOTIENT.md) permits this ordering for its final Gram residual. It does not give a small upper bound on (9). For a different family of signed sums with a fixed, bounded range of the variable $k/n$, see [the support criterion](OPE_GAP_SUPPORT.md).
