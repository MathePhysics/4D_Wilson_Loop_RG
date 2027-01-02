# One entire energy filter for all positive time gaps

This is the scalar approximation used in [the expansion of ordered products](OPE_FILTERED_PRODUCTS.md). A time derivative of a field in a multiple product can measure an **energy difference** of either sign. We need rapid decay for large positive differences. Large negative differences will be paid for by a positive incoming time margin. A small complex strip is included so that the result applies to continuous spectra on both sides of an operator block.

All parameters are dimensionless in units $u=1$. Fix
$$
             3/4<\delta<\gamma<1\; .
$$
The lower restriction on $\delta$ comes from [the spatial Wilson estimate of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1276). For polynomial fields alone one can instead take $0<\delta<\gamma$ with $\gamma>1/2$.

## 1. Construction and bounds

Set $p=1/(2\gamma)$, $a_j=j^{-p}$ for $j\geq1$ and $\operatorname{sinc} w=\sin(w)/w$ with value one at zero. Use
$$
 H_0(z)=\prod_{j=1}^{\infty}\operatorname{sinc}(a_j\sqrt z)\;,\qquad
 h(z)=H_0(z+10i)H_0(z-10i)\; .
 \tag{1}
$$
Each factor is defined by its even series, so no square-root branch is needed. We fix this $h$ once. Its two shifts make it real and strictly positive on the real axis and keep the zeros away from the strip needed below.

**Bounds.** Both functions are entire. For all complex $z$,
$$
 |h(z)|\leq C e^{C|z|^\gamma}\; .
 \tag{2}
$$
For real $x\geq0$ and $|y|\leq 8$ one has
$$
 |h(x+iy)|\leq C e^{-c x^\gamma}\; .
 \tag{3}
$$
On the same strip, for $x$ of either sign,
$$
 |h(x+iy)|^{-1}\leq C
         \exp\big(C(1+|x|)^\gamma\log(2+|x|)\big)\; .
 \tag{4}
$$

**Proof.** On compact sets the sum of the deviations from one in the tail of the product converges since $\sum a_j^2<\infty$. There are no zeros except the zeros of the individual factors. For $R=|z|\geq1$ split the product for $H_0$ at $J=\lceil(4R)^\gamma\rceil$. Through $J$ use $|\operatorname{sinc} w|\leq e^{|w|}$, from the integral of the cosine. The cost in the logarithm is at most $C\sqrt R\,J^{1-p}\leq C'R^\gamma$. Beyond $J$ one has $|a_j\sqrt z|\leq1/2$ and the log cost for either the factor or its inverse is at most $C R\sum_{j>J}j^{-2p}\leq C'R^\gamma$. This proves (2), with a change of constants for the shifts.

For $z=x+iv$ with $x$ large positive and $|v|\leq18$ one has $|\operatorname{Im}\sqrt z|\leq C/\sqrt x$. For $j\leq c_1 x^\gamma$ with small fixed $c_1$, the argument $a_j\sqrt z$ has modulus at least four. Thus the sinc has modulus at most $1/2$ there for large $x$. On all the other factors use
$$
 |\operatorname{sinc}w|\leq\cosh(|\operatorname{Im} w|)
                 \leq e^{|\operatorname{Im} w|^2/2}\; .
$$
Their product costs at most $\exp(C\sum_j a_j^2/x)$. This proves (3) for the two shifted factors.

Finally $2\leq|v|\leq18$ for each shifted argument in (4). On the first $J$ factors, using $|\sin w|\geq |\sinh(\operatorname{Im} w)|$, we have
$$
 |\operatorname{sinc}(a_j\sqrt z)|
      \geq\frac{|\operatorname{Im}\sqrt z|}{|\sqrt z|}
      \geq\frac{|v|}{2|z|}\; .
$$
The reciprocal costs at most $C J\log(2+|z|)$ in the logarithm. Use the earlier small-argument bound on the remaining factors. Compact intervals are covered by absence of zeros. $\square$

If $h(z)=\sum_k h_k z^k$, Cauchy's formula with radius of order $k^{1/\gamma}$ gives
$$
 |h_k|\leq\frac{C^{k+1}}{(k!)^{1/\gamma}}\; .
 \tag{5}
$$
Multiplication by any fixed polynomial preserves this bound with changed constants. The absolute sums of the corresponding Taylor series are bounded by $C e^{C|z|^\gamma}$, either by summation or by Cauchy on the circle of twice the evaluation radius.

## 2. The approximation theorem

Use the closed strip $|\operatorname{Im}z|\leq4$. Put $x=\operatorname{Re}z$, $x_+=\max(x,0)$ and $x_-=\max(-x,0)$. For $A>0$, $B>0$ use the norm
$$
 \|f\|_{A,B}=\sup_{|\operatorname{Im}z|\leq4}
           e^{A x_+^\delta-B x_-}|f(z)|\; .
$$
We may work in the Banach space of continuous functions on this strip vanishing at infinity after multiplication by the weight, holomorphic in its interior. For $0<t<B$,
$$
 \boxed{\displaystyle
  \inf_{P\ {\rm polynomial}}\|e^{-t z}-h(z)P(z)\|_{A,B}=0\; .}
 \tag{6}
$$
The bound $B>t$ is essential for the target at the negative end of the strip. The same filter $h$ works for every $t,A,B$ in the indicated ranges.

### Step 1. Multiplying a heat factor by the filter

Write $\mathcal M$ for the closure of $h$ times the polynomials in the stated norm. Define
$$
 J(w)=\sum_{k\geq0}\frac{(-w)^k}{(k!)^2}
     =\frac{1}{2\pi}\int_0^{2\pi}e^{2i\sqrt w\cos\theta}\,d\theta\; .
$$
The identity follows by taking the constant Fourier coefficient of each power of the cosine. For fixed $v\geq0$, $h(z)J(tvz)$ belongs to $\mathcal M$. Indeed the absolutely summed Taylor series of $J(tvz)$ is at most $\exp(2\sqrt{tv|z|})$, dominated on the positive end by (3) since $\gamma>1/2$, and on the negative end by the exponential weight. Thus truncation converges in norm, locally uniformly in $v$.

For integrating over all $v$, keep the oscillation. The integral representation gives $|J(tvz)|\leq\exp(2\sqrt{tv}\,|\operatorname{Im}\sqrt z|)$, with $|\operatorname{Im}\sqrt z|^2\leq x_-+2$ on the strip. Choose $t/B<\theta_0<1$. Then
$$
 2\sqrt{tv}\,|\operatorname{Im}\sqrt z|
       \leq\theta_0 v+(t/\theta_0)(x_-+2)\; .
$$
Consequently $\|h(z)J(tvz)\|_{A,B}\leq C e^{\theta_0 v}$. The norm integral against $e^{-v}\,dv$ lies in $\mathcal M$. At each fixed $z$ one can integrate the series absolutely against the same weight, since the integrated absolute series is $e^{t|z|}$. We obtain
$$
 h(z)\int_0^\infty e^{-v}J(tvz)\,dv=h(z)e^{-t z}\in\mathcal M\; .
 \tag{7}
$$
Termwise absolute integration in the **strip norm** was not used.

The map $w\mapsto h(z)e^{-wz}$ is norm holomorphic for $0<\operatorname{Re}w<B$ by (2)–(3) with strict margins. Its image in the quotient by $\mathcal M$ vanishes on the real segment by (7). Scalarisation and analytic uniqueness give $h(z)e^{-wz}\in\mathcal M$ throughout this strip of parameters.

### Step 2. Removing the filter on the target

For $\epsilon>0$ let $g_\epsilon(z)=e^{-\epsilon z^2}/h(z)$. By (4) it decays faster than every inverse power of $|x|$ on $|\operatorname{Im}z|\leq 7$. With the convention $\widehat g_\epsilon(\omega)=\int g_\epsilon(x)e^{-i\omega x}\,dx$, horizontal contour displacement to height $-6\operatorname{sign}\omega$ gives $|\widehat g_\epsilon(\omega)|\leq C_\epsilon e^{-6|\omega|}$. The vertical sides vanish by (4). Fourier inversion on the real line and analytic uniqueness give, on the smaller strip,
$$
 e^{-t z-\epsilon z^2}
    =\frac{1}{2\pi}\int_{\mathbb R}\widehat g_\epsilon(\omega)
                              h(z)e^{-(t-i\omega)z}\,d\omega\; .
$$
The integral converges in norm, since the remaining factor costs at most $C_{A,B,t}e^{4|\omega|}$. By Step 1 the integral lies in $\mathcal M$. Now let $\epsilon\downarrow0$. The Gaussian is bounded by $e^{16\epsilon}$ throughout the smaller strip. The weighted target vanishes at both ends, and convergence is uniform on compact sets. This proves (6). Real coefficients suffice by conjugating the polynomial and averaging.

## 3. A sequence independent of the exterior observation

For a fixed gap $t>0$ choose real polynomials $P_{t,n}$ by (6) such that for positive integers $n$,
$$
 \|e^{-t z}-h(z)P_{t,n}(z)\|_{n,t+1/n}\leq 2^{-n}\; .
 \tag{8}
$$
For any **fixed** $A>0$ and $B>t$ this gives the same error bound once $n\geq A$ and $1/n\leq B-t$. The sequence depends on the gap and the fixed scalar conventions. It is independent of the labels, the state, both external heat margins and the spectators. The polynomial degrees are not bounded by $n$, and no estimate on the individual power coefficients is implicit. The geometric estimate is in the approximation index in (8), not in engineering weight.
