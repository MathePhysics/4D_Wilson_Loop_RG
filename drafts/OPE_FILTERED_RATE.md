# Explicit coefficients and a rate for the common-time expansion

The [fixed-filter theorem](OPE_ENERGY_FILTER.md) uses the same entire factor at every order. It gives density but does not specify the degree required for a given tolerance. Here we give a second construction with an explicit degree bound using prescribed rescalings of the same filter. This gives a stretched exponential bound **in the polynomial degree multiplying the filter**. Every term still has an entire factor of infinite order as a differential operation.

Keep the strip $|\operatorname{Im}z|\leq4$ and norm $\|\cdot\|_{A,B}$ of [the scalar theorem](OPE_ENERGY_FILTER.md#2-the-approximation-theorem). For definite exponents take
$$
 \delta=4/5\;,\qquad \gamma=9/10\;,\qquad
 R=n^{1/12}\;,\quad k=\lfloor n^{1/16}\rfloor\;,\quad V=n^{2/3}\; .
$$
One may take $9/10<\alpha<\beta<1$ for the graph construction. There is no optimisation of these exponents.

## 1. Formula

Use $h$ from [equation (1)](OPE_ENERGY_FILTER.md#1-construction-and-bounds) at this $\gamma$. It is zero-free on $|z|\leq 8$. Write $b_j$ for the Taylor coefficients of $1/h$ at zero. For $t>0$ set
$$
 \begin{aligned}
 Q_k(w)&=\sum_{j=0}^k b_j w^j\;,\\
 L_{n,t}(z)&=\sum_{j=0}^n
      \frac{(-tz)^j}{(j!)^2}\int_0^V e^{-v} v^j\,dv\;,\\
 F_{n,t}(z)&=h(z/R)\, Q_k(z/R)\, L_{n,t}(z)\; .
 \end{aligned}
 \tag{1}
$$
The coefficients in the second line are elementary since the integral is $j!(1-e^{-V}\sum_{i=0}^j V^i/i!)$. There is no Gram matrix in this prescription.

For each fixed $A>0$ and $0<t<B$ we claim
$$
 \boxed{\displaystyle
       \|e^{-t z}-F_{n,t}(z)\|_{A,B}
             \leq C e^{-c n^{1/16}}\; .}
 \tag{2}
$$
The constants may depend on $A,B,t$ and can be taken uniformly when $A,B,t$ are bounded above and $t,B-t$ bounded below by positive constants.

## 2. Removing the filter from the target

Set $G_n(z)=h(z/R)Q_k(z/R)$. Cauchy on $|w|=4$ gives $|b_j|\leq C4^{-j}$. On $|z|\leq R$ the reciprocal Taylor error therefore gives $|1-G_n(z)|\leq C4^{-k}$. The weighted target is bounded there by a constant independent of $n$.

On the rest of the strip, with $x=\operatorname{Re}z$, we have $|x|\geq R/2$ for large $n$ and
$$
 |G_n(z)|\leq C(k+1)\exp\big(C(|z|/R)^\gamma
                                      + k\log(1+|z|/R)\big)\; .
$$
The exponent and $\log(k+1)$ are $o(|x|)$ uniformly there since $k/R\to0$. The weighted target decays at least as $C\exp(-c_0 |x|)$ with $c_0>0$ depending on $t,B-t,A$. Hence
$$
 \|(1-G_n)e^{-t z}\|_{A,B}\leq C e^{-c k}\; .
 \tag{3}
$$

## 3. Approximating the filtered heat factor

Use $J(w)=\sum_{j\geq0}(-w)^j/(j!)^2$ and
$e^{-t z}=\int_0^\infty e^{-v}J(tvz)\,dv$ as in [the fixed-filter proof](OPE_ENERGY_FILTER.md#step-1-multiplying-a-heat-factor-by-the-filter). The positive and negative ends of the strip require different estimates.

For $x\geq0$, (3) of the filter note gives the factor $C\exp(-c(x/R)^\gamma)$. A fraction of this exponential pays for $Q_k$, at cost $\exp(C k\log(2+k))$ by maximising $k\log(1+x/R)-c'(x/R)^\gamma$. A second fraction absorbs $e^{A x^\delta}$ at cost
$$
 \exp\big(C_A R^{\gamma\delta/(\gamma-\delta)}\big)
                         =\exp(C_A n^{3/5})\; .
$$
For $x<0$ the exponential penalty $e^{-B|x|}$ pays the growth $e^{C(1+|x|/R)^\gamma}$ and the polynomial using a fixed fraction of $B$. For the large-$v$ estimate first reserve $(t/\theta_0)|x|$ from that penalty with $t/B<\theta_0<1$, leaving the same kind of bound with $B-t/\theta_0>0$.

Thus with $D_n=C(1+n^{3/5}+k\log(2+k))$, chosen large enough, we have the two inequalities
$$
 \begin{aligned}
 \|G_n J(tv\,\cdot)\|_{A,B}&\leq \exp(D_n+\theta_0 v)\;,\\
 \|G_n z^j\|_{A,B}&\leq \exp(D_n)(C R)^j(j!)^{1/\gamma}\; .
 \end{aligned}
 \tag{4}
$$
The first uses $|J(tvz)|\leq\exp(\theta_0 v+(t/\theta_0)(x_-+2))$. For the second, after the preceding charges the remaining weight can be bounded on both ends by $C e^{-c(|x|/R)^\gamma}$. Maximising $(|x|+4)^j$ against it gives the displayed bound using $j!\geq(j/e)^j$ for positive $j$.

The integral beyond $V$ in (4) costs $C\exp(D_n-(1-\theta_0)V)$. For $v\leq V$ the norm of the absolute Taylor tail starting at $j=n+1$ is at most
$$
 e^{D_n}\sum_{j>n}\frac{(C t V R)^j}{(j!)^{2-1/\gamma}}\; .
$$
Here $VR=n^{3/4}$ and $2-1/\gamma=8/9$. The ratios for $j\geq n$ are at most $C' n^{-5/36}$, and the first term is bounded by $\exp(-c n\log n)$ for large $n$ even after the factor $e^{D_n}$. The integral with $e^{-v}$ on $[0,V]$ costs at most that bound with a changed constant. As $D_n=o(V)$ we obtain
$$
 \|G_n(e^{-t z}-L_{n,t}(z))\|_{A,B}\leq C e^{-c n^{2/3}}\; .
$$
Together with (3) this proves (2). $\square$

## 4. Products of any fixed length

For the $m-1$ gaps of [the ordered product](OPE_FILTERED_PRODUCTS.md#1-input-and-statement), use $F_{n,t_i}$ from (1) in the corresponding relative energy variables. Denote the resulting common-time form by $\mathcal D_n$. The polynomial factor at each gap has degree at most $n+\lfloor n^{1/16}\rfloor$. The identical filter at that stage is $h(z/n^{1/12})$. It has the same entire order and the same positive-axis exponent as $h$, with constants allowed to depend on $n$. Therefore each output individually satisfies the [graph localisation proof](OPE_FILTERED_LOCALITY.md).

For $T_*=\sum_i t_i$ use the fixed exterior margins $a,b>0$ in (1) of the product note. Its [multilinear bound](OPE_FILTERED_PRODUCTS.md#4-transport-of-the-scalar-approximation) and (2) above give
$$
 \|X-T(a)\mathcal D_n T(b+T_*)\|
                 \leq C_{a,b,\mathbf t,\mathbf A} e^{-c n^{1/16}}\; .
 \tag{5}
$$
This is uniform on compact positive ranges of gaps and exterior margins for fixed labels. The differences of consecutive approximants are absolutely summable in that operator norm. The coefficients of each block are determined before any external states are chosen. No claim of absolute summability of all separate derivative monomials without their grouped cancellations is made. In particular (5) gives no convergence rate in the weight filtration of the ordinary polynomials.
