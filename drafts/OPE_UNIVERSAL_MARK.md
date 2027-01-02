# A single sequence of polynomial marks for the convergence test

Use the periodic infinite-volume polynomial space and the reflected pairing of [the pair criterion](OPE_PAIR_CRITERION.md). Work in units $u=1$. The purpose is to test the **ordinary** one-field expansion. In [the compactly supported test](OPE_GAP_SUPPORT.md#5-one-gap-and-derivatives-of-one-input-field), the choice of test and the constant in the linear derivative cutoff can depend on the component one needs to detect. Here one sequence suffices for all basis pairs. The price is a derivative order $n$ times an arbitrarily slowly increasing factor at gap $1/n$. There is a sharpness statement for the scalar approximation in Section 4.

## 1. The prescribed input

Take any $1/2<\gamma<1$, $\delta<\gamma$ positive, and use $h$ of [the filter note](OPE_ENERGY_FILTER.md#1-construction-and-bounds). One can use exactly the same $h$ as for the Wilson problem by taking $\gamma>3/4$. In this note the inputs are ordinary point fields and have polynomial energy bounds. Put $p=1/(2\gamma)$, $a_j=j^{-p}$, and
$$
 h_J(z)=\prod_{j=1}^J
    \operatorname{sinc}(a_j\sqrt{z+10i})\,
    \operatorname{sinc}(a_j\sqrt{z-10i})\;,\qquad
 S_J=2\sum_{j=1}^J a_j\; .
 \tag{1}
$$
Choose any integer sequence $J_n\to\infty$. Put $J=J_n$ and use
$$
 \begin{aligned}
 m_n&=\lceil 4n S_J^2\rceil\;,\qquad
 q_n(z)=\sum_{l=0}^{m_n} b_{J,l}z^l\;,\qquad b_{J,l}=[z^l]h_J(z)\;,\\
 B^{(n)}&=\sum_{l=0}^{m_n}(-1)^l b_{J,l}
                                  (\partial_0^{\rm phys})^l B\; .
 \end{aligned}
 \tag{2}
$$
The coefficients are real and independent of the labels and the state. The sign gives the multiplier $q_n(E_{\rm out}-E_{\rm in})$ by [the interval derivative identity](OPE_FILTERED_SPATIAL.md#3-the-cost-of-differentiating-a-block). At each $n$ this defines an ordinary finite label in P of weight at most $d_B+m_n$. The construction requires physical differentiation, including the lower weight terms fixed by the calibration.

For fixed $a,b>0$ and fixed ordinary labels $A,B$,
$$
 \boxed{\displaystyle
 \|T(a) A T(1/n) B^{(n)} T(b)-T(a)D_h(A,B)T(b)\|
              \leq C_{a,b,A,B}\big(n^{-1}+J_n^{1-2p}\big)\; .}
 \tag{3}
$$
The bound holds on the polynomial cyclic space and with the full interval bounds also on the joint space. The vectors of $B^{(n)}$ alone at margin $1/(2n)$ converge in every fixed $(1+H)^l$ norm at the same rate. These last assertions concern creation from the vacuum in the indicated orientation.

As $m_n=O(nJ_n^{2-2p})$, one can meet **any** prescribed derivative budget $M_n$ with $M_n/n\to\infty$ by taking $J_n$ increasing sufficiently slowly. For a concrete choice take the largest $J$ with $\lceil4n S_J^2\rceil\leq M_n$ once such a $J$ exists. Alternatively $J_n=\lceil n^{1/(2p-1)}\rceil$ gives error $O(1/n)$ and order $O(n^{1/(2p-1)})$. For every $\epsilon>0$ one can achieve this rate with order $O(n^{1+\epsilon})$ by taking $p$ sufficiently close to one, using the polynomial version of the filter theorem.

## 2. Uniformity of the approximation

First consider the strip $|\operatorname{Im}z|\leq4$ and write $x=\operatorname{Re}z$. For every fixed $d>0$ and all sufficiently large $J$,
$$
 |h_J(z)-h(z)|\leq C_d J^{1-2p}
 \begin{cases}
        (1+x)^{-d} & x\geq0\;,\\
        \exp(C_d(1+|x|)^\gamma) & x<0\; .
 \end{cases}
 \tag{4}
$$
The same bounds without the factor $J^{1-2p}$ hold for $h_J$ and $h$. To see this, on the positive end reserve a fixed number of the first pairs to give $(1+x)^{-d-2}$ by the elementary sine bound. All remaining partial products are uniformly bounded there by the $\cosh$ bound of [the filter proof](OPE_ENERGY_FILTER.md#1-construction-and-bounds). The difference of either factor from one is bounded by
$$
 C a_j^2(1+|x|)\exp(a_j|\operatorname{Im}\sqrt{z\pm10i}|)\; ,
$$
using the integral of the cosine and its second-order remainder at zero. Telescope the omitted factors and use $\sum_{j>J}a_j^2\leq C J^{1-2p}$. On the negative end use the absolute product estimate of the same proof, uniform for every partial product, and absorb the polynomial cost in the exponential. This proves (4).

For the Taylor error use instead $|h_J(z)|\leq\exp(S_J(\sqrt{|z|}+\sqrt{10}))$. Cauchy on the circle of radius $(2l/S_J)^2$ gives for $l\geq1$
$$
 |b_{J,l}|\leq e^{\sqrt{10}S_J}
                       \left(\frac{eS_J}{2l}\right)^{2l}\; .
$$
Maximise $u^l e^{-u/(2n)}$ at $u=2nl$. Thus
$$
 \sup_{z\in\mathbb C}e^{-|z|/(2n)}|q_n(z)-h_J(z)|
    \leq e^{\sqrt{10}S_J}\sum_{l>m_n}
                \left(\frac{e n S_J^2}{2l}\right)^l
    \leq C e^{-c m_n}\; .
 \tag{5}
$$
The ratio inside the power is at most $e/8$ and the prefactor is absorbed uniformly since $m_n\geq4n S_J^2$.

Apply [the band estimate (6)](OPE_FILTERED_PRODUCTS.md#2-meaning-of-a-multiplier-on-an-energy-chain) at energies $E_0,E_1,E_2$ in the discs of radius two about $j_0,j_1,j_2$. With $z=E_1-E_2$ the difference in (3) between the two exterior heat factors is
$$
 e^{-E_1/n}(q_n-h_J)(z)+e^{-E_1/n}(h_J-h)(z)
                           +(e^{-E_1/n}-1)h(z)\; .
$$
For the first term use $|z|\leq j_1+j_2+4$ in (5). After the incoming heat factor there remains $C e^{-j_1/(2n)-b j_2/2}$ for large $n$. This pays all polynomial block costs with a polynomial loss in $n$, absorbed by $e^{-c m_n}$. For the second term (4) with $d$ large sums the intermediate band above $j_2+4$. Below that threshold all costs are bounded by a fixed subexponential in $j_2$ and polynomial powers of $1+j_0$. For the third term use $|e^{-E_1/n}-1|\leq C(1+j_1)/n$ and the same summation. The outgoing heat factor sums $j_0$ throughout. This proves (3).

For the vector assertion write $\xi_j$ for the undamped energy band of $B\Omega$ in [the gap representation](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation). Its norm grows at most polynomially. The limit is $\sum_j h(H)\xi_j$. To retain spare heat at the smaller margin, repeat (5) with $e^{-|z|/(4n)}$. The ratio inside the power is then at most $e/4<1$. The rest of the proof on $E\geq0$ uses (4) with arbitrarily large $d$ and $1-e^{-E/(2n)}\leq E/(2n)$. This proves convergence in every claimed norm. $\square$

## 3. Exact reduction to the ordinary Gram minimisation

Let $P_D(a)$ project onto single ordinary labels through weight $D$ at $ae_0$, $P$ the limiting projection and
$$
 Y_{n,A,B}=[A(ae_0)B^{(n)}((a+1/n)e_0)]\; .
$$
For **any** sequence $D(n)\to\infty$, (3) on the vacuum gives
$$
 \lim_{n\to\infty}\|(1-P_{D(n)}(a))Y_{n,A,B}\|^2
                 =\|(1-P)T(a)D_h(A,B)\Omega\|^2\; .
 \tag{6}
$$
Indeed first replace $Y_{n,A,B}$ by its norm limit under a contraction and then use strong convergence of the projections. The [single-filter criterion](OPE_FILTERED_PRODUCTS.md#6-relation-to-the-original-completeness-problem) now yields
$$
 \boxed{\displaystyle
 \mathcal H_{\rm poly}=\mathcal V\quad\Longleftrightarrow\quad
 \lim_{n\to\infty}\|(1-P_{D(n)}(a))Y_{n,A,B}\|=0
                       \quad\text{for all basis pairs }A,B\; .}
 \tag{7}
$$
It suffices to take one $a>0$, one $J_n\to\infty$ and one $D(n)\to\infty$. Even the choice $D(n)=n$ suffices in (7). The output weight need not dominate the input derivative order. For smaller positive $\delta$ in the scalar theorem one simply absorbs the fixed polynomial bounds in $\exp(C(1+j+k)^\delta)$.

In the [exact RG minimisation](OPE_RG_ERROR_BUDGET.md#1-a-gram-minimisation-before-the-limit), take $t=1/n$ and form the physical column (2) **before** computing the two reflected copies. At fixed $n,D(n)$ the cutoff and volume limits of that minimisation are exactly the square on the left of (6). In particular if the ordinary expansion fails, then for some fixed basis pair these explicit bounded product vectors have a strictly positive limiting squared Gram error for every diverging choice of output weights. No growing family of exterior configurations or search for a compactly supported witness is required. A proof that the signed marked errors tend to zero for this one sequence of columns is still needed. The norm limit in (3) alone does not supply it.

## 4. Why a fixed linear cutoff cannot approximate this particular filter uniformly

Here the issue is scalar approximation on the whole positive energy axis. Suppose polynomials $Q_n$ of degree at most $Cn$ satisfy, along an unbounded subsequence,
$$
 \sup_{E\geq0}e^{-E/(2n)}|Q_n(E)|\leq M\;,\qquad
              Q_n(E)\longrightarrow h(E) \quad (E\geq0)\; .
 \tag{8}
$$
Then $h(w^2)$ would be of finite exponential type in $w$. Indeed, form
$$
         R_n(w)=Q_n(w^2)(1-w^2/n^2)^{\lceil n/2\rceil}\; .
$$
It has degree $d_n\leq C'n$ and sup norm at most $M$ on $[-n,n]$. On writing $w=n(\zeta+\zeta^{-1})/2$ with $|\zeta|\geq1$, the maximum principle applied to $\zeta^{-d_n}R_n(n(\zeta+\zeta^{-1})/2)$ on the exterior disc gives
$$
 |R_n(w)|\leq M|\zeta|^{d_n}
       \leq M\exp(C'|w|)\; .
$$
Here $|\zeta|\leq |w|/n+\sqrt{1+|w|^2/n^2}\leq\exp(|w|/n)$. Compact normality and uniqueness on the real line give the same bound for $h(w^2)$.

But at $w=ir$ each shifted pair in (1) is an absolute square, at least one. In fact for $u+iv=a_j\sqrt{-r^2+10i}$ one has $|v|\geq|u|$ and
$$
 |\sin(u+iv)|^2=\sin^2u+\sinh^2v
      \geq u^2+v^2+(v^4-u^4)/3\geq u^2+v^2\; .
$$
The first inequality follows from the fourth-order upper bound on $\cos(2u)$ and the fourth-order lower bound on $\cosh(2v)$. For each fixed $J$ the first $J$ pairs alone have logarithm $r S_J+O_J(\log r)$ as $r\to\infty$. Since $S_J\to\infty$, finite exponential type is impossible. This contradicts (8).

The sequence in (2) satisfies the scalar boundedness and convergence in (8) by (4)–(5). Thus divergence of the degree divided by $n$ is necessary and can be arbitrarily slow **for this scalar target and this norm**. This lower bound does not concern approximation on one specific spectral measure. It neither rules out the linear cutoff of the compact test in the gap note nor gives a lower bound on the ordinary OPE weight.

## 5. Size of the actual mark with symmetric margins

Write $U_n=T(1/(2n))B^{(n)}T(1/(2n))$ for the single interval, and take $B$ of exact positive weight. Here we also assume the [fixed-window spectral mass estimate (6)](OPE_RUNNING_BASIS.md#3-a-spectral-consequence-for-the-physical-fields) for the reflected label. Under that comparison, for every $J_n\to\infty$,
$$
             \lim_{n\to\infty}\frac{1}{n}\log\|U_n^*\Omega\|
                                  =+\infty\; .
 \tag{9}
$$
Indeed the second line of [the orientation formula (1)](OPE_DERIVATIVE_ORIENTATION.md#1-signs-and-margins) has multiplier $e^{-E/(2n)}q_n(-E)$. By (5) it differs from $e^{-E/(2n)}h_{J_n}(-E)$ by at most $C e^{-c m_n}$. For any fixed $L$ eventually $J_n\geq L$, and Section 4 gives $h_{J_n}(-E)\geq h_L(-E)$. On $(1-\epsilon)^2 n^2 S_L^2\leq E\leq n^2 S_L^2$, with $0<\epsilon<1/2$, the latter times the heat factor is at least
$$
 \exp\big((1/2-\epsilon)n S_L^2-O_L(\log n)\big)\; .
$$
The undamped mass on this band grows polynomially up to a slowly varying factor. This proves (9) on taking $L$ arbitrarily large. The growth concerns the reversed single interval although (3) holds for the actual ordered product.

For the slowly increasing choices $J=J_n$ with $J^{2p-1}=o(n)$ there is an exact rate,
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}\frac{\log\|U_n^*\Omega\|}{n S_J^2}
       =\lim_{n\to\infty}\frac{\log\|U_n\|}{n S_J^2}
       =\frac12\; .}
 \tag{10}
$$
For the upper bound apply Cauchy on radius $|z|+1$ to the coefficients of $h_J$ and sum the absolute geometric series. It gives
$$
 |q_n(z)|\leq (1+|z|)\exp\big(S_J(\sqrt{|z|}+1+\sqrt{10})\big)\; .
$$
On bands $j,k$ the two heat factors pay $(j+k)/(2n)$ in the exponent. Summing as in [the completed square estimate](OPE_DERIVATIVE_ORIENTATION.md#2-sharp-growth) costs at most a polynomial in $n,1+S_J$ times $\exp(nS_J^2/2+C S_J)$. The block estimate used here is for the original fixed $B$ with the scalar polynomial on the chain.

For the reverse inequality use the same spectral band as in the proof of (9), now with $L=J$. The spectral comparison holds along the scale $n^2 S_J^2\to\infty$ at the fixed endpoint ratio. Put $r=\sqrt E$. Uniformly on the band,
$$
 r J^{-p}\asymp n/J^{2p-1}\longrightarrow\infty\; .
$$
In each factor $|\operatorname{Im}\sqrt{-r^2+10i}|\geq r$ and $|\sqrt{-r^2+10i}|\leq 2r$ for large $r$. Using the hyperbolic sine lower bound gives
$$
 \log h_J(-r^2)\geq rS_J-2\sum_{j=1}^J\log(Cr j^{-p})
             \geq rS_J-O\big(J(1+\log(r J^{-p}))\big)\; .
$$
The last estimate uses $\log J!\geq J\log J-J$. The loss is $o(n S_J^2)$ since $n S_J^2/J\asymp n/J^{2p-1}$. Thus the lower logarithmic rate is at least $1/2-\epsilon$ by (5), and (10) follows on sending $\epsilon$ to zero.

These lower bounds depend on the single-field spectral comparison. None of (3), (6), (7) or the scalar obstruction uses it. In particular (10) quantifies the loss of treating the second mark in isolation at a symmetric shrinking margin. It does not bound the signed Gram minimisation in (7) from below.
