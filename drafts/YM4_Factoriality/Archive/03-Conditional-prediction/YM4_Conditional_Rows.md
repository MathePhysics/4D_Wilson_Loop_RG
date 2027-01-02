# Summing the row errors before choosing a coefficient

Use the selected row isometry $j$ and $T_s=e^{-sH}$. Let $B_i$ be any finite partition by [sharp physical multipliers](../02-Reconstruction/YM4_Sharp_Multiplication.md) in a fixed compact spatial enclosure. Write $b_i$ for their indicators. Take the joint partition of strict interior and strict exterior measurements, with a common time margin $g>0$. For $p\in Z(M_R)$,
$$
             [\alpha_r(p),B_i]=0,\qquad |r|<g .
$$
The interior part uses $p\in M_R'$ and the exterior part $p\in M_R$. The proof below works for every contraction with these commutations.

For a real smooth density $\chi$ supported compactly inside $(-g,g)$ with
$\|\chi^{(k)}\|_1\le A B^k k!^{1+1/\rho}$, $\rho>6$, set
$$
 X=\int\chi(r)\alpha_r(p)\,dr,\qquad
 X_+(s)=\sum_{k=0}^{N(s)}\frac{s^k}{k!}\operatorname{ad}_H^k X,\qquad
 N(s)=\lfloor c_0 s^{-\rho}\rfloor .
$$
Take $c_0$ sufficiently small depending on the density. At all sufficiently small $s>0$,
$$
 \boxed{\displaystyle
  \sum_i\|(X T_s B_i - T_s B_i X_+(s))u\|
                      \le C e^{-c s^{-\rho}}\|u\| .}             \tag{1}
$$
The norm is taken **before** summation. In particular the vectors used against these differences can be chosen independently from the entire row probability space with second norms at most one. In [(17) of the two-row estimate](../10-Time-faces/YM4_Separated_Rows.md#conditioning-in-full-row-norm) the arbitrary final coefficient is common to the sum. The constants in (1) are independent of the partition and $u$.

## Proof

For a smooth weight $a$ write $X(a)=\int a(r)\alpha_r(p)\,dr$. Thus $\operatorname{ad}_H^k X=i^k X(\chi^{(k)})$ by translation of the weight. Use
$$
       a_s=\sum_{l=0}^{N(s)}(is)^l\chi^{(l)}/l!,
                   \qquad X(a_s)=X_+(s).
$$
The bounds $\|a_s^{(k)}\|_1\le A' (B')^k k!^{1+1/\rho}$ are uniform. Indeed $(l+k)!\le 2^{l+k}l!k!$ and we can require
$2^{1+1/\rho} B s (2N(s))^{1/\rho}<1/8$. For $0<y\le s$ put
$$
       A_y(r)=\sum_{k=0}^{N(y)}(-iy)^k a_s^{(k)}(r)/k! .
$$
Use the same $c_0$ for $N(y)$, decreased once for the uniform derivative bounds. Then $A_{0+}=a_s$ in first norm. Between the jumps of $N$ the first norm of $(\partial_y+i\partial_r)A_y$ is at most $C e^{-c y^{-\rho}}$. Only the last derivative survives and the polynomial factor $(1+N)^{1+1/\rho}$ is absorbed by the geometric decrease. Each jump at $y_n=(c_0/n)^{1/\rho}$ costs at most $C e^{-cn}$. At $y=s$ the first norm of $A_s-\chi$ is at most $C e^{-c s^{-\rho}}$. In the double sum every order $1$ through $N(s)$ cancels by the binomial formula. At higher orders $m\le2N(s)$ the absolute sum is bounded by $A(2Bs)^m m!^{1/\rho}$, again geometrically small. At a jump endpoint take the convention in the definition of $N$ and include any endpoint jump.

For $0<y<s$ use the vector
$$
       F_i(r,y)=T_{s-y}\alpha_r(p) T_y B_i u .
$$
It satisfies $\partial_y F_i=-i\partial_r F_i$ by positive heat on the two sides. The [Wilson interval bound (10)](../10-Time-faces/YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors) gives
$$
               \sum_i\|F_i(r,y)\|\le e^{C y^{-6}}\|u\| .
$$
In the derivative of $\int A_y F_i\,dr$ integrate by parts in $r$. The only continuous error is the integral against $(\partial_y+i\partial_r)A_y$. After summing norms the cost is bounded by
$$
 C\|u\|\left(\int_0^s e^{-c y^{-\rho}+C y^{-6}}\,dy+
       \sum_{n\ge N(s)}e^{-cn+C(n/c_0)^{6/\rho}}\right)
                         \le C' e^{-c' s^{-\rho}}\|u\|.
$$
Pass to the two endpoints first for each finite partition by strong continuity. At zero move $X(a_s)$ through $B_i$. At $s$ replace $A_s$ by $\chi$ using the same Wilson bound there. This proves (1). No analytic vector assumption on $p\Omega$ was used.

## Arbitrary subsequent observations

Let the earlier row be at $-v-s$, the later at $-v$, and let $\mathcal C$ observe arbitrary original links from $-v$ up to the common distant end of the future arc. Use the reversed [finite conditioning identity (26)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell), with the remote row included before [removal](../10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions). Then
$$
 \sum_i\left\|
 \mathbb E\!\left[
       b_i(X_{-v-s}) (j X_+(s)u)(X_{-v-s})
           -(j X T_s B_i u)(X_{-v})\mid\mathcal C\right]
                              \right\|_2
                \le C e^{-c s^{-\rho}}\|u\| .                    \tag{2}
$$
The norms mean ordered upper limits, with the physical partition and compatible $s$ fixed first. Indeed $B_i X_+(s)u$ is a physical column. Its conditional prediction on the future arc of length $P/2-2b$ agrees in second norm with $j T_s B_i X_+(s)u$ on the later row, first by the two-face identity on bounded restarts and then by closure. Here $P$ is the period and $b>s$ is fixed. Use the tower property and (1). The selected centre can be shifted as in [(9)](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#a-reversible-transition-on-the-quotient-data) on bounded inputs before closure.

Use the following variant of [(13)](YM4_Projection_Heat.md#conditioning-first-on-the-two-rows-of-reflection) so that the whole conditioning lies in that arc. Start the ordering with $\Gamma_1=X_{t/2}$ alone. The total gain is unchanged in the limit since
$$
 \lim\|\mathbb E[f(X_0)\mid\Gamma_1]\|_2^2
     =\|T_{t/2}f\|^2=\langle f,T_t f\rangle
     =\lim\|\mathbb E[f(X_0)\mid\Gamma]\|_2^2
$$
by the one-row prediction and reflection, writing $f$ also for its physical vector. Apply the low endpoint estimate with just the near row, which is still away from the window. The upper endpoint and the two exit argument are unchanged. With the near row held, the periodic complement is a single time interval $(t/2-P,t/2)$. Outside the window at zero it has two parts with all the distant selectors on the longer part. Contract those two parts separately as in (14). This gives (13)–(15) with $\Gamma_1$, without requiring a comparison of individual gains under the two initial observations. Take $v>0$ fixed until after the ordered limits so that $-v$ precedes the window.

In (2) replace conditioning by the **whole array** of successive differences from (13), with any fixed order or an average over orders. The same bound holds with the norm of that array inside the sum, since its components are orthogonal and each uses only the future arc. This allows any subset of positions and any coefficients of joint array norm at most one separately for each $i$. Alternatively, for one conditioning, multiply each term by a different bounded function of all the observations before summation, at unit cost for coefficients of modulus at most one. There is no restriction on the component in (15) crossing the sphere.

The second term in (2) involves $X$ applied to a predicted vector. Its row value need not be the product of $jX\Omega$ with the prediction. The proof moves the central insertion through the physical partition. It does not move it through a raw observation.

## Moving a sharp partition between the two central sectors

For this assertion use $p$ itself with $q=1-p$, and put
$$
                 y_t=p T_t q\Omega,\qquad b>0.
$$
Then
$$
 \boxed{\displaystyle
 \sum_i\|T_b p T_t B_i q\Omega-T_b B_i y_t\|
       \le C_{b,g}\, t\big(\|y_t\|^{1/2}+t\big)=o(t).}           \tag{3}
$$
The constants also depend on the common spatial enclosure. All partitions may vary with $t$, keeping this enclosure and the positive margin. In particular $p\Omega$ need not have finite energy. The same estimate holds with $p,q$ exchanged. The two first order errors together give
$$
       \sum_i\|T_b[p,T_t]B_i\Omega
                        -T_b B_i(1-T_t)p\Omega\|=o(t).            \tag{4}
$$
The individual terms in (3) are controlled in difference even if the two orders divided by $t$ have no separate limits.

To prove (3), let $U(z)=e^{izH}$, $z=x+i r$. Use the following holomorphic function with values in the finite sum of the Hilbert spaces with the sum norm. For $|x|<g$, $-b/2<r<g$ its components are
$$
 F_i(z)=
 \begin{cases}
 U(ib+z) B_i U(-z)y_t,                              &r<0,\\
 T_b p U(z) B_i U(it-z) q\Omega,                    &0\le r\le t,\\
 T_b p T_t q U(z-it) B_i\Omega,                     &r>t .
 \end{cases}
$$
The formulas glue at $0,t$ in the imaginary coordinate by the two commutations with $\alpha_x(B_i)$ and vacuum invariance. Apply the same Wilson bound (10) as before. In the bottom part $\sum_i\|F_i(z)\|\le C_b\|y_t\|$ since the first heat has width at least $b/2$. In the middle the bound is $\exp(C(1+r^{-6}))$ and above it is $\exp(C(1+(r-t)^{-6}))$.

Here is why these estimates give a bound independent of $t$ and the partition on a fixed smaller disc about zero. The positive part $w$ of the log of the sum norm is subharmonic. For $L$ large the set $w>L/2$ lies in the union of two horizontal strips of widths $C L^{-1/6}$ about $0,t$, including their edges. In any disc of radius $D L^{-1/6}$ it occupies less than $1/5$ of the area if $D$ is sufficiently large. If $w>L$ at the centre and the disc is interior, then $w>2L$ somewhere in the disc, by the mean inequality. Iterate with $2^k L$. The sum of the radii is less than the spare distance to the outer rectangle for $L$ sufficiently large. This contradicts local boundedness for the original finite partition. Consequently Cauchy's bounds for the first two derivatives on a still smaller disc are uniform in the sum norm.

In the bottom part and at zero use the bound $C_b\|y_t\|$. A first difference from $-i\sqrt{\|y_t\|}$ to zero and the second derivative bound give $\sum_i\|F_i'(0)\|\le C_{b,g}\sqrt{\|y_t\|}$ for small $t$. If $y_t=0$ use analytic uniqueness. Taylor's formula up to $it$ proves (3) since $y_t\to p q\Omega=0$. Subtraction gives (4), using $p T_t q-q T_t p=[p,T_t]$.

Thus one may apply (3) in either direction to the **unsmoothed** $p$, before conditional expectation on the raw data in (2) or the entire orthogonal array there. In the second term $T_b B_i y_t$ becomes the prediction of the earlier outcome times the earlier $y_t$ column, using a fixed interval $b$. For example if $\mathcal C$ is as in (2) at zero and $D_i$ are arbitrary $\mathcal C$-measurable scalars of second norm at most one, then
$$
 \sum_i\mathbb E\!\left[\overline{D_i}\,
             (j T_b p T_t B_i q\Omega)(X_0)\right]
  =\sum_i\mathbb E\!\left[\overline{D_i}\, b_i(X_{-b})
                      (j y_t)(X_{-b})\right]+o(t).
$$
Use the ordered limits at fixed $t,b$ before dividing by $t$. Here the coefficients need not act by physical multipliers. The fixed heat $b$ is essential in the proof of the estimate through the lower part. The formula transfers the outcome and retains the transition vector $y_t$ itself.

## A history between $p$ and $q$

In (3) one can move the whole joint history on $[0,t]$ past either projection, including a measurement at every designated time. Write
$$
  0=s_0<\cdots<s_m=t,\quad u_j=s_j-s_{j-1},\qquad
  W_i=B_{0,i_0} T_{u_1}B_{1,i_1}\cdots T_{u_m}B_{m,i_m},
$$
where $i$ is a multi-index. Assume the same compact enclosure and commutation margin $g$ throughout, and
$$
                   \sum_{j}u_j\log(t/u_j)=o(1).                 \tag{5}
$$
For example $t\log(1+m)=o(1)$ suffices with arbitrary individual gaps. For fixed $b>0$,
$$
 \sum_i\left\|T_b p W_i q\Omega
                    - T_{b-t} W_i p T_t q\Omega\right\|=o(t),   \tag{6}
$$
and one may replace the second term by $T_b p T_t q W_i\Omega$. Subtract the same comparison with $q,p$ exchanged. The resulting bound improves to
$$
 \sum_i\left\|T_b[p,W_i]\Omega
               -T_{b-t} W_i(1-T_t)p\Omega\right\|=O_{b,g}(t^2). \tag{7}
$$
This is prior to choosing functions of the later raw data. For instance the second vector in (6) predicted at a row is the conditional mean of the history indicator times the $y_t$ column at distance $b$, with the history starting at distance $b-t$. This follows by successive one-row prediction for the physical multipliers. The probability estimates after (2) apply to the differences in (6)–(7).

Here are the details of the uniformity. Use complex ordered times with $p$ at $0$, $q$ at $it$ and the measurements at $z+i s_j$ in order of their imaginary parts, starting with a heat from $-ib$ and ending on $\Omega$. The propagators are $U$ of the successive complex differences. At a tie of a measurement with $p$ or $q$ the two formulas agree by the real commutations. The same gluing applies to simultaneous ties at the two ends. Call this holomorphic vector $F^p_i(z)$. At $z=-it,0,it$ these are respectively the second vector of (6), its first vector and the alternative given after (6). In the part $r=\operatorname{Im}z<-t$ the formula is
$$
                 U(ib+z) W_i U(-z-it)y_t .
$$
The [whole-history incoming estimate (8)](../10-Time-faces/YM4_History_Compression.md#an-incoming-bound-for-an-entire-history) bounds the sum norm by $C_b\|y_t\|$ for $-b/2<r<-t$.

Let $E=\{-s_j,t-s_j:0\le j\le m\}$ and $d(r)=\operatorname{dist}(r,E)$. Throughout the same rectangle as in the proof of (3) an upper bound on the log of the sum norm is $C(1+d(r)^{-5})$, off the crossing heights. Split the labels into consecutive groups according to the positions of $p,q$. For each group there is heat of at least $\min(b/2,d(r))$ to its left, possibly with a unitary real translation. Sum the norms starting with the leftmost group using (8), then the next group with its own heat. There are at most three such factors.

The area argument for (3) still works. At level $L$ use a radius equal to a sufficiently large constant times the length of the $C' L^{-1/5}$ neighbourhood of $E$ on the real line. The fraction occupied by the exceptional horizontal strips is less than $1/5$. For $\delta=C'L^{-1/5}$ the sum of these radii at successive doubled levels is bounded by
$$
             C''\left(\delta+
               \sum_j u_j(1+\log_+(\delta/u_j))\right).
$$
Indeed the neighbourhood of radius $a$ has length $2a+2\sum_j\min(2a,u_j)$, by the ordered gaps in $E$. Sum at $a=2^{-k/5}\delta$. Choose $L$ large and then $t$ small, using (5) and $t\log_+(\delta/t)\to0$. The sum fits inside the spare distance. Thus the first two derivatives are bounded uniformly. The backward difference now starts at $-it$, where the lower bound on the available left heat is still $b/2$. As in (3) the derivative there is $O_{b,g}(\sqrt{\|y_t\|})$. Taylor's formula gives (6) and the other placement.

Finally use $(F^p_i-F^q_i)/t$ in the same area argument. In the lower part the last vector after subtraction is $(1-T_t)p\Omega/t$ and has a heat of width $-r-t$ on it. This costs at most $C/(-r-t)$. In the upper part $r>t$ use
$$
       T_b \,\frac{[p,T_t]}{t}\, U(z-it) W_i\Omega .
$$
Write the commutator as $(1-T_t)p-p(1-T_t)$, placing the free difference against $T_b$ or half of the heat of width $r-t$. The cost is at most $C(1/b+1/(r-t))$ before the incoming estimate with the other half. In the middle $-t<r<t$, the extra $\log(1/t)$ is absorbed in $C(1+d(r)^{-5})$. Thus the first derivative after division by $t$ is uniformly bounded on the smaller disc. Integrate from $-it$ to zero to obtain (7).

## The history error on the observed row itself

There is a way to retain the final raw row with no intervening heat. Use $X=X(\chi)$ as in (1) and the histories in (6). Fix $\gamma>6$, $\rho>\gamma$ and
$$
        0<\theta < (1-\gamma/\rho)/(1+1/\rho).
$$
Suppose $\sum_j u_j^\theta$ is sufficiently small depending on these parameters and the density. This accommodates every specified polynomial growth of the number of times, with suitable fixed $\rho,\theta$, regardless of the smallest gap. In fact $\sum_j u_j^\theta\le m^{1-\theta}t^\theta$. There is a single $X_{\rm end}$, independent of all the partitions, such that
$$
 \begin{split}
 \left\|\sum_i\left|j\big(X W_i-W_i X_{\rm end}\big)v\right|\right\|_2
            &\le C e^{-c t^{-\gamma}}\|v\|,\\
           \|X_{\rm end}-X-t[H,X]\|&\le C t^2 .                  \tag{8}
 \end{split}
$$
Hence for $|D_i|\le1$ arbitrary functions of the full raw starting row, the entire sum
$$
   \sum_i D_i\, j[X,W_i]v
       = t\,\mathbb E\!\left[D\, (j[H,X]v)(X_t)
                              \mid X_0\right]+O_{L^2}(t^2\|v\|) \tag{9}
$$
uses the table $D=D_i(X_0)$ on the event of outcome $i$ of the history. The errors apply also on applying the contraction of the full orthogonal prediction array to this row expression. The short gaps in (8) are physical and are fixed when taking the Wilson limits.

Here is a proof including the control as the number of gaps increases. Write $\alpha=1+1/\rho$. Start with $\chi_0=\chi$. At step $k$ put $u=u_k$ and use
$$
            \chi_k=\sum_{\ell=0}^{\lfloor u^{-\gamma}\rfloor}
                           (iu)^\ell\chi_{k-1}^{(\ell)}/\ell! .
$$
All supports are unchanged or smaller. The derivative bounds $A L^n n!^\alpha$ in first norm hold uniformly with $A,L$ at most twice their initial values. To see this let the current constants be $A,L$ and divide the new $n$th derivative bound by $A L^n n!^\alpha$. The result is bounded by
$$
    \sum_{\ell=0}^{\lfloor u^{-\gamma}\rfloor}
                   (Lu)^\ell(n+\ell)^{\alpha\ell}/\ell!
$$
with constant term one. For $\ell>n$ the terms sum to $O(u^{1-\gamma/\rho})$ by the factorial lower bound. For $1\le\ell\le n$ use
$$
       n^{\ell/\rho}\le e^{u^\theta n}
                       (C_\rho\ell/u^\theta)^{\ell/\rho}.
$$
The sum including one is at most
$\exp(u^\theta n+C u^{1-(\gamma+\theta)/\rho} n)$ by the exponential series. Hence the two constants each need only be enlarged by $\exp(C u^\theta)$, with $C$ uniform while $L$ is at most twice the initial constant. This proves the bound by induction for the stated budget. At any fixed derivative order the nonconstant terms cost $O(u)$ and the terms starting at degree two cost $O(u^2)$, by retaining these powers before using the geometric bound. Thus $X_{\rm end}=X(\chi_m)$ has the asserted first order expansion by summation.

For the $k$th gap, let $Y_l$ denote the remaining history from $s_k$ through $t$ including its first measurement. The proof of (1) without the last commutation gives
$$
 \sum_l\|\big(X(\chi_{k-1})T_u-T_u X(\chi_k)\big)Y_l v\|
                         \le C e^{-c u^{-\gamma}}\|v\| .          \tag{10}
$$
Indeed replace $B_i v$ in the contour by $Y_l v$ and use the whole-history bound (8) of the incoming estimate. Truncate at $\lfloor y^{-\gamma}\rfloor$ throughout the proof. At order $n\le 2y^{-\gamma}$ the geometric factor $C y n^{1/\rho}$ is uniformly small. The continuous errors and the sum of the jumps are therefore absorbed as before. This version needs no commutation with the remaining history.

Move each $X(\chi_{k-1})$ across the preceding measurement by the two central commutations. In the telescoping difference the error of (10) is preceded by the earlier history $Z_a$ ending at that measurement. For every family of physical vectors $w_l$,
$$
 \left\|\sum_{a,l}|j Z_a w_l|\right\|_2
                   \le \left\|\sum_l |j w_l|\right\|_2 .
$$
Indeed condition on the initial row, dominate by the conditional mean of the absolute terminal functions times the history indicators and sum the partition. This uses the positive Wilson probability and the sharp multipliers. Estimate (10) bounds the last norm for the error terms. Summing over $k$ uses $\sum_k e^{-c u_k^{-\gamma}}\le C t e^{-c' t^{-\gamma}}$. At the final measurement use commutation once more. This proves (8) and the same contraction proves (9).

## The error in terms of one terminal prediction

There is a scalar estimate with $p$ unsmoothed which uses the norm of a single prediction after combining the outcomes. Take a finite history as in (6) and arbitrary initial row functions $D_i$ with $\sup_i\|D_i\|_2\le1$. They may also use arbitrary earlier observations, by first conditioning on the initial row with the common remote end retained before removal. Put
$$
 K_D=\sum_i W_i^*T_b j^*D_i,\qquad
 J_D=\sum_i\langle j^*D_i,T_b [p,W_i]\Omega\rangle .
$$
The history begins at $b$ and ends at $b+t$. With $D$ equal to $D_i$ on event $i$, $K_D$ is the physical projection of $\mathbb E[D\mid X_{b+t}]$, recentered. Indeed pair with an arbitrary physical terminal vector and condition successively at the measurement times. This statement uses the ordinary probability norm for the initial data, with the Wilson limits first for a finite partition.

* At $b\ge0$, $K_D=0$ implies $J_D=0$ **exactly**, at any positive duration and any positive spacings. In fact $\sum_i W_i^*p T_b j^*D_i=0$.
* At fixed $b>0$, under (5) as $t\downarrow0$, one has for $0<m=\|K_D\|\le1$
$$
       |J_D|\le C_{b,g}\, t(1+|\log m|) m^{1-C_{b,g}t}.          \tag{11}
$$
In particular $J_D=o(t)$ for prediction norms tending to zero at any rate. Even weak convergence of $K_D$ to zero suffices.

To see this, move $p$ through the history, starting at its last time. Above the real axis the scalar function is
$$
             G(z)=\langle K_D,U(z)p\Omega\rangle .
$$
Continue to $z=-it$ by inserting $p$ at position $i t+z$ measured from the start of the history. Its value there is $\sum_i\langle j^*D_i,T_b p W_i\Omega\rangle$, so $J_D=G(-it)-G(0)$. If $K_D=0$ uniqueness suffices, even at the boundary $b=0$. For the vector conclusion replace $\Omega$ by a bounded-energy $v$ and $U(z)p\Omega$ by $U(z)p U(-z)v$. After the crossing the same terminal vector $v$ stays on the right. Use density and take adjoints in the finite sum. This is a statement about zero terminal prediction for tables of the specified form. Subtraction of a general raw terminal mean need not preserve that form.

For fixed positive $b$ the functions are uniformly bounded on a common disc by the area argument of (6). The crossing heights are $s_j-t$. In the upper region use the incoming bound with heat $b$. Below $-t$ there is heat $-\operatorname{Im}z-t$ on the left of the full history and in the middle there is a heat before each of the two groups. The same argument works for a different initial $D_i$ at each outcome since each has second norm at most one.

On the real diameter the bound is $m$, also valid above it. In a smaller concentric disc the bound in the lower half is $M^{C|\operatorname{Im}z|} m^{1-C|\operatorname{Im}z|}$ for $M\ge1$ the common disc bound. Use harmonic measure of the semicircle, at most $C|\operatorname{Im}z|$ away from the corners by odd reflection across the diameter. Apply Cauchy's first derivative bound on circles of radius $c/(1+|\log m|)$ along the segment to $-it$ and integrate. This proves (11). For the weak assertion use uniform convergence of $G$ on compact subsets of the upper half disc by weak convergence and norm continuity of the heat orbit. Local boundedness and analytic uniqueness give convergence of the derivatives on a smaller disc.

For the orthogonal arrays, $D_i$ may in particular be the sum of the successive conditional differences of arbitrary coefficients, one at each position, provided the sum of their squared norms is at most one separately for each history outcome. Conditional differences are self-adjoint and orthogonal. The bound therefore applies to pairing the whole array of the commutators against those coefficients. One first uses the near reflection row version of the ordering, with time reversed if necessary. The earlier coefficients need not be functions of physical measurements.

## Cancellation of the part odd under reversal

For the histories of (5), with the same outcome names on the reversed record, put $L_i=W_i-W_i^*$. For fixed $b,c>0$ and fixed physical $v$,
$$
              \sum_i\|T_b[p,L_i]T_c v\|=o(t).                   \tag{12}
$$
Both $p$ and $q$ can be left unsmoothed. In ordinary selected probabilities, with $f=j p\Omega$ and $\mathcal D_t$ the measurement record, this gives
$$
 \boxed{\displaystyle
 \frac1t\left\|\mathbb E\!\left[
     \operatorname{Re} f(X_0)-\operatorname{Re} f(X_t)
                               \mid\mathcal D_t\right]\right\|_1
                         \longrightarrow 0.}                    \tag{13}
$$
No heat gap is needed in (13). In (12) one may follow $T_b$ by the whole conditional difference array as in (2), and pair with different coefficients of array norm at most one for **each** outcome. The conclusion does not presuppose that $f$ is a multiplier or has any energy moment.

### A variation estimate from the Wilson sums

For every fixed $w$,
$$
                   \sum_i\|T_b L_i w\|\longrightarrow0.           \tag{14}
$$
First, for a fixed $a$ the sum of the absolute scalar pairings against $a$ is at most
$$
 \mathbb E\left|
      \overline{(jT_b a)(X_0)}(jw)(X_t)
       -\overline{(jT_b a)(X_t)}(jw)(X_0)\right|=o(1).
$$
This uses time reversal with the same event and ordinary second-norm continuity of the two physical columns. It works for real indicators of arbitrary joint events. The point is to promote this to a sum of norms.

Fix a small compatible $d>0$ and first take $w=T_d u$. For a record event $E$ anywhere in $[0,d]$, with its unused times filled by heat, let
$$
                        \nu_u(E)=T_b W_E^{[0,d]}u .
$$
The vector measure on the measured histories in this fixed interval has finite total variation at most $e^{C b^{-5}}\|u\|$ by the [whole-interval estimate (8)](../10-Time-faces/YM4_History_Compression.md#an-incoming-bound-for-an-entire-history). Indeed the estimate holds for every finite partition in any finite collection of the measurements. For a countable sequence of histories and their reflections take the generated sigma field. Approximation by finite cylinders gives countable additivity in norm by the conditional probability formula with fixed terminal vector $u$, and gives the same variation bound. This vector measure has a Hilbert-valued integrable density in the record probability. For example take scalar densities on an orthonormal basis of the separable closed range span. The integral of the Euclidean norm of every initial segment is bounded by the variation. Monotone convergence gives the asserted density. Consequently the variation after projection off a sufficiently large fixed finite-dimensional space is arbitrarily small, uniformly over the partitions.

For $t<d$, the vector for event $i$ is $T_b W_i T_{d-t}u$. The summed error in replacing $T_{d-t}u$ by $w$ is $o(1)$ by the incoming estimate and strong continuity. The same argument works for $W_i^*$, using the reflected events on $[0,t]$. Apply the scalar estimate on the fixed finite-dimensional space and then remove the variation tail. The range of $T_d$ is dense and the incoming estimate is uniform, proving (14). No time mesh restriction is used in (14).

### From the variation estimate to order $o(t)$

In the proof of (11) take the difference of the two history orientations and the terminal vector $T_c v$. On the upper part of the common disc the functions are
$$
 G_i(z)= T_b L_i U(z)p U(-z) T_c v .
$$
Use a disc of radius less than $c/2$. The continuations through the histories have locally uniformly bounded sum norm by the same proof, now retaining $U(-z)T_c v$ at the right end. The reversed histories have exactly the reversed gaps, so (5) applies to both. By (14) the sum norm tends to zero at each fixed point in the upper part. Thus the sum norm of the first derivatives tends uniformly to zero on a smaller disc. Otherwise choose unit dual vectors for the sum norms at offending points. The resulting scalar holomorphic functions are locally uniformly bounded and tend to zero in the upper part, contradicting analytic uniqueness and Cauchy's estimate. Integrate to $-it$ to obtain (12).

Taking $v=\Omega$ and pairing with $\Omega$ removes both external heats. Now $\omega([p,L_i])=2\operatorname{Re}\omega([p,W_i])$. The two terms of the latter commutator pair by the ordinary row identity against the indicator of event $i$, with endpoint values $\bar f(X_0),f(X_t)$. This proves (13). One can pass to the whole record at the prescribed times by choosing finite partitions approaching the first norm separately for each $t$.

## A relative bound for the measured real increment

There is an extra square root of the time ratio for the real increment in the [history estimate (19)](../08-Currents-and-forces/YM4_Local_Current.md#prediction-of-the-original-unsmoothed-row-column). Use its measurement and commutation hypotheses and its [time schedule (30)](../08-Currents-and-forces/YM4_Local_Current.md#a-bound-using-the-entropy-of-the-time-intervals). Thus at $t\le1$ assume
$$
       \sum_j u_j\log(3t/u_j)\le c g,\qquad
                         (1+t^{-6})e^{-c_1g/t}\le1 ,
$$
with sufficiently small constants. Write $a=(p-\omega(p))\Omega$,
$q_g(a)=\langle a,gH(1+g^2H^2)^{-1}a\rangle$ and
$d_t=\langle a,(1-T_t)a\rangle$. For any bounded real table $D$ of the measurements,
$$
 \begin{split}
  |\mathbb E[D\,\operatorname{Re}(f(X_0)-f(X_t))]|
    &\le C(t/g)^{3/2}\sqrt{q_g(a)}\,
                 \|D\|_2^{1-\theta}\|D\|_\infty^\theta\\
    &\le C'(t/g)\sqrt{d_t}\,
                 \|D\|_2^{1-\theta}\|D\|_\infty^\theta ,
       \qquad 0<\theta\le C e^{-c_2 g/t}.                        \tag{15}
 \end{split}
$$
In particular for some $1<r<2$, $2-r\le C e^{-c_3 g/t}$,
$$
   \|\mathbb E[\operatorname{Re}(f(X_0)-f(X_t))\mid\mathcal D_t]\|_r
                     \le C(t/g)^{3/2}\sqrt{q_g(a)} .              \tag{16}
$$
The same conclusions use any bounded Hermitian insertion with the commutations. If its time-even part is taken first, one can use the norms of just that part. No finite-energy hypothesis occurs.

Pass to the odd part of $D$ under reversal about $t/2$. On adjoining the reflected schedule each new gap is bounded by the old gap with the same right end in one of the two schedules. The entropy sum therefore at most doubles. Write $W$ for the operator of the odd table. Its adjoint is $-W$. For every physical $v$ the row identity gives
$$
  |\langle v,W\Omega\rangle|
     =\tfrac12|\mathbb E[D\,\overline{(jv)(X_0)-(jv)(X_t)}]|
     \le 2^{-1/2}\|D\|_2\|(1-T_t)^{1/2}v\| .                    \tag{17}
$$
Thus $W\Omega=(1-T_t)^{1/2}u$ for $\|u\|\le\|D\|_2/\sqrt2$ by continuous extension on the range. This is a gain on a nonlinear history, even though the individual scalar labels need not have finite energy.

Use $F(z)=\langle a,U(z)W\Omega\rangle$ for $\operatorname{Im}z\ge0$ and its reversed continuation below $-it$. For distance $t\le s\le g$ beyond either edge, (17) yields
$$
        |F'(z)|\le C\|D\|_2\,\frac{\sqrt t}{g^{3/2}}\,
                              (g/s)^2\sqrt{q_g(a)} .
$$
Indeed bound $\sqrt{1-e^{-tE}}$ by $\sqrt{tE}$ and use
$s^2 E\sqrt{1+g^2 E^2}\,e^{-sE}/g\le C$.
For $-2t\le\operatorname{Im}z\le t$, $|\operatorname{Re}z|\le c' g$ the [rectangle bound (18)](../08-Currents-and-forces/YM4_Local_Current.md#arbitrary-functions-of-the-observed-labels), with the single weight after (11) and the indicated schedule extension, gives the same bound with $s=t$ and $\|D\|_2$ replaced by $\|D\|_2^{1-\theta}\|D\|_\infty^\theta$. On a circle of radius $l=c''g$ about zero multiply the derivative by $(1-z^2/l^2)^2$. Its modulus on the circle supplies $4(\operatorname{Im}z/l)^2$, cancelling the loss on both parts. The maximum principle now gives the estimate without $(g/s)^2$ on the segment $[0,-it]$. Since $F(-it)=-\overline{F(0)}$, integration proves the first bound in (15). The second uses $q_g(a)\le C(g/t)d_t$ by spectral comparison. The level decomposition following (20) in the history estimate gives (16), since only the scalar prefactor in the table inequality has changed.

In particular, for an interior and exterior joint sharp row function $B$ with real values and the stated margin take $D=B(X_0)-B(X_t)$. Then, in the [orthogonal sum (13)](YM4_Projection_Heat.md#conditioning-first-on-the-two-rows-of-reflection) initialised at $\Gamma_1$,
$$
    \left|\lim\operatorname{Re}
          \sum_e\mathbb E[\overline{\Delta_e f}\,\Delta_e B]\right|
     \le C(t/g)\sqrt{d_t}\,d_t(B)^{(1-\theta)/2}\|B\|_\infty^\theta ,
              \qquad d_t(B)=\langle B\Omega,(1-T_t)B\Omega\rangle .
$$
The sum includes the ordering average. This follows by the endpoint identities and polarisation for each fixed measurement, then the bound (15) on their limiting pairing. The conclusion about nonlinear histories is (15) itself. No extension of the measurement sigma field to all raw interior links is used.

## Including every microscopic time of a compact exterior packet

Place the [exterior groups of the displacement argument](../10-Time-faces/YM4_Exterior_Histories.md#joint-readings-with-interior-measurements) with fixed strictly separating spatial cuts and put the sharp interior measurements strictly on the inner sides of the cuts. Use the hypotheses there on the extended operator and the inner multipliers. In addition to the inner schedule satisfying (5), observe **all** the original links of the exterior groups between $0$ and $t$, including temporal links. Take the ordered limits as in that argument. For some constants depending on the fixed geometry, on this joint field
$$
 \left\|\mathbb E[\operatorname{Re}(f(X_0)-f(X_t))
                     \mid\mathcal D_t]\right\|_{r(t)}
       \le C t^{3/2},\qquad 2-C e^{-c/t}\le r(t)<2 .             \tag{18}
$$
This uses $p$ itself. A loss proportional to $t$ in moving the exterior packet would be too large here. The following argument makes the displacement in a holomorphic identity before estimating any differences.

Start with the finite label tables, real and odd as in (17), of bound $K$. Denote by $D_u$ the table with the entire exterior record displaced by $u$ in Euclidean time and the interior fixed. For small real $x$ set $a_x=U(x)a$. The functions
$$
 F(x,u)=\mathbb E[\overline{(ja_x)(X_0)}D_u]\quad(u\ge0),\qquad
 G(x,u)=\mathbb E[D_u(ja_x)(X_t)]\quad(u\le0)
$$
continue in $u$ to a fixed complex disc with bound $C K$, by [the spatial displacement proof](../10-Time-faces/YM4_Exterior_Histories.md#displacing-the-exterior-history). That proof applies to each $x$ uniformly in a smaller real interval. In particular this use of spatial transfer is before smearing in $x$.

Choose a small fixed $l>0$ with $[0,4l]$ strictly in this disc, and let $t<l/4$. For $2l<u<3l$ continue $F$ also in $x$ by placing the lifted centred $p$ at complex position $z$ in the interior history. The order with the insertion before the first measurement gives $F(x,u)$. The order with the insertion immediately after the last gives $G(x,u)$ at $z=x+it$, by the two-cut identification there with displacement $u$ in place of $2t$. Indeed the exterior indicators at their original positions enter at the right through heat $u-t$ on the compact-reading space. The [time covariance of the lift](../10-Time-faces/YM4_Exterior_Histories.md#time-covariance-on-the-additional-columns) and the interior commutations give gluing as the insertion crosses the inner levels.

The continuation in $z$ has bound $C K$ on a fixed smaller disc independent of the label counts and the schedule. Reserve $l/2$ of heat on each joint exterior indicator and sum its norm by the [spacetime packet estimate (8)](../10-Time-faces/YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets). The rest of the width allows the insertion to go at least $l/2$ past the last inner level. For the interior levels on the left of the insertion use the incoming estimate on adjoints, with heat toward the insertion. On the right use it on the remaining group with heat toward the insertion. The log growth is thus at most $C(1+d^{-5})$ for distance $d$ to the nearest inner level in the imaginary coordinate after division by $K$. Use the area argument of (6) with one copy of the crossing heights. This establishes the uniform bound.

Now restore $u=0$ by the [continuation in two variables](../10-Time-faces/YM4_Exterior_Histories.md#including-edges-and-corners). Specifically take Chebyshev coefficients in real $x$ on a smaller interval. They are holomorphic and bounded by $C K$ in $u$, and are bounded by $C K e^{-c n}$ at degree $n$ on a closed subinterval of $(2l,3l)$. The two-constants bound in the slit disc keeps an exponential in degree on a smaller neighbourhood of $[0,2l]$, extending a little into the original subinterval. Summation gives continuation in $x$ there to a uniform smaller disc. By uniqueness in $u$ the identity $F(x+it,u)=G(x,u)$ holds also at zero displacement. At this step pass to sufficiently small $t$ so the segment stays inside the final disc. The temporal placement of the unsmoothed insertion is now holomorphic on that disc with bound $C K$.

On the lower side of $0$ and above $it$ the two orders at $u=0$ are ordinary endpoint pairings. The spectral derivative bound of (17) uses only time reversal and the true second norm of the table. In these pairings take the Riesz representative on the physical space of the initial row pairing with $D_0$. The antisymmetric estimate (17) holds for it verbatim. Thus for vertical distance $s\ge t$ past either end the derivative bound is $C\sqrt{t}\,s^{-2}\|D_0\|_2$ in the fixed disc. On the rectangle from $-it$ to $2it$ and of fixed real width strictly inside the disc, the vertical edges have derivative bound $C K$ by Cauchy. On the two horizontal edges the bound just proved applies with $s=t$. Harmonic measure of the vertical edges on the middle half in real width is at most $C e^{-c/t}$. Interpolate the bounds for the derivative, then multiply by the same squared polynomial on a circle as in (15). The first derivative on $[0,it]$ is at most $C\sqrt t\,\|D_0\|_2^{1-\theta}K^\theta$ with $\theta\le C e^{-c/t}$. Integration and the level decomposition prove (18).

Pass to cutoff-dependent exterior tables and limiting inner outcomes by the [rectangular approximations on the original joint law](../10-Time-faces/YM4_Exterior_Histories.md#small-second-norm) at each fixed time list. Both endpoint pairings and the upper bound on the table norm can be retained to arbitrary accuracy there. This approximation is needed only at displacement zero after the analytic comparison.

## Second norm for one full exterior

For the [single spatial plane and all its opposite-side histories](../08-Currents-and-forces/YM4_Local_Current.md#exact-second-moment-across-one-spatial-plane), the real increment satisfies (16) in **second norm** with the same dependence on $t,g,q_g$, for $0<t\le g$. This allows all microscopic times. Use the insertion and its $g$ real-time margin in the opposite wedge as in (21)–(23) there.

Indeed take a real bounded odd reading $D$ of the full observer on $[0,t]$. In the ordinary selected probability any $n$ successive translates at spacing $t$ have squared norm of their sum at most $n\|D\|_2^2$. For each distinct pair use reflection at the midpoint of the two interval centres. One reading becomes minus the other, so the scalar product is nonpositive by reflection positivity. Use the selector pair centred there before removing the bounded displacement, at fixed $n$. Compatible lengths and then closure suffice. In the spatial reflection space the map $D\mapsto[D]_x$ is contractive and intertwines these shifts with $e^{itP}$. Hence
$$
               \|\mathbf1_{[-\lambda,\lambda]}(P)[D]_x\|
                            \le C\sqrt{t\lambda}\,\|D\|_2 .
$$
For $t\lambda$ small take $n$ of order $(t\lambda)^{-1}$ with $nt\lambda\le1$. The spectral sum of the shifts has modulus at least $n/2$ in this band. Otherwise use contraction.

Pair $[D]_x$ against $(1-e^{itP})\xi$ with the sign of the shift fixed according to the chosen reflection, as in (23) there. Below $1/g$ the first derivative estimate (22) gives $C(t/g)\sqrt{q_g(a)}$ on the latter vector. The last displayed estimate supplies the additional $\sqrt{t/g}$ on the other vector. On $\lambda<|P|\le2\lambda$ with $\lambda=2^k/g$, $k\ge0$, use the second derivative to bound the former cost by $Ct(\lambda g^2)^{-1}\sqrt{q_g(a)}$. After multiplication the geometric factor is $2^{-k/2}$. Sum and use reversal to pass from odd readings to the entire real projection. This proof uses no bound on a likelihood ratio or on the time variation of the measured paths.

## Combining the outcomes in the full first-order response

Fix a compact spatial enclosure $K$, a cutoff-independent clearance $g>0$ and $b>0$. Write $N=M_R\vee M_R'$. Let $\mathscr L$ consist of events on the entire selected row with the following three properties.

1. They are observable in every spacetime neighbourhood of $K\times\{0\}$, in the completed ordinary probability sense.
2. Multiplication by their indicators reduces $j\mathcal H$.
3. The resulting physical projections belong to $N$ under every real time translation of size less than $g$.

This is a sigma field by bounded monotone limits. Use it for the joint measurements on the two sides with the specified common margins. It contains every one of those measurements at time zero. It has no requirement that all the microscopic variables in $K$ be physical. In the next result one can include measurements from $\mathscr L$ itself.

With the intervals of (5) let $I$ be the outcome record measured from time zero, let $W_i$ be its operators, and put $\pi_i=\mathbb P(I=i\mid\mathscr L)$. Denote the physical multiplier of $\pi_i$ by $M_{\pi_i}$. Then for each fixed $c>0$ and fixed physical $v$,
$$
 \boxed{\displaystyle
  \sum_i\big\|T_b\big([p,W_i]-M_{\pi_i}[p,T_t]\big)T_c v\big\|
                                      =o(t).}                    \tag{19}
$$
In particular there is an integrable physical Hilbert-valued function $C_b$ on $\mathscr L$, independent of the history and its schedule, for which
$$
      \sum_i\left\|
          \frac{T_b[p,W_i]\Omega}{t}
                        - \int_{\{I=i\}} C_b\,d\mathbb P
            \right\|\longrightarrow0.                            \tag{20}
$$
Thus the limit includes the even part of the history. The conclusions hold after the entire orthogonal array of conditional gains is applied, with the same summation over outcomes. The operator on the right of (19) is an outcome weight times the commutator with the unrestricted heat.

### The observations that persist under shrinking the interval

The incoming estimate used in (6) and (14) remains valid with measurements from $\mathscr L$. To check this for finite partitions and strictly positive gaps, approximate each partition in probability by partitions from compact spacetime neighbourhoods, with widths decreasing to zero. Keep fixed heat on the outside of the entire interval for the sandwich estimate (27) of the local-current calculation. The matrix elements converge to the ones for the row multipliers by the Markov identity and bounded approximation of the two external row functions. A fixed enlargement of the spatial box and a reduction of the outside heat by a factor two suffice throughout. The bound on the sum of the sandwich norms passes by lower semicontinuity for each finite partition. Apply the argument of (8) of the history compression calculation using the combined reflected history. A common terminal measurement at the reflection face is combined on the single row. This gives the incoming estimate for the limiting operators, uniformly over partitions.

Consider any sequence of records with $t_n\downarrow0$ obeying (5). Pass to a subsequence for which
$\sum_n\sum_j u_{nj}\log(1/u_{nj})<\infty$. This is possible since the inner sum is the quantity in (5) plus $t_n\log(1/t_n)$. Set
$$
             \mathscr F_n=\mathscr L\vee \sigma(I_l:l\ge n).
$$
Then
$$
                         \bigcap_n\mathscr F_n=\mathscr L .         \tag{21}
$$
Indeed any finite union of schedules from the tail again obeys (5) uniformly as $n$ increases. Each new interval is bounded in length by an original interval with the same right endpoint, which can be charged just once. Use monotonicity of $u\log(1/u)$ at small lengths. Include the schedule reaching $t_n$ even for a table ignoring its labels.

For an event in the intersection choose approximating finite tables of norm at most one in the successive tails. They converge in probability and are supported in shrinking time intervals. Every measured variable is temporally continuous in second norm by the row isometry, and the same holds for the limit by ordinary probability approximation. The [continuous-germ argument](../10-Time-faces/YM4_Row_Histories.md#measurement-of-a-germ) therefore identifies the event with a row variable, whose multiplication reduces the physical space. The table operators and their adjoints converge strongly to the multiplier. The probability supports supply property 1.

For property 3 fix $|r|<g$ and any central projection $p'$. Apply the continuation in (11) with $\alpha_{-r}(p')$ and the remaining positive margin. Take a terminal vector $T_c v$ and work on the smaller disc as in (12). The derivative is bounded uniformly after summing with the table coefficients. In particular the commutator of the table operator with $\alpha_{-r}(p')$, between the two heats $T_b,T_c$, is $O(t_n)$ in every fixed matrix element. Strong convergence, injectivity of the heat and density of its range give commutation of the limit. Since $N'=Z(M_R)$, this proves property 3 for the translated multiplier. No intersection of noncommuting spatial lifts is taken.

### Variation and passage through the central insertion

For every fixed $w$,
$$
        \sum_i\|T_b(W_i-M_{\pi_i} T_t)w\|\longrightarrow0 .       \tag{22}
$$
First use $w=T_d u$ with $d>t_1$ fixed. Take the vector measure $\nu_u$ of (14), now on $\mathscr F_1$, with Bochner density $k$. To verify the same density argument, allow all finite partitions in $\mathscr L$ at time zero and all finite sublists in the given sequence. These generate the field and the uniform incoming estimate applies before refinement. For the density one can use separability of the physical Hilbert space. On $\{I_n=i\}$ the integral of $k$ equals $T_b W_i T_{d-t_n}u$. The integral of $\pi_i k$ is $T_b M_{\pi_i} T_d u$. The sum of the differences in norm is bounded by
$$
          \|\mathbb E[k\mid\mathscr F_n]-
                        \mathbb E[k\mid\mathscr L]\|_{L^1(\mathcal H)}
                                      \longrightarrow0 .
$$
This is reverse martingale convergence and (21), or scalar convergence followed by approximation by simple vector functions. In these two vectors replace $T_{d-t_n}u$ by $w$ and $T_d u$ by $T_{t_n}w$ respectively, at vanishing total cost by the incoming estimates. For the latter estimate one can use positive simple partitions approximating the probabilities $\pi_i$ simultaneously, preserving their sum one. Extend by density. Since this works on a subsequence of every putative failure sequence, it proves (22) without extraction.

Use the analytic proof of (12) on $W_i-M_{\pi_i}T_t$. The second family is a measurement at zero only, with probabilities obtained by classical randomisation in $\mathscr L$. Common simple probability approximations suffice in the analytic estimates by summing over the original labels first. On the upper side the sum of norms tends to zero by (22) on the fixed vector $U(z)pU(-z)T_c v$ at each $z$ there. Apply analytic uniqueness to the derivatives and integrate over $[0,-it]$ as before. Commutation at zero now gives (19).

Finally on $\mathscr L$ consider the vector measures
$$
             E\longmapsto T_b M_{1_E}(1-T_t)p\Omega/t .
$$
They converge in total variation. In fact for any finite partition $E_i$ the vectors $T_b M_{1_{E_i}} U(z)p\Omega$ have common analytic continuation below the diameter to
$U(ib+z)pU(-z)M_{1_{E_i}}\Omega$. Their sum norm and its first two derivatives on a smaller disc are bounded uniformly by the area argument with just the one crossing height $0$. Taylor expansion from zero to $it$ therefore bounds the variation distance of the displayed measures at $t,s$ by $C_{b,g}(t+s)$. Each is countably additive, absolutely continuous and of finite variation. Take $C_b$ to be the density of the limit. Integrating against all $\pi_i$ costs no more than the variation. Apply (19) to the vacuum, using $[p,T_t]\Omega=(1-T_t)p\Omega$, to get (20).

The total of this density is exactly
$$
                      \int C_b\,d\mathbb P = H T_b p\Omega .       \tag{23}
$$
Consequently the passage to the single row eliminates the additional history dependence in the first-order term. It does not prove that the total is zero.
