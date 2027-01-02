# Euclidean frequency and a joint observation on both sides

Use the ordered selected Wilson correlations of [the Euclidean prescription](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). Take one Hermitian $A$ satisfying both conditions at $(R,d)$ and put $a=(A-\omega(A))1$. For $0<g<R-d$ take any bounded Hermitian $B$ in the join
$$
        M_{R-d-g}\ \vee\ M_{R+d+g}' .
$$
Write $b=(B-\omega(B))1$. In particular $B$ may couple the two sides with arbitrary coefficients. Neither kernel has to have finite energy.

Define the following real bilinear form of positive Euclidean time correlations, for $u>0$:
$$
  C_u(a,b)=\lim_{\epsilon\downarrow0}
       \int_0^\infty e^{-\epsilon t}\cos(ut)\,\operatorname{Re}K_t(a,b)\,dt .
$$
Then
$$
     |C_u(a,b)|\le
       \frac{\sqrt{C_u(a,a)C_u(b,b)}}{\cosh(ug)} .                 \tag{1}
$$
The estimate also holds for a translated $B$ with the corresponding clearance from the prescribed sphere. It requires no expansion of $B$ into separate observations. The normalisation on both sides uses the very same frequency.

## Exact cancellation

At fixed $\epsilon$ approximate both columns by positive-time lists in reflection norm. The error in the damped integral is bounded by the ordinary bilinear approximation error divided by $\epsilon$. Thus the [divided list limits](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129) and the [selection limits](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625) suffice. In the completion the multiplier is $(H+\epsilon)/((H+\epsilon)^2+u^2)$, bounded by $1/(2u)$. Consequently $C_u(a,b)=\operatorname{Re}\langle a,L_u b\rangle$ with $L_u=H/(H^2+u^2)$.

Use real time $U(t)=e^{itH}$ only to apply the two kernel identities. The inner condition gives commutation with the interior part of $B(t)$ for $|t|<g$. For the other part translate the outer assignment of $A$ by $-t$ into $M_{R+d+g}$. This gives commutation with the entire join. Thus
$$
 D(t)=\operatorname{Im}\langle a,U(t)b\rangle=0\quad (|t|<g).
$$
The continuous scalar $f(t)=\operatorname{Re}\langle a,L_u U(t)b\rangle$ satisfies
$$
                (u^2-\partial_t^2) f=D'
$$
distributionally. This follows by spectral integration against a smooth compactly supported test function. There is no differentiation of a sharp Wilson insertion. The even part on the interval is therefore $f(0)\cosh(ut)$. Each of $|f(t)|$ and $|f(-t)|$ is at most $\sqrt{C_u(a,a)C_u(b,b)}$ by positivity and translation invariance. Take $t\uparrow g$ to obtain (1).

The odd part gives another estimate, for the **sine** transform of the imaginary pairing:
$$
     \left|\operatorname{Im}
          \left\langle a,\frac{u}{H^2+u^2}b\right\rangle\right|
       \le \frac{\sqrt{C_u(a,a)C_u(b,b)}}{\sinh(ug)} .            \tag{1a}
$$
Indeed $H L_u$ is bounded. Differentiation gives $f'(0)=-\operatorname{Im}\langle a,H^2(H^2+u^2)^{-1}b\rangle$. Since $D(0)=0$ this is $u$ times the expression inside the absolute value. The odd part of $f$ equals $f'(0)\sinh(ut)/u$ up to the clearance.

## The two heat times in the signed comparison

Let
$$
    B_a(l)=K_l(a,a)-K_{2l}(a,a),\qquad
    M_a=\sup_{j\in\mathbb Z} B_a(2^j R),
    \qquad \delta_g(a)=K_0(a,a)-K_g(a,a).
$$
Define the same quantities for $b$. With a numerical constant, for $0<l\le g$ one has
$$
 \left|\operatorname{Re}\big(K_l(a,b)-K_{2l}(a,b)\big)\right|
 \le C(l/g)^2
   \sqrt{\min(M_a,\delta_g(a))\,\min(M_b,\delta_g(b))}.           \tag{2}
$$
For the $M_a$ estimate, $u C_u(a,a)\le C M_a$. In fact the mass of the spectral measure of $a$ on each interval $[E,2E)$, $E>0$, is at most $C M_a$, by choosing $1/2<l E\le1$ on the dyadic grid. Sum over dyadic intervals about $u$ with the weight $\min(E/u,u/E)$. Also $u C_u(a,a)\le C\max(1,(gu)^{-1})\delta_g(a)$ by direct comparison of the two multipliers.

Cosine inversion gives
$$
     \operatorname{Re}\big(K_l(a,b)-K_{2l}(a,b)\big)
      =\frac2\pi\int_0^\infty
             (\cos(lu)-\cos(2lu))\, C_u(a,b)\,du .
$$
The integral is absolutely convergent even before using (1), by Cauchy–Schwarz and $\int_0^\infty E/(E^2+u^2)\,du=\pi/2$ for $E>0$. A zero mode cancels in the difference. Apply (1), the preceding two bounds and $|\cos(lu)-\cos(2lu)|\le 3l^2u^2/2$. The integral left after setting $y=ug$ costs a constant times $(l/g)^2\int_0^\infty (1+y)/\cosh y\,dy$. This proves (2).

The same argument gives the bound with $C_m(l/g)^{2m}$ for the combination with multiplier $e^{-lH}(1-e^{-lH})^{2m}$, $m\ge1$. The cosine weight is $\operatorname{Re}(e^{ilu}(1-e^{ilu})^{2m})$, of modulus at most $(lu)^{2m}$.

The translated copy of $A$ at distance $l$ in [(S₀)](YM4_Spherical_Means.md#two-fixed-proportions-at-each-scale) does not in general have the commutation interval used in (1). In particular the two spherical regions intersect for $0<l<2R$. Equation (2) controls joint observations that stay off the first sphere. It does not put a bound of that kind on the entire translated copy.

## All Euclidean times in one projection

Use the [periodic predictors (26)–(27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell) with the same near and remote faces for each finite collection of times. Write $V_t(a)$ for the row value in their limiting probability space. For the joint bulk with clearance $g$ from (1), let $\Pi_g$ project in the real Hilbert space onto the closed real span of **all** $V_t(b)$, with an arbitrary centred Hermitian joint bulk column $b$ at each Euclidean time $t$. One may use the entire time line by consistency of the Gram matrices. No bound on the number of times or on the separate coefficients is needed.

For $q_g(a)=g^{-1}C_{1/g}(a,a)$ the estimate is
$$
 \|\Pi_g(V_{t+h}(a)-V_t(a))\|^2
 \ \le\ \frac4\pi\int_0^\infty
       \frac{1-\cos(hu)}{\cosh^2(gu)} C_u(a,a)\,du
 \ \le\ C(h/g)^2 q_g(a).                                       \tag{2a}
$$
Take $h=b_0/n$, and put these successive differences in a single vector for $0\le k<n$ at $t=kh$. The squared norm of its projection on $\bigoplus_{k<n}\operatorname{ran}\Pi_g$ is at most $C b_0 h\,q_g(a)/g^2$. This tends to zero even if $a$ has infinite first energy moment. The same estimate applies to joint linear predictions mixing all the times and coordinates.

For the proof use cosine inversion of (27). For $Y=\sum_j V_{s_j}(b_j)$ put $b_c(u)=\sum_j\cos(us_j)b_j$ and $b_s(u)=\sum_j\sin(us_j)b_j$. Then
$$
   \|Y\|^2=\frac2\pi\int_0^\infty
                \{C_u(b_c,b_c)+C_u(b_s,b_s)\}\,du .
$$
All columns are centred, and the integral is justified by the positive diagonal formula and polarisation. Both $b_c(u)$ and $b_s(u)$ are Hermitian bulk columns at the same clearance. For the mixed pairing with the difference in (2a) the two scalar coefficients multiplying $a$ are respectively the cosine and sine differences at $t+h,t$. Their squared sum is $2(1-\cos(hu))$. Apply (1) to both, use Cauchy–Schwarz in the two coordinates and then in $u$, and take the supremum over $Y$ of norm at most one. For the second bound use $1-\cos(hu)\le h^2u^2/2$ and, at $x=gE$,
$$
       \int_0^\infty\frac{y^2}{\cosh^2 y}\frac{x}{x^2+y^2}\,dy
                      \le C\frac{x}{1+x^2}
$$
by splitting at $x=1$. More generally an $m$th finite difference costs $C_m(h/g)^{2m}q_g(a)$ in squared norm by the same proof.

The projection permits a nonlinear joint observable **at each time**, then uses real linear combinations of their row values at different times. An arbitrary nonlinear function of the microscopic histories at several times need not be one such combination.

## The frequency on the actual Wilson sequence

Let
$$
          q_h(a)=h^{-1} C_{1/h}(a,a)
                =\int \frac{hE}{1+h^2E^2}\,d\mu_a(E) .
$$
This quadratic form has a positive representation by distinct time steps, without a same-step subtraction in a limit. Use the reversible transition $Q$ of [the selected two-row construction](../../Working/YM4_Two_Row_Currents.md#a-reversible-transition-with-the-selected-vacuum-equal-to-one) at mesh $\epsilon$. Choose centred representatives $a_\epsilon$ of $j_*a$, and Hermitian row operators $A_\epsilon$ with $A_\epsilon 1=a_\epsilon$. Use the difference $D_{A_\epsilon}(m)$ of the two endpoint readings there. For any fixed $h>0$,
$$
 q_h(a)=\lim_{\rm ordered}\frac h\epsilon\sum_{m=1}^\infty
           (1-\cos(m\epsilon/h))
              \big(-\mathbb E[D_{A_\epsilon}(0)D_{A_\epsilon}(m)]\big).
                                                                    \tag{3}
$$
The placement of the limit outside the sum matters. At each cutoff [the two-row identity (3)](../../Working/YM4_Two_Row_Currents.md#the-difference-of-the-two-endpoint-actions) gives a nonnegative number in the parentheses. Sum the scalar geometric series first. At a spectral value $x$ of $Q$, with $\theta=\epsilon/h$, the multiplier is
$$
   \frac{(1-x)^2}{\theta}\sum_{m\ge1}(1-\cos(m\theta))x^{m-1}
       =\frac{(1-x^2)(1-\cos\theta)}
                    {\theta((1-x)^2+2x(1-\cos\theta))},
$$
with value zero at $x=1$. At $x=e^{-\epsilon E}$ it converges to $hE/(1+h^2E^2)$ uniformly on compact energy intervals. The bound $\theta/(1-x)$ controls the remaining tail by $C(1/(hE)+\theta)$, also at $x=0$ using $E=\infty$. Thus (2) of the two-row construction proves (3) directly by continuous functional calculus of the heat. The mixed real formula follows by polarisation. For a spatially translated argument use its selected representative. No bound on the individual ratio at coincident steps is used, and there is no spatial support assumption on the chosen representatives.

## Sharpening the initial norm

For any admissible $A$, the quantity $q_d(a)$ is at most $C\delta_d(a)$. In fact [the full (AL)](YM4_Boundary_Correlation.md#L13) is equivalent up to constants to
$$
              q_l(a)\le C_R q_d(a),\qquad d\le l\le R .           \tag{4}
$$
The forward implication requires the admissibility of a second observation, a compact time average of the first. The change of norm is not a pointwise comparison in the high-energy tail.

Take the probability density $k(t)=e^{-t}\mathbf1_{(0,1)}(t)/(1-e^{-1})$. The common real time average with $k(t/d)/d$ gives $\widetilde a=\widehat k(dH)a$ admissible at width $2d$ by both inclusions. A weak integral of the kernel suffices, and its vacuum column follows by strong continuity. We have
$$
        \frac{1}{1+x^2}\le |\widehat k(x)|^2
                       \le\frac{(1+e^{-1})^2}{(1-e^{-1})^2(1+x^2)}.
$$
In particular $\delta_{2d}(\widetilde a)\le C q_d(a)$. For $d\ge R/20$ use $q_l\le(l/d)q_d$ directly. Otherwise assume (AL) and apply it to $\widetilde a$. For $r\in[2d,R]$ this gives
$$
        \int e^{-rE}(1-e^{-2dE})|\widehat k(dE)|^2\,d\mu_a(E)
                     \le C_R (d/r) q_d(a).
$$
At $r=R$ it bounds $\int_{0<E\le1/R} RE\,d\mu_a$ by $C_R q_d(a)$. At $r=1/L$ it bounds the mass of every band $[L,2L]$ with $1/R\le L\le 1/(2d)$ by $C_R q_d(a)$. The band $[1/(2d),1/d]$ is also bounded directly by $q_d$. Sum on dyadic bands with the weight $\min(lE,1/(lE))$, whose band suprema have bounded sum. Above $1/d$ the multiplier of $q_l$ is at most $2(d/l)$ times that of $q_d$. This proves (4). Conversely
$$
          K_l(a,a)-K_{l+d}(a,a)
           \le (d/l)\int lE e^{-lE}\,d\mu_a(E)
           \le C(d/l)q_l(a).
$$
This proves the reverse implication. In particular no large initial variance at energies much greater than $1/d$ is necessary on the right in (S₀). The bound in (4) is still open.

## Crossing measurements at the two heat times

Take the [quantitative crossing multipliers (4)–(5)](../02-Reconstruction/YM4_Sharp_Multiplication.md#a-quantitative-consequence-for-functions-of-a-crossing-square) under the additional $SU(q)$ crossing hypotheses there. Use any fixed finite collection $Y$ of these crossings. Allow also a joint collection $C$ of sharp physical multipliers in the bulk with clearance $\rho$, that is, in $N(\rho)=M_{R-\rho}\vee M_{R+\rho}'$. All the multipliers are on the same row. Let $b$ be the centred column of a bounded real function $F(Y,C)$, with $|F|\le K$ and Lipschitz constant $L$ in the crossing variables uniformly in the remaining arguments. No smoothness in the latter arguments is required. Take $\rho$ no larger than the initial scale available for the openings.

For any Hermitian admissible input with centred column $a$ as above and $d\le s\le R$, $|y|\le s$, put
$$
    V_s=T_s-T_{2s},\qquad W_s=2V_s-V_{2s},\qquad
    M=\max\left\{q_d(a),\max_{d\le r=2^{-j}R\le R}
                           \big(K_r(a,a)-K_{2r}(a,a)\big)\right\}.
$$
Then for $0<\epsilon<1$,
$$
 \begin{split}
 |\operatorname{Re}\langle a,V_s U_y b\rangle|
        +|\langle a,W_s U_y b\rangle|
   &\le C_\epsilon\sqrt{q_s(a)}
         \left(L s^{1-\epsilon}+K\min(1,(s/\rho)^{3/2})\right),\\
 |\langle a,V_s U_y b\rangle|
   &\le C'_\epsilon\sqrt M
         \left(L s^{1-\epsilon}+K\min(1,s/\rho)\right).           \tag{5}
 \end{split}
$$
The constants may depend on the chosen crossing graphs, spreads and extraction. They are independent of the number of bulk variables and the coefficients of any representation of $F$.

For the proof first suppose that a second Hermitian column $b'$ commutes in the sense used in (1) with clearance $g\ge s$. Both quantities on the left of the first line with $b'$ in place of $U_y b$ are bounded by
$$
                C(s/g)^{3/2}\sqrt{q_s(a)}\,\|b'\|.              \tag{6}
$$
Indeed in cosine inversion the weights of both combinations are bounded by $C(su)^2$. For $W_s$ the sine weight is bounded by $C(su)^3$ because $2-3\cdot 2+4=0$. Sine inversion uses the multiplier in (1a) and the factor $2/\pi$. To justify it, integrate first up to a finite upper endpoint. For any fixed positive time $t$ the integral of $\sin(tu)u/(E^2+u^2)$ is uniformly bounded in the endpoint and $E>0$. Up to $1/t$ use $|\sin(tu)|\le tu$ and on the rest integrate the oscillation against a function of variation at most $2t$. Its limit is $\pi e^{-tE}/2$ by differentiating the damped cosine transform, or by the elementary contour integral. Thus spectral bounded convergence applies. The zero mode cancels.

Use (1), (1a), $u C_u(b',b')\le\|b'\|^2/2$ and
$$
           u C_u(a,a)\le\max(su,(su)^{-1}) q_s(a).
$$
On putting $z=ug$, the two integrals are bounded after the factor in (6) by a constant times
$$
  \int_0^\infty \frac{1}{z}(z^{1/2}+z^{-1/2})
      \left(\frac{z^2}{\cosh z}+\frac{z^3}{\sinh z}\right)\,dz<\infty .
$$
For an arbitrary second column omit the $(s/g)^{3/2}$ factor and use Cauchy–Schwarz directly with $q_s$, since the squared heat multipliers are bounded by $C sE/(1+s^2E^2)$.

Choose decreasing geometric opening clearances $r_j$ starting comparable to $\rho$ and let $b_j$ use the opened variables in the same function. With different grids choose an available opening for each variable at comparable clearance. Then $b_j$ is in the joint real space of $N(r_j)$, $\|b_j\|\le K$, and $\|b_j-b\|\le C_\epsilon L r_j^{1-\epsilon}$. For $s$ small relative to $\rho$ stop at the last $r_j\ge 8s$. Apply (6) to the translated first term and to successive differences, whose clearances after accounting for $|y|$ and $d$ are at least $r_j/2$. The tail uses the unrestricted bound. The geometric sum
$$
              \sum_{r_j\ge8s}(s/r_j)^{3/2}r_j^{1-\epsilon}
                         \le C_\epsilon s^{1-\epsilon}
$$
proves the first line. For $s$ comparable to or larger than $\rho$ use the unrestricted bound on $b$.

For the second line telescope $V_s=W_s/2+V_{2s}/2$ with $y$ fixed, up to the largest $2^k s\le R$. Use $q_r(a)\le C M$ for $d\le r\le R$ by [the band summation](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-heat-scale-on-one-copy). The crossing sum has ratio $2^{-\epsilon}$, the bulk sum is bounded by $C\min(1,s/\rho)$, and the final unrestricted term costs $C(s/R)K\sqrt M$. This yields (5). These are mixed correlations. There is no assertion that the same constants apply when the second column is an arbitrary translate of the first.
