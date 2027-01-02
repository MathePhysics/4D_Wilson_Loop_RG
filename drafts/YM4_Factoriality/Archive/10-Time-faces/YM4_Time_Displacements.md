# Predicting the two heat differences in a wider crossing region

Use the [selected Wilson correlations](../09-Boundary-inequalities/AL_Euclidean.md) and the [translation formula (4)](YM4_Translated_Correlations.md#the-two-real-boundaries). Here the real time displacements in the long part of that formula are shortened while the spatial displacements are kept. The kept observations then lie on the two allowed sides. This gives estimates for the exact targets in (EP) and (E), allowing a single joint observation of the two caps and both distant regions.

Let $D=s/d\ge1$, and choose
$$
               8\le B\le c D,\qquad B\le L\le c R/s              \tag{1}
$$
for a sufficiently small numerical $c>0$. For direction $n$ use the region of points satisfying
$$
        |t|+\big||x|-R\big|<c s/B,\qquad
                     \min_\pm |x/|x|\pm n|<c/B.                 \tag{2}
$$
In the same joint kernel allow the observations in $O_{R-10sL}$ and the commuting family for $O_{R+10sL}$. Take any Hermitian column $y$ of the bounded generated kernels or their real closure. Put $\delta_d(y)=K_0(y,y)-K_d(y,y)$,
$$
    W=T(s)-T(2s),\quad V=T(s/2)-T(s/2+d),\quad
    J=\int_0^R T(t)\,dt,\qquad J_N=\sum_{j=0}^{\lceil R/d\rceil-1}T(jd).
$$
Use $\operatorname{dist}_K(F)$ for the distance to $\mathcal P_{R,d}$ in the norm $\|K^{1/2}\cdot\|$. For a single direction we obtain
$$
 \begin{split}
        \operatorname{dist}_{J}(Wy)^2
                 &\le C s (B^{-3}+L^{-1})\|y\|^2,\\
        \operatorname{dist}_{J_N}(iVy)^2
                 &\le C B^{-2}\delta_d(y).                        \tag{3}
 \end{split}
$$
Thus the real-input (EP) holds with $B\asymp D^{1/3},L\asymp D$ for $s^2\le Rd$. The input can reach distance of order $s^{2/3}d^{1/3}$ on either side of the sphere. For the imaginary multiple the finite-sum (E) holds with $B=L\asymp\sqrt D$ throughout $s^3\le R^2 d$. The input width in that case is of order $\sqrt{sd}$. Constants in the choices can be reduced to satisfy (1). At bounded $D$ take the zero predictor in (EP) and (E).

There is also a sum over directions. Use $n_j$ with bounded multiplicity in each cap of radius $1/B$, halve the aperture in (2), and set $Y=\sum_j c_j y_j$ with real $c_j$. Then
$$
 \begin{split}
        \operatorname{dist}_{J}(W Y)^2
             &\le C s (B^{-3}+B^2/L)\sum_j c_j^2\|y_j\|^2,\\
        \operatorname{dist}_{J_N}(iV Y)^2
             &\le C (B^{-2}+B^2/L^2)\sum_j c_j^2\delta_d(y_j).
                                                                    \tag{4}
 \end{split}
$$
In particular the second line has coefficient $C d/s$ at $B\asymp\sqrt D$, $L\asymp D$ when $s^2\le Rd$. Neither line estimates the individual costs by the cost of the sum.

## Shortening only the time displacement

Set $X=sH$, $P=s n\cdot\mathbf P$ and allow $1/2\le\beta\le2$. Formula (4) of the translation proof writes $e^{-\beta X}$ as a sum over $\eta,\epsilon=\pm1$ of the averages of
$$
   \exp\left(\frac{i\epsilon}{2}
       [u(X+\eta P)-\beta^2 u^{-1}(X-\eta P)]\right),\qquad
                     \frac{\beta\,du}{\pi(u^2+\beta^2)},\quad u\ge\beta.
$$
Write $\chi$ for a smooth real switch, zero below one and one above two. Keep the weight $1-\chi(u/L)$ and discard the rest for now. For $u\le B$ use the indicated translates. For $u\ge2B$ replace the absolute time displacement, in units $s$, by
$$
                 \frac{u-\beta^2/u}{2}-v u/B^2,\qquad 1<v<2 .
$$
Average in $v$ against a fixed real smooth density $k$ supported in $(1,2)$ with integral one and moments of orders one through four zero. A signed density is allowed and exists by the positive definite moment matrix of a smooth positive bump on a subinterval. Interpolate between the original and the shortened translate using $\chi(u/B)$. The spatial shift $\epsilon\eta s(u+\beta^2/u)n/2$ is unchanged.

To check the assignments, the loss in the radial displacement compared with its length is at most $C c^2 s u/B^2$ by squaring the radii, since $sL\le cR$. The initial thickness and the forbidden half-width together cost at most $2cs/B$. For $u\le2B$ the initial light coordinate gap $\beta^2s/u$ dominates both costs. For $B\le u\le2L$ the shortened time retains its sign and the extra gap at least $s u/B^2$ dominates them. The two distant regions keep their margins since the total displacement is less than $10sL$. The translated joint kernel therefore lies in the prediction family by the two original orders, including when the caps move to opposite sides. The same holds with a small real time margin.

Write $L_\beta$ for the resulting real average of translations. We take the predictors
$$
        (L_1-L_2)y,\qquad
         \int_{1/2}^{1/2+1/D} L_\beta i X y\,d\beta              \tag{5}
$$
respectively. The second is taken first with a small auxiliary real time smoothing and then by norm limit. The error is obtained using $iV=\int_{1/2}^{1/2+1/D} iX e^{-\beta X}d\beta$. The same predictor is used at every separation in each of the two error norms.

## Two bounds on the error multipliers

Write $M_\beta=e^{-\beta X}-L_\beta$. Its two contributions are the discarded tail $u\gtrsim L$ and the change of time for $B\lesssim u\lesssim L$. We estimate at energy $x=sE$ and $z=n\cdot\mathbf p/E$ for positive $E$. On a smooth dyadic piece $u\asymp l$, the same integrations by parts in $\log u$ as in (5) of the translation proof give a bound for the tail piece of
$$
          \frac{C_N}{l}
           (1+x l(1+\eta z)+x/l)^{-N}.                           \tag{6}
$$
For the change of time multiply (6) by
$$
                         \min(1,(xl/B^2)^5).
$$
Indeed the additional factor in the amplitude is $1-\widehat k(-\epsilon x u/B^2)$. Its derivatives in $\log u$ of any fixed order have this bound by Taylor expansion and the rapid decay at infinity. We use the phase of the original translate for the integrations by parts.

For each piece, the angular second norm obeys the same estimate with the bracket in (6) replaced by $(1+xl)^{-1/2}(1+x/l)^{-N}$, by integration in the cosine variable as in (6) of that proof. We record both the fixed direction and angular second norm bounds for the entire change of time, denoted $M_\beta^{\rm c}$:
$$
 \begin{split}
 |M_\beta^{\rm c}|&\le C\min(x/B^2,\,1/x),\\
 \left(\int |M_\beta^{\rm c}|^2 d\sigma\right)^{1/2}
                   &\le C\min(x/B^3,\,1/x^2).                   \tag{7}
 \end{split}
$$
For the growing bounds sum the geometric series on each side of $l=B^2/x$, dropping the phase gain apart from $(xl)^{-1/2}$ in angular norm. For the decreasing bounds drop the change factor, use $(1+x/l)^{-N}$ and sum on either side of $l=x$. Missing ranges may be added in these upper bounds.

For the tail $M_\beta^{\rm t}$ one has $|M_\beta^{\rm t}|\le C\min(1/L,1/x)$ by (6). For the real-input difference we also need cancellation at zero. In the variable $r=u/\beta$ the two tail integrands share the weight $dr/[\pi(1+r^2)]$ but have different cutoffs $\chi(\beta r/L)$. We choose the **outer** switch instead to be $\chi(2u/(\beta L))$ throughout the construction. Its transition still lies between $L/4$ and $2L$, so all estimates and margins hold with fixed constants changed. With this choice both cutoffs coincide in $r$. As in (9) of the translation proof we get
$$
                   |M_1^{\rm t}-M_2^{\rm t}|
                         \le C\min(1/L,\sqrt{x/L}).               \tag{8}
$$
The time-change switch remains $\chi(u/B)$. These bounds also hold when the two switch intervals overlap. At $x=0$ both errors of (5) vanish.

For $J$ use $J(E)\le s/x$. The squared first line of (7) divided by $x$ is at most $C/B^3$, and (8) gives $C/L$. For $J_N$ put $b(x)=1-e^{-x/D}$, so $J_N(E)\le1/b(x)$. For the imaginary target divide the error multiplier by $b(x)$ and use
$$
       \frac{x/D}{1-e^{-x/D}}\le C(1+x/D).
$$
By (7), $(1+x/D)|M_\beta^{\rm c}|\le C/B$ since $B\le D$. For the tail use $(1+x/D)|M_\beta^{\rm t}|\le C(1/L+1/D)$. This proves both lines of (3). The ordinary boundedness of the error multipliers permits removing the auxiliary time smoothing in (5), and the predictors belong to the real closed space by convergence.

Finally average the predictors for each $y_j$ over its available axes within distance $c/(3B)$ of $n_j$. For the changes of time, Jensen and packing give a bound on the sum of squared multipliers by $C B^2$ times the angular mean square in (7). For the real target divide this by $x$ as before. For the imaginary one use $(1+x/D)\min(x/B^3,1/x^2)\le C/B^2$. For its discarded tail, the angular second norm is bounded by $C\min(1/L,1/x^2)$ by (6) and the angular calculation. This gives
$$
    B^2(1+x/D)^2\min(1/L^2,1/x^4)
                \le C(B^2/L^2+B^2/(D^2 L))
                \le C'(B^2/L^2+B^{-2}),
$$
where the last inequality uses $B\le D$ and splits at $L=B^2$. For the real target the pointwise bound (8) suffices, with at most $C B^2$ terms. Cauchy–Schwarz in the joint translation representation proves (4).
