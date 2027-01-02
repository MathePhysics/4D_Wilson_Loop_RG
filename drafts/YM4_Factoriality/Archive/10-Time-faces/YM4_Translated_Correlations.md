# A positive-time estimate from real translations of one joint observation

Use the [selected Gram space and the two orders (3)](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). Write $v$ for a centred admissible column at $(R,d)$, $\delta=K_0(v,v)-K_d(v,v)$ and $D(v)=\sup_{l>0}\|\mathbf1_{[l,2l)}(H)v\|$. The following calculation does not require boost derivatives of the observation or bounds on its kernel norm. Only translations of the **whole** column are used.

## Heat comparison on a family of overlapping regions

Let $d\le s\le R$. Choose $A\ge 4$ subject to
$$
                      A\le c\min(s/d,R/s)                         \tag{1}
$$
with a sufficiently small numerical $c$. For each unit vector $n$ allow the joint Hermitian column $y$ in the following regions, with $\|y\|\le1$.

* Use the part of the spherical layer $|t|+\big||x|-R\big|<d$ in the two caps $\min_\pm |x/|x|\pm n|<c/A$.
* Also use $O_{R-10As}$ and the family commuting with the observations in $O_{R+10As}$.

Allow the full bounded generated kernels before taking Hermitian columns, then real closure. In particular there can be arbitrary dependence between different parts of the layer and the other regions. Denote this unit ball by $\mathcal Y(n)$. With $f(u)=u^2 e^{-u}$ we obtain
$$
 \boxed{\displaystyle
 \int_{S^2}\sup_{y\in\mathcal Y(n)}
        |\langle v,f(sH)y\rangle|^2\,d\sigma(n)
       \le C\min\left(\frac{s}{d A^3}\delta,\
                                  \frac{D(v)^2}{A^2}\right) .}   \tag{2}
$$
The measure is normalised area. The left side uses the ordinary second Euclidean time derivative of the selected correlations. The same result holds on real pairings with $u e^{-u}$ in place of $f$. The proof gives explicit measurable majorants in either case. At the largest permissible $A$, the first coefficient in (2) is at most
$$
                     C\max\big((d/s)^2,s^4/(R^3 d)\big).         \tag{3}
$$
Thus the bound by $C\delta$ on these complex band pairings includes $s^4\le R^3d$. This concerns a supremum **inside** the angular integral. It is not a norm estimate on sums over arbitrary directions.

## The two real boundaries

Put $X=sH$, $P=s n\cdot\mathbf P$, and take $3/4<\beta<5/4$. For a column $y$ the function
$$
           \langle v,\exp(i\beta(X\sinh z+P\cosh z))y\rangle
$$
is holomorphic and bounded by $\|v\|\|y\|$ in $0<\operatorname{Im}z<\pi$. This uses $X\ge|P|$ and spectral calculus. It is continuous at each point of the two real boundaries. At $z=i\pi/2$ it equals $\langle v,e^{-\beta X}y\rangle$. The Poisson formula at that point uses weight $dt/(2\pi\cosh t)$ on each boundary. Combine positive and negative real parts $t$ on the two edges by $u=\beta e^{|t|}$. The result is the sum over $\eta,\epsilon=\pm1$ of the pairings with
$$
   \int_\beta^\infty \frac{\beta}{\pi(u^2+\beta^2)}
            \exp\left(\frac{i\epsilon}{2}
              [u(X+\eta P)-\beta^2 u^{-1}(X-\eta P)]\right)\,du . \tag{4}
$$
The formula follows also by applying the disc mean value identity after conformal change of variables. The two infinite endpoints are null for boundary measure.

For $\beta\le u\le2A$ all the pairings under these integrals are real. Indeed the absolute spatial displacement along the axis is $l=s(u+\beta^2/u)/2$ and the absolute time displacement is $s(u-\beta^2/u)/2$. Their difference is $\beta^2s/u$. The displacement in radius in each cap has the sign of its axial projection, and differs in absolute value from $l$ by at most $C l c^2/A^2$. This follows by squaring $|x\pm l n|$ and comparing with $(|x|\pm l)^2$, since $l\le 2As\ll R$. The difference of spatial and temporal displacements therefore covers the initial thickness, the required thickness and a further time margin by (1). Each cap goes either strictly inside or strictly outside. The other two regions retain their margins by the triangle inequality. The input commutes with the entire shifted observation by the two orders, also when the caps go to different sides.

The same reality holds for the pairings with an additional $iX$ acting in the second slot, using the small extra real time shifts. One may first smooth $y$ in time by a real compact approximate identity of sufficiently short support. This preserves the stated reality, including for limits of the allowed columns by the common strict margin. In the end remove the smoothing by norm convergence since the resulting multipliers below are bounded.

## Removing the low frequency constant

Choose smooth real $\chi$ equal to zero below one and one above two, and a nonzero nonnegative smooth $\zeta$ supported in $(1,2)$. Write
$$
 \begin{split}
   b_\beta(u)&=\frac{\beta}{\pi(u^2+\beta^2)}
               [\chi(u/A)+c_\beta\zeta(u/A)],\\
   c_\beta&=\frac{\int_0^\infty\chi(u/A)
                          (u^{-2}-(u^2+\beta^2)^{-1})\,du}
                   {\int_0^\infty\zeta(u/A)(u^2+\beta^2)^{-1}\,du}.
 \end{split}
$$
Then $c_\beta$ and its first two derivatives are $O(A^{-2})$, and $\int b_\beta(u)\,du$ is linear in $\beta$. We can replace the weight and range in (4) by $b_\beta(u)\,du$ over $u>0$ in the **imaginary** part of the correlation, including the version with the additional $iX$. All changes occur where the corresponding imaginary part vanishes.

Use two derivatives in $\beta$ at one to obtain the imaginary part for $f(X)$. For the real part take the version with $iX$ and use minus one derivative. Without the derivative the latter version gives the real part for $X e^{-X}$. Thus the desired real and imaginary parts are controlled by pairings with a fixed number of translation multipliers. Explicitly they are the integrals with the weight and exponential in (4) replaced by
$$
       \partial_\beta^2(b_\beta e^{i\Phi}),\qquad
        -i X \partial_\beta(b_\beta e^{i\Phi}),\qquad
         i X b_\beta e^{i\Phi},
       \quad
       \Phi=\tfrac\epsilon2[u(X+\eta P)-\beta^2 u^{-1}(X-\eta P)] .
$$
The derivatives are taken with the displayed $u$ held fixed. For the time-smoothed observation differentiation under the integral follows by domination with its first two energy derivatives and the integrable decay in $u$. No unheated sharp insertion is used.

## Bounds at each joint spectral value

Write $x=sE>0$ and $z=n\cdot\mathbf p/E$ for the numerical variables, so $|z|\le1$. On a smooth dyadic partition of $u\gtrsim A$ into pieces $u\asymp L$, $L=2^j A$ for $j\ge0$, the exponential has logarithmic derivative in phase of modulus comparable to
$$
                     B=x[L(1+\eta z)+L^{-1}].
$$
This follows since the two terms in $u\partial_u\Phi$ have the same sign before multiplication by $\epsilon$. All higher phase derivatives in $\log u$ are $O(B)$. For the last two integrals the size per piece, also allowing any fixed number of derivatives of the amplitude in $\log u$, is at most $C(x/L)(1+x/L)$. For the first integral the bound is
$$
            C L^{-1}\big[L^{-2}+x/L+(x/L)^2\big] .
$$
The $L^{-2}$ comes from the second derivative of the weight after extracting the leading scale, and includes the correction supported near $L=A$. Hence for $x\ge1/A$ every piece is at most
$$
                   C_k (x/L)(1+B)^{-k}                          \tag{5}
$$
by integration by parts in $\log u$, taking extra derivatives to absorb the polynomial. There are no endpoint terms for the smooth partition on the support of the weight.

For $x<1/A$ the last two integrals are at most $C x/A$ directly. In the part with $\partial_\beta^2 b_\beta$ subtract one from the exponential using the exact zero of its integrated coefficient. On a piece this gives the bound $C L^{-3}\min(1,x L)$, summing to $O(x/A^2)$. The remaining terms obey the required $C x/A$ bound too.

For any of the resulting multipliers $m_n(E,\mathbf p)$, the mean square in directions of (5) has square root bounded by
$$
             C_k\frac{x}{L}(1+xL)^{-1/2}(1+x/L)^{-k}.
$$
Indeed for $|\mathbf p|\ge E/2$ this follows by integrating the uniform cosine variable on $[-1,1]$, increasing the number of integrations by parts first. For $|\mathbf p|<E/2$ the first term in $B$ is at least $x L/2$. Summing in norm gives
$$
   \int |m_n(E,\mathbf p)|^2 d\sigma(n)
         \le C\begin{cases}
           x^2/A^2,& x\le1/A,\\
           x/A^3,&1/A<x\le A,\\
           x^{-2},&x>A .
         \end{cases}                                             \tag{6}
$$
At zero energy the multipliers vanish. Because $d/s\le c/A$, the right side is at most $C(s/(d A^3))(1-e^{-dE})$. Its suprema on dyadic intervals of $x$ sum to $O(A^{-2})$.

In each pairing put the multiplier on $v$ by adjunction and use the **ordinary norm** of the single joint column $y$. This gives a majorant independent of $y$ at every $n$. Integrating (6) against the spectral measure of $v$ proves both bounds of (2). The ordered Wilson limits precede (4). The proof uses the two crossing identities for the limiting kernels and the translation spectrum, with no exchange of a supremum and a Wilson limit.

## Summing the directions with initial drops on both columns

There is a stronger bilinear conclusion at derivative order three. Put
$$
     g(x)=x^3 e^{-x},\qquad \delta(y)=K_0(y,y)-K_d(y,y).
$$
For all the joint columns used above,
$$
  \boxed{\displaystyle
  \int \sup_{y\in\mathcal Y(n),\,\delta(y)>0}
     \frac{|\langle v,g(sH)y\rangle|^2}{\delta(y)}\,d\sigma(n)
          \le \frac{C}{A^2}\left(\frac{s}{Ad}\right)^2\delta .}    \tag{7}
$$
Take any finite collection of directions $n_j$ with bounded multiplicity in caps of radius $1/A$. Halve the allowed angular apertures of the two layer pieces for each direction. With arbitrary complex coefficients, no restriction on kernel norms, and retaining the joint dependence on both distant regions,
$$
 \boxed{\displaystyle
   \left|\left\langle v,g(sH)\sum_j c_j y_j\right\rangle\right|^2
          \le C\left(\frac{s}{Ad}\right)^2
                        \delta\sum_j |c_j|^2\delta(y_j).}          \tag{8}
$$
In particular when $s^2\le Rd$ take $A=c s/d$. The cost outside the two drops is then numerical. If this choice is below four, (8) with a bounded number of directions follows from the spectral multiplier bound and Cauchy–Schwarz. The inverse number of directions in (7) is what permits summation in (8).

For the proof take the second $\beta$ derivative with the extra $iX$ for the real part and the negative third derivative without it for the imaginary part. All the weight estimates hold through the third derivative. For $x\ge1/A$ the real part has the improved bound per piece
$$
                   C_k (x/L)^2(1+B)^{-k}.
$$
Indeed its amplitude before integrations by parts is bounded by
$$
         C (x/L)\{L^{-2}+x/L+(x/L)^2\}.
$$
Use $L^{-2}\le x/L$ and absorb further powers of $x/L$ by $B$. For the imaginary part the amplitude is bounded by
$$
       C L^{-1}\{L^{-2}+x/L+(x/L)^2+(x/L)^3\}.
$$
Thus its integrated bound on the piece is $C_k (x/L^2)(1+B)^{-k}$. Both estimates hold for arbitrary fixed $k$. For $x<1/A$ the real part costs at most $C x/A^3$ by the first amplitude bound. For the imaginary part subtract one in the term with three weight derivatives as before. It then costs $C x/A^2$, which also bounds the other terms.

Repeat the angular integration with these bounds. For $1/A\le x\le A$ the two mean squares are at most $C x^3/A^5$ and $C x/A^5$, respectively. Each is bounded by $C x^2/A^4$. Above $A$ the bounds on the pieces give $C x^{-2}$ after angular averaging and summation in norm, using $L\ge1$ and sufficiently large $k$. Together with the range $x<1/A$ this gives for both multipliers
$$
  \int |m_n|^2 d\sigma(n)\le \frac C{A^2}\min(1,x^2/A^2)
       \le \frac C{A^2}\left(\frac{s}{Ad}\right)^2(1-e^{-dE})^2 .
$$
Before maximising divide the multiplier on $v$ by $(1-e^{-dE})^{1/2}$ and pair against $(1-e^{-dH})^{1/2}y$. The vacuum is omitted. All pairings follow by spectral truncation, or directly using the fixed-direction bounds above, which are $O(x)$ at zero and bounded at infinity. This proves (7).

Each $y_j$ remains allowed throughout a cap about $n_j$ of radius $c/(3A)$, of area at least $c'/A^2$. Integrate the squared ratios on these smaller caps and use their bounded overlap in (7), then apply Cauchy–Schwarz to the sum with coefficients $c_j$. A zero drop contributes zero. This proves (8) with the actual initial drops including all cancellations within each joint column.

## Explicit predictors for the original heat difference

There is a direct assertion with the exact target of [(EP)](../09-Boundary-inequalities/AL_Euclidean.md#inequality-with-an-unrestricted-input-list). Write $W_s=T(s)-T(2s)$ and $J=\int_0^R T(t)\,dt$. For the same joint observation $y$ and **each fixed direction**, without a normalisation,
$$
  \inf_{Y\in\mathcal P_{R,d}}
            \|J^{1/2}(W_s F-Y)\|^2\le C(s/A)\|y\|^2,
                         \qquad F=y,\ iy .                       \tag{9}
$$
Thus (EP) holds on these two real families throughout $s^2\le Rd$, with the single-axis cap sizes fixed by $A=c s/d$. When this $A$ is below four take the zero predictor and use $J(E)(e^{-sE}-e^{-2sE})^2\le C s$. The construction below gives one predictor for all heat separations in the integral.

Use the vector integral (4) with $\beta\in[1,2]$, keeping the terms with $u\le 2A$ using a real cutoff $1-\chi(u/(\beta A'))$ where $A'=A/2$. Call this part $L_\beta y$ and the rest $M_\beta y$. The geometry still holds on the support of the first part, since $u\ge\beta\ge1$, $u\le 2A$. Thus $L_\beta y\in\mathcal P_{R,d}$ by the real translated probes. For $F=y$ take $Y=(L_1-L_2)y$. For $F=iy$ take
$$
                    Y=\int_1^2 L_\beta i X y\,d\beta,
$$
first on a time-smoothed observation. Each differentiated translate is a real difference quotient in the available margins. This formula uses $\int_1^2 X e^{-\beta X}\,d\beta=W_s$. Hence the two errors have spectral multipliers $M_1-M_2$ and $\int_1^2 ix M_\beta\,d\beta$ respectively.

For the first, the weight after $r=u/\beta$ is independent of $\beta$ and has mass $O(1/A)$. At the same $r$ the phase difference is bounded by $C x r$. Consequently
$$
      |M_1-M_2|\le C\int_{A'}^\infty r^{-2}\min(1,xr)\,dr
                     \le C\min(1/A,\sqrt{x/A}).
$$
For the second, the logarithmic integrations by parts leading to (5) give
$$
                 |x M_\beta|\le C\min(1,x/A)
$$
uniformly, summing $(x/L)(1+x/L)^{-2}$ over $L\gtrsim A$. Both estimates imply (9) since $J(E)\le s/x$. The second bound also shows that the integrated differentiated predictors converge in ordinary norm when time smoothing is removed. They converge to the target minus the bounded error multiplier, so closedness gives a predictor even when $y$ has infinite energy. No convergence of a sharp time derivative is needed.

For $F=iy$ the predictors also sum over directions. Under the geometry of (8), for **real** $c_j$ the same construction gives
$$
    \inf_{Y\in\mathcal P_{R,d}}
         \left\|J^{1/2}\left(iW_s\sum_j c_j y_j-Y\right)\right\|^2
                  \le C\frac{s}{A}\sum_j c_j^2\|y_j\|^2.          \tag{10}
$$
Indeed average the predictor for each $j$ over its smaller angular cap. For the error multipliers $m_j$ after averaging, Jensen and bounded overlap give $\sum_j |m_j|^2\le C A^2$ times the angular mean square before averaging. The third multiplier considered in (6) is exactly $ix M_\beta$ with the change of smooth cutoff, whose derivatives in $\log u$ are uniformly bounded. The same estimate (6) holds, hence $J(E)\sum_j |m_j|^2\le C s/A$. Pointwise Cauchy–Schwarz in the joint translation representation proves (10). The real coefficients keep the predictor in its prescribed real space.

### Real sums for the original heat difference

Put $Y_0=\sum_j c_j y_j$ with the same real coefficients and let $U^2=\sum_j c_j^2\|y_j\|^2$. Retain the two caps at each $n_j$, with the same angular density, and allow the distant regions $O_{R-10L}$ and the commuting family for $O_{R+10L}$, where $As\le L\le cR$. If $L\ge s A^{7/5}$, then
$$
     \inf_{Y\in\mathcal P_{R,d}}\|J^{1/2}(W_sY_0-Y)\|^2
                \le C\frac{s}{A}(\|Y_0\|^2+U^2).                \tag{11}
$$
For $A=c s/d$ this includes $s^{12}\le R^5 d^7$ by reducing $c$. Equations (10) and (11) give a joint estimate for complex coefficients by separating them into real and imaginary parts. No orthogonality between the two real sums in that decomposition is assumed.

Here is the extra gain used for a real sum. For a heat length $r$ with $s\le r\le As$, put $B=\min(A,L/r)$. Take $A$ larger than a fixed numerical threshold, so $B\ge A^{2/5}\ge4$. The same geometry works at $(r,B)$, because $B\le A$, $Br\le L$ and $B\le c r/d$. For the first multiplier in the proof of (6), the one with two $\beta$ derivatives, one has the stronger estimate, writing $x=rE$,
$$
                    \int |m_n|^2 d\sigma(n)\le C x/B^5 .         \tag{12}
$$
For $x<1/B$ the earlier subtraction gives $C x/B^2$ in absolute value. On $x\ge1/B$ the amplitude bound and phase integrations give $C_k(x/l^2)(1+x l(1+\eta z)+x/l)^{-k}$ on a piece $u\asymp l\gtrsim B$. Its angular second norm is at most $C\sqrt x/l^{5/2}$, summable in $l$. This proves (12).

This multiplier is precisely the vector error for $(rH)^2e^{-rH}y$. Take the second derivative of the retained part of (4), with the adjusted weight $b_\beta$ removed. Real difference quotients of this retained part belong to the prediction space. The derivatives exist after a short real time smoothing. They pass to the original column since the error multiplier is bounded and the target is bounded. Average the predictors over the original small caps of radius $c/(3A)$. Applying (12) as in (10) bounds the prediction distance for $(rH)^2e^{-rH}Y_0$ by $C\sqrt r\, A B^{-5/2} U$.

Now use
$$
     W_s=\int_s^{2s}\int_t^{As} H^2 T(r)\,dr\,dt+sH T(As).
$$
The last term costs $C\sqrt{s/A}\|Y_0\|$ in the integrated metric. For the double integral the distance to the closed span in that metric costs at most
$$
   C s A U\int_s^{As} r^{-3/2}\big[A^{-5/2}+(r/L)^{5/2}\big]\,dr
     \le C\sqrt{s/A}\, U\big[A^{-1}+A^{7/2}(s/L)^{5/2}\big].
$$
One can integrate in the real quotient by the closure of $J^{1/2}\mathcal P_{R,d}$ since the targets are norm continuous. Thus no simultaneous choice of minimisers is used. The two costs give (11). For bounded $A$ the zero predictor suffices after increasing the numerical constant.
