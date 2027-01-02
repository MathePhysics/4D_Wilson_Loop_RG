# A decreasing bound on the actual loss of coarse force at an opening

Use the [simultaneous conditional integration](YM4_Pinned_RG_Force.md) with $R$ the full spatial row at time zero on the input grid $W$. Let $B$ be the two parts of that row outside a spherical layer of half-width $m$ in input units, with the centred time planes aligned across grids. Take $b\to\infty$ as in (1) there and $1\le m\le b^{1/2}$. This includes logarithmic widths followed by a sufficiently small fixed power of $K$ in mesh ratio. The sphere has fixed physical radius strictly inside the chart, so all the polynomial sizes below are small compared with its radius in input units. All differences are unscaled, norms counting, and metric factors are as in that calculation. Let $d$ denote the lattice differential on the indicated grid, with $d_x$ for its spatial version.

For a top array $v$ use the condition $d^* S_R v=0$, with $S_R$ the matrix in (3) of the simultaneous calculation. It says that the full-row cost is stationary under changes of output site frame. Every array has such a representative modulo output gradients by finite-dimensional minimisation. The estimates are
$$
 \begin{split}
       0\le (v,(S_R-S_B)v)
              &\le C(1+\log b)^{-1/4}\|v\|^2,\\
       v^{\rm t}D_{R,B}v
              &\le C X(1+\log b)^{-1/4}\|v\|^2.                  \tag{1}
 \end{split}
$$
The first is global on the period. The second is for the actual conditional information matrix on any specified patch of side $K^{1/2000}$ in input units, in its fixed output frames, for vectors supported there satisfying the indicated condition, except with probability smaller than every inverse power of $K$. This follows from the first by (4) of the simultaneous calculation. In particular for $a=a(R)$ the squared derivative of its posterior in that direction is bounded by the right side times $\operatorname{Var}(a\mid B,Y)$ by (5) there. This is a bound uniform in the table. It includes the variation of the conditional law with the complementary time regions integrated out.

## Control of the coarse values of a primitive

For $u_n=0$, $u_0|_B=0$, let $E$ be the full cost in (3) of the simultaneous calculation. Write $u_0=w+d\phi$ where $d^*w=0$ on the four-dimensional input torus, including the harmonic part in $w$. Then
$$
        \|\nabla w\|^2+b^{-2}\|w\|^2\le C E .                       \tag{2}
$$
Here $\nabla$ takes all ordinary link-array differences. We will also need the actual scalar field $\phi$ at the final-grid vertices. There are fields $\psi,\gamma$ on these vertices with
$$
       \phi|_{\Lambda_b}=\psi-\gamma,\qquad
       \|d\psi\|^2\le C E,\qquad \|\gamma\|^2\le C(1+\log b) E.     \tag{3}
$$
The site gradients in (3) are at the final spacing, still unscaled.

For the proof write $P_l$ for the full step differential, and $T_l$ for the map with connector gradient removed in [the time estimate (1)–(2)](../04-Wilson-RG/YM4_RG_Time_Trace.md). Thus $P_l q=T_l q+d c_l(q)$ with $c_l$ local on a fixed number of cells and bounded, and $P_l d\phi=d(\phi|_{\Lambda_{b_l}})$. Set $q_0=w$ and
$$
       q_l=T_l q_{l-1}+z_l,\qquad z_l=u_l-P_lu_{l-1}.
$$
By equivariance $u_l=q_l+d(\phi|_{\Lambda_{b_l}}+\gamma_l)$, where $\gamma_0=0$ and $\gamma_l$ is the previous $\gamma$ restricted to that grid plus $c_l(q_{l-1})$. For products $T_{j:l}=T_j\cdots T_{l+1}$ the bound (5) of the time estimate is $C b_l/b_j$, also after conjugation by exponential weights of small rate $c/b_j$ in initial distance. This follows on the entire flat cover directly from (1)–(2) there. A single initial sharp projection costs only a constant. The sum of the squared norms of the noise contributions to all $q_l$ is bounded by $C E$ by geometric convolution.

We have $\|\nabla w\|^2=\|dw\|^2\le CE$. Split $w$ at frequency $\delta/b$ for a sufficiently small fixed $\delta$. The part above this costs at most $C_\delta b\sqrt E$ in norm. On the low part the transverse projection of $T_{n:0}$ has lower bound $c/b$ in second norm. To verify it, a plane wave of frequency $p$ maps at step $l$ to one at $b_l p$. Its amplitude matrix divided by the step ratio is identity up to $C b_l|p|$ by (1), (2) of the time estimate and the vanishing of the classical symbol at zero. The product after dividing by $b$ differs from identity by at most $C b|p|$ by geometric summation. The two gradient lines with symbols at $p$ and $bp$ differ in projection norm by at most $C b|p|$ for nonzero $p$. At zero both transverse projections are the identity. There is no alias among the low modes. The site count changes by $b^{-4}$, giving the second-norm claim. Since $q_n$ is a gradient, transverse projection of the low output is bounded by the noise contribution and $C b^{-1}$ times the high input norm. This proves (2). In particular $\|q_n\|\le C\sqrt E$, giving the assertion about $\psi=\phi|_{\Lambda_b}+\gamma_n$.

For $\gamma_n$ the contribution from the noise terms in $q_l$ has squared norm at most $C n E$ by Cauchy–Schwarz and the bounded local operators. For the other terms put $r(x)=\operatorname{dist}(x,\Lambda_b)$. The squared norm of $c_l(T_{l-1:0} w)$ **restricted to the final sites** is bounded by
$$
          C b_{l-1}^{-2}\sum_x e^{-c r(x)/b_{l-1}}|w(x)|^2
$$
by weighted conjugation, since only bounded step stencils at those sites are read. Summing these bounds gives at most $C\sum (1+r(x))^{-2}|w(x)|^2$. The latter is bounded by $C E$ by the cell Hardy bound below. Cauchy–Schwarz in the $n\le C(1+\log b)$ terms proves (3). This logarithm accounts for the coarse values of the connectors.

Here are details of the two elementary discrete estimates used for the cells. For four-dimensional cubes of side $O(b)$ around the final sites, with fixed larger cubes on the right, one has
$$
 \sum_{Q}\frac{|w(x)|^2}{(1+|x-x_Q|)^2}
       \le C\left(\sum_{Q^+}|\nabla w|^2+
                               b^{-2}\sum_{Q^+}|w|^2\right),       \tag{4}
$$
where the sum on the left is over points of a cube with centre $x_Q$. For example extend with a Lipschitz cutoff supported in $Q^+$ and multilinearly interpolate on unit cubes. On a unit cube integration of the squared interpolant controls the sum of its vertex squares by finite-dimensional norm equivalence. The integrated gradient is bounded by the edge differences. Apply the four-dimensional Hardy bound obtained by integrating the divergence of $x/|x|^2$ and using Cauchy–Schwarz. This proves (4), including the centre. Fixed enlargements have bounded overlap.

At a final site on the zero row, for a spatial cube of radius $O(b)$ wholly in a bank with room for its fixed enlargement there, one also has
$$
 \sum_{x\in Q^{(3)}}|\phi(x,0)-\phi(x_Q,0)|^2
       \le C b^3(1+\log b)
             \left(\sum_{Q^+}|\nabla w|^2+b^{-2}\sum_{Q^+}|w|^2\right).
                                                                    \tag{5}
$$
Indeed $d_x\phi=-w_{\rm spatial}$ there. Compare the means on nested spatial cubes of dyadic radii $r$ from one site to the whole cube. The squared difference of consecutive means is at most $C r^{-1}\sum_{Q^{(3)}_{2r}} |w(x,0)|^2$ by Poincaré, with the same estimate for the mean squared oscillation on the final cube. The sum over dyadic $r$ is controlled by the spatial sum of $|w(x,0)|^2/(1+|x-x_Q|)$. On a spatial shell of radius $r$, average along time to length $r$ and telescope. After division by $r$ this costs at most $C\sum(r^{-2}|w|^2+|\partial_t w|^2)$ on the product of this shell with $|t|\le r$. These products have bounded overlap, and (4) controls the weighted sum. Cauchy–Schwarz in the means proves (5). Units at the innermost point are included by the same length-one bound.


## The transverse part of the trace

Let $a$ denote the spatial row of $u_0$ and $\Pi_x$ projection onto $\ker d_x^*$, including the constant modes. We show
$$
                   \|\Pi_x a\|^2\le C b (1+\log b)^{-1/4} E.       \tag{6}
$$
Write $L=1+\log b$. In a finite cover by coordinate graphs of the sphere with bounded slopes, let $p(y)$ be the rounded height, $y$ the two parameters. Use signed transverse directions pointing from the inner to the outer bank. Let $c_j(y)$ be the sum of $a$ in chart $j$ from $p(y)-C_0m$ to $p(y)+C_0m$ for $C_0$ sufficiently large. Changing either endpoint farther into its bank does not change the sum. Use nested parameter patches with fixed physical spare margins.

Put $D$ equal to $b L^{1/2}$ rounded to a multiple of $b$. For each parameter point average the transverse sums with the lower endpoint between $p(y)-3D$ and $p(y)-2D$ and the upper one between $p(y)+2D$ and $p(y)+3D$. The $w$ contributions have total squared norm at most $C D\|w(0)\|^2\le C D b E$, by summing over the parallel lines and using the one-dimensional time trace bound from (2) at length $b$. The remaining term is the difference of two values of $\phi$. Replace each value by that at the nearest coarse vertex on the row. By (5) and the averaging over the end segments the error in squared norm is bounded by $C b^3 L E/D$. The coarse $\gamma$ terms cost the same by (3), each coarse vertex counting at most $C b^3/D$ times. For $\psi$ the two chosen coarse vertices lie on the same coarse column, by using the same transverse rounding convention for both. Their squared difference costs $C D/b$ times the sum of squared coarse differences along the column. Each column is used by at most $C b^2$ fine parameter positions and the endpoint weights sum to one. By (3) this costs $C b D E$. Consequently
$$
                 \sum_{j,y}|c_j(y)|^2\le C b^2 L^{1/2} E .          \tag{7}
$$
In (5) the required margins exist since $D/b\to\infty$. All surfaces are treated in their finite cover with the same estimates.

There is a row gradient subtraction $a'=a-d_x\varphi$ supported in a $C m$ neighbourhood of the sphere for which
$$
              \|a'\|^2\le C m^2 E+C m^{-1}\sum_{j,y}|c_j(y)|^2.    \tag{8}
$$
Here is the construction. In a chart let the primitive be the partial sum along the normal from the inner bank, starting at a common height sufficiently far inside for neighbouring columns. It is zero on the inner side and $c_j$ on the outer side. The normal residual vanishes and each tangential residual is a sum of $O(m)$ curls on the swept strip from the inner bank. Likewise $d_y c_j$ is a sum of $O(m)$ curls from bank to bank. The squared tangential residual summed over the window is bounded by $C m^2 E$ and $\sum |d_y c_j|^2\le C m E$ by Cauchy–Schwarz and multiplicity. Subtract from the primitive $c_j(y)$ times a height cutoff going from zero to one across the layer with both normal and tangential differences bounded by $C/m$. This gives (8) on the chart with primitive zero in both banks. Glue by a spatial partition on the fixed physical patches, constant on short normal neighbourhoods if desired. In an overlap, the difference of the adjusted primitives is zero on the inner side. Reach it along one chart's transverse columns, using the enlarged patches. Its squared norm on the overlap costs at most $C m^2$ times the two squared residual norms there. The partition differences are $O(1/m)$ or smaller, so the additional cost fits in (8). This argument uses the row only and permits arbitrary input gauges.

Use three frequency ranges of the spatial differential, writing $\kappa$ for the length of its symbol and $T=b L^{3/4}$. For $\kappa\le1/T$ every unit-norm cochain in the range has squared norm at most $C m/T$ on the support of $a'$. Indeed its restriction to each coordinate line is band limited in that coordinate. The squared supremum on the line is at most $C/T$ times its squared norm there, by Fourier Cauchy–Schwarz and the period count. Use lines transverse to each chart, including the zero mode. By duality, (7) and (8), this part of $\Pi_x a$ costs at most
$$
       C T^{-1}(m^3+b^2 L^{1/2})E\le C b L^{-1/4}E .
$$
For $\kappa\ge1/\sqrt{bm}$ use $\Pi_x a=\Pi_x w_{\rm spatial}(0)$ and the elementary time trace estimate at length $\sqrt{bm}$ on these modes. The time differences and the spatial differences in (2) give squared norm at most $C\sqrt{bm}\,E$.

For the intermediate frequencies group into dyadic shells with $\kappa\asymp D'^{-1}$, $\sqrt{bm}\lesssim D'\lesssim T$. A spatial transverse array $J$ of norm one on a shell is $d_x^*B_J$, $B_J=d_x\Delta_x^{-1}J$, with $\|B_J\|\le C D'$ and $\|\nabla B_J\|\le C$. In a spatial tube of width $r$ around the sphere, $m\le r\le D'$, their respective squared norms are at most $C rD'$ and $C r/D'$ by the same line estimate. Use the discrete Bianchi telescoping of [the aperture calculation](YM4_Aperture_Form.md#the-logarithmic-bound) with $\chi B_J$ on positive times. Take $\chi=1$ near the row opening through radius $C m$, zero outside $D'$, linear in the logarithm of the space-time distance to the sphere between these radii. The trace of the spatial curl is supported where $\chi=1$. Thus
$$
  |(J,a)|^2\le C E\sum_{t\ge0}
       \big(\|d_x^*(\chi B_J)(t+1)\|^2+
                      \|\partial_t(\chi B_J)(t)\|^2\big).
$$
On a dyadic shell of radius $r$, differences of $\chi$ cost $C/(r\log(D'/m))$. The space-time squared norm of $B_J$ is at most $C r^2D'$ there. Summation gives $C D'/\log(D'/m)$ for terms with a derivative on $\chi$. The others cost $C m^2/D'+C D'/\log^2(D'/m)$, summing $C r^2/D'$ times the squared cutoff. These bounds cover lattice shifts with the fixed margins. Since $\log(D'/m)\ge c L$ for large $b$ in the indicated range, the squared norm on each shell is bounded by $C E D'/L$. Orthogonal summation costs $C E T/L$, proving (6). This step uses neither an assumption of harmonic decay for the gauge parameter nor a choice of sphere radius.

## The actual minimisation current

Take $u^*$ a minimiser in (3) of the simultaneous calculation with the full row pinned and output $v$. It exists in finite dimension. Put $c=S_Rv$. The terminal chord force is $c$ by stationarity. The intermediate equations propagate it back by $P_l^{\rm t}$, so the only free boundary source at the initial row is a spatial array $J$ with
$$
 H_0 u^*_0-j=\delta_{t=0}J,\qquad
                   j=P_1^{\rm t}\cdots P_n^{\rm t}c.               \tag{9}
$$
When $d^*c=0$ the adjoints see none of the connector gradients. The previous current is again divergence free because exact gradients are carried to exact gradients. Thus $j$ is divergence free, $\|j\|\le C b^{-1}\|v\|$ by the norm estimate for the $T_l$, and $d_x^*J=0$ by (9). We use the bound
$$
                          \|J\|\le C b^{-1/2}\|v\|.               \tag{10}
$$
For the frequencies $\kappa\le b^{-1}$ pair (9) with an extension of the corresponding part of $J$ tapered linearly to zero through time width $b$ on both sides. Its norm is at most $C\sqrt b\|J_{\rm low}\|$ and its $H_0$ energy at most $C b^{-1}\|J_{\rm low}\|^2$ by the flat upper bound. The energy of $u^*_0$ is at most $C\|v\|^2$ by the zero trial on earlier grids. Cauchy–Schwarz gives (10) on this part.

For the remaining spatial frequencies extend the corresponding $J_{\rm high}$ by the minimum $H_0$-energy extension with that spatial trace. The extension is orthogonal in $H_0$ energy to $u^*_0$ since the latter has zero spatial trace. We can choose it with norm at most $C\sqrt b\|J_{\rm high}\|$. Indeed taper each momentum to zero in time over length comparable to $1/\kappa$ (at least one), giving trial energy $C\kappa |J(p)|^2$ per spatial frequency. Remove the full four-dimensional longitudinal projection from a minimiser. The remainder has norm squared at most $C\kappa^{-2}$ times this energy by the lower curl bound. Its spatial trace differs from $J(p)$ only by a spatial gradient, of length at most $C|J(p)|$ by the time trace inequality at length $1/\kappa$ applied to the remainder. Correct it by an exact space-time gradient with the scalar value at zero of size at most $C |J(p)|/\kappa$, tapered over the same length. The squared norm of the correction is at most $C |J(p)|^2/\kappa$. This verifies the claimed extension estimate for the translation-invariant leading Hessian including reached inputs. Pair with (9) to obtain (10) also for this part.

Finally, relaxing the row from $R$ to $B$ changes the minimum in (3) by the supremum of $2(J,a)-E$ over the zero-output variations used above, up to reversing their sign. This follows by expanding at the full-row minimiser and cancelling the free-coordinate terms. By (6) and (10) the linear form has squared dual norm at most $C L^{-1/4}\|v\|^2$. This proves (1).

The horizontal condition on the output in (1) is essential to this proof. It is imposed before selecting the local output directions, and no vanishing has been deduced for the change of conditional probabilities produced by moving the observation frames themselves.
