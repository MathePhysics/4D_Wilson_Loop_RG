# Integrating the tangential links in a Wilson strip

Use the actual periodic microscopic Wilson probability. The input on low frequencies is [the multiscale curvature estimate](../04-Wilson-RG/YM4_RG_Curvature.md). The unit is the initial mesh, $\beta=g_0^{-2}\asymp K$ and the metric on the compact simple Lie algebra is from the faithful Wilson trace. Use one coordinate direction as the normal, with rows $r=0,\ldots,m$ and the other three directions as a base torus $\mathcal Y$. The normal can be spatial. Take $2\le m\le(1+\log K)^A$ for fixed $A$. The period in sites is exponentially large in $K$. Constants may depend on the fixed physical period.

Let $U_y$ be the straight product through the strip from row zero to $m$ at $y$. Keep the tangential links $V^-$ and $V^+$ of the two end rows. Integrate **all** tangential links of rows $1,\ldots,m-1$ and all intermediate radial site frames. Write $J$ for minus the log of the conditional density of $U$ given the two end rows relative to product Haar. One may include the entire exterior of this strip at the same time, since given the two faces the other normal arc contributes an independent factor which cancels. Work before selection. The end data are link matrices in their given frames. All final scalar inequalities are gauge invariant.

Write $c_{\rm ad}$ for the positive constant with
$$
           \sum_a |[T_a,v]|^2=c_{\rm ad}|v|^2
$$
for an orthonormal basis. The Ricci form of one copy of the group is $c_{\rm ad}/4$ times the metric, since each curvature contribution in the bi-invariant metric is $|[T_a,v]|^2/4$. With $\cosh\theta(p)=1+\frac12\sum_{j=1}^3|e^{ip_j}-1|^2$ put
$$
       b_m=c_{\rm ad}\int_{[-\pi,\pi]^3}
           \frac{2}{e^{2m\theta(p)}-1}\,\frac{d^3p}{(2\pi)^3}.
$$
In particular $c m^{-3}\le b_m\le C m^{-3}$ by $\theta(p)\asymp|p|$, bounding below on $1/(2m)\le |p|\le 1/m$ and above by the integrable rescaling on $\mathbb R^3$.

The bound below for the conditional density at the realised fields is
$$
     \mathbb E\big[(\operatorname{Ric}+\nabla^2 J)(v,v)\big]
                      \ge (b_m-o(m^{-3}))\mathbb E\|v\|^2
                                   -O_D(K^{-D}).                    \tag{1}
$$
The field $v$ in left coordinates may be chosen after observing all links. Use any fixed polynomial bound $\sum_y h_y^2\le K^{A'}$ for a deterministic envelope $|v_y|\le h_y$. The last error is smaller than any fixed inverse power for this envelope. All norms on arrays are counting norms. The Hessian of $J$ alone need not have the displayed bound.

## A gauge identity with two boundary derivatives

Use radial gauge based at the minus end. The internal tangential links are $V_r(y,z)=P_r(y)V^{\rm orig}_r(y,z)P_r(z)^{-1}$, with $P_r$ the prefix to $r$. The end values are $V_0=V^-$, $V_m(y,z)=U_y V^+(y,z)U_z^{-1}$. Conditional on the end values and $U$, the integral has weight proportional to $\exp(-I)$ where
$$
 I=\frac{\beta}{2}\sum_{r=0}^{m-1}\sum_e \|V_{r+1}(e)-V_r(e)\|^2+
             \beta\sum_{r=1}^{m-1}\sum_{p\ \rm tangential}
                        (1-\operatorname{Re}\operatorname{tr}V_r(\partial p)).
$$
The first expression uses the exact chord identity. The radial changes are triangular in Haar variables and all free prefixes integrate to one.

Let $\mathcal W(V_0,V_m)$ be minus the log of this integral. Write $K_{ef}$ for the block of its **negative mixed** second derivative in the two endpoints in left link coordinates. This matrix is the conditional covariance of the two forces on the individual endpoint links, since their potentials have no common term for $m\ge2$. Set
$$
                   (D_r v)_{yz}=v_y-\operatorname{Ad}_{V_r(y,z)}v_z .
$$
Changing $U$ by $e^{tv}U$ changes $V_m$ by the endpoint site gauge. Applying the same gauge to $V_0$ and $V_m$ leaves $\mathcal W$ unchanged by changing the internal frames. Rotating the two faces by $e^{sv},e^{tv}$ therefore gives the value at $0,t-s$. Differentiate once in each parameter. The resulting exact identity is
$$
                   \nabla^2 J(v,v)=\langle D_0 v,K D_m v\rangle .  \tag{2}
$$
The variation of $U$ is a product geodesic. There is no derivative of an endpoint velocity in the mixed formula, even in a frame chosen using the base field, which is then held fixed.

## The mixed kernel after integration

A fixed power of $1+\log K$ is denoted by $P_K$ and can increase from line to line. Let $d$ be the unscaled base differential with counting adjoint, and $D^0$ its negative on site functions. The identity-field tangent operator on the internal layers is
$$
       \mathcal A= \Delta_{r,\rm Dir}+d^*d
$$
on tangential one-forms, with zero radial ends. Let $T_m=(\mathcal A^{-1})_{1,m-1}$ on the base. Its symbol is
$$
       T_m(p)= m^{-1}P_L(p)+
              \frac{\sinh\theta(p)}{\sinh(m\theta(p))}P_T(p),       \tag{3}
$$
where $P_L$ projects onto the direction of the gradient symbol and $P_T=1-P_L$. At zero the value is $m^{-1}1$. Solve the normal second difference with boundary data $0,1$ to get the value at layer 1. In particular $T_m D^0=m^{-1}D^0$ exactly. The operator $\mathcal A$ has lower bound $c m^{-2}$ and bounded finite-range rows. Conjugating by $e^{c\,{\rm dist}/m^2}$ with small $c$ and using the inverse identity gives $C m^2e^{-c\,{\rm dist}/m^2}$ for inverse entries, also on any principal restriction. Thus every fixed absolute moment of $T_m$ is at most $P_K$. The same proof on the cover permits replacing torus entries in a polynomial patch by cover entries with exponentially small error by periodising the inverse.

Take $s=\lfloor K^{1/2000}\rfloor$. For a specified base cube of side $s$ use a simultaneous frame on an enlargement of fixed multiple of $s$. On a good event throughout this enlargement all end links differ from identity by at most $s^4/\sqrt\beta$ in that frame. For now take the coordinate-tree gauge at the minus face, in which this follows by filling $O(s^2)$ plaquettes for each minus link and at most $m$ mixed plaquettes to reach each plus link. The gauge can be chosen from the endpoint data and $U$ alone. The proof applies also to the adjusted frames below.

For $e$ in the cube, on a local event of probability $1-O_D(K^{-D})$ for every $D$,
$$
      \sum_{f:\,{\rm dist}(e,f)\le K^3}
          \|K_{ef}/\beta-T_m(e,f)\|\le K^{-1/4}.                  \tag{4}
$$
For entries leaving the common frame neighbourhood the comparison means the sum of the two absolute norms. The complementary tail will be bounded simultaneously on the whole period.

By the microscopic plaquette estimate, except with superpolynomially small probability all mixed and tangential plaquettes on the enlarged patch are at most $CB/\sqrt\beta$ from identity, with $B$ as in the curvature note. The whole array in radial gauge is then close there by the same radial sum. One can require conditional failure at most $K^{-100}$ given the endpoints and $U$ on the local good event, by Markov's inequality and the unchanged unconditional marginal. This is a per-patch estimate.

Let $z_{r,e}=\sqrt\beta\operatorname{Log} V_r(e)$ in the local frame, with the smooth local convention as before. At any specified internal link on the enlargement away from its edge, the log derivative of the action divided by $\sqrt\beta$ is
$$
              (\mathcal A z)_{r,e}
               -1_{r=1}z_{0,e}-1_{r=m-1}z_{m,e}
                                  +O(C s^8/\sqrt\beta)             \tag{5}
$$
on local success, by Taylor expansion and finite row degree. Here the derivative is of $I$, the negative log weight. The end forces divided by $\sqrt\beta$ similarly give $z_{0,e}-z_{1,e}$ and $z_{m,e}-z_{m-1,e}$. The derivative of the clipped variable in its own left direction divided by $\sqrt\beta$ is the identity up to $C s^4/\sqrt\beta$. All quantities are bounded by polynomials on the exceptional part.

For a right-end force $Q_f$ divided by $\sqrt\beta$ with $\operatorname{dist}(e,f)<s/10$, apply conditional integration by parts at the internal links to its centred version. In the enlargement this gives the equation for $\operatorname{Cov}(z,Q_f)$ with left side $\mathcal A$ on the first index. The right side is $-1_{r=m-1}1_{e'=f}$ times the colour identity at $(r,e')$, up to $C s^{12}/\sqrt\beta+O(K^{-90})$. This follows by differentiating the right-end force and taking its conditional mean. Solve on a principal restriction with boundary at a distance comparable to $s$ from the smaller cube. The boundary term costs $P_K K^C e^{-cs/m^2}$ by exponential decay and polynomial bounds on the clipped variables. Use (5) in the left-end force to get the corresponding entry of $T_m$ up to $P_K s^{12}/\sqrt\beta+O(K^{-80})$. There are $O(s^3)$ nearby terms. The rest of (4) follows by the separation argument below.

### Distant entries

Use two independent interior copies given the same faces and $U$. Their individual unconditioned marginals are the original Wilson law in these coordinates. In a square shell in the three base coordinates, including all normal layers, require both copies of each internal link and the common $V_m(e)$ to lie in the log ball of radius $\lambda=c_0m^{-4}$ about $V_0(e)$. Also require the minus-face plaquettes there to have chord defect at most $\lambda$. Use a fixed two-site margin for plaquettes and endpoints. Failure implies a plaquette in one of the original marginals has chord defect at least $c\lambda/m$ by telescoping the mixed plaquettes. This is a criterion using product balls at the variable links and fixed conditions at the banks.

Integrate the variables in the middle third of a passing shell with fixed outer and inner configurations in their log balls. In coordinates $V_r(e)=e^{a_r(e)}V_0(e)$ the Hessian on this product, including the Haar term, has lower bound $c\beta/m^2$ and finite-range row bound $C\beta$. Indeed the radial part gives the Dirichlet difference in $r$ up to a perturbation of size $C\beta\lambda$ per row. The tangential terms are squared chords with a positive first-derivative square and a remainder of size at most $C\beta\lambda$ per row by the plaquette bound. There is no need to put all of $V_0$ on the shell near identity in a single frame. The Haar Hessian is bounded. The estimates hold with the inner edge data of either copy and the outer edge data of either copy, and under convex combinations of the corresponding end potentials.

For a shell of thickness $l$, the ratio of the two middle integrals to the two with the inner ends exchanged has log bounded by $C K^C e^{-cl/m^2}$ for the polynomial-sized shells used here. Interpolate the two end potentials separately. The mixed derivative of the log integral is the covariance of their changes. Their gradients are polynomially bounded on separated boundary layers. Apply the weighted Neumann argument of [the grid proof](../07-Grids-and-energy/YM4_Grid_Screening.md) with exponent $c/m^2$: the Hessian perturbation by exponential conjugation has norm at most $C\beta c/m^2$. This argument does not differentiate a shell indicator.

For distances from $s/10$ through $K^3$ take a single shell about $e$ of radii and thickness small fixed fractions of $s$, disjoint from both forces. By the polynomial-patch estimates the joint failure probability is smaller than every power of $K^{-1}$. For distances beyond $K^3$ take $\lfloor K\rfloor$ disjoint candidate shells with gaps, each of thickness $K^{3/2}$, inside radius $K^3/2$. The probability of no joint success is at most
$$
               \exp(-c K^2/m^{10}+O(K\log K)).
$$
Indeed at least half the failing witnesses can be taken from one of the two marginals. Sum over their choices at polynomial cost per shell and apply the [microscopic chessboard estimate](../../../FIXED_VOLUME_FLUX.md) as in [the shrinking threshold argument](../07-Grids-and-energy/YM4_Grid_Scales.md#allowing-a-power-of-the-cutoff-in-grid-screening), with price $c\beta(\lambda/m)^2$ per specified plaquette. This dominates the logarithmic allowance.

Write the conditional covariance as half the mean product of the differences of the two forces. Exchanging the interiors changes the sign of this product. Select the first passing shell; the preceding failures are symmetric in the two copies and are disjoint from its middle, so are preserved by the exchange. The log ratio and the two failure bounds therefore give bounds on the **expected absolute conditional covariance**, multiplying by at most polynomial force suprema. The near shell suffices after summing a polynomial neighbourhood, by Markov's inequality, to finish (4). The larger construction costs $o(e^{-C K})$ for every fixed $C$. Even summing over the whole torus of pairs, the contribution of the tail beyond $K^3$ has expected absolute sum $o(e^{-C K})$ for every fixed $C$.

Throughout the subsequent local estimates a sum over the array may discard a specified cube's bad event if the summand is bounded by a polynomial times the sum of $h_y^2$ in a polynomial enlargement. After averaging, sum the deterministic envelopes with their polynomial multiplicities. In particular for pairs at distance at most $K^3$ use $2h_y h_z\le h_y^2+h_z^2$ with the crude $C\beta^2$ bound on an individual force covariance. No simultaneous success on the entire base is used.

## A common local frame on the two faces

Use fixed nested base boxes of radii comparable with $s$, with enough spare margins below for all convolutions and cutoffs. The initial frame at the minus face is a coordinate tree, extended along the normal by the radial prefixes. On the original lattice these are common root paths of length $O(s+m)$. In this frame let $a_\pm=\sqrt\beta\operatorname{Log}V_{0,m}$ on the two faces. Write $C_\pm$ for the actual rooted scaled tangential plaquettes there and set
$$
   C=(C_-+C_+)/2,\qquad
   B_e=\sum_{r=0}^{m-1}F_{r,\perp e}.
$$
Here $F_{r,\perp e}$ is the scaled mixed plaquette from layer $r$ to $r+1$ over $e$, in that same frame. In this note $B_e$ is a one-form; the scalar logarithmic allowance in the curvature note will be absorbed into $P_K$. With $a=(a_-+a_+)/2$,
$$
           d a=C+O(P_Ks^4/\sqrt\beta),\qquad
           a_+-a_-=B+O(P_Ks^4/\sqrt\beta) .                      \tag{6}
$$
This follows by expanding only the bounded-length product for a plaquette and using radial telescoping. The second reading is used for estimates. The actual frame constructed next requires only the two ends and $U$.

Take the scalar three-dimensional lattice Green function $G_3$, with $k$-th differences bounded by $C_k(1+|x|)^{-1-k}$ by the dyadic argument of the curvature estimate. Let $G_s=\chi(\cdot/s)G_3$ equal $G_3$ near zero and supported within distance $s$. Take
$$
                   P=G_s*C,\qquad A=d^*P .
$$
On all the required sites, off a set of probability smaller than any inverse power, for $\nu=1/100$,
$$
   |P|\le C s^{1/2+\nu},\qquad |A|\le C s^\nu,\qquad
                      |d(a-A)|\le C s^{-3/2+\nu}.                 \tag{7}
$$
Indeed the $\ell^1,\ell^2$ norms of the two kernels for $P,A$ are bounded respectively by $(C s^2,C\sqrt s)$ and $(C s,C)$. The error kernel $\Delta G_s-\delta_0$ has norms at most $C,Cs^{-3/2}$. Apply (5) of [the curvature estimate](../04-Wilson-RG/YM4_RG_Curvature.md) with sufficiently high fixed moments and use the polynomial site count. Its $\epsilon_K$ is at most $s^{-23}$ at late cutoffs. Finally $d d^* P=\Delta P-d^*dP$ and $dC=O(P_Ks^4/\sqrt\beta)$ by (6). Thus even the crude bound $C s^2$ on convolution with $G_s$ suffices for the last error.

On the smaller box take $h$ to be the primitive of $a-A$ along coordinate paths. The error in $d h=a-A$ costs at most $C s$ times the last bound of (7): moving a single edge past the ordered path uses only $O(s)$ plaquettes. We have $|h|\le C P_K s^3$. Make the same gauge change $\exp(h/\sqrt\beta)$ at each height. Its first-order contribution to either end log is $-d h$. Products in this change have scaled Taylor error at most $C P_K s^6/\sqrt\beta$. In the adjusted frame,
$$
       \sqrt\beta\operatorname{Log}V_{0,m}
                = A\mp B/2+O(s^{-1/2+2\nu}).                     \tag{8}
$$
The fields $A,B$ on the right are still the linear readings in the initial frame. This verifies the end-link assumption of (4), including measurability of the frame given the banks and $U$. Covectors and site vectors in (2) transform at the starting sites. No derivative acts on the frame prescription.

## The averaged zeroth order term

For a constant Lie vector $v$ use the quadratic density
$$
  v^{\rm t} D(x) v=
        \sum_{j=1}^3\left[
   \langle[A_{xj},v],(T_m[A,v])_{xj}\rangle
      -\tfrac14\langle[B_{xj},v],(T_m[B,v])_{xj}\rangle\right].      \tag{9}
$$
Use the symmetric matrix of this expression. In applying it on a patch use $T_m$ only within distance $s/20$ and the specified frames on the enlarged patch. Removing the rest of the kernel has negligible cost by (3). The matrices in this paragraph act on colour, unlike the link operators $D_r$.

Let $w$ be a deterministic nonnegative weight on the patch, $\sum w=1$, $\|w\|_\infty\le C s^{-3}$. Then off an exceptional set of probability smaller than every inverse power for that weight,
$$
    \left\|\sum_x w(x)D(x)-(b_m-c_{\rm ad}/4)1\right\|
                                           \le C s^{-1/5}.          \tag{10}
$$
Here is the concentration argument. For one unit $v$, the left reading of (9) averaged by $w$ is $F^{\rm t}TF$ in the plaquette array. The map from this array to $A$ has operator norm at most $Cs$ and row second norms at most $C$ on $O(s^3)$ sites. The map to $B$ has both bounds at most $C m$. The kernel $T_m$ has absolute row and column sums $P_K$. Thus
$$
             M_1\le P_Ks^2,\qquad
             \|T\|_{\rm HS}\le P_Ks^{-1/2}.
$$
For the first estimate sum absolute values using the row first norms of the maps and $\sum w=1$. For the second use the Hilbert–Schmidt norm $P_K s^{3/2}$ of one map and the operator norm of the other, with the $C s^{-3}$ factor in between. Symmetrise the resulting matrix. Apply the improved (4) of the curvature estimate and $M_2\le M_1$. This gives concentration to $s^{-1/5}$ about the trace in that formula. A fixed basis and its pairwise sums suffice for all matrix entries.

We evaluate the trace using the actual leading coefficient of the interacting integration identity, $\mathcal K=d_4\Delta_4^{-1}d_4^*$. No change of measure is involved. First remove the cutoff on the three-dimensional kernel $d^*G_s$ in evaluating the trace. Its missing squared $\ell^2$ mass is $O(1/s)$ by the derivative bound, including the difference of the cutoff. Since $\|\mathcal K\|\le1$, the cost in the trace is at most $P_K s^{-1/2}$ by Cauchy–Schwarz on the rows. Restore the tail of $T_m$ on the cover as well. The result is translation invariant and does not use the shape of the weight.

In Fourier variables let $q$ be the normal frequency, $p$ the three base frequencies, and $\lambda=\sum_{j=1}^3|e^{ip_j}-1|^2$. In the contraction with $\mathcal K$, the two-form coefficient $d_4$ takes an input one-form to the vector of signed plaquette differences. For the tangential curl followed by $d^*\Delta_3^{-1}$ the resulting map is $P_T$ on the tangential input, zero on its normal component. For the sum of mixed plaquettes the map is
$$
       (e^{imq}-1)v_{\rm tan}
           -\Bigl(\sum_{r=0}^{m-1}e^{irq}\Bigr)d(p)v_{\rm normal}.
$$
Here $v$ denotes an input one-form to the symbol. The longitudinal contraction of this map with its adjoint divided by $\lambda+|e^{iq}-1|^2$ is $|\sum_{r<m}e^{irq}|^2 P_L$. Integrating $q$ gives $m P_L$. For the transverse part, the combination of the average of the two end curls in $A$ and minus one quarter of the difference square in $B$ gives
$$
     \frac{|1+e^{imq}|^2-|e^{imq}-1|^2}{4(\lambda+|e^{iq}-1|^2)}
                 P_T=\frac{\cos(mq)}{\lambda+|e^{iq}-1|^2}P_T .
$$
Its $q$ integral is $e^{-m\theta}/(2\sinh\theta)$ by the one-dimensional difference equation. The excluded zero $p$ has zero integration measure. The colour contraction gives $c_{\rm ad}$, and (3) has rank two in the transverse component and rank one in the longitudinal one. The total is
$$
      c_{\rm ad}\int\left[\frac{2}{e^{2m\theta}-1}-\frac14\right]
                                                \frac{d^3p}{(2\pi)^3}.
$$
This proves (10). In particular the negative term is exactly the one cancelled by the Ricci form. Retaining only the plaquette matrix norm would miss this cancellation.

## Summing the patches without a large localisation error

Take a nonnegative partition of unity $\chi$ on the base in boxes of scale $s$, with bounded overlap on the fixed enlargements above, $|\partial\chi|\le C/s$ and $\sum\chi\asymp s^3$ for each member. Such a partition is obtained from translates of one smooth bump on a grid of comparable spacings, dividing by their sum. Use $\chi_e=\chi(x)$ for the positive link starting at $x$. Call a patch good if (4), (7), (8), (10) with $w=\chi/\sum\chi$, and the stated local bounds on the enlarged regions hold. For the nearby entries of (4) use also the pointwise bound proved there, so the column sums of those errors are at most $K^{-1/4}$ as well. For larger distances $s/10$ through $K^3$ use the absolute covariance estimate in the proof of (4) before taking any frame. In expected pairings these distances and the tail beyond $K^3$ cost $O_D(K^{-D})$, by increasing the exception powers first. The contribution of a bad patch within the shorter range has the same bound **after summation** by the envelope argument there.

In a good patch write $v$ in its adjusted frames. Use $\partial v=D^0 v$, $X_- = A-B/2$, $X_+=A+B/2$, and
$$
     [X,v]_{\to,e}=[X_e,v_{e_+}],\qquad
     B_\pm=\sqrt\beta\,\partial v-[X_\pm,v]_\to .
$$
Here $B_\pm$ are auxiliary one-forms distinct from $B$. Let $V_*$ and $G_*$ be the second norms of $v$ and $\sqrt\beta\,\partial v$ on the enlarged patch, respectively. In sums inside this patch one may cut the kernel off past $s/20$ or restore it on zero extensions with negligible error in expectation. Indeed $T_m$ has exponentially small tails there with rate $c/m^2$, and the partition has spare margins. When using exact differential identities extend $v$ on the enlarged patch by zero and likewise the other local fields. Differences of the extension outside the margins enter only against these tails.

From (8), $\sqrt\beta D_{0,m}v=B_{\mp}+O(s^{-1/2+3\nu}|v_{e_+}|)$ with the minus sign used at zero and the plus sign at $m$. Replacing the part of (2) weighted by $\chi$ on the first link index by
$$
                           (\chi B_-,T_m B_+)
$$
costs at most $C P_K s^{-1/2+6\nu}(G_*^2+V_*^2)$ on the near part. This follows by the row and column bounds, $|X_\pm|\le C s^{2\nu}$, and the local expansions. In particular the metric error multiplies the **covariant differences**, not the bare endpoint vectors with a full factor $\beta$.

The terms quadratic in $\partial v$ in this new expression are exactly
$$
                      (\beta/m)\sum_e\chi_e|\partial v_e|^2
$$
by (3). There has been no multiplication of $v$ by a cutoff inside this differential. The two linear terms are
$$
   -\frac{2\sqrt\beta}{m}(\chi\partial v,[A,v]_\to)
       -\sqrt\beta\,(\chi\partial v,(T_m-m^{-1}1)[X_+,v]_\to).
$$
For the first one, $\langle\partial v_e,[A_e,v_{e_+}]\rangle$ is the pairing of $A_e$ with $[v_{e_+},v_{e_-}]$. Move $d^*$ in $A=d^*P$ onto this bracket with its cutoff. The curl of the bracket has size at most a constant times the sum of the squared differences around the plaquette: subtract one common vertex value from all four entries, since the linear terms telescope. A derivative of the cutoff leaves at most $C s^{-1} |v_{e_-}||\partial v_e|$. By (7) the absolute cost is at most
$$
         \frac{C s^{1/2+\nu}}{m}\left(\beta^{-1/2}G_*^2+
                                                 s^{-1}V_*G_*\right).
$$
For the other term put $T'=T_m-m^{-1}1$, with $\partial^*T'=0$. Summation over the first index eliminates the part with $\chi$ taken at the vertex instead of the link in the adjoint difference. The remaining coefficient is $O(1/s)$ times the kernel. In each scalar product with $v_x$ subtract $v_x$ from $v_{f_+}$ in $[X_{+,f},v_{f_+}]$ by skewness. Bound this difference by the sum of gradients along a coordinate path from $x$ to $f_+$. Cauchy–Schwarz at a fixed displacement and the absolute kernel moments give a cost at most $C P_K s^{-1+2\nu}G_* V_*$. This use of skewness prevents a term of order $\sqrt\beta/s$ multiplying $V_*^2$.

In the quadratic terms in $X_\pm$ replace the vectors on the two links by the vector at the initial site of the first link. By the same path argument this costs $C P_K s^{4\nu}\beta^{-1/2}G_* V_*$. The mixed $A,B$ contributions cancel on interchanging the two links except for the changes of weight and vector, by symmetry of $T_m$. Their cost is bounded by $C P_K s^{4\nu}(s^{-1}V_*^2+\beta^{-1/2}G_* V_*)$. What remains is $\sum_x\chi(x)v_x^{\rm t}D(x)v_x$. In this sum and in $\sum_x\chi(x)|v_x|^2$ replace $v$ by its mean on the box of the patch. The error is at most $C P_K s^{1+4\nu}\beta^{-1/2}G_* V_*$ by the elementary Poincaré bound on the box and $\|D(x)\|\le C P_K s^{4\nu}$. Apply (10) to the constant and restore the squared norm. Thus the lower bound on a good patch is
$$
   \frac{\beta}{m}\sum_e\chi_e|\partial v_e|^2+
        (b_m-c_{\rm ad}/4)\sum_x\chi(x)|v_x|^2
              - C P_K s^{-1/5}(V_*^2+G_*^2),                      \tag{11}
$$
apart from the negligible summed tails.

Finally let $G_\chi^2$ be the sum of the weighted $\beta|\partial v|^2$ over good patches, each in its own frame. We have
$$
   \mathbb E\sum_{\rm good}G_*^2
      \le C\,\mathbb E(G_\chi^2+s^{4\nu}\|v\|^2)+O_D(K^{-D}).
$$
Indeed pass first to the invariant quantity $\beta|D_0v|^2$ on each enlarged good patch with error $C s^{4\nu}|v_{e_+}|^2$ and a constant factor. Sum by bounded overlap, resolve it by the original partition, charge the bad part by the deterministic envelopes and reverse the estimate on the good part. Also $\sum V_*^2\le C\|v\|^2$. Since $P_K s^{-1/5+4\nu}=o(m^{-3})$, the errors in (11) are absorbed leaving at least $(2m)^{-1}\mathbb E G_\chi^2$ in addition to (1). The sum of the zeroth order term uses $\sum\chi=1$, and the product Ricci form cancels $-c_{\rm ad}/4$ exactly. This proves (1).
