# The coherent response with Core's exact average

Work with the actual microscopic periodic Wilson probability $\mu$, at bare strength $\beta\asymp K$. Let $U$ be the incoming field and
$$
                 Y=M^n(U),\qquad b=L^n\longrightarrow\infty,
                         \qquad b\le K^{\epsilon}
$$
for sufficiently small fixed $\epsilon>0$. This is the deterministic [average on all gauge fields in Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1017). There is no noise step. The statement concerns its exact joint law with the input. In particular we do not replace a labelled output after an operation by this bare iterate. The [density of an order](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12839) has additional data and the operation can change fields.

Use the raw observations $R$ of the whole band $|t|\le m$ in input sites and $B$ of its two sides outside the spherical opening of half-width $3m$, with $1\le m\le\sqrt b$. The zero rows are aligned and the sphere is fixed in physical units in the periodic chart. Write $P_{R,Y},P_{B,Y}$ for orthogonal predictions. There are gauge-equivariant local tangent fields $a_R,a_B$ on the input, zero on the respective pins, with
$$
       d M^n(a_R)=d M^n(a_B)=\eta\, v,\qquad
                  \mathbb E_\mu\|\eta v\|^2\le C,                  \tag{1}
$$
where $\eta$ is a smooth local cutoff equal to one except with probability smaller than every inverse power, and $v$ is determined by $B,Y$. Off the smooth branch the velocities are zero on an open neighbourhood of every affected nonsmooth decision. For the invariant real observable $A_R=-\operatorname{div}_{\mu}a_R$ one has
$$
                \|(P_{R,Y}-P_{B,Y}) A_R\|_2^2\ge c\beta.          \tag{2}
$$
All probability comparisons in this proof use the full original Wilson density. This is a weak form of the loss in [the noisy comparison](../08-Currents-and-forces/YM4_RG_Coherent_Force.md), requiring no smooth density assumption on a deterministic pushforward. The leading output profile will be an ordinary divergence-free cochain in the common frames. The vector probes and the scalar observable used in (2) are adapted to the short scales. Equation (2) is not a lower bound for a fixed distant packet.

## The two linear maps in Core

Take unit fine spacing and use link angles. Denote by $P$ the full differential of $M^n$ at identity. By [the relative average and the site factor](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1206) and the [higher averages](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1301),
$$
   Pu=Q_b u+D^0 C_b(u),\qquad
   C_b(u)(y)=\sum_{j=0}^{n-1} c_L(Q_{L^j}u)(y),                    \tag{3}
$$
where $D^0$ is initial minus final site value, $Q_1=1$, and $c_L$ takes the mean of the link sums on the coordinate-order paths from the centre to all sites in the centred $L$-block. The site $y$ is on the last grid. In these units [the momentum-space proposition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1544) reads
$$
           (Q_r u)_\mu(y)=r^{-4}\sum_{k\in I_r^4}
                              \sum_{j=0}^{r-1}u_\mu(y+k+j\hat\mu).
$$
There is a factor $r$ converting a physical output form into a link angle. $Q_r$ carries gradients to gradients of block means. In contrast, $P$ carries a gradient to the gradient of the scalar **restricted to the final vertices**, by [covariance of $M$](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1063). In (3) every earlier site change is restricted in subsequent steps. $C_b(u)(y)$ uses only internal links of the centred $b$-block at $y$. The sum of the absolute coefficients there is at most $C_L b$ by the geometric sum. This is the distinction about endpoint factors in [the variational dictionary](../../../MULTISCALE_VARIATIONAL_PROBLEM.tex#L779).

### Realising a prescribed site rotation without changing the measured row

There is a linear lift $J$ of site fields $\theta$ of the final grid such that
$$
  (J\theta)|_R=0,\qquad Q_b J\theta=0,\qquad
     C_b(J\theta)=\theta,\qquad
                   \|d J\theta\|^2\le C n^{-1}\|\theta\|^2.       \tag{4}
$$
Each site's contribution is internal to its own block. We prove this from the paths in Core.

At a final vertex translated to zero take $r=L^j$ with $b^{2/3}\le r\le b^{5/6}$. On positive temporal links only put
$$
     u_t(x,t)=r^{-1}g(t/r)\big[\chi(x/r)-\lambda_r h(x/b)\big].
$$
Here $x$ has three components. Use a nonnegative smooth $g$ supported in $(3/5,4/5)$ positive on a smaller interval, a smooth nonnegative $\chi$ equal to one on $[-1,1]^3$ supported in $(-2,2)^3$, and a fixed nonnegative smooth spatial bump $h$ of positive integral in the interior of the centred unit cube away from zero. Set $\lambda_r$ by zero sum of the spatial bracket, so $\lambda_r\le C(r/b)^3$. The time supports avoid $R$, are disjoint for distinct $j$, and are contained in the block. Only temporal curls can occur and they differentiate the spatial bracket. Thus $\|du\|^2\le C$ uniformly. The final $Q_bu$ is exactly zero by the spatial sum in (3).

The positive term of this field contributes at least a constant to $c_L(Q_r u)(0)$. For the temporal step from zero to $r$, the number of translated straight segments using an edge at a time $t$ in the chosen subinterval is at least $c r$ in the temporal coordinate. The spatial average at zero is one. In the connector average take the path with temporal offset $+1$ and all other offsets zero, which has fixed weight depending only on $L$. The opposite step ending at zero cannot reach this subinterval. All remaining reflected pairs of paths and all other summands of (3) have nonnegative combined contribution from the positive term. In detail, at spacing $d=L^k$ the temporal convolution kernel of a positive step starting at $a d$, $a\ge0$, is triangular about $a d+(d-1)/2$. Its reflection for the corresponding negative step is centred at $-a d-(d+1)/2$. At positive fine times the former weight is at least the latter. Spatial averages match for reflected coordinate orders by [the path definition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L933). The negative spatial correction changes the site factor by at most $C b\lambda_r/r=o(1)$ by the absolute coefficient bound of (3). Thus $C_b(u)$ at this site is bounded below by $c_L>0$ and is zero at all other final sites. Divide by the actual coefficient and average over these $\asymp n$ choices of $j$. The temporal curl supports are disjoint, and the spatial cutoffs leave room for neighbouring sites. Sum over sites and colours to prove (4).

### Lifting an output cochain with bounded cost

There is also a local linear map $H$ with
$$
                   (Hv)|_R=0,\quad PHv=v,\quad
                           \|dHv\|^2\le C\|v\|^2.                 \tag{5}
$$
First lift just $Q_b$. For an output edge in direction $\mu$, use fine links of this direction with a product bump of height $C/b$. In the three transverse coordinates use fixed smooth shapes in a centred block, scaled by $b$ and normalised to discrete mean one. When time is transverse use a shape supported at a displacement between $b/5$ and $b/3$ from the block centre. In the longitudinal coordinate centre at $(b-1)/2$ relative to the starting vertex. Use an even combination of two smooth bumps supported within distance $b/5$ of that centre. Choose coefficients so that the discrete mean with denominator $b$ is one and the first absolute moment about the centre is zero. Two shapes with distinct ratios of those moments give uniformly bounded coefficients by rescaling and Riemann sums. The sign change here is allowed for tangent vectors. The weights of $Q_b$ along this coordinate are triangular hats. The two neighbouring hats therefore give zero and the designated hat gives one after the $1/b$ scaling. This also works for the temporal direction, where the support around the coarse midpoint avoids the band. The resulting lift $H'$ has differences $O(b^{-2})$ on $O(b^4)$ sites per unit input with bounded overlap, and $\|C_b H'v\|\le C\|v\|$ by (3). Take $H=H'-J C_b H'$. This proves (5) with support at most a fixed number of final mesh units from the original edges.


## Two costs and a row functional

Use a patch about the north pole with normal a coordinate direction, $z$ the height from the pole, $x$ the two spatial tangent coordinates. In this section evaluate smooth functions in **output** units, using the appropriate inputs divided by $b$ at the fine grid. Put
$$
    H_*= \sqrt n,\qquad D=\alpha H_*,\qquad P_* = b,\qquad A=P_*^2 ,
$$
with $\alpha$ small and fixed. The normal coordinate of the sphere differs from the pole height by $o(1)$ in fine units over any fixed multiple of this patch, by the exponential physical scale. The offsets from lattice rounding may be kept in all profiles. Thus a jump between the two fine heights straddling zero lies in the opening, also if the pole is itself on a layer.

Use the smooth step $F$ and the zero-sum time profile $\rho(t/T)$ of [the coherent comparison](../08-Currents-and-forces/YM4_RG_Coherent_Force.md#a-smooth-output-and-an-input-jump), identically one near $t=0$, with $T$ fixed large after $\alpha$. Take $h_*(x)=h_0(x/P_*)$ with a nonnegative bump equal to one on a central square and supported in a larger one. Write $\Theta(z)=D F(z/D)$ and $k(z)=\Theta(z)-D1_{z>0}$. Take the real scalar output shape $v_*$ to have spatial normal component $\rho(t/T) h_*(x)d_z\Theta$, other spatial components zero, and temporal component given by the compact time primitive to make $d^*v_*=0$. Use output differences here. As in (3) of that comparison,
$$
           \|v_*\|^2\asymp A D T,\qquad
                      \|(v_*)_t\|^2\le C A T^3/D .
$$
On the input use the spatial field with the following components and zero temporal one:
$$
 w_z=\rho(t/T) h_*(x)d_z\Theta,\qquad
 w_i=\rho(t/T)(d_i h_*)(x)k(z),\qquad i=1,2 .
$$
The differences in this formula are over fine links. Set $\phi=-h_*k$ in the measured time interval, zero off it. On the raw banks $w+d\phi=0$ by construction. The temporal curl of $w$ has squared norm at most $C(A D+D^3)/T$. The only remaining spatial curl is from the jump, on a single fine height, with size bounded by $C D/(b P_*)$. Its squared cost is at most $C b T D^2=o(A D)$ for fixed $T,\alpha$. All support fits a box of polynomial side in $b$.

By (3), $P$ has range $O(b)$ in input units and absolute row sum $C b$. It reproduces a constant times $b$. Thus
$$
                     \|Pw-v_*\|^2\le C A D/T
$$
for late cutoffs. Indeed the smooth normal part has differences $O(b^{-2}(1/T+1/D+1/P_*))$. The tangential part can be bounded in supremum by $C D/(bP_*)$ even across the jump. Use the count $C A D T$ of affected output sites, and the estimate on $(v_*)_t$. With $d$ terminal minus initial on scalars and $D^0=-d$, take
$$
       u_B=w+d\phi+J(\phi|_{\Lambda_b})+H(v_*-Pw),\qquad
                                  u_R=Hv_* .
$$
Equations (3)–(5) give $P u_B=P u_R=v_*$, zero variation of the corresponding pins, and
$$
        \|du_B\|^2\le C(\alpha^2+T^{-1})A D,\qquad
                                 \|du_R\|^2\le C A D T .           \tag{6}
$$
Here only zero-time sites enter the restriction of $\phi$, and $\|\phi|_{\Lambda_b}\|^2\le C A D^3$.

On the output zero row use the current $c$ with only normal component $h_*(x)d_z[H_*G(z/H_*)]$, using the smooth step with derivative one near zero of [the same comparison](../08-Currents-and-forces/YM4_RG_Coherent_Force.md#a-smooth-output-and-an-input-jump). We have
$$
    (c,v_*)\ge c_1 A D,\qquad
               \|c\|+\sqrt n\|d_x^*c\|\le C\sqrt{A H_*}.           \tag{7}
$$
In the spatial differential $d_x^*$ here all three spatial coordinates are used. For every cochain $u$ with spatial row zero, $(c,P u)$ is bounded by $C\sqrt{A H_*}\|du\|$ on a fixed enlargement of the support in four dimensions. To verify this, fix temporal gauge from the zero row within the box. Equivariance preserves the specified output row. The spatial components of the gauged $u$ are partial sums of temporal curls. The straight-average terms satisfy
$$
           \sum_{r=1,L,\ldots,b}\|Q_r u\|^2_{|t|\le C_L r}
                    \le C \sum_{t,x}\frac{|u(x,t)|^2}{(1+|t|)^2}
                    \le C\|du\|^2
$$
on these neighbourhoods. Indeed $Q_r$ has norm at most $1/r$ and range $O(r)$, and the last inequality is the one-dimensional Hardy bound. The restriction to the final sites in each term of $C_b$ costs a bounded factor and summing over $n$ terms costs $\sqrt n$ in norm. Use (7). This proof uses the curls only on a box extending by a fixed number of output units, since all paths and temporal primitives fit there.

By finite-dimensional orthogonal extension on the space of curls of zero-row variations, there is a real plaquette array $p$ in this box and a real spatial row array $j$ with
$$
       (c,Pu)-(j,u|_{\rm row})=(p,du)\quad\text{for all }u,\qquad
                                \|p\|\le C\sqrt{A H_*}.            \tag{8}
$$
Indeed first represent the bounded functional on that curl space and extend its representing vector by orthogonality. The remaining functional annihilates the kernel of row restriction. The array $j$ has polynomial size in $b$ by this identity and the row bounds on $P,d$. This is the reason a single thin straight input path is not needed as an estimator of the final link.


## Returning to the microscopic probability

We give the details for a sufficiently small fixed $\epsilon$ in the mesh ratio. All factors denoted $b^C$ are fixed powers, depending on $L,G$ and the finitely many differentiations, chosen before $\epsilon$. The patch, its fixed enlargements and all paths used below have polynomial counts in $b$. They fit in the domain of [the actual curvature moment identity](../04-Wilson-RG/YM4_RG_Curvature.md), whose radius is of order $K^{1/80}$. Work with an extra fixed margin of final blocks for every output touched.

Choose a final vertex $o$ at time zero in the bank outside the supports of the variations and the correction links below, at distance polynomial in $b$. Use an observed fine plaquette there for a unit-ball colour $q$ at $o$, taking a smooth clipped logarithm, multiplying by $\sqrt\beta$ and applying $z\mapsto z/(1+|z|^2)^{1/2}$. Then $\mathbb E|q|^2\ge c>0$ by the second and fourth moments in (3), (5) of the curvature calculation. Indeed the second moment before the last clipping has a strictly positive limit by the nonzero diagonal of $d\Delta^{-1}d^*$ and the fourth moment is bounded. Cauchy–Schwarz on $|z|^2$ gives the claim. The colour transforms by the adjoint at $o$. Its derivative is zero along the varied links because of the choice of the plaquette.

Choose output frames from coordinate paths of $Y$ from $o$. Extend to input frames by paths internal to the corresponding $b$-blocks from these output sites. Thus the frames agree at all coarse sites. Use a smooth product cutoff $\eta$, equal to one for plaquette defects at most $K^{-1/4}$ and zero by $2K^{-1/4}$, in the enlarged patch. Use smooth squared chord cutoffs. The support with a margin is inside the smooth branches of every affected average. In fact initial tree returns give a bound $b^C K^{-1/4}$ on the links by local fillings. Each level has bounded local first and second derivatives on a fixed small chart and coincides with identity at identity. Iteration for $n$ steps therefore changes these allowances by at most a fixed power of $b$, including for the frames made with $Y$. This also follows from the higher-order estimates of Core since $b^2 K^{-1/4}$ is small. Reduce $\epsilon$ to ensure the asserted chart inclusion. The complement of the region with $\eta=1$ has probability smaller than any inverse power by the microscopic plaquette estimates. On the still more probable-in-the-limit bound on the plaquettes of $P_K/\sqrt\beta$ in [the curvature calculation](../04-Wilson-RG/YM4_RG_Curvature.md), all the link logarithms in these frames are bounded by $b^C P_K/\sqrt\beta$ with $P_K$ a logarithmic power. Both exceptions have probability smaller than every inverse power.

Set $N=(A D T)^{1/2}$. The output direction $v$ in these frames is $v_* q/N$. Initially use $u_B q/N$ and $u_R q/N$ on input links in the extended frames. In differentiating the average the frames are held fixed at the base point. Correct each of these two lifts to have the exact same output velocity $v$ as follows.

For each affected output edge choose a single fine bond crossing the face between its two $b$-blocks. For a spatial edge choose the transverse time away from the observed band, for example at displacement nearest $b/4$ from the block centre. The temporal faces are already outside that band. These bonds are free for either lift. Such a bond occurs only in the specified output, since every iterate uses only the two endpoint blocks and links between them. At identity its coefficient in $P$ is $b^{-3}$ times the identity. Indeed the site factors in (3) read only internal edges, and the number of longitudinal starting offsets in the translated segments crossing this face position is $b$. This is the higher-order version in link angles of [the central-bond computation](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7603). It also allows the stated transverse offsets. On the support with a margin the corresponding left derivative differs by at most $b^C K^{-1/4}$ in the chosen frames. Hence it has an inverse of norm at most $2b^3$. Correct the output errors using these independent inverse matrices. For either lift the correction has total norm $O(b^C K^{-1/4})$ there. The derivatives in the varying input links have polynomial bounds $b^C$ by the chart bounds, the inverse derivative rule and the frame paths. Multiply both corrected fields by $\eta$ and extend by zero. This proves (1) with smooth input fields. At the cutoff transition its derivatives cost only powers of $K$ and are supported on the exceptional set. The boost in derivatives of $q$ at the isolated anchor is not used in the varying coordinates.

Let $A_D=-\operatorname{div}_\mu a_D$ for $D=B,R$, with respect to the **true** Wilson probability. These are invariant because frame changes and the colour transform covariantly. We have the exact identity
$$
                          P_{B,Y} A_R=P_{B,Y} A_B .               \tag{9}
$$
For smooth functions of the pins and $Y$ use integration by parts. The two derivatives of their arguments coincide by (1). To justify this with the globally piecewise definition of $M$, the flow of $a_R-a_B$ fixes $B$ and fixes the affected $Y$ links on the open smooth region, and stops before leaving it. All other $Y$ links use no moving bond. Equivalently apply the divergence identity in the moving variables at fixed exterior variables. Thus (9) holds also by density for all bounded measurable tables. No regularity of a disintegration in a pinned fine link is being assumed.

The squared norm of $A_B$ satisfies
$$
         \|A_B\|_2^2\le C\beta(\alpha^2+1/T)/T+o(\beta) .          \tag{10}
$$
Indeed the integrated divergence square equals the integral of the trace of the square of the covariant derivative of $a_B$, plus the pairing with the Ricci form and the Hessian of the microscopic Wilson potential. This identity follows by integrating by parts twice, commuting the two covariant derivatives. Only indices of moving coordinates can contribute to that trace since all other components of $a_B$ are identically zero. Thus the derivative contribution is $O(b^C)+O_q(K^{-q})=o(\beta)$ by the bounds above. For the potential use the fixed frames at each point. Its Hessian divided by $\beta$ differs from the flat curl square on the region by at most $C b^C K^{-1/4}$ in norm by finite range and the chord formula. The correction to the lift and this Hessian error cost $o(1)$ in scaled units. Apply (6) and $|q|\le1$ to obtain (10).

We give an explicit invariant observable of $R,Y$ for the opposite bound. Use a fine spatial tree from $o$ in the **observed full row** for all its sites, restricting these frames to the output row. Let $U^o,Y^o$ denote the links in these frames, with the smooth clipped log throughout. Set
$$
  Z=\sqrt\beta\left[\sum_e c_e\langle q,\log Y^o_e\rangle-
                       \sum_f j_f\langle q,\log U^o_f\rangle\right].
$$
The current $c$ is spatial at zero time. Extend the row tree on the local box in time for the following estimate only. On the high-probability plaquette event, every scaled log is bounded by $b^C P_K$. Taylor expansion of the product, (3) and (8) give
$$
       Z=\left\langle q,\sum_p p_p F_p\right\rangle
                             +O(b^C P_K^2/\sqrt\beta)
$$
in second norm, writing $p_p$ for the coefficient of the representing array in (8) at plaquette $p$ and $F_p$ for the actual rooted scaled logarithm. The error follows from the second derivatives of the iterates and the local plaquette product in the common frames. The contribution on failure is negligible by the polynomial bounds on all clipped readings and the exceptional probabilities. By (5) of [the curvature calculation](../04-Wilson-RG/YM4_RG_Curvature.md), $|q|\le1$, and the polynomial bound on the ratio $\|p\|_1/\|p\|_2$,
$$
                           \|Z\|_2^2\le C A H_* .                 \tag{11}
$$
In using that estimate take $\epsilon$ small enough to absorb the factor $\sqrt{\epsilon_K}$ there. No independence of the anchor and the curvature sum is needed.

In the pairing with $A_R$ both the row frames and $q$ stay fixed. On local success the two choices of frames at the output row differ by $O(b^C K^{-1/4})$, by comparing them in the common tree chart. The left differential of the log in this chart differs from identity by the same allowance. Thus
$$
   \mathbb E[A_R Z]=\frac{\sqrt\beta}{N}
       \left((c,v_*)\mathbb E[\eta|q|^2]+o(A D)\right)
                         \ \ge\ c\sqrt\beta\,A D/N .              \tag{12}
$$
This integration by parts may use the same moving-coordinate argument as (9). The support with nonzero velocities uses only the regular branch, including the links in $Z$. Cauchy–Schwarz and (11) now give
$$
                  \|P_{R,Y} A_R\|_2^2
                       \ge c\beta D/(T H_*)= c\beta\alpha/T .
$$
Since $B\subset R$, subtract the squared norm in (9) and apply (10). Choose $\alpha>0$ sufficiently small, then $T$ sufficiently large, both fixed before the cutoff. This proves (2).

The input pins in this argument can require restoring the original spatial gauge after using a slice of the variational problem. The argument uses the plain iterate on those original frames throughout. The bounds for the relative $Q_n$ alone in the minimiser theorem would drop the effect in (4). The construction uses no gauge change as a substitute for varying a pinned datum.


## Where this occurs in the actual sequence of Core densities

One need not assume the whole period stays on a regular branch. Along the coupling recursion of [the densities theorem](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617) take, for example, $L^n\asymp(1+\log K)^5$. This tends to infinity and is below $K^\epsilon$ for each fixed $\epsilon>0$ at late cutoffs. It allows $m$ of order $(1+\log K)^2$. For every $j\le n$, the bounded coupling increments give $\hat g_j^{-2}\asymp K$ by admissibility and the bare window. By [the parameter definition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12702) the operation depth $N_j$ is at least $(p_0+q_1+7r+1)\log_L(\log\hat g_j^{-2})$, with $r\ge2$ and the construction's $p_0,q_1\ge0$. In particular $j-N_j<1$ throughout. By [the small and old component definition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15164), no component is eligible for the operation at these orders. The scalar factor $F_j$ is one along the coupling recursion. Thus the **field marginal** at this increasing depth is the image by $M^n$ and the successive deterministic averages give the joint realisation used above. This holds through all region choices in this depth range. It does not identify the additional coordinates of a full label with bare averages, or assert that operations at later depths are trivial.

For contrast, with a fixed packet $F$ at positive clearance the response $A_R$ itself has zero pairing with $F$ by its divergence representation. This includes fixed distant selectors in the pairing. Its coefficient can be supported in the small patch while all differentiated links lie there. The lower bound (2) concerns changes in a projection of that divergence when the measured region changes. It cannot by itself establish a lower bound on a conditional covariance with the distant packet.
