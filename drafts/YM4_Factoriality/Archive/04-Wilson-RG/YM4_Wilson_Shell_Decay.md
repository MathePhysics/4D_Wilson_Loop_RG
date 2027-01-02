# Decay between two full microscopic regions in the periodic law

Use the unselected periodic Wilson law, a fixed physical period $P$, mesh $h=uL^{-K}$, and a point $o$ anywhere in the period. Distances in the statement are physical, with lattice rounding and a fixed choice of coordinate axes. Write $U_r$ for all links inside the cube of radius $r$ about $o$, and $U^R$ for all links outside the cube of radius $R$. For every $\epsilon>0$ the following estimate holds with some fixed $A$:
$$
 \left\|\mathcal L(U_r,U^R)-
               \mathcal L(U_r)\otimes\mathcal L(U^R)\right\|_{\rm TV}
       \le \min\!\left(2, C_\epsilon K^A(r/R)^{4-\epsilon}\right),
       \qquad h\le r<R\le P/8 .                                \tag{1}
$$
We use the norm with supremum over tables of modulus at most one. All constants here can depend on the fixed period and the construction. The two groups may also be further measured, including by private randomness. The exponent applies to a bounded group of data of size $r$ at separation of order $R$. No conclusion about the powers of a renormalising factor on unbounded inserted loops is being used.

We work on the limiting sequence, including intermediate periods and the auxiliaries only as in the [weighted reverse calculation](YM4_Weighted_Reverse.md). The argument is independent of the fixed-list inverse-square bound at large physical separations in [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L132). Its use of the compact simple gauge group matters in the improvement of one power estimate to its square below.

## Two local comparisons

Use first radii $s$ with mesh exponent between $\eta K$ and $K-C_0\log K$, with $\eta>0$ fixed, leaving further fixed logarithmic margins when needed. Put $b=K^\delta$, with $\delta>0$ sufficiently small fixed. For concentric separating surfaces of radii $s$ and $b s$ let $X,Y$ be their raw link arrays. Use for instance all tangential links of the cubical boundaries, choosing the radii at lattice cubes around a common lattice vertex. The plaquette action makes these exact Markov cuts. A unit plaquette lying on a face belongs to the face, one crossing an edge of the region can use links of the boundary and the exterior only, and every plaquette meeting the strict interior is inside the closed cube. Equivalently use the link boundaries of the subcomplexes consisting of all the closed unit four-cubes. Rounding by bounded factors in the ratios below is harmless.

For $\rho>0$ fixed small and every $q$, the following holds for any $0\le H\le1$:
$$
 \left|\mathbb E H(X,Y)-\mathbb E_{\otimes} H(X,Y)\right|
       \le C b^{-4+\rho}\mathbb E_{\otimes}H(X,Y)+C_q K^{-q}.       \tag{2}
$$
The product is that of the actual two marginals. Moreover for a fixed sufficiently large $A_1$, for $0\le w\le1$ measured on microscopic links outside
$$
                  K^{-A_1}s< |x-o|_\infty<K^{A_1}s ,
$$
we have
$$
           \mathbb E[w H(X,Y)]\le 2(\mathbb E w)\mathbb E H(X,Y)
              + C_q K^{-q}\mathbb E w
              + e^{C_q(\log K)^2}\mathbb E[w D_j]
              + e^{-c K^{3/2}} .                                 \tag{3}
$$
Here $j$ is the mesh index at $s$ within bounded rounding, and $D_j$ is [the local charge at that index](YM4_Nested_IV_Defects.md), with fixed ranges enlarged. For (3) the constants in the sizes of the annuli and the power $\delta$ can be fixed independently of $q$. We allow $A_1$ larger than the exponent in the support of the charge. The proof uses different grid spacings for (2) and (3).

### Cycle coordinates and an identity with a specified error

Let $V_i$ have spacing $a$ and strength $X_i$. Work for the local calculation in that spacing. Write $Q$ for the unscaled flat Hessian of the regular classical part and
$$
                       G=(Q+d_0 d_0^*)^{-1}
$$
on the cover, where $d_0$ is the site differential. Write $d_1$ for the link curl. Use the [ellipticity, symbol estimates and local score expansion](YM4_Packet_Suppression.md#a-moment-estimate-in-the-actual-reached-law). In particular $Q$ annihilates gradients, is comparable as a form to $d_1^*d_1$, and has exponential rows and vanishing zeroth and first moments. The inverse kernel and its differences of order $n$ have bounds $C_n(1+|x|)^{-2-n}$ by dyadic summation of the inverse symbol. All constants are uniform in the reached depth.

For (2) take $s/a\asymp b^\nu=D$, where $\nu$ is sufficiently small depending on $\rho$. Use (3) of the weighted reverse estimate to read $X$ from the entire reached cube of radius $2D$ jointly with the raw $Y$. The weight in that estimate is one. For (3) here take instead $s/a\asymp D=K^\sigma$ with $\delta\ll\sigma$, both sufficiently small. Read $(X,Y)$ from the reached annulus $D/2\le |x-o|_\infty\le 2bD$ jointly with the remote observation, using its actual weight. Choose the separation exponents and enlargement in (3) of the weighted reverse calculation so that the reading regions fit, with small fixed margins. For (3) here it suffices to apply that calculation with a declared separation much smaller than the true one, for instance $a D^{1/10}$. Include all links of the indicated connected graph. There is no winding in the period. The reaching region in the second comparison omits the centre.

Raw tables may first be averaged over independent site gauges of the two groups and, for (3), of the remote group. This follows since their incident sites are disjoint, and the same averaging preserves the separate laws. Thus the indicated kernels give bounded readings of the gauge class of the reached graph. Take a tree of this graph and a common root, with its fundamental cycles $l_j$, one per non-tree edge, based at that root. Whiten their **linear** currents with the inverse positive square root of the matrix $(l_j,G l_k)$, calling the results $\ell_j$. The matrix is nonsingular with uniformly bounded inverse since the unit nontree coefficients are part of the current and $G\ge c$ as a form. The matrix is colour scalar, by simplicity and gauge invariance at the flat field. Let $Z$ be the same linear combination of the scaled based loop logs ($\sqrt{X_i}$ times the log), including all real colour components. On a passing chart these variables determine the graph up to gauge. Use smooth equivariant clips outside that chart. The number of coordinates, the lengths of all paths, and the norms of the changes of basis are bounded by fixed powers of the graph diameter. Any table of the reconstructed graph may be chosen invariant under simultaneous adjoint action on $Z$. Ties outside the region of exact reconstruction can be resolved by averaging. The local failures cost the errors of the weighted reverse calculation.

Use the scaled link logs $z$ in the tree frames, extended to the analysis cube by paths of polynomial length. Write $k_j=G\ell_j$. In (2) use
$$
         v_j=\chi_N k_j,\qquad N\asymp bD ,
$$
with a smooth spatial and temporal cutoff equal to one through $N/2$ and zero past $N$, ending well before $Y$. In (3) take $N\asymp K^{1/400}$ with a sufficiently small fixed prefactor, and also set the velocity zero through radius $d=D^{1/20}$ with transition to one at $2d$. Thus here $v_j=\chi_N(1-\chi_{2d})k_j$. It vanishes with a polynomial separation from both parts of the remote observation. On the entire measured graph $v_j=k_j$. Put
$$
                 r_j=Q v_j-\ell_j,\qquad E_j=(r_j,z).
$$
For this formula use a larger analysis cube and zero extension of the logs outside, with margin of order $N$. The $r_j$ are exponentially small outside it. Indices $j$ on the currents in this calculation are cycle indices.

There exist vector fields $W_j$ on $V_i$, smooth with polynomial bounds, with a common smooth cutoff $\zeta$, $0\le\zeta\le1$, satisfying the following identities. The divergence uses the true unselected marginal at $V_i$:
$$
   W_j Z_k=\zeta\delta_{jk},\qquad
      -\operatorname{div}_{\mu_i} W_j=\zeta(Z_j+E_j)+R_j.           \tag{4}
$$
On the good event,
$$
    \zeta=1,\qquad
    |R|+\| (W_k E_j)_{jk}-((r_j,v_k))_{jk}\|
                               \le K^{-c_0}.                       \tag{5}
$$
For (2) use the smaller radius $N$ for the actual variations, with the larger analysis radius $K^{1/400}$ for estimates of moments. In (5) we can take $c_0$ fixed independent of $\delta,\sigma,\nu$ after choosing the powers $\sigma,\delta$ sufficiently small. In (2) in particular we take $\delta$ sufficiently small that a fixed additional power of $b$ times $K^{-c_0}$ is $O(b^{-10})$.

Here are details of (4)–(5). Use the rooted left variations with coefficients $v_j/\sqrt{X_i}$ and the inverse of the matrix of their actual derivatives on $Z$, as in [the integration identity (4)](YM4_RG_Local_Sums.md#the-actual-local-integration-identity). Use a cutoff equal to one when the derivative matrix is sufficiently close to the identity and the analysis box in a small tree chart, zero off a slightly larger such chart. Taylor expansion with the plaquette bound $(\log K)^B/\sqrt{X_i}$ gives the identity plus a polynomial in the graph size times a negative power of $K$, since $(\ell_j,v_k)=\delta_{jk}$. All paths used for the cycles stay inside a fixed multiple of the graph radius. Other transport paths can use ordinary coordinate trees of length $O(N)$ outside that graph, joined inside it. Using one common coordinate tree instead for the estimate changes a transported scaled log by its size times the filling error. On the larger cube the ordinary tree has scaled link logs at most $C N^2(\log K)^B$.

The variation of the action gives $(v_j,Qz)$ to the same precision, by the finite-difference comparison with the ordinary local score when all mandatory components are absent near the variation. The Haar divergence and the derivative of the inverse matrix have the same small bound. More explicitly for radius $N\le K^{1/400}$ these bounds cost at most a fixed polynomial in the graph size times $(\log K)^{C B}(N^6/\sqrt{X_i}+K^{-1})$, as in the proofs of the cited identity and the packet estimate, since $\|v_j\|_1\le C N$ times a fixed polynomial in the graph size. The zeroing at $d$ only shortens this bound. For the last derivative in (5) the moving tree adds an ordinary gradient to the unscaled linearised input. It pairs to zero against $r_j$ up to the far exponential tail, because $r_j$ annihilates gradients. The error in each scaled link derivative is bounded by a polynomial in the graph size times $C N^4(\log K)^{C B}/\sqrt{X_i}$ from the product rule for the paths. Multiply by the first-norm bound $C N$ times that polynomial for $r_j$. These bounds give (5) since $X_i\ge c K^{1/4}$. Polynomial bounds on the exceptional set follow from the smooth clips, the inverse cutoff and the last chord. We can use a cutoff on the smaller chart for the variation without differentiating a sharp success decision.

For (2) each failure of these estimates has probability $O_q(K^{-q})$ for every fixed $q$. For (3) the failures are controlled with the actual weight by (2) of the weighted reverse calculation: the deterministic estimates only need the sparse comparison and the specified local plaquette and noise bounds through $O(\log K)$ neighbouring levels. When (4) is integrated with a remote observation held, a further term comes from differentiating $L_i$ of that calculation. Integrated in variation with the indicated weight, it costs at most a polynomial times its (1), since the varying links avoid that observation. This applies to multipliers depending on the observation, including the joint tables in (2), without their derivatives in it. We use this convention below.

### The unweighted comparison and colour cancellation

In the setting of (2) we have
$$
     \|E\|_{L^p}\le C_p D^{C} b^{-2},\qquad
     \|((r_j,v_k))\|\le C D^C b^{-4}.                             \tag{6}
$$
Here and in this paragraph the powers of $D$ can be chosen independent of the fixed moment $p$. Indeed each cycle has a compact plaquette filling of first norm bounded by a fixed power of $D$, by summing coordinate paths round each edge. The same holds after normalisation. The differences of $k_j$ of order $n$ outside twice the source radius have bound $C_n D^C |x-o|^{-3-n}$ by the kernel bounds. Thus
$$
      \|d_1(v_j-k_j)\|_2\le C D^C N^{-2}
$$
in counting units, including the transition annulus. Also
$$
       (r_j,v_k)=(v_j-k_j,Q(v_k-k_k))
$$
because the discarded part vanishes on the support of every source. This proves the second bound.

For the first bound, $r_j$ has dual curl norm at most $C D^C N^{-2}$ by the upper form bound on $Q$. The pairing with $z$ can be computed by a plaquette array on a fixed enlargement of the $N$ cube, of second norm at most this same bound, up to exponentially small tails and Taylor errors. Indeed subtract a gradient on a larger box to get a cochain with second norm at most $C N$ times its curl norm, by the rectangular Hodge estimate in [the compact filling proof](YM4_Packet_Suppression.md#deterministic-response-for-an-entire-packet). Cut off that cochain beyond the sources with gradient cost $C/N$. The changes in pairing are exponentially small times a polynomial by the tail of $r_j$ and its annihilation of gradients. The resulting linear functional of local curls has a representing array with the claimed norm. Taylor expansion replaces linear curls by scaled rooted plaquette logs up to a fixed polynomial in $N$ times $(\log K)^{C B}/\sqrt{X_i}$ on success.

For clarity, the high moment estimate on these logs used here is
$$
    \|(q,F)\|_p\le C_p\big(\|q\|_2+K^{-c_0}\|q\|_1\big)
$$
for deterministic plaquette coefficients in the smaller box. Use the variation of one plaquette from [the moment proof](YM4_Packet_Suppression.md#a-moment-estimate-in-the-actual-reached-law) with larger analysis radius $K^{1/400}$, multiply by the $(p-1)$-st power of the reading for even $p$, and sum with the coefficients. The leading contraction has operator norm bounded independently of the grid. The error in the score per plaquette is $O(K^{-c_0})$ on success by the smooth average and gradient subtraction there, and the errors in the derivative entries satisfy the same estimate after decreasing $c_0$. Hölder gives the displayed bound by division of the power inequality, absorbing failure with the polynomial bounds at a sufficiently high probability exponent. One can first take $\|q\|_2=1$ by homogeneity. The first norm on the supporting cube is at most $C N^2$ times the second norm. Decrease $\delta$ before using this calculation. Summing in the cycle indices gives (6).

We give the comparison for nonnegative bounded tables, keeping the relative error. Work on two independent copies of the whole law. The first carries $Y$ in its original joint law. Write $Z,E$ temporarily for the concatenated vectors and $\zeta$ for the product cutoff. Let
$$
                               \psi= E\cdot Z .
$$
By (6), outside an event of arbitrarily high inverse-power probability,
$$
           |E|\le C b^{-2+\rho/16}D^C,\quad |Z|\le D^C(\log K)^{C B}.
$$
Use $\rho$ smaller than one and choose $\nu$ small enough that $|\psi|\le b^{-2+\rho/4}$ there. Increase the probability exponent by taking a higher moment in (6), independently of the prior choice of powers. Use a smooth bounded scalar function $T(\psi)$ equal to $\exp(\psi)$ for $|\psi|\le1/2$, positive with bounded derivative. Put $d\lambda=\zeta T(\psi)\,d\mathbb P$ for the following integrals. No normalising denominator is needed.

For a real orthogonal path $U_t=e^{tA}$ in the concatenated coordinates, $A$ skew with bounded norm, differentiate $\int H(U_t Z,Y)\,d\lambda$. It suffices at first to use smooth bounded $H\ge0$ in its first argument, with $H\le1$. In the original coordinates the velocity is $A Z$. In (4) its ordinary divergence term has trace zero, and the contribution of $Z$ vanishes by skewness. The first term of the derivative of $\psi$ is $E\cdot A Z$ on success, cancelling the score term from $E$. The remaining term uses $((W_kE_j))$, hence costs at most $C b^{-4+\rho}$ times the integrand by (5)–(6), after the choices of $\nu,\delta$. For the product cutoff the velocities from one copy are multiplied by the other cutoff. Thus the common cutoff appears in front of every derivative on $H$. On failure all resulting terms after integration by parts are polynomially bounded times $H$, with the additional remote derivative error already specified. This proves
$$
 \left|\frac{d}{dt}\int H(U_t Z,Y)\,d\lambda\right|
       \le C b^{-4+\rho}\int H(U_t Z,Y)\,d\lambda + C_q K^{-q}.    \tag{7}
$$
The same conclusion for an endpoint comparison follows by integration on a unit interval. Exchange the two lists by a quarter-turn so that the first list becomes the independent second one. This compares the desired endpoints with weight $\lambda$.

Here is why changing back to the original probability costs only the same relative order. At either endpoint $H_*$ the table is invariant under simultaneous colour conjugation of each list separately. Use the simultaneous adjoint action $U_t$ by a one-parameter subgroup on both lists. In the proof of (7) take the integrand
$$
                   H(U_t Z,Y)\,E\cdot U_t Z .
$$
When the derivative on the argument is integrated by parts, the only further differentiated factor is $E$, costing $C b^{-4+\rho}$ times $H_*$ on success by (5)–(6). The change of this integral therefore costs at most $C b^{-4+\rho}\int H_*\,d\lambda+C_q K^{-q}$. Every group element is reached with uniformly bounded generator by compact connectedness and the invariant metric. Haar averaging the endpoint gives zero, since the adjoint representation has no fixed vector. Equivalently for a measurable invariant $H_*$ one first uses smooth approximations averaged under the compact group. It follows that
$$
           \left|\int H_*\psi\,d\lambda\right|
             \le C b^{-4+\rho}\int H_*\,d\lambda+C_q K^{-q}.
$$
On success the reciprocal tilt is $1-\psi+O(b^{-4+\rho})$. Dropping the cutoffs and treating failure with the two original marginals proves the change of weight. This cancellation concerns the linear term with its actual error covector, without declaring that covector independent of $Z$.

The argument applies to all measurable endpoint tables by approximation for the sum of the finite endpoint laws; for the rotation comparison use ordinary smooth approximation in the vector coordinates and simple functions in the remaining arguments. No derivative of a table enters the resulting bound. Use the same probability kernel of the reached coordinates to restore the original array, with independent Haar gauges as described above. Its replacement at both endpoints costs $O_q(K^{-q})$. Combining the two directions of (7) proves (2).

### A comparison across the two sides of the annulus

We prove (3). Only a bounded relative constant is required in this comparison, but the additive error must retain the remote weight. Keep the notation of the second choice of radii above. The power $\sigma$ can be taken arbitrarily small before taking $\delta$ smaller. Use the cycle list in the annulus. On success the outer cutoff alone gives a contribution to $E$ bounded by
$$
                C(bD)^C(\log K)^{C B}/\sqrt N .
$$
Indeed its commutator has first norm at most $C(bD)^C/N$ by exponential rows, vanishing first moments and the decay of $k_j$ outside the source. Apply [gradient subtraction (4)](YM4_Packet_Suppression.md#a-moment-estimate-in-the-actual-reached-law) in the larger analysis cube, which is legitimate on the joint success of the additional grids in the nested bound. Those estimates use the velocity transport only after evaluation of the field, so the ordinary primitives cause no derivative of a remote observation. Choose $\sigma$ so that this error times the deterministic polynomial bound on $Z$ is at most $D^{-3}$.

For the other cutoff, at a link $x$ within $2d$ of $o$ write $k(x)$ for the array over the cycle list, one colour component at a time. Then
$$
                              |k(x)|\le C D^{-1}.                  \tag{8}
$$
To verify this, $k_j(x)$ is the pairing of $\ell_j$ with the corresponding column of $G$ at $x$. Multiply that column by a smooth cutoff zero within $D/8$ of the centre and one beyond $D/3$, leaving the pairing unchanged. Its gradient has second norm at most $C D^{-1}$ by the kernel bounds. Bessel's inequality for the currents orthonormal in the $G$ metric gives (8), since $G^{-1}$ is bounded above by the full first-difference energy as a form. This proof does not lose the number of cycles near the outer edge of the annulus.

On success $|Qz(x)|\le C(\log K)^{C B}$ in the inner region. For example subtract a local tree primitive on a box about $x$, use the scaled curl bound with polynomial growth in the box radius, and sum the exponential rows of $Q$; its gradient identity removes the primitive with an exponentially small tail. The nominal $N$-scale Taylor error in the curl is $O((\log K)^{C B}N^4/\sqrt{X_i})$. Consequently the inner contribution to $E$ is the vector
$$
                  -\sum_x\chi_{2d}(x) k(x)(Qz)(x).                \tag{9}
$$
It is $O(d^4D^{-1}(\log K)^{C B})$ in Euclidean norm. The formula uses the symmetry of $Q$ and has only the harmless far error from zero extension. In particular $|E|=o(1)$ uniformly there.

For the scalar products in the rotation one needs only the directions $k(x)$ of (9). Under the actual law weighted by $w$ each deterministic unit direction $u$ satisfies, for every fixed even $m$,
$$
     \mathbb E[w|u\cdot Z|^m]
             \le C_m p + K^{C_m}{\cal D}_i(w) .                   \tag{10}
$$
Apply (4) with the linear combination $u$, integrating with the multiplier $(u\cdot Z)^{m-1}$ and the weight. The derivative on $Z$ gives $m-1$ times the preceding even moment with cutoff. The scalar product of $E$ with $u$ is bounded by one on success, so Young's inequality absorbs half the $m$-th moment. On failure and for the derivative of the weight use (1)–(2) of the weighted reverse estimate with the polynomial bounds. This proves (10) by induction without normalising the weighted law. In an independent second copy use the unweighted estimate.

Apply (10) with threshold $D^{1/10}$ to the normalisations of every nonzero $k(x)$ in both copies. There are $O(d^4)$ of them. Taking $m$ high depending on $q$ gives combined exceptional cost at most $C_q K^{-q}p+K^{C_q}{\cal D}_i(w)$, also after fixed polynomial multipliers by increasing $q$ first. Thus on success each scalar product of $E$ in either copy against $Z$ of either copy is at most
$$
             C(\log K)^{C B}d^4D^{-1+1/10}+D^{-3}=o(1).
$$
Use just a quarter-turn of the two lists, **without** the scalar tilt, in (4). Carry the weight on the first copy throughout. The preceding estimates bound the derivative of the nonnegative cutoff integral by $o(1)$ times that integral plus the displayed exceptional cost. On the second copy all unweighted errors have the factor $p$ by independence. Integrate the inequality, remove the cutoffs and apply (3) of the weighted reverse calculation to the joint reading of $(X,Y)$ on each side. Restoring any site gauges proves (3) here. The inner cutoff is essential: no motion has been applied to the possibly very rare event at the common centre of the shells.

## The product along the chain of microscopic surfaces

Let $X_0,\ldots,X_n$ denote consecutive surfaces in the scale range above, of radius ratio $b$ up to lattice rounding. They form a Markov chain in the original probability. Write $\pi_j$ for their marginals, $P_j$ for the transition from $j$ to $j+1$ and $\Pi_j$ for the transition that draws $\pi_{j+1}$ independently. The density $w_j=dP_j/d\pi_{j+1}$ exists by the positive microscopic weight. Let $\epsilon_b=C b^{-4+\rho}$ be the coefficient in (2), increasing the constant once. Put
$$
      F_j^+=\{w_j>1+2\epsilon_b\},\qquad
      F_j^-=\{w_j<1-2\epsilon_b\}.
$$
Under both the product and the actual joint marginal these two events have probability $O_q(K^{-q})$ for every $q$. This follows from (2) with their indicators, dividing by $\epsilon_b$ first. The following stronger fact is needed:
$$
         \mathbb P\left(\bigcap_{j\in J} F_j^+\right)
                           \le K^{-q |J|}                          \tag{11}
$$
for any $q$ and large $K$, for every subfamily of a true chain, including an interval begun in its true marginal.

Indeed first retain a fixed fraction of $J$ with the index separations in mesh exponents sufficiently large multiples of $\log K$, since successive radii already have log ratio $\delta\log K+O(1)$. Their supporting annuli in (3) and those of their charges are disjoint, with the supports of each of the other events and charges outside the region required for the weight. Apply (3) to one event with the product of the others as weight. This either removes the event with a factor $O_{q'}(K^{-q'})$, replaces it by its local charge with a factor $\exp(C_{q'}\log^2 K)$, or gives the absolute error. Repeat on the remaining events. At the leaves use the mixed bound (2) of the nested estimate on the products of charges. The absolute errors retain exponential smallness with a power strictly above one, even with all the factors and the number of choices: $n=O(K/\log K)$. Taking $q'$ sufficiently large for the desired $q$ and the retained fraction proves (11).

For the centred chain use the identity
$$
        P_0\cdots P_{n-1}-\Pi_{n-1}
                           =(P_0-\Pi_0)\cdots(P_{n-1}-\Pi_{n-1}),
$$
where the constant kernel on the left has its argument in the initial space. Entrywise in variation each factor is bounded by
$$
               2\epsilon_b\Pi_j + 1_{F_j^+}P_j+1_{F_j^-}\Pi_j .   \tag{12}
$$
In a term of the expansion denote the counts of the second and third choices by $n_+,n_-$. After extracting the scalar factors, dropping the third-choice indicators leaves independent strings of the true chain begun in their marginals. Thus the integral from $\pi_0$ to the final space is at most $K^{-q n_+}$ by (11). For the other bound drop all second-choice indicators. Among the $n_-$ third-choice positions retain at least $n_-/2$ with no two consecutive **in their own ordered list**. Each such event sees a separate pair of the independent chain strings, since there is a resetting transition between the pairs. It has the product probability. Thus this integral is also at most $K^{-q n_-/2}$, increasing the one-event exponent if needed. The geometric mean gives a power saving per exceptional position. This use of the two signs avoids treating a product-law exceptional event as though its density were bounded below under the true joint.

Sum (12) with $q$ chosen large. The integrated variation of the centred chain is at most
$$
                      (2\epsilon_b+2K^{-q/4})^n
                        \le b^{-(4-2\rho)n}.
$$
By the original Markov cuts this also bounds the variation for the entire inner and outer arrays. Choose the first and last radii to fit between $r$ and $R$, leaving the required mesh margins at the microscopic end, and stopping at mesh exponent at least $\eta K$ at the other end. To avoid a loss for short ranges at the macroscopic end one can use the same proof with $K$ in all polynomial and exponential estimates replaced by the **local mesh index scale**. Here are the details for (1).

Group the available mesh exponents into successive intervals $[J/2,J]$, halving from the index at $r$ (after logarithmic margins) down to the index at $R$ or a fixed large threshold. In each take the radius ratio $J^\delta$ with polynomial margins only at the finer end of the entire chain. All preceding proofs on that interval apply with size parameter $J$ in place of $K$. Indeed the strength and pressure comparisons concern the reached index, and all additional grids for the local estimates are within $O(\log J)$ levels. When the microscopic input is much finer, the relative comparison for the local witnesses still sums geometrically with cost $C(1+j+\log q)(1+bq)^4 e^{-c b\sqrt q}$ at mesh ratio $q$, as in the nested proof. The reverse sampler beyond the $J^{180}$ margin has error $e^{-c J^{3/2}}$ by its stated tail bound. Thus no constant in the proof requires the upper microscopic index to be $\le C J$.

For the final bound one can avoid any composition issue between the intervals. If $m$ and $M$ are the mesh indices at $R$ and $r$ respectively, let $D_0=M-m$. For $D_0$ below a sufficiently large multiple of $\log K$, enlarge the polynomial in (1) and use the trivial bound. Otherwise keep only the portion from $M$ down to $m+\alpha D_0$, where $\alpha>0$ is small. This whole portion lies between $\alpha M$ and $M$ and the preceding argument applies as one interval with size parameter $M$, $\eta$ replaced by a smaller fixed fraction. The margin from the microscopic end and the rounding of the two radii cost $O(\log M)$ in mesh exponents. The active log length is at least $(1-\alpha)\log(R/r)-O(\log M)$. Choose $\alpha,\rho$ small relative to $\epsilon$. This proves (1), in fact with $K$ in the polynomial replaced by $1+M$. Only fixed positive fractions were used in the simultaneous rare-event count. No operator norm estimate on all fibres is needed.

## Application in the unintegrated Wilson probability

For link directions $u_e(X)$ formed from the spatial row $X$ of [the reflected-force identity](../08-Currents-and-forces/YM4_Exterior_Odd_Force.md), let $|u_e|\le c_e$ with deterministic $c_e$. Allow arbitrary dependence on all row data within $K^B h$ of their own link for any fixed $B$. Then
$$
      \mathbb E \left|\sum_e u_e\cdot(s_e^+-s_e^-)\right|^2
                =2\mathbb E\,u^{\rm t}C(X,Z)u
                \le C K^{A'}\sum_e c_e^2 .                        \tag{13}
$$
Indeed each scalar summand has zero mean by reflection, and bound $C\beta c_e$. Apply (1) to the two summands at distance $d h$ with exponent $4-\epsilon>3$, including all remote positions beyond a fixed physical fraction of the period by the same bound at $P/8$ with a smaller fixed radius. Use the trivial bound inside $C K^B$ lattice units. The absolute coefficients left after removing $c_e c_f$ have polynomial row and column sums, since the spatial dimension is three. Apply $2c_e c_f\le c_e^2+c_f^2$. The same argument gives a uniform polynomial loss for arbitrary subcollections of links. In particular $c_e=h$ on a layer of $K^{B'}$ sites in width about the sphere costs a polynomial, with no inverse power of $h$. Vanishing does not follow at this critical size. Terms of the same-link variance are among those retained in (13).

There is also an application to measurements on a full conditional law. If $D_1$ is any observation inside the inner region and $D_2$ any observation outside the larger cube, the integrated variation between the conditional joint law of those two regions given $(D_1,D_2)$ and the product of its two conditional marginals is bounded by six times the right side in (1). Indeed use the product law there as reference, including both observations. Disintegration costs at most twice the original variation and replacing each factor of its conditional product by the true conditional marginal costs at most that much again. A bounded positive tilt on the remote region alone costs a fixed further factor by the same comparison. In this application one has to leave the intervening annulus free of additional conditioning. The two spatial sides at the prescribed sphere run through such annuli. Equation (13) uses actual reflection, and does not extend by this reasoning to independent choices of every direction from the entire common row.
