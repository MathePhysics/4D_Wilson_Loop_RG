# A conditional prediction estimate with no operator norm on the joint input

Use a selected Wilson vacuum. Write $K(\mathcal N)$ for the real closed span of Hermitian columns of $\mathcal N$ with the ordinary Hilbert norm, and $P_{\mathcal N}$ for its real orthogonal projection. We include the vacuum. Here the measured observable will be bounded, while the column paired against it can be any unit vector of the indicated real space.

## The finite-dimensional inequality

Let $X,Y,Z$ be three commuting matrix algebras in tensor product position, allowing finite direct sums. Write $XY=X\vee Y$ and similarly for other joins. For $C=C^*\in Z$, $\|C\|\le1$, set $b=C\Omega$. Then for every integer $n\ge1$
$$
       \|(P_{XY}-P_X)b\|^2
                  \le C_1 n^2 I(Y:Z\mid X)+C_1 2^{-n}.          \tag{1}
$$
The constant is numerical. The proof works directly with the real Hilbert projection, including when the state restricted to $XY$ is not a trace. The Fisher metrics used below are the symmetric logarithmic derivative and the Hessian of relative entropy, in the terminology of [Petz](https://ems.press/content/serial-article-files/41173#page=7). We give the comparison of the **losses** explicitly.

On $S=X$ or $XY$ let $\rho$ be the state density and $\sigma$ the density of $D\mapsto\omega(CD)$, with indices $S$ suppressed. Then $-\rho\le\sigma\le\rho$. First use faithful states. Write $\rho_t=\rho+t\sigma$, $-1<t<1$, and set
$$
 q_S(t,u)=\sup_{D\in S}\{2\operatorname{Re}\operatorname{Tr}(\sigma D)
            -(1-u)\operatorname{Tr}(\rho_t D^*D)
                     -u\operatorname{Tr}(\rho_t DD^*)\},\quad 0<u<1 .
$$
In the Hilbert–Schmidt scalar product this is
$$
   (\sigma,[(1-u)R_{\rho_t}+uL_{\rho_t}]^{-1}\sigma),
$$
where $L,R$ are left and right multiplication. At $t=0,u=1/2$ the maximiser is Hermitian, by the linear equation or by taking the Hermitian part. Thus the value there is $\|P_S b\|^2$. For every $(t,u)$ the difference $G=q_{XY}-q_X$ is nonnegative by taking the smaller space of competitors.

Let $D(\alpha\|\beta)=\operatorname{Tr}\alpha(\log\alpha-\log\beta)$ for positive matrices, also using the expression at unequal masses. Measuring the binary effects $(1\pm C)/2$ in $Z$ gives
$$
 I(Y:Z\mid X)\ \ge\
   \tfrac12\sum_{\pm}
       \big[D(\rho_{XY,\pm1}\|\rho_{XY})
                         -D(\rho_{X,\pm1}\|\rho_X)\big].
$$
Indeed the right side is $I(XY:\mathrm{bit})-I(X:\mathrm{bit})$ since the two scalar outcome masses cancel in the difference. This is the decrease to the binary channel in the conditional mutual information, equivalently the relative entropy contraction from $I(Y:XZ)$ to $I(Y:X\,\mathrm{bit})$, subtracting $I(Y:X)$.

For completeness the second derivative of $D(\rho_t\|\rho)$ is $\int_0^1 q_S(t,u)\,du$. In an eigenbasis of $\rho_t$ the divided difference of the logarithm at positive $a,b$ is $\int_0^1((1-u)a+ub)^{-1}du$. This follows by differentiating the trace and the resolvent integral of the logarithm. It also proves relative entropy contraction here. On a trace-preserving channel the dual is unital completely positive, so by the two Schwarz inequalities its pullback of an output competitor incurs at most the two output quadratic costs. Integrate the resulting contraction of $q$ along the segment joining two density matrices, taking their difference for $\sigma$. The scalar derivatives at zero cancel by preservation of trace. One can restrict to the common output support when the starting density is faithful. Continuous approximation at the endpoint gives the required inequality. Thus
$$
 I(Y:Z\mid X)\ge
             \tfrac12\int_{-1}^1 (1-|t|)\int_0^1 G(t,u)\,du\,dt . \tag{2}
$$

The functions $q_S$ have a uniform holomorphic bound on a fixed complex bidisc about $(0,1/2)$. Indeed conjugate the matrix inside the inverse by $[(R_\rho+L_\rho)/2]^{-1/2}$ on both sides. The perturbation away from the identity has norm at most $2|u-1/2|+2(|1-u|+|u|)|t|$ by the order on $\sigma$. The transformed vector has squared norm $q_S(0,1/2)\le1$. The Neumann series supplies the bound. Use a fixed smaller real rectangle where the bivariate Taylor polynomial of degrees $n$ has error $O(4^{-n})$. Reproduce its centre by the two real polynomial kernels of [the displacement proof](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1210), of bounded first norm and supremum $O(n)$ in each variable. The integral of the absolute value of $G$ on the rectangle is bounded by (2) since $G\ge0$. This gives (1), without dependence on a smallest eigenvalue. For a singular density use faithful perturbations in the whole finite-dimensional tensor product. The value at the centre is continuous under such perturbations with $-\rho\le\sigma\le\rho$. For instance its Hermitian maximiser has norm at most one by the positive inverse formula $2\int_0^\infty e^{-v\rho}\sigma e^{-v\rho}\,dv$ on the support, and zero off it. One can therefore restrict the supremum at the centre to the fixed compact Hermitian unit ball. Entropies are continuous in finite dimensions.

## Information available along a collection of spatial cuts

Take mutually strictly spacelike separated groups $X_1,\dots,X_N$ with a common bounded enclosure and $Y$ separated from the **whole family** by a time commutation margin $g\le1$. Write $S_j=\bigvee_{k\le j}X_k$, $S_0=\mathbb C1$. Use the single-letter thermal estimate on $S_N$ from [the selected interval calculation](../10-Time-faces/YM4_Selected_Intervals.md), or the compact representative estimate when available there. Assume for the passage from finite dimensions that the groups are strongly approximable on their unit balls by increasing finite-dimensional algebras, as verified below for the application. Then
$$
 \boxed{\displaystyle
  \sum_{j=1}^N\
     \sup_{\substack{B=B^*\in X_j\\\|B\|\le1}}
       \|(P_{S_{j-1}\vee Y}-P_{S_{j-1}})B\Omega\|^2
       \le C (1+g^{-5}) (1+\log N)^2 .}                       \tag{3}
$$
In particular **the supremum varies at every cut**. There is no factor for the number, sizes or dimensions of the operators coupled to the recorded past.

We verify the information bound using the construction. For arbitrary finite matrix subalgebras of $S_N,Y$ the vacuum pairing has a scalar expansion
$$
       \omega(BD)=\sum_l f_l(B) k_l(D),\qquad
       \sum_l\sqrt{\|f_l\|\|k_l\|}\le \exp(C(1+g^{-5})).
$$
Indeed use [the two-order proof (2)–(3)](../11-Joint-operations/YM4_Sharp_Slices.md#the-heat-estimate) on $S_N$. The rank at level $E$ is at most $\exp(C E^{5/6})$ and the error in bilinear norm on the product of operator balls is at most $\exp(C E^{5/6}-c g E)$. The dyadic differences have ranks bounded by the sum of adjacent ranks. Expand in unit bases with norm-one coordinates on their range in the second dual space of functionals, meaning the space of linear functionals on the second algebra. Each coefficient costs at most the bilinear error times a numerical constant. Summing square roots gives the displayed bound by maximising $C E^{5/6}-cg E$. This uses a common thermal approximation on the entire enclosure; in particular the internal spacelike spacings have no effect on this cost.

Take real and imaginary Hermitian parts and their Jordan decompositions in the two finite algebras. Dropping negative summands gives a positive order bound on the joint density by $\sum_l c_l \sigma_l\otimes\tau_l$ with states on each side and $\sum_l\sqrt{c_l}\le C\exp(C(1+g^{-5}))$. With $D_0=\sum_l\sqrt{c_l}$, the product of the mixtures of the two families with weights $\sqrt{c_l}/D_0$ therefore dominates the joint density after multiplication by $D_0^2$. Monotonicity of the logarithm bounds relative entropy to this product by $2\log D_0$. The true marginals minimise relative entropy over products by expanding their logarithms. This proves
$$
                         I(S_N:Y)\le C(1+g^{-5})                \tag{4}
$$
at every finite stage. Use the state on the spatial tensor product supplied by the separated multiplication theorem. For the finite approximants it also suffices to use the state obtained from commuting representations of their algebraic product, whether or not that representation is faithful.

Apply (1) with $X=S_{j-1}$, $Z=X_j$ on the finite algebras. The conditional informations telescope by $I(S_{j-1}:Y)+I(X_j:Y\mid S_{j-1})=I(S_j:Y)$. Take $n=\lceil 2\log_2(2N)\rceil$ and use (4). For the limit approximate a specified finite list of the $B$'s by Hermitian contractions. Real projections of the increasing finite algebras converge strongly to the projections of the joins by strong density. Thus the estimate passes for each choice of the list and one can take the independent suprema.

In the full-cone version the required finite-dimensional approximations exist for the algebras of open group regions generated by strictly contained local cones. Exhaust an open region by relatively compact subregions each with a positive time enlargement in the next. The joint of each such smaller family is in a fixed bounded cone and its translates commute with the commutant of the larger one over a positive time interval. The proof of [the normal product and type I interpolation](../11-Joint-operations/YM4_Sharp_Slices.md#product-and-interpolation-using-only-wedge-cyclicity) applies using the single-letter estimate. Choose the exhaustion with intermediate open sets leaving a further nonempty patch in the larger region spacelike to the smaller. The corresponding two isometries provide the multiplicity in the joint commutant used there. This gives an increasing exhaustion by type I factors. Inside any of these factors, approximate finite lists on bounded balls by finite matrix corners with a scalar on the remaining subspace. To keep the already chosen finite-dimensional algebra, choose the finite-rank corners in its commutant increasing strongly to one and retain its action also on the remaining subspace. This gives increasing finite-dimensional algebras by diagonal selection using separability. For a double cone use its inner continuity in the original net. For the annular relative algebra at positive width, the two strictly nested cones have the spatial product with the outer commutant by the same proof. Use the spatial identification in that proof, choosing standard representations and putting the extra multiplicity on one leg. Its commutant is the product of the standard commutants and a full bounded-operator algebra. The commutant of the inner cone is hyperfinite by the amplification argument at the end of that proof. Standard commutants preserve hyperfiniteness by modular conjugation. This gives the same approximation property for the relative algebra. No assertion about zero width is used.

## Conditional product approximation for a whole pair of placements

There is a stronger use of the Wilson finite-rank estimate that gives a measurement on the remote system. In particular it leaves an ordinary classical outcome, with no recovery-channel assumption. The construction below is independent of (1)–(4). We use the same separated polar geometry as in [the noncommuting estimates](../11-Joint-operations/YM4_Quantum_Averages.md), including the decreasing gaps allowed there. Work at $R=1$, $L=1+\log(1/d)$. Use either the full-operator heat estimate under the cited finite-section inputs, or groups with compact representatives as in [the compact two-insertion argument](../11-Joint-operations/YM4_Polar_Operations.md). In the latter case take the axis displacements on the compatible spatial mesh and use the closure argument below. The thermal input here is only at a single time.

Choose one group $X$, a spatial shift $x$ along its axis of size comparable to $d$ sufficiently large for (AM), and write $X'_{\rm sh}=\tau_x X$ for the **translated group**. Thus $X$ and $X'_{\rm sh}$ commute. Put $U=X\vee X'_{\rm sh}$. Let $Y$ be the whole join of the other groups including their translates by this same $x$. These enlargements cost only a fixed multiple in thickness. We construct finitely many positive effects $F_l$, summing to one, in copies of the other groups displaced by at most $C d^{1/128}$ from their original positions. The effects commute with $U,Y$ and have spare margins for translations of size $O(d)$. Put
$$
       p_l=\omega(F_l),\qquad
       \omega_l(B)=\omega(F_l B)/p_l\quad (B\in U\vee Y)
$$
on the nonzero branches. Then
$$
 \begin{split}
       &\sum_l p_l\|\omega_l-\omega_l|_U\otimes\omega_l|_Y\|
                                                    \le C d^{1/512},\\
       &\left\|\sum_l(\tau_{\pm x}F_l-F_l) B_l\right\|
                              \le C d^{1/2}\max_l\|B_l\|
                              \qquad(B_l\in U\vee Y).             \tag{5}
 \end{split}
$$
In the second line $B_l$ may also be chosen in the joint algebra enlarged by one further shift $\pm x$. The norm on states is the full functional norm on the spatial product. This estimate will only be needed on the original and the two adjacent positions, even though there may be many auxiliary measurements.

### Choosing the measurement

Write $H_0=d^{1/64}$ for a spacing, $N=\lfloor d^{-1/128}\rfloor$. For $1\le j\le N$ let $Y_j$ denote the copy of $Y$ obtained by moving each of its constituent groups along its own polar axis by $j H_0$. These copies commute by (AM) and preserve their internal clearances across different polar axes. Take $g$ a sufficiently small fraction of the intergroup gap. All copies together are separated from $U$ by at least $g$ for the commutation proof. The split theorem identifies the separated products, also between all individual copies at fixed $d$.

On $U$ against $\bigvee Y_j$ the actual vacuum form is within $d^{10}$ in the sum of products of dual norms of a finite sum
$$
                  \sum_{\nu=1}^{q} f_\nu\otimes k_\nu,\qquad
                               q=d^{-o(1)}.                     \tag{6}
$$
Here $\log q=o(\log(1/d))$. Use the dyadic expansion in (4), now with energy cutoff $C g^{-1}\log(1/d)$. Its rank bound is $\exp(C'(g^{-1}\log(1/d))^{5/6})$ with this property, and summing the tail in ordinary nuclear cost gives the prescribed error. The bound uses the common gap to $U$, never the smallest gap between the $Y_j$. Write $E$ for the span of the first functionals in (6). Choose at most $q$ contractions $D_\nu\in U$ such that
$$
                   \|f\|\le 2q\max_\nu |f(D_\nu)|,\qquad f\in E.
$$
Use a unit basis with norm-one coordinates on $E$ and approximate its duals by evaluations on contractions, by finite-dimensional separation. Include the identity if needed. Consequently for any functional $f$ on $U$,
$$
       \|f\|\le 2q\max_\nu|f(D_\nu)|
                              +(1+2q)\operatorname{dist}(f,E).    \tag{7}
$$

Process $Y_j$ in increasing order. At a past outcome $l$ let $F_l$ be its effect, a product on the earlier positions, and let $\omega_l$ denote the conditional state. Choose a Hermitian contraction $V_l\in Y_j$ with conditional covariance functional on $U$ of norm at least half the supremum
$$
      c_l=\sup_{V=V^*\in(Y_j)_1}
          \|\omega_l((\cdot)V)-\omega_l(\cdot)\omega_l(V)\|_{U^*}.
$$
Use the two effects $(1\pm V_l)/2$ there. A null past branch may use any choice. All the past effects are positive and sum to one since operators at different positions commute.

For each $D_\nu$ the conditional means form a bounded complex martingale on the finite outcome tree. At a past node the expected squared increment dominates the squared modulus of its covariance with $V_l$. Indeed the conditional mean of the next sign is $\omega_l(V_l)$, so the covariance equals the expectation of the increment times that sign. The total expected squared increments cost at most one per coordinate. Moreover
$$
 \sum_l p_l\operatorname{dist}
     \big(\omega_l((\cdot)V_l)-\omega_l(\cdot)\omega_l(V_l),E\big)
                                             \le 2d^{10}
$$
at every step. For each discarded scalar functional $k$ in (6), the sum of $|k(F_l V_l)|$ is at most $\|k\|$. Indeed even with arbitrary phases $\sum_l F_l V_l$ is contractive by the positive measurement and commutation with all the new entries. The same applies with scalar means in place of the $V_l$. This proves the displayed bound regardless of the number of outcomes. Now use (7), Cauchy–Schwarz over steps and outcomes, and the martingale estimate. There is a step $j$ with
$$
              \sum_l p_l c_l\le C q(\sqrt{q/N}+d^{10}).           \tag{8}
$$
Keep only the measurements strictly before this step.

To pass from (8) to the full conditional state norm, approximate its unnormalised covariance tensor by
$$
       \sum_{\nu\le q} f_\nu\otimes
             \big[k_\nu(F_l\,\cdot)-k_\nu(F_l)\omega_l(\cdot)\big]
$$
on $U,Y_j$. The sum over $l$ of the nuclear errors is at most $2d^{10}$ by exactly the preceding argument, choosing the new contraction independently in every norm supremum. For a tensor with first coordinates in $E$, expansion in the unit basis gives a nuclear norm at most $q$ times its bilinear norm on simple inputs. For this bound the dual evaluations can be approximated with arbitrary accuracy. The simple-input norm of the unnormalised original covariance is at most $2p_l c_l$ by Hermitian decomposition. Thus the mean conditional product error at the chosen step is at most $d^{1/256-o(1)}$. The nuclear expansion gives the same estimate on the von Neumann product by normality and bounded strong approximation. Only approximations to the state have been used, never an operator-norm approximation to the operation ultimately paired against it.

### Returning to the prescribed positions

Translate the **whole array of the other groups**, including all earlier effects and the chosen copy, by $-jH_0$ along their respective axes. Within each coordinate class translate every copy together, keeping $U$ fixed. The new chosen copy is $Y$. The old factors now occupy offsets at most $-H_0$. The change of the joint vacuum functional in norm is $O(d^{1/128}\exp(Cg^{-5})/g)$. Indeed group **all positions of each axis** into one boundedly enclosed algebra and apply the separate motion estimate for a single row on the common disc of size $c g$, followed by Cauchy's estimate. The number of axes is fixed. The result is in functional norm by the bound on the entire algebraic tensor ball, normality and the spatial product. Every collection of outcomes with operators on the remaining positions has cost at most that bound in the sum of the unnormalised functional norms, since $\|\sum F_l B_l\|\le1$ when each $B_l$ is contractive. At this step the remaining positions commute with all the earlier measurement effects.

One more motion is needed. Smooth the returned effects together in the direction of $x$ at length $r=d^{1/2}$ by a common probability average. Use a finite uniform grid of integer multiples of $x$ in that interval, so translation by $x$ costs at most $C |x|/r$ by the two end terms. The initial gap to $U\vee Y$ is at least a fixed multiple of $H_0$, including the smaller gaps between copies in a single polar region. The effect algebra as one group can be translated relative to $U\vee Y$ on a disc of radius $c H_0$ with the logarithm of the cost at most $C H_0^{-5}$. Here one uses the two-algebra spatial motion proof with this smaller gap. On its real diameter the functional has norm one. The Taylor polynomial and real derivative bound of (5) of [the averaging calculation](../11-Joint-operations/YM4_Quantum_Averages.md#moving-just-one-copy-in-time) yield a derivative at most $C H_0^{-11}$ on a smaller real interval. Apply to scalar unit tensors in the **minimal tensor norm**, then pass by normality. Thus the sum of unnormalised state changes costs $C r H_0^{-11}=C d^{1/2-11/64}$, with no factor for the outcomes.

For two positive unnormalised joint functionals at distance $e$ the products of their marginals normalised to have the same respective masses are at distance at most $3e$. This follows by inserting one changed marginal at a time and using the bound on the difference of masses, also when one vanishes. The two preceding motions therefore preserve the first conclusion in (5). The uniform grid average gives the second by telescoping the two end terms and using the contraction bound on the sums at each end. In particular no outcome record of the smoothing displacement is kept. In the compact version choose $x$ on the mesh in a fixed constant range for (AM), and choose $H_0$ on the same mesh up to a fixed factor. For the coordinate groups these shifts can be made on the original compatible grids. Real placements follow by strong continuity on each finite tensor for the estimates on fixed inputs, or by including the shifted compact groups with a common real translation as in the thermal estimate. The coordinate version alone suffices for the applications to the three angular classes.

## Arbitrary amplitudes and arbitrary noncommuting groups at fixed positive time

Let $A=A^*$ be in the separated join, $a=(A-\omega(A))\Omega$, and use the [two finite interval quantities](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) with $J\le1$. The gains of the preceding estimates give, for **every** bounded centred $C$ in a fixed bounded exterior cone at a fixed positive clearance from the configuration,
$$
             |\omega(CA)|\le C_2\|C\|(\sqrt\gamma+L^{-\beta}),
                      \qquad \beta=2^{-20}.                     \tag{9}
$$
Consequently as $d\downarrow0$ with $\gamma\to0$,
$$
               \|(1+H)^{-\epsilon}a\|\ \longrightarrow0
                                   \qquad(\epsilon>0).           \tag{10}
$$
In particular a diverging ratio with maximal dyadic lengths bounded away from zero is excluded on all of these joins. The original operation has **no operator size, partition, or moment restriction**. We use the single-time hypotheses of the preceding section and [the marginal estimate (13)](../11-Joint-operations/YM4_Quantum_Averages.md#a-marginal-estimate-without-a-measurement-partition). The full groups use the stated thermal inputs for the full enclosure. With compact representatives only, we detail at the end how to use compactness. In the argument below centre $A$ without changing notation. Then $\|a\|^2\le C L$ by (B) and the spectral band sum.

### Comparing predictions on the two disjoint positions

Use (5) for a chosen group $X$ and put $A'=\tau_x A$. In state $\omega_l$ choose $b_l\in X$, $b_l'= \text{an element of } X'_{\rm sh}$, as the best predictions of $A,A'$ respectively in the **Hermitian operator balls** of radius
$$
                              K=L^{1+\beta}.
$$
All Hilbert scalar products in this step are real. For a Hermitian input $V$ the norm is $\|V\|_l=\omega_l(V^2)^{1/2}$. The ball images are weakly compact by normality, so minima exist. Use any minimiser, setting arbitrary bounded values at null branches. The variational inequality gives
$$
        (A-b_l,D-b_l)_l\le0
               \quad (D=D^*\in X,\ \|D\|\le K) .                \tag{11}
$$
In particular $\|b_l\|_l,\|A-b_l\|_l\le\|A\|_l$, and the corresponding inequalities hold at the other position.

Here is how (5) controls the cross term in (11). A Hermitian observable $B$ of bound $K$ commuting with a predictor algebra has a real **unconstrained** Hilbert projection represented by a Hermitian element of that algebra of bound $K$. Indeed any Hermitian competitor can be clipped at $K$ without raising its squared error because it commutes with $B$, and the clipped ball image is weakly compact. For $B=b_l'$ use this first for $X\vee Y$ and then for $X$. In the product of the two conditional marginals on $U$ and $Y$ these two optimal squared errors agree. Slicing out $Y$ preserves the mixed pairing and decreases the square of the predictor by the state Schwarz inequality. The smaller optimum uses only $U$, so is unchanged in the true conditional state. In the larger problem the change costs at most $4K^2\eta_l$, where $\eta_l$ is the conditional norm difference of (5), by the clipped projection assertion. The two subspaces are nested, hence the two true projections differ in norm by at most $2K\sqrt{\eta_l}$. Apply (11) to the smaller projection and pair the difference with $A-b_l\in K_l(X\vee Y)$. This proves
$$
              (A-b_l,b_l'-b_l)_l\le2K\sqrt{\eta_l}\|A\|_l .
$$
The reverse inequality with the two positions interchanged follows using the same conditioning, since $A'\in X'_{\rm sh}\vee Y$. Adding, averaging with $p_l$ and using Cauchy–Schwarz gives
$$
       \sum_l p_l\|b_l-b_l'\|_l^2
             \le C\|(A-A')\Omega\|^2+
                                 C K\sqrt L\,d^{1/1024}.         \tag{12}
$$
Here the norm of the true difference is at most $C\sqrt\gamma$ by the cone bound. No comparison of the two conditional laws was applied to the squared unbounded input.

There is also agreement with the translated predictor:
$$
       \sum_l p_l\|\tau_x b_l-b_l'\|_l^2
                        \le C d^{1/2}(K^2+K\sqrt L).             \tag{13}
$$
To see this minimise the averaged quadratic $\sum_l\omega(F_l(D_l^2-A'D_l-D_l A'))$ in the translated ball. The omitted $\omega((A')^2)$ is independent of the choice. Its minimiser is the list of $b_l'$. With weights $\tau_x F_l$ the minimiser is the list $\tau_x b_l$ by invariance. The two quadratic functionals differ uniformly by the right side of (13), by the second line of (5) on $D_l^2$ and $D_l$ and Cauchy–Schwarz on the single column $A'\Omega$. By (11) the excess at any list over the minimum dominates its mean squared distance from the minimising list. This proves (13) after changing the constant.

Put $B=\sum_l F_l b_l$. This is Hermitian of norm at most $K$, since the positive effects commute with $X$ and sum to one. The operator inequality
$$
            \left(\sum_l F_l D_l\right)^2\le\sum_l F_l D_l^2
$$
for Hermitian entries commuting with the effects follows by the isometry with entries $F_l^{1/2}$ and a diagonal matrix. It does not require the effects to commute among themselves. Thus $\|B\Omega\|\le \|a\|$. By (12), (13) and the end estimate in (5) applied to $\tau_x b_l$ we obtain
$$
                     \|(B-\tau_x B)\Omega\|
                                  \le C\sqrt{\gamma}+O(d^{1/4096}).
                                                                    \tag{14}
$$
The same $B$ satisfies for all Hermitian contractions $Z\in X$
$$
             |\operatorname{Re}\omega(Z(A-B))|
                       \le C L/K=C L^{-\beta}.                  \tag{15}
$$
In fact use $D=\pm K Z$ in (11), then bound $(A-b_l,b_l)_l$ by $\|A\|_l^2$. This is why the two minimisations were in the real vacuum norm.

### Removing the auxiliary measurements

The effects in (5) belong to the join of the other groups enlarged by thickness $O(d^{1/128})$. Together with the common small shifts these are still polar groups with logarithms at least a fixed fraction of $L$ and the same intergroup clearances up to constants. Thus [the scalar bound (10) without grids](../11-Joint-operations/YM4_Quantum_Averages.md#centred-columns-on-a-join) on the square of (14) gives
$$
         \|(B-\tau_x B)\Omega_*\|\le L^{\beta+o(1)}
$$
on the product of the enlarged group states. All estimates there use a fixed positive power of $d$ for the thickness, which only changes constants in the band and rank bounds. Adjust $K_0$ by a fixed factor. Apply (13) of that calculation to the **bounded difference** in (14). Its $X$-marginal is $B_X-\tau_x B_X$, where $B_X$ integrates the effects against the product of the other individual group states. This identity follows from the invariance of each individual vacuum when the entire group moves. Therefore
$$
    \|(B_X-\tau_x B_X)\Omega\|
                            \le C\sqrt\gamma+O(L^{-1/8192}),
       \qquad
    \delta_d(B_X)\le C(\gamma+L^{-1/4096}).                     \tag{16}
$$
For the second estimate $B_X$ itself is in the **original** $X$ at width $d$, since the effects have been integrated out. The weighted norm of the axial difference is twice its individual initial weighted square by (AM).

For $Z$ a Hermitian contraction of $X$ the replacement of $B$ by $B_X$ in (15) costs at most $L^{-1/2+o(1)}$. Indeed (10) of the averaging proof on $B^2$ bounds $\|B\Omega_*\|$ by $C\sqrt L$, and the same comparison on $Z B$ now gives this error. We have proved
$$
      |\operatorname{Re}\omega(ZA)-\operatorname{Re}\omega(Z B_X)|
                                    \le C L^{-\beta}.           \tag{17}
$$
The construction uses a different auxiliary measurement for each chosen group. There is no simultaneous measurement of noncommuting observers in one group.

### All groups in the original correlation

Take first $C=C^*$ of norm at most one with $\omega(C)=0$. In each original group $X_i$ take $Z_i\Omega=P_{X_i} C\Omega$. This has a Hermitian representative of norm at most one by the clipping assertion, since the exterior cone commutes with the group. It is centred. We claim for the original join $Q$
$$
         \left\|P_Q C\Omega-\sum_i Z_i\Omega\right\|
                                                \le L^{-3/4+o(1)}. \tag{18}
$$
Write this difference as $D\Omega$. Its Hermitian representative has norm bounded by one plus the number of groups, by the same assertion, this time on the whole join. Put $t=\|D\Omega\|$. The single-row state comparison on $D^2$ gives $\|D\Omega_*\|\le C(t+L^{-1+o(1)})$. The squared norm $t^2$ is the real pairing of $D\Omega$ with $(C-\sum Z_i)\Omega$. In the $C$ term apply [the exterior estimate (7)](../10-Time-faces/YM4_Selected_Intervals.md#removing-all-joint-terms-at-fixed-positive-time) with input $D$. Its proof uses only the thermal estimate on the polar slots, the exterior operator being fixed between active ends. In the other terms apply the single-row state comparison to $Z_i D$, of product column norm at most $\|D\Omega_*\|$. The product terms cancel by the defining real projection of $C$ onto each group. This gives
$$
                  t^2\le L^{-1+o(1)}t+L^{-3/2+o(1)},
$$
which proves (18). Working with an exterior cone of fixed clearance gives uniformity over all $C$ in its unit ball.

Finally $a\in K(Q)$. Use (18) against $a$, costing $L^{-1/4+o(1)}$, then (17) for $Z_i$ in each group. The remaining real pairings are $\operatorname{Re}\omega(C B_{X_i})$ by the definition of $Z_i$. By (16), (AM) and (B), each centred $B_{X_i}\Omega$ is bounded in the inverse graph norm of $1+H$ by $C(\sqrt\gamma+L^{-1/8192})$. To use a general exterior contraction $C$ here one can instead glue the two time orders with $B_{X_i}$ on the real commutation interval. On a fixed circle inside this interval the upper and lower values are bounded by
$$
       C'\sqrt{1+\log_+(1/|\operatorname{Im}z|)}\,
                                       (\sqrt\gamma+L^{-1/8192})
$$
by the same bands and the tail bound above $1/d$, applied on the $B_{X_i}$ end. Its angular integral is bounded by a constant times the final factor. The mean value formula gives the stated bound at zero, including for the unsmoothed exterior contraction. The two Hermitian parts prove (9).

Apply (9) separately to each fixed bounded exterior cone in a distant wedge. The centred local columns in a smaller translated wedge have dense complex span off the vacuum by [wedge cyclicity](../../../FACTORIALITY_4D.md#L183). Smooth in real time within the spare margin, first with a fixed compactly supported smooth function, then with an approximate identity on the graph domain. This gives a graph core in every fixed power. Thus (9) and the uniform dyadic bounds give weak convergence to zero in every indicated inverse norm. The precompactness proof of [equation (5)](../10-Time-faces/YM4_Selected_Intervals.md#strong-compactness-with-the-original-interval-normalisation) gives (10) in the full-cone version. For compact representatives one can also get (10) directly. The one-letter sandwich gives compactness on the real unit Hilbert ball of the **fixed compact enclosure** by the spectral clipping proof there. For the original columns the norm can grow like $\sqrt L$, so one must account for that growth. A proof using only compact operations and no joint time evolution is given below.

## Compactness without a hypothesis on the finite-section angular insertions

For the compact-representative version of (10), the thermal approximation is also available on the algebra generated by **small real time translates** of all the given compact operations. This uses a direct unequal-period version of [the two return insertions in (357)–(358)](../../../CONTINUUM_BUBBLE.md#L6179). We give the details since a single common representation at differently oriented cuts would be a much stronger requirement.

Take two of the finite spatial sections in [the four-section argument](../../../YM4_Nuclearity.md#6-a-common-strip-representative-on-unequal-sections) differing only in the length along $x$. The strip has the same width $w$ in both, containing the compact operation $Q$ with free normal margins larger than $a>0$. Write $Q_1,Q_2$ for the two compressions on the full finite-energy transfers of the same raw matrix $Q$. At time zero put a contraction $D$ from section two to one acting only on exterior variables, allowing dependence on the common wall variables. Put its adjoint at time $s$ in a time circle of length $2s$, $s$ a sufficiently large fixed compatible length. Write $D$ also for its compression between the two full finite-energy spaces. Put the compact matrix at time $z$ and another compact matrix $Q'$ at time $s+\epsilon+z$, with either sign of the small fixed nonzero $\epsilon$. For real $z$ near zero the sections of the two inserted compact operations are determined by their positions between $D$ and its return.

The continuation across $z=0$ uses just the unchanged interior strip. In the $x$ direction the two retained pieces are an interior interval kernel with fixed transverse section $(2s,Y,Z)$, and an exterior kernel between the same two walls. Here $Y,Z$ are the fixed other side lengths. The latter kernel is independent of $z$. Its Hilbert–Schmidt norm in bulk units is bounded at these fixed lengths. Indeed double it at the two walls. In the original time direction the two section changes are then $D\otimes\bar D$ over their common wall variables and the adjoint return, with norm at most one. The intervening two spatial sections have longitudinal lengths $2(X_1-w)$ and $2(X_2-w)$ if $X_i$ are the original lengths. Their empty positive time powers are trace class with bounded bulk factors by the fixed rectangular estimates. This argument works first for bounded finite kernels on the exterior fibres, then by strong approximation with adjoints and truncation of the two empty transfers. It also applies with a change only of a block of the exterior matrix. The interior interval after removing slightly less than the spare margins has norm at most the product of the matrix bounds in excitation units by (357). Its two insertions move together by tangential time translation. At the common bare extraction use the finite-section momentum bound preceding (250) of the same source. The phases of the two boundary energies are bounded for complex $z$ by $\exp(|\operatorname{Im}z|(|p_1|+|p_2|))$. Reserving positive heat at both walls gives normal convergence and the same continuation on both real orderings for $|\operatorname{Im}z|<a$, decreasing $a$ slightly if necessary. The fixed lengths and the two positive real orderings precede the boundary limit. No energy bound uniform in $s$ or in the spatial periods is needed for this crossing.

In time quantisation let $Q_i(u)=e^{iuH_i} Q_i e^{-iuH_i}$ and similarly for $Q_i'$. Use the order starting with $D$ from section two to one, reading operators from left to right in the trace. On $\epsilon>0$ the two orders at $z=-iu$ give
$$
    \operatorname{Tr}\left[(D Q_2(u)-Q_1(u)D)
                T_2(s)D^* T_1(\epsilon) Q_1'(u) T_1(s-\epsilon)\right]=0 .
$$
For the negative offset $-\epsilon$ the return factor after the parentheses is
$$
                    T_2(s-\epsilon)Q_2'(u)T_2(\epsilon)D^*T_1(s).
$$
This uses equal total lengths in each section in both orders, so the excitation normalisations are the same. Send $\epsilon\downarrow0$ using the spare heat traces and take $Q'=Q^*$. Subtraction gives
$$
          \|T_1(s/2)(D Q_2(u)-Q_1(u)D)T_2(s/2)\|_2^2=0 .
$$
Hence there is exact intertwining for every $|u|<a$. The same proof includes the equal-section and reverse blocks. By weak continuity it holds for the compressions of the full exterior strong closure. The reducing-span argument at the end of §6 now gives a common strip lift for every contraction in the simultaneous algebra generated by these compact operations and their time translates on the two sections. The angular derivative construction of that section is unnecessary here.

Use all four sections and the simultaneous tuple of the same compact matrices for each fixed large period. On the selected two-face space the given reducing compact representative acts as the limit of the first-section compressions. To verify this, both the input and target physical columns have representatives in the limit of the full-section Hilbert–Schmidt spaces by the positive end margins in the selected construction. Projecting the bare action to these spaces cannot increase its norm error from the prescribed output. On each fixed section this projection of the left action is left multiplication by the full-section compression, first on finite energy matrices and then by boundedness. The adjoint argument is identical. The conjugation by $e^{itH_S}$ passes to real time on the selected vectors by the relative spectral intertwining preceding (3) of [the interval calculation](../10-Time-faces/YM4_Selected_Intervals.md#selecting-the-representation-before-estimating-an-operator-norm). For the positive averaged selectors one uses [the relative powers (1)](../08-Currents-and-forces/YM4_Local_Current.md#the-time-order-including-collapsing-gaps) and the same two-end interpolation. Thus the reducing restrictions of the first-section families contain the algebra generated by the small real translates. Indeed the reducing part of their strong closure maps normally onto a weakly closed algebra. Bounded strong approximation with adjoints and the normal quotient to the first section give simultaneous matrix representatives as used in (3)–(4) of the interval argument.

The four cuts, one-slot rank approximation and interpolation in that proof now apply unchanged. Only the common strip assertion for a pair of adjacent sections was used there, and the two-return calculation supplies it here. The resulting compactness on the fixed larger algebra justifies the real time smoothing in (5) of the interval proof. It proves (10) on the compact-representative groups as asserted.

For axes in arbitrary directions one can use displacements in the dense compatible mesh with directions as close to the chosen ones as needed. All axial arguments use only a strictly positive lower bound on the radial component throughout the original polar set, preserved with half the aperture after a sufficiently small change of direction. For the additional measurement grid use one fixed such mesh step vector for each of the other groups and its integer multiples, and translate all earlier effects together by integer multiples of the chosen first shift in the last smoothing. These choices keep all finite translations compatible without requiring any continuity of a microscopic matrix in a bare shift.

## A Euclidean estimate uniform over the two bulk regions and all times

There is uniformity in the **other** observable, also when the heat length tends to zero. Use $R=1$ first. Let $g$ be a sufficiently small fixed fraction of the available group clearances, with $g\ge c(\log(eL))^{-\alpha}$, $0\le\alpha<1/5$. For $d$ sufficiently small, permit arbitrary contractions $C$ in the joint algebra
$$
                    M_{1-8g}\vee M_{1+8g}' .
$$
In particular one may make a single operation involving both sides. More generally it suffices that $C$ commute with the separate assigned groups and their real translations over the spacetime neighbourhood of size $4g$. Write $b_i=(B_{X_i}-\omega(B_{X_i}))\Omega$ from (16), and $r=a-\sum_i b_i$. For $0<s\le1$ and every fixed integer $k\ge1$,
$$
 \begin{split}
     &|\langle C^*\Omega,(sH)^k T_s r\rangle|
                                   \le C_k e^{-c_3 g\log L},\\
     &|\langle C^*\Omega,(sH)^k T_s a\rangle|
                      \le C_k(\sqrt\gamma+e^{-c_3 g\log L}).
 \end{split}                                                      \tag{19}
$$
In particular the second estimate applies to the difference of the two Euclidean correlations at $s$ and $2s$ for $s\le1/2$, by integration. Restoring units gives the exponent $-c_3(g/R)\log L$. The constants do not use the spatial extent of the exterior part.

Here is the proof. In (18) only the separated orderings and the norm bound of $C$ enter. For the middle insertion of $C$ in (7) of the interval argument one can retain its full norm in every rank estimate as it is a fixed slot, not a variable in those expansions. The preparation entering the occupation bound can include $C$, since every real parameter in that proof stays within the commutation margins. The cost $\exp(Cg^{-5})$ of the remaining sandwiches still allows arbitrary small fixed losses. The two bulk memberships give the requisite commutations also with the small separate displacements, by shifting the outer assignments in the opposite direction for the commutant part. Thus (18) and (17) give
$$
                |\langle C^*\Omega,U(t)r\rangle|\le C L^{-\beta}
                                                  \quad (|t|\le g)
$$
by using $\alpha_{-t} C$ there. This assertion uses **one fixed list** $B_{X_i}$ for all $C,t$. The equation holds for the two Hermitian parts separately by real commutation, and the vacuum subtraction permits noncentred $C$.

The scalar extends analytically through $(-2g,2g)$ by the two orders. In the upper half-plane it has bound $C\sqrt L$ and on a disc of radius $3g/2$ it has bound $C\sqrt{1+\log(1/g)}$. For the latter use the uniform band bound on $r$ from (B), (16) and (AM) on both sides of the real axis, then the mean value inequality as in (9) on circles of radius comparable with $g$ around real points. Equivalently integrate the logarithmic bound in area on a disc at the real axis and use a smaller disc. For $s\le c_4 g$ on a circle of radius $s/2$ around $is$, the harmonic measure of $[-g,g]$ in the upper half-disc of radius $g$ is bounded below by a positive constant if $c_4$ is small enough. The real diameter has the small bound and the arc has the disc bound. The two-constants inequality gives $C L^{-c_5\beta}$ there, with a numerical $c_5>0$.

For $s\ge c_4g$, normalise the upper half-plane scalar by $C'\sqrt{1+\log(1/g)}$. This is bounded by one throughout the part with imaginary height above $c_4g/32$ by the same bands. On a horizontal interval about $i c_4g/32$ of length $c_4 g/8$ the preceding diameter estimate still gives $C L^{-c_5\beta}$ after decreasing $c_5$. The harmonic measure of that interval in the half-plane above its line is at least $c_6 g/s$ on the circle of radius $s/2$ about $is$, by the Poisson density. Apply the two-constants inequality again. Since $g\log L$ dominates $\log(1+\log(1/g))$, after absorbing the normalisation this proves the desired exponential bound on the circles. Cauchy's derivative estimate proves the first line of (19). The heat multipliers $(sE)^k e^{-sE}$ have uniformly summable squared suprema on the dyadic bands, and (16) controls the marginal terms by $C_k(\sqrt\gamma+L^{-1/8192})$. This proves the second line.

This estimate is a bound for the physical Euclidean two-point functions obtained from the selected divided lists. It does not take a supremum over the Hilbert unit ball of the second column. In particular testing on the original admissible observation itself would require a different argument.

## An application with the entire relative commutant as input

A direct use of (5) allows a smaller gap and no presentation of the input. Let $U$ be the full $M_{1+d}\cap M_{1-d}'$. Let $Y$ be generated in separated polar groups at thickness $D$, with $D$ small. The groups need not be subsets of the original layer. Assume the groups commute with $U$ and with one another under independent small spacetime displacements of length $8g$, where
$$
          g\ge c(1+\log(1/D))^{-\alpha},\qquad 0<\alpha<1/5.
$$
Each group has the axial separation in (AM) at its own placements. For example take portions of spherical surfaces displaced from the prescribed one, with each assigned piece either inside or outside by the stated margin, and the angular gaps between groups at least a fixed sufficiently large multiple of $g$. One group may include both the inner and outer pieces if it has the axial property as a whole. Use the single-row thermal estimate on the bounded enclosure of the polar groups. The following map does not depend on the input from $U$. For $B\in Y$ there is a positive unital linear prescription
$$
           \mathcal R B=\sum_l \omega_l(B) F_l
$$
with effects in displaced copies of those groups, at displacements between $c' D^{1/64}$ and $C' D^{1/128}$. It preserves the vacuum mean and contracts the vacuum second norm. For every Hermitian $A\in U$ and Hermitian $B\in Y$,
$$
     |\omega(A(B-\mathcal R B))|
              \le C D^{1/1024}
                    \|(A-\omega(A))\Omega\|\,\|B\| .            \tag{20}
$$
The estimate applies also to the real closed space of all Hermitian columns of $U$. In particular $D=d$ and $J\le1$ give the error $C d^{1/1024}\sqrt L$ on the unit ball at the prescribed radius. The replacement uses new measurements only on the same side of the two clearances as the respective original groups.

Indeed repeat (6)–(8) with $D$ for the small thickness and the finite-rank approximation made on the side of the **whole displaced array**. The estimate on $q$ still holds since $g^{-5}=o(\log(1/D))$. Only a time commutation margin is required on $U$ for this step. In returning the array to the chosen position, use the spatial translation analyticity from the separate-motion proof with $U$ fixed and without a nuclear expansion there. To check this use real times proportional to distinct ordered velocities with zero spatial and time velocities on $U$. Add the desired spatial velocities to get a second direction with the same strict timelike differences. In either ordering apply the heat approximations to the moving groups alone, and the operator norm to the remaining entry in $U$. The two-variable Chebyshev expansion gives the pure spatial disc. The spacetime commutation margins in the hypothesis guarantee the real equalities. The normal product in this application follows by splitting off the boundedly enclosed groups, allowing a small real time enlargement of $U$ within the remaining clearances. Alternatively all norm estimates can first be made for contractions in the spatial tensor product with $U$, using the normal multiplication estimate on the enlarged pair. There is no need to smooth the last effects to prove (20). Thus the conditional error in the first line of (5) holds with $D$ here.

The second norm contraction follows from the positive measurement inequality and conditional Jensen. In the state at outcome $l$, the real projection of $B-\omega_l(B)$ on $K_l(U)$ has norm at most $2\sqrt{\eta_l}\|B\|$. Indeed use the projection of $B$ as in (11)–(12), comparing with the constants in place of $X$. Test this with $A-\omega(A)$ and sum by Cauchy–Schwarz. This proves (20) using both commutations when the observations are on different sides. There is no small operator bound on $A$ hidden in the conditional norm comparison. The formula does not apply to an arbitrary second copy that intersects the original sphere.

## A prediction inequality at clearance proportional to the original thickness

The next result uses neither an angular decomposition of the input nor its operator norm. It uses the full-cone version of the heat estimate in [the interval proof](../10-Time-faces/YM4_Selected_Intervals.md) for the interpolation factors described below. We keep the selected representation fixed. For a bounded local algebra with commutation margin $b$ to an arbitrary other algebra, the estimate on the sum of square roots preceding (4) only requires the heat bound on the boundedly enclosed side.

### An estimate using a pure state on the whole tensor product

Let $F$ be a type I factor on the vacuum Hilbert space. Take a decreasing chain of type I factors
$$
              F\supset D_1\supset \dots\supset D_{N+1}.
$$
Allow the last algebra to be the scalars. Assume $D_1$ and $F'$ have time commutation margin $b>0$, $b\le1$, with $D_1$ in a fixed bounded double cone. Write $Z_j=D_j\cap D_{j+1}'$. Then
$$
   \sum_{j=1}^N\ \sup_{B=B^*\in (Z_j)_1}
         \|(P_{D_j'}-P_{F\cap D_j'})B\Omega\|^2
              \le C(1+b^{-5})(1+\log N)^2 .                    \tag{21}
$$
In particular the predictor on the left can use **all** of $D_j'$, including the full exterior factor and arbitrary joint dependence on it. No entropy bound on the vacuum across $F,F'$ is assumed.

In finite dimensions split the Hilbert space into the four factors on which $F\cap D_j'$, $Z_j$, $D_{j+1}$ and $F'$ act, denoting them by $L,Z,R,Y$ respectively. Such a decomposition follows from the matrix units of nested type I factors. In (1) the improvement is from $L$ to $LY$ in predicting $B$ on $Z$. The pure global vector gives
$$
       I(Y:Z\mid L)=I(Y:Z\mid R)=I(Y:D_j)-I(Y:D_{j+1}).
$$
For the first equality replace the four entropies in the conditional information by the entropies on complementary tensor factors, equal by Schmidt decomposition. This is the step that puts the commutation margin only between $D_1$ and $F'$, independently of the number of intermediate factors. Sum (1) and use (4) as in (3).

For infinite type I factors do not take differences of divergent entropies. Use the tensor decomposition of the whole finite chain and project the vacuum onto finite-dimensional subspaces in each tensor factor, then normalise. Choose the projections increasing to one. On $D_1,F'$ the unnormalised density with the extra projections in the other factors is dominated by the local compression of the original joint density. Indeed for every positive input on $D_1,F'$ the additional projection commutes with it and lies between zero and one. The product upper bound used to prove (4) applies on the full type I factors, as its series consists of normal functionals with summable costs. Alternatively apply the same expansion to the finite corners and compress the two marginal mixtures. Thus the mutual information of the normalised projected vector on those two factors is at most $C(1+b^{-5})+\log(1/p)$ where $p$ is the total success probability, tending to one. This proves a uniform estimate on the finite pure states. For any fixed $B$ use its Hermitian compression on the corresponding tensor factor. For either predictor algebra the supremum defining its squared projection norm can be taken on the Hermitian unit ball by the clipping argument before (12). With the projected vacuum there is no advantage in using a larger algebra than the corresponding finite corner, since compression preserves the linear pairing and decreases the quadratic cost. These suprema converge for the original vacuum by norm convergence of the vectors and the uniform operator bounds. This proves (21) first for any one choice of the list and then for the independent suprema.

### Applying the chain at one prescribed sphere

Set $R=1$ and fix an axis $e$ and aperture $\kappa>0$. Let $\mathcal V$ be the join generated in
$$
       \big\{(t,p):\ \big||p|-1\big|+|t|<d,\quad
                                          |p\cdot e|>\kappa\big\}.
$$
It includes both signs. Use $h=C_\kappa d$ with a sufficiently large fixed constant. For $0<T<c_\kappa$ with $T\ge 8h$ let $\mathcal D$ contain the observations generated in **all** translates $\tau_{u e}\mathcal V$ for $h\le u\le T/2$. Below $\mathcal D$ is the selected type I factor containing these observations. Given $0<b\le c_\kappa$ there is a bounded region consisting of a spatial and temporal enlargement of this swept region, of size $O_\kappa(T+b)$ about the original polar set. Denote its generated algebra by $G$. The choice can be made so that a real linear positive unital map $\mathcal R$ on the Hermitian part of $\tau_{h e}\mathcal V$ has
$$
      \mathcal R B\in G\cap \mathcal D',\qquad
          \|\mathcal R B\|\le\|B\|,\qquad \omega(\mathcal R B)=\omega(B)
$$
and for **all** Hermitian $A\in M_{1+d}\cap M_{1-d}'$ and Hermitian $B\in\tau_{h e}\mathcal V$,
$$
   |\operatorname{Re}\omega(A(B-\mathcal R B))|
      \le C_\kappa (1+b^{-5})^{1/2}
             \sqrt{d/T}\,(1+\log(T/d))
                         \|(A-\omega(A))\Omega\|\,\|B\|.          \tag{22}
$$
In particular at fixed small $T,b$ the unclassified input of (A), normalised by $J\le1$, has error $O_\kappa(\sqrt d\,L^{3/2})$ on this entire operator ball. The cost uses the original width. The new predictor commutes with every observation in the forward sweep, including the displaced algebra being predicted. This is different from projecting on the original displaced algebra itself.

Here is the construction. Write $N=\lfloor T/(2h)\rfloor$. For $j=1,\dots,N+1$ take the union of the regions defining $\tau_{u e}\mathcal V$ over $jh\le u\le T$, with a small open spacetime enlargement. Make the enlargement strictly decrease from $2d$ to $d$, and at each stage allow a slightly larger one still strictly smaller than the previous enlargement. The intermediate margins can be of order $d/(N+1)$, fixed before applying the split theorem. One can take neighbourhoods of the closures so that each has a strict time enlargement inside the next larger region. Use two nested such neighbourhoods at each stage. Interpolate a type I factor $D_j$ between their algebras by the split argument of the proof of (3), or apply the normal product with the commutant of the larger neighbourhood using the spare time margin. Use the [second product argument and the two isometries](../11-Joint-operations/YM4_Sharp_Slices.md#product-and-interpolation-using-only-wedge-cyclicity). In detail use neighbourhoods in the metric $|\Delta t|+|\Delta p|$. The supremum of $p\cdot e+|t|$ for the unenlarged sweep is $1+d+T$, approached at time zero on the positive axis. Each enlargement adds its radius to this supremum. A point at time zero on that axis strictly between the two enlarged suprema therefore has a small cone in the larger neighbourhood spacelike to the smaller one. The two isometries in this cone have orthogonal ranges and supply the required multiplicity in the joint commutant. The same choice works for the last interpolation. Interpolate $F$ around the whole array with an extra margin $b$ to $D_1$ and keep $F$ inside the algebra of a further $O(b)$ enlargement. Thus (21) holds with a fixed enclosure constant independent of $T,d,b$.

By the distance estimate in (AM), after taking $C_\kappa$ sufficiently large and $c_\kappa$ sufficiently small, $\tau_{jh e}\mathcal V\subset Z_j$. The start of the next sweep is at least $h$ ahead. At the same time $\tau_{(j-1)h e} A$ commutes with $D_j$ for every $A$ in the prescribed relative algebra. Indeed each small generating cone in the enlarged sweep moves strictly inside the smaller cone or outside the larger one relative to that centre, according to its polar sign. These statements include all the enlargements of order $d$. The two commutations therefore hold on the whole swept join and on the intermediate factor. The original large outside margin $b$ is used for $F$ only.

Choose an index in (21) with squared bound at most the right side divided by $N$. Translate the entire construction back by $(j-1)h e$. This fixes the sphere and the first probe position at $h e$. The translated $D_j$ contains the required sweep through $T/2$ and commutes with every original $A$. Take this factor for $\mathcal D$, and take the translated enclosing algebra for $G$. Use the projection on $K(F\cap D_j')$ before translation for the predictor, represented by a bounded Hermitian operation by clipping. The vacuum is separating since this algebra is contained in a bounded cone, so this real linear prescription is unique on columns. Positive contractions have positive contraction representatives by clipping to $[0,1]$. The projection preserves the mean. Pair the selected difference in (21) against the centred translated column of $A$, which belongs to $K(D_j')$, and use translation invariance. This proves (22). Only the real part is controlled here. The original $A$ commutes with $B$, but the prediction $\mathcal R B$ and $A$ are both in $\mathcal D'$ and need not commute. There has been no selection of a nearby radius. For an arbitrary radius divide the three lengths by $R$ in the geometric construction.

The range in (22) is a relative algebra in the enlarged region, with the forward commutations imposed. The proof does not identify it with a join of observations in the swept region's geometric complement.

## Complex correlations across the original sphere

There is a different consequence of the same entropy sum. It allows the probe to **overlap the input**. One map on the input works for all the probes. It also preserves the smallness of the original initial heat difference. We continue to use the full-cone finite-section inputs specified above.

Set $R=1$ and write $V_w$ for the open polar region in (22) with thickness $w$ and aperture $\kappa$ and $\mathcal V_w$ for its generated algebra. Let $d\le w$, $C_\kappa w\le T\le c_\kappa$, $0<b\le c_\kappa$. Take $C_\kappa$ sufficiently large, $c_\kappa$ sufficiently small. Write
$$
    \varepsilon_w=
          C_\kappa(1+b^{-5})^{1/2}(w/T)^{1/2}(1+\log(T/w)).
$$
There is a real self-adjoint contraction $0\le Q\le1$ on the underlying real Hilbert space, fixing $\Omega$, with range in the real closed space of a polar region of aperture $\kappa/2$ and thickness $C_\kappa(T+b)$. The range is also in the real space of the commutant of the join of the forward translates of $\mathcal V_w$ by $u e$ for $C'_\kappa w\le u\le T/2$. For any centred Hermitian column $a$ in the full prescribed relative algebra, set $p=Qa$. Then for $B=B^*\in\mathcal V_w$
$$
 \begin{split}
   &\operatorname{Re}\langle a-p,B\Omega\rangle=0,\\
   &|\operatorname{Im}\langle a-p,B\Omega\rangle|
                           \le\varepsilon_w\|a\|\|B\| .           \tag{23}
 \end{split}
$$
The claims also hold on real column closures for the input. The first equality holds on the real closure for the probe. For every bounded real Lipschitz function $f$ on $[0,\infty)$,
$$
           \|[f(H),Q]\|_{\mathbb R}
                           \le (C/w)\operatorname{Lip}(f).       \tag{24}
$$
In particular
$$
     \|(1-T_d)p\|\le\sqrt{\gamma}+C(d/w)\|a\|,\qquad
     \|(1-T_d)^{1/2}p\|\le\sqrt{\delta}+C\sqrt{d/w}\,\|a\|.       \tag{25}
$$
These estimates use the **original** value of $d$, including when the new enclosing region is much wider.

### Switching the conditioning algebra

Use the decreasing chain in the proof of (22), with base region $V_{2w}$, step $h=C'_\kappa w$ and the small enlargements there of order $w$. Allow additional spare room to include the time translates of $V_w$ by $|t|\le w/4$. With $Y=F'$ the very same tensor proof gives
$$
  \sum_{j=1}^N\sup_{B=B^*\in(Z_j)_1}
          \|(P_{D_{j+1}\vee Y}-P_{D_{j+1}})B\Omega\|^2
                \le C(1+b^{-5})(1+\log N)^2 .                  \tag{26}
$$
Indeed take $X=D_{j+1}$ in (1), so the conditional information in the proof of (21) now appears directly. The proof by finite compressions is unchanged. Translate the whole construction at a good index back by **$jh e$** instead of $(j-1)h e$. In these translated coordinates put $D=D_{j+1}$, $K=F\cap D'$, retaining the letters $F,Y$ after translation. Thus $K'=D\vee Y$. The translated $Z_j$ is contained in $K$ and contains all the indicated near time translates of $\mathcal V_w$. The factor $D$ starts at $h$ and commutes with the original relative algebra including its translates at $|t|\le w/4$. This uses the two polar signs and the two memberships exactly as in (22). Moreover $D$ contains the indicated forward sweep with the same spare time margins. The constants can be chosen with $T\ge 8h$.

Let $P=P_K$. The ordinary real projection satisfies
$$
                1-P=P_{\,i K(K')},
$$
where the right hand side denotes projection on the real subspace $i K(K')$ in the notation at the start. One can verify this symplectic complement identity by matrix units. The vacuum separates the type I factor $K$ by bounded enclosure. In its tensor decomposition write the vacuum as $\sum_i s_i e_i\otimes f_i$ with $s_i>0$ and the $e_i$ complete in the first space. The $f_i$ are an orthonormal basis of a closed subspace $\mathcal H_{2,0}$ of the second space. Work first on $\mathcal H_1\otimes\mathcal H_{2,0}$. Off the diagonal each pair of matrix entries of a Hermitian left column has the form $(s_j z,s_i\bar z)$, and for a right column it has the form $(s_i v,s_j\bar v)$ after choosing the complex parameter appropriately. Their real scalar product after multiplying the latter by $i$ vanishes. The two spaces have complementary real dimensions on each pair. On the diagonal use the real and imaginary axes. Finite corners suffice by closure. On $\mathcal H_1\otimes\mathcal H_{2,0}^\perp$ the left columns vanish after projection. The Hermitian right columns already contain $e_i\otimes v$ for every $v\perp\mathcal H_{2,0}$, by the right matrix unit sending $f_i$ to $v/s_i$ plus its adjoint. Also use $iv$ in place of $v$. This proves the identity on the full space.

For $B$ in the translated $Z_j$ write $q=B\Omega$. Then $P q=q$ and $(1-P) i q=i P_{D\vee Y}q$. Consequently for any $a_0\in K(D')$,
$$
    (a_0-P a_0, i q)_{\mathbb R}
          =(a_0,i(P_{D\vee Y}-P_D)q)_{\mathbb R}.
$$
Indeed $a_0$ is real orthogonal to $iK(D)$. Apply (26). This gives both lines of (23) before smoothing, even when $a_0$ and $B$ do not commute.

Use a smooth real probability density $\chi$ supported in $(-1/4,1/4)$ and put
$$
       Q=\int\chi(t)U(wt)P U(-wt)\,dt .
$$
The proof applies for each $t$ to $U(-wt)a$ and the time translate of $B$, because of the spare margins. Averaging proves (23), the support and the forward commutations. In particular $p$ is a real Hilbert column. No bounded operator representing $p$ is asserted.

### Energy changes of this same map

Complexify the underlying real space, and write $G$ for the self-adjoint frequency of the complexified $U(t)$. It has both signs, and $|G|$ is the complexification of $H$ as a real operator. Choose a smooth frequency partition into a central piece on $[-2,2]$ and dyadic annuli $m/2\le|\nu|\le2m$, $m=2,4,\ldots$, all annuli rescaled from fixed smooth functions. Decompose $\widehat\chi$ by this partition and use the corresponding inverse transforms in the definition of $Q_m$, with the central piece indexed by $m=1$. Their first norms are $O_k(m^{-k})$ for every $k$ by rapid decay and two integrations by parts after scaling. Thus $\|Q_m\|\le C_k m^{-k}$. Between spectral intervals of $G$ at distance greater than $2m/w$ all blocks of $Q_m$ vanish. This follows by first approximating the spectral phases on bounded intervals by step functions and using dominated convergence with the integrable inverse transform, then removing bounded cutoffs.

Partition the line into bins of length $4m/w$. The matrix of $Q_m$ has only three diagonals. Replacing $f(|G|)$ by its values at the bin centres costs at most $C(m/w)\operatorname{Lip}(f)$ in norm. For a single diagonal of the block matrix its norm is the supremum of its block norms, and adjacent centre values differ by at most $(4m/w)\operatorname{Lip}(f)$. This gives (24) by summation. The same proof for a real Hölder function of exponent $\theta$ gives $C_\theta w^{-\theta}[f]_\theta$. Apply this at $\theta=1/2$ for the last bound in (25), and (24) for the first.

### Consequences at positive Euclidean time

If $B=B^*\in\mathcal V_{w/2}$, $q=B\Omega$, the real equality holds for every real time translate of $q$ by $|t|<w/2$. For $0<s\le w/8$ this yields
$$
 \begin{split}
  |\langle a-p,T_s q\rangle|
      &\le \|a\|\big(\varepsilon_w\|B\|+C(s/w)\|q\|\big),\\
  |\langle a-p,(sH)^k T_s q\rangle|
      &\le C_k (s/w)^k\|a\|\|q\|,\qquad k\ge1.                 \tag{27}
 \end{split}
$$
In fact $\langle a-p,U(z)q\rangle$ on the upper half-disc of radius $w/2$ has purely imaginary diameter values. Reflect by minus complex conjugation. The full disc bound is $\|a\|\|q\|$ since $1-Q$ is contractive. Cauchy's estimate gives the second line and bounds the change from zero to $is$ in the first. For the value at zero use (23). In the second line $q$ can be any member of the real closed space in question. This differentiated conclusion only requires the real equality. It is the undifferentiated complex value, including the constant of integration, that uses (26).

For instance at $J\le1$ take $w=d^{1/2}$ and $b=T=d^{1/16}$. Then $\varepsilon_w\le C d^{1/16}L$, $\|a\|\le C\sqrt L$, and $\|(1-T_d)p\|\le\sqrt\gamma+C\sqrt{dL}$. The first line of (27) for $s\le d^{3/4}$ has error at most $C d^{1/16}L^{3/2}\|B\|$. The enclosing polar region has thickness of order $d^{1/16}$. Its own single-group bound is at that thickness. Equation (25) gives the initial drop at $d$, and does not bound the drop at $d^{1/16}$ by it.

## Joint probes in a growing number of regions

Use $m$ polar regions with arbitrary axes at the **same original sphere**, each included in a polar region of aperture $\kappa$. They can be open portions with any number of components. Require that their swept neighbourhoods including the enclosing factors remain strictly spacelike separated. A spatial gap $C_\kappa(T+b)$ between the initial patches suffices. For the general portions, define the neighbourhoods by the same metric around their time-zero spatial sets with a starting enlargement of order $w$. As in (22) the support function $p\cdot e+|t|$ has its supremum approached at time zero in the swept enlargement, giving the spacelike gap patch. Take the polar apertures with a small spare margin. Ignore empty regions.

For the **entire joint Hermitian algebra** of the probes, (23)–(27) hold with $\varepsilon_w$ in the undifferentiated estimates replaced by
$$
   C_\kappa \sqrt{m(1+b^{-5})\,w/T}\,(1+\log(T/w)).               \tag{28}
$$
For this statement one can assume $1\le m\le T/w$, otherwise use the trivial imaginary bound. The range of the single map $Q$ is now in the real closed space of the join of the enlarged polar regions, with commutation imposed on the forward sweep in each region. The estimates (24), (25) and the differentiated line of (27) have no factor in $m$. The input still runs over the whole relative algebra. In particular the result does not require independent translations to preserve the state on joint observations.

Here are details to justify the joint estimate. For type I factors on different tensor factors define mutual information by the supremum over finite local compressions, retaining a flag state for the complement of each finite corner. This convention also works for a tensor factor with a countable orthonormal basis. One can equivalently take the limit on any exhausting sequence of these compressions. Indeed each compression is a channel. An increasing sequence of finite corners with flags is nested under channels. For a fixed other compression, embed the exhausting finite outputs into the original Hilbert space using a unit vector on each discarded tail. The densities converge in trace norm by convergence of the projections to one and the vanishing discarded probability. Apply the fixed compression and use continuity of the finite entropies and channel contraction from (2). The same argument permits products of separate compressions on finitely many tensor factors, and proves monotonicity under discarding factors. The bound (4) holds for the supremum as well, by pulling back the finite functionals along these channels or compressing the positive product domination. Where $I(XZ:Y)<\infty$, use the difference $I(XZ:Y)-I(X:Y)$ as $I(Y:Z\mid X)$. All finite tensor chain rules used below then pass by simultaneous compression. For (1) in this convention, use compressed observables on the $Z$ factor with zero flag entry. For each predictor ball the optimum converges. In the upper direction pull competitors back by the channels, using Schwarz and convergence of the compressed observable in the state. In the lower direction compress any fixed bounded competitor into the tensor of retained corners and use strong convergence for both the competitor and its square. Clipping is again allowed, because the predicted observable commutes with the predictor algebras.

In region $i$ choose $j_i$ **by its conditional information**, before translating back, so that with $D_i$ the next factor, $Z_i$ the increment and $F_i$ the surrounding factor,
$$
        I(F_i':Z_i\mid D_i)\le C_\kappa(1+b^{-5})w/T .
$$
Indeed the sum telescopes at that region by (4) as in (26). Translate this triple back by its own displacement. Its information is unchanged by ordinary vacuum invariance. The triples of local factors $D_i,Z_i,F_i$ are then in the original joint geometry. By the clearances the $F_i$ are commuting type I factors and give a tensor decomposition with one remaining factor $Y=(\bigvee_i F_i)'$. The smaller $D_i,Z_i$ occupy different tensor factors inside $F_i$.

Write $D=\bigvee_i D_i$ and $Z=\bigvee_i Z_i$. The chain rule gives
$$
 \begin{split}
     I(Y:Z\mid D)
        &=\sum_i I(Y:Z_i\mid D Z_{<i})\\
        &\le \sum_i I(F_i':Z_i\mid D_i).
 \end{split}
$$
For the inequality include the additional conditioning factors $D_{k\ne i},Z_{<i}$ together with $Y$ in the first information argument, then discard the nonnegative preceding chain term. They all lie in $F_i'$. The inequality can first be applied to the finite output systems and then passed to the limit. The required finiteness also follows from (4) for $DZ$ against $Y$ with the common outside margin, and separately on each local triple. Use (1) once on $D,Y,Z$, with $n$ of order $1+\log(T/w)$. Take $K=(\bigvee_i F_i)\cap D'$. It contains the required joint probe algebra with its spare time margin. The two lines of (23) now follow exactly as before, including the common time smoothing, and give (28).

For example with $w=d^{1/2}$, $T=b=d^{1/16}$ one may use order $d^{-1/16}$ regions with the required clearance. At $J\le1$ the resulting imaginary error on their joint unit ball is at most $C d^{1/32} L^{3/2}$. The unit ball can include arbitrary coherent combinations of operations from different regions. The gaps between the enlarged regions enter before the information inequality. The bound makes no assertion of access to all operations in a connected layer through this smaller family.

## Bounded replacements for the complex correlations

The real Hilbert column in (23) can be replaced by a bounded Hermitian operation with any prescribed bound $M\ge \|a\|$. This also applies to (28). The new estimate has a loss in the constant term of the correlation. We first prove the double logarithm in that loss.

### A predual estimate on a real vacuum space

Let $\mathcal N$ be a von Neumann algebra, $r\in K(\mathcal N)$ a real column, $R_0=\|r\|$, and define
$$
       f(C)=\langle r,C\Omega\rangle,\qquad
       h(C)=\tfrac12\{f(C)+\overline{f(C^*)}\},\qquad
       e=\|h\|_{\mathcal N_*}.
$$
Thus $e$ is the supremum of the absolute real pairing on Hermitian contractions. Then
$$
       \|f\|_{\mathcal N_*}
         \le C e\,\big[1+\log(1+\log(R_0/e))\big] .             \tag{29}
$$
Use zero for the right side at $e=0$. That case follows by real orthogonality. The condition $r\in K(\mathcal N)$ is essential.

First let $r=X\Omega$ for bounded Hermitian $X\in\mathcal N$. One has $\omega(|X|)\le e$ by using the sign of $X$. Cut the absolute spectrum at $e$ and at $A=2^n e$, where $n=\max(1,\lceil 2\log_2(R_0/e)\rceil)$. Denote the low, middle and high projections by $P_-,P_0,P_+$ respectively, with the upper endpoints excluded for the first two. For $\|C\|\le1$ the contribution to $\omega(XC)$ from $P_-$ on the left costs at most $e$. For $P_+$ on the left use
$$
       \omega(XP_+ C)=2h(P_+ C)-\omega(P_+ C X).
$$
The last term costs at most $R_0\sqrt{\omega(P_+)}\le e$ by $\omega(P_+)\le e/A$. In the remaining term with $P_0$ on the left, the right high piece costs at most $R_0\sqrt{\omega(P_+)}$ as well. Use $2h(P_0 C P_-)-\omega(P_0 C P_-X)$ on the right low piece, costing at most $3e$.

Use $E_j$ for the middle dyadic projections at sizes $2^j e$, $0\le j<n$, and $c_j=\omega(|X|E_j)$. For $i\le j$,
$$
      |\omega(X E_i C E_j)|\le
                     2^{(1+i-j)/2}\sqrt{c_i c_j}.
$$
This follows by Cauchy–Schwarz using the upper size on $E_i$ and the lower one on $E_j$. For $i>j$ use the same estimate on $\omega(E_i C E_j X)$ with the indices interchanged. All these terms together cost $C\sum_j c_j\le C e$, by summing along each diagonal. This leaves
$$
                      2h\Big(\sum_{i>j} E_i C E_j\Big).
$$
The strictly triangular sum has norm at most $C(1+\log n)$. Indeed conjugate $P_0 C P_0$ by $\sum_j e^{ijt} E_j$ on $P_0$ and take the integral against the sum of the $n-1$ required frequencies. The geometric sum is bounded on $[-\pi,\pi]$ by $C\min(n,1/|t|)$. This proves (29). Approximate a general real column by Hermitian columns in ordinary norm, which gives norm convergence of the functionals and their Hermitian parts. No trace on $\mathcal N$ or regularity of an affiliated representative of $r$ is needed.

### Simultaneous preservation of the two orders and the small initial drop

Write $N_a=\|a\|$, $\epsilon_*=\varepsilon_w$ in the one-region case and use (28) in the joint case. For $M\ge N_a>0$ put
$$
         \eta_M=C\frac{N_a^2}{M}
                          [1+\log(1+\log(M/N_a))].
$$
There is a Hermitian operator $B_M$ in the enlarged polar join, of norm at most $M$, commuting with all the indicated forward sweeps, such that $p_M=B_M\Omega$ satisfies
$$
 \begin{split}
    &\|p_M\|\le N_a,\qquad
      \sup_{B=B^*\in(\mathcal V_w)_1}
                     |\langle a-p_M,B\Omega\rangle|
                          \le \epsilon_* N_a+\eta_M ,\\
    &\|(1-T_d)p_M\|\le C\sqrt\gamma+C (d/w)N_a,\\
    &\|(1-T_d)^{1/2}p_M\|\le \sqrt\delta+C\sqrt{d/w}\,N_a .
 \end{split}                                                       \tag{30}
$$
Here $\mathcal V_w$ denotes the joint probe algebra when there are several regions. One can centre $B_M$ at the additional cost $\eta_M$ in the first line and a factor two in its operator bound. The choice for $a=0$ is zero.

At the good placement in (26), with $K$ the local factor there, replace $P_K$ by metric projection $P^{[M]}$ onto the closed convex set of Hermitian columns of $K$ with operator bound $M$. This is a nonexpanding map of the underlying real Hilbert space. Existence inside the ball follows from weak compactness of its column image. For an input $x$ of norm $N_a$ write $y=P^{[M]}x$ and $r=P_K x-y$. Then $r\in K(K)$, $\|r\|\le N_a$, and
$$
          |(r,C\Omega)_{\mathbb R}|\le N_a^2/M
                   \qquad (C=C^*\in K,\ \|C\|\le1).
$$
Indeed use $\pm M C$ as competitors in the variational inequality, as in (11). By (29) the full complex pairing of $r$ on this ball costs at most $\eta_M$. For the substitution of the upper bounds in (29) one may use monotonicity in $R_0$ and in $e$ for $0<e\le R_0$. Now set
$$
         p_M=\int \chi(t) U(wt)P^{[M]}(U(-wt)a)\,dt .
$$
Averages of the translated representatives stay in the same bounded Hermitian ball of the enlarged join intersected with the commutant of the indicated sweeps. One can use Riemann sums on columns followed by weak compactness. Thus (23) and (29) give the first line of (30), also for the vacuum probe.

For any real $u$ the map $a\mapsto p_M(a)$ is nonexpanding and
$$
        \|(1-U(u))p_M\|
            \le \|(1-U(u))a\|+C\min(1,|u|/w)N_a .
$$
This uses a change of variable in the translated integral, paying the first-norm change of the smooth density. The mean squared left side over $0<u<d$ is comparable to $\|(1-T_d)p_M\|^2$ by $1-\sin x/x\asymp (1-e^{-x})^2$ for $x\ge0$. This gives the second line. Instead integrate with density $d/(\pi(d^2+u^2))$ on the full line, using the second-norm triangle inequality and the Poisson formula. The mean squared first difference is then exactly twice the initial drop. This proves the last line. In particular no functional calculus contraction inequality for clipping a noncommuting observable has been used.

For the original complex heat pairing at $s\le w/8$ the first line of (27) holds for $p_M$ with the extra term $\eta_M\|B\|$ and an adjusted absolute constant. Apply that line to $p$ and use the Poisson formula on $p-p_M$ with the uniform bound (29) on the real interval and $2N_a\|B\Omega\|$ on the tail. With $J\le1$ and $M=L^{1+\beta}$ the extra term on the unit ball is $O(L^{-\beta}[1+\log(1+\log L)])$, uniformly in the amplitude of the original input.
