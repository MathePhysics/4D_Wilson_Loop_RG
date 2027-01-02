# Separating one group of Wilson measurements from an arbitrary other group

Work in one selected physical vacuum, with $U(t)=e^{itH}$, $\alpha_t=\operatorname{Ad}U(t)$ and $T_s=e^{-sH}$. A compact representative below means a uniformly bounded operation on the Haar link factors of **one fixed compact part of the near time face**, with identity on the other factors, having the specified action and adjoint on the embedded physical space in the ordered limit. It may change the links. Use the single common sequence and the fixed-period estimates of [the compact operations](../10-Time-faces/YM4_Face_Operators.md).

Let $\mathcal Q$ be a von Neumann algebra whose unit ball has such representatives with a common norm bound and a common compact enclosure. The [genuine sharp Wilson multipliers](../02-Reconstruction/YM4_Sharp_Multiplication.md) in a common compact enclosure have this property. For these use simultaneous simple functions with continuity labels, then bounded approximation on the embedded physical space. More generally the set admitting a reducing representative on fixed factors is a unital $*$-algebra. One can use the strong closure of the bounded families in the Hilbert ultraproduct, take its subalgebra commuting with the physical projection, and restrict to that projection. The restriction is a normal homomorphism with weakly closed image. Kaplansky approximation and diagonalisation on the separable physical sector give the representatives with the same norm bound.

## A normal product with a time margin

Let $\mathcal N$ be any von Neumann algebra such that
$$
             [\mathcal N,\alpha_t\mathcal Q]=0,\qquad |t|<g .
$$
Assume its small time enlargement $\mathcal N_+=\bigvee_{|t|<g/4}\alpha_t\mathcal N$ has a cyclic and separating vacuum. Then multiplication gives a faithful normal isomorphism
$$
              \mathcal N\ \overline\otimes\ \mathcal Q
                       \ \longrightarrow\ \mathcal N\vee\mathcal Q. \tag{1}
$$
No representative of $\mathcal N$ on a compact face is required. For a bounded other side, or for the commutant of a larger cone with $\mathcal Q$ strictly inside, use the [variants of (1) with exterior wedge cyclicity](#product-and-interpolation-using-only-wedge-cyclicity) below. In the second case we use the heat estimate on a small time enlargement of $\mathcal Q$.

### The heat estimate

For $0<s\le1$ consider the unit-ball image of the complex linear map
$$
             A\longmapsto (T_s A1,\overline{T_s A^*1})
                      \quad\text{in }\mathcal H\oplus\overline{\mathcal H}.
$$
It has distance at most
$$
                   C\exp(C E^{5/6}-c s E)                       \tag{2}
$$
from a linear space of dimension at most $\exp(C E^{5/6})$, for every $E\ge1$. For a general compact quantum operation use the [comparison inequality (9)](../10-Time-faces/YM4_Remote_Labels.md#summable-approximation-on-the-compact-face) and the [interval-power bound (3)](../10-Time-faces/YM4_Face_Operators.md#a-displaced-array) at one fixed positive heat on each side. Retain the comparison matrix through energy $E$ on both ends. The comparison heat on a vanishing square block costs at most $C e^{-cE}$ times the operation norm by the two Hilbert–Schmidt tails. The comparison energy count is at most $\exp(C E^{5/6})$ by the short-period bound used in [the proof of (29)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors). The elementary finite-dimensional quotient lift there gives a linear approximation on all compact families of rank and norm at most $\exp(C E^{5/6})$. At zero heat use the compression norm. Interpolation of the residual between these two **fixed** heats gives (2), changing constants if needed. Apply the resulting sandwich to the vacuum and project onto the physical sector. Take the sum of the two range spaces for the two actions. This gives the distance estimate even when the original choice of representative of $A$ was nonlinear.

Project the displayed map orthogonally onto this finite-dimensional space and choose a linear section of its range in $\mathcal Q$ of cost at most twice the rank in the quotient norm. For example lift a unit basis of the quotient with norm-one dual coordinates. The resulting map $P_E$ on $\mathcal Q$ has finite rank, normal scalar coordinates, and norm at most $\exp(C E^{5/6})$. The two vectors for $(1-P_E)A$ have zero retained projections, so their norm obeys (2) with an increased $C$ on the original unit ball.

### From heat estimates to the two vacuum orders

Use first $\mathcal N_+$ in place of $\mathcal N$ and decrease $g$ if necessary so $g\le1$. For $B\in\mathcal N_+$ give its graph vector the norm $m(B)=(\|B1\|^2+\|B^*1\|^2)^{1/2}$. For $D=(1-P_E)A$ the two functions
$$
       \langle B^*1,U(z)D1\rangle,\qquad
       \langle D^*1,U(-z)B1\rangle
$$
are the upper and lower analytic functions agreeing on $(-g/2,g/2)$. Their absolute values on $|z|=g/3$ are bounded by $m(B)\|D\|$. On the fixed fraction of this circle with $|\operatorname{Im}z|\ge g/6$ use (2) on $D1$ or on $D^*1$ with $s=g/6$. The logarithmic mean inequality at zero gives
$$
      |\omega(B(A-P_E A))|
                  \le C m(B)\|A\|\,\exp(C E^{5/6}-c g E).        \tag{3}
$$
In particular there are normal finite tensor sums approximating the vacuum pairing with summable errors in the predual of the spatial tensor product. To check this, subtract the finite sums for $E$ and $2E$ at dyadic $E$. The dimension of their combined scalar-coordinate span in $\mathcal Q_*$ is at most $\exp(C E^{5/6})$. Use a unit basis with dual norms one on this span. Each coordinate functional is evaluation at a contraction of $\mathcal Q$ by Hahn–Banach. Thus each normal functional on $\mathcal N_+$ in this expansion has norm bounded by (3) for the difference up to a numerical factor. The predual norm costs at most the dimension times this bound. The resulting series converges. The sum is a normal state, since on algebraic squares it is the original positive pairing and bounded strong approximation gives positivity in the completion.

The cyclic representation of that state is normal, as seen first on the dense vectors from algebraic tensors by normality of their vector functionals. The map from these vectors to the physical product vectors preserves inner products, and is onto after closure by cyclicity. This proves normal multiplication on $\mathcal N_+\overline\otimes\mathcal Q$.

### Faithfulness without an assumption on centres

Any nonzero projection $P$ in $\mathcal N$ has full central support in $\mathcal N_+$. Otherwise take a nonzero central projection $Z$ there with $ZP=0$. It commutes with $\alpha_t(P)$ throughout an open interval. [Borchers' projection lemma](https://pgrim.org/philosophersannual/pawebarts/halclif.pdf#page=28) gives $Z U(t)P=0$ for all real $t$. Taking the vacuum expectation and averaging would give $\omega(Z)\omega(P)=0$, by uniqueness of the zero-energy vacuum. This contradicts separation.

The kernel projection for the larger multiplication map belongs to $Z(\mathcal N_+)\overline\otimes Z(\mathcal Q)$. The kernel projection for the smaller map belongs to $Z(\mathcal N)\overline\otimes Z(\mathcal Q)$ and is dominated by the larger one. Represent both over the same abelian $Z(\mathcal Q)$, using separability. Wherever the smaller projection has a nonzero fibre, the larger central fibre must be one by the preceding paragraph. A nonzero smaller projection would therefore put $1\otimes e$ in the larger kernel for a nonzero projection $e\in Z(\mathcal Q)$. Multiplication on this factor is the original faithful action. This proves (1).

## Removing a strictly interior or exterior site

Take finitely many mutually strictly spacelike separated compact assignments with bounded double-cone enclosures and spare margins. In each take an algebra $\mathcal Q_i$ as above. One of the $\mathcal Q_i$ may instead be the **entire** algebra of its enclosing double cone, with no hypothesis on lifts. Multiplication identifies their join with the spatial tensor product. Indeed split off one compactly represented factor at a time by (1), taking for the other side the join of slightly enlarged double cones about the remaining sites. The other side is separated by the vacuum by bounded enclosure, so the first variant of (1) applies. The same product assertion holds with any one compactly represented site replaced by its full slightly enlarged local algebra if the other sites have compact representatives.

In particular, suppose every site has compact representatives, and
$$
       X=X^*\in\bigvee_i\mathcal Q_i,\qquad
             X\in M_{R+d}\cap M_{R-d}' .
$$
If site $i$ fits strictly in the smaller double cone or strictly in the spacelike exterior of the larger one, then
$$
                           X\in\bigvee_{j\ne i}\mathcal Q_j.       \tag{4}
$$
Enlarge just that site to include small real time translates. In the faithful tensor product with all the other factors take a positive normal slice on those other factors. The resulting Hermitian $X_\phi$ is in $\mathcal Q_i$ and commutes with $\alpha_t\mathcal Q_i$ on a common open interval. This follows by slicing the original commutators, using the inner membership in the first case and the outer membership in the second. Thus $X_\phi$ commutes with its own time translates there. The integral from $0$ to $u$ of the imaginary vacuum autocorrelation vanishes for small $u>0$, so
$$
              \int_{E>0}\frac{1-\cos(u E)}{E}\,d\mu_{X_\phi1}=0.
$$
Positivity for a countable dense set of $u$ and uniqueness of the vacuum give $X_\phi1=\omega(X_\phi)1$. Separation makes this slice scalar. Normal slices separate the product, proving (4). If the one site to be removed is the unrestricted site the same argument works directly in its enlargement.

Consequently for arbitrary bounded joint functions of the genuine sharp measurements at these sites both memberships remove **all** the sites strictly off the layer. There is no coefficient norm condition and the controls can have continuous spectra. If the sites have radii at most $C_0d$ and the actual link supports lie within these spatial enclosures, the remaining sharp row function is measured in the spatial layer of half-width $(1+2C_0)d$. For a finite-energy such column $a$, the [connected-layer bound (8)](../07-Grids-and-energy/YM4_Grid_Energy.md#energy-for-a-connected-spherical-layer) therefore gives
$$
        \int_{0<E\le\lambda} E\,d\mu_a(E)
               \le C_{C_0}\min(1,d\lambda)\|H^{1/2}a\|^2 .
$$
This last bound has the full first moment on the right. It does not replace it by the initial drop. The removal proof assumes membership in the indicated joint algebra. It makes no assertion that an arbitrary admissible kernel has such a presentation.

## A finite-drop result with both full complementary regions

One can allow arbitrary operations on **both** complementary regions without a condition on their representatives. Let
$$
          d<b<R,\qquad
          \mathcal B_b=M_{R-b}\vee M_{R+b}' .
$$
Take any compactly represented $\mathcal Q$ strictly between them, in the sense that $\mathcal Q\subset M_{R+b-\epsilon}\cap M_{R-b+\epsilon}'$ for some $\epsilon>0$. Then
$$
 \boxed{\displaystyle
    (M_{R+d}\cap M_{R-d}')\ \cap\ (\mathcal B_b\vee\mathcal Q)
                       \ \subset\ \mathcal Q .}                  \tag{5}
$$
Indeed choose a small enlargement $\mathcal B^+=\bigvee_{|t|<a}\alpha_t\mathcal B_b$ with $4a<\min(\epsilon,b-d)$. Both $\mathcal Q$ and the displayed relative commutant commute with $\mathcal B^+$. For the exterior this uses containment of the oppositely time-shifted outer cone in $O_{R+b}$. Use the second variant of (1) below for $\mathcal B^+$ and $\mathcal Q$, with the heat estimate on a small time enlargement of $\mathcal Q$. Each Hermitian slice over $\mathcal Q$ belongs to $\mathcal B_b$ and commutes with $\mathcal B^+$. In particular it is in $\mathcal B_b'\subset M_{R+b}$, where the vacuum separates. Hence it commutes with its own small time translates and is scalar by the argument of (4). This proves (5).

In particular take $\mathcal Q$ generated by genuine sharp measurements strictly inside the two polar parts $S_{e,\kappa}$ of [the polar estimate (AM)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#joint-observables-on-both-polar-regions), within a common compact link enclosure. Then **(AL) holds** for every admissible observation in $\mathcal B_b\vee\mathcal Q$, with a constant at most $C/\kappa^2$, simultaneously for all $d\le s\le R$ and all $b>d$. Indeed (5) puts the observation in the polar algebra, so (AM) applies to its entire vacuum column. The two complementary regions can be used jointly with the polar measurements and $b-d$ can be arbitrarily small. The proof uses no first energy moment and the constant does not involve the splitting norm. The displacement argument (BG) alone required a bulk clearance of order $s$ at the scale $s$.

## Removing compact operations when the retained part is unrestricted

There is a different way to put the compact representatives on the part being removed. Let $\mathcal Q$ have the compact representatives above, and suppose $\mathcal N\subset\mathcal F$ where multiplication on $\mathcal F,\mathcal Q$ gives (1) and either $\mathcal F$ is a factor or the vacuum separates $\mathcal F$. Suppose also that $\alpha_u\mathcal N\subset\mathcal F$ on some open interval about zero and that the vacuum separates $\mathcal Q$. Assume also that $\mathcal F$ commutes with $\alpha_t\mathcal Q$ for $|t|<g$. Then
$$
   X\in\mathcal N\vee\mathcal Q,\qquad
   [X,\alpha_t\mathcal Q]=0\quad(|t|<g)
                         \quad\Longrightarrow\quad X\in\mathcal N . \tag{6}
$$
Inside $\mathcal F\vee\mathcal Q$ take the commutant of all the indicated translates, intersecting the commutant with this join. Call the result $\mathcal R$. It contains $\mathcal F$. If $\mathcal F$ is a factor, by (1) and [Ge–Kadison, Theorem A](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-kadison/1990s/1996_OnTensorProductsOfVonNeumannAlgebras.pdf#page=5) it is $\mathcal F\overline\otimes\mathcal Q_0$ for a subalgebra $\mathcal Q_0\subset\mathcal Q$. Any Hermitian member of $\mathcal Q_0$ commutes with its own small time translates. As in (4) it is scalar. Thus $X\in\mathcal F$ and the intersection with $\mathcal N\overline\otimes\mathcal Q$ is $\mathcal N$ by taking a normal state on the second factor. In this case the extra time enlargement of $\mathcal N$ is unnecessary.

Here is why the same result holds for arbitrary $\mathcal F$ with the stated enlargement. Use (1) to work in the spatial product $\mathcal F\overline\otimes\mathcal Q$. Disintegrate over $Z(\mathcal F)\otimes1$, which is contained in $\mathcal R$. In almost every fibre we have
$$
    \mathcal F_\lambda\otimes1\ \subset\ \mathcal R_\lambda
             \ \subset\ \mathcal F_\lambda\overline\otimes\mathcal Q .
$$
The first algebra is a factor, so the same theorem puts $\mathcal R_\lambda=\mathcal F_\lambda\overline\otimes\mathcal Q_\lambda$. One cannot yet infer scalarity in this fibre, since the time translations need not preserve the disintegration.

For each $\phi\in\mathcal Q_*$ let $x_\phi=(\operatorname{id}\otimes\phi)X\in\mathcal N$. Every nonzero projection in $\mathcal N$ has full central support in $\mathcal F$, by the projection argument after (3) using the enlargement of $\mathcal N$. Apply this to the nonzero spectral projections of $|x_\phi|$ above rational levels below its norm. It follows that
$$
     \|(\operatorname{id}\otimes\phi)X_\lambda\|=\|x_\phi\|
                                  \quad\text{almost everywhere}.
$$
The slice on the left is the fibre of $x_\phi$ by normality of the slice on the unchanged second leg. Since $\mathcal Q_*$ is separable, a single full measure set works for **all** $\phi$, using the bound $\|X\|$ for the slice maps. Thus on that set every normal functional annihilating $\mathcal Q_\lambda$ also annihilates every second-leg slice $(\psi\otimes\operatorname{id})X$, $\psi\in\mathcal F_*$. By weak-star closedness these slices lie in $\mathcal Q_\lambda$. Each such constant slice tensored with $1$ on the first leg therefore belongs to $\mathcal R$. Here one uses the direct integral of the intermediate algebra itself, valid since it contains the diagonal algebra. Now use the commutation interval on the **original** Hilbert space. The constant slices are scalar by (4), first for the Hermitian parts. Hence $X\in\mathcal N$. This argument uses neither normal representations of $\mathcal N$ on the individual fibres nor compact representatives for the algebra generated by translates.

Take any $\mathcal N\subset M_{R+d}\cap M_{R-d}'$, and a compactly represented algebra $\mathcal Q\subset\mathcal B_b$, $b>d$. Then
$$
     (M_{R+d}\cap M_{R-d}')\cap
       (\mathcal N\vee\mathcal Q)
                         =\mathcal N .                            \tag{7}
$$
Choose $d<a<b$ and take $\mathcal F=M_{R+a}\cap M_{R-a}'$. It contains a time enlargement of $\mathcal N$ and commutes with small time translates of $\mathcal B_b$. The vacuum separates $\mathcal F$ by bounded enclosure. Thus the first variant of (1) supplies the spatial product with $\mathcal Q$. In the proof of (6) take $\mathcal R$ to be the part of $\mathcal F\vee\mathcal Q$ commuting with all sufficiently small time translates of $\mathcal B_b$. Both $\mathcal F$ and the given $X$ still lie in it. The fibre and constant-slice proof is unchanged. Each resulting constant slice lies in $\mathcal Q\cap\mathcal B_b'\subset M_{R+b}$, so the vacuum separates it and (4) applies. This needs no separation for the two complementary regions together.

In particular the **entire polar algebra** is now allowed as the retained part, since it is in the given relative commutant by isotony and locality. Equation (7) followed by (AM) proves (AL) for its joint algebra with the compactly represented part of the two sides on admissible inputs, uniformly even as $b-d$ tends to zero. A single operation on the two sides is allowed without separate compact representatives on either side. No bounded expansion into products is required.

## What this gives without any presentation of the spherical operation

For any compactly represented $\mathcal Q\subset M_r$ with $r<s$, one has a type I factor
$$
                    \mathcal Q\subset F\subset M_s .             \tag{8}
$$
Apply the [interpolation argument below](#product-and-interpolation-using-only-wedge-cyclicity) with $\mathcal M=M_s$ and $\mathcal N=M_s'$. There is a small cone strictly inside $O_s$ spacelike to $O_r$. Use the heat bound on a small time enlargement of $\mathcal Q$ and the two isometries in that small cone.

In particular take any finite partition $P_i$ of genuine sharp interior measurements strictly inside $M_{R-d}$, omitting zero branches. With $\mathcal Q$ the algebra of that partition, the standard representation of the second algebra is the diagonal on $\mathbb C^m$, with $m$ the number of branches. The full $M_m$ in (8) has **exactly** these diagonal projections. Every admissible $X$ commutes with it. Thus in [the construction of noncommuting interior lifts](../10-Time-faces/YM4_Remote_Labels.md#noncommuting-interior-measurements) the existence of extending matrix units for an arbitrary fixed such partition follows from the Wilson heat estimate. They can be chosen in any slightly larger interior cone. In the hypotheses on the link multiplicities and continuity labels there one can keep the diagonal projections literally and the exterior exclusions of (18). On identifying the blocks by those lifted units, the representatives of $X$ have the same operator in every diagonal block, with zero off-diagonal blocks. The identifications depend on the physical split and may change the remaining links.

There is a simultaneous version. If the measurements are contained in finitely many mutually strictly spacelike smaller cones with slightly enlarged cones still inside the inner ball and still mutually spacelike, take (8) separately in the enlargements. Their full matrix algebras commute and their unital product represents the simple tensor matrix algebra faithfully. Its diagonal is the product partition and $X$ commutes with all the separate matrix units. Each individual lifting of the matrix units to the same microscopic row need not be supported on just the links of its own small cone. The simultaneous statement for the commutation can use the single finite matrix algebra and the product diagonal.

Finally, when $M_s$ is a factor, (6) gives the exact identity
$$
        M_s=\left(\bigvee_{|t|<g}\alpha_t\mathcal Q\right)
                                \vee(M_s\cap\mathcal Q'),         \tag{9}
$$
for every $0<g<s-r$. In fact use the second variant of (1) with $\mathcal F=M_s'$ in the factor case of (6) and use the intermediate algebra in its proof. Taking its commutant gives (9). This is a generation statement with one specified compact algebra and its time translates. It does not establish that the unmeasured factor in (8) is itself generated by the measurements on the other links.

## Compactness with only the vacuum norm of a Hermitian observable

For the same compactly represented $\mathcal Q$ let
$$
        K_\mathcal Q=\overline{\{A1:A=A^*\in\mathcal Q\}}^{\,\mathbb R}.
$$
If $1$ separates $\mathcal Q$, then $T_s|_{K_\mathcal Q}$ is compact for every $s>0$. This assertion uses the **ordinary Hilbert norm** on the real space. To prove it, (2) before applying the sandwich to the vacuum gives norm precompactness of $T_s A T_s$ for $A$ in the operator unit ball. Here no section is needed, since the approximating subspace on the full families may simply be compressed. Consequently
$$
        \sup_{P\in\mathcal Q\ {\rm projection},\ \omega(P)\le u}
                            \|T_s P T_s\|\longrightarrow0
                              \quad(u\downarrow0).
$$
Indeed such projections converge strongly to zero on the dense $\mathcal Q'1$ and hence everywhere. Norm precompactness forces norm convergence of the sandwiches.

For $A=A^*$ with $\|A1\|\le1$ discard the spectral part $P=1_{\{|A|>n\}}$. Its probability is at most $n^{-2}$ and
$$
               \|T_s P A1\|\le\|T_s P T_s\|^{1/2}.
$$
The retained part costs at most $n$ in operator norm and its heated columns are precompact by (2). This proves the claim on taking the two limits in that order. Applying $H^k T_{s/2}$ on the output gives compactness in every fixed graph norm as well. The proof imposes no common bound on the norms of the original Hermitian operators.

For an abelian algebra of genuine sharp measurements there is the quantitative estimate
$$
       \|T_s|_{\overline{\mathcal Q1}}\|_{\rm HS}^2
                     \le \exp(C s^{-5}),\qquad 0<s\le1 ,        \tag{10}
$$
where the closed span is complex. For any finite partition use the orthonormal vectors $P_i1/\sqrt{p_i}$, $p_i=\omega(P_i)>0$. Their squared output norms sum to at most $\sum_i\|T_s P_i T_s\|$, since $P_i$ is a projection. Apply [the interval estimate (27)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors) at duration zero. Refinement proves (10). The same bound holds on the compact-reading space for the map from the **ordinary probability** $L^2$ of all raw links in a fixed compact row box to the heated reflection space. Indeed a label indicator then has column $B_i1$ for its positive compression $0\le B_i\le1$, and $\|T_s B_i1\|^2\le p_i\|T_s B_i T_s\|$ by factoring $B_i^{1/2}$. This last statement uses no physical assignment of the raw labels.

## Arbitrarily short Euclidean windows

The same conclusions (1), (4)–(7) apply if the compact side consists of physical multiplication operators by bounded functions in the measured **germ** of a fixed compact box. Here such a function belongs to the probability closure of the observations in $[-u,u]$ for every $u>0$. For the application suppose its multiplication reduces the physical row space. The commutations in (1) and region memberships in (4)–(7) are still imposed. This includes the [limits of joint predictions and their second moments](../10-Time-faces/YM4_Separated_Rows.md#locality-of-short-time-predictions-and-their-second-moments) under the conditions there.

To prove it, take any finite partition $P_i$ from these germ multipliers, with probabilities $p_i$. Approximate the partition in the selected probability space by unaltered compact history partitions $D_{i,u}$ on $[-u,u]$, in ordinary second norm as $u\downarrow0$. Bounded approximation of each indicator followed by choosing the largest approximating value gives simultaneous partitions with ties broken in a fixed order. The [common remote-face identity](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell) for the interval operator $Y_{i,u}$ gives for physical $v,w$
$$
    \langle v,Y_{i,u}w\rangle=
        \mathbb E[\overline{V_{-u}(v)}D_{i,u} V_u(w)]
                    \ \longrightarrow\ \langle v,P_i w\rangle .
$$
Use second-norm continuity of the two columns, then bounded convergence in probability against their integrable product. For an arbitrary compact history the conditioning step uses just the two exterior arcs, as in [the RG replacement](../../Working/YM4_History_RG.md). The estimate on the whole interval in (27) is uniform as $u$ decreases. Lower semicontinuity for the finite sum therefore proves
$$
              \sum_i\|T_s P_i T_s\|\le \exp(C s^{-5}) .          \tag{11}
$$
This gives (10) for the entire measured germ of physical multipliers.

Here is a direct proof of normality in (1) using just (11). It also gives a squared estimate on all the conditional functionals at once. Let $\mathcal K$ be the completion of $\mathcal N_+$ in the graph norm $m(B)$ used in (3), and let $\lambda_i(B)=\omega(BP_i)$. Then
$$
                \sum_{p_i>0}\|\lambda_i\|_{\mathcal K^*}^2/p_i
                              \le \exp(C g^{-5}) .               \tag{12}
$$
Indeed in the proof of (3) use $P_i$ in place of $D$ and choose $B_i$ individually with $m(B_i)\le1$. On either side of the real diameter the sum of the squared moduli of the analytic functions divided by $p_i$ is bounded by $\sum_i\|T_{|\operatorname{Im}z|}P_i T_{|\operatorname{Im}z|}\|$. Use (11). On a thin rhombus of real half-width $g/3$ multiply the vector by $\exp(-C' g^{-5}(1-(3z/g)^2)^{-5})$. Choose the angles at the tips small and $C'$ large, as in [the history estimate](../08-Currents-and-forces/YM4_Local_Current.md#arbitrary-functions-of-the-observed-labels). The maximum principle gives (12) at zero. Take the suprema over the $B_i$ after this estimate.

Represent the abelian algebra on its ordinary probability space. Equation (12) gives a bounded functional on square-integrable $\mathcal K$-valued functions, initially on simple functions by $\sum_i1_i B_i\mapsto\sum_i\omega(B_i P_i)$. Its representing vector is a square-integrable field of graph functionals. Each graph functional restricts to a normal functional on $\mathcal N_+$ by the graph embedding $B\mapsto(B1,\overline{B^*1})$. Simple field approximation in second norm therefore gives a normal extension of the vacuum product pairing to the spatial tensor product. Under the explicit cyclicity and separation hypotheses on $\mathcal N_+$ at (1) the cyclic and central-support argument there applies unchanged. In particular this proof needs no common bound on a presentation of the germ multipliers by compact near-row matrices.

## Uniform convergence of predictions as the observation window shrinks

Fix $s>0$ and use any decreasing family of probability sigma fields $\mathcal G_h$ of compact observations inside $[-h,h]$ in a common spatial box. Write $P_h$ for their ordinary conditional expectations and $P_*$ for the projection on the intersection of their closed spaces. In particular one may use the entire microscopic field in each such window. With the [row realisation (27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell),
$$
        \lim_{h\downarrow0}\|(P_h-P_*)V_0 T_s\|_{\mathrm{op}}=0 . \tag{13}
$$
This result is for the whole input unit ball, with no assumption on its local assignment. It does not require a spacing or entropy bound on the observation times.

Here are the details. On a fixed interval $[-a,a]$ with $0<a<s/2$ the operators
$$
                  T_{s-a}Y_D T_{s-a},\qquad |D|\le1
$$
for all compact readings in the box form a norm precompact set on the physical space. One can use the comparison approximation (29) for the whole interval with the same finite-dimensional range on the table space of all readings. Equivalently, (27) gives a vector measure of bounded variation on the event algebra and the **linear finite-rank approximations** of (29) give the needed compactness. For the latter use one common comparison period and basis. The quotient lift depends only on the fixed box, interval and retained matrix, and applies on the normed space of all bounded families, just as in [the compact-face approximation](../10-Time-faces/YM4_Remote_Labels.md#summable-approximation-on-the-compact-face). Taking bounded probability limits preserves inclusion in the norm compact closure by weak convergence of the pairings.

As $\mathbb P_\nu(E)\to0$, the sandwiches for $1_E$ tend uniformly to zero in norm. In fact their pairings are integrals against fixed integrable products of two outside row vectors, giving weak convergence, and the norm precompactness applies. For $\|v\|\le1$, $w=T_s v$, $E\in\mathcal G_h$, $h<a$, it follows that
$$
     \mathbb E[1_E |V_0 w|^2]\le
             \|T_{s-a}Y_{1_E}T_{s-a}\|+C\sqrt{h/s}.
$$
Indeed padding the smaller interval gives the same sandwich with $h$ in place of $a$. Its pairing with $v$ is the expectation with $\overline{V_{-h} w}V_h w$ instead of the row square. The change costs the displayed error by the heat spectrum and Cauchy–Schwarz. Conditional Jensen applied on $\{|P_h V_0w|>K\}$, of probability at most $1/K^2$, now shows
$$
    \lim_{K\to\infty}\limsup_{h\downarrow0}
           \sup_{\|v\|\le1}\mathbb E\big[|P_h V_0 T_s v|^2
                              1_{\{|P_h V_0 T_s v|>K\}}\big]=0 . \tag{14}
$$
This does not require a moment of order greater than two.

For any sequence $h\downarrow0$ and unit-ball inputs $v_h$ tending weakly to zero, put $p_h=P_h V_0 T_s v_h$. For every $\mathcal G_h$-measurable $|D|\le1$,
$$
        |\mathbb E[\overline{p_h} D]|
          \le |\langle v_h,T_{s-a}Y_D T_{s-a}1\rangle|
                                       + C\sqrt{h/s}.
$$
Use the same padding and replace the zero row by the row at $-h$. Norm precompactness gives convergence to zero uniformly in $D$. Thus $p_h\to0$ in first norm, and (14) gives second-norm convergence. For a general sequence pass to a weakly convergent subsequence of the inputs, subtract its fixed weak limit and apply strong convergence of the decreasing projections to that fixed part. On the remainder $\|(P_h-P_*)u\|\le\|P_hu\|$. This proves (13).

For instance (13) applies uniformly to the normalised columns $T_l(1-T_l)a/\sqrt J$ of [the finite comparison (A)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) at any fixed $l>0$ in its dyadic range. Use $s=l/2$ and the band estimate (B) and tail bound there to see that $T_{l/2}(1-T_l)a/\sqrt J$ is bounded, independently of $d$ and the original operator norm. The argument keeps $l$ fixed. It gives neither a uniform rate as $l$ decreases nor an identification of the full microscopic germ with the physical interior measurements.

### A bound on weakly null inputs

For fixed $0<h<s/4$ one has the more quantitative assertion
$$
    v_n\rightharpoonup0,\quad \|v_n\|\le1
       \quad\Longrightarrow\quad
   \limsup_n\|P_h V_{-h} T_s v_n\|_2\le C\sqrt{h/s}.              \tag{15}
$$
In fact $p_n=P_h V_{-h}T_s v_n$ tends to zero in first norm by the same compact sandwich, now without a change of the left row. For fixed $\epsilon>0$ set $E_n=\{|p_n|>\epsilon\}$. For $w_n=T_s v_n$ and $b_n=\|1_{E_n} V_{-h}w_n\|_2$, the rare event estimate gives
$$
     b_n^2\le
        |\mathbb E[1_{E_n}\overline{V_{-h}w_n}\,V_hw_n]|
                      + b_n \|V_hw_n-V_{-h}w_n\|_2
           \le o(1)+ C b_n\sqrt{h/s}.
$$
Use $\|p_n\|_2^2\le\epsilon^2+b_n^2$ and send $\epsilon$ to zero. The same estimate holds with the row at any point of $[-h,h]$ by the heat difference bound.

### Compactness under the finite-interval normalisation

Let $a_n$ be centred physical columns whose row values are measured in the germ of one fixed compact box. Suppose
$$
     \|1_{[0,1/R]}(H)a_n\|^2+
            \sup_{b\ge1/R}\|1_{[b,2b]}(H)a_n\|^2\le C_0 .        \tag{16}
$$
Then $T_s a_n$ is precompact for every fixed $s>0$, **without** a bound on $\|a_n\|$. The low-band hypothesis is automatic for the normalisation $J=1$ of (A). Indeed (B) summed after division by $E$ over dyadic intervals below $1/R$ bounds the low mass by $C J$. All other bands use the estimates in the proof of (B). Thus the result applies to genuine sharp compact readings at that normalisation, even for varying widths.

For $0<h<\min(R,s/4)$ use the ordinary time average
$$
                     Y_{n,h}=h^{-1}\int_0^h V_t a_n\,dt .
$$
This belongs to the space of all compact observations in $[-h,2h]$ in the same box, by the germ hypothesis and second-norm continuity. Riemann sums may use the compatible mesh. The stationary Gram identity gives
$$
       \|Y_{n,h}\|_2^2
            \le \int \min(1,2/(hE))\,d\mu_{a_n}
            \le C C_0 (1+\log(R/h)).
$$
For any weakly null unit-ball sequence $v_n$, the pairing of $T_s a_n$ with $v_n$ differs from that of $Y_{n,h}$ with $V_0 T_s v_n$ by $O_s(\sqrt{C_0} h)$. Indeed (16) gives a uniform bound on $\|HT_s a_n\|$ by dyadic summation. By (15) on the larger window the upper limit of the absolute pairing is therefore at most
$$
         C_s\sqrt{C_0} h+
         C\sqrt{C_0(h/s)(1+\log(R/h))}.
$$
Let $h$ decrease to zero. This proves precompactness by subtracting a weak limit on any weakly convergent subsequence of the bounded heated vectors and using the normalised remainders if their norms stay away from zero. The conclusion holds in every fixed graph norm by spending half the heat first.

In particular a violation of (A) in this measured class with maximal heat lengths bounded below has, after normalisation, a subsequence with a nonzero strong limit at some fixed positive heat. This argument permits a logarithmic divergence of the unheated squared norms. It does not put an arbitrary near-face operator column into the measured germ.

## Product and interpolation using only wedge cyclicity

We spell out the representation issue in (1) and (8). The reconstruction gives cyclicity on exterior **wedges**, by the open translation argument of [Proposition 4](../../../FACTORIALITY_4D.md#L183). This ensures separation on bounded regions. We do not use cyclicity on an individual bounded cone.

Here is the useful variant of (1). Let $\mathcal Q$ be a boundedly enclosed algebra satisfying the heat estimate (2), and $\mathcal N$ any algebra commuting with its real time translates through $|t|<g$. The argument also works when bounded enclosure is replaced by commutation, with spare time margins, with a distant wedge. Take $\mathcal L=(\bigvee_{|t|<g/2}\alpha_t\mathcal Q)'$, reducing $g$ if needed. Then $\mathcal L$ contains $\mathcal N$ and its small time translates, and the vacuum is cyclic for $\mathcal L$ by the wedge. When using bounded compact representative families, the distant-wedge commutation can also be obtained by placing the compact supports on the far side of one coordinate plane, using the [time-face commutation argument](../10-Time-faces/YM4_Face_Operators.md#commutation-and-the-physical-representation) with that one cut.

There are two versions of the argument.

1. If $\Omega$ separates $\mathcal N$, first apply the normal-state proof (3) on $\mathcal L,\mathcal Q$. The graph seminorm on $\mathcal L$ suffices. Normal multiplication follows by cyclicity of $\mathcal L$ and hence of the joint algebra. Every nonzero central projection of $\mathcal L$ has positive vacuum expectation by cyclicity. Every nonzero projection of $\mathcal N$ has positive vacuum expectation by separation on $\mathcal N$. Thus the projection argument after (3) applies to $\mathcal N\subset\mathcal L$, giving full central support in $\mathcal L$ for each nonzero projection of $\mathcal N$. The same kernel argument over $Z(\mathcal Q)$ gives faithfulness on $\mathcal N\overline\otimes\mathcal Q$. In that argument a nonzero $1\otimes e$ in the larger kernel is impossible because the representation of $\mathcal Q$ on the full Hilbert space is its original faithful one.
2. If $\mathcal N$ need not have a separating vacuum, use the heat bound on the small time enlargement $\mathcal Q_+=\bigvee_{|t|<g/8}\alpha_t\mathcal Q$. This is available from the single-letter estimate for the full enclosing cone, or for compact representatives from [the two-return argument](../03-Conditional-prediction/YM4_Conditional_Prediction.md#compactness-without-a-hypothesis-on-the-finite-section-angular-insertions). Now use the normal-state proof on $\mathcal L,\mathcal Q_+$. It still has a positive time margin. The vacuum separates $\mathcal Q_+$ by the exterior wedge. Every nonzero projection of $\mathcal Q$ has full central support in $\mathcal Q_+$ by the projection argument. Apply the kernel argument **over $Z(\mathcal L)$** to deduce faithfulness on $\mathcal L\overline\otimes\mathcal Q$, then restrict to the spatial product with $\mathcal N$. Thus the unbounded exterior side, or a joint bulk side, is permitted. In particular this application does not need the vacuum to be separating for the commutant of a bounded cone.

For the interpolation assertion, suppose $\mathcal Q\subset\mathcal M$ is a strict inclusion with a spare time interval as above and $\mathcal M\cap\mathcal Q'$ contains the algebra of an open double cone. Take $\mathcal N=\mathcal M'$ in the second version. In the physical representation the commutant of the joint algebra contains two isometries with orthogonal ranges by [the local isometry argument](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1429), which uses cyclicity on its translated **subtheory** and separation for the physical bounded cone. Thus it contains a countable family of isometries with pairwise orthogonal ranges. On the tensor product of any faithful normal representations of $\mathcal M',\mathcal Q$, amplify the first representation by a countably infinite multiplicity. This gives the same property for the commutant on the product. The two representations of the spatial product are now unitarily equivalent.

For completeness each faithful normal representation on a separable space embeds isometrically in a countable amplification of the other. Decompose the first into countably many cyclic pieces. Its normal vector functionals on the other von Neumann algebra lift to trace-class functionals on the ambient bounded operators by predual duality. For a positive functional take a Hermitian lift and use the positive part to obtain a dominating sum of positive vector functionals. The map from the cyclic space of this sum in the amplification to the prescribed cyclic space, defined on algebraic columns by using the same algebra element, is a contraction with dense range by domination. Its adjoint polar isometry gives the required embedding. A countable amplification in turn embeds in the original representation by the isometries in its commutant. Intertwining embeddings in both directions give a unitary intertwiner: for embeddings $U:H_1\to H_2$, $V:H_2\to H_1$, use $U$ on the orthogonal sum of $(VU)^k(H_1\ominus V H_2)$, $k\ge0$, and $V^*$ on the remaining space. All summands are reducing.

In this product representation use the full bounded operators on the second space. They contain $\mathcal Q$ and commute with $\mathcal M'$, giving the interpolating type I factor. In the finite partition case choose the faithful diagonal representation on as many coordinates as there are nonzero branches. All extra multiplicity was put on the first side. This proves the matrix-unit assertion without a cyclic vacuum assumption for the gap. An exhaustion by such interpolations also proves hyperfiniteness for any of the open, strictly exhaustible regions used in the prediction argument.

For the commutant of a hyperfinite algebra in this discussion one may use a countable amplification of its standard representation. The standard commutant is anti-isomorphic to the algebra by modular conjugation. Any faithful normal representation on a separable space embeds into the amplification as above, so its commutant is a corner in the amplified standard commutant. When the physical commutant itself contains two isometries with orthogonal ranges, the same equivalence proof avoids the corner entirely. This applies to the commutants of bounded open cones via their exterior wedge.
