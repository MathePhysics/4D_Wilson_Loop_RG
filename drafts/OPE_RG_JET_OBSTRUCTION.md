# A lower bound on the Taylor cutoff in the deterministic RG estimate

Consider the compactness argument of [P, Section 7.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1018). A small finite jet is used to bound the full deterministic image of an ordinary rooted mark. How many Taylor orders can this require?

We give a test **on the regular branch** of the actual flat-reference blocking transformation of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2048). It uses only closed, gauge-invariant functions. It shows a limitation of a bound uniform on the analytic record ball. It is not an example of an OPE deficit in the Yang–Mills measure.

## 1. The claim and its scope

Take the fixed small regular thresholds, chart radii and positive support exponents of the top-level construction in [I, lines 3080–3114](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3080) and [P, lines 1033–1044](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1033). We use a sufficiently small fixed enlargement of the weak plaquette region and small fixed link charts. The only smallness needed for the example is the spectral separation in Section 2 below. It is independent of the size of the support and of the Taylor order. Write $\|\cdot\|_*$ for the sum at one root of the local chart bounds times the support exponent. Let $\mathcal T$ be the ordinary deterministic substitution at the common limiting classical reference, including inverse drift. Let $\mathcal J_{\leq n}$ be the Taylor coefficients at identity through ordinary degree $n$, including the constant, in P's tree variables.

For a passing field $V$, denote the unlabelled regular value of the output mark by $(\mathcal T F)(V)$. Define
$$
 b_n=\sup\big\{|(\mathcal T F)(V)|
      \,|\, V\text{ passing},\ \|F\|_*\leq1,\
                                \mathcal J_{\leq n}F=0\big\}\; ,
 \tag{1}
$$
where the supremum includes single records on arbitrarily large finite boxes. The test below has a regular formula on the whole weak box. If a rule on the other real branches is needed, use that formula only when the individual plaquette tests of the box pass, and zero when any fails. Store all decisions and their prescribed neighbourhoods in the support. These are the same local pass decisions as for the whole folded record of [P, line 1042](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1042). We never continue a decision itself across its boundary.

**Proposition.** There are positive constants $c,C$ at fixed block such that for every integer $n\geq1$,
$$
 \boxed{\displaystyle b_n\geq c\exp\!\big(-C(1+\log(n+1))^4\big)\; .}
 \tag{2}
$$
The supremum over passing outputs can even be tested on one periodic field repeated on the cover. In particular if the required remainder factor on the whole unit ball is at most $C_0M^{-\alpha D}$, with $C_0$ fixed and $\alpha>0$, then for large $D$ one needs
$$
 n+1\ \geq\ \exp(c_\alpha D^{1/4})\; .
 \tag{3}
$$
This necessity concerns this **particular sufficient estimate** for fixed-separation convergence. There may be other ways of controlling a physical difference which do not require (1) to be so small.

## 2. A local gauge-invariant four-form

Work in a faithful unitary representation of dimension $d$. For a positive integer $R$ let $B=[0,R]^4$ on the input grid, rooted at the origin. Choose real smooth functions $b_i(x)$ indexed by its vertices, with $\sum_i b_i(x)^2=1$. Use products of one-dimensional weights. On $[j,j+1]$ the only nonzero weights are $\cos\omega(t-j)$ at $j$ and $\sin\omega(t-j)$ at $j+1$, where $\omega$ is smooth from $0$ to $\pi/2$ and is constant near both ends with the corresponding endpoint values. These functions and their first derivatives have fixed bounds. At a vertex exactly its own weight is one.

For vertices in a common unit cube choose coordinate paths between them inside their smallest rectangular face, with the reverse path used for reversed endpoints. Write $U_{ij}$ for their transports, transforming by $g_i U_{ij} g_j^{-1}$, and use $U_{ii}=1$. For use in Section 4 group the axes into $(1,2)$ and $(3,4)$, numbering them from one here. In each two-plane choose the path from the lexicographically smaller projected endpoint to the larger by changing coordinates in order, using its reverse in the opposite direction. Concatenate the two planar paths in the order of the planes for the lexicographically ordered four-dimensional endpoints, and reverse the entire path for reversed endpoints. On a product of commuting planar fields the result is the product of the two chosen planar transports. Each path has length at most four.

On the fixed vector space $\bigoplus_i\mathbb C^d$ form the matrix
$$
 A(x)_{ij}=b_i(x)b_j(x)\,U_{ij}\; ,
$$
with zero entries if the two weights have disjoint supports. Use the inverse transport on a reversed link also in complex charts. Gauge transformations act by a block diagonal similarity independent of $x$.

At each point at most sixteen vertex weights are active. On a real configuration with weak plaquettes, compare all the paths in that cube with transports through one vertex. The comparison loops are filled by a bounded number of its plaquettes. Telescoping products of unitary conjugates, as in [C, line 998](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L998), bounds each difference by a fixed multiple of the maximum defect. With the comparison transports the matrix is an orthogonal rank-$d$ projection, by $\sum b_i^2=1$. A link variation of maximum size $\rho$ on a complex chart changes $A$ by $O(\rho)$, since the paths have bounded length. Thus for small enough fixed threshold and radius the operator norm distance to an orthogonal projection is less than $1/4$, independently of $R$. Define
$$
 P(x)=\frac{1}{2\pi i}\oint_{|\zeta-1|=1/2}
                               (\zeta I-A(x))^{-1}\,d\zeta\; .
 \tag{4}
$$
The contour is positive. The comparison gives a resolvent norm at most four on it by a Neumann series. Thus $P^2=P$, its rank is $d$, and on real data $P$ is orthogonal. The formula is holomorphic in the links on the indicated charts. It is smooth in $x$, including at a change of active cube. The flat ends of the weights give the same derivatives across the faces. Zero rows and columns of $A$ on the inactive part contribute zero to (4). All bounds on the matrices and their first $x$ derivatives used below are uniform, since the active block has bounded size. The same holds after one variation of the links along a path of bounded maximum link speed in the chart.

With $d_x$ the exterior derivative in $x$ and ordinary matrix trace, define
$$
 Q_R(U)=-\int_B\operatorname{Tr}\big(P(d_xP)^4\big)\; .
 \tag{5}
$$
Products of differentials use the exterior product in the displayed order. This is a real scalar on real inputs and is gauge invariant by similarity. Indeed the connection $P d_x$ on the image of $P$ has curvature $F_P=P(d_xP)^2P$, by differentiating $P^2=P$. Each $d_xP$ interchanges the two summands given by $P$ and $1-P$, so $\operatorname{Tr}(F_P^2)=\operatorname{Tr}(P(d_xP)^4)$. The curvature is skew-Hermitian for real inputs, giving reality. At identity the image has the global isometric frame $v\mapsto(b_i(x)v)_i$ and the connection in that frame is zero since $\sum_i b_i\,d_x b_i=0$. Thus $F_P=0$ there and $Q_R$ starts at least in degree two.

## 3. The imaginary part costs only the boundary

The elementary bound $|Q_R|\leq C R^4$ would not suffice. On every complex chart under consideration one has
$$
 |\operatorname{Im} Q_R|\leq C_\partial R^3\; .
 \tag{6}
$$
To prove this move from the real centre to the complex point along straight segments in the allowed link logs, keeping frozen links fixed. Use (4) along this variation to obtain a smooth family on $B\times[0,1]$. Write $d$ for the exterior derivative on the product. The four-form $\operatorname{Tr}(P(dP)^4)$ is closed since its derivative is $\operatorname{Tr}((dP)^5)$, which is zero by the off-diagonal identity for $dP$. This argument holds for a complex idempotent, without orthogonality. Stokes' formula bounds the change of (5) by the integral on $\partial B\times[0,1]$. Every coefficient there is bounded by the local rank and the derivative estimates following (4). The boundary has volume $8R^3$. The value at the real centre is real. This proves (6) for variations of **all** active links together.

Choose $\gamma>0$ fixed with $\gamma C_\partial<\pi/8$. For positive integers $m$ define the closed scalar
$$
 H_{R,m}(U)=\left(\tanh\frac{\gamma Q_R(U)}{R^3}\right)^{2m}\; .
 \tag{7}
$$
For $w=x+iy$ one has $|\tanh w|^2=(\sinh^2x+\sin^2y)/(\sinh^2x+\cos^2y)$. Thus the chart supremum is at most one, uniformly in $m$, even on a smaller reserve around the stored chart when the radii are fixed with slack. The jet of (7) vanishes through degree $4m-1$ at the identity. This remains true in tree coordinates or after an analytic change of link coordinates fixing the identity.

The box, its links and the tests with their fixed local neighbourhoods have connected support cost $O((R+1)^4)$. No coefficient is split into open transports in the mark norm. All of (7) is one gauge-invariant analytic record, independent of auxiliary links. Its top-level norm is at most $\exp(C_*(R+1)^4)$ for a fixed $C_*$. Derivatives of any required fixed order on smaller charts are covered by Cauchy's estimate with the same reserve. The claim uses bounds on a local **function**, not an absolute expansion of the power $2m$ into separate observables.

## 4. Evaluation on a stationary lift

Take a nonzero skew generator $H$ with $\exp H=1$, and the antisymmetric integer flux with $m_{12}=m_{34}=1$ and all other independent entries zero. Use a **fixed** sufficiently large period $N_0$ on the output grid in [I, lines 2051–2074](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2051). The regular lift of $V_{N_0,m}$ is the sampled field $V_{MN_0,m}$ up to gauge, and the drift and inverse drift fix this field. Repeat the output periodically on the cover. In particular we do not need an estimate uniform in the flux integer. The letter $m$ in $V_{N_0,m}$ denotes the fixed flux matrix only.

On an open box on the input cover this repeated field is gauge equivalent to the sampled commuting connection
$$
 \frac{H}{(MN_0)^2}(x_1\,dx_2+x_3\,dx_4)\; .
$$
Indeed all corresponding elementary plaquettes agree, including across a seam, and their ratio as abelian link fields is flat on the open box. The lift assertion on the repeated field follows by evaluating the regular cover readings on the periodic data, or by the periodic lift and the uniqueness in I. In particular the plaquettes pass on every box, however large $R$ is.

Diagonalise $H$ with eigenvalues $i\lambda_a$ and put $\theta_a=\lambda_a/(MN_0)^2$. In each eigendirection the weights and transports in (4) have product form across the two planes. The matrix $A$ is the tensor product of the two planar matrices. At sufficiently small $|\theta_a|$ the projection near one is the tensor product of their rank-one projections. Indeed each factor has one eigenvalue near one and the rest near zero, uniformly by the local cube comparison. The product connection on this line has curvature $F_{12}+F_{34}$, the sum of the pullbacks of the two planar curvatures. This follows by differentiating a tensor product of local unit frames.

Here is the normalisation of the planar integral. On an oriented unit edge between vertices $i,j$ the line has unit vector with entries $b_i$ and $b_j U_{ji}$ in those two vertex coordinates. Its inner product with its derivative vanishes. Thus parallel transport along this edge takes the coordinate basis vector at $i$ to $U_{ji}$ times that at $j$. Around an oriented unit face the holonomy is $\exp(-i\theta_a)$ in the stated convention. For the line connection it is also $\exp(-\int_{\rm face} F)$ by Stokes' formula in a frame on the face. Such a frame can be obtained by projecting the flat frame after putting a tree in that face to identity. The two projections are close for small flux. The integral is zero at zero flux and continuous in the local face data. Hence it is exactly $i\theta_a$ with no integer ambiguity. The same computation applies in both planes. A simultaneous reversal of transport conventions reverses both signs and does not change their product.

The two individual squares of planar curvatures vanish, while the mixed wedge occurs twice. Consequently the exact value of (5) on the stationary input is
$$
 Q_R=2 R^4\sum_{a=1}^d\theta_a^2=c_0 R^4\;,\qquad c_0>0\; .
 \tag{8}
$$
By faithfulness at least one $\theta_a$ is nonzero. This identity is local on the cover and does not require a nonzero bundle charge on the original physical torus.

## 5. Consequence for the jet cutoff

Take $m=n+1$ in (7) and take $R$ the least positive integer with $2\gamma c_0 R\geq\log(8m)$. Then $\tanh(\gamma c_0 R)\geq1-1/(4m)$, so its $2m$th power is at least $1/2$ by Bernoulli's inequality. The normalised record
$$
 F=e^{-C_*(R+1)^4}H_{R,m}
$$
has norm at most one and zero jet through $n$. On the regular output (8) its deterministic substitution has modulus at least $\tfrac12 e^{-C_*(R+1)^4}$. This proves (2) and hence (3).

In applying the test to a weighted sum of ladder levels, if the input is on the top level and its multiplier is the smallest of the level multipliers, the same lower bound applies after cancelling that multiplier on both sides. In fact the output norm dominates the smallest multiplier times the modulus of its total on a passing field. This uses the decreasing weights in [P, line 1062](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1062). All linear adjustments whose coefficients depend only on the vanishing Taylor orders give zero on this test. For the full raw step at arbitrarily late strength and fixed $R,m$, the small ordinary remainder from [P, line 629](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L629) tends to zero, and the output mandatory terms do not contribute at a passing field. Thus taking the strength large first cannot remove this test of the deterministic part.

## 6. A test in the actual positive retained law

There is also a lower bound that does not require substituting a saddle. Put the same test at the **output** of an ordinary noisy step of [P, lines 345–356](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345). Take a torus in which the enlarged box is embedded, and denote the incoming strength of that step by $x$. Keep the gate in Section 1, so the test is everywhere nonnegative on real configurations.

Fix the sampled link values in the box used in (8), with flux sufficiently small that the plaquette tests have a strict margin. There is a fixed link radius $\epsilon_0>0$ such that if every link of the enlarged box is within this radius of its prescribed value, all the required tests pass. By the real version of the boundary variation estimate of Section 3 one has $Q_R\geq c_0R^4-C R^3$ on this event. In particular $Q_R\geq c_0R^4/2$ for large $R$. Doubling the constant in the choice $R=O(1+\log(n+1))$ in Section 5 therefore makes $H_{R,m}\geq1/2$ throughout this event. Its width is independent of $m$.

Conditional on the preceding field and the deterministic seeds, the new links have the product chord density of P. One link assigns its prescribed ball probability at least
$$
 v_{\epsilon_0}\exp\!\left(-\frac{x}{2s}
             \sup_{U,V\in G}|U-V|^2\right)\; ,
$$
where $v_{\epsilon_0}>0$ is the Haar volume of the ball and $s$ is the fixed noise time. Indeed the Haar normaliser is at most one and translation preserves Haar volume. The estimate is uniform in the conditional means, even on a rough input. There are at most $C(R+1)^4$ links to constrain. Multiplying and integrating the preceding variables proves for a unit-ball test with zero jet through $n$
$$
 \mathbb E F\geq c\exp\!\big(-C(1+x)(1+\log(n+1))^4\big)\; .
 \tag{9}
$$
This is an expectation for the original normalised probability with the prescribed auxiliary transition. It does not refer to a probability on the individual terms of the density expansion.

For instance consider an index $j\asymp\log D$ in the high-strength region. At fixed $D$ take the microscopic cutoff sufficiently late. The bound of [P, line 259](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L259) gives $x\leq C(\log D)(1+\log\log D)^C$ for that ordinary transition. For every fixed power $p$ the choice $n\leq D^p$ in (9) gives a lower bound $\exp(-o(D))$. Thus even taking the expectation of the **unsubtracted** mark cannot give $O(M^{-\alpha D})$ uniformly on this zero-jet class at these strengths. The box size needed for this test is $O(\log D)$ in grid units and fits inside a fixed physical volume for these indices.

There is an important distinction here. The contribution detected by (9) is the identity coordinate, which a physical matching can subtract. Equation (9) is not a lower bound for a remainder after fitting the physical columns. In particular it does not disprove a bound on a connected correlation or on a projected reflection norm.

## 7. What is and is not excluded

The [many-box calculation](OPE_RG_RANK_OBSTRUCTION.md) extends the test to arbitrary fitting spaces of dimension $\dim\mathscr P_D$. The [quantitative compactness argument](OPE_RG_COMPACTNESS.md) addresses the upper estimate at fixed accuracy.

* The compactness lemma in P asks only for a finite $n$ for each fixed accuracy. Equation (3) is consistent with it.
* This example rules out taking $n=O(D^p)$ for any fixed $p$ **in that whole-ball, one-step estimate** with a target $O(M^{-\alpha D})$. It also explains why a bound for jets of polynomial input degree $\leq D/2$ alone does not quantify that lemma.
* We have not shown that the history of a fixed microscopic polynomial or divided Wilson loop can produce (7) at unit norm. The box and the function change with $n$. A smaller class of histories, an integrated bound using the probability of the background after matching, or a different collection of the error could evade this argument. It is not a lower bound for the finite Gram error in [the pair criterion](OPE_PAIR_CRITERION.md).
* The precise input class matters. The test uses the regular analytic record convention and the local failure decisions of the folded construction. It makes no assertion for a norm demanding holomorphy with one bound throughout a fixed complex enlargement of **all** real link configurations across failed tests.
