# Testing the full marked norm after a finite-dimensional subtraction

The [one-box example](OPE_RG_JET_OBSTRUCTION.md) detects an unsubtracted mark. A constant subtraction could remove its mean. Here we allow an arbitrary fixed space of output functions of dimension at most $\dim\mathscr P_D$, including the constant. We prove lower bounds for uniform approximation of the **whole regular record ball** in two norms. One is the supremum of the regular deterministic pullback on weak fields. The other is the ordinary $L^p$ norm of a mark on a retained grid under the actual positive law. Neither is the norm of a conditional expectation on the reflection plane.

## 1. Statement

Use $D\geq 2$ for the physical weight bound, $n\geq1$ for the ordinary Taylor cutoff and $s_D=\dim\mathscr P_D$. Fix the charts and group of [the one-box construction](OPE_RG_JET_OBSTRUCTION.md#1-the-claim-and-its-scope), and a fixed ordinary block $M$. Let $\mathcal A_n$ be the class of gauge-invariant ordinary rooted records of norm at most one with zero Taylor coefficients at identity through $n$. Include the finite boxes with the individual plaquette gates described there. Let $\mathcal T$ denote the regular stationary substitution including the inverse drift at the common classical reference. Set
$$
 L_{D,n}=1+\log(D+2)+\log(n+2)\; .
$$
Constants in this note may depend on the fixed block, charts and the group.

**Deterministic bound.** For any subspace $S$ of dimension at most $s_D$ of functions on the regular output configurations,
$$
 \sup_{F\in\mathcal A_n}\inf_{Y\in S}
       \|\mathcal T F-Y\|_{\infty,\rm pass}
       \geq \exp\!\left(-C D^{3/4}L_{D,n}^4\right)\; .
 \tag{1}
$$
One can test on the cover or on sufficiently large compatible periodic repetitions. The supremum norm is on the values of the whole ordinary passing total. Every rooted representation norm with unweighted level sum dominates this supremum. If the input is at the smallest level multiplier, that multiplier cancels when one compares input and output in the same weighted ladder.

**Positive law bound.** At an ordinary transition of incoming strength $x$, let $\mu$ be the actual distribution of the new field in a period containing the specified boxes with their margins. For every $1\leq p\leq\infty$ and every subspace $S\subset L^p(\mu)$ of dimension at most $s_D$,
$$
 \sup_{F\in\mathcal A_n}\inf_{Y\in S}
       \|F-Y\|_{L^p(\mu)}\geq
       \exp\!\left(-C(1+x)D^{3/4}L_{D,n}^4\right)\; .
 \tag{2}
$$
The inputs in (1) are on the fine side of the deterministic step. Those in (2) are functions of the field just obtained by the noisy step. The two statements are separate. The supremum allows the test to depend on the fitted space. Both estimates allow the coefficients of the best approximant to depend arbitrarily on the test.

In particular for (1) to have an upper bound $C_0 M^{-\alpha D}$ at fixed $\alpha>0$, one needs, for large $D$,
$$
 \log(n+2)\geq c_\alpha D^{1/16}\; .
 \tag{3}
$$
At a grid index of order $\log D$, (2) also rules out any fixed polynomial choice of $n(D)$ for that exponential target in the stated norm, by the strength window of P.

## 2. Counting the physical readings

The map $a_l\mapsto da_l$ on the Maxwell coordinates of [P, lines 200–209](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L200) is injective modulo gradients. The curvature has six components per colour, homogeneous of degree $l-1$, and is harmonic by the closed and co-closed equations. In four dimensions that harmonic polynomial space has dimension
$$
 \binom{l+2}{3}-\binom{l}{3}=l^2\; ,
$$
by surjectivity of the Laplacian on the lower homogeneous degree, with the second term zero for $l<3$. Thus the number of linear coordinates of weight $w=l+1$ is at most $C w^2$. Ignore the invariance constraint when upper bounding the number of monomials. For $0<t\leq1$ the ordinary generating product gives
$$
 \begin{aligned}
 \log s_D
     &\leq tD+C\sum_{a\geq1}\frac{1}{a}
                         \sum_{w\geq2} w^2 e^{-atw}\\
     &\leq tD+C' t^{-3}\sum_{a\geq1}a^{-4}\; .
 \end{aligned}
$$
For the last bound sum the second derivative of the geometric series, using exponential decay also at $at\geq1$. Take $t=D^{-1/4}$. We may choose an integer $k\leq C(1+D)^{3/4}$ with $2^k-1>s_D$. The same bound works if the fitted space is enlarged to any fixed multiple of $s_D$ or to $s_{cD}$ for a fixed $c\geq1$, after changing the constant.

## 3. Many local tests in one connected support

Use $k$ core boxes of old side $R$ with margins and with disjoint larger neighbourhoods of a fixed multiple of $R$. We take $R$ a multiple of the fixed $M$ and choose it comparable to $C_1 L_{D,n}$, with $C_1$ sufficiently large. In (2) one may use the same geometry in the units of that retained grid. Pack the centres in a four-dimensional array of side $\lceil k^{1/4}\rceil$ in units of the larger boxes. Include the root and all the boxes and their tests in one connected support of size at most $C k R^4$. In each core use the scalar $Q_R$ of [the one-box proof, equation (5)](OPE_RG_JET_OBSTRUCTION.md#2-a-local-gauge-invariant-four-form). Choose a common integer $m=n+k+1$ and write
$$
 H_i=\left(\tanh\frac{\gamma Q_R^{(i)}}{R^3}\right)^{2m}\; .
$$
On the regular complex charts $|H_i|\leq1$. On real fields $0\leq H_i\leq1$. For each nonzero binary string $\tau$ of length $k$ form
$$
 F_\tau=\nu_{D,n}\prod_{\tau_i=1}H_i
                       \prod_{\tau_i=0}(1-H_i)\;,\qquad
 \nu_{D,n}=\exp(-C_* k R^4)\; .
 \tag{4}
$$
Gate the whole expression by the indicated local plaquette tests, setting it to zero on the other real branches. One can gate just the core boxes and the fixed test neighbourhoods. Including all the intervening paths and decisions in the norm costs at most the support bound above. The complex supremum of the unnormalised product is at most $2^k$. Thus $C_*$ may be chosen independently of $D,n$ to give a unit-ball record. Every $\tau$ has at least one factor with zero jet through $n$, so the whole jet through $n$ is zero. All products in (4) are invariant scalar functions before the norm is taken.

Suppose we have one test configuration or one averaging event for each nonzero binary string $\sigma$ such that on that test
$$
 |H_i-\sigma_i|\leq 1/(8k)
 \tag{5}
$$
and all gates pass. Write $A_{\sigma\tau}$ for the values, or conditional averages, of $F_\tau/\nu_{D,n}$ in these tests. Its diagonal is at least $(1-1/(8k))^k\geq7/8$. Each row is nonnegative with sum at most one, by the expansion of $\prod_i(H_i+1-H_i)$ before omitting the zero string. Hence the maximum absolute row sum of $I-A$ is at most $1/4$.

Put $N=2^k-1$. The evaluations of the fitted space have a nonzero left annihilator $\lambda$ in $\mathbb C^N$ since $N>s_D$. Normalise it by $\|\lambda\|_1=1$, using a linear row pairing. Then
$$
 \|\lambda A\|_1\geq 1-\|\lambda(I-A)\|_1\geq3/4\; .
$$
For some $\tau$ the modulus of the corresponding entry is at least $3/(4N)$. For this column and **every** $Y\in S$ the largest difference of the evaluations is at least $3\nu_{D,n}/(4N)$. The factor $N^{-1}$ can be absorbed by increasing the constant in the exponent of (1) or (2).

## 4. The deterministic test configurations

We justify the independent switches of flux in (5). Work in the output grid, whose lengths correspond to $M$ old lengths. About each output centre choose a core neighbourhood containing the projection of the old core with a buffer of width at least $cR/M$. Leave room for a second such buffer before the next neighbourhood. In an active neighbourhood use the abelian connection
$$
 \mathfrak a_i(y)=N_0^{-2} H\,\chi_i(y)
    \big((y_1-y_{i,1})\,dy_2+(y_3-y_{i,3})\,dy_4\big)
$$
of [the stationary-field test](OPE_RG_JET_OBSTRUCTION.md#4-evaluation-on-a-stationary-lift), with a real smooth cutoff equal to one on the core neighbourhood, zero outside the second buffer and $|\nabla\chi_i|\leq C M/R$. Here $H$ is the fixed nonzero integral generator, and $N_0$ is fixed sufficiently large. The supports are disjoint. Sample on output links by straight transport. All values commute. The product rule gives a curvature bound $C|H|/N_0^2$ independent of the number and sizes of the boxes, since the coordinate size on a cutoff derivative is $O(R/M)$. Every plaquette therefore passes with a uniform margin. For a bit zero use the zero connection. These data can be put on a large torus with empty space before the seams.

Within each buffer the data agree up to gauge with the pure stationary example or the flat field. The repeated constant-flux array and the locally defined linear potential have the same elementary abelian holonomies there. Their ratio is a gradient on the open box. Extend the local frame change to arbitrary site gauges outside for comparison. Exact flux reproduction at fixed $N_0$ gives the stationary input in the pure comparison field by [I, lines 2061–2074](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2061). We use locality to compare the two lifts only on scalar functions of a **fixed unit cell**.

Indeed (5) of the one-box proof is the sum of $R^4$ integrals over unit cells. In each such integral the active vertices are corners of that cell and the prescribed paths stay in the cell. Thus the unit-cell integral is itself a gauge-invariant local analytic scalar of fixed norm. Its deterministic pullback has an exponentially summable rooted expansion by [P, lines 668–677](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L668), including the drift, or by the agreement on common patches of [I, lines 2506–2515](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2506). On the two aligned sets of data every determining record inside the common patch agrees. The tail through its buffer is at most $C e^{-cR/M}$ per cell. There is no estimate of an open transport with unpaired colour indices. By summing, the value of $Q_R^{(i)}$ on the actual lift differs from $\sigma_i c_0 R^4$ by at most $C R^4 e^{-cR/M}$. The old core plaquettes pass by the regular lift bound.

For active bits the argument of the hyperbolic tangent is at least $\gamma c_0 R/2$ for large $R$. Thus $1-H_i\leq4m e^{-\gamma c_0R}$. For the inactive bits the argument is bounded in modulus by $C R e^{-cR/M}$ and the $2m$th power is at most $2^{-2m}$ once $R$ is large. Our choice of $R$ with sufficiently large constant proves (5) for all bits simultaneously. Section 3 now proves (1).

## 5. Ordinary norms under the positive retained law

On the retained grid choose the same binary pattern of constant-flux or flat data on the individual enlarged boxes. It suffices here to prescribe the links on the boxes. Take a fixed small ball on each such link about its prescribed value. By (6) of [the one-box calculation](OPE_RG_JET_OBSTRUCTION.md#3-the-imaginary-part-costs-only-the-boundary), using the same boundary variation argument on real data, the change of $Q_R^{(i)}$ is at most $C\epsilon_0 R^3$ for link radii $\epsilon_0$. Indeed the component of the four-form with one path derivative is linear in the speed of the link variation. Choose $\epsilon_0$ small enough to keep every local test passing, to make the argument of $\tanh$ at most $1/2$ in absolute value in an inactive box, and to maintain the active lower bound for large $R$. Then (5) holds on the entire event $\mathcal E_\sigma$.

Conditional on the preceding variables the prescribed link balls have simultaneous probability bounded below by the product of their individual Haar volumes times $\exp(-C x kR^4)$, by the normalised chord law as in [the single-box lower bound](OPE_RG_JET_OBSTRUCTION.md#6-a-test-in-the-actual-positive-retained-law). Hence
$$
 \mu(\mathcal E_\sigma)\geq e^{-C(1+x)k R^4}\; .
$$
No independence after removal of the conditioning is needed. Use conditional averages on these events for the evaluations in Section 3. For $p\geq1$ the modulus of any such average of a function is bounded by $\mu(\mathcal E_\sigma)^{-1/p}$ times its $L^p$ norm, with the usual convention at infinity. Apply this to $F_\tau-Y$ for the selected column and then take the infimum. This proves (2).

## 6. Consequences and limits

Comparing the exponents in (1) with $\alpha D\log M$ gives (3), since $D^{1/4}$ is the required size of the fourth power of $L_{D,n}$. At $x\leq C\log D\,(1+\log\log D)^C$ the exponent in (2) is $o(D)$ for $n$ bounded by any fixed power of $D$. The height of the box array in grid units is $O(D^{3/16} L_{D,n})$. For such $n$ this fits even into a side of order $D$ in grid units.

These conclusions apply even if the space permitted for subtraction is chosen to minimise the worst error. They concern the regular substitution in (1) and the original retained field in (2), with the subtraction made in the indicated spaces. An extra adjustment chosen linearly from the zero input jet through $n$ vanishes on all the tests. Arbitrary new adjustments that read substantially more information can fall outside this argument.

The functions (4) are chosen separately for the requested accuracy. The construction gives no reason that they occur as the coarse representatives of two fixed local polynomials or of a fixed family of Wilson loop insertions. Moreover the norm of a conditional mean can be much smaller than the ordinary $L^2$ norm. It would be a reversal of conditional Jensen to use (2) as a lower bound after conditioning on the boundary or the mirror. Thus these are obstructions to two possible **uniform estimates** in the RG proof, not a proof of failure of the four-point identity.
