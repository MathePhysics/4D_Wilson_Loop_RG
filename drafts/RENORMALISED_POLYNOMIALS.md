# Correlation Functions of Renormalised Gauge-Invariant Polynomials in Four Dimensions

The main result is the [all-insertion theorem and its proof](POLYNOMIAL_ALL_INSERTIONS.md). It concerns the removal of the microscopic mesh at **fixed physical positions**, for all invariant polynomials in the curvature and its ordered covariant derivatives. A single choice of local representatives applies to arbitrary finite products. The proof is a research draft relative to the estimates of the four manuscripts. The new arguments have not been independently reviewed.

**Recovery by shrinking Wilson loops.** [The shrinking-loop theorem](SHRINKING_LOOPS.md) gives a finite list of simple contours for every dimension bound. Each term uses one Wilson loop insertion or the identity. A finite comparison matrix fixes the coefficients and the limit is at the original physical separation. [L1–L4](SHRINKING_LOOPS_INVARIANTS.md) treat invariant tensors and shapes, [L5–L9](SHRINKING_LOOPS_GAUSSIAN.md) identify the pair contractions, and [L10–L15](SHRINKING_LOOPS_MATCHING.md) prove the comparison with the interacting fields.

### Reading Order for the General Proof

| Step | Argument |
|---|---|
| 1 | [The scalar law](POLYNOMIAL_SCALAR_LIMIT.md) compares strengths at different cutoffs through the native pressure. It uses [M1 of the matching note](POLYNOMIAL_MATCHING.md#m1-the-strength-at-a-fine-physical-grid). |
| 2 | [Local jets](POLYNOMIAL_JETS.md) describes the polynomial algebra in radial gauge, including every invariant colour tensor and the equation-of-motion convention. |
| 3 | [The general integration step](POLYNOMIAL_GENERAL_STEP.md) treats the Taylor remainder and the lower-dimensional terms, using the single-site and multi-site expansion of [R1–R2 and R5](POLYNOMIAL_ROOTED_RG.md). |
| 4 | [Exterior tests](POLYNOMIAL_EXTERIOR_TESTS.md) give an invertible system of renormalisation conditions for each finite dimension bound. |
| 5 | [The continuum limit](POLYNOMIAL_ALL_INSERTIONS.md) gives the actual lattice polynomials in (2), proves convergence for every number of insertions, and handles arbitrary displacements. |
| 6 | [The rank test](POLYNOMIAL_UV_RANK.md) distinguishes the polynomial classes after removing the cutoff and gives a simultaneous finite choice across all weights. |
| 7 | [Derivatives](POLYNOMIAL_DERIVATIVES.md) gives smoothness and real analyticity off the diagonals. [Contact terms](POLYNOMIAL_CONTACT_TERMS.md) gives a product prescription on all smooth tests and the bound (C3) at arbitrary order. |
| 8 | [Two orientations](POLYNOMIAL_ORIENTATIONS.md) and [rotations](POLYNOMIAL_ROTATIONS.md) give a finite tensor convention for Euclidean covariance in infinite volume. |
| 9 | [Moving centres](POLYNOMIAL_MOVING_ROOTS.md) and [mixed products](POLYNOMIAL_WILSON_MIXED.md) treat point insertions together with native Wilson loops away from the points. |
| 10 | [Proof dependencies and checks](POLYNOMIAL_GENERAL_PROGRAMME.md) records the hypotheses, choices of parameters and review status. [Finite calculations](POLYNOMIAL_CHECKS.md) contains reproducible exact arithmetic. |

We use a full cutoff limit at fixed volume. For infinite volume the direct proof gives a common subsequence. When the chosen contours are native, their reconstruction shows that every given common Wilson subsequence already gives the polynomial limits, with no further refinement. No uniqueness of the volume limit is used. A polynomial may have arbitrary finite degree and there is no fixed bound on the number of invariant tensors in a correlation. Renormalising a single polynomial is separate from choosing the distribution at collisions of several insertions.

### A Correlation of Arbitrary Order

For labels $P_1,\ldots,P_m$ put $\Delta_i=\deg_{\rm eng}P_i$. For distinct points let $d_i$ be the distance to the nearest other point capped at $u$, taking $d_i=u$ for a singleton. In the larger periodic volumes and their common limits, [the order estimate](POLYNOMIAL_CONTACT_TERMS.md) gives, for each $\epsilon>0$,

$$
\left|S(P_1,x_1;\ldots;P_m,x_m)\right|
\leq\prod_{i=1}^m C(P_i,\epsilon)
\left(\frac{u}{d_i}\right)^{\Delta_i+\epsilon}\;.
$$

Each constant depends on that insertion and the fixed construction. In particular the renormalisation of the first insertion is unchanged on adding a hundred more. Form the connected function by keeping the same single-insertion coefficients and applying the finite cumulant formula. A product within one pair of normal-product brackets is a single label, so the polynomial $E^2$ is treated by the weight-eight construction. The product of two measurements $[E](x)[E](y)$ is a different object, with its own distributional extension at $x=y$.

The following examples illustrate what the general system adds to the quadratic one. For these examples use skew curvatures and the invariant real metric as in J1.

| Label | Weight | How it enters |
|---|---:|---|
| $\sum_I F_I\cdot F_I/2$ | 4 | Even scalar in the quadratic sector |
| $F_{01}\cdot F_{23}-F_{02}\cdot F_{13}+F_{03}\cdot F_{12}$ | 4 | Odd scalar with the orientation sign |
| $F_{01}\cdot[F_{02},F_{03}]$ | 6 | The antisymmetric colour tensor, using the Lie bracket |
| $(\nabla_3 F_{01})\cdot(\nabla_3 F_{01})$ | 6 | Two first-derivative jets with the Bianchi and equation relations retained |
| $(F_{01}\cdot F_{23})(F_{02}\cdot F_{13})$ | 8 | One quartic normal product |
| $\operatorname{Re}\operatorname{Tr}_{\pi}(F_{I_1}\cdots F_{I_r})$ | $2r$ | Differential of any fixed representation on the colour variables, with its actual trace relations |

For example the cubic bracket is detected in the reflected free pairing of U3 by $\sum_{a,b,c}(t_a\cdot[t_b,t_c])^2/(\pi^6 r^{12})$ at separation $r$ normal to the spatial axes, with an orthonormal colour basis. Only equal plane components contract there. Simplicity makes this strictly positive. This test concerns the short-distance basis of [U2](POLYNOMIAL_UV_RANK.md), not an asserted exact power law in the interacting vacuum. The bracket changes sign upon changing the sign of all colour variables, whereas a polynomial in the pairwise colour scalar products is even. This gives a direct reason to use the full invariant space.

### Additional Calculations

The [quadratic proof](POLYNOMIAL_CONTINUUM_LIMIT.md) uses tests built directly out of fixed Wilson polygons and gives a different finite prescription for that sector. [Small squares](POLYNOMIAL_SMALL_SQUARES.md) and [local products](POLYNOMIAL_LOCAL_PRODUCTS.md) treat the short-distance scaling limit. The [single-square criterion](POLYNOMIAL_FIXED_SEPARATIONS.md) explains why the scaling calculation by itself would not answer the fixed-distance question. The general proof does not require that criterion for an independently chosen scalar normalisation.

## 1. Conventions and the Local Algebra

We use the following abbreviations throughout.

* C denotes [Core](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L98). We use `def:group`, `eq:real-imaginary`, `eq:action`, and the density induction `thm:inductive`.
* S denotes [Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L89). We use `lem:pf-action-lower-bound` for the trivial label and [`prop:dressed-loops-two-runs`](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5743) through the Wilson comparison. The latter compares conditional words on a matched support.
* W denotes [Wilson Loops](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L86). We use the tuned measure `eq:lattice-measure`, the divisor `eq:normalisation-product`, `thm:main`, and the comparison `thm:cauchy`.
* I denotes [Infinite Volume](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L82). We fix one simultaneous limit of `thm:infinite-volume` and one extension of `thm:euclidean`. We write $\mathcal W$ for its correlation functional. The short-distance argument uses [`sec:nontrivial`](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L885), including its auxiliary construction at the original bare coupling.

Take the compact connected group with simple Lie algebra, the choice of $L$, and the small $\bar g$ of W. Write $d=\dim G$. The real colour space $\mathfrak g=i\operatorname{Lie}G$ has inner product $X\cdot Y=\operatorname{tr}(XY)$, where the trace is normalised in the defining embedding. Use increasing pairs $I=(\mu,\nu)$ of directions $0,\ldots,3$ and extend antisymmetrically. Put $a=\varepsilon_K$. With $P_I(x)$ the positive plaquette based at $x$, and $\Pi$ the orthogonal projection in C, define

$$
F^a_I(x)=a^{-2}\Pi\frac{P_I(x)-P_I(x)^{-1}}{2i}\;,\qquad
D^a_\lambda X(x)=\frac{\operatorname{Ad}_{U(x,x+ae_\lambda)}X(x+ae_\lambda)-X(x)}{a}\;.
$$

Here $P_I$ denotes the holonomy. Projection preserves Hermitian matrices since an orthonormal basis can be taken Hermitian. It commutes with conjugation by $G$. Under the gauge change $U(x,y)\mapsto g(x)U(x,y)g(y)^{-1}$ both formulae therefore transform at $x$ by $\operatorname{Ad}_{g(x)}$. Iteration followed by any invariant tensor contraction gives a gauge-invariant function on **all** link configurations. No logarithm or small-field restriction enters the definition.

A local label $A$ is a polynomial in ordered covariant jets $D_{\lambda_1}\cdots D_{\lambda_j}F_I$, invariant under simultaneous colour conjugation. Give a jet dimension $2+j$, add dimensions in products, and include the identity. At a fixed dimension bound the space is finite dimensional. We may work with a spanning list and take a basis after imposing exact identities. We retain total derivatives since the tests vary in space. A choice of representative is part of the discretisation. To project onto a reflection or lattice rotation type, act on the entire lattice expression, including its base points and transport paths, and average with the corresponding finite group matrices.

For smooth links obtained by parallel transport use the convention $P_I(x)=1+ia^2 F_I(x)+O(a^3)$. The projected curvature tends to $F_I$. Taylor expansion of the transported field gives its covariant derivative. For a fixed number of differences the claim follows by taking the smooth expansion in $a$ with enough spatial derivatives before differencing. This identifies the classical symbol only.

For example set $B_{IJ}=F_I\cdot F_J$ and use $\epsilon_{0123}=1$. Our two dimension-four labels are

$$
E=\frac{1}{2}\sum_I B_{II}\;,\qquad
P=B_{01,23}-B_{02,13}+B_{03,12}\;.
$$

Thus $P$ changes sign on reflection. We have included no topological charge normalisation. Another lattice representative of $E$ is $a^{-4}\sum_I(1-\operatorname{Re}\operatorname{tr}P_I)$. Indeed the exact identity $1-\operatorname{Re}\operatorname{tr}U=\frac{1}{2}|U-1|^2$ gives its smooth limit. Equality of quantum limits would require matching the representatives.

## 2. Local Sources with the Original Denominator

Let $O^a_B$ denote the lattice representatives, and let $f_i$ be smooth tests on the physical torus. A candidate single insertion and its smearing are

$$
R^a_A(x)=\sum_{\Delta_B\leq\Delta_A}a^{\Delta_B-\Delta_A}Z_{AB}(a,u,\bar g)O^a_B(x)\;,\qquad
R^a_A(f)=a^4\sum_x f(x)R^a_A(x)\;.
$$

The dimension ordering is a proposed renormalisation prescription. It imposes no estimate on $Z$. Require the matrix to intertwine the exact lattice symmetries and conjugation. Scalar centring in a chosen reference state fixes its identity coefficient once the other entries are chosen. This is a finite convention dependent on the state. A pseudoscalar has no allowed identity term in a reflection-invariant prescription. In the pure curvature algebra there is no invariant linear jet, since the derived algebra is the entire simple algebra. The possible quadratic colour contractions are multiples of the metric by W, `lem:invariant-forms`. In particular the reflection-even hypercubic scalar at dimension four is unique up to scale in that algebra. Independent sign changes force equal pairs and permutations equate their coefficients.

Let $Y_K$ be a product of the divided loop insertions of W, or $1$. In the commutative ring with $t_i^2=0$ define

$$
\mathcal Z_K(t;Y_K)=\frac{1}{Z_{K,g_0}}\int Y_K(U)\prod_i(1+t_iR^a_{A_i}(f_i))\,e^{-A(U)/g_0^2}\,dU\;.
$$

The coefficient of $\prod_i t_i$ is the desired mixed moment. With $Y_K=1$ the same coefficient in the formal logarithm is the connected function. To take a cumulant with individual loops, give each its own factor $1+s_jY_{K,j}$. This avoids dividing by a possibly vanishing loop expectation. For the action representative, with independent plaquette coefficients $\beta_p$ in the negative exponent, $-\partial_{\beta_p}\log Z=\langle 1-\operatorname{Re}\operatorname{tr}P_p\rangle$. Further derivatives give the signed cumulants by differentiation of the finite integral. A derivative along the tuning curve would also differentiate any coupling-dependent divisors or mixing coefficients.

**Transport through an exact step.** For a common retained variable $V$ let $M_J(V)$ be the conditional moment of the factors indexed by $J$, $M_\varnothing=1$. It is the density of the pushed-forward marked measure relative to the pushed-forward unmarked probability. For a further blocking to $V'$,

$$
M_J'(V')=\mathbb E[M_J(V)\mid V']\;.
$$

This is the tower identity for successive kernels acting independently of the marks given the current data. It applies on an enlarged history if needed. In particular $M'_{12}-M'_1M'_2$ is the conditional mean of $M_{12}-M_1M_2$ plus the conditional covariance of $M_1,M_2$. Dropping the latter loses an insertion even for two initially separate sources. In the density expansion one carries the numerator linearly through C, [`eq:joint-operation`](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16318), and sums before dividing. This identity does not assign a probability to individual signed expansion coefficients. Neither the identity nor S's stopped-word estimate supplies the norm bounds for a new local source.

## 3. An Interacting Correlation Function at Fixed Resolution

Write $w_K(C)=\chi_\pi(U(C))/\kappa_K^{(q)}(C,\chi_\pi)$ at the recorded level. Fix a nontrivial irreducible $\pi$, $\kappa_\pi=C_2(\pi)/d$ from [W, `eq:casimir-number`](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5006), and $\nu=2c\log L$ from W, `eq:one-loop-coefficient`. For a positive square $C$ of side $a_q$ in plane $I$ put $w(C)=\operatorname{Re}w_\pi(C)$, where real part is implemented by the half sum with the conjugate insertion. Define the centred square and its dimension-four version in the fixed limit by

$$
X_q(C)=-\frac{2\nu q}{\kappa_\pi}\bigl(w(C)-\mathcal W(w(C))1\bigr)\;,\qquad
H_{I,q}(x)=a_q^{-4}X_q(C_I(x))\;.
$$

At finite cutoff use the same numerical subtraction or the corresponding finite expectation taken in the prescribed order. The factor $\nu q$ is the inverse coupling to leading order at the measurement scale. It calibrates the scaling limit in the next note. It is not a determination of the mixing matrix at a fixed subtraction scale.

**Proposition.** At fixed common admitted level every finite linear combination of products of divided characters on disjoint admissible simple loops has a continuum expectation on the fixed tori of W. This includes products of centred squares and disjoint spectator loops. The same assertion holds along the common volume subsequence of I. In the placed extension it holds for independently placed, mutually disjoint loops of the allowed classes.

**Proof.** Expand each product including constants. Each nonempty term is one of W's ensembles, after decomposing real parts, with one divisor per retained loop. W, `thm:main` gives a summable cutoff difference for fixed coefficients. Finite products of bounded sequences of summable variation have summable variation by telescoping, so this also covers centring by finite expectations on the same torus. The volume assertion follows term by term from I. On placed lists use I, `eq:placed-word` and `thm:euclidean`, keeping each recorded level. For products of distinct levels on a torus a change to a common level must retain W, `eq:level-change`. The proposition makes no assertion of summable variation for unconstrained level ratios. $\square$

For example, for $n$ disjoint squares put $m_i=\mathcal W(w_i)$ and $b_i=-2\nu q_i/(\kappa_{\pi_i}a_{q_i}^4)$. The actual correlation with a disjoint spectator list $Y$ is

$$
\mathcal W\left(Y\prod_{i=1}^n H_i\right)
=\left(\prod_i b_i\right)\sum_{J\subseteq\{1,\ldots,n\}}(-1)^{n-|J|}
\left(\prod_{i\notin J}m_i\right)\mathcal W\left(Y\prod_{i\in J}w_i\right)\;.
$$

For $n\geq2$ the connected function without spectators is $\prod_i b_i$ times the loop cumulant. A product at one nominal centre uses distinct displaced loops, with the displacement specified as part of the observable. Raising a divided character on the identical path to a power is outside the proposition. Even when a bare tensor product splits into characters, the divisors of its summands generally differ from the product divisor.

For disjoint balls containing the insertions the expression is continuous in placements and can be integrated against compactly supported tests with a positive margin. For a fixed resolution, symmetry and reflection positivity follow by linear combination of lists, with the reflection acting on every component and offset. In an ergodic state of I the cluster bound passes by the finite sum, with constants depending on the resolution. No uniform cluster bound in $q$ follows.

## 4. Incorporation into the Four Manuscripts

1. After C's density induction one can record the source coefficient identity of Section 2. Keep the original tuning and the four-dimensional action convention.
2. In S the action comparison gives the real concentration bound, and the two-run estimate for the trivial label in `prop:two-run-stopping` supplies the pressure accuracy in S1 of the scalar note. The stopped Wilson word alone does not estimate a shrinking local mark.
3. After W's main theorem one can insert Section 3 for a common level with the finite expansion as proof. The constants in W depend on the level. In particular substituting $q=K$ into its conclusion would be invalid.
4. The new scalar comparison and rooted estimates use I, Parts M and U. The general theorem can be read after that construction. The quadratic alternative additionally uses the nontriviality calculation. The two choices of finite normalisation are not assumed identical.

All calculations are in the Markdown notes. The manuscript sources are unchanged.
