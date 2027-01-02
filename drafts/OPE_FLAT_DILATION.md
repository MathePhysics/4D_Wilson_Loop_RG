# Exact dilation on the flat equation quotient

We address one source of dependence on the output weight in the [time-axis convergence test](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders). This note concerns the **linear diagonal** of the marked calculation at the common limiting classical reference. The starting points are the sampled Maxwell identity of [P, Section 6.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L871) and the curl quotient in [P, Section 18.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2444). We obtain an estimate simultaneous in the ordinary degree, the output weight and the number of steps. No assumption on the spectrum of the interacting Hamiltonian is needed.

## 1. Objects and conclusion

Use unit grids, the fixed block ratio $M>1$ of P and the skew Lie algebra convention. The colour indices are passive for the flat linear operators. First use ordered plaquette legs. A plaquette is indexed by its base $x\in\mathbb Z^4$ and an increasing pair $\mu,\nu$. Negative orientations are read by antisymmetry. In degree $r\geq1$ put $|\mathbf x|_*=\max_{1\leq j\leq r}|x_j|_1$. Use the coefficient norm
$$
 \|a\|_\kappa=\sum_{\mathbf x,I}|a_I(\mathbf x)|\exp(\kappa|\mathbf x|_*)\; .
$$
Here $I$ collects the plaquette and colour indices. We can use the absolute component sum first. Conversion to a Euclidean norm on the finite tensor of indices costs at most $C^r$. This convention drops the harmless additive one in the distance of [P, line 863](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L863). Use the complex bilinear duality on coefficients.

Let $d_0,d_1,d_2$ be the forward lattice exterior differences on sites, bonds and plaquettes. Let $K$ be the flat limiting Hessian of [P, line 873](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L873) and $\mathsf T$ the coordinate tree primitive of a closed plaquette array. Write $X_{r,\kappa}$ for the coefficient space modulo the closed span of the Bianchi and equation relations in each leg as in P. Its dual $Y_{r,\kappa}$ consists of the arrays satisfying, in every leg,
$$
 d_2 Y=0\;,\qquad K\mathsf T Y=0\;,\qquad
 \|Y\|_\kappa^\vee=\sup_{\mathbf x,I}
          e^{-\kappa|\mathbf x|_*}|Y_I(\mathbf x)|<\infty\; .
 \tag{1}
$$
The root is at zero. The primitive may have a polynomial growth loss, harmless inside the exponentially summable rows of $K$. The choice of primitive is immaterial since $K$ kills gradients. Take the symmetric, simultaneous-colour-invariant part by averaging at the end. Equivalently use Euclidean colour norms for the averaging, for which it is contractive.

Let $\bar L$ be P's coefficient action of the stationary linear lift with inverse drift on each leg. Let $\tau_z$ act by simultaneous translation of the coefficient support, so its dual sends $Y(\mathbf x)$ to $Y(\mathbf x+z)$. In a word $W_k$ use $k$ factors $\bar L\tau_{z_i}$ with integer displacements $|z_i|_1\leq C_0 M$. The zero displacements give $\bar L^k$. Write $\pi_{r,D}$ for substitution of the sampled polynomial Maxwell solutions in each leg through total weight $D$. A homogeneous curvature of polynomial degree $l$ has weight $l+2$. This is the curl version of [P, line 939](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L939). For ordered coefficients test all corresponding ordered tensors. For symmetric invariant coefficients the usual polynomial reading suffices by polarisation and averaging.

**Proposition.** There exist $\kappa_*>0$ and $C\geq1$ depending on the fixed flat data, $M$ and $C_0$, such that for $0<\kappa\leq\kappa_*$, every $r\geq1$, $D\geq0$ and $k\geq0$,
$$
 \boxed{\displaystyle
 \|W_k a\|_{X_{r,\kappa}}\leq
      C^{D+1} M^{-k(D+1)}\|a\|_{X_{r,\kappa}}
          \quad (a\in\ker\pi_{r,D})\; .}
 \tag{2}
$$
There are commuting finite-rank weight projections on this quotient, bounded through weight $D$ by $C^{D+1}$, which give the exact unshifted dilation spectrum on their ranges. For large enough $k$ their series with factors $M^{-kw}$ converges to $\bar L^k$ in operator norm.

The estimates are on the quotient. They do not yet produce representatives by the finite noise divergences of P. The [weight comparison](OPE_WEIGHT_BOUNDS.md) deals with the original tree coordinates and the remaining costs.

## 2. From exponentially bounded curls to continuum fields

Write $\mathsf S_2$ for averaging a continuum two-form over each oriented unit face and over independent translations of that face in the centred unit cube, with normalised volume for the cube. Thus $d_1\mathcal S A=\mathsf S_2(dA)$ for the link sampling of P. In tensor powers sample each leg independently.

**Interpolation lemma.** Every $Y\in Y_{r,\kappa}$ is the sample of a continuum tensor $F$ which is closed and co-closed in each argument, is entire in the $4r$ variables, and satisfies
$$
 \begin{aligned}
 Y&=\mathsf S_2^{\otimes r}F\;,\\
 |F_I(\mathbf x+i\mathbf y)|
     &\leq C_1^r\|Y\|_\kappa^\vee
       \exp\!\left(\kappa|\mathbf x|_*+C_2\kappa|\mathbf y|_*\right)\; .
 \end{aligned}
 \tag{3}
$$
The constants can be fixed for all sufficiently small $\kappa>0$ and all $r$. The interpolation is unique among entire fields with a sufficiently small fixed exponential type in each argument separately. The maximum in the exponential, instead of a sum over legs, will be important.

### Logarithms of the individual shifts

Use first the scalar space of sequences $f$ on $\mathbb Z^4$ with finite $\sup_x e^{-\kappa_0|x|_1}|f(x)|$ and annihilated by the single-colour symbol
$$
 \Lambda=\det(K+d_0d_0^*)\; ,
$$
in site-based coordinates. Fix $\kappa_0$ sufficiently small. Every one-leg slice of every component in (1) is in this space. This follows from the adjugate and curl identity in [P, line 2459](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2459). The Laurent coefficients have an exponential moment, and the polynomial growth of a tree primitive does not prevent the identity from being applied.

Let $T_\mu f(x)=f(x+e_\mu)$. In the norm-closed commutative unital operator algebra generated by these shifts and their inverses, all joint character values satisfy $e^{-\kappa_0}\leq|T_\mu|\leq e^{\kappa_0}$ and $\Lambda=0$. On the unit torus the only zero of $\Lambda$ is at the identity. Thus by compactness the character values can all be confined to any given neighbourhood of the identity by choosing $\kappa_0$ small, exactly as in [P, lines 2461–2465](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2461). This argument is used for one leg only. There is no restriction depending on $r$ from a logarithm of a product of $r$ shifts.

Set $p_\mu=-i\log T_\mu$ using the branch at one. The spectral radii of $p_\mu$ can be made smaller than any fixed positive radius used in the analytic symbols below. In fact a convergent power series in $p$ about zero with radii strictly above these spectral radii converges absolutely in operator norm. For each individual power use $\|p_\mu^j\|\leq C_\epsilon(\operatorname{spr} p_\mu+\epsilon)^j$ and commute the factors. Analytic symbol identities valid as germs at zero may be used on this space. For a periodic analytic symbol this agrees with summing its Laurent series in the $T_\mu$. To see this, truncate its Laurent series on a small complex neighbourhood of zero in momentum variables. The remainders tend to zero uniformly on a closed polydisc containing the smaller spectral radii. Cauchy's coefficient bounds give convergence in the preceding power-series calculus, while exponential summability gives convergence in shifts.

The same operators act on slices with the maximum weight in (1) at no cost depending on the number of other arguments. Indeed, translate the point of evaluation of one leg to zero, holding the other arguments fixed. The translated slice at displacement $v$ has modulus at most
$$
 \|Y\|_\kappa^\vee\, e^{\kappa|\mathbf x|_*}e^{\kappa|v|_1}\; .
$$
For $\kappa\leq\kappa_0$ the scalar norm at $\kappa_0$ of this translated slice is bounded by the first two factors. Apply any of the fixed single-leg operators at zero. Its operator norm at $\kappa_0$ bounds the result. Polynomial approximations in shifts and their inverses therefore pass uniformly to all these slice operations, which also commute on different legs. We use this argument for matrix symbols componentwise.

### The exact equation after removing the averages

Here we check the equation on the curls themselves. It would not suffice to apply $\Lambda=0$ alone, since the determinant also contains the symbol used to fix the gradient.

Use the site convention in which $T_\mu$ has multiplier $e^{ip_\mu}$. Put $s_\mu=\operatorname{sinc}(p_\mu/2)$, $b=\prod_\nu s_\nu$, and use the diagonal sampling matrices
$$
 (A_1)_\mu=e^{ip_\mu/2}b s_\mu\;,\qquad
 (A_2)_{\mu\nu}=e^{i(p_\mu+p_\nu)/2}b s_\mu s_\nu\; .
$$
They are analytic and invertible near zero. Forward differences give $d_1 A_1=A_2(ip\wedge)$, and $d_2 A_2=A_3(ip\wedge)$ with the corresponding three-face factor. The identity for the Hessian [P, lines 897–903](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L897), changing the midpoint phases to the site convention, gives an analytic invertible matrix $V$ near zero such that
$$
 V K A_1=(p^t p)I-p p^t\; .
 \tag{4}
$$

There is a periodic analytic matrix $C$ with $K=C d_1$ on potentials. To construct one row of $C$, take a row of $K$ at the origin and put its input in the coordinate tree gauge there. Gradients make no contribution. Each resulting bond variable is a sum of plaquettes along the coordinate rectangles with at most a polynomial cost in the bond distance. The exponential tail of $K$ absorbs this cost, also when one retains a smaller exponential in the distance to the plaquette. Translate this row to every site. For a closed $Y$ of (1) this gives $C Y=K\mathsf T Y=0$ by the tree identity. All sums converge absolutely. In particular the potentially unbounded operation of taking a primitive does not occur inside the spectral calculus.

Set $Z=A_2^{-1}Y$ on one leg. We have $p\wedge Z=0$ and $V C A_2 Z=0$. To see that $\iota_p Z=0$ as well, consider the analytic matrix
$$
 B(p)=V(p)C(p)A_2(p)+i\iota_p\; .
$$
Here $\iota_p$ is contraction with $p$ for the bilinear Euclidean form. Equation (4) says $B(p)(ip\wedge)=0$. Each row, identified with a two-form $b_2(p)$ by the bilinear pairing, therefore satisfies $\iota_p b_2=0$. Write $b_{2,j}$ for the homogeneous degree-$j$ part and set $d_p=\sum_\mu e_\mu\wedge\partial_{p_\mu}$. The product rule gives
$$
 (\iota_p d_p+d_p\iota_p)b_{2,j}=(j+2)b_{2,j}\; .
$$
It follows that $b_2=\iota_p\sum_{j\geq0}d_p b_{2,j}/(j+2)$, with convergence on every smaller polydisc. Thus $B$ factors through $p\wedge$ by an analytic matrix. Acting on $Z$ gives $B Z=0$ and hence $\iota_p Z=0$. This proves both Maxwell equations in the calculus of the single-leg shifts.

### Interpolation, complex bound and uniqueness

For each leg use $\exp(i x\cdot p)A_2(p)^{-1}$ and evaluate the resulting array at the origin in every argument. This defines $F(\mathbf x)$, also for complex arguments. Differentiating replaces a spatial derivative by $ip_\mu$ in that leg. The preceding calculation proves the Maxwell equations and therefore harmonicity in every variable separately. At integer positions the exponential is the lattice translation. Integrating its unit-face displacement and the centred cube displacement gives $A_2(p)$, including the phases in the displayed convention. Hence sampling gives $Y$ exactly.

For real arguments take integer parts first. The remaining fractional shifts with $A_2^{-1}$ have a common operator bound on the fixed scalar space by norm continuity on a compact cube. The translated slice estimate gives
$$
 |F_I(\mathbf x)|\leq C^r e^{\kappa|\mathbf x|_*}\|Y\|_\kappa^\vee\; .
$$
We explain why continuation to imaginary displacements does not multiply the exponential rate by $r$. Take $L=8\max_j |y_j|_2$ for a nonzero imaginary displacement, and apply the Poisson formula in the real four-ball of radius $L$ about each $x_j$. With normalised surface measure on the unit sphere the kernel at displacement $L v$ is
$$
 \frac{1-v\cdot v}{(1-2v\cdot\omega+v\cdot v)^2}\; .
$$
This is the usual four-dimensional ball kernel, obtained by the inward normal derivative of the Dirichlet Green function from $1/(4\pi^2 |x|^2)$ and its inverse point in the sphere. The displayed expression continues with the bilinear dot product and is absolutely bounded for complex $|v|_2\leq1/8$. Use the formula successively in the $r$ legs and continue by uniqueness. Every real point of the product of spheres has maximum radius at most $|\mathbf x|_*+2L$. The product of the bounded kernels costs $C^r$. This proves (3) with, for example, $C_2=16$. The real bound is used on one product of spheres, not separately with an exponential charge for each radius.

For use with the block projection we record a sampling uniqueness argument. In one variable of four components suppose an entire two-form $F_0$ has $|F_0(z)|\leq C_{F_0}\exp(\sigma |z|_1)$ for sufficiently small $\sigma$. With $\alpha$ of length $n>0$, Cauchy's formula at zero at common radius $n/(4\sigma)$ gives
$$
 |\partial^\alpha F_0(0)|\leq C_{F_0}(4e\sigma)^n\; .
$$
Increase $\sigma$ slightly if it is zero. The face and cube average at lattice site $j$ is the value at zero of
$\exp(j\cdot\partial)A_2(-i\partial)F_0$. If all such samples vanish, apply the power series at $T=1$ for
$$
 (\log T)^\alpha A_2(-i\log T)^{-1}
$$
to the sampled values at the origin. This gives $\partial^\alpha F_0(0)=0$ for every $\alpha$, including zero. For justification, in the absolute power series in formal derivatives, each occurrence of $\exp(\partial_\mu)-1$ costs at most $\exp(4e\sigma)-1$ by the derivative bound. This lies strictly inside the common radii at $T=1$ for small $\sigma$. The initial averaging multiplier has a finite absolute sum there as well. Rearrangement and the identities $\log(\exp v)=v$ and $A_2^{-1}A_2=I$ are therefore legitimate. This argument uses no Fourier transform of an exponentially growing array. For several legs apply uniqueness successively with the remaining variables sampled, then with the already recovered variables fixed. This proves the lemma. $\square$

## 3. The lift is exactly a dilation

Let $Y'=\bar L^*Y$. By [P, line 2452](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2452) it belongs to the same dual equation space. The curl row estimate there has bounded exponential sum about the owner of the fine plaquette. For any fixed $r$ this gives boundedness in the maximum weight by summing the rows in all legs. Let $F'$ be the interpolant of $Y'$.

The projection of $Y'$ onto the preceding coarse curls is $Y$. On null potentials the inverse drift is the identity, and the stationary linear lift is a right inverse of the block projection, by [P, lines 911–917](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L911). Taking curls removes endpoint gradients. For any sampled two-form the corresponding projection in one leg is
$$
 Q_{\rm curl}\mathsf S_2 F'=\mathsf S_2\big[M^2F'(M\,\cdot)\big]\; .
$$
Indeed the $M^2$ faces fill the coarse square, while the centred offsets and the unit-cube average partition the centred cube of side $M$. This is also the curl of the link sampling identity in P, using the radial primitive on closed forms. Thus $F$ and $M^{2r}F'(M\,\cdot)$ have identical samples. Choose $\kappa_*$ sufficiently small in (3) that both meet the type bound for sampling uniqueness, including the factor $M$. We obtain the exact identity
$$
 F'(\mathbf x)=M^{-2r}F(\mathbf x/M)\; .
 \tag{5}
$$
Translation of a dual array by integer $z$ corresponds to translation of $F$ by $z$. Successive applications of (5) and the shifts in a word therefore give
$$
 W_k^*Y=\mathsf S_2^{\otimes r}
       \big[t^{2r} F(\mathbf c+t\,\cdot)\big]\;,\qquad
       t=M^{-k}\; .
 \tag{6}
$$
Here $\mathbf c$ repeats one real vector over the legs. Its norm is at most $C_0 M/(M-1)$ by the geometric series of the offsets divided by successive powers of $M$. Reversing all shift conventions only reverses these offsets. The formula uses no logarithm of a simultaneous shift of high ordinary degree.

## 4. Uniform bounds for words

For any real $\mathbf c$ of the size in (6), define the array
$$
 \mathcal D_{\mathbf c}(z)Y
      =\mathsf S_2^{\otimes r}\big[z^{2r}F(\mathbf c+z\,\cdot)\big]\; .
$$
Here sampling applies to the function of the unit-grid variables after dilation. From (3) there are $\rho>0$, $C_3\geq1$, independent of $r$ and of $\kappa\leq\kappa_*$, such that for $|z|\leq 2\rho$,
$$
 \|\mathcal D_{\mathbf c}(z)Y\|_\kappa^\vee
       \leq C_3^r |z|^{2r}\|Y\|_\kappa^\vee\; .
 \tag{7}
$$
Indeed the sample at $\mathbf x$ uses displacements of bounded maximum size. Choose $2\rho(1+C_2)<1/2$. The exponential growth of $F$ is then absorbed by the maximum-distance weight. The resulting power series converges in dual norm on smaller discs by the coordinatewise Cauchy estimates. Its terms are samples of polynomial Maxwell tensors. In the coefficient of $z^{2r+j}$ the displacement polynomial has degree $j$ in all the arguments together and is a sum of terms homogeneous in each. Each such term is closed and co-closed separately, by comparison of powers in the equations of $F$. Its radial potential in a leg of degree $l$ has degree $l+1$, hence weight $l+2$. These are precisely the sampled directions tested by $\pi_{r,D}$ when $2r+j\leq D$. In particular the coefficients belong to the dual equation space by [P, Section 6.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L871).

If $\pi_{r,D}a=0$, the scalar function pairing $a$ with this array vanishes to order at least $m=\max(2r,D+1)$ at zero. For $M^{-k}\leq\rho$, the maximum principle at radius $\rho$ gives
$$
 |\langle a,W_k^*Y\rangle|
     \leq C_3^r\rho^{2r}(M^{-k}/\rho)^m
                   \|a\|_{X_{r,\kappa}}\|Y\|_\kappa^\vee\; .
$$
Decrease $\rho$ to have $C_3\rho^2\leq1$. Thus (2) follows on these words, with constant $\rho^{-(D+1)}$.

### Short words and arbitrarily high degrees

There are only finitely many shorter lengths, but a bound $C_M^r$ for these lengths would not be uniform in $r$. We give the additional estimate. In a single leg let $\mathcal B$ denote the dual curl lift. For an integer $u$ and a closed one-leg solution $y$ with
$$
 |y_I(v)|\leq e^{\kappa|v-u|_1}
$$
in each component, we have, uniformly at fine plaquettes $x$ whose owner is $u$,
$$
 |(\mathcal B y)_I(x)|\leq M^{-2}+o_{\kappa\downarrow0}(1)\; .
 \tag{8}
$$
Translate the coarse owner to zero and the fine point by the corresponding multiple of $M$. The latter has only finitely many possibilities. The curl lift commutes with such translations by [P, line 2452](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2452). If (8) fails, take a sequence with $\kappa$ decreasing to zero, then a pointwise convergent subsequence on the countable grid. The limit is a bounded solution by exponential summability of the rows of $C$ and the local Bianchi relations. Its interpolant is bounded on the real space by (3), with the same constant for arbitrarily small positive exponents. A bounded entire real harmonic function is constant, directly by the derivative estimate in the Poisson formula on balls of increasing radius. Thus the limiting array is constant. Its lift is exactly $M^{-2}$ times this constant by (5), and the lift at the selected point converges by the exponential tail of the row. This contradicts the failure of (8).

For fixed other arguments normalise the slice by the maximum weight at its owner and those arguments. The triangle inequality gives exactly the hypothesis of (8). The owner satisfies $|u|_1\leq |x|_1/M+C_M$. Including a shift $|z|_1\leq C_0M$ changes the fixed additive constant only. Consequently the operation in that leg has norm at most $(M^{-2}+o(1))e^{\kappa C'_M}<1$ for sufficiently small $\kappa_*$. Operations in other legs preserve the one-leg equations still to be used, by absolute summability. Applying the estimate successively proves a bound of one for every word on ordered components. For Euclidean colour norms one uses the same scalar estimate on pairings with a unit colour tensor, since the lift is colour diagonal and all the estimates are uniform over such pairings. The plaquette directions can be kept in the component maximum throughout, as in (1). Thus for $M^{-k}>\rho$ the bound one implies (2) with $C=\rho^{-1}$. $\square$

## 5. The weight projections

At $\mathbf c=0$ let $P_w^\vee$ be the coefficient of $z^w$ in $\mathcal D_0(z)$, with zero coefficients below $2r$. Its range is the finite-dimensional space of samples of homogeneous Maxwell tensors of total weight $w$. It fixes such an array, and kills those of every different homogeneous weight, by sampling uniqueness on polynomials. The ranges are in these spaces by Section 4. Thus the maps are mutually annihilating idempotents. Estimate (7) gives for $w\geq2r$
$$
 \|P_w^\vee\|\leq C_3^r \rho^{2r-w}\leq \rho^{-w}\; .
$$

These are adjoints of bounded projections $P_w$ on $X_{r,\kappa}$. Indeed the homogeneous coefficients of $F$ at zero are evaluations of products of the logarithms of the shifts and the inverse sampling multipliers, followed by evaluation at the origin. Each of these functionals is a norm limit of finite linear combinations of coordinate evaluations, by the slice estimate in Section 2 and the convergent power series in shifts. Coordinate evaluations belong to the predual quotient, whose canonical image in the bidual is closed. There are only finitely many coefficients at each weight. This gives a finite-rank preadjoint, without identifying the strong dual of a bounded-sequence space with a space of summable sequences.

In particular $P_{\leq D}=\sum_{w\leq D}P_w$ has kernel $\ker\pi_{r,D}$ and norm at most $C^{D+1}$. It provides a section of the physical readings with this bound if the reading space is given its **minimum quotient norm**, the infimum of the norms of its preimages. It is not a condition-number estimate for the numerical calibration matrices in P. For the unshifted lift, (5) and the Taylor expansion at zero give
$$
 \bar L P_w=P_w\bar L=M^{-w}P_w\; .
$$
For $M^{-k}<\rho$ the following expansion is absolutely convergent in operator norm,
$$
 \bar L^k=\sum_{w\geq 2r}M^{-kw}P_w\; .
 \tag{9}
$$
It follows by evaluating the Taylor series (7) against arbitrary pairs in the duality. In particular no polynomial in $k$ from a Jordan block is required on the equation quotient.

There is also a simultaneous equivalent norm on $\ker\pi_{r,D}$ for all permitted translations. For a vector in that kernel put
$$
 |a|_{D,\kappa}=\sup_{k\geq0,\,W_k}
                  M^{k(D+1)}\|W_k a\|_{X_{r,\kappa}}\; .
$$
The identity word and (2) give
$$
 \|a\|_{X_{r,\kappa}}\leq |a|_{D,\kappa}
              \leq C^{D+1}\|a\|_{X_{r,\kappa}}\; .
$$
Every one-step map preserves the kernel, since translation and dilation preserve the degree filtration on polynomial tests. Concatenation then bounds every one-step norm by $M^{-(D+1)}$. This supplies a quantitative replacement on the quotient for the fixed-degree spectral step in [P, Section 18.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2472).

## 6. What this estimate leaves open

The full calculation has ordinary Taylor tensors before passage to the equation quotient, numerical choices of finite controls, a nonlinear triangular action between ordinary degrees and a remainder in the original marked norm. Equation (9) does not control any of these by spectral calculus. In particular, for each fixed $\kappa$ the conclusion about (2) is uniform in the maximum degree, whereas a later step which selects a $\kappa$ tending to zero with the desired accuracy must keep track of the conversions involving $1/\kappa$. The [comparison with tree coordinates](OPE_WEIGHT_BOUNDS.md) makes this dependence explicit.
