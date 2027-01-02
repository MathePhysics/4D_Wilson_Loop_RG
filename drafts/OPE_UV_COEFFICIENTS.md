# Explicit OPE coefficients in the joint scaling limit

We compute the orthogonal expansion in [the ultraviolet projection note](OPE_UV_PROJECTION.md). This calculation takes place in the limiting Maxwell theory. The passage to the corresponding leading Yang–Mills coefficients uses [the joint moment argument](OPE_UV_MOMENTS.md) at each fixed weight. We obtain a generating function for all the projected pairings, and a closed expression for the weight-four fraction of a centred Wilson loop insertion.

## 1. Passing to the ball

Use the positive half $t>0$ in scaling coordinates, time reflection $\theta$ at zero and the output $y=a e_0$, $a>0$. Write $\theta$ also for the matrix $I-2e_0 e_0^{\rm T}$. Use the maps
$$
 \phi(z)=\theta\left(e_0-\frac{2a(z+a e_0)}{|z+a e_0|^2}\right)\;,\qquad
 \psi(b)=\frac{2a(e_0-\theta b)}{|e_0-\theta b|^2}-a e_0\; .
 \tag{1}
$$
These are inverse maps between the positive half and the unit ball. The final orthogonal factor in $\phi$ fixes the axes at the centre. The derivative of inversion at $2a e_0$ is $\theta/(4a^2)$, so $d\phi_y=-\theta^2/(2a)=-I/(2a)$. This keeps the relative signs between electric and magnetic components in (9). Direct substitution gives $\phi(y)=0$, $|\phi(z)|=\rho_y(z)$, and $\phi\theta\psi(b)=\iota b=b/|b|^2$ away from the exceptional points. We use $\phi$ also on the negative half where it is defined. For a nonzero vector $v$ write $R_v=I-2vv^{\rm T}/|v|^2$.

Use a single colour first. Denote by $f_I(b)$ the positive-half one-particle vector of the two-form component $(\psi^*F)_I(b)$. Thus both Jacobian factors are included. In the increasing two-index basis $I=(\mu,\nu)$ the covariance in [P, line 1681](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1681) is
$$
 D(z)=\frac{\Lambda^2 R_z}{\pi^2|z|^4}\; .
$$
This two-point tensor pulls back to itself under simultaneous use of $\psi$ at both arguments. For translations, dilations and orthogonal maps this follows directly. For inversion one uses
$$
 d\iota_b=|b|^{-2}R_b\;,\qquad
 |\iota b-\iota c|=\frac{|b-c|}{|b||c|}\;,\qquad
 R_b R_{\iota b-\iota c} R_c=R_{b-c}\; .
$$
The last identity follows by expanding the three rank-one reflections, or by restriction to the plane of $b,c$ and its orthogonal complement. The Jacobian factors on a two-form exactly cancel the change of the fourth power of distance. Equation (1) is a composition of these transformations. This is an identity of separated two-point functions. No conformal covariance of the interacting theory is assumed.

In the reflected pairing one argument is inverted in the sphere, with its two-form Jacobian. For $b,c$ in the real open unit ball this gives
$$
 \begin{aligned}
 H_{IJ}(b,c)
   &=\langle f_I(b),f_J(c)\rangle\\
   &=\frac{(\Lambda^2(R_b R_{\iota b-c}))_{IJ}}
             {\pi^2(1-2 b\cdot c+|b|^2|c|^2)^2}\; .
 \end{aligned}
 \tag{2}
$$
Use the continuous value $I/\pi^2$ for the matrix when either argument is zero. In particular $f_I(0)=4a^2[F_I(y)]$ since $d\psi_0=-2aI$. This checks both the reflection sign of the electric components and the radius factor at the output.

## 2. Taylor coefficients are orthogonal by weight

Let $f_{I,n}(b)$ be the homogeneous term of degree $n$ in $f_I$ at zero, with the ordinary Taylor factorial. For positive real $s$ sufficiently small, equation (2) gives
$$
 H(sb,c)=H(b,sc)\; .
$$
Indeed $R_{sb}=R_b$ and $R_{\iota(sb)-c}=R_{\iota b-sc}$. It follows by the two-variable Taylor expansion about the origin that all monomials of $H$ have equal degrees in the two arguments. The Hilbert derivatives exist by the analytic kernel argument. Thus
$$
 \langle f_{I,n}(b),f_{J,m}(c)\rangle=0\quad(n\ne m)\;,\qquad
 \langle f_{I,n}(b),f_{J,n}(c)\rangle
       =[s^n]H_{IJ}(b,sc)\; .
 \tag{3}
$$
The coefficient extraction $[s^n]$ denotes Taylor coefficient at zero. On the real diagonal $R_b R_{\iota b-sb}=I$ for $s$ near zero. Consequently
$$
 \|f_{I,n}(b)\|^2=\frac{1}{\pi^2}\binom{n+3}{3}|b|^{2n}\; .
 \tag{4}
$$
The series converges in norm throughout the real ball and agrees with the vector there by analytic uniqueness along each ray. It can be differentiated on compact subballs. For example the derivative series on any smaller real cube has a polynomial loss in $n$ per derivative by the one-variable polynomial inequality in [the interpolation argument](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields), using a slightly larger cube inside the ball.

Let $E_n$ be the span of the coefficients of all $f_{I,n}$ and all colours. In the original coordinates the span of $E_0,\ldots,E_n$ is exactly the one-leg jet space through weight $2+n$ at $y$. The chain rule gives one inclusion and the inverse map in (1) gives the other. This proves the assertion also on the Maxwell quotient, since the identities concern actual wave vectors. By (3) these spaces are mutually orthogonal in distinct degrees. In particular the eigenvalue assigned to $E_n$ by the weight filtration is $2+n$.

On a symmetric tensor assign the sum of the leg weights and give the vacuum weight zero. Orthogonal projection onto sums through $D$, restricted to invariant tensors, is precisely $P_D^{\rm f}$ of the ultraviolet projection note. To check this, expand the filtered one-leg jet spaces by the preceding triangular change. Normal products at a single point create the corresponding symmetric tensors. Every invariant tensor in the indicated finite sums has an invariant polynomial representative, by taking any representative and averaging over the compact colour group. The label space of [P, line 209](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L209) contains them all. Conversely a polynomial through $D$ only creates tensors of total weight at most $D$. These arguments retain total derivatives.

## 3. A generating function for polynomial and Wilson products

Let $v_{\rm f}(X)$ and $v_{\rm f}(Y)$ be the positive-half vectors of two lists in the joint limit. Write $P_{-1}^{\rm f}=0$ and let $\rho_X,\rho_Y<1$ be maxima of $|\phi|$ on the point and contour positions of each list, using zero for the empty list. Consider
$$
 \mathcal G_{Y,X}(s)=\sum_{D\geq0} s^D
   \left\langle v_{\rm f}(Y),(P_D^{\rm f}-P_{D-1}^{\rm f})
                               v_{\rm f}(X)\right\rangle\; .
 \tag{5}
$$

**Rule.** Take the separated Wick expansion of $S_{\rm f}((\Theta Y)X)$. Leave every contraction internal to one side unchanged, including the rule cancelling self-contractions of normal products. In each cross contraction use ball coordinates as follows.

* For two curvature legs in the pulled-back frame, replace the covariance by
$$
 s^2 H_{IJ}(b,sc)\; .
 \tag{6}
$$
  Keep the usual colour delta. Here $b$ comes from the positive-time representative of $Y$ and $c$ from $X$. The reflection is already included in $H$.
* For an original curvature at $z$ express the wave by the pullback under $\phi$ of $f(\phi(z))$. Keep the Jacobian of $\phi$ at the original point. For derivative legs differentiate the entire resulting expression in the original position, including the Jacobian and the argument of (6).
* For a remaining current leg integrate the pulled-back two-form over a filling of $\phi(C)$ in the unit ball, for example the oriented triangles or the ruled surface from the origin. Use the oriented components of area once for each increasing pair of indices. For same-side contractions keep the original closed-current formula on the paths. No filling is used to evaluate singular coincident kernels.

Indeed (3) gives (6) by summing the one-leg orthogonal projections with their weights. On the unpaired legs left by any fixed internal contractions, a cross pairing multiplies the corresponding powers of $s$. Their exponents sum to the total weight. The permutation sum in the symmetric tensor inner product gives all cross pairings with their Wick multiplicities. This proves (5) for any number of slots.

The function is holomorphic for $|s|\rho_X\rho_Y<1$. In (2) the expression for the cross kernel is rational in $s$, with the real dot product extended bilinearly. For $b,c\ne0$ its only possible finite poles are zeros of
$$
 1-2s\, b\cdot c+s^2 |b|^2 |c|^2\; .
$$
Both roots have modulus $1/(|b||c|)$, with multiplicities. The factors from the reflections have the same denominator after removing the apparent singularity at $b=0$. For instance write $u=|b|^2$, $v=sc$ and $B=1-2b\cdot v+u\,v\cdot v$. Multiplication gives
$$
 R_b R_{\iota b-v}
 =I+\frac{2}{B}\big(
      v b^{\rm T}-b v^{\rm T}
       +2(b\cdot v)b v^{\rm T}-(v\cdot v)b b^{\rm T}
       -u v v^{\rm T}\big)\; .
 \tag{7}
$$
Derivatives preserve the pole locations. Filling by rays stays within the same radial bounds, so convergence and integration are uniform on compact subsets of this disc. Taking $s=1$ recovers the physical **free** pairing. For a diagonal list the coefficients in (5) are nonnegative and the coefficient of $s^D$ is the squared norm captured in exact weight $D$.

**Endpoint of the geometric estimate.** For a fixed finite menu of input labels and contour shapes on a compact separated window with $|\phi|\leq r_0<1$ and $r_0>0$, there are a constant $C$ and an integer $B_0$ such that
$$
 \|(1-P_D^{\rm f})v_{\rm f}(X)\|
       \leq C(1+D)^{B_0} r_0^D\; .
$$
Indeed each differentiated cross edge has a polynomial numerator of bounded degree and a denominator which is a fixed power of the quadratic in (7). Factor the latter as $(1-\zeta s)(1-\bar\zeta s)$ with $|\zeta|\leq r_0^2$. The binomial series for each inverse factor costs a polynomial in the index times $r_0^{2n}$ at order $n$. Fixed products add only polynomial losses by convolution, including the fixed shifts of degree from the numerators. The bounds are uniform over the ray fillings. Apply this to the diagonal of (5), sum the tail and take a square root. By the same finite Gram limit this improves the right side of [the relative estimate](OPE_UV_PROJECTION.md#1-reflection-and-statement) to $C(1+D)^{B_0}r_0^D$ after taking the ultraviolet upper limit. Neither $B_0$ nor $C$ is required to be uniform in the input weight.

For a vector formula one can instead leave the remaining waves unpaired, replace each by its homogeneous Taylor pieces from Section 2, and retain total weight $D$. Pairing this finite expression with any orthonormal output row in that grade gives the individual coefficient in that basis. This also explains the dependence on the reflection centre. This calculation computes the leading limits of the corresponding finite-block Yang–Mills tests in [the moving basis](OPE_UV_PROJECTION.md#5-a-limit-of-coefficient-sequences).

## 4. A centred Wilson loop insertion through weight four

Let $d_{\mathfrak g}=\dim\mathfrak g$. For an oriented polygon $C$ define the six-vector of signed projected areas in ball coordinates by
$$
 A_I(C)=\oint_{\phi(C)} b_\mu\,db_\nu\;,\qquad I=(\mu,\nu)\;,\quad \mu<\nu\; .
$$
Let $K_{C',C}(s)$ be the integral of (6) over the two ball fillings of $\phi(C')$ and $\phi(C)$, contracting both pairs of two-form indices with the corresponding oriented areas. By (2)–(4) its first coefficient and endpoint value are
$$
 K_{C',C}(s)=\frac{s^2}{\pi^2}A(C')\cdot A(C)+O(s^3)\;,\qquad
 K_{C',C}(1)=K(\theta C',C)\; ,
$$
with the closed-current pairing of [the joint moment note](OPE_UV_MOMENTS.md#1-the-scaling-and-the-limiting-rule). For one quadratic normal product of currents on each side only the two cross pairings occur. Thus
$$
 \mathcal G_{\mathcal X(C'),\mathcal X(C)}(s)
       =2d_{\mathfrak g} K_{C',C}(s)^2\; .
 \tag{8}
$$
In particular for a single centred loop, write $B_{IJ}(y)=\sum_\alpha\mathcal N(F_I^\alpha F_J^\alpha)(y)$ in scaling coordinates. The vector through weight four is
$$
 P_4^{\rm f}[\mathcal X(C)]
      =(2a)^4\sum_{I,J}A_I(C) A_J(C)[B_{IJ}(y)]\; .
 \tag{9}
$$
Indeed a current projected onto $E_0$ is $\sum_I A_I(C) f_I(0)$ by Stokes' formula. Each $f_I(0)$ brings a factor $(2a)^2$. Both loop legs must be in $E_0$ through weight four, and the vacuum component is zero. The sum in (9) includes both orders of distinct indices.

Consequently the fraction of the reflected norm squared captured through weight four for the **centred Yang–Mills insertion** (1) of the joint moment note is predicted by that joint limit to satisfy
$$
 \boxed{\displaystyle
 \lim_{q\to\infty}
   \frac{\|P_{4,q}[X_q(C)]\|^2}{\|[X_q(C)]\|^2}
   =\frac{|A(C)|^4}{\pi^4 K(\theta C,C)^2}\; .}
 \tag{10}
$$
The denominator is positive by [the nonvanishing proof](OPE_UV_PROJECTION.md#3-the-norm-of-a-product). The ratio is nonnegative and strictly less than one for every such nontrivial simple polygon. In fact equality to one would put the entire one-colour current wave in $E_0$. Its pairing with exterior curvatures would then agree with that of a linear combination of curvatures at $y$. The two curls are analytic on the connected complement of $C\cup\{y\}$. Along an interior portion of a segment away from $y$ the current has a curl diverging as the inverse square of the normal distance, whereas the point kernel is regular there. This contradicts analytic uniqueness from the negative half.

As a normalisation check, shrink a fixed polygon about $y$ by a further factor $\epsilon$ in scaling coordinates. Since $d\phi_y=-I/(2a)$, its ball area is $\epsilon^2/(2a)^2$ times the original signed area to leading order. The weight-four vector in (9) therefore has the leading factor $\epsilon^4$ times the square of the original area paired with the bilinear field. For fixed shape and finite reflection distance it is the area of the **transformed** curve which enters (9). The formula concerns a reflected orthogonal projection and does not fix a finite subtraction convention in another state.

## 5. A polynomial check

For a single curvature component $I$ at $z$ on the positive side let $v$ be its one-colour wave and put $r=|\phi(z)|$. The coordinate Jacobian at $z$ is a scalar times an orthogonal matrix. By (4) the normalised generating function of the one-leg weights is
$$
 \frac{\sum_n s^{n+2}\|\operatorname{proj}_{E_n}v\|^2}
      {\|v\|^2}
    = s^2\left(\frac{1-r^2}{1-sr^2}\right)^4\; .
$$
For the gauge-invariant bilinear $B_{II}(z)$ the two Wick pairings and colour multiplicity cancel between numerator and denominator. Squaring gives, for $n\geq0$,
$$
 \frac{\|(P_{4+n}^{\rm f}-P_{3+n}^{\rm f})[B_{II}(z)]\|^2}
      {\|[B_{II}(z)]\|^2}
    =\binom{n+7}{7}(1-r^2)^8r^{2n}\; .
 \tag{11}
$$
These weights sum to one. For $0<r<1$ they show that the base $r$ in the norm estimate of [the free projection](OPE_UV_PROJECTION.md#2-the-free-projection-and-its-rate) cannot in general be decreased. Under the joint limit, (11) gives the corresponding fixed-grade fractions for the scaling row with reading $B_{II}$.
