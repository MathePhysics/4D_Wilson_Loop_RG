# A Euclidean prediction form of (AL)

Fix one selected ergodic Wilson functional $\mathcal W$. All scalar products below start with the [divided Wilson correlations](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129) in the [ordered ergodic construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). Write $\mathcal D$ for the complex span of lists strictly in positive Euclidean time, including the empty list $1$. Use the reflection with complex conjugation $\Theta$ and the positive Euclidean shift $\tau_t$. Put
$$
 K_t(F,G)=\mathcal W(\Theta F\cup\tau_tG),\qquad t\ge0 ,
$$
with sesquilinear extension. Quotient the null vectors for $K_0$ and complete in $\|F\|_0^2=K_0(F,F)$. We call the elements of the completion columns. The shifts are contractions and each $K_t$ is positive by reflection and the half-shift formula.

## Inequality with an unrestricted input list

Fix $0<d<R/10$ and $d\le s\le R$. Use the difference of two copies of the same list
$$
              W_s(F)=\tau_s F-\tau_{2s}F .
$$
The simplest prediction form of the proposed inequality is
$$
 \boxed{\displaystyle
     \inf_{Y\in\mathcal P_{R,d}}
        \int_0^R K_t(W_s(F)-Y,W_s(F)-Y)\,dt
                   \ \le\ C_R\,d\, K_0(F,F).}                    \tag{EP}
$$
Here $F$ is **any** finite complex combination of positive-time lists. One uses a single predictor $Y$ throughout the integral. The real space $\mathcal P_{R,d}$ is specified from correlations below. The integrand is $\|\tau_{t/2}(W_s(F)-Y)\|_0^2$. Neither the input nor the error metric depends on the thickness. The bound requires a squared error of order $d$ as the two allowed regions approach the sphere.

Both (EP) and the finite-sum form below are equivalent to [(AL)](YM4_Boundary_Correlation.md#L26) up to numerical constants. These equivalences are proved here. The inequalities themselves remain open.

For the application at the sharp sphere, the [fixed-list estimate (P)](#what-suffices-for-the-sharp-sphere) below suffices, even with a logarithm and a separate constant for each input list.

The [single-face Wilson construction](../10-Time-faces/YM4_Remote_Face.md) now gives a stationary reversible transition with the same selected heat columns. Its [link estimates (20) and (21)](../10-Time-faces/YM4_Remote_Face.md#the-three-prediction-errors-on-the-wilson-links) prove the rates for the part of all three dual pairings within distance $O(d)$ of the sphere. The contribution from the remaining links on that same face is open.

For the **whole** pairing, [the independent time shifts argument](../07-Grids-and-energy/YM4_Euclidean_Planes.md#products-and-arbitrary-linear-combinations-around-a-sphere) proves (8) and the fixed-list dual bound for finite-energy sums of products of bounded spatial readings in grid cells meeting the prescribed layer. It permits [cutoff-dependent readings with no energy bound on the factors](../07-Grids-and-energy/YM4_Euclidean_Planes.md#arbitrary-cutoff-dependent-readings-as-factors) and [joint readings with index ranges growing at the cutoff](../07-Grids-and-energy/YM4_Euclidean_Planes.md#index-sums-growing-with-the-cutoff). The constants have no dependence on the coefficients or number of cells. The extension from this class to the admissible columns in (3) is unresolved.

The [staggered time argument](../07-Grids-and-energy/YM4_Separate_Times.md) now gives these whole-pairing estimates for **one arbitrary bounded joint reading** on strictly interior subcubes of the grid, with no expansion in products and no bound on its complexity. It uses [separate time reversals on the joint probability law](../10-Time-faces/YM4_Joint_Observations.md#from-oa-to-oa-on-increments). The final constant is independent of the clearances. Each clearance is kept positive through the temporal increment limit.

This includes [unbounded finite-energy observations in arbitrarily short time windows](../07-Grids-and-energy/YM4_Separate_Times.md#measurements-in-arbitrarily-short-time-windows) at fixed spatial clearance. Their approximations need only converge in ordinary Euclidean second norm. [Equation (8) for time derivatives](../07-Grids-and-energy/YM4_Separate_Times.md#finite-drops-for-time-derivatives) controls the finite initial drop for $H^\alpha w$, $\alpha\ge1/2$, when $w$ is such an observation and the derivative exists. [Equation (9) for parallel planes](../07-Grids-and-energy/YM4_Separate_Times.md#a-collection-of-parallel-planes) controls the projection onto their observations alone.

For the initial drop at finite $d$, [the third Euclidean difference](../07-Grids-and-energy/YM4_Euclidean_Planes.md#the-finite-drop-for-one-observation-region-and-for-separated-sums) proves the dual bound for (E) on a spatial interval of width $O(d)$ with arbitrary transverse extent, and on sums of joint readings in separated cubes around the sphere. This argument does not require finite temporal energy.

The [reverse RG comparison](../../Working/YM4_Local_RG.md) and [the joint wall estimate](../07-Grids-and-energy/YM4_Grid_Energy.md) now remove the spatial gaps from the **finite-energy** assertion for row readings. They give (8) for a connected spherical layer including every crossing link, and the differentiated-column argument above therefore gives the finite-drop inequality on $H^\alpha w$, $\alpha\ge 1/2$, for these readings whenever the derivative exists. The proof uses the entire vector of increments on a fixed time interval. The [matrix estimate for the full grid](../07-Grids-and-energy/YM4_Grid_Energy.md#the-matrix-and-weighted-products) permits [unrestricted coefficients multiplying local differentials](../07-Grids-and-energy/YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted). Its [consequence for an additional record](../07-Grids-and-energy/YM4_Increment_Matrix.md#additional-observations) permits a finite record shared by all the increments.

The [time displacement argument (12)](../07-Grids-and-energy/YM4_Grid_Energy.md#why-the-weighted-representation-cannot-include-every-admissible-column) rules out identifying all of (3) with this weighted space. The heat drops themselves are constant along each such orbit. The [averaged Wilson product identity (8)](../07-Grids-and-energy/YM4_Parity_Pairing.md#a-weighted-pairing-with-a-distant-coefficient) shows that imposing this representation separately in each time parity fails as well.

## Estimates using both orders for unrestricted admissible kernels

The following working arguments take the kernel on the left from (3) without any further representation assumption. Their scope concerns the columns against which it is paired.

* The [finite boost estimate (1)](YM4_Finite_Boost.md) controls the complex pairing against a sum of derivatives over the sphere. The probes can have arbitrary kernel norm. Its [quarter turn (7b)](YM4_Finite_Boost.md#the-positive-euclidean-time-value) gives a positive Euclidean time estimate with divided Wilson marks. For $s^2\le Rd$ the squared bound has coefficient $C D_a(0,d)/s$ against the sum of the regularised probe energies.
* At $s_n\to0$ and $d_n/s_n\to\sigma$, the [separated chart argument](YM4_Rescaled_Pairing.md) uses the real pairing on independent normal translations. The [growing arrays](YM4_Rescaled_Arrays.md) allow bounded sums of squared column norms and no bound on the individual kernel norms. The [product estimate (2)](YM4_Rescaled_Products.md) includes growing coefficient arrays of arbitrary fixed degree with individual positive energy transfers. The projected squared bound is $C\sigma$ after unit initial-drop normalisation.
* In the [maximal signal normalisation](YM4_Rescaled_Boosts.md) all measured contributions with two or more separated positions vanish for a sequence of divergent ratios with $s_n\to0$. The [independent boost proof](YM4_Rescaled_Boosts.md#removing-the-displacement-and-the-derivatives) works also for separate positions with the same limiting normal. Under (3a) there, including $s_n^2\le C R d_n$, the contribution of one position vanishes as well by [the finite estimate (9)](YM4_Finite_Boost.md#moving-the-measured-part-through-the-sphere).

* [Transfer to shorter lengths](YM4_Boost_Transfer.md) locates the invariant mass of a nonzero pairing even for $s^2\gg Rd$. In the [sharp version (2)–(3)](../10-Time-faces/YM4_Sharp_Transfer.md) the full spectral weight at $h$ dominates the projected heat signal at $s$ with constant one when $\max(d,s^2/R)\ll h\ll s$ in the indicated limits. The proof identifies the two orthogonal contributions from opposite boosts. [Equations (9)–(10)](../10-Time-faces/YM4_Sharp_Transfer.md#consequence-at-several-different-comparison-lengths) resolve angular momentum at the output and compare several lengths against one common energy measure.
* [The angular estimate (3)](YM4_Angular_Average.md) treats a single joint Hermitian observation involving an entire displaced interior cone and a displaced exterior. A signed weight exploiting both reflection frequencies removes the logarithm in the angular integration.
* [The translated joint estimate (2)](../10-Time-faces/YM4_Translated_Correlations.md) includes measurements through the sphere on opposite caps with arbitrary distant regions in the same observation. The angular mean of the squared pairing using $(sH)^2 T(s)$ is bounded by $C D_a(0,d)$ for $s^4\le R^3d$. [Equations (7) and (8)](../10-Time-faces/YM4_Translated_Correlations.md#summing-the-directions-with-initial-drops-on-both-columns) give a sum over directions with initial drops on both columns for $(sH)^3 T(s)$.
* [Explicit predictors (9)–(11)](../10-Time-faces/YM4_Translated_Correlations.md#explicit-predictors-for-the-original-heat-difference) use the original difference $W_s$. For one joint Hermitian column in these regions and its multiple by $i$ they prove (EP) with $A=c s/d$ for $s^2\le Rd$. The cost for arrays and the extra margin for real sums are specified there.
* [Shortening the time displacements (3)–(4)](../10-Time-faces/YM4_Time_Displacements.md) gives (EP) for a Hermitian input reaching distance of order $s^{2/3}d^{1/3}$ across the sphere when $s^2\le Rd$. It gives the original finite sum (E) for the imaginary multiple of a Hermitian input reaching distance of order $\sqrt{sd}$ when $s^3\le R^2d$. These statements retain the two angular caps and the distant regions specified there.
* [The outgoing energy estimate (1)](../10-Time-faces/YM4_Joint_Energy_Transfer.md) controls joint insertions acting on a differentiated time average of the original admissible column, with no bound on the input kernel norm. For the undifferentiated input, [the transfer weights](YM4_Transfer_Weights.md) give the exact threshold on monotone incoming energy weights for a fixed positive commutation interval.
* [The singular Wilson estimate](YM4_Wilson_Transfer.md) bounds the action of a two-sided kernel on divided Wilson lists with a heat margin on the output, using the weighted size of the kernel on the vacuum. It allows [a whole disjoint list at a common time](YM4_Wilson_Transfer.md#a-whole-disjoint-spatial-list-at-one-time) and [independently displaced separated groups](YM4_Wilson_Transfer.md#independent-displacements-of-separated-groups). The uniformity in removal of the time regulator uses a fixed positive commutation clearance.

The full inequality (4) remains unresolved. These estimates do not exhaust the possible band norm by the measured contributions. The sharp transfer uses a range of shorter lengths bounded by the curvature scale $s^2/R$. In the sum over directions the sum of the individual initial drops can exceed the drop after summation.

## Finite-sum version

Put $n=\lceil R/d\rceil$ and write
$$
      V=\tau_{s/2}F-\tau_{s/2+d}F .
$$
Let $\mathcal P_{R,d}$ be the real prediction space specified below. The proposed inequality is
$$
 \boxed{\displaystyle
   \inf_{Y\in\mathcal P_{R,d}}\
       \sum_{j=0}^{n-1} K_{jd}(V-Y,V-Y)
        \ \le\ C_R\,\frac ds\,[K_0(F,F)-K_d(F,F)] .}             \tag{E}
$$
The input $F$ is **any** finite complex combination of positive-time lists. Use the same $Y$ in every term. The summand is $\|\tau_{jd/2}(V-Y)\|_0^2$. The comparison uses only gaps $jd<R$ for the error. The bound is equivalent to [(AL)](YM4_Boundary_Correlation.md#L26) up to a numerical factor, as proved below. The inequality itself remains open.

The gain can be seen directly on one list. With $C_F(t)=K_t(F,F)$ the error for $Y=0$ telescopes to
$$
   C_F(s)-C_F(s+d)-C_F(s+nd)+C_F(s+(n+1)d).
$$
For fixed $s>0$ and a fixed list of positive time margin, this is $d(C_F'(s+R)-C_F'(s))+O_{F,s,R}(d^2)$. The proposed bound on the error after prediction is $O_{F,s,R}(d^2)$. The derivatives exist by the positive margin. The uniform inequality retains the displayed right side of (E), including cancellations for combinations of lists.

For example, for a finite family of predictors $Y_1,\ldots,Y_m$, form the real matrix and vector
$$
 G_{kl}=\sum_{j<n}\operatorname{Re}K_{jd}(Y_k,Y_l),\qquad
 r_k=\sum_{j<n}\operatorname{Re}K_{jd}(Y_k,V).
$$
The error on their real span is $\sum_{j<n}K_{jd}(V,V)-r^{\mathsf T}G^+r$, where $G^+$ is the Moore–Penrose inverse. Taking the infimum over finite families gives the left side of (E).

## Specifying the predictors from Euclidean data

The prescription below retains exactly the localisation in the stated Wilson net. It is analytic and can use arbitrarily many correlations. It does not identify a sharp algebra of individual spatial links.

Use sesquilinear kernels $a$ on lists with
$$
                  |a(F,G)|\le C_a\|F\|_0\|G\|_0 .
$$
The adjoint is $a^*(F,G)=\overline{a(G,F)}$. Define the column $aG$ by $K_0(F,aG)=a(F,G)$. Products use this pairing, $(ab)(F,G)=a(F,bG)$. Equivalently for a growing finite span of lists $L_i$ with dense union, take the limit of
$$
              \sum_{i,j}a(F,L_i)\,[K_0(L,L)^+]_{ij}\, b(L_j,G).
$$
This is insertion of the orthogonal projection onto the finite span. For any family $\mathcal B$ of kernels let $\mathcal B^\circ$ consist of all bounded kernels $c$ for which $cb=bc$ for every $b\in\mathcal B$.

**The two sides of the plane.** We define a family $\mathcal D_\rho$ by the following power series condition on $a$ and $a^*$. First consider the unshifted frame. For a spatial loop $C$ contained in a ball of radius $r$ about zero take $h>0$ with $2r+h<\rho$. For lists $F,G$ with time margins greater than $2h$, use the two scalar functions of real $u$
$$
   \begin{cases}
     a(F,\,\tau_u C\cup G),&0<u<h,\\[2mm]
     a(\tau_{-u}\bar C\cup F,\,G),&-h<u<0.
   \end{cases}                                                    \tag{1}
$$
Here $\bar C$ uses the conjugate character. Require **one power series about zero of radius at least $h$** whose restrictions are these two functions. Only disjoint insertions occur. No value of a sharp column at zero is required.

**All placements.** In (1) also use the kernels $a_g(F,G)=a(gF,gG)$ with the frame changes below. Let $g$ consist of a tilt of parameter $\eta$ along a spatial unit vector $e$, followed by a displacement $(b,x)$. Spatial rotations can be included before the tilt by rotating the spatial input. Use (1) for every $h>0$ satisfying both
$$
     |b\pm(2r+h)\cosh\eta|+
             |x\pm(2r+h)\sinh\eta\,e|<\rho .                      \tag{2}
$$
The two signs in each inequality agree. These are the two tip conditions from the [assignment with radius $2r$](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317).

Here is a scalar prescription for $gF$ to specify the information used by this version. Spatial motions act literally on the lists. For the tilt use small **real Euclidean rotations** $R_v$ in the time and $e$ plane, with infinitesimal matrix sending $e_0$ to $-e$ and $e$ to $e_0$. For time displacement use small signed Euclidean time shifts instead. Denote the relevant moved list by $F_v$, taking $|v|$ small enough that it stays strictly positive. For each list $L$ determine the finite complex measure $\mu_{L,F}$ with an exponential moment in a neighbourhood of zero by
$$
            K_0(L,F_v)=\int_{\mathbb R}e^{-vp}\,d\mu_{L,F}(p).
$$
Use the column with pairings $\int e^{i\gamma p}\,d\mu_{L,F}(p)$ for $\gamma=\eta$ or $b$, respectively. Do this one motion at a time and extend each isometry by continuity before composition. These transforms use the Euclidean Gram data only. They retain the analytic continuation inherent in the tilted assignments. Existence and the convention are justified below.

**Two radii.** Call a bounded kernel $a$ admissible if
$$
                a=a^*,\qquad a\in\mathcal D_{R-d},\qquad
                ac=ca\ \text{for every }c\in\mathcal D_{R+d}.
                                                                    \tag{3}
$$
All products in (3) use the Gram rule above. Define $\mathcal P_{R,d}$ to be the columns $Y$ such that $\operatorname{Im} a(1,Y)=0$ for every admissible $a$. This is a closed real subspace. A construction by spans, useful for making predictions, is given below.

An equivalent direct version of (AL) is even shorter. For each admissible $a$ take $X=a1$ and ask for
$$
      K_s(X,X)-K_{s+d}(X,X)
          \le C_R\frac ds \big(K_0(X,X)-K_d(X,X)\big).             \tag{4}
$$
This version preserves the exact constant. Both sides are limits of ordinary reflected correlations of lists converging to $X$ in reflection norm.

## Why the power series condition gives precisely the right space

Work first on the full reflection space. Identify a bounded kernel $a$ with its bounded representative $B$ by the Gram pairing. We show that $\mathcal D_\rho$ represents $M_\rho'$.

For the scalar frame prescription, [the local Euclidean group action](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1104) gives $[F_v]=e^{-vK}[F]$ for small real rotations and $[F_v]=e^{-vH}[F]$ for time shifts. For the rotation, the action on smooth placement integrals is the one in the [rapidity argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1388). To pass to a list use approximate identities with a common open margin along a short rotation arc. Both endpoint vectors converge in reflection norm by continuity on disjoint lists. Closedness of $e^{-vK}$ gives the formula. Both signs of small $v$ are available, so the scalar spectral measures have exponential moments. Uniqueness follows from uniqueness of the Fourier transform by continuation in a strip. The prescribed columns are consequently $e^{i\eta K}[F]$ and $e^{ibH}[F]$. With $ie_0$ as time basis vector, $i$ times the indicated rotation generator sends $ie_0$ to $e$ and $e$ to $ie_0$. This gives (2). In the following computation replace $B$ by $U(g)^*BU(g)$ to cover any such frame.

**Matching across zero.** Use the [time-zero form and block bounds](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1172). For $0<|\operatorname{Re}z|$ and $|z|<h$, the two functions in (1) extend separately by
$$
 \begin{array}{ll}
  b_C(e^{-\bar z H}B^*F,e^{zH}G),
                                  &\operatorname{Re}z>0,\\
  b_C(e^{-\bar z H}F,e^{zH}BG),
                                  &\operatorname{Re}z<0 .
 \end{array}                                                       \tag{5}
$$
The slot with the arbitrary bounded kernel always has a positive heat margin on its own side. The other slot has a fixed spare margin. For real $z$ these are precisely the list expressions by the half-interval composition law and the adjoint relation. In particular there is no demand that $b_C(\cdot,\Omega)$ be a vector.

On the line $z=-it$ the two boundary values after Gevrey smearing in $t$ are the two weak orders of $B$ and the smeared loop. Indeed with $z=\epsilon-it$ the integrated expression is
$\langle T(\epsilon)B^*F,\Phi_C(f)e^{\epsilon H}G\rangle$.
The opposite side gives $\langle\Phi_{\bar C}(\bar f)e^{\epsilon H}F,T(\epsilon)BG\rangle$. This is the [boundary passage in the construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1437). A common power series therefore implies the weak commutation identities for $B$ and $B^*$ throughout the open interval. The deep lists are dense in the topology of $\mathscr E_\alpha$ since $T(a)$ maps the Hilbert space continuously into it with dense range for every fixed $a>0$. The [weak graph argument](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1333) gives commutation with the graph entries. Every compactly supported smearing assigned strictly inside the ball can be divided by a finite Gevrey partition into subintervals satisfying (2) after recentering. Strict containment allows small time shifts of the pieces. The weak identities add before taking the closure of the full field.

Conversely suppose $B$ commutes with those graph entries. The smeared boundary values of (5) agree on $|t|<h$. To see that this yields the asserted radius even for singular insertions, convolve both branches in the imaginary direction with a real Gevrey approximate identity of support $[-\epsilon,\epsilon]$. For fixed $\epsilon$ the convolutions are continuous down to the diameter by the [energy block estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1292), also locally uniformly in the centre of the smearing. They glue by Morera on each strictly smaller disc once $\epsilon$ is small.

Here are uniform bounds for removing the convolution. On compact subdiscs away from the diameter the absolute values are bounded by $C\exp(C|\operatorname{Re}z|^{-4})$ by the [width bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1271), using a heat width proportional to $|\operatorname{Re}z|$ near zero. This bound also holds off the diameter for the convolutions, independently of sufficiently small $\epsilon$. Around each interior point of the diameter take a thin rhombus with tips $i a,i b$ on the diameter, $a<b$, contained in a strictly smaller disc. Multiply by
$$
              \exp\big(-(-i z-a)^{-5}-(b+i z)^{-5}\big).
$$
Choose the tip angles sufficiently small. Near each tip the real part of the corresponding inverse fifth power is bounded below by a positive multiple of the inverse fifth power of the distance to that tip throughout the rhombus. On each incident edge $|\operatorname{Re}z|$ is comparable to that distance. The product thus has uniformly bounded boundary values, extending by zero at the tips for each fixed convolution. The maximum principle gives uniform bounds before multiplication on interior compact subsets. Normal families and convergence off the diameter now give a single holomorphic function on $|z|<h$. Its Taylor series at zero proves (1). This proves the identification of $\mathcal D_\rho$.

**The vacuum sector.** Thus (3) represents exactly the bounded self-adjoint elements of $M_{R-d}'\cap M_{R+d}$ on the full reflection space. This gives exactly the desired vacuum columns on the [cyclic restriction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1479). In detail the compression to the cyclic sector is a normal representation of $M_{R+d}$, with kernel a central summand. Lift a self-adjoint element of the compressed relative commutant to the complementary central summand. Its commutators with $M_{R-d}$ are in that same summand and have zero compression, hence vanish. The reverse implication follows by restriction. This argument imposes no cyclicity assumption for a bounded cone.

Consequently (4) is precisely (AL) on self-adjoint elements. The two-term convention of (AL) follows by adding the estimates for the self-adjoint parts. For a convergent sequence $X_j\to X$ of columns the error in $K_t(X_j,X_j)$ is at most $(\|X_j\|_0+\|X\|_0)\|X_j-X\|_0$ uniformly for $t\ge0$.

**Constructing the prediction space by spans.** Let $p$ be the Gram projection onto the closed complex span of $c1$ for $c\in\bigcup_{\rho>0}\mathcal D_\rho^\circ$. This is the cyclic sector since the centred cones exhaust all bounded cones. Include its full orthogonal complement among the predictors. Inside its range use the closed real span of
$$
             \tfrac12(W+W^*)1,\qquad
             \tfrac1{2i}(W-W^*)1,
$$
where $W$ ranges over finite products, including the empty product, of the compressed kernels $pcp$ for
$c\in\mathcal D_{R-d}^\circ$ or $c\in\mathcal D_{R+d}$. The two kinds may occur together. The first family gives the smaller interior and the second gives the full commutant of the larger cone on the sector. For the latter statement extend any commuting operator by zero on the orthogonal complement, since $p$ reduces the larger cone. By strong density on the vacuum this prescription gives $K(N)=\overline{N_{\rm sa}\Omega}^{\,\mathbb R}$ on the sector, where $N=M_{R-d}\vee M_{R+d}'$ there. Its real orthogonal complement is $iK(N')$ by [the real duality argument of Proposition 26](../../../FACTORIALITY_4D.md#L1580). The needed cyclicity for $N$ follows from the exterior wedge. This proves the span prescription for $\mathcal P_{R,d}$.

### Concrete predictors made of positive-time lists

One can give trial columns without solving for any unknown kernel. For example take a spatial loop $C$ with real character, or a self-adjoint combination with its conjugate. Suppose its assigned closed cone, with a margin $h>0$ of time translation, lies in the smaller ball or is spacelike to the larger ball. Choose a real compact Gevrey test function $f$ supported in $(-h,h)$ of the order in the [time-smearing construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1292). Here is the construction of one predictor using positive Euclidean shifts only.

Choose $a>0$ and $X_a=\tau_a C$. Let $\nu$ be the measure on $[0,1]$ whose moments are $K_{na}(X_a,X_a)$ for $n\ge0$. Reflection positivity and the contraction property give this measure uniquely. In $L^2(\nu)$ approximate the function
$$
         g(x)=x^{-1}\widehat f(-\log(x)/a),\qquad
         \widehat f(E)=\int e^{itE}f(t)\,dt ,
$$
by polynomials $p_j(x)=\sum_k c_{jk}x^k$. The value at zero is immaterial. Then
$$
              Y=\lim_j\sum_k c_{jk}\,\tau_{(k+1)a} C
                           \quad\text{in reflection norm}          \tag{T}
$$
is in $\mathcal P_{R,d}$. The individual terms at positive shifts need not be predictors on their own.

Indeed $\nu$ is the spectral measure of $T(a)$ on $X_a$, with no atom at zero. On each bounded energy interval $g(T(a))X_a$ is exactly the smeared vacuum column of $C$, since $x^{-1}$ reverses the initial positive displacement on that interval. The Gevrey decay dominates the block growth, proving square integrability without undoing the heat on an unsmeared column. The norm error in (T) equals $\|p_j-g\|_{L^2(\nu)}$. The smeared field and its adjoint agree on the vacuum for these real choices. Affiliation and bounded polar truncations therefore place $Y$ in the real prediction space by the span description. For a non-real character one uses the two self-adjoint combinations before forming $X_a$.

For a fixed disjoint spatial list with the assignments on either of the allowed sides, the [common-time argument](../../../WILSON_COMMON_TIME.md#L5) gives the same construction with its prescribed Gevrey order. These are explicit available predictors. Exhaustion of $\mathcal P_{R,d}$ by them is not used.

## Why the finite sum suffices

This part uses just Hilbert geometry and a local spectral estimate. Work on the underlying real Hilbert space, put $b_d=(1-T(d))^{1/2}$, and set
$$
       J_n=\sum_{j=0}^{n-1}T(jd),\qquad
       L=\mathcal P_{R,d}^{\perp_{\mathbb R}} .
$$
Here $L$ is the real closure of $iX$ for $X$ in (4). Since $1\le J_n\le n$, the infimum in (E) equals
$$
       \sup_{0\ne z\in L}
          \frac{|(z,V)_{\mathbb R}|^2}
               {\langle z,J_n^{-1}z\rangle}.                      \tag{6}
$$
Indeed this is the squared distance of $J_n^{1/2}V$ from $J_n^{1/2}\mathcal P_{R,d}$, whose orthogonal complement is $J_n^{-1/2}L$. Since $V=b_d^2 T(s/2)F$,
$$
   (z,V)_{\mathbb R}=(b_d T(s/2)z,b_d F)_{\mathbb R},\qquad
   K_0(F,F)-K_d(F,F)=\|b_dF\|^2 .
$$
The $b_dF$ for finite complex list combinations are dense in the closure of the range of $b_d$, and $b_d T(s/2)z$ belongs to that range. Hence (E) is equivalent with the same constant to
$$
       \|b_d T(s/2)z\|^2\le C_R(d/s)\langle z,J_n^{-1}z\rangle
                                     \qquad(z\in L).               \tag{7}
$$
Since $J_n^{-1}\ge b_d^2$, (4) implies (7). To go back, first subtract the vacuum component from $z$. This stays in $L$, as the coefficient on $i\Omega$ is real and $i\Omega\in L$. Neither drop changes.

For centred $z\in L$ the [local spectral bound](YM4_Scalar_Cancellation.md#L36) in $O_{2R}$ gives
$$
       \|1_{(0,\lambda]}(H)z\|^2\le C (R\lambda)^2\|z\|^2 .
$$
It applies to self-adjoint vacuum vectors, their multiples by $i$ and their norm limits. Uniqueness of the vacuum on the sector allows a fixed $c>0$ such that at least half the squared norm is above $c/R$. Therefore $\|b_d z\|^2\ge c'(d/R)\|z\|^2$. For $0\le q\le1$,
$$
          \left(\sum_{j<n}q^j\right)^{-1}
             =1-q+\frac{q^n}{\sum_{j<n}q^j}
             \le 1-q+1/n .
$$
It follows that $\langle z,J_n^{-1}z\rangle\le C'\|b_d z\|^2$ for $n=\lceil R/d\rceil$. This proves (4) from (7), with uniform constants at every prescribed radius. Alternatively, requiring (E) for all finite $n$ with one bound preserves the exact constant by taking $n\to\infty$ in (7).

## Equivalence of the integrated prediction estimate

Use the same real orthogonal complement $L$ as in (6). Put $J=\int_0^R T(t)\,dt$, a bounded positive injection. In energy variables its inverse has multiplier
$$
             \frac{E}{1-e^{-RE}}\quad (E>0),\qquad \frac1R\quad(E=0).
$$
The inverse square root has domain $\operatorname{Dom}H^{1/2}$. The orthogonal complement of the closure of $J^{1/2}\mathcal P_{R,d}$ consists exactly of $J^{-1/2}z$ for $z\in L\cap\operatorname{Dom}H^{1/2}$. Indeed a vector $v$ is in that complement precisely when $J^{1/2}v\in L$. Take the real dual of the distance in (EP) and then the supremum over $F$ of unit reflection norm. With $U_s=T(s)-T(2s)$, the result is
$$
           \|U_s z\|^2\le C_R d\|J^{-1/2}z\|^2
           \qquad (z\in L\cap\operatorname{Dom}H^{1/2}).          \tag{8}
$$
The supremum over finite lists suffices by density. This argument does not assume that the infimum is attained.

**From (AL) to (8).** For $d\le s$ and $E\ge0$,
$$
 e^{-2sE}(1-e^{-sE})^2
       \le (s/d)e^{-sE}(1-e^{-dE}).
$$
Use (AL) on $L$ by norm continuity, then $\|b_d z\|^2\le d\|H^{1/2}z\|^2$. This proves (8).

**From (8) to (AL).** If $d\ge R/20$, monotonicity suffices. Otherwise take $A=A^*\in\mathcal C_{R,d}$, $w=(A-\omega(A))\Omega$ and $\delta=\|b_d w\|^2$. Choose a real even smooth probability density $k$ supported in $[-1/16,1/16]$. Put $q=\widehat k(dH)w$. This is the centred column of an average of time translates of $A$. By the two inclusions and the support of $k$, the average belongs to $\mathcal C_{R,2d}$. In particular $iq$ belongs to the space $L$ at width $2d$. We have
$$
       \|H^{1/2}q\|^2\le C\delta/d,\qquad
       \|J^{-1/2}q\|^2\le C\delta/d .
$$
For the first inequality use $u|\widehat k(u)|^2\le C(1-e^{-u})$. For the second use $E/(1-e^{-RE})\le E+1/R$ and the centred local bound $\|w\|^2\le C(R/d)\delta$ proved above.

Apply (8) at width $2d$ and $s=1/\lambda$ for $1/R\le\lambda\le1/(2d)$. Both $e^{-sE}(1-e^{-sE})$ and $|\widehat k(dE)|$ are bounded below on $[\lambda,2\lambda]$. Thus with $\mu$ the energy measure of $w$,
$$
               \mu([\lambda,2\lambda])\le C(1+C_R)\delta
                                              \quad(\lambda\ge1/R).
$$
For $\lambda>1/(2d)$ this follows directly from $\delta$.

To include energies near zero, (8) at $s=R$ bounds the mass on $[c/R,1/R]$ by $C_c C_R\delta$ for every fixed $0<c<1$. The centred column $\widehat k(RH)w$ is localised in $O_{2R}$. Choose $c$ by the local spectral bound so at most half its norm squared lies below $c/R$. Its squared norm above $c/R$ is $O((1+C_R)\delta)$ by the preceding interval estimates and rapid decay. Removing the multiplier below $1/R$ gives $\mu((0,1/R])\le C(1+C_R)\delta$.

Finally $e^{-sE}(1-e^{-dE})\le (d/s)(sE)e^{-sE}$. The last factor has a summable sequence of suprema on the dyadic intervals starting at $1/R$, uniformly in $s\le R$ by a geometric sum below $1/s$ and exponential decay above it. This proves (AL) on $w$. Adding the self-adjoint parts proves the full assertion. The short time average in this proof is used only to verify equivalence. Formula (EP) involves no such average.

First take the ordered limits for the fixed reflected list correlations, then the Gram completions and the indicated scalar operations. At finite $R$ the integral in (EP) is a limit of ordinary Riemann sums by strong continuity. The infima in (EP) and (E) are after those limits. Neither formulation assumes an interchange of an infimum with the cutoff limit. A rule involving only the deletion of links near the sphere on one Euclidean face would be a further identification.

## A prediction estimate for differentiated averages

There is a class of targets for which the full rates in (EP) and (E) follow at every prescribed radius, including for arbitrary products in the two allowed regions. The construction uses the projections specified by the Euclidean Gram rule above. Its limitation concerns the input to the estimate.

Let $P_h$ be the orthogonal projection over the reals onto $\mathcal P_{R,h}$ and fix $a=R/16$. Let $D$ be the derivative at zero of the time isometries from the scalar transform used for (2), so $D=iH$. For any real measurable $w$ with $|w|\le1$ on $(0,a)$ put
$$
 B=\int_0^a w(h)P_h\,dh,\qquad B_d=\int_{\min(2d,a)}^a w(h)P_h\,dh .
$$
The projections decrease as $h$ increases. They are strongly measurable by monotonicity and polarisation. On $\operatorname{Dom}H$ define
$$
                       X(G)=D B G,\qquad Y_d(G)=D B_d G.
$$
Both columns exist. The same $Y_d(G)\in\mathcal P_{R,d}$ works at every heat separation. In fact for $J,J_n$ above we have
$$
 \begin{aligned}
 \|J^{1/2}(X(G)-Y_d(G))\|^2
           &\le C d\,(\|G\|_0+d\|HG\|_0)^2,\\
 \|J_n^{1/2}(X(G)-Y_d(G))\|^2
           &\le C\,(\|G\|_0+d\|HG\|_0)^2.                       \tag{9}
 \end{aligned}
$$
Thus (EP) holds with $X(W_s(F))$ in the target slot, and (E) holds with $X(V)$ in that slot, with the original right sides. In the fixed-column version the squared error for $X(F)$ is $O_{F,R}(d)$ for every fixed positive-time list. This target is centred because $D$ kills the vacuum.

**Proof.** First take an interval $I\subset(0,a)$ and write $B_I=\int_I P_h\,dh$. The two region inclusions give
$$
 P_{h+|u|}\le U(u) P_h U(-u)\le P_{h-|u|}
$$
for small $|u|$, with the identity as the upper bound when $h\le |u|$. Indeed the interior cone enlarges under translation by at most $|u|$ and the commutant inclusion follows by translating the larger cone in the opposite direction. The orthogonal complement of the cyclic sector is invariant. Integrating gives
$$
            \|U(u) B_I U(-u)-B_I\|\le |u| .                      \tag{10}
$$
In each order the unmatched end interval has length at most $|u|$ and the two end contributions have opposite signs. Difference quotients applied to $G\in\operatorname{Dom}H$ now show that $B_I G\in\operatorname{Dom}H$ and $[D,B_I]$ is bounded by one. For the domain assertion use Fatou on the squared difference quotients of the unitary group.

These commutators for disjoint intervals have orthogonal ranges. Here are the details, which permit arbitrary bounded weights without a variation cost. For $I=(l,b)$ write $P_{l+}=\lim_{h\downarrow l}P_h$ and $P_{b-}=\lim_{h\uparrow b}P_h$. If $v\in\operatorname{ran}P_{b-\epsilon}$ for every small $\epsilon>0$, then $B_Iv=|I|v$ and $P_h U(-u)v=U(-u)v$ for $h<b-|u|$. In the difference quotient for the conjugated $B_I$, the integrand can therefore differ only on an interval of length at most $|u|$. There its norm on $v$ is bounded by $\|(U(-u)-1)v\|$, since $P_h v=v$ for $h<b$. The limit is zero. The same proof with zero in place of one works for $v\perp\operatorname{ran}P_{l+}$. These statements include $l=0$, using the right limit there. The difference quotients in (10) converge strongly on the generator domain and then on the whole real Hilbert space by uniform boundedness. Their limit is self-adjoint. Hence $[D,B_I]$ is supported on $P_{l+}-P_{b-}$. This proves the orthogonality.

Consequently for a step weight on disjoint intervals the commutator norm is at most the supremum of the absolute weights. Approximation in $L^1$ by such weights preserving the supremum bound gives (10) for the weighted integral as well, by first integrating the bounded commutator along the group for step weights and then passing in operator norm. In particular $A=B-B_d$ satisfies
$$
       \|A\|\le 2d,\qquad
       \|H A G\|_0\le \|G\|_0+2d\|H G\|_0 .
$$
If $B_d\ne0$, its range lies in $\mathcal P_{R,2d}$. Its difference quotients under $U(u)$ belong to $\mathcal P_{R,d}$ for $|u|<d$. Taking their norm limit proves the predictor assertion.

Use $E^2J(E)\le E$ and $E^2J_n(E)\le E^2+E/d$ for $E\ge0$. The first error is at most $\|AG\|_0\|HAG\|_0$ and the second at most $\|HAG\|_0^2+d^{-1}\|AG\|_0\|HAG\|_0$. This proves (9). For $G=W_s(F)$ one has $\|G\|_0+d\|HG\|_0\le C\|F\|_0$. For $G=V$ the square of this sum is at most $C(d/s)\|b_dF\|_0^2$ by
$$
           (1+dE)^2(1-e^{-dE})e^{-sE}\le C d/s.
$$
The fixed-list assertion uses its spare heat margin. All projections and integrals are formed after the ordered limits of the divided correlations.

The operation $D B$ cannot just be removed from the target. For example, every $X(G)$ above lies in the closed real span of $\bigcup_{h>0}\mathcal P_{R,h}$. Indeed $B_dG\to BG$ in the generator graph norm since the commutator on the omitted interval is supported on $P_{0+}-P_{2d-}$ for $2d<a$. The latter projection tends strongly to zero. In particular (9) supplies no estimate on a component orthogonal to that whole real span. It makes no assertion of real density or of a bounded inverse for $D B$.

## What suffices for the sharp sphere

For the application to a central projection the uniformity of (EP) is unnecessary. In fact one can drop the scale $s$ altogether. For a fixed positive-time list put $F^\circ=F-K_0(1,F)1$. Use
$$
      \mathcal E_d(F)=\inf_{Y\in\mathcal P_{R,d}}
                    \int_0^R K_t(F^\circ-Y,F^\circ-Y)\,dt .
$$
The following weaker assertion is sufficient on its own.
$$
                  \mathcal E_d(F)\le C_{F,R}\,d(1+\log(R/d))
                \quad\text{for }d=2^{-j}R/16,\quad j\ge0.         \tag{P}
$$
It suffices to use each list in a total family and its multiple by $i$, since the prediction space is real. Different lists may have different constants. One can equally use $W_s(F)$ in place of $F^\circ$ at one fixed $s>0$ since $T(s)-T(2s)$ has dense range off the vacuum in the cyclic sector. These are sufficient estimates for this application, with no claim of equivalence to the uniform (AL).

To prove the implication, suppose $p$ is a central projection at the prescribed radius and put $z=i(p-\omega(p)1)\Omega$. For the same $k$ as above the vector $z_d=\widehat k(dH)z$ lies in $\mathcal P_{R,d}^{\perp_{\mathbb R}}$ by both inclusions, and $z_d\to z$ in norm. For every $Y\in\mathcal P_{R,d}$,
$$
 |(z_d,F^\circ)_{\mathbb R}|^2
 \le \|J^{-1/2}z_d\|^2\int_0^R K_t(F^\circ-Y,F^\circ-Y)\,dt .
$$
On the displayed dyadic sequence,
$$
              \sum_j d_j\|J^{-1/2}z_{d_j}\|^2\le C\|z\|^2 ,
$$
because $\sum_j d_j(E+1/R)|\widehat k(d_jE)|^2$ is uniformly bounded by geometric summation and rapid decrease. Hence along a subsequence $(1+j)d_j\|J^{-1/2}z_{d_j}\|^2\to0$ by divergence of the harmonic series. Taking the infimum and applying (P) gives $(z,F^\circ)_{\mathbb R}=0$. The same conclusion for $iF$ gives $z=0$ by density and centring. Vacuum separation gives $p=\omega(p)1$.

The estimates follow in the other direction from the full (AL) with $O_{F,R}(d)$ and no logarithm. Indeed for any centred $z\in L$ the interval and infrared bounds in the proof of (8) give $\|T(a)z\|^2\le C_{a,R}\|b_dz\|^2$ for every fixed $a>0$, by exponential summation. Every fixed list with a positive margin has $F^\circ=T(a)G$ for some such $a$ and fixed $G$. Apply real duality for $J$ to centred $z\in L\cap\operatorname{Dom}H^{1/2}$, using $\|b_d z\|^2\le d\|J^{-1/2}z\|^2$. Centring the dual column costs nothing because $F^\circ$ is orthogonal to the vacuum. This proves the claimed $O_{F,R}(d)$ bound.
