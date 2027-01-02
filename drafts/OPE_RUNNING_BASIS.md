# Comparing the running bases and the short-distance two-point laws

The [leading coefficient formula](OPE_FIXED_WITNESS_LIMIT.md) uses the polynomial columns at scale $r_q=L^{-q}$. We give a comparison between consecutive bases, a regular variation statement for fixed physical polynomial labels and a consistency check on the normalisation of the Wilson coefficients. The two-point ratio in Section 2 uses just the pure fixed-window Gram limit. With the detecting contour family one can in addition remove an orthogonal ambiguity in the comparison of bases. All statements concern fixed finite weights.

## 1. Consecutive scales

Use the periodic infinite-volume state, the positive-time axis and P's simultaneous physical fields. Through a fixed bound $a$, take the nested basis consisting, at weight $w$, of the rows of exact weight $w$ from $Z_q^{[w]}$. Write $U_q$ for the invertible map from this finite coordinate space to the fixed physical labels. This is the nested choice in [the ultraviolet transfer](OPE_UV_PROJECTION.md#4-transfer-to-the-wilson-measure). A change from the whole column through $a$ to these rows tends to the identity in scaling coordinates. For $x>0$ put $D_x|_w=x^{-w}I$. Write $G_q(x)$ for the Gram matrix of the vectors of $U_q$ at time $r_q x$ and $G$ for the free matrix at time one. The joint point limit gives, uniformly on compact positive intervals,
$$
 G_q(x)\longrightarrow D_x G D_x\;,\qquad G>0\; .
 \tag{1}
$$
Set $S_q=U_{q-1}^{-1}U_q$. These matrices preserve the weight filtration. At the same physical position the exact identity is
$$
 G_q(x)=S_q^*G_{q-1}(x/L)S_q\; .
$$
At $x=1$ this bounds $S_q$ and its inverse. For any accumulation matrix $S$, equation (1) implies for every $x>0$ that
$$
 D_x G D_x=S^*D_{x/L}G D_{x/L}S\; .
 \tag{2}
$$
Apply (2) to a homogeneous vector of weight $w$. A nonzero component of its image below $w$ would make the right quadratic form times $x^{2w}$ unbounded as $x\to\infty$ by the least eigenvalue of $G$. A higher component is likewise impossible at zero. It follows that $S$ is block diagonal, and on the $w$th block $L^w S$ is an isometry in the metric $G_{ww}$. In particular the off-diagonal blocks of $S_q$ and of its inverse tend to zero. These conclusions use no common limiting orientation of the fields inside a weight.

### Fixing the orientation with the same Wilson measurements

Assume in addition the joint fixed-window limit with [the alternating differences of simple contours](OPE_UV_SINGLE_LOOPS.md#2-the-limit-for-a-varying-route-on-one-contour) and the representation and shape conditions there. Choose finitely many such witnesses in the opposite half, in scaling coordinates, with the vacuum included, whose pairings with the free single fields at $e_0$ form a square invertible matrix $B$. This follows from [density in each finite set of particle sectors](OPE_UV_SINGLE_LOOPS.md#3-density-with-a-bounded-number-of-varied-corners), since projection of a dense span onto a finite-dimensional subspace is onto. Use a common native refinement for the selected layouts.

At each $q$ take the rectangular measurement with these same physical witnesses at scale $r_q$ and the $U_q$ columns at $r_q e_0$, giving $B_q\to B$. Now replace the columns by $U_{q-1}$ without moving any insertion or changing its division. The matrix is $B_q S_q^{-1}$. In units of $r_{q-1}$ the positions and the contours have all been dilated by $1/L$. This is another fixed family with a bounded level offset. For a difference involving $k$ route changes the prefactor changes by $(q/(q-1))^{k/2}\to1$ when expressed in the other convention. The common reference division is the same number for the same physical contour. In the Maxwell limit each integrated linear circulation has dilation weight zero, including its contour measure. Its contractions and the internal pairs of the difference therefore introduce no other dilation factors. A point column of weight $w$ acquires $L^w$. Thus
$$
 B_q S_q^{-1}\longrightarrow B D_{1/L}\;,\qquad
 \boxed{\displaystyle S_q\longrightarrow D_L\; .}
 \tag{3}
$$
The measurement uses products of separated loops and one point. No control of the operator norm of an inverse at increasing weight is required. A common recorded level on the alternatives of each difference is necessary for this proof.

## 2. The sharp ratio for a fixed physical polynomial

Let $F$ be a fixed nonzero physical field with highest nonvanishing weight $a$. Put $z_q=U_q^{-1}F$ and write $z_q^{[a]}$ and $z_q^{[<a]}$ for its top and lower parts. Use the direct sum norm of the individual metrics $G_{ww}$. From the filtration and the accumulation-matrix result of Section 1,
$$
 \begin{aligned}
 \|z_q^{[a]}\|&=(L^a+o(1))\|z_{q-1}^{[a]}\|\;,\\
 \|z_q^{[<a]}\|&\leq(L^{a-1}+o(1))\|z_{q-1}^{[<a]}\|
                      +o(1)\|z_{q-1}^{[a]}\|\; .
 \end{aligned}
$$
Indeed $z_q=S_q^{-1}z_{q-1}$. The top term is nonzero, and the ratio of the lower norm to it tends to zero by a geometric recursion. For the constant alone the conclusion is immediate. This proof only uses (2), not the Wilson comparison (3).

Write $g_F(t)=\|[F((t/2)e_0)]\|^2$, so $t$ is the reflected separation. For $x$ in any compact positive interval (1) gives
$$
 g_F(2r_q x)=x^{-2a}\|z_q^{[a]}\|^2(1+o(1))\; .
$$
Use $1\leq x\leq L$ to cover all sufficiently small separations, and apply this relation at $x$ and $\lambda x$ with the same $q$. We obtain
$$
 \boxed{\displaystyle
 \lim_{t\downarrow0}\frac{g_F(\lambda t)}{g_F(t)}
                 =\lambda^{-2a}\qquad (\lambda>0)\; .}
 \tag{4}
$$
The convergence is locally uniform in $\lambda>0$. In particular $t^{2a}g_F(t)$ is slowly varying at zero. This strengthens the power bounds $t^{-2a+o(1)}$ from [the coefficient note](OPE_COEFFICIENTS.md#a-lower-bound-using-the-reflected-gram-matrix). It permits a nonconstant slowly varying multiplier. The argument gives no value for a logarithmic anomalous dimension. For a nonconstant field replacing it by its centred version gives the same ratio. The fixed-torus result follows as well if one uses the relative volume comparison after equation (10) in the coefficient note.

## 3. A spectral consequence for the physical fields

For $a>0$ use the positive spectral measure $\mu_F$ determined by the translated vectors of $F$. On any bounded energy interval multiply the spectral measure of $[F(be_0)]$ by $e^{2bE}$, where $b>0$. By heat translation these choices agree for every $b$. Thus the resulting locally finite measure satisfies
$$
 g_F(t)=\int_0^\infty e^{-tE}\,d\mu_F(E)\; .
$$
As $t\downarrow0$, the probability measure obtained by weighting with $e^{-tE}/g_F(t)$ and using the variable $y=tE$ tends weakly to
$$
 \frac{e^{-y}y^{2a-1}}{\Gamma(2a)}\,dy\; .
 \tag{5}
$$
Indeed its Laplace transform at $s\geq0$ tends to $(1+s)^{-2a}$ by (4). For a direct uniqueness and convergence argument push the probability measures to $[0,1]$ by $y\mapsto e^{-y}$. At nonnegative integer $s$ the transform values give all polynomial moments there. Polynomial density on the compact interval proves convergence to the pushforward of (5). The limit has no atom at zero, so mass does not escape to infinite $y$. This proves the assertion without an assumption of a spectral density for $H$.

In particular for each $\lambda>0$,
$$
 \frac{\mu_F([0,\lambda/t])}{g_F(t)}
       \longrightarrow \frac{\lambda^{2a}}{\Gamma(2a+1)}\; .
 \tag{6}
$$
Use the bounded test $e^y$ on $[0,\lambda]$ and zero elsewhere, whose discontinuity is a null point of the limiting measure. Thus every fixed relative interval of large energies has positive spectral mass eventually. At a fixed time $b>0$ this gives the full logarithmic tail limit
$$
 \lim_{\Lambda\to\infty}\frac{1}{\Lambda}
     \log\|\mathbf1_{\{H\geq\Lambda\}}[F(be_0)]\|^2=-2b\; .
 \tag{7}
$$
For the lower bound restrict to $[\Lambda,(1+\epsilon)\Lambda]$, apply (6) at $t=1/\Lambda$ and use $g_F(1/\Lambda)=\Lambda^{2a+o(1)}$ by the recursion of Section 2. For the upper bound pull the vector back to any smaller positive time. Let $\epsilon$ and that smaller time tend to zero.

**A fixed later spectator.** Suppose the fixed-order fusion and interval estimates of [the boundary calculation](OPE_EDGE_GRAM.md#2-the-identity-term-controls-the-full-input-norm) hold. For any fixed nonzero $\xi$ and $b>0$ write $v(s)=B_F(s,b)\xi$. Its earlier slot is $F$ at $s$ and the right margin of its interval is $b$. Then
$$
 \|v(s)\|^2=g_F(2s)\left(\|T(b)\xi\|^2+o(1)\right)\; .
 \tag{8}
$$
For this version at every real $s\downarrow0$ use the fixed physical labels in [the interval estimate](OPE_YM4.md#8-operator-interpretation-with-a-positive-time-margin) through weight three on the two reflected copies. The absolute error is $O(s^{4-2a-\epsilon})$ at fixed $b$. Replace the scalar by the vacuum matrix element as in (2) of the boundary calculation. Divide by $g_F(2s)$ and use Section 2. The constant in (8) is positive since $T(b)$ is injective. Since $v(s+h)=T(h)v(s)$, equations (4)–(7) apply to this family too, with $\|v(t/2)\|^2$ in place of $g_F(t)$. In this statement the later spectator may include Wilson intervals. This proves (7) for the **whole vector** with a single earliest field. It does not automatically replace the upper limit by a limit for its projection onto $\mathcal V$.

## 4. Compatibility of the two weight-four matrices

In the case of the 21 admissible area probes of [P, lines 3498–3518](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3498), the coefficient formula provides a check on both factors in the running normalisation. Use the same fixed orthonormal reference fields and the same real coordinates on symmetric tensors as in [the single-loop calculation](OPE_COEFFICIENTS.md#1-a-single-wilson-loop). Identify the Maxwell reading for $S$ with $\sum_{\alpha,I,J} S_{IJ}F_I^\alpha F_J^\alpha$. Use a common recorded-level convention in both calculations. Let $S$ be the invertible square matrix of the area columns $s(C)s(C)^t$, and $C_q$ the corresponding matrix of reference-divided weight-four coefficients, for one representation.

Write $T_q$ for the matrix denoted by $T_Q$ in equation (2) of the coefficient note, at $Q=q$. Let $R_{q,4}$ be the true weight-four coordinate block of $U_q$ in the same reference fields. Under the two proposed coefficient comparisons,
$$
 \begin{aligned}
 r_q^{-4} T_q^{-1} C_q&=-\frac{\kappa_\pi}{2} S+o(1)\;,\\
 \nu q\,R_{q,4}^{-1} C_q&=-\frac{\kappa_\pi}{2} S+o(1)\; .
 \end{aligned}
$$
The second line uses [the fixed-witness formula](OPE_FIXED_WITNESS_LIMIT.md#5-two-explicit-expansions) and the reference means tending to one. Taking the first matrix times the inverse of the second gives
$$
             \frac{T_q^{-1}R_{q,4}}{\nu q\, r_q^4}
                    \longrightarrow I\; .
 \tag{9}
$$
One must take the inverse **in the normalised coordinates**. An additive small error cannot simply be multiplied by a potentially ill-conditioned physical change of basis. In particular the power of $q$ in (9) is fixed by centring and rescaling the Wilson probe. A square-only measurement does not have the rank required for the full 21-dimensional assertion.
