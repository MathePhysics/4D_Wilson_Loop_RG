# A crossing test in the Wilson double-cone net

This note combines the [time-face cut](ADJOINT_TIME_FACE.md), the [vacuum estimate](WILSON_VACUUM_TIME_ZERO.md) and the [realisation by small squares](WILSON_ADJOINT_PATH.md). The target is in a specified **ergodic Wilson vacuum**. We use the defining and adjoint characters of $SU(q)$, $q\ge2$, and the original choice $\Lambda_*>2$.

For a proper radius $R>0$ let $M_R$ be the algebra assigned to the double cone with spatial base the open ball of radius $R$ about $c$. Write
$$
         \mathcal B_R=M_R\vee M_R',\qquad
         K(N)=\overline{\{A\Omega\mid A=A^*\in N\}}^{\,\mathbb R}.
$$
Taking a strong limit of positive Euclidean time columns in itself would not put a vector in $K(\mathcal B_R)$. We prove the required real-space statement using a bound uniform as the remaining time margin goes to zero.

**Theorem 1.** At every specified $R$ there are arbitrarily small native spatial adjoint squares $C$ crossing the sphere twice, with the position of the centre chosen by translation, and averaged time-zero columns $v_\delta$ for which
$$
       v_\delta\in K(\mathcal B_R),\qquad
       e^{-tH}v_\delta\longrightarrow c_C [\tau_t C]
                                 \quad(t>0,\ \delta\downarrow0).
                                                                    \tag{1}
$$
The coefficient $c_C$ is real and nonzero. The same vectors belong to $K(M(O))$ for any fixed larger double cone containing the assigned square with a strict margin, at sufficiently small $\delta$. For the small-square excitation test the vectors are nonconstant at small $\delta$. In particular any bounded self-adjoint $p\in Z(M_R)$ satisfies
$$
                      \operatorname{Im}\langle p\Omega,v_\delta\rangle=0.
                                                                    \tag{2}
$$
In (2) the approximating self-adjoint operators can be taken in joins of the interior and spacelike exterior algebras with positive margins, which may depend on the approximation.

## Geometry with the prescribed radius

Fix the integers $m,n,L_n$ used for the [uniform coefficient estimate](ADJOINT_TIME_FACE.md#L38) with $m$ also much larger than the terminal square side $h_*$. All new paths in one opening have length and extent at most $C_n a_r$ with $C_n$ now fixed. Use a small square of side $2a$ with its two normal sides along $x$, at $y=0,2a$ in the plane $z=0$. Take the plane $x=x_0$ through both straight sides at an interior native grid point in the middle third. Set
$$
                    c=(x_0-\sqrt{R^2-a^2},a,0).
$$
Choose $a$ small enough relative to $R$ that the positive-$x$ branch of the sphere in a neighbourhood of the square has slope smaller than $m/(1000 C_n)$. Take the ranges of all path variations correspondingly small. The negative branch of the sphere is far from the square. We can use any translate of this configuration by covariance.

Use the same height and pins as in the time-face proof but prescribe the two pin locations to be
$$
                   (x_0,a\pm\sqrt{a^2-z_0^2},z_0).
$$
Leave the projected true corners unchanged. On each incident normal segment interpolate the small change in $y$ from zero at the corner to this value of the displacement at the pin by the normalised primitive of the first mask of [the construction](AVERAGED_WILSON_PATHS.md#L51). This is a deterministic addition conditional on $z_0$. It has slope $O(|z_0|^2/a^2)$ and is constant sufficiently close to a fixed grid seam. The transverse random series on each piece is unchanged. The flattening estimates persist because the masking used at a finer level also kills the initial mask there. The conditional density calculation uses affine dependence on the independent variables after fixing the height, and the unchanged $z$ coordinate at the pins supplies the endpoint probability bound. The old projected corners still join adjacent graphs with the required small slopes. Thus the same [time-zero bound](AVERAGED_WILSON_PATHS.md#contractible-rectangles) and the [native polygon approximation](WILSON_VACUUM_TIME_ZERO.md#native-approximations-to-the-random-paths) apply. At a fixed finite grid a tie in the new $y$ coordinate at a pin has probability zero by the continuous height law.

For each height bin choose the transverse origin of the opening by rounding the pin of the **bin midpoint** to the joining grid. The difference from the actual pin is $O(a_r)$ because the derivative of its $y$ position in the height variable is bounded. This is absorbed in the same $6n a_r$ adjustment of the normal approach. Use both possible directions of traversal by reversal. The common diagonal shifts and the offset averages are unchanged. Throughout the opening the sphere's longitudinal coordinate deviates from $x_0$ by at most $m a_r/100$ at late $r$. The two new graph portions therefore stay on their own sides with distance at least $m a_r/4$ from the sphere, allowing the fixed rounding margins. Beyond the adjusted parts the two original arms meet the sphere only at their pins, by the Lipschitz bounds on the graphs and on the sphere. Away from those portions the retained pieces have the same positive clearance, decreasing the factor $1/4$ if necessary.

## Changing the end squares

Use fundamental end loops and attach the path at the midpoint of a straight side of the tile. For definiteness use the midpoint of a side in the $z$ direction, changing the normal approach to aim at that point. The approach is perpendicular to the tile plane. Split the side there for subdivision and use the same endpoint series on each part. For the displaced shapes translate this split point with the tile. The two outgoing rays on the side are opposite and the third is perpendicular. For approximations by native staircases keep short straight portions about the basepoint along that side. The small variations and $m\gg h_*$ allow the assigned **doubled** balls of these end loops still to lie on their own sides.

With $T^a$ the fundamental generators, use $F(U)^a=-\operatorname{Tr}(T^a U)/c_{\rm fund}$, with $\operatorname{Tr}((T^a)^*T^b)=c_{\rm fund}\delta_{ab}$. Use complex linear contractions and the conjugate choices on adjoint copies. This vector transforms by the adjoint action. Its value at identity is zero and its first derivative is the identity on the Lie algebra. Thus changing the base of the circuit and the representation does not change the bare infinitesimal flux. In the comparison of the deterministic edges to the bare ones, the derivative correction has the same bounded convolution form, now for the fundamental representation. Use the [proof by summing shared edge differences](ADJOINT_OPENING.md#L138) with this representation. In particular the weighted sum has the same lower bound after enlarging the fixed $m,n$ for the new constants. The deterministic contribution of a single remainder still vanishes unless it touches both tiles. The invariant dimension at a terminal star is one. The estimates and the change of periods for its end map still apply.

For the geometry of the same-bin second moment, a split side gives two opposite rays instead of two perpendicular ones. Under displacement the two different samples have a common transverse coordinate also for opposite rays. A reflection in a small cube can put successive vertices on a straight continuation. The new contacts are separated by a fixed multiple of the cube width, and all three rays outside that cube have the same packing as before. Thus the calculation in [the time-face note](ADJOINT_TIME_FACE.md) applies to the modified readings. Denote the original real graph average by $Y_K$ and the real part of the new joint reading by $Z_{r,K}$. The latter is gauge invariant on each side before summing the products, supported at positive clearance and still on one time face.

## A reflected second-norm comparison

Use the large working cube of side $2b$ of the [vacuum argument](WILSON_VACUUM_TIME_ZERO.md#L46). Keep one working reference position. We need the two time rows in the reflection symmetric about their intervening cut. They can be inside $2b$ itself or inside the fixed shorter period $2b/L$ used [in the two-gap bound](WILSON_VACUUM_TIME_ZERO.md#L69). In the latter case choose both positions on the grid of the fixed straight stop. Scalar factors and the actual reciprocals in (3) of the time-face note are those of the reference working cube, transported with each copy.

Let $Q^{\rm sh}_K$ denote the reflected root on this fixed box. For a one-row function put $\mathfrak q_K(U)=Q^{\rm sh}_K(|U|^2)^{1/2}$. The ordinary reflected root has the triangle inequality. Cauchy–Schwarz in the joint probability of the sixteen copies gives
$$
                  Q^{\rm sh}_K(\bar U V)
                                  \le\mathfrak q_K(U)\mathfrak q_K(V).
$$
This also gives the triangle inequality for $\mathfrak q_K$. We claim
$$
           \lim_{r\to\infty}\limsup_K
                           \mathfrak q_K(Y_K-Z_{r,K})=0 .        \tag{3}
$$

Here are the details of the comparison on the shorter period. First fix disjoint original samples $f,g$ as in [the disjoint-pair comparison](ADJOINT_TIME_FACE.md#L64). Their reflected copies are in separate cells. Use the estimate for the product of the two sample differences in the reflected root. On expansion, the same two original samples occur in each cell, with the replacement parameters integrated separately in each copy. The whole-bin derivative computation now operates on a fixed finite number of openings. The signs and contractions are transported by reflection and the numerical coefficients for the modified alternatives are averaged before multiplying across distinct openings. This gives the cancellation of the common original term in the sixteen-copy expansion.

For precision, split the later derivatives at grid $\lfloor r/2\rfloor$. In finer levels the log-factor errors and the errors on their variations between the reference and the smaller period are bounded by $C_n e^{-c M_{\rm block}^{\,\lfloor r/2\rfloor}}$ after a decrease of $c$, by [the period comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) on a parameter disk. This includes the divergent number of finer levels. Their geometric counts are dominated by the exponential of the relevant shorter period. At a star the coefficient extension to the smaller period uses the ordered product identity in [the protected-interval estimate](ADJOINT_TIME_FACE.md#L92). It is legitimate to compare the stated trial tensors and scalar divisions with those intrinsic to that period **before** applying cancellation. The changes on the modified portions at levels through $a_r$ are exponentially small in the period measured in $a_r$ units. The initial perturbation and its derivatives are on fixed enlarged balls at the joining grid, so the errors there acquire only polynomial factors in $X$ from the reciprocals. In the coarser half of the later history the log derivatives themselves have geometric tails $C_n q^{\lfloor r/2\rfloor-1}$ even without the extra inverse-strength gain. This proves that replacing a derivative by its value on the shorter quotient creates $o(1)$ **after** multiplication by the actual reciprocal. The unvaried coarser numerical factors are common to the original and the changed terms and have bounded period ratios at a fixed final separation. Thus the disjoint-pair cancellation holds for the reflected root in the iterated limit.

For the majorant take the root before integration of the two path parameters. In each of the reflected cells the two original parameters are therefore identical up to reflection. All through, corner and pin subdivisions repeat in the same cells. The [bound away from nearby height bins](ADJOINT_TIME_FACE.md#L76) applies to these roots. For example the power of $X$ lost in a protected interval is at most the number of marks in the repeated comparison box. After shortening this is a fixed number, and $q^{r-l-c}$ absorbs it for $l\le r/2+C$. The comparison of periods just described is inside the reserves of that bound. The result is an integrable function of $f,g$.

For the one-bin estimate use
$$
      \mathfrak q_K\left(\int Z(\omega)\,d\nu(\omega)\right)^2
        \leq\iint Q^{\rm sh}_K(\overline{Z(\omega)}Z(\omega'))
                                      \,d\nu(\omega)\,d\nu(\omega')
$$
for a probability measure. First take the triangle inequality for the finite patterns, so (as in the time-face calculation) both copies in this bound have the same discrete pattern. For fixed continuous parameters their full array is the one obtained by reflecting the same pair. The vertex and through estimates in [the one-bin proof](ADJOINT_TIME_FACE.md#L119) start on precisely such an array. Their constants absorb the fixed change of period and give $\exp(o(r))$ for the conditional mean in $\mathfrak q_K$. Apply the displayed Cauchy inequality between bin means to sum over the nearby bin products. Their probability $O(a_{\lfloor r/2\rfloor})$ absorbs the two costs. On the rest integrate the fixed-sample cancellation by the upper-limit dominated convergence argument. This proves (3).

## Real-space approximation at fixed clearance

For fixed late $r$, first approximate the continuous side paths by native coordinate polygons on an increasingly fine grid, with the height pins, vertices and contact data rounded coherently. Keep the first and last few sampling intervals straight at each true turn or contact. Near a contact a common shift of the rounded vertex is used for the two halves of the end loop and for the terminal path. With the sampling convention of [the native polygon argument](WILSON_VACUUM_TIME_ZERO.md#L32) the two adjacent right angles and the collinear split of the end side have the marked packing estimates with uniform constants. For a segment with a free displaced endpoint use a first and last interval between one half and twice the ordinary sampling length, suppressing jumps right at the end. The bounded slope makes this possible with the same $O(1)$ transverse errors in sampling units. At a fixed $r$ all the other nonincident separations are positive uniformly in the family. The end circuits have chord ratio at most $\Lambda_*$, choosing the slopes and the staircase spacing as in that argument. The long rectilinear **open** portions only need the packing conditions, not the chord restriction on an entire closed circuit passing along the path twice.

Use the actual invariant end tensors with the divisions through $a_r$ on each side. The scalar $D^0_{N,r}/D^0_{N,0}$ uses just the remaining $r$ steps and is bounded at fixed $r$. Keep it and the reciprocals of (2) as coefficients of the original sample when making the polygonal approximation. At each fixed polygonal resolution there are finitely many contour, subdivision and end records. The integrated coefficients on those records are bounded at fixed $r$ by the uniform estimates on these factors and the fixed placement weights. Use a common subsequence for these numbers. Any additional finitely many coarser divisions needed to align a fixed polygon are treated as in the [path construction](WILSON_ADJOINT_PATH.md#the-real-time-limit).

For each such polygonal approximation the [adjoint path result](WILSON_ADJOINT_PATH.md#L26) gives the common-time real vectors in
$$
             K\big(M_{R-\eta_r}\vee M_{R+\eta_r}'\big)
$$
for sufficiently narrow real time tests, with $\eta_r>0$ fixed before refining the polygons. Indeed the two sweeps are a positive distance inside and outside the sphere, the doubled end-square assignments have the requisite margins, and each of the finitely many small cones along the outer sweep is spacelike to $O_{R+\eta_r}$. Use the **joint** product version of that result, followed by the self-adjoint real part. It is not necessary to multiply two limiting unbounded operators on an unspecified domain.

The transfer estimates needed to pass to the path average are uniform at fixed $r$. For a fixed positive compatible time gap the comparison uses a finer fixed stop resolving the two times and the openings. Restart a fixed number of grids earlier. Almost surely the approximants and the original readings have the same rounded positions there for sufficiently fine polygonal resolution. At a displaced end use its continuous offset and the one-third endpoint rule. At a true pin use the specified common tie choice. At a fixed internal grid position use the bounded-density argument on a smaller interval around it. The exceptional positions for the rule of subdivision are finite at each resolution and have probability zero for the continuous displacements. Thus the mixed reflected difference cancels after the same restart. The bounded scalar coefficients at fixed $r$ are carried together before this comparison. There is no claim that the microscopic unnormalised trace alone gives a convergent vector.

For all short times $t$ the log bound $C_r t^{-4}(1+|\log t|)$ follows by the absolute stopped integral at mesh comparable to a small multiple of $t$, using the estimate of [the vacuum note](WILSON_VACUUM_TIME_ZERO.md#L93). At fixed $r$ the number of additional end contractions is bounded and their costs through the intervening grids are at most exponential in the number of those grids. The total slot count is $O_r(1/t)$. The straight and three-leg corrections have the required incidence bounds independently of the finer polygonal resolution. This gives the same summable block majorant under a real Gevrey smear. Hence the limiting averaged vectors with positive heat, written $v_r(t)$, give smeared vectors in the closed real space above.

Finally apply the [two-gap calculation](WILSON_VACUUM_TIME_ZERO.md#L69) to the **difference** of the two averaged readings. For compatible $0<t<b/12$, use the reflected root of the two-time product at positions $t_0-t,t_0+t$, and Cauchy on its two rows. Reducing the two time gaps in each of the two squared one-row tests by positivity of the transfer bounds it by the shortened root used in (3), with a common fixed trace cost. The passage from the polygonal approximations to these microscopic comparisons uses just the preceding fixed-time convergence, first on each approximation and only then on the continuous averages. Together with the [ground-space estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1584) this yields
$$
        \|v_r(t)-T(t)v_\delta\|^2
                  \le C_b\limsup_K\mathfrak q_K(Z_{r,K}-Y_K)^2 .
                                                                    \tag{4}
$$
The constant is independent of the shrinking time and of $r$. This is the reason for proving (3) with both copies on one time face. Inner products at different positive times are obtained by taking their mean time, so boundedness in (4) gives a norm limit $v_r$ at zero. Approximating zero with real Gevrey smears inside the still fixed margin gives
$$
           v_r\in K(M_{R-\eta_r}\vee M_{R+\eta_r}'),\qquad
                        \|v_r-v_\delta\|\to0 .
$$
The first relation uses the block convergence just proved and the second follows from (3)–(4). This proves (1). Self-adjoint elements of the approximating joins commute with $p$, so their vacuum pairings with $p\Omega$ are real. Take the real-space limit for (2). $\square$

## What is controlled

The comparison concerns the time-zero column. It does not include a derivative in time. In particular (2) cannot be differentiated using the present estimate because $\eta_r$ shrinks with $r$. The imaginary pairing in (2) alone does not force $p\Omega$ to be constant. A proof using the energy argument at [the specified radius](FACTORIALITY_4D.md#L1113) would have to address this remaining loss.
