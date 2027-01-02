# The side likelihood after aligning the time ends

Here we combine the [spatial bridge](../06-Spatial-reconstruction/YM4_Spatial_Bridge.md), the [interacting moment and reverse estimates](../04-Wilson-RG/YM4_Packet_All_Depths.md) and the [Core row response](../05-Core/YM4_Core_Row_Response.md). The bound concerns derivatives of the actual conditional observation densities. In particular the two conditional laws in the estimate below are integrated laws; their unknown boundary weights have not been discarded.

Use the unselected original periodic law, and take $\mathcal R$ to be all the raw microscopic links of $|t|\le 2w$, $S$ the quotient sides in this band. We can include the fixed bounded positive selectors away from the observations and variations, as in the packet calculation. Fix $i\to\infty$ in the range of the spatial bridge, with $w=o(a_i)$, including the order in which one first takes the microscopic cutoff at fixed $i$. Let $V=V_i$ be the actual reached field of the straight construction, $X=X_i$, $a=a_i$. Use the fixed exponent in the bridge sufficiently small compared with the exponents chosen below. Put
$$
               b=L^n\asymp i^\rho,\qquad a'=ba ,
$$
where $\rho>0$ is sufficiently small. We describe a further observation $Y$ of this field in the adjoint group in the interval cut at zero. Its interior coordinates, away from the two end intervals, are the plain Core averages of order $n$ on $\pi V$ with independent chord errors of size $i^{-10}$. It uses auxiliary rotations **only on the ends**, chosen by disintegration. The frame choices do not affect interior packets. Write $\xi$ for the independent seeds of the side reconstruction. Denote the conditional densities of $Y$ given $(\mathcal R,\xi)$ and $(S,\xi)$ by $p_{\mathcal R}$ and $p_S$ respectively. For a unit left direction on any output link incident to or within a fixed number of layers of either end,
$$
     \left\| X^{-1/2}\partial_e\log(p_{\mathcal R}/p_S)(Y)
                                               \right\|_{L^2}
                                           \le C i^{-\epsilon}     \tag{1}
$$
for some $\epsilon>0$. In the finite-direction estimates one can work first in the unselected law. The estimate is for the auxiliary observation specified below. Rotating the output by a random transformation depending on the initial data generally changes its conditional score.

A direct consequence **on the whole sphere**, writing $\Sigma$ for the prescribed sphere, is
$$
 \mathbb E\left|
       \sum_{e\in A} u_e\cdot X^{-1/2}\nabla_e\log(p_{\mathcal R}/p_S)(Y)
               \right|\le C C_* i^{-\epsilon},
 \quad A=\{e:\operatorname{dist}(e,\Sigma)\le C a'\},\qquad
                   \sup_e\|u_e\|_{L^2}\le C_* (a')^2.             \tag{2}
$$
Here the distance is in space and time and the directions can depend on all the observations. Use Cauchy–Schwarz at each link and $|A|\le C (a')^{-2}$. One can equally use any list with $\sum_e\|u_e\|_{L^2}\le C_*$ in the end layers. This count uses the scale of a boundary variation of a fixed output in (3) of the Core row response. It is an estimate in the displayed normalisation, with a factor $X^{-1/2}$ on the scores.

## The observation

All subsequent site and link calculations use the adjoint image of $G$ with the Lie metric carried from the original Wilson trace. On small charts the projection from $G$ is a local isometry. Analytic averages and group derivatives in the argument are used only on these charts, including the true weak-field event in the original group. Define $Z=Z_i(S_0,\xi)$ by [the bridge](../06-Spatial-reconstruction/YM4_Spatial_Bridge.md), using only the two spatial components $S_0$ of $S$ at zero time. Let $R_0$ denote the spatial row of $\pi V$. In the bridge let $h$ carry $Z$ into the frames of $R_0$. Here take a **new draw** of $h$ from its true conditional law given $\mathcal R,\xi,R_0$, using independent randomness. Consequently:
* The joint law of $R_0,Z,h$ is exactly the one used in the spatial error estimates.
* Given $\mathcal R,\xi,R_0$, the new $h$ is independent of all other coordinates of $V$. In particular it contributes no derivative to a change supported off that row.

These statements also hold in the selected version by using the corresponding conditional kernel for this draw. All spaces are finite products of standard Borel spaces at a given cutoff. No lift of an entire observed side from the quotient is needed.

Change gauges on $V$ at the two copies of the zero row by $h^{-1}$ in the adjoint image. Thus the spatial input in the shifted frames is $R'=R_0^{h^{-1}}$ and is aligned to $Z$. Keep all interior sites unchanged. On this input take the interval observation of [the Core row calculation](../05-Core/YM4_Core_Row_Response.md#the-extension-and-the-stationary-lift). At the endpoints make one further gauge rotation, determined only by $R',Z$. We spell out the convention to keep it consistent over the whole sphere.

Use the static spatial iterates of the Core rule for the two rows $R',Z$. For each final site $y$ take the average over fine sites $x$ of its centred spatial block and over coordinate orders of
$$
                G_{R'}(y,x)G_Z(y,x)^{-1},
$$
where each $G$ is the product along nested connectors from $y$ down to $x$, at each step using the corresponding spatial iterate for those links. Use the orthogonal nearest group element in a fixed tube of this matrix mean and identity otherwise. Act at $y$ by the **inverse** of that element. In any common small frames, writing $r',z$ for the scaled row logs, the logarithm of this rotation multiplied by $\sqrt X$ equals
$$
                     -C_b^x(r'-z)+O(b^C X^{1/2}\lambda^2)          \tag{3}
$$
when all links in the frames are within $\lambda$ of identity, with $b^C\lambda$ small. For justification the infinitesimal first connector at the finest step uses the ordinary fine form. Averaging over all sites, the coarser connectors involve full spatial derivative maps at their own levels. More explicitly, if $P_l^x$ is the full spatial derivative from the fine grid through $l$ steps, the sum is
$$
       \sum_{l=0}^{n-1} A_{b/L^{l+1}}\,
                               c_L(P_l^x(r'-z)),
$$
with restriction of the notation to each relevant grid. This equals $C_b^x(r'-z)$ by $P_l^x=T_{L^l}+D^0 C_{L^l}^x$ and $c_L D^0\phi=\phi|_L-A_L\phi$, telescoping the block means. The link product and projection Taylor errors cost a fixed polynomial in $b$ by iteration at a fixed ratio. Under simultaneous changes of frames the relative connector product is conjugated only at $y$. Thus (3) describes a single well-defined rotation at each site, without choosing a global small gauge on the torus.

Call the resulting averages $Y^0$. For each positive observed link take $Y_e=Y_e^0 N_e$, with independent centred noises $N_e$ having density proportional to $\exp(-i^{20}\|1-N_e\|^2/2)$ in a faithful quotient metric. Here $i$ is the grid index. This is an auxiliary smoothing of the observation and leaves the Wilson input measure unchanged. It ensures positive smooth conditional densities and a polynomial bound on each log derivative, uniformly also when conditioning on further fine variables. The construction of the interval averages here does not assert that $Y$ has a bulk IV or labelled Core density.

## Local frames and the row error

Fix a reported link $e$ near the lower end. Use a patch of radius $b i^\rho$ in input sites with spare fixed margins. Choose a tree in the spatial row of $Z$ on this patch, restricting its frames to the coarse roots and using $Y$ to continue the frames along the shorter temporal columns. The tree can have the root of the local spatial chart at any fixed site there. Write $y$ for scaled clipped logarithms of $Y$ in these frames. All the frames at measured sites are determined by $Z,Y$. On the fine field continue the frames through the blocks using fine paths. For the zero row keep the frames chosen from $Z$. The fine frame at a measured output vertex must agree with its measured frame. At interior fine sites one can use fine paths from a nearest measured vertex. For changes of fine variables the frames are first evaluated and held fixed when defining the output velocity. Their derivatives in the actual divergence will be counted.

Except with probability smaller than every inverse power of $i$, all true and reconstructed links of the patch in the common frames are within
$$
                       \lambda= i^{c_0} b^C/\sqrt X
$$
of identity for a small fixed $c_0>0$ and a fixed polynomial power. Take the bridge exponent $\delta$ small compared with $c_0$, and $c_0,\rho$ sufficiently small for all estimates below. Indeed at the true sites first take fine tree frames by plaquette fillings. In these frames the aligned $Z$ links on the row differ from the true ones by at most $i^{c_0}/\sqrt X$ with the claimed probability after the polynomial union by (1) of the bridge at arbitrarily high fixed moments. The change to the indicated $Z$ frames on the row therefore costs a polynomial path factor. The same comparison extends to the upper frames using the true averages, the endpoint corrections and the chord tails. In the original group a local small lift exists by the original plaquette bound, followed by the small changes of frames. One can lift $h$ separately at its sites, use the original fine tree frames and apply the small representative of the frame adjustment in the successful patch. Differentials in the original log-density comparison use the original small chart; their tangent representatives in the quotient are independent of the central choices.

The error in replacing the scaled row part of the current by one on $Z$ satisfies
$$
             \|(j_v,r'-z)\|_2\le C i^{-\epsilon_1}.                \tag{4}
$$
This holds for the finite basis of tangent directions at $e$, hence also for a measured unit combination. In fact on the successful region the linear difference is the aligned Lie error of the spatial bridge, transported by the $Z$ tree, with terms of order $C\sqrt X\lambda^2$ per link. Return the transports to the true tree of the original input at the cost of this same type of error times the polynomial lengths and sums. A common unobserved root rotation leaves the Euclidean norm unchanged. Use (5) of [the Core row response](../05-Core/YM4_Core_Row_Response.md#the-boundary-current-including-its-frame-term), which gives first norm $C b$ and second norm $C b^{-1/2}$ for $j_v$. The [spatial sum bound](../04-Wilson-RG/YM4_RG_Local_Sums.md) applied in this polynomial patch gives a bound
$$
           C b^{3/40} b^{-1/2} B_i^{1/10}
                       + C b^C i^{2c_0}P_i/\sqrt X
$$
with the logarithmic factor $P_i$ and $B_i=i^\delta$. Use separation $b^{1/20}$ and local side $b^{1/1000}$ as in the proof following (8) of [the spatial estimate](../06-Spatial-reconstruction/YM4_Spatial_Proxy.md#spatial-smeared-currents), allowing for the patch side $O(b^2)$. The centred matrix errors in the quotient can be read by the differential of the inverse near identity, smoothly clipped elsewhere. They transform by the adjoint action. The resampling of $h$ preserves exactly the joint law needed for this estimate. Increase moments before taking the polynomial sums and choose $\delta\ll\rho$ to obtain (4).


## Avoiding the measured time interval in the lift

Use the stationary lift $u_v$ of (2)–(5) of [the Core row response](../05-Core/YM4_Core_Row_Response.md) on $V$ in input units with spatial trace zero. At this stage it is the comparison variation of the *Wilson curl square*. The true reached score will be included separately. Use the $v$ in the measured frame corresponding to the desired fixed left velocity in the original output frame. All estimates here are uniform over a basis and all their unit combinations. Write $M=\lfloor b^{1/3}\rfloor$.

Modify the variation by an input gradient putting it in temporal gauge from each end through $6M$ layers. The scalar primitive vanishes at the two ends and can be set to zero elsewhere after these layers. It vanishes on all coarse sites since $6M<b$, so (1) of the Core row response shows that the resulting output velocity is unchanged. The spatial velocity at $t$ layers from an end is bounded by $C t b^{-2}$ times the spatial exponential from (3) there, by summing the mixed curls. Cut this adjusted variation to zero through time $2M$ at the ends, retaining its original values beyond $4M$, with first differences $O(1/M)$. The lost array has only spatial components in the two thin strips and its end traces vanish. It has **zero** flat output velocity. In fact the first retained spatial bonds are beyond the strips even with the averaging stencils. On a temporal output bond incident to an end, the relative average sees no temporal component of the lost array and the end site factor of its odd extension is zero by reflection. The other site factor uses no link of the lost array. Hence the taper costs no linear change of the requested output.

Finally truncate to the patch with a spare margin of fixed multiples of $b i^\rho$. Call the resulting cochain $u$. The change at the output from this last truncation is bounded by $i^C e^{-c i^\rho}$. Its curl differs from the original stationary curl in norm by at most $C\sqrt{M/b}+i^C e^{-c i^\rho}$. This follows by summing (3) there over $O(M)$ layers with $O(b^3)$ weighted spatial sites per layer and including the terms from the taper. The link array itself and its various first norms cost only a fixed power of $b$. On the ordinary time circle, the stationary lift's curl can have a jump across the cut. Its first lattice differences obey
$$
        \|\nabla d_4 u_v\|_2\le C (b^{-\alpha}+b^{-1/2})
$$
for any fixed sufficiently small positive $\alpha$ in [the Hölder bound in Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6955). Indeed within the interval the pointwise difference bound is $C b^{-2-\alpha}$ times the exponential, using the representative before its gradient adjustment. The join involves only $O(b^3)$ weighted sites with the bound $C b^{-2}$. The remote end can be present with the same estimates. Here the input curl has its usual periodic interpretation since the two spatial traces are zero.

Let $Q$ be the leading reached Hessian, and $\kappa$ its straight jet coefficient. Then
$$
          \|Q u-\kappa d_4^*d_4u_v\|_{-1}
              \le C(\sqrt{M/b}+b^{-\alpha}+b^{-1/2})
                                  +i^C e^{-c i^\rho}.              \tag{5}
$$
This norm is dual to the four-dimensional curl norm. For the taper part use $Q\le C d_4^*d_4$. For the change of dispersion use the order-three zero of the transverse symbol of $Q-\kappa d_4^*d_4$, with both symbols annihilating gradients. Its pairing with a second cochain $z'$ is bounded by $C\|\nabla d_4u_v\|_2\|d_4 z'\|_2$ by Fourier Cauchy–Schwarz. One can use these estimates on the cover after cutting the stationary representative off on the exponential tail. In doing so extend the two time portions about zero on the same cover, with equal zero spatial traces. The untruncated dual estimate is used locally only after this step.

In particular (5) implies the same decreasing bound in second norm for pairing this residual with the scaled array of **actual** reached link logs in the common local frames, up to $O(i^{-\epsilon_2})$. Here are the details of this use of (3) and (10) of [the packet estimate](../04-Wilson-RG/YM4_Packet_Suppression.md#the-response-away-from-the-observed-band). Subtract the ordinary gradient component on a larger box, cut off the remainder and extend it by zero. The dual functional on that extension has a representing plaquette array with norm bounded by $C$ times (5) by the box Hodge estimate. The difference from the original pairing is bounded by the discarded exponential tails times polynomial norms, since the residual annihilates gradients. The representing array can be chosen for each basis direction independently of the field. Pair with the actual rooted scaled plaquette logs. The bound on the second moment uses the real law on $V$, with the first-norm error suppressed by the small choice of $\rho$. The frame prescription here can depend on $Z,h,N$. First make the comparison with the ordinary fixed-path frames of $V$ in which that moment estimate is proved. The two sets of frames, up to one rotation at the root, differ by a polynomial in $b$ times $\lambda$ on the successful patch, since on both sets the links are small. Telescoping along paths proves this even for the field-dependent prescription. The plaquette and link Taylor errors therefore cost at most $C b^C i^{2c_0} P_i/\sqrt X$ in norm. A common root rotation costs only a fixed sum over colours, as does a unit combination of the input basis directions. On failure use bounded clips and the probability bounds above. This justifies the passage from the deterministic comparison to the true expectation.

## Identifying the integrated score

Write $\omega$ for a fixed unit left direction at the reported link. In the known frames the corresponding $v$ is its rotation at the starting point. Define
$$
        L_\omega(Y,Z)=
          \kappa\big[(\lambda_v,\ y-D^0 C_b^x z)+(j_v,z)\big],      \tag{6}
$$
where $\lambda_v$ is the terminal multiplier, $j_v$ the boundary current, and the formula uses the truncated patch pairings as in the Core row calculation. All coefficients in the local frames are determined by $Y,Z$. Here the letter $\lambda_v$ is distinct from the allowance $\lambda$ for the link chart. Use polynomially bounded clips outside the specified charts. We show
$$
      \|{-X^{-1/2}}\partial_\omega\log p_{\mathcal R}(Y)
                                - L_\omega(Y,Z)\|_2\le C i^{-\epsilon}.
                                                                    \tag{7}
$$

Use the corrected lift of the Core row calculation at the realised $V$ with $h$ fixed. Vary only links outside the two strips of width $2M$. The private face pivots for all affected outputs can be taken there. Indeed temporal midpoints are at distances at least $(b-1)/2$ and the spatial stencils start beyond the strips. No row appears among the pivots. Their derivative to the prescribed output slots is block diagonal, with each block $b^{-3}$ times an isometry at trivial data, in the common frames. By the polynomial chart bounds it is invertible throughout a slightly smaller regular neighbourhood, and the correction restoring the exact given velocity on $Y$ has size at most $C b^C \lambda$ on success. Both the right chord multipliers and the end rotations preserve the stated rank, with the latter fixed by the unvaried inputs. Multiply the corrected lift by $X^{-1/2}$ and a smooth local cutoff $\zeta$ supported on the regular stencils. One can take $\zeta$ independent of the final noises by checking the local charts in frames from $Y^0$ before adding those noises. Use ordinary small-plaquette conditions in the original representation and small row discrepancies in the quotient, at tolerance $i^{-1/16}$ on the elementary readings, with fixed smooth margins. All needed chart products are then within $b^C i^{-1/16}$ of the flat ones, and $\zeta=1$ except with probability smaller than every power. The correction for a direction expressed in the $Y$ frames can equivalently be defined with the physical velocity $\omega$ and the lift in the $Y^0$ frames. On success these choices differ by at most $b^C i^{-9}$ in the local comparisons, by the noise tail. This avoids using any noisy frame in the chart restrictions.

Apply Haar integration by parts in the moving links of $V$ against an arbitrary bounded smooth table $\Psi(\mathcal R,\xi,Y)$, first at fixed $\mathcal R,\xi,h,R_0$ and final noises. The left side is $\mathbb E[\zeta X^{-1/2}\partial_\omega\Psi]$. Its replacement by $\mathbb E[X^{-1/2}\partial_\omega\Psi]$ costs $O_q(i^{-q})\|\Psi\|_2$ at every fixed power. Indeed integrate the term with $1-\zeta$ in the independent final chord at the reported link, whose log derivatives cost $C i^{20}$, and use the exceptional probability. The cutoffs were chosen independent of these noises. This avoids a bound on the derivative of the table.

In the divergence on the right the ordinary derivative terms cost $C b^C/\sqrt X$ in second norm plus a negligible exceptional term, by the pivot formula, finite path counts and derivatives of smooth link maps. The true derivative of the conditional density on the varied links can first be replaced by the unselected reached score at superpolynomial cost by (2) of [the packet comparison](../04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid), with $\eta<\rho/4$, since their distance from the microscopic band is at least $M$ reached sites. Conditional disintegration of $h$ does not change this derivative. Use the true score expansion on the regular patch, including its lower order and compulsory terms as in that calculation. This leaves $(Qu,a_{\rm in})$ up to a negative power in second norm, where $a_{\rm in}$ is the incoming scaled log array. The error includes at most $C b^C i^{2c_0} P_i/\sqrt X$ from the nonlinear chart comparison, the corrected velocity and frame changes. On the complementary set exact chord scores and the supported derivatives have polynomial bounds. For the symbol comparison the unselected score is taken in the original local small lift as explained above.

By (5) and its second-norm consequence this pairing equals $\kappa(du_v,d a_{\rm in})_+$ to decreasing second-norm error. Identity (4) of the Core row calculation gives the two terms
$$
              \kappa\big[(\lambda_v,\ P_\partial a_{\rm in}
                                 -D^0 C_b^x r')+(j_v,r')\big].
$$
The actual $y$ satisfies $y=P_\partial a_{\rm in}-D^0 C_b^x(r'-z)$ to the same precision by (3), the chord tails and the ordinary Taylor estimate. This removes the unknown connector difference, with precisely the sign in (6). Finally apply (4) above to replace $r'$ by $z$ in the current. Thus the right side of the integration formula differs from $\mathbb E[\Psi L_\omega(Y,Z)]$ by at most $C i^{-\epsilon}\|\Psi\|_2$. All appearing powers of $b$ are fixed before $\rho,c_0$ are made sufficiently small; then take $\delta$ small compared to $\rho,c_0$. The score equation at the observed output and density of the smooth tables give (7).

The conditional score at $S,\xi$ is the projection of the score at $\mathcal R,\xi$ onto $S,\xi,Y$, by differentiating the positive chord mixture at the fixed finite cutoff. $L_\omega$ belongs to that projection space. Subtracting the projection in (7) proves (1), and hence (2). This uses the actual joint law and allows weights selected from the measurements; neither a local uniform bound at every configuration nor a product of errors over the sphere has been used.

The observation here includes the independent end-frame prescription and the chord smoothing. The conclusion bounds the normalised likelihood gradients in (1) and (2). To deduce a bound for a fixed packet one still has to control how those gradients enter its integrated expectation through the remaining time evolution. There is no use of a uniform inverse for that conditional density in this proof.
