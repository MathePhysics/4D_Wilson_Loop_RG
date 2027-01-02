# The scalar constant of the connected Wilson insertion

Fix the normalised small-field ensemble and boundary $F=f$ of [the marked flow](../../Working/YM4_Normalised_Marked_Flow.md). Retain the ordered boundary data. Write $\mathbb E_f$ for that normalised expectation. The source here is $tY$ for the real bounded difference of the two reached predictors. The following calculation distinguishes extraction of a constant at a retained grid from the final constant in the log partition integral.

## Identity extraction in the flow through the overlap

For the common Wilson kernels in [the overlap calculation](../../Working/YM4_Marked_Overlap.md), let $z_j(v)$ be the unperturbed conditional density and put
$$
 H_j(t,v)=\log\frac{z_j(t,v)}{z_j(v)}
         =\log\mathbb E_f[e^{tY}\mid V_j=v].
$$
The perturbed density here is unnormalised in the source. The initial conditional probability has mass one. Since $|Y|\le M_0$, for $|t|M_0<\log(3/2)$ the conditional expectation differs from one by at most $1/2$. The logarithm and the first two derivatives are therefore unambiguous uniformly in the conditioning, starting at the first noisy output. Point evaluation there uses the continuous chord version. The input can have a hard cutoff. No derivatives of passing decisions occur.

The scalar convention of subtracting the value at the trivial connection gives
$$
 c_j(t)=H_j(t,1),\qquad R_j(t,v)=H_j(t,v)-c_j(t).
$$
Here the $1$ is for the output links being integrated, with $f$ unchanged. If the boundary breaks translation symmetry this is one total constant, without division by a count of translates. For $l\to j$ use the unperturbed reverse kernel $\pi_{j,v}$ of the marked flow. Then
$$
 c_j(t)-c_l(t)=\log\int e^{R_l(t,x)}\,\pi_{j,1}(dx).
$$
In particular with $m_l=H_l'(0,\cdot)$ and $v_l=H_l''(0,\cdot)$ the exact new numerical term satisfies
$$
 c_j''(0)-c_l''(0)
   =\int [v_l(x)-v_l(1)]\,\pi_{j,1}(dx)
                  +\operatorname{Var}_{\pi_{j,1}}(m_l).            \tag{1}
$$
If the first insertion has two parts, the variance on the right contains their two squares and minus twice their mixed covariance with the same integration variables. The first term in (1) can have either sign. In particular the individual subtracted constants are not the nonnegative scale costs in the averaged variance identity.

At the exit grid $j_G$, or at any other noisy stop $j$,
$$
 \begin{split}
 \log\mathbb E_f e^{tY}
      &= c_j(t)+\log\int z_j(v)e^{R_j(t,v)}\,dv,\\
 \operatorname{Var}_f(Y)
      &=c_j''(0)+\int z_j(v)[v_j(v)-v_j(1)]\,dv
                              +\operatorname{Var}_{z_j}(m_j).
 \end{split}                                                       \tag{2}
$$
The coefficient of $t^2$ in the final log partition function is half this variance. It has opposite sign in the negative logarithm. For a source normalised separately at each $f$ the relevant scalar is the average of these log derivatives with the original normalised boundary marginal. Differentiating a log after mixing the boundaries would add the variance of the conditional means.

## Scope of the boundary estimate

[The wall perturbation argument](../../../WILSON_LOOP_CLUSTERING.md#perturbations-supported-near-a-wall) starts with small **linear link sources**, integrated over the site frames. Forest terms contribute constants. The fourth-order initial estimate is for the remaining centred records. The shift by $M^{-4}$ before counting roots also requires centring. The identity for smoothing corrections in [the scalar iteration](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3131) cancels their artificial changes in the sum. It does not cancel the second term of (1), which comes from integration against the physical fluctuation law.

The distinction is already exact for a single link source in the cited argument. On an edge with two independently integrated endpoint frames and $L(U)=\langle h,U_e\rangle$, gauge averaging gives $\int_{\mathsf G}e^{t\langle h,g\rangle}dg$ for every $U_e$. The entire centred perturbation is zero. The log second derivative is the Haar variance of $\langle h,g\rangle$, positive whenever that function is nonconstant. This observation concerns the source class in the wall proof, not a replacement of the gauge-invariant $Y$ by a linear link.

The [four-run estimate for constants](../../../WILSON_LOOP_CLUSTERING.md#removing-the-dependence-on-the-containing-period) addresses a different derivative. For $\Psi(s,t)=\log\mathbb E_f\exp(sA_++tA_-)$ it would concern
$$
 \Psi(s,t)-\Psi(s,0)-\Psi(0,t)+\Psi(0,0).
$$
Even if its hypotheses held uniformly for the two marks and their shrinking separation, both pure second derivatives drop out. The derivative needed in (2) is $\Psi_{ss}+\Psi_{tt}-2\Psi_{st}$ at zero. A small upper bound on $|\Psi_{st}|$ does not establish its cancellation with the diagonal terms. Also the cited suppression uses a fixed positive distance when the cutoff is taken away. The exponential separation weight at mesh $a_j$ gives no small factor for a distance of order $b$ once $a_j\ge b$. The bounded Borel predictors are not supplied with the small complex local record norm of the wall theorem.

## A bound in the other direction from the reached action

One can see the issue for invariant sources using the normalised Wilson density itself. The first inequality below applies directly to the prescribed $y$. Choose one unobserved target link $e$ on the reached grid $r$, and keep all other variables fixed. Write $T_s$ here for left multiplication of that link by $\exp(sD)$ with $D$ a unit Lie algebra element. Take $U$ on the passing branch, and $I_e$ the event that all affected plaquettes have enough slack to stay passing for $|s|\le 2t_0$ with $t_0>0$ fixed. This is automatic if their defects are below half the decision threshold and $t_0$ is sufficiently small.

Before imposing the hard restriction, let $p$ be the density on the relevant reached array. By [the last normalised chord](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1965) the density along a link orbit is a positive mixture of exponentials with log second derivative bounded below by $-C r$ for each component. For the mixture, differentiate twice. The second log derivative is the posterior mean of the component log second derivatives **plus** the posterior variance of the first derivatives. Thus
$$
 \frac{d^2}{ds^2}\log p(T_s U)\ge -Cr .
$$
The estimate survives selection on the underlying microscopic input and fixing all other reached links. It uses the last independent noise, with strength at most $C r$ by [the reached strength bound](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect). On $I_e$ the same comparison of densities holds including the small-field restriction. The clamped normaliser is constant along this orbit.

Put $t=r^{-1/2}$ for large $r$. At every such input one of the two signs $\sigma$ has nonnegative initial directional derivative of the log density. Along that sign both ratios $p(T_{k\sigma t}U)/p(U)$, $k=1,2$, are at least $e^{-2C}$. For every bounded Borel $y$,
$$
 \mathbb E_S\operatorname{Var}_S(y\mid F)
 \ \ge\ c\,\mathbb E_S\!\left[
   1_{I_e}\min_{\sigma=\pm1}
   |y(T_{2\sigma t}U)-2y(T_{\sigma t}U)+y(U)|^2\right].          \tag{3}
$$
To prove this, subtract the same predictor $B(F)$ at all three points. Bound the squared second difference by six times the sum of the squared errors. Integrate over the two measurable sign sets using the chosen sign. Change variables by the fixed Haar translations on each, using the density ratios and bounding the image multiplicities by two. Take the infimum over $B$. The estimate also holds on each admissible fibre with the corresponding conditional expectations. One may average in $D$ under adjoint rotations to remove the choice of frame.

### Why even invariant, time-odd local sources need not have a small identity coefficient

Here is an obstruction to inferring the requested rate from the scaling classification alone. Work on the complete periodic, unselected reached quotient on the regular branch with its own normalisation. Allow any observed link set avoiding a specified pair of plaquettes $P_+,P_-$ at the two reflected positions in the omitted spatial band. Take them disjoint, with a link $e$ of $P_+$ not occurring in $P_-$. Use the real gauge-invariant insertion
$$
                 y_*(U)=\tfrac12\|1-U(P_+)\|^2
                          -\tfrac12\|1-U(P_-)\|^2 .
$$
This is a local analytic example with the same odd parity. It is not the recovered packet predictor.

For completeness the slack probability in (3) is bounded below uniformly here. Write $V$ for the number of grid sites and $X=X_r$. By [the regular action comparison](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193) the leading action is between $cX$ and $CX$ times the sum $Q$ of squared plaquette defects. The lower order exponent after constant extraction is bounded in absolute value by $CV$ by the scalar incidence bounds on the passing branch. In the integral after removing the common constant restrict each link to a ball of radius $c_0 X^{-1/2}$ about identity. This is a passing set for large $X$, of Haar mass at least $\exp[-CV\log(2+X)]$, and the action there costs at most $CV$. Consequently under the normalised passing law
$$
 \mathbb P_S(Q>s)\le
      \min(1,\exp(CV\log(2+X)-cXs)),\qquad
 \mathbb E_S Q\le C' V\log(2+X)/X .
$$
On the translation-invariant periodic grid this bounds each fixed plaquette mean square by $C'\log(2+X)/X$. Equivalently for a prescription with several grid phases use the sum and select a link with this bound on its incident plaquettes in a fixed positive volume fraction. For the translation-invariant prescription any specified link has the bound. In particular the probability that all plaquettes incident on $e$ are below half the fixed regular threshold tends to one.

At such a link the second directional derivative of its plaquette chord cost along $T_s$ is bounded below by a fixed positive constant for $|s|\le 2t$. In fact the based plaquette can be taken to start at this edge, with orientation chosen accordingly. At identity the derivative of order two is the squared norm of $D$, and continuity is uniform in the unit sphere. The reflected term has zero variation there. Integrating the second derivative over a square of side $t$ bounds either second difference from below by $ct^2$. Equation (3) gives
$$
                 \mathbb E_S\operatorname{Var}_S(y_*\mid F)
                                  \ge c r^{-2}.                   \tag{4}
$$
This holds for the sequence of reached grids. Both schedules have $bh=o(r^{-2})$. A small fixed multiple of this insertion has arbitrarily small local analytic source norm and the same failure of the $o(bh)$ rate. The final log coefficient is unchanged by propagating the two insertions through any number of normalised RG steps. The example rules out an estimate using only small analytic norm, support, gauge invariance, time parity and contraction after centring. It gives no lower bound of order $r^{-2}$ for the particular $Y$ in (7), which has additional recovery properties.

The same obstruction holds even imposing a total second moment of order at most $b$. Use $\widetilde y_*=\sqrt b\,y_*$. Its analytic norm on the fixed link charts tends to zero and its squared supremum is $O(b)$. Nevertheless the ratio of its final quadratic log coefficient to $bh$ is bounded below by $c/(r^2h)$, which grows at least as $c'i^4$ since $r=i-O(\log i)$ and $h\asymp i^{-6}$. This lower bound uses the normalised regular density without a probability of passage prefactor.

### Extraction at the first common output

There is a version of (3) for the numerical term in (1) at the first step, before integrating the output. Work on a regular input domain of sufficiently small fixed threshold that, on the one-link variations used, the deterministic average and the drift are in their regular ranges. For fixed block ratio this threshold exists: the path comparisons on a fixed stencil put all paths in the regular mean chart, the deterministic plaquettes are then within the drift threshold, and the analytic contraction applies. Use the [regular map and gated drift](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1965). Hitting a chamber boundary is avoided by requiring slack on the incident plaquettes.

The conditional density at output $v$ now includes the extra factor $K(U,v)$. For the regular map $H$ the sum over its outputs of the first and second absolute derivatives along one input link is bounded by a fixed constant independent of volume. Indeed the average uses a bounded incidence list and the drift has exponentially summable derivative rows with the distance from output to varied argument, which are summable also over the output by the lattice volume bound. For the second derivative repeat the same varied argument twice on a smaller chart. Therefore the extra log second derivative is bounded below by $-C X_r$ uniformly in $v$ by compactness in the chord formula. The same lower bound holds under a mixture over choices on the common regular chart. Apply the translation proof with the sign chosen for this **combined** density. At $v=1$ this bounds the second derivative of the first extracted constant from below:
$$
 c_{\rm out}''(0;f)\ \ge\
 c\,\mathbb E_{\pi_{1,f}}\!\left[
   1_{I_e}\min_{\sigma=\pm1}
   |y(T_{2\sigma/\sqrt r}U)-2y(T_{\sigma/\sqrt r}U)+y(U)|^2\right].
$$
Here the initial log source is linear in $t$ (the shift size on the right is $r^{-1/2}$). This is a statement about an input insertion on the reached grid itself.

For the complete periodic example above without boundary pins one also has the slack estimate at this particular output. Remove the chord normalisation constant from $K(U,1)$. Its remaining exponent is nonpositive. On the small input balls used for the lower mass bound the averaged links and drift centres are within $C X_r^{-1/2}$ of identity by the regular map bounds. Thus the additional cost there is at most $CV$. The same comparison bounds the mean sum of squared plaquette defects. Translations by a full block preserve the posterior at identity, and the number of residues is bounded by the fixed block volume, so the slack probability still tends to one at every fixed link. For the scaled odd plaquette insertion the extracted constant therefore already has second derivative at least $cb/r^2$ at this output. This last example is for the unpinned scalar step. Bound (4) for the **final** constant allows the far observations.
