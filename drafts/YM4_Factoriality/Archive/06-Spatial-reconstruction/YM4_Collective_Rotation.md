# Mean curvature for simultaneous rotations of transverse links


## A suppression estimate for the physical packet

Take a deterministic space of at most $I^B$ longitudinal and angular profiles as above, orthonormal for counting measure, with optional site rotations depending on $\mathcal A$ and on preceding normal links as in (7). Here $\mathcal A$ includes $T$ and can include the normal links outside $E$ in the window. Denote the resulting fields by $\eta_l$ and put $Z_l=D_{\eta_l}J_T$. Let $\mathcal L$ be the closed second-norm span of the $Z_l$ with arbitrary bounded $\mathcal A$-measurable multipliers. Write $\Pi_{\mathcal L}$ for orthogonal projection. For the actual bounded row prediction $f$ of a packet with fixed time clearance,
$$
       \boxed{\displaystyle
              \|\Pi_{\mathcal L}(f-P_T f)\|_2=o(1).}                \tag{9}
$$
This takes the cutoff first with the period and selector parameters fixed as in the retained current estimate. No uniform bound on the multipliers across cutoffs is required.

Indeed each $Z_l$ has conditional mean zero given $\mathcal A$, by integration in each separate link. By the measurable minimiser argument after (6) applied to (7), the conditional Gram matrix $\mathbb E_\nu[ZZ^{\rm t}\mid\mathcal A]$ dominates $c/2$ outside an $\mathcal A$-event of probability $O_b(I^{-b})$ for each fixed $b$. The deterministic envelope of the direction used in this argument is unchanged by preceding-link-dependent site rotations common to all the profiles.

Use the bounded estimator $\bar u_i$ of [the retained current, (8)](../08-Currents-and-forces/YM4_Retained_Current.md#a-single-link-version-for-approximating-physical-columns). It is a function of the retained window and $\|\bar u_i-f\|_2=o(1)$. Conditional integration by parts gives
$$
     \mathbb E_\nu[\bar u_i Z_l\mid\mathcal A]
                     =\mathbb E_\nu[D_{\eta_l}\bar u_i\mid\mathcal A].
$$
At each configuration the rotated fields are still orthonormal. Bessel's inequality followed by conditional Jensen bounds the sum of squared right sides by $\mathbb E_\nu[\|\nabla_E\bar u_i\|^2\mid\mathcal A]$. Thus on the good event the conditional squared projection is at most $2/c$ times this last bound, by the Gram inverse. On the exception use conditional contraction and $|\bar u_i|\le M$. Equivalently one can do the least-squares calculation first with bounded multipliers and pass to their closure. Using $|E|\le C a_i^{-2} I^{130}$ gives
$$
      \|\Pi_{\mathcal L}\bar u_i\|_2^2
         \le C M^2 I^{320} a_i^2+C_b M^2 I^{-b}.
$$
Contraction for $f-\bar u_i$ proves (9). In particular this covers polynomially many profiles simultaneously even when their relative weights are optimised after observing both sides. It is a projection onto logarithmic derivatives of the joint density. General functions of the missing links, including nonlinear functions of integrated transports, need not lie in that span.

Use the actual straight RG history in the fixed periodic volume of [the retained current](../08-Currents-and-forces/YM4_Retained_Current.md), at a reached output with last chord noises, mesh $a_i$, $I=1+i$, coefficient $c i^{1/4}\le X=X_i\le CI$. Take the [missing window](../03-Conditional-prediction/YM4_Missing_Link_Response.md) with $w=a_i I^{65}$, fixed retained sides $O$, missing links $Y$, microscopic observation $S$ and $T=(S,O)$. The selectors have fixed positive bounds. Put $J_T=-\log p(Y\mid T)$ relative to product Haar.

Choose a spatial coordinate direction $n$ transverse to a chart. In the middle of $Y$ take a deterministic set $E$ of positive $n$-links with **at most one per coordinate line** at each time. For instance take the rounded graph of the sphere in the chart, throughout $|t|\le w/4$. Keep distance at least $w/8$ from the complement of $Y$ and from the microscopic observations. Write $N=|E|$. For $x$ indexing these links let $\eta_x$ be Lie algebra vectors depending measurably on $T$. They may also use retained $n$-links outside $E$ in the window. In particular they can be transported from a bank by radial prefixes. Write $D_\eta$ for simultaneous left multiplication by $\exp(t\eta_x)$ on the indicated links. Require
$$
           \mathbb E_\nu\sum_x|\eta_x|^2=1,\qquad
            |\eta_x|\le h_x,\qquad \sum_x h_x^2\le I^{2A}
$$
for a deterministic envelope and any fixed $A$. For example one may take $h_x=I^A N^{-1/2}$. Inner products use a fixed invariant metric. Under the local estimates of the construction, uniformly for these choices at late cutoffs,
$$
 \boxed{\displaystyle
      \mathbb E_\nu D_\eta^2 J_T
        = \mathbb E_\nu |D_\eta J_T|^2
        \ \ge\ c>0 .}                                             \tag{1}
$$
The final section removes the strength loss in the first estimate below. The first equality follows by conditional Haar integration by parts, since the coefficients are constant along the variation. This result includes simultaneous rotations on a whole curved sheet, in contrast with the [one-column bound](YM4_Relative_Orientation.md). It concerns the conditional density of **all** missing links. It does not assert that a marginal on the transverse transports has this curvature.

## Local derivatives and the exterior

Let $J=-\log p(V_i)$ refer to the full unselected retained density. The [score comparison for the interior of the window](../08-Currents-and-forces/YM4_Retained_Current.md#exterior-curvature-in-the-interior) gives
$$
       \mathbb E_\nu\sum_{x\in E}|\nabla_x J_T-\nabla_x J|^2
                         \le C e^{-c i^{3/2}} .                    \tag{2}
$$
Indeed the selected score with $S$ on the full grid differs from the unselected one there by the selector and observation likelihood scores. The score after integrating the time exterior is its projection onto $(S,O,Y)$. The unselected score itself admits a local approximation inside the window with the stated squared error, also under bounded selection. These are precisely the two estimates used for (7) of the retained current note. They apply since $w/8$ exceeds the reverse range. Thus $D_\eta J$ and $D_\eta J_T$ differ negligibly in second norm by the deterministic polynomial norm bound.

The following details specify the derivative comparisons needed below. Use fixed invariant coordinate derivatives with repeated derivatives in the indicated order. Write $H$ for the straight classical cover action of unit strength at this output and $Q$ for its Hessian at identity. In any fixed box with root paths of bounded length, after changing to their frames **held fixed** for differentiation, derivatives of $J/X$ in two or three slots there agree with those of $H$ at identity to $o(1)$ outside a local exception of probability $O_B(I^{-B})$ for every $B$ and a common exception of probability $C e^{-c i^2}$. For a row with one slot fixed and the other slots within bounded distance of one another, the comparison holds in absolute row sum, truncating first at any large fixed distance and then letting that distance grow. In the application with a pair of slots fixed, the third slot runs over $E$.

Here are the justifications for the uniform summations.

* Use [the regular box and local score argument](YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) at the row in question, including the defect exclusion in its $i^{40}$ enlargement. Any fixed box in it has links tending uniformly to identity in its rooted gauge on the good event, using the shrinking plaquette bound in the smaller box there. The classical readings have summable derivatives with exponential tails. Freeze auxiliary slots of short ordinary records by [the rooted fold comparison](../../Working/YM4_Local_RG.md#a-regular-separating-region). Their physical derivatives of orders up to four have bounded row sums with exponential tails by the same product Cauchy estimate on a smaller chart, since each additional slot costs a polynomial in the support size. The mandatory terms cannot see this row. This uses [the scalar density of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206) and its [analytic reading estimates](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2511). The ordinary terms are divided by $X\to\infty$. For the leading term truncate to fixed support size, use the uniform continuity given by the next derivative there, then take the tail bound. No gauge chosen this way is differentiated.
* To pass from a log comparison to derivatives take mixed differences of step $\exp(-i^2)$ with at most three slots. The exact fourth derivatives in specified slots are bounded by $C I^4$ from the last chord mixture. The local log comparison error $O(\exp(-c i^{24}))$ still vanishes after three divisions. For slots separated beyond $5 i^{30}$ the local mixed difference vanishes even without the regular box, on the [common sparsity event](../08-Currents-and-forces/YM4_Retained_Current.md#the-covariance-of-the-last-blocking-force). Use the same enlarged count at all corners, as only a bounded number of new plaquettes can fail. Hence the far terms are $O(\exp(-c i^2))$ per entry. On a local exception use the crude exact slot bounds within distance $5 i^{30}$, costing only a polynomial. On the common exception even the full volume factors are absorbed.
* Thus errors involving a bad row in the sums below are $o(1)$ after dividing by $X$. Sum the deterministic envelope products using $2h_x h_z\le h_x^2+h_z^2$ and the polynomial near counts. This argument needs no independence of the directions from the bad events. On good rows all fixed-distance truncations are made before taking $i$ to infinity. The tail kernels have small column sums as well by the same distance bounds.

## The part detected by angular differences

Extend $\eta$ by zero to all $n$-links. Define
$$
 G_\eta=\sum_{x,b\ne n}
    |\eta_x-\operatorname{Ad}_{V_{x,b}}\eta_{x+\hat b}|^2
$$
with $b$ running over the other three positive directions, including time. Write $F=\mathbb E_\nu|D_\eta J_T|^2$. Then
$$
                       F/X\ge c\,\mathbb E_\nu G_\eta-o(1).         \tag{3}
$$
In fact $\mathbb E_\nu D_\eta^2 J=\mathbb E_\nu (D_\eta J)(D_\eta J_T)$ by integration on the full selected field with $S$ held fixed, up to the error from the full versus window score. That error is negligible by (2) and its full-grid version, since the second norm of $D_\eta J$ is at most exponential in $i$. Thus the left side before division by $X$ agrees with $F$ up to $o(1)$.

Localise the Hessian pairing by a smooth square partition on lattice boxes of side $l$, with $l$ large and fixed. The localisation error divided by $X$ is $O(l^{-2})+o(1)$ by the exponential second moments of the row bounds and the identity $1-\sum\chi(x)\chi(y)=\tfrac12\sum|\chi(x)-\chi(y)|^2$. On each regular box compare in its fixed frames to $Q$ at identity. The [flat comparison of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) bounds it below by a constant times the ordinary squared differences in the three other directions, since the field has only an $n$ component. In this box they can be replaced by the covariant differences up to $o_l(1)$ times the local squared norm, with a fixed reduction of the positive constant. The localised squared differences sum to at least $G_\eta-O(l^{-2})\|\eta\|^2$. Bad boxes cost $o_l(1)$ in expectation by the row bounds. Take $i$ large first and then $l$ large. This proves (3) in the sense that the negative error tends to zero.

## A pair of tangential derivatives detects the remaining component

Choose one direction $b\ne n$. There is a bounded displacement $d$ with $d_n>0$ for which the flat cross coefficient $q_d=Q_{(0,b),(d,b)}$ has $|q_d|\ge c_0>0$ uniformly. Here the two colour indices of this block give $q_d$ times the identity by simplicity. The displacement can be chosen separately at each output from a fixed finite list. Indeed the $bb$ symbol on the frequency axis in direction $n$ vanishes at zero and is bounded below at $\pi$ by the flat comparison. Subtract these values, use symmetry in the opposite displacement and truncate the absolutely summable tail uniformly. This also works factor by factor for independent simple components.

For each $x\in E$ take tangential links $e=(x,b)$ and $f=(x+d,b)$. At flat data let $L_x(v)$ denote the array over orthonormal colour indices $a,c$ given by
$$
                    L_x(v)_{ac}=q_d\langle T_a,[v,T_c]\rangle .
$$
Then
$$
  \sum_{z:\, z_n=x_n}
        D_{e,a} D_{f,c} D_{(z,n),v} H(1)=L_x(v)_{ac}.               \tag{4}
$$
Here the sum is on the cover. Apply a site gauge equal to identity below and including the plane $x_n$ and $\exp(-tv)$ above it, with convention $U_{xy}\mapsto g_x U_{xy}g_y^{-1}$. The only varying links of the transformed identity are the normal links starting in the plane. Pull the two left derivatives back through this gauge. The first is unchanged and the second has direction $\operatorname{Ad}_{\exp(tv)}T_c$. Differentiation proves (4). Equivalently truncate the gauge far away first and let its radius increase by exponential summability. In particular $\|L_x(v)\|^2\ge c|v|^2$ because the Lie algebra has zero centre. This identity uses the gauge invariance of the full classical action. No cubic coefficient has to be guessed.

Use frames rooted at $x$ with the path to $x+d$ avoiding the two measured links. Such paths of bounded length exist by detouring around either edge, in four dimensions. Let $R_{x,ac}$ denote $D_{e,a}D_{f,c}D_\eta J$ evaluated with the first two directions in these frames. The frame matrices thus use neither $e$ nor $f$. They may use normal links in $E$, and are applied **after** taking the $D_\eta$ derivative. The $\eta$ coefficients themselves use neither tangential variable. We claim
$$
   X^{-1}\mathbb E_\nu\sum_{x\in E}
               \langle L_x(\eta_x),R_x\rangle
       \ge c_1-C_l\sqrt{\mathbb E_\nu G_\eta}
                     -C e^{-c l}-o_l(1) .                          \tag{5}
$$
Use the local third derivative comparison, restricting the third slot to distance $l$ from $x$. In these frames replace the direction at $(z,n)$ at the same height as $x$ by $\eta_x$, including zero entries of the original array. The error is bounded by a sum of covariant differences along a tangential path of length $O(l)$ plus $o_l(1)$ times the endpoint norms. The latter accounts for the small return holonomies in the regular box. For a different height replace the direction by zero. Indeed on that height the $n$-link at the transverse position of $x$ has coefficient zero, by the one-link-per-line condition. A tangential path at that height therefore gives the same bound. Summing squared errors for these local comparisons costs $C_l G_\eta+o_l(1)\|\eta\|^2$ on good boxes, by bounded path multiplicities. Pair with $L_x(\eta_x)$ and use Cauchy–Schwarz. Restore the tails in (4) and use the row estimates above for the actual tails and exceptions. The main term is $\mathbb E_\nu\sum_x\|L_x(\eta_x)\|^2\ge c_1$. This proves (5).

## Summation without an area loss

Given the finer preparation, let $s_{e,a}$ be the invariant log derivative of the final chord density of $e$ in the chosen frame, and similarly for $f$. Form the scalar
$$
          B=\sum_{x\in E}\sum_{a,c}
                   L_x(\eta_x)_{ac}\ s_{e,a}s_{f,c}.
$$
For the summand at $x$, condition on all but its two final draws, including the finer preparation. Its coefficients and frames then are fixed. The scores are independent, centred, with second moments at most $C(1+\lambda_i)$ by Haar integration by parts and the chord log Hessian. Two summands have zero product expectation when the second uses neither of the first pair of links in its scores or frame paths. The shared $\eta$ coefficients use none of these tangential links. Only boundedly many neighbours remain for each summand because paths have bounded length. Consequently
$$
          \mathbb E_\nu |B|^2\le C(1+\lambda_i)^2
                \mathbb E_\nu\sum_x|\eta_x|^2=C(1+\lambda_i)^2 .
$$
The selection and $S$ concern the microscopic input. They do not tilt the final independent draws given that input and the preparations. Two integrations by parts in the distinct links of each pair give exactly
$$
          \mathbb E_\nu (D_\eta J) B
                 =\mathbb E_\nu\sum_x\langle L_x(\eta_x),R_x\rangle .
$$
No derivative is taken of the scalar comparison error in this equality. It uses the exact smooth log density at finite cutoff.

Fix $l$ so the tail in (5) is at most $c_1/4$. For $\mathbb E G_\eta$ below a sufficiently small fixed threshold the right side of the last identity is at least $c X$ at late cutoffs. Thus $F\ge c X^2/(1+\lambda_i)^2-o(1)$ by (2), where the subtraction is exponentially small. Above the threshold (3) gives $F\ge c X$. Together these give the preliminary bound $F\ge c X^2/I^2$ since $\lambda_i\le C I$ and $X\le CI$. All constants are independent of the number of positions on the sheet.

An integration over the remaining links could subtract a conditional score variance. In particular, removing the two tangential variables used in the proof need not preserve the estimate. Also the mean Hessian in (1) acts on directions independent of those variables. The estimate gives no lower bound on the realised Hessian in a direction chosen using all missing links.

## Uniform lower bound by integrating against the retained density

Keep fixed coordinate bases on all links and absorb the frames into the coefficients $C_{x,ac}$ of $L_x(\eta_x)$ in those bases. The coefficients are independent of their own two links. Their first two derivatives in any of the tangential links used by another pair are bounded by $C|\eta_x|$ and can be nonzero only on the bounded frame paths. Put $J_e=D_eJ$, with the colour included in the subscript. Use
$$
       W=\sum_{x,a,c} C_{x,ac}\,(J_e J_f-D_eD_fJ),
$$
where $e,f$ now include $a,c$. For $U=D_\eta J$ and for $U=W$,
$$
     \mathbb E_\nu U W
        =\mathbb E_\nu\sum_{x,a,c} C_{x,ac}\,D_e D_f U
                      +O(e^{-c i^{3/2}}).                          \tag{6}
$$
Indeed the full selected density given $S$ has negative log derivative $J_e+\rho_e$ there, with $\|\rho_e\|_2\le C e^{-c i^{3/2}}$ by the full-grid version of (2). In the product $U J_e J_f$ integrate $J_e$ first. The derivative hitting $J_f$ cancels the subtraction. Integrate $J_f$ in the term $(D_e U)J_f$. This never differentiates $\rho$, and every term multiplying it is bounded by $e^{C i}$ by the exact slot bounds and the envelope. All pairs lie strictly inside the comparison region.

We verify $\mathbb E_\nu W^2\le C X^2$. The row estimates above also apply through order four. For the mixed-difference argument use the exact fifth derivative bound $C I^5$ from the chord mixture and the fifth derivative on the smaller analytic chart for the regular comparison. Only bounds, without a Taylor coefficient, are needed now. For two pairs $x,y$ at separation $r$ every derivative of $J$ of orders two to four involving slots in both pairs is bounded on the regular row by $C X e^{-c r}+C e^{-c i^2}$, with a fixed change of constant for bounded displacements. For $r>5 i^{30}+O(1)$ use just the far bound on the common good event. The summed contribution of the exceptional rows is negligible by the deterministic envelope, including the polynomial costs of any first derivatives.

For each fixed bounded offset of a tangential link $g$ from $y$ one has
$$
                   \mathbb E_\nu\sum_y|\eta_y|^2 |J_g|^2\le C X .
$$
To see this integrate one $J_g$ by parts as in (6), using $D_g\eta_y=0$ and the diagonal second derivative bound. This applies to either link of each pair. In (6) with $U=W$, the terms with both derivatives on the two first derivatives of $J$ give, after removing $C|\eta_x||\eta_y|$, bounds
$$
        C e^{-cr}\left(X^2+X(|J_{e_y}|+|J_{f_y}|)\right)
$$
up to the negligible errors. Two derivatives of $D_{e_y}D_{f_y}J$ cost $C X e^{-cr}$. A derivative on a coefficient requires bounded separation and gives at most an additional $C(X+|J_{e_y}J_{f_y}|+X|J_{e_y}|+X|J_{f_y}|)$ with the same coefficient factor removed. For a single remaining score apply Cauchy–Schwarz with $|\eta_y|$ attached to that score, summing the exponential kernel in both indices. For the product at bounded separation use the same weighted second moment with weights $|\eta_x|^2+|\eta_y|^2$ and bounded offsets. This proves the stated bound.

Equation (6) with $U=D_\eta J$ has exactly the pairing in (5). In the small-difference case it gives $\|D_\eta J\|_2\ge c X/\|W\|_2\ge c'>0$, absorbing the exponentially small error into $c$. Transfer by (2). In the other case (3) already gives a bound growing with $X$. This proves (1).

## Simultaneous conditional statement

Let $\mathcal A$ consist of $T$ and any of the allowed normal links outside $E$. In the space of directions on $E$ fix a deterministic subspace of dimension at most $I^B$ for fixed $B$. It can also be rotated site by site by $\mathcal A$-measurable orthogonal matrices. Then except on a set of $\mathcal A$ values of probability $O_b(I^{-b})$ for each fixed $b$, the **conditional mean Hessian given $\mathcal A$** has smallest eigenvalue at least $c/2$ on this subspace. Here the Hessian means the symmetric second variation in the specified left directions.

Indeed if the failure event has probability $p\ge I^{-b}$ on a subsequence, choose a measurable unit minimiser there, multiply by $p^{-1/2}$ and put zero off the event. For a deterministic orthonormal basis $\psi_l$ of the original subspace take $h_x^2=I^b\sum_l|\psi_l(x)|^2$. The envelope has polynomial squared sum, and its bound holds also after the site rotations. This contradicts (1), whose limiting constant is independent of the fixed envelope exponent. In particular the statement allows a polynomial number of angular profiles transported from the sides. Averaging the Hessian in this conclusion precedes the minimisation. It does not control a minimiser chosen after seeing the tangential links or a compensating variation in those links.

## Allowing the rotation to spread along entire columns

There is a stronger form of (1). Drop the one-link-per-line condition and allow **all** the $n$-links in the indicated interior. Order the varied links deterministically, for example from the inner bank outwards along each column. Each $\eta_x$ may use $T$, the normal links outside $E$ in the window and all **preceding** normal links of $E$. The same normalisation and deterministic envelope apply. In particular one can use arbitrary deterministic longitudinal profiles in frames carried forward along the actual column from a bank.

Use $D_\eta J_T=\sum_x D_{x,\eta_x}J_T$ and let $H_\eta J_T$ be its second variation with the coefficients frozen, acting along the product exponential at the realised point. Then
$$
             \mathbb E_\nu H_\eta J_T
                  =\mathbb E_\nu|D_\eta J_T|^2\ge c>0 .             \tag{7}
$$
For each pair of links in the Hessian integrate in the **later** link first. Neither coefficient uses this link. For distinct links the derivatives commute, and on the diagonal the coefficient is independent of that link. This proves the equality even for measurable choices. The same ordered integration on $J$ gives (3), since the full-grid score at the later link can be replaced by the unselected score with the exponentially small error of (2), summed even over all pairs. The localisation proof is unchanged. There is no derivative of an earlier link's influence on a later coefficient.

It remains to rule out cancellation between successive normal rotations in (5). Write $q_d$ as in (4). With $b$ fixed, take a **finite** list $\mathcal D$ of displacements with $d_n>0$ satisfying
$$
 \inf_{|\zeta|=1}\sum_{d\in\mathcal D}|q_d|^2
             |1+\zeta+\cdots+\zeta^{d_n-1}|^2\ge c_*>0 .           \tag{8}
$$
Indeed subtract the $bb$ symbol at zero from that at frequency $\theta$ along $n$, and divide by $|1-e^{i\theta}|^2$. By symmetry the result is
$$
      -\sum_{d_n>0} q_d\,
                |1+e^{i\theta}+\cdots+e^{i(d_n-1)\theta}|^2 .
$$
The flat curl lower bound makes this at least a fixed positive constant, with the value at zero by continuity. Truncate using the summable second moments and apply Cauchy–Schwarz on the finite list. This proves (8) uniformly in the retained index.

Let $U$ act on normal-link coefficients by $(U\eta)_x=\operatorname{Ad}_{V_{x,n}}\eta_{x+\hat n}$, a unitary on the whole periodic grid at each realised field. Use $\eta=0$ off $E$. For every $d\in\mathcal D$ and every $x$ whose corresponding segment meets $E$, put
$$
      v_{x,d}=\sum_{r=0}^{d_n-1}(U^r\eta)_x,\qquad
      L_{x,d}=q_d(\langle T_a,[v_{x,d},T_c]\rangle)_{ac}.
$$
By the finite-dimensional spectral theorem and (8),
$$
       c\|\eta\|^2\le\sum_{x,d}\|L_{x,d}\|^2\le C\|\eta\|^2 .
$$
The coefficients now depend on normal links only, besides the original side data, before applying the frame changes. Their envelopes are bounded finite sums of shifts of $h$. Every probe is still well inside the comparison region.

Use (4) separately at each height. A plane strictly between the two tangential readings contributes its rotation once, including the plane of normal links starting at the lower reading. A plane outside this range contributes zero, since both derivatives then rotate together or neither rotates. Thus the flat contraction for directions constant on each height is precisely $L_{x,d}$. In a regular box based at $x$ use the column through $x$ for the paths to $x+r\hat n$, including reverse paths at negative offsets. Replace the directions on each height by that on this column transported to the root. The error uses only differences within that height as in (5). This also works for heights whose reference value is zero. For a fixed truncation distance $l$ one must restore the omitted part of each plane. Its row sum is $O(e^{-c l})$ with a summable bound in the height displacement, so the total pairing error is $O(e^{-c' l})\mathbb E\|\eta\|^2$ by Cauchy–Schwarz on the shifts. Include starting positions outside $E$ in these sums as specified above.

This proves (5) for the enlarged collection, with its positive term now supplied by (8). The argument of (6) uses only boundedly many displacements, independence of the coefficients from the two tangential variables before the frame choice, and the weighted second moment for tangential scores. Each of these properties persists. The weighted moment is summed with $|\eta_y|^2$ over the boundedly many shifted positions. This proves (7).

For example, in a column of length $m'$ in the interior let the left directions in the frame transported from the start be $\alpha_r v$ with $\sum_r\alpha_r=1$. The first variation of the column transport in that frame is $v$. With coefficients fixed by the sides the lower bound for the expected squared score is $c\sum_r\alpha_r^2 |v|^2\ge c |v|^2/m'$ after normalisation. The same result holds for arrays of columns satisfying the normalised envelope bound. It holds even for profiles with changes of sign. It controls longitudinal redistribution in the joint density. A simultaneous change of the tangential links, for instance a gauge change at an internal site, is outside this calculation.
