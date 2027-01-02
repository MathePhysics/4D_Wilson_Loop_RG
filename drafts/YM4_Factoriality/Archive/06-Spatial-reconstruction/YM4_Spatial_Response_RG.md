# Nonlinear spatial variations in the Wilson history

Use the measured sides, retained fields, window and index conventions of [the joint RG estimate](YM4_Rotation_RG.md). Write $I=1+i$, $X=X_i$, $J_T=-\log p(Y_i\mid S,O_i)$ and $J=-\log p_\mu(V_i)$ for the full unselected action. The construction estimates used below are the [local derivative comparisons and the uniform pair bound](YM4_Collective_Rotation.md) and the [incoming and outgoing kernels](YM4_Rotation_RG.md#A-variation-on-the-intermediate-grid). All estimates are at fixed outer parameters. The group is compact connected simple as in the straight construction. There is no rank-one assumption.

Let $E$ be any set of **spatial links in all three directions** in the specified interior of the retained window. Use the product bi-invariant metric, with all derivatives below on $E$. Let $\Phi$ be a smooth real potential on those links. It may also depend measurably on $S,O_i$ and all remaining spatial links in the window. Keep it independent of the interior time links. Set
$$
 v=\nabla_E\Phi,\qquad
 Z=-\Delta_E\Phi+\langle v,\nabla_E J_T\rangle,\qquad
 H=\mathbb E\big(\|v\|^2+X^{-1}\|\nabla_E v\|_{\rm HS}^2\big).
$$
Here the Laplacian is divergence of gradient. The response includes the change of volume of the variation. The field can depend on every varied link, including its own. Allow dependence on all spatial directions even in a single component. In particular $\Phi$ may be a nonlinear function of a collection of spatial transports. When using scalar observables one can take gauge-invariant potentials. All estimates commute with fixed site changes of frame.

Normalise to $H=1$. Assume polynomial envelopes for the spatial derivatives in this normalisation. It suffices that
$$
      |v_x|\le h_x,\quad \sum h_x^2\le I^A,\qquad
      \|\nabla_E v\|_{\rm HS}\le I^A
$$
for fixed $A$ and deterministic $h_x$. For the second estimate also impose the deterministic row envelope (7) below. Then
$$
 \boxed{\displaystyle
      \mathbb E Z^2\ge c,\qquad
      \mathbb E\operatorname{Var}(Z\mid\mathcal R_i)\ge c'/I ,}     \tag{1}
$$
where $\mathcal R_i$ includes the microscopic input and all other grids as in the joint estimate. In the second estimate one may also keep all links outside $E$ on this grid. The constants are independent of the fixed envelope exponent at sufficiently late levels.

## The gradient identity and the curl

Write $F=\mathbb E Z^2$, $N=\mathbb E\|v\|^2$, $D=\mathbb E\|\nabla_E v\|_{\rm HS}^2$. Condition on the other coordinates of the window. The weighted divergence identity on the group product gives
$$
        F=D+\mathbb E(\operatorname{Ric}+\nabla_E^2 J_T)(v,v).
                                                                    \tag{2}
$$
This follows by the [two integrations by parts](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#integration-by-parts-at-every-depth). Symmetry of the covariant Hessian of $\Phi$ gives the positive squared norm, and the product Ricci form is nonnegative. No bound on derivatives of individual response tables beyond those stated is used here.

One may replace $\nabla_E^2 J_T$ in the expectation by $\nabla_E^2 J$ up to $O(e^{-c i^{3/2}})$. To see this integrate one derivative of the score difference against the actual full density at fixed $S$. Its first derivative difference in second norm is exponentially small by [the interior score estimate](YM4_Collective_Rotation.md#local-derivatives-and-the-exterior). Differentiating the weights $v\otimes v$ costs at most a polynomial, the full selected score per coordinate is polynomial by the final chord formula, and the coordinate count costs $e^{C i}$. Smoothness on the varied links suffices. The connection terms multiply the same score difference.

Extend $v$ by zero to the rest of the grid, including $v_0=0$. Let $G$ be the sum of the squared covariant differences
$$
 G=\sum_{z,\mu<\nu}|D_\mu v_\nu(z)-D_\nu v_\mu(z)|^2,\quad
 D_\mu u(z)=\operatorname{Ad}_{V_{z,\mu}}u(z+\hat\mu)-u(z).
$$
The [localisation argument for the classical Hessian](YM4_Collective_Rotation.md#the-part-detected-by-angular-differences) now gives
$$
                 F/X\ \ge\ D/X+c\,\mathbb E G-o(1).                \tag{3}
$$
In detail, the square partition into boxes of fixed large side $l$ costs $C l^{-2}N$ after division by $X$. The leading flat Hessian in each box bounds the full squared curl by the [plaquette comparison of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311). In rooted frames the local links tend to identity on regular boxes, so replacing ordinary differences by $D_\mu$ costs $o_l(1)N$ after a fixed reduction of the lower constant. The partition errors for the curl cost at most $C l^{-2}N$ as well, by the product rule and a fixed reduction of the lower constant. Bad boxes cost $o_l(1)$ in expectation by the deterministic envelope and the local probability bounds. Take the limit in $i$ before increasing $l$. The comparison acts on the realised vector in each configuration, with no derivative of that vector.

## Why time-link pairs detect all spatial gradients

Write $q_d$ for the colour scalar in the time-time block of the flat classical Hessian at displacement $d=(d_0,\mathbf d)$ on the cover. There are constants $L,\epsilon>0$ independent of the reached index such that
$$
             \{\mathbf d: |d|\le L,\ |q_d|\ge\epsilon\}
                       \text{ generates }\mathbb Z^3 .             \tag{4}
$$
Indeed restrict the symbol to time frequency zero. Its time-time entry is bounded below by $c\sum_{r=1}^3|1-e^{ip_r}|^2$ and vanishes at zero. If the spatial projections of its nonzero coefficients generated a proper subgroup, a nontrivial character of the quotient would give another zero. For uniformity, otherwise take a sequence failing with $L\to\infty,\epsilon\to0$. The exponential bounds yield a subsequence converging coefficientwise and in absolute sum. The limiting symbol obeys the same lower bound. A finite generating list of its nonzero coefficients eventually belongs to the lists on that subsequence, a contradiction. Since there are only finitely many subsets of the resulting bounded box, the three coordinate generators have representations as signed sums from the list with uniformly bounded length. Discard zero spatial projections.

For each such displacement fix a bounded spatial path from $x$ to $x+\mathbf d$ at the time of $x$. Let $u_{x,d}$ be its signed sum of velocities transported to $x$ along the path by the actual links, with the reversed-edge velocity transported and negated. Use every start whose fixed neighbourhood meets $E$. The following deterministic estimate in regular boxes, summed in expectation, is useful:
$$
            N\le C\sum_{x,d}\mathbb E|u_{x,d}|^2+
                         C\mathbb E G+o(1).                        \tag{5}
$$
In fact concatenate translated paths and their reversals according to the signed representations in (4) to reach each spatial neighbour. The transported sum has norm bounded by the sum of the corresponding path norms. Compare this path with the direct edge in a rooted box by filling their difference with boundedly many plaquettes. At identity the error is a sum of curls. In the actual frames the transport factors and the difference between ordinary and covariant curls add at most $o(1)$ times the sum of the local velocity norms. All lengths and multiplicities are bounded. Sum squares and charge the irregular boxes by the deterministic envelope. This proves (5), including for sparse $E$ with zeros outside.

## The differentiated gauge identity

For each pair of time links $e=(x,0)$ and $f=(x+d,0)$ use frames rooted at $x$, taking the path to $x+d$ to avoid both measured links. Interpret $x+\mathbf d$ above as a displacement at the original time, whereas $x+d$ here includes the time offset. Define
$$
       L_{x,d;ac}=q_d\langle T_a,[u_{x,d},T_c]\rangle .
$$
By (4), (5) and the zero Lie centre,
$$
      \sum_{x,d}\mathbb E\|L_{x,d}\|^2\ge cN-C\mathbb E G-o(1).
$$
On the cover, at identity, a spatial gradient $v_{z,r}=\alpha_z-\alpha_{z+\hat r}$ constant in time is the derivative of the gauge $g_z(t)=\exp(t\alpha_z)$. For the time-time Hessian at the transformed field, pull the two left derivatives back by this gauge. Their directions become $\operatorname{Ad}_{g_x^{-1}} T_a,\operatorname{Ad}_{g_{x+d}^{-1}} T_c$. Differentiation gives $q_d\langle T_a,[\alpha_x-\alpha_{x+d},T_c]\rangle$. The sign follows from invariance of the inner product. This is the contraction of the third derivative with the spatial variation. The two measured directions commute with every spatial derivative.

For clarity, use this identity locally, without constructing a global primitive of the field. In a box of radius $l$ around the pair take ordinary spatial path sums in the base time row from $x$ to every spatial position in the box, with a minus sign for $\alpha$ and $\alpha_x=0$. Use bounded multiples of $l$ for the path lengths. Extend the values constantly through the time rows. For a spatial edge in the box, the error between its velocity and the resulting gradient is bounded by a sum of local spatial curls and time differences by filling the path comparison and telescoping to the base row. The time differences are exactly the remaining curl components at flat data. In the regular rooted box the change to covariant differences and transports costs $o_l(1)$ times the sum of local velocity norms. Set $\alpha=0$ outside the box, so the gauge identity is applied to a finitely supported parameter. Its boundary terms, including temporal jumps, cost at most $C(1+l)^C e^{-cl}$ in the summed pairing by exponential row decay, path lengths and polynomial overlap. The same tail bound holds on removing the truncation of the actual third derivative, with the local and common exceptional allowances of the [derivative comparison](YM4_Collective_Rotation.md#local-derivatives-and-the-exterior). Consequently, with $D_{e,a},D_{f,c}$ in the specified frames and $U=-\Delta_E\Phi+D_v J$,
$$
 X^{-1}\mathbb E\sum_{x,d,a,c} L_{x,d;ac} D_{e,a}D_{f,c}U
       \ge cN-C_l\sqrt{\mathbb E G}-C e^{-c'l}-o_l(1).              \tag{6}
$$
Here $G\le C\|v\|^2$ and $N\le1$. For fixed $l$ the squared local errors sum to at most $C_l\mathbb E G+o_l(1)$ by bounded multiplicity and the envelope. Cauchy–Schwarz yields (6). The time derivatives annihilate $\Delta_E\Phi$ and do not act on $v$.

In fixed bases absorb the pair frames into the coefficients $C_{x,d;ac}$ of $L$ and use
$$
      W=\sum_{x,d,a,c} C_{x,d;ac}(J_{e,a}J_{f,c}-D_{e,a}D_{f,c}J).
$$
The [retained density bound (6)](YM4_Collective_Rotation.md#uniform-lower-bound-by-integrating-against-the-retained-density) gives $\mathbb E W^2\le CX^2$ and replaces the left side of (6) by $X^{-1}\mathbb E W U$ up to $o(1)$. In this application each coefficient is independent of its two time links. Time derivatives on another coefficient see only its bounded frame path. The coefficient and those derivatives are bounded by a sum of nearby $|v_y|$. The weighted first-score estimate used there follows by integrating a time derivative against $|v_y|^2$ which has zero time derivative. The $\Delta_E\Phi$ term in $U$ costs at most an exponential in $i$ by the Hessian bound and the number of links, absorbed by the score comparison. No third spatial derivative of $\Phi$ occurs. Finally $\|U-Z\|_2$ is exponentially small by that same comparison.

If $D/X\ge1/2$ then (3) suffices. Otherwise $N>1/2$. Fix $l$ large to absorb the tail in (6), then fix a sufficiently small positive threshold for $\mathbb E G$. Above the threshold use (3). Below it (6) and Cauchy–Schwarz imply $\|Z\|_2\ge c>0$. This proves the first assertion of (1).

## Keeping the neighbouring grids fixed

Use $k,l,l_*,\chi_x$ from [the intermediate-grid calculation](YM4_Rotation_RG.md#a-variation-on-the-intermediate-grid). Here $l$ denotes the outgoing density. Put $\chi v=(\chi_x v_x)_x$ and use divergences in the varied spatial links:
$$
  A_0=-k^{-1}\operatorname{div}(kv),\quad
  A=-k^{-1}\operatorname{div}(k\chi v),\quad
  B_i=\frac{l_*}{l}\left(A-\langle\chi v,\nabla_E\log l_*\rangle\right).
$$
Now $v$ can depend on every spatial link in the window. Its dependence on the finer history occurs only through $S$ and the realised window, so $\mathbb E[A_0\mid S,O_i,Y_i]=Z$. Integration on the intermediate grid gives $\mathbb E[B_i\mid\mathcal R_i]=0$ and forward integration gives $\mathbb E ZB_i=\mathbb E ZA$ as before.

For the norm estimates replace the earlier ordering argument by the product chord divergence bound
$$
 \mathbb E|k^{-1}\operatorname{div}(ka)|^2
           \le \mathbb E(\|\nabla_E a\|_{\rm HS}^2+CI\|a\|^2).
$$
Apply it to $v$ and $\chi v$. Derivatives of a cutoff are supported on a polynomial number of positions with uniformly bounded entries. The contribution of those derivatives times $v_x$ is smaller than every inverse power by the envelope and the per-link exception. Thus both second moments are $O(I)$.

For $(1-\chi)v$ one must also control $\sum_x (1-\chi_x)^2\|\nabla_E v_x\|^2$. A global polynomial bound on the Hessian alone does not allow summing the per-link exceptions here. For this direct estimate use the additional row envelope
$$
           \|\nabla_E v_x\|_{\rm HS}\le h'_x,\qquad
                       \sum_x(h'_x)^2\le I^{A'} .                   \tag{7}
$$
Then $\|A-A_0\|_2$ decays faster than every inverse power. The outgoing score estimate is unchanged since its derivative acts only in the output centres. Thus $\|B_i\|_2^2\le CI$ and $\mathbb E ZB_i=F+o(1)$, proving the second assertion of (1) under (7).

## Nonlinear responses at all reached grids

At each $i\ge j$ choose any deterministic linear space of potentials of the stated type with dimension at most $I^B$ for fixed $B$. Dependence on $S$ and on the permitted unvaried links can be included in the functions defining the space. Modulo the zero seminorm, use a basis orthonormal for the quadratic form $H$. Suppose each basis member has the stated deterministic polynomial envelopes, including (7), with common exponents. Write $Z_i$ for the vector of responses. The coefficients in the following span are deterministic, with a conditional version below. For the same $f$ as in the [joint RG estimate](YM4_Rotation_RG.md), the closed span $\mathcal L$ of the responses satisfies
$$
         \|\Pi_{\mathcal L}(f-P_S f)\|_2^2
             \le C M^2\sum_{i\ge j}(1+i)^2 w_i
             \le C' M^2(1+j)^{67}a_j .                             \tag{8}
$$
Indeed every unit combination at a level still has polynomial envelopes, by summing the squares of the basis envelopes. Apply (1) to it and condition on alternate levels as in [the joint lower bound](YM4_Rotation_RG.md#no-cancellation-by-combining-levels). This bounds the squared norm of a sum from below by $c\sum_i I^{-1}|b_i|^2$ for coefficient vectors $b_i$. For a unit combination put $u_i=P_{S,O_i,Y_i} f$. The exact incoming representative $A_0$ has $\|A_0\|_2^2\le CI$ and pairs to zero with every microscopic function, by integration conditional on the preparations. Hence
$$
      |\mathbb E[(f-P_S f)Z]|=|\mathbb E[(u_i-f)A_0]|
                        \le C M\sqrt{I w_i}.
$$
Apply weighted Cauchy–Schwarz to the sum. This proves (8) without multiplying the error by the number of scales or profiles.

If the given basis is orthonormal for the **conditional** quadratic form defined by replacing expectation in $H$ with expectation given $S$, one may take arbitrary $S$-measurable bounded multipliers and the closed span. Add $C_b M^2(1+j)^{-b}$ to (8) for any fixed $b$. The argument is the measurable minimiser and exceptional set argument of the joint RG estimate. On an $S$-event of probability at least $I^{-b}$ the normalised minimiser costs only an extra $I^{b/2}$ in each envelope, since no derivative acts on $S$. The chord divergence estimate works conditional on $S$ as well. Conditional orthonormality is a separate hypothesis for this extension only.

## What remains after integrating the time links

Write $\mathcal P$ for $T_i$ and all spatial links of $Y_i$. With $\bar J$ the negative log density of those spatial links given $T_i$, the exact projection is
$$
   P_{\mathcal P} Z=-\Delta_E\Phi+\langle v,\nabla_E\bar J\rangle,
   \qquad
   \|Z-P_{\mathcal P}Z\|_2^2
   =\mathbb E\operatorname{Var}\big(\langle v,\nabla_E J_T\rangle\mid\mathcal P\big).
$$
In fact the time-pair estimate used for (6) detects fluctuations in this discarded term. For the pair representer $W$ above, $\|P_{\mathcal P} W\|_2\le C e^{-c i^{3/2}}$. To see it, insert an arbitrary bounded $\mathcal P$-measurable factor in (6) of the retained-density argument. It has zero derivative in each measured time link. The residual terms are products of the score discrepancy and coefficients or first scores bounded by $e^{C i}$. Their pairings with the factor are bounded by its second norm times $C e^{-c i^{3/2}}$ by the score comparison and Cauchy–Schwarz. Truncate and pass in second norm. Consequently when $N\ge1/2$ and $\mathbb E G$ is below the fixed threshold in the proof, $\|Z-P_{\mathcal P} Z\|_2\ge c$. Here $\|Z\|_2\le C\sqrt I$ by projection of $A_0$. This locates a genuine loss upon marginalisation. The bound (8) concerns the joint responses and does not imply a bound for arbitrary functions of spatial transports.

## Exact cost of discarding everything except long column transports

For disjoint ordered normal columns on the zero row in the interior let $U_x$ be their products. Use the positive orientation, and let $m_x\ge I^3$ be their lengths. Put $\mathcal U=(T_i,U)$ with $U$ the whole array. For a smooth $g(T_i,U)$ use on the original links the field
$$
     v_{x,r}=m_x^{-1}\operatorname{Ad}_{P_{x,r}^{-1}}\nabla_x g,
$$
where $P_{x,r}$ is the column prefix strictly before link $r$. This is a horizontal lift in the product metric. For equal lengths $m$ it is the gradient of $g/m$ in the original variables. For unequal lengths take its negative weighted divergence as $Z$, with the same convention as before. Write $N=\mathbb E\sum_x|\nabla_x g|^2/m_x$ and assume the deterministic first derivative envelope for $v/\sqrt N$ when $N>0$. Then
$$
       c X N \ \le\ \mathbb E\operatorname{Var}(Z\mid\mathcal U)
                       \ \le\ C X N .                              \tag{9}
$$
This quantifies the discarded score even though the long products themselves have already been treated by [the path estimate](../03-Conditional-prediction/YM4_Path_Covariance.md).

For a fixed Lie direction $b$ let $L_{x,b}$ denote the lifted vector field with $b$ in place of $\nabla_x g$ on that column only. Its divergence vanishes since its direction at each link omits that link. It differentiates functions of $U$ exactly as left multiplication in $U_x$ by $b$. Its integral curves are product geodesics. Indeed the prefix at step $r$ changes by left multiplication by $\exp(t(r-1)b/m_x)$, which leaves the transported direction fixed. This also works for a simultaneous tuple $b=(b_x)$. The flow and Haar change of variables give for $\bar J_U=-\log p(U\mid T_i)$ and $L_b=\sum_x L_{x,b_x}$,
$$
    \operatorname{Var}(L_b J_T\mid\mathcal U)
      =\mathbb E[\nabla^2 J_T(L_b,L_b)\mid\mathcal U]
                           -\nabla^2\bar J_U(b,b).
$$
Differentiate the density transported by the flow twice with $b$ fixed. Polarisation allows substitution of the realised $b_x=\nabla_x g$ afterwards. The divergence contribution $-\sum_x\Delta_x g$ is $\mathcal U$-measurable. In particular
$$
           P_{\mathcal U} Z=-\sum_x\Delta_x g+
                              \langle\nabla g,\nabla\bar J_U\rangle .
$$

The Hessian of $\bar J_U$ has operator norm $O(e^{-c i^2})$. In the product chord proof of [the path estimate](../03-Conditional-prediction/YM4_Path_Covariance.md#one-link-and-a-path), put one or two derivatives on an endpoint density in the convolution. Its second norm costs only a polynomial by the explicit chord formula and its integral is zero. The same mean-zero convolution bound gives $O(e^{-c i^2})$ for the first two derivatives of each product density. Products, the matrix of all slots and conversion to log derivatives cost at most $e^{C i}$ after using the joint density bounds. Conditional on preparations and other final draws, the private links are independent, and $T_i$ uses no private final draw. The uniform bounds therefore survive the mixture at fixed $T_i$. The Hessian term contributes $o(N)$ since $m_x$ is at most polynomial here.

For the remaining Hessian use the comparison in (3) applied to the vector itself. To avoid any derivatives of $g$ in this comparison, the score comparison also gives an entrywise Hessian comparison in first mean. Indeed for a score difference $r$ between window and full unselected laws, integrate $(D_e r)^2$ once against the actual full law given $S$. The second derivative of $r$ and the first score of that law are polynomially bounded in each specified slot by chord mixtures. Cauchy–Schwarz thus gives an exponentially small first mean for $D_e r$ from the second norm of $r$. The full slot count and the envelope are absorbed. The upper bound follows by the same regular Hessian row sums. For the lower bound the zero-row support gives $G\ge 2\|v\|^2$ from the two adjacent time differences alone, because $v_0=0$. Hence the mean Hessian lies between $c X N$ and $C X N$, proving (9).

At the [shorter columns](YM4_Relative_Orientation.md) of length comparable to $(\log i)^2$ neither the uniform product mixing used for $\bar J_U$ nor the same clearance for the interior score comparison is available. The exact flow identity continues to hold for a smooth conditional density with these column variables free. Estimate (9) is restricted to the long columns specified above.
