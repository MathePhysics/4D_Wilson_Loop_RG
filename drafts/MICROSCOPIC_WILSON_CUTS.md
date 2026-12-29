# Cutting an adjoint Wilson loop with two plaquettes

This is a microscopic argument for the Wilson construction in four dimensions. The two plaquettes in the title replace **one** bond. At two cuts the resulting colour contraction is the product of two separately gauge-invariant scalars. The main issue is the perimeter divisor. A small absolute error for the bare trace would not suffice.

Use the [original measure and coupling](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84), with $\beta=g_0^{-2}$ and lattice spacing $h=uL^{-K}$. Put $D=\dim G$ and equip the compact real Lie algebra $\mathfrak g$ with the inner product from the normalised real matrix trace. Thus the action per plaquette is $\beta\|1-U_p\|^2/2$ and the quadratic form at the identity in scaled variables is $\|\mathrm d z\|^2/2$, where $\mathrm d$ denotes the oriented lattice curl. Use the orthogonal action $\operatorname{Ad}$ on $\mathfrak g$ and its complexification for analytic estimates. The complex adjoint representation is irreducible for the compact connected simple groups here.

## The two readings

Take an admitted fixed spatial adjoint loop, with the prescribed physical divisor, in the [straight comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2409). We give the construction on straight coordinate segments of a native loop. Mark a fixed finite number of bonds in these segments, mutually separated and away from the corners in physical units as $K$ varies. One can take the two bonds crossing a plane cutting a rectangle. For a marked oriented bond $e=(v,w)$ take two unit lattice plaquettes with positive orientation in the two remaining spatial directions. Base them at $v$ and $w$, respectively, using the same two tangential offsets. They do not use $e$. Put
$$
        F_p=\operatorname{pr}_{\mathfrak g}(U_p-1),\qquad
        B_e=F_{p_v}F_{p_w}^{\,t}.
$$
The projection is the real orthogonal one and the transpose uses the chosen inner product. Both $B_e$ and $\operatorname{Ad}U_e$ transform by the adjoint gauge at $v$ on the left and its inverse at $w$ on the right. Use the transpose on reversal.

Write $I_K$ for the physically divided insertion with normalised trace $\operatorname{Tr}_{\mathfrak g}/D$. For a subset $S$ of the marked bonds write $I_K[S]$ for the same expression with the matrix at $e\in S$ replaced by $B_e$. In particular the denominator has not been changed. The strictly positive number needed below is
$$
     \kappa=\int_{[-\pi,\pi]^4}
           \cos(k_1)\,
       \frac{\lambda_2+\lambda_3}
            {\lambda_0+\lambda_1+\lambda_2+\lambda_3}
              \frac{d^4k}{(2\pi)^4},\qquad
         \lambda_j=2-2\cos k_j .                                 \tag{1}
$$
Use direction 1 for the marked bond. For $A=\lambda_0+\lambda_2+\lambda_3>0$ the first cosine coefficient of $(A+2-2\cos k_1)^{-1}$ is positive. Expand in $2\cos k_1/(A+2)$ and use the first odd power. This proves the assertion after integration. No choice of a fundamental representation enters (1).

**Theorem 1.** Use the reflected cell norm $Q_K$ and the fixed compatible quotient of [the localisation note](MICROSCOPIC_WILSON_LOCALISATION.md#statement). For any fixed selection $S$ as above,
$$
           Q_K\left((\beta/\kappa)^{|S|} I_K[S]-I_K\right)
                                                 \longrightarrow0 .
                                                                    \tag{2}
$$
The same replacement holds in expectations against a fixed separated admissible list of divided insertions on a fixed compatible quotient. Use disjoint reflected copies of the marks in (2). All limits concerning the straight comparison are along its compatible cutoffs.

For example, in cyclic order write the original product as $U_{e_1}U(P)U_{e_2}U(Q)$, where the two complementary paths lie on opposite sides. Its replacement before the common physical divisor and the scalar $(\beta/\kappa)^2$ is exactly
$$
       \frac{1}{D}
        \big(F_{p_{w_1}}^t\operatorname{Ad}U(P) F_{p_{v_2}}\big)
        \big(F_{p_{w_2}}^t\operatorname{Ad}U(Q) F_{p_{v_1}}\big).
                                                                    \tag{3}
$$
Each parenthesis is gauge invariant on its own side. The tangential plaquettes do not cross the plane. Neither the replacement of the bond by zero nor averaging a lone free colour index would give (3).

## A local variation of the marked product

Replace the indicated bond matrices in their original slots by
$$
                   \operatorname{Ad}U_e+\tau_e B_e .               \tag{4}
$$
Treat the finitely many $\tau_e$ as independent parameters. Use the actual normalised transitions and the unmodified scalar history. Write $\mathcal W_K(\tau)$ for the **bare** product of normalised traces of the list and $D_K(\tau)$ for the product of the straight auxiliary division factors through a fixed sufficiently fine terminal grid. For the proof of (2) the list can include all sixteen copies. Terminal intervals can be chosen so no single terminal bin or adjacent pair sees more than one marked bond anywhere in its preimage. This remains true at every earlier grid. Use the [whole-bin restriction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327), including the prescribed end connectors. Consequently
$$
          D_K(\tau)/D_K(0)=\prod_e d_{K,e}(\tau_e),
             \qquad d_{K,e}(0)=1 .
                                                                    \tag{5}
$$
This assertion is about the scalar factors extracted at identity. There is no independence assumption on the joint Wilson integral.

### Checking the extra terms at the first step

The variation is a bounded analytic perturbation at a fixed number of singleton positions. The physical real function $F_p$ extends in the charts by writing the real trace pairing against a skew-Hermitian basis using $U_p$ and $U_p^{-1}$. Its norm and all fixed chart derivatives are uniformly bounded on reduced charts. The extra plaquette paths add a bounded number of links within bounded distance of the slot, with unchanged endpoints. Repeated link arguments are identified. Enlargement of a support and the multiplicity at one old cell cost fixed constants. For the first step take a small parameter disk after fixing $M$. This keeps (A1) in the enlarged ball. The common displacement and contact expansion uses the same slots, gauges, masks and support charges. In particular the real-link derivatives of the extra finite product use the same product Cauchy bounds as the ordinary first connectors.

At deterministic filling, remove the varied position and treat the two remaining runs by [the arbitrary-gap bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3303). Insert the new finite factor and the same connectors in this gap. On a weak patch it agrees with the original transport at flat input. In fact $B_e$ has zero value and zero first variation there, so its cost as a perturbation of a complete bin after the fixed top preparation is $O_M(|\tau_e|)$. The endpoint changes are the same on the two terms. On missing patches use the original extension for the bare word and zero for the perturbation, retaining the determining tests and the usual compensation. No large factor per microscopic link occurs. The unperturbed reference ball has strict slack in [the first complete filling](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3314), so the varied first output lies in that ball on a smaller fixed disk. All later steps use exactly the ordinary singleton and correction iteration. The flat singleton remains one and its perturbation has the three prepared jet identities, by endpoint covariance and [preparation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3252).

### Two different estimates for the variations

Let $N$ be the number of steps to the fixed stop. Put
$$
           J_K(\tau)=\frac{\mathbb E_K\,\mathcal W_K(\tau)}
                                      {D_K(\tau)},\qquad
           \lambda_{K,e}=\partial_{\tau_e}\log D_K(0).
$$
All logarithmic derivatives are at the unperturbed factors. With $q<1$ fixed, for each nonempty set $T$ of distinct marked bonds,
$$
                  |\partial_T J_K(0)|\leq C_T q^N .              \tag{6}
$$
Indeed the change to the first output is bounded on a fixed polydisk and the remaining [two-input contraction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3372) compares the varied and original data on the same history. The fixed-stop mass and Lipschitz evaluation give the estimate on the difference of the divided expectations. The numerical inversions remain analytic on a smaller polydisk by their lower bounds. Apply Cauchy's formula. This argument differentiates the marked numerator and its own auxiliary factors together.

Let $\lambda^{[b]}_{K,e}$ be the corresponding log derivative through just the first $b$ steps from the bare input. We need a stronger tail estimate than (6) for the scalar derivative. There are $q_*<1$ and $C$ such that
$$
        \limsup_{K\to\infty}\ \beta
          |\lambda_{K,e}-\lambda^{[b]}_{K,e}|\leq C q_*^{\,b}.
                                                                    \tag{7}
$$
We give the details because a bound of order $q_*^b$ **before** multiplication by $\beta$ would not suffice.

For a small fixed $c_0>0$ the first $\lfloor c_0 K\rfloor$ strengths are at least $\beta/2$, using the [bare window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L94) and the [bounded step increments](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2239). On that prefix use the marked changes at a radius $D_0\log(2+\beta)$ as in [Lemma 3 of the localisation note](MICROSCOPIC_WILSON_LOCALISATION.md#from-the-logarithm-to-each-actual-divisor). There is no change of the physical coefficients. The perturbations in (4) can be included in the proof of Lemma 2 there because the additional links, charts and derivatives have fixed first-step bounds. Write $s_j$ for the deterministic singleton reference and $w_j$ for the remaining weighted ladder list after $j$ steps, with norm $W_j$. On this prefix
$$
    W_j\leq C/\beta,\qquad
    \|\partial_e s_j\|\leq C q_0^{j-1},\qquad
    \|\partial_e w_{j+1}\|
       \leq (q_1+C/\beta)\|\partial_e w_j\|
                    +(C/\beta)\|\partial_e s_j\| .
$$
Here $q_0,q_1<1$ and $\|\partial_e w_1\|\leq C/\beta$. The reference is iterated independently of the errors. For the last inequality differentiate each deterministic difference of partial sums in the ladder. A derivative on its common reference is bounded by the second derivative times the size of the increment, hence by $C W_j$. Derivatives on the increments use the weighted contraction. The bottom error and its derivative cost $C/\beta$ by (2) of the localisation note. Thus $\|\partial_e w_j\|\leq C\beta^{-1}q_*^{j-1}$ on increasing $q_*$ strictly below one.

The deterministic identity factors are identically one along the varied singleton reference. Hence their log derivatives along that reference vanish. Bounded second derivatives of packing and the $C/\beta$ bound on the source derivative now bound the derivative at step $j+1$ by
$$
            C\big(\|\partial_e w_j\|
                      +\beta^{-1}\|\partial_e s_j\|\big).
$$
At the initial step only the source contributes, at cost $C/\beta$. There are at most three terms per step, one bin and its two incident joins, by (5). For the later portion of the history compute the very same factors with a fixed admissible marked radius **throughout**. The ordinary derivative contraction bounds the remaining sum by $C q^{\lfloor c_0K\rfloor-1}$. Independence of the radii follows from the exact corrections on each selection as in [the source proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411), including (4). This proves (7).

## Computing the early part in the original Wilson integral

Keep $b$ fixed in this section. Write $m_b=LM^b$ for the linear ratio to the output of the first $b$ steps, including the exceptional first ratio $LM$. Condition the output of that history to be the identity. All conditional integrals at a specified field mean the ratio using the positive density there. The marked slot is contained in a bin $a$ on this grid. Use $a_-,a_+$ for its two neighbours. For an interval or a consecutive pair $I$ write $A_I(\tau)$ for the conditional normalised trace of the **open** input word over its preimage with both prescribed end connectors. At identity the two retained frames may be identified and the matrix before the trace is scalar by simultaneous conjugation. By [the undivided interval and join formula](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L622),
$$
       \lambda^{[b]}_{K,e}=
         \frac{A'_{a_-a}}{A_{a_-a}}+
         \frac{A'_{aa_+}}{A_{aa_+}}-
         \frac{A'_a}{A_a} .                                     \tag{8}
$$
The prime denotes variation of the marked slot at zero. Earlier open-end connectors cancel in pairs inside the preimage. The minus sign in (8) matters.

### A quotient for this computation only

For the three ratios in (8) use an auxiliary periodic cube of fine side $n=m_b P_K$ in lattice units with $P_K$ a compatible integer of order $(1+\log\beta)^2$, rounding upwards through compatible powers. Here $P_K$ counts sites in one direction of the $b$-th output. Use the same cover history. The error in $\lambda^{[b]}_{K,e}$ is $O_b(e^{-c_b P_K})=o(\beta^{-1})$. Indeed [period comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) applies on the enlarged ball of the variation. The added finite path tests have identical lifts. Reduce the support exponent as there and differentiate by a Cauchy circle about zero. At most $3b$ individual factors occur. Equivalently one can compare their logarithmic derivatives before forming (8). This small quotient is used only for these short preimages. No whole macroscopic loop has been placed on it.

### Conditional quadratic limit

We identify the leading fluctuation in (8). This calculation uses the original conditional kernels. In particular one cannot discard the conditioning and simply assign the unconditional free covariance.

Integrate the microscopic Wilson field and the $b-1$ intermediate link fields. The last field is fixed to identity. Sum the local choices with their conditional probabilities. The link normalisers in the [noisy projection](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) are constant under Haar translation and cancel in the quotient. What remains in the negative exponential is the microscopic action and for each transition its own squared chord cost from its deterministic drift centre, multiplied by its strength divided by twice its noise time. All these costs are nonnegative. At fixed $b$ the strengths divided by $\beta$ are bounded above and below. The finite set of noise times is fixed and positive.

Gauge fix the fine links on a forest, one tree to each retained vertex of the last grid, respecting the successive representative sites. The intermediate fields transform by the induced site gauges and the last gauges are fixed. The tree Haar variables integrate to one and all remaining link measures are Haar. To see this directly, disintegrate the original fine link variables by the tree gauges, then change the intermediate variables by those same induced gauges. Equivariance and the common endpoint convention preserve the full conditional integrand including the transported open ends. The forest can be taken inside the last cells, with paths of bounded length at fixed $b$.

Here are bounds for taking the quadratic limit on these growing quotients. Put $l=1+\log\beta$. There are $O_b(l^8)$ links in the integrations. After removal of the constant normalisers the denominator is at least $\exp(-C_b l^9)$ by restricting all links to distance $O_b(\beta^{-1/2})$ from identity. The deterministic projections and drifts are uniformly Lipschitz there. Thus one can restrict the total cost to $l^{20}$ with negligible relative error, including after multiplication by $\beta$. On this set every fine plaquette defect and every discrepancy from a drift centre is $O_b(\beta^{-1/2}l^{10})$.

For clarity we explain why the link charts are valid on this set. At any one of the fixed number of steps small input plaquette defects make all choices regular. In a local tree frame the projection differs from the transport between the two representatives by at most a fixed multiple of the maximum defect. This follows by filling the finitely many path discrepancies and using the regular mean at a common transport. The weak drift changes it by the same order, since its gradient vanishes on flat patches and has the [exponentially summable defect bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2506). The new plaquette defect is therefore bounded by a fixed multiple of the preceding maximum defect plus the chord error. Iterating gives the same order with a $b$-dependent constant at every step. Each final representative-to-representative transport differs from identity by this order. For a fine link in the forest frame, complete its two ends to their representatives. If they coincide use a filling, and if they differ compare with the corresponding final transport by a filling. The paths have bounded length at fixed $b$ and lift without winding on the auxiliary quotient. This bounds all fine links and hence all intermediate links in the induced frames by $C_b\beta^{-1/2}l^{10}$. The argument uses only the late weak branch and the finitely many actual projection rules.

Write $z_i$ for the remaining logarithms scaled by $\sqrt\beta$, inserting zeros on the fine tree. Let $Q_i$ be the derivative of the complete deterministic drift centre on transition $i$, $s_i$ its noise time and $x_i$ the strength multiplying the chord cost. With $z_b=0$ the Gaussian for the comparison has negative log density, up to its constant,
$$
 \frac12\|\mathrm d z_0\|^2+
       \frac12\sum_{i=0}^{b-1}\frac{x_i}{\beta s_i}
                               \|z_{i+1}-Q_i z_i\|^2 .            \tag{9}
$$
In particular the $Q_i$ include all changes of projection prescribed by the history. Taylor expansion in the foregoing charts has total error $O_b(\beta^{-1/2}l^{C_b})=o(1)$ including the variable Haar densities. The error times any fixed power of $l$ still vanishes. The regular derivative bounds used for this expansion come from the smooth compact projections, the [implicit drift](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1970) and the [summed chart bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2503). For the reverse truncation of (9) the linear version of the preceding path estimate bounds the maximum of the linear link variables by $C_b$ times the maximum curl and transition errors. This also follows by differentiating the estimate on a ray through zero. Thus (9) is positive definite and on the ellipsoid of cost at most $l^{20}/2$ its variables lie in the required charts with original cost at most $l^{20}$. The Gaussian tail there is negligible by the exponential moment of half its cost and the $O_b(l^8)$ dimension. The comparisons apply to each of the three finite words and to $\beta$ times its derivative. In the latter case the two plaquette projections vanish at identity, leaving a polynomial bound in $l$ after scaling.

Write $C_b^{\rm curl}$ for the covariance of $\mathrm d z_0$ in (9), with its dependence on $\beta$ and period understood. For a plaquette pair write $c_b(v,w)$ for $D^{-1}$ times the colour trace of its covariance block. On all three words the unperturbed $A_I(0)$ tends to one. A plaquette projection in (4) has first differential the curl in the chosen trace metric. At the reference all other transports and connectors are identity. Thus for each of the three words,
$$
                  \beta A'_I(0)=c_b(v,w)+o(1).
$$
This computation contracts the two colours in the transported open coefficient. It would be wrong to replace it by a product of two one-point averages. Equation (8) now gives
$$
                 \beta\lambda_{K,e}^{[b]}=c_b(v,w)+o(1)           \tag{10}
$$
uniformly in the placement modulo the fixed $b$-th grid.

## Recovering the covariance by changing the grid origin

Let $P$ denote the orthogonal projection onto the range of the fine lattice curl, including colour. The linear forest restriction does not change that range since a gradient can set the tree links to zero. In (9) integrate the intermediate variables for fixed $z_0$. Before the terminal constraint the recursion adds independent Gaussian noises of strictly positive variance. The cost of its final value being zero is a nonnegative quadratic form in $z_0$ of rank at most $4D P_K^4$, by the number of terminal link coordinates. Its Gaussian determinant is independent of $z_0$.

It follows that
$$
           0\leq P-C_b^{\rm curl}\leq P,\qquad
           \operatorname{rank}(P-C_b^{\rm curl})\leq4D P_K^4 .    \tag{11}
$$
Indeed use variables $(u,w)$ on the fine forest with $u=\mathrm d z_0$ in its range and $w$ on the remaining null space of the curl. The first form is $\|u\|^2/2$ and the added form is $\|Au+Bw\|^2/2$ after whitening. The full form is definite, so integrating $w$ leaves the additional precision $A^*(1-P_{\operatorname{ran}B})A$ on $u$. The difference between the identity and $(1+A^*(1-P_{\operatorname{ran} B})A)^{-1}$ is positive and has rank at most the dimension of the terminal observations.

The projection $P$ on the two equal orientations of (1) has symbol $(\lambda_2+\lambda_3)/\sum_j\lambda_j$ in each colour at nonzero momentum, with zero value at zero. This follows by projecting two-forms onto the image of wedging with $(e^{ik_j}-1)_j$. Its adjacent displacement coefficient tends to $\kappa$ by Riemann summation.

Translate the **auxiliary grid origin** by fine lattice vectors, keeping the physical insertion and measure fixed. Equivalently translate all readings by a common lattice vector on the translation-invariant quotient, including their end choices transported with them. The unmarked covariance in (11) repeats under translations by the final grid. This follows directly from the translation rules on the cover with the periodically repeated forest. In case of a fixed extra period in those rules, use that period in the average. For each of the two plaquette orientations the mean diagonal loss per colour under the translation average is at most $4/m_b^4$, by (11). Positivity bounds the absolute off-diagonal loss by the geometric mean of the two diagonal losses after the colour trace. For a list with $k$ marks one can therefore choose one common origin with
$$
                    \max_e |c_b(v_e,w_e)-\kappa|
                         \leq 4 k/m_b^4+o(1).                   \tag{12}
$$
Here $k$ counts the marks in all the copies being compared. Only shifts by $O_b(1)$ microscopic steps are needed. The original intervals may be cut at the transported positions using the endpoint convention. The short comparison is uniform on the resulting compact set of disjoint placements. In particular the ratio from auxiliary division back to physical division remains bounded independently of the chosen shift. The geometry of the physical cuts does not move.

## Substitution in the divided product

Let $s_K$ be the product of the original physical prefactors, including those on any accompanying list. Thus $|s_KD_K(0)|\leq C$ by the [short polygon comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1551). Differentiating
$$
     s_K\,\mathbb E_K\mathcal W_K(\tau)
           =s_K D_K(0) J_K(\tau)\prod_e d_{K,e}(\tau_e)
$$
once at each $e\in S$ gives
$$
       \beta^{|S|}s_K\,\mathbb E_K\mathcal W_K[S]
          =s_K D_K(0)\left(
             J_K(0)\prod_{e\in S}\beta\lambda_{K,e}
                          +O(\beta^{|S|}q^N)\right).              \tag{13}
$$
Here $\mathcal W_K[S]$ is the bare replacement. Each differentiated factor that lands on $J_K$ is bounded by (6). The scalar factors are uniformly bounded and the number of derivatives is fixed. The last error tends to zero since $N$ grows linearly in $K$ and $\beta=O(K)$.

Use (7), (10) and (12). At fixed $b$ take the upper limit in $K$. For the chosen origin the discrepancy from replacing every $\beta\lambda_{K,e}$ by $\kappa$ in the leading term of (13) is bounded by $C_k(q_*^b+m_b^{-4})$. The original expectations on the left and the unmodified $s_K D_K(0)J_K(0)$ are independent of the auxiliary origin. Send $b$ to infinity. This proves the assertion for expectations without dividing by the possibly zero expectation of an unmodified loop. Apply it term by term to the sixteen reflected differences. The limiting common term cancels by the alternating signs and the errors tend to zero, proving (2). $\square$

## Scope of the cutting calculation

The energy of the long line has been handled by following its **original** scalar division. In (13) the two powers $\sqrt\beta$ per bond come from its two colour readings. The factor $1/D$ in (3) occurs once for the original trace. If both readings were individually traced at a single free endpoint, the linear term would vanish. For a representation with nontrivial centre character, a single plaquette cannot provide that free endpoint, since its conjugation action is blind to a central site transformation.

The distance between the two sides in (2) is $h$. In particular (2) does not imply that a contour crossing a plane can be recovered from algebras with a positive physical clearance. The latter question requires the clearance to be fixed **before** taking $K$ to infinity. Also the scalar factors in (3) are gauge-invariant path readings with endpoint plaquettes. Identification of their limits with members of an assigned double-cone algebra is a separate issue. Neither point follows just from the reflected norm.
