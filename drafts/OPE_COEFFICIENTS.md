# Calculating OPE coefficients

These calculations use the [coefficient convention](OPE_YM4.md#3-one-coefficient-system-for-every-truncation) and the [proposed RG estimate](OPE_RG_FUSION.md). Write $\rho$ for the dimensionless shrinking length, $u=1$, $d_G=\dim G$, and $\kappa_\pi=C_2(\pi)/d_G$ with W's normalised trace metric. Products below are identities after insertion into correlations with fixed separated spectators. The letter $O_{\rm sep}$ has precisely that meaning. The more general bounds are in (3)–(4) of the main note.

A different measurement shrinks the reflection margin with the cluster. For that case see the [all-weight formula in scaling coordinates](OPE_UV_COEFFICIENTS.md) and the [joint moment calculation](OPE_UV_MOMENTS.md). The weight-four fraction there uses the signed areas after mapping the half-space to the ball. The fixed-reference calculation below uses the original area tensor.

For all fixed output weights the [fixed-witness limit](OPE_FIXED_WITNESS_LIMIT.md) identifies the leading coefficient in the running coordinates, assuming the additional comparison estimates there. The [comparison of running bases](OPE_RUNNING_BASIS.md#4-compatibility-of-the-two-weight-four-matrices) relates the weight-four block to $T_Q$ of (2).

## 1. A single Wilson loop

Let $\mathcal L_C$ denote a fixed template at side $\rho=h_Q$ divided by its mean on $T_0$. In the orthogonal convention its identity coefficient is **exactly one**. Write $s_I(C)=\oint_C x_\mu\,{\rm d}x_\nu$ for $I=(\mu,\nu)$, $\mu<\nu$, in template units and $S_C=s(C)s(C)^t$. Let $\Phi_4$ be the column of the 21 weight-four fields orthogonal to one. This dimension follows from simplicity and the six curvature components. Put
$$
 c_4(C,Q)_a=S^{(0)}((\Theta\Phi_{4,a})(u e)\,\mathcal L_C).
$$
For every $\epsilon>0$,
$$
 \mathcal L_C=1+\Phi_4^t c_4(C,Q)+O_{\rm sep}(\rho^{5-\epsilon}).
 \tag{1}
$$
We use the matrix space $\mathcal V=\operatorname{Sym}(\mathbb R^6)$ in the convention of [P, lines 692–704](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L692). There is a common invertible linear map $T_Q$ from $\mathcal V$ to the weight-four coefficient space such that
$$
 \rho^{-4}T_Q^{-1}c_4(C,Q)
       =-\frac{\kappa_\pi}{2}S_C+o(1),\qquad
 \|T_Q\|+\|T_Q^{-1}\|\le C_\epsilon\rho^{-\epsilon}.
 \tag{2}
$$
The same map applies to any fixed finite list calibrated on the same closure grid and scalar history. For a complex character the displayed leading expression is real. The formula with $T_Q^{-1}$ specifies the location of the error even if the condition number of $T_Q$ grows. In (1) it is the **exact** $c_4$ which gives the power remainder. Replacing $c_4$ by its leading symbol need not preserve that remainder.

### Derivation

Choose a common closure $q=Q+c$ as in [the RG note](OPE_RG_FUSION.md#1-geometry-and-units). Work modulo constants for the weight-four calculation. The isolated mark $H_C$ has bounded norm there and its constant-curvature reading satisfies
$$
 \pi_4 H_C=-\frac{\kappa_\pi}{2}L^{4c}S_C+o(1)
 \tag{3}
$$
in the successive cutoff and small-size limits by [P, lines 825–843](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L825) and its reference-mean comparison. At weights through four this is the only nonconstant physical reading. Let $B_{q,K}$ map coefficients of $\Phi_4$ to the quadratic readings of their propagated microscopic representatives at $q$.

To bound $B_{q,K}$, descend on the polynomial section from $q$ to a fixed $f$. Modulo constants its one-step physical map is $M^{-4}(1+E_j)$ with $E_j\to0$ at fine grid indices on the common part. Indeed the deterministic leading map is exactly $M^{-4}$ on affine curvature, the zero-reading part has no deterministic projection to it, and the section has bounded slope. See [P, Sections 5.2–5.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L714) or the degree-two row in [Section 7.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1071). The statement is used on $f\leq j\leq q$ with the microscopic cutoff sufficiently late at each $q$. Constants evolve separately and cannot feed this row. The map at $f$ and its inverse on the quotient are bounded by the exterior comparison. Multiplying the factors from $q$ down, and bounding the norms of both $1+E_j$ and their inverses, gives
$$
 \|h_q^4 B_{q,K}\|+\|h_q^{-4}B_{q,K}^{-1}\|\le C_\epsilon h_q^{-\epsilon}.
 \tag{4}
$$
Indeed the log cost after factoring out the fourth power is $o(q)$ by splitting off any fixed initial range near $f$. These bounds are for sufficiently late $K$ at fixed $q$.

Write $v_{4,K}$ for the weight-four part of the end match. Its reading at the **start** is $B_{q,K}v_{4,K}$. The backward sum in Section 5 of the RG note has size $o(1)$ in its weight-four coordinate at that start. For each fixed number of first steps the physical error $t_i$ in that coordinate is $o(1)$ because the deterministic projection of a zero-reading term vanishes. The remaining summands are dominated by $C b_1(a_1 b_1)^i$, independently of the number of steps. Hence
$$
 B_{q,K}v_{4,K}=\pi_4 H_C+o(1).
$$
Replacing $v_{4,K}$ by $c_4(C,Q)$ in this equality costs $o(1)$ by [the witness estimate (8)](OPE_YM4.md#4-deducing-the-ope-from-the-local-estimate) at $D=4$ and (4), taking both losses smaller than $1/2$. This argument uses only the second, approximation part of P (24.4).

For each $Q$ choose any cluster value of $h_q^{-4} B_{q,K}^{-1}$ as $K\to\infty$. By (4) it is invertible with the same bounds. This gives (2) because $h_q^4L^{4c}=\rho^4$. There is a purely physical choice when the 21 templates $C_i$ of [P, lines 3500–3518](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3500) are admitted. Define $T_Q$ on the basis $-\kappa_\pi S_{C_i}/2$ by the measured vectors $\rho^{-4}c_4(C_i,Q)$. Relative to the preceding map this multiplies it on the right by $1+o(1)$, so it gives the same assertions. In either construction $c_4$ itself was specified uniquely by the reference correlations.

For a square in plane $I$, $S_C=e_I e_I^t$. Thus every nonzero projected area gives a weight-four vector of size $\rho^{4+o(1)}$ in norm. A zero projected area only removes the displayed leading term in (2). In particular (2) gives no justification for dropping the full weight-four contribution of such a shape. For W's original divided loop multiply (1) by the scalar $m_C(Q)$, including its identity term.

### First orientation-odd channel

In the defining representation of $SU(N)$, $N\geq3$, charge conjugation sends a complex loop to its conjugate. Suppose the Wilson action uses the defining embedding and the physical point scheme through weight five is chosen equivariantly for this involution, or use the invariant **span** of the full column. The latter suffices because all bare labels through five are constants and bilinears of covariant jets, with colour metric as their only contraction. Their stencils built using the defining projection are charge even. Thus the imaginary part of $\mathcal L_C$ pairs to zero against every witness through weight five. By (3) of the main note,
$$
 \operatorname{Im}\mathcal L_C=O_{\rm sep}(\rho^{6-\epsilon}).
$$
The first allowed weights include the cubic $\operatorname{Im}\operatorname{tr}(F_{12}^3)$. This is a selection rule, not a nonvanishing assertion for every shape. Indeed for $SU(2)$ the fundamental trace is real identically. For a comparison with the other charge argument see [the planar note](POLYNOMIAL_PLANAR_COMPARISON.md#2-testing-the-same-symmetry-in-pure-yangmills-theory).

## 2. Two shrinking loops

At fixed template separation the identity coefficient of a product is
$$
 C^0_{\mathcal L_1\mathcal L_2}
   =1+\operatorname{Cov}_{T_0}(\mathcal L_1,\mathcal L_2).
$$
In particular the OPE of the joint product reads
$$
 \mathcal L_1\mathcal L_2
   = C^0_{\mathcal L_1\mathcal L_2}\,1
    +\sum_{d=4}^D\Phi_d^t C^d_{\mathcal L_1\mathcal L_2}
    +O_{\rm sep}(\rho^{D+1-\epsilon}).
 \tag{5}
$$
It would be wrong to multiply the two single-loop OPEs while ignoring the distance dependence of their errors.

For a more explicit identity coefficient take the two unit squares $S_1,S_2$ of [P, Section 11](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1481), including the separation condition on their fillings, and let $w_i$ be the real part of W's divided insertion at scale $h_Q$. Put $\nu=2c\log L$ as in I and $m_i=S^{(0)}(w_i)$. Then
$$
 S^{(0)}(w_1w_2)-m_1m_2
     =\frac{d_G\kappa_{\pi_1}\kappa_{\pi_2}}{2(\nu Q)^2}
          K_{12}^2+o(Q^{-2}),
 \qquad K_{12}=\int_{S_1}\int_{S_2}D_{I_1 I_2}(z-z')\,{\rm d}^2z'\,{\rm d}^2z .
 \tag{6}
$$
To pass from P's periodic infinite-volume formula to the reference torus, apply (3) of the main note through $D=3$ to both loops together and to each separately. The only output is the identity. Consequently all three moments differ between $S$ and $S^{(0)}$ by $O_\epsilon(\rho^{4-\epsilon})$, using the bounded one-loop factors. This is $o(Q^{-2})$. In $S$ the assertion is [P, lines 1624–1628](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1624) after undoing the two centring factors. For reference-divided real insertions divide by $m_1m_2$ when the reference means are real. The coefficient is nonzero for parallel equal squares separated normally since $K_{12}=k(s)>0$ by [I, line 913](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L913).

In particular for $U_i=-2\nu Q(w_i-m_i)/\kappa_{\pi_i}$ the coefficient of the identity in $U_1 U_2$ tends to $2d_G K_{12}^2$. For three such centred squares the corresponding limit is $8d_G K_{12}K_{23}K_{31}$. The logarithmic factors are absorbed by arbitrarily small power losses. The known short-distance contraction is thereby identified with one actual coefficient of the interacting expansion.

## 3. Polynomial products and the order of the singularity

For homogeneous input labels $A,B$ of weights $a,b$ the first terms in the basis of (5) of the main note are
$$
 \begin{aligned}
 F_A(x+z)F_B(x)
   &=S^{(0)}(F_A(z)F_B(0))\,1\\
   &\quad+\sum_{d=4}^D\sum_{\lambda}
        S^{(0)}((\Theta\Phi_{d,\lambda})(ue)F_A(z)F_B(0))
        \,\Phi_{d,\lambda}(x)
   +O_{\rm sep}(|z|^{D+1-a-b-\epsilon}).
 \end{aligned}
 \tag{7}
$$
This formula includes the double and single contraction channels for the bilinears. It does not set the interacting three-point coefficients equal to free Wick contractions. For two energies, for example, the identity bound is $O(|z|^{-8-\epsilon})$, the weight-four coefficients are $O(|z|^{-4-\epsilon})$ and truncation through weight eight gives a remainder tending to zero. The weight-eight part is a whole space of local fields, including derivatives. A pointwise product at $z=0$ does not follow.

### A lower bound using the reflected Gram matrix

The leading power of the identity coefficient is sharp for reflected pairs. Let $A$ be a fixed real physical label, possibly inhomogeneous, of highest nonzero reduced weight $a>0$. For $0<t<u$ set
$$
 g_A(t)= S^{(0)}((\Theta F_A)(te)F_A(0)).
$$
The same argument works after centring on $T_0$. The proposed bounds, for each $\epsilon>0$ and all sufficiently small $t$, are
$$
 c_{A,\epsilon}\, t^{-2a+\epsilon}
       \le g_A(t)\le C_{A,\epsilon}\,t^{-2a-\epsilon}.
 \tag{8}
$$
The upper bound follows from [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2154). Here is the additional argument for the lower bound. Positive definiteness at one physical separation alone would be insufficient.

Fix the full microscopic span through $a$ and take the basis $\widetilde F_{p,K}$ of [P, Sections 13.2–13.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1887), with constant one appended. In P's notation the column of weight $w$ is $r_p^w F_{p,K}(P)$, where $r_p$ is an integer comparable to $(\log p)^4$. Choose $r_p$ by rounding $(\log p)^4$ and use the common grids $p$ at spacing $n$. At $t_p=r_p h_p$ its reflected matrix is bounded below by $c\,1$ for large $p$ and late $K$ at fixed $p$. Indeed P's [equation (13.4)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1927) gives the strictly positive free pairing on the nonconstant columns with means tending to zero. The constant restores the remaining one-dimensional block. These are physical lattice observables even though their coefficients are measured by an auxiliary calculation.

At grid $p$ the cover norm of this basis costs at most $p^{C_a}$ per unit vector. This follows from the bounded fluctuation norm, $g^{-N_*}$ and the factors $r_p^w$ in [P, lines 1893–1899 and 1942](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1893). Above that grid the ordinary inverse bounds of the section give an additional fixed geometric factor per step. Apply [the RG note, Sections 5–6](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d) with output bound $a-1$ to one of these observables, taking the joining grid to be $p$. There is no internal grouping in this application. Use the original controls through $p$ and those for the smaller output bound afterwards, on the same scalar history. The single discrepancy and separated copies at $p$ have the estimates of P, Sections 5.4 and 7.4 with the stated polynomial initial price. The product with the corresponding earlier inverse bounds is allowed in the proof of (10) there, since the reflected separations in grid $p$ grow like $1/h_p$. Hence at fixed cell size the error of the match to weight at most $a-1$ is bounded by
$$
 C_\zeta p^{C_a}h_p^{a-\zeta}.
 \tag{9}
$$

There is a detail because the coefficients of the fields just used depend on $K$. Write $\widetilde F_{p,K}=\Phi_K Z_{p,K}$ in the orthogonal physical basis through $a$, interpreted as maps on column vectors. Both columns span the same microscopic space by P, Section 13.5. At fixed $p$ the two change-of-basis norms are bounded uniformly at late $K$ by [P, line 1899](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1899) and the simultaneous change of basis. Use the finite-cutoff Gram matrix of **all** the fixed tests through $a$, whose inverse is uniformly bounded by convergence to (5) of the main note. A linear combination of these rows extracts any specified coordinate of exact weight $a$ and annihilates the lower microscopic span exactly. Apply it to (9). With $P_a$ now the coordinate projection onto that grade, this gives
$$
 \|P_a Z_{p,K}\|\leq C_\zeta p^{C_a}h_p^{a-\zeta}.
 \tag{10}
$$
No convergence of $Z_{p,K}$ is required. In particular, testing against a continuum row without first cancelling its finite-cutoff lower entries would be unjustified.

Let $v$ be the fixed coordinates of $A$. For $v=Z_{p,K}z$ we have
$$
 \|z\|\geq \frac{\|P_a v\|}{C_\zeta p^{C_a}h_p^{a-\zeta}} .
$$
By coercivity at $t_p$ its squared norm times $c$ is a lower bound for the reflected moment of $A$. Pass first to the continuum at each fixed $p$. Absorb the powers of $p$ and $\log p$ into an arbitrarily small further loss, taking $2\zeta<\epsilon$. This proves the lower bound at $t_p$.

Finally $g_A$ is positive and log convex on $(0,2u)$ by the midpoint inequality and continuity. At $t_p$ it eventually exceeds $g_A(u)$, so convexity of $\log g_A$ gives $g_A(t)\geq g_A(t_p)$ for $0<t\leq t_p$. Consecutive $t_p$ in the progression have bounded ratio. This proves (8) throughout the small interval. Subtracting a constant from $A$ leaves its projection onto weight $a$ unchanged. In particular the identity coefficient of the centred reflected energy pair is $t^{-8+o(1)}$ in logarithmic order. The [regular variation argument](OPE_RUNNING_BASIS.md#2-the-sharp-ratio-for-a-fixed-physical-polynomial) gives the limit of the ratio at any two fixed relative scales, under the fixed-window Gram comparison. It leaves the slowly varying multiplier undetermined.

There is a consequence for volume dependence. Use (3) of the main note at $D=3$ on this reflected pair with no additional spectators. The unit is the only output. Hence at any permitted period, and in every common periodic limit, the reflected moment differs from $g_A(t)$ by $O_\eta(t^{4-2a-\eta})$. Divide by the lower bound in (8) with a second small loss. The ratio to $g_A(t)$ tends to one, with error $O_\epsilon(t^{4-\epsilon})$. For the connected moment the change of the product of the means is bounded, so the same relative estimate holds since $a\ge4$. This concerns a common field prescription on all periods.

## 4. A mixed coefficient

Place a reference-divided square at scale $\rho$ and a point of weight $a$ at $x+\rho z$, with $z$ at fixed positive distance from the square. The identity coefficient is
$$
 S^{(0)}\big(\mathcal L_C\, F_A(\rho z)\big).
$$
If $F_A$ has been centred on $T_0$ it is the mixed covariance. The remaining weights have coefficient bounds $\rho^{d-a-\epsilon}$. With the energy, retaining the identity and the 21 weight-four channels therefore gives a vanishing error $O_{\rm sep}(\rho^{1-\epsilon})$. Even though the loop alone has identity coefficient one, its covariance with the nearby point cannot be dropped by multiplying the separated single-loop expansion term by term.

When the point is instead at $x+R z$ with $\rho\ll R$, the two single-scale expansions can be compared by [the factorisation estimate](OPE_YM4.md#5-successive-expansions-and-their-limits). For example, for the centred energy $F_E$ and through inner weight four,
$$
 \begin{aligned}
 S^{(0)}(\mathcal L_C\,F_E(Rz))
   &= \sum_a c_4(C,Q)_a\, S^{(0)}(\Phi_{4,a}(0) F_E(Rz)) \\
   &\quad + O\left(\rho^{-\epsilon} R^{-4-\epsilon}
                              (\rho/R)^5\right).
 \end{aligned}
$$
The constant term vanishes by centring and there is no field of weight one, two or three. At comparable scales the error need not be smaller than the sum. Equation (6) of the main note then measures the joint coefficient directly.

## 5. A nonzero mixed limit at two scales

The [output-weight estimate](OPE_FACTORISATION.md#1-the-estimate) can be tested on an outer field of arbitrarily high weight without leaving a large inverse power of its distance in the error. Work in the orthogonal basis at $T_0$. Write $a=d_b$ and take another basis field $\Phi_i$ of the **same** weight $a$. Place it at $R z$ with $z$ in a compact annulus about zero. Let $\rho=R^\gamma$, $\gamma>1$, taking the appropriate native sequence for any loops.

First take the two centred rescaled squares of Section 2, with separation fixed in their own units. Put $X_\rho=U_1 U_2$. In the first expansion through $D=3$ only the unit occurs. Hence
$$
 C^b_{X_\rho\Phi_i(Rz);0}
   = C^0_{X_\rho}\,S^{(0)}((\Theta\Phi_b)(ue)\Phi_i(Rz))
     +O_\epsilon\!\left(\rho^{-\epsilon}R^{-\epsilon}
                                      (\rho/R)^4\right).
$$
Here (2) of the factorisation note is applied to each of the four terms in the centred product. The factors $Q^2$ are absorbed by using a smaller loss, since $\rho=L^{-Q}$. The factor $R^a$ for the output cancels the entire outer input cost $R^{-a}$. Choosing $\epsilon<4(\gamma-1)/(\gamma+1)$ and using continuity at the reference separation gives
$$
 \lim_{\rho=R^\gamma\downarrow0} C^b_{U_1 U_2\Phi_i(Rz);0}
       =2d_G K_{12}^{\,2}\delta_{bi}.
 \tag{11}
$$
For parallel normally separated squares and $i=b$ this is strictly positive. In particular $\gamma$ can be arbitrarily close to one at each fixed output weight. The estimate which treats the last witness as a bounded spectator without using its weight would leave the unwanted factor $R^{-a}$.

There is a point-field version. For a fixed nonconstant real field $A$ of highest weight $d$ put
$$
 X_\rho=\frac{(\Theta F_A)(\rho e)F_A(0)}{g_A(\rho)} .
$$
Its identity coefficient is one exactly. By (8) the reciprocal denominator costs at most $C_\eta \rho^{2d-\eta}$. Thus for $d_i=d_b$,
$$
 C^b_{X_\rho\Phi_i(Rz);0}
   =S^{(0)}((\Theta\Phi_b)(ue)\Phi_i(Rz))
      +O_\epsilon\!\left(\rho^{-\epsilon}R^{-\epsilon}(\rho/R)^4\right)
   \longrightarrow \delta_{bi}.
 \tag{12}
$$
Use smaller losses in the two estimates before multiplying them. This argument includes a field with lower-weight mixing by expansion of its fixed finite list of components.

Finally, if the outer group is itself a pair of centred rescaled squares $V_1,V_2$ at scale $R$ satisfying the hypotheses of Section 2 with kernel $K'_{12}$, (2) of the factorisation note at output zero gives
$$
 \lim_{\substack{R\downarrow0\\\rho\asymp R^\gamma}} S^{(0)}(U_1U_2 V_1V_2)
       =4d_G^2 K_{12}^2 (K'_{12})^2.
 \tag{13}
$$
Here take native scales with $\rho\asymp R^\gamma$ if necessary, so both patterns are available. Keep all the outer curves a distance comparable to $R$ from zero. The estimate controls the covariance of the **two products** by the same fourth-power ratio with small losses. This covariance is different from the four-entry cumulant. No convergence rate for the approach of either separate two-loop coefficient to its limiting constant has been used.
