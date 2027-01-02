# Local integration for the polynomial construction

This note records the two estimates needed in Sections 4 and 5 of [the polynomial paper](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex). The source is [Infinite Volume](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex), in particular the gap proof at lines 2840–2926, the absolute summation at lines 2928–3065, and the scalar substitution and adjustment at lines 3080–3216. The arguments here are relative to those inputs.

## A common decomposition for different strengths

For the output grid $j$ put $J=1+j$. The pressure estimate places the input strength $x$ strictly between $J^{31/32}$ and $J^{33/32}$ at sufficiently fine grids. Choose $y=J^{16/15}$. Use the displacement threshold $h=y^{-3/8}=J^{-2/5}$ and the collars $\lceil A_*\log(2+y)\rceil$ of the classical estimate at $y$. Keep the physical displacement $v$ as the integration variable. This fixes all decisions, including on partial selections. The scalar transition still has strength $x$.

For each compatible family of declarations use the real precision $H_0$ with the full mask and the grouped remainder $r_P$ per unit strength. With $z=\sqrt y\,v$, divide the comparison at $y$ by $y$. On the declared events, with unrestricted exterior coordinates, it gives
$$
\frac{1}{2} v^t H_0 v+\sum_P r_P(V_0,v)\geq a(\|v\|^2+n_B).
$$
The absolute chart-difference estimate at lines 2911–2919 gives
$$
\sum_P |r_P(V,v)-r_P(V_0,v)|\leq C_M\rho_0(\|v\|^2+n_B).
$$
The error from the whole collar is bounded by $C_M e^{-cN_c}(1+K_c)^4(n_B+h^{-2}\|v\|^2)$. Only the fixed-size flags enter the other error, and $b^2 n_b\leq 16\|v\|^2$. The absolute estimate is needed since a lower bound on the real part alone does not bound the imaginary part after multiplication by a complex parameter.

Minimise the real quadratic over the exterior of the retained coordinates $S$, keeping every declaration collar. The extension has norm at most $C_M\|v_S\|$ and all tests are unchanged. The precision becomes $D_S=((H_0^{-1})_{SS})^{-1}$. For $|\zeta-x|\leq c_0x$, choosing fixed chart and disc margins, we obtain
$$
\operatorname{Re}\left[\zeta\left(\frac{1}{2}v_S^tD_Sv_S+\sum_P r_P(V,v)\right)\right]
\geq c_M x(\|v_S\|^2+n_B).
$$

Integrate out unused variables of the normalised Gaussian before taking absolute values. The prefactor loss is at most $(1+c_0)^{\dim(S)/2}$ on the retained real coordinates. The determinant ratios in the connecting walks are unchanged. With $z=\sqrt{x}\,v$ for estimates, the quadratic walk loss is increased by at most $1+c_0$. The clipped cubic cost is at most $C xh^3\leq Cx^{-1/8}$. A displacement flag gains $e^{-c xh^2}$ with $xh^2\geq J^{1/6}$. The contact cost per flag in the exponent is at most $C_M(1+\log J)^9$. The reserve for output failures is supplied by the real gap. Old mandatory terms occur only at witnessed contacts, where their unweighted incidence sum suffices, and each singleton subtraction is counted inside the collar.

The three tree counts in I thus give the original bounds on the enlarged balls with a spare support exponent. The strength derivative of the small ordinary remainder costs $C x^{-9/8}$ by Cauchy's formula. At zero finite input take the derivative of the raw quotient minus the projected cover map. The short records cancel on the circles themselves. The remaining terms cost $C e^{-c l}x^{-9/8}$ in the strength derivative. At nonzero finite input integrate the list derivative along the finite correction, which has size $O(e^{-cMl})$ at the preceding step. The ordinary assignments multiply the full labelled discrepancy by the same projected factor. The two incidence bounds of I pay for one differentiated attachment from the outgoing label reserve. No derivative of the switch time is used.

## An insertion at a specified site

At fixed unmarked data perturb the incoming log coefficients by $tF$ with $F$ rooted at the chosen site. The incidence norm is bounded by the sum at this root. Take the coefficient of $t$ before extracting the actual failure set. The derivative is exactly one distinguished occurrence, by the product rule in the connected series. Its contribution vanishes on every support missing the projected root. The estimate at that one output cell therefore bounds the entire rooted sum. Cauchy on the enlarged raw coefficient ball suffices for the power $x^{-1/8}$.

For the sharper $g=x^{-1/2}$ bound, take a scalar slot with no endpoint matrices in the proof of (A2). Choose one owner per marked occurrence. The selected slots of any nonzero product are distinct and their owners have bounded multiplicity. Hence $\sup_v\sum_e\exp(-2s\,{\rm dist}(v,o(e)))<\infty$. This pays for repeated distinguished Gaussian coordinates at the same site. At a contact the distance from the assigned slot to the declaration is paid from the determining support. Counting slots within $C_s(1+\log(1/g))$ of the declaration gives the same logarithmic loss as in I. The remaining connected sums have unchanged kernels. Thus one marked occurrence has the factor $g$ after the deterministic reading is removed. A single occurrence may already contain several labels. Their separation is controlled by connected support, independently of this degree count.

For a deterministic reading of size $l$ the free block traversal starts at its fixed root. It encounters $O(1+l/M)$ blocks. The product Cauchy and polarisation bounds of I, lines 3117–3127 and 3283–3290, give at most $C_{M,i}b_A e^{k_i l/4}$ before any sum over translates. For each fixed derivative order $r$ the sum over active coordinates at an interior margin $\delta_0$ costs at most $r!(C_M(1+l)/\delta_0)^r$. Any fixed spare support exponent absorbs this polynomial. Auxiliary derivatives are taken only on the smoothed reading, by differentiating the probability kernels. The rough decisions remain real and fixed.

## Differences of two normalised families

For the application in Section 24.2 use the same scalar transition and the same linear choice of controls on both families. Let $\delta_\Gamma$ be the unscaled discrepancy between the actual incoming periodic mark and the projection of its cover family, measured before evaluating the mark. On the auxiliary cube of side $N_0\asymp(\log p)^2$, the discrepancy at the output is at most
$$
C\delta_\Gamma+C e^{-cN_0}\|F\|_{\rm lev}
$$
by the one-step period estimate. The same bound controls the use of the actual representative in the conditional integral. On passing inputs the discrepancy in the numerator is an insertion of supremum at most $C\delta_\Gamma$ against a positive submeasure of the denominator. On failing inputs the coefficient of the actual failure set gains $e^{-\lambda x}$ from the stored label weight. With the extensive constants removed the reciprocal stationary mass costs only $\exp(C(\log p)^C)$ at the output arguments used in interpolation. Thus the latter loss is absorbed by the failure weight. No reciprocal small mass multiplies the discrepancy on passing inputs.

With $J_g$ the scaled jet map and $\mathcal A$ the leading triangular map, interpolation gives
$$
\|J_g(T F)-\mathcal A J_g F\|
\le C p^{-c}\mathcal B(F)+ C p^C\delta_\Gamma .
$$
Apply this to the difference of the two sections at equal reading. Only the first term is small in proportion to the scaled distance of the sections. Bound the two incoming discrepancies separately from the inverse estimates up to the current step. Their sum, even after multiplying by $p^C$, is at most $C\exp(-c(\log q)^2+C_{A_0}\log q)$. The normalisation at the next step costs a bounded projection and an inverse of norm at most $b_1$. The resulting contraction after $\lceil A_0\log q\rceil$ steps beats $g^{-N_*}$ once $A_0|\log\theta|>N_*/2$, using the contraction factor actually obtained in the scaled norm.
