# The energy–momentum tensor and the trace anomaly in YM₄

## Place among the manuscripts

Both questions fit in one companion paper, *The Energy–Momentum Tensor and the Trace Anomaly in Four-Dimensional Yang–Mills Theory*. The natural order is the polynomial paper P, the Dyson–Schwinger paper DS, the OPE paper, then this one. The first result below only needs P and the estimate for a single insertion recalled in Section 2. The flux argument uses the two-point OPE. DS supplies a contact prescription against which to check the Ward identity. The deconfinement and classification papers give possible applications.

**Current draft.** [Manuscript](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex) · [Typeset paper](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.pdf). Sections 1–5 below derive the candidate tensor and test it on the energy. Sections 6–9 describe the passage to all polynomial slots, the global Wilson derivative and its comparison with the local source. The distinction between the physical scale and the input label of the shooting problem is made in Section 9.

The links record the [five drafts before this revision at 274d7a97](https://github.com/MathePhysics/4D_Wilson_Loop_RG/tree/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts). The four construction papers are in [Continuum Limit Manuscripts](https://github.com/MathePhysics/4D_Wilson_Loop_RG/tree/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Manuscripts).

| Draft | Input or application | Where the new work starts |
| --- | --- | --- |
| [Renormalised polynomials](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2426-L2430) | P gives a tensor convention, [independent fields](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1992-L2008) and [physical differentiation](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042-L2057). | Find the conserved linear combination. The intertwiner in P still allows finite changes independently in the scalar and spin-two spaces. |
| [Dyson–Schwinger equations](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L445-L462) | A local variation produces both the translation term and a derivative of a delta function. | Compare it with the flux of the conserved polynomial. The equation insertion has its own freedom at coincidence. |
| [Operator product expansion](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/OPE_YM4.tex#L1658-L1675) | The quadratic mixing calculation separates the coupling and metric directions. The [additions to the OPE](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L1839) distinguish running the prescription from shrinking the contour. | Determine the translation charge and identify the scalar coupled to a change in the renormalised action. The leading metric exponent alone fixes neither. |
| [Deconfinement](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/DECONFINEMENT.tex#L281-L354) | Pressure differences and the thermal limit give a possible application. | Match local insertions to derivatives in the physical periods, with the same vacuum subtraction, and justify the thermodynamic limit of the derivatives. |
| [Hyperfinite type III₁ classification](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L4061) | Space-time symmetries and the reconstructed algebras provide a later setting for comparing generators. | A comparison of integrated charges with translation generators would require control of smeared fields and their domains. It need not enter the classification. |

The [thermal covariance note](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/drafts/THERMAL_COVARIANCE.md#L108) makes the identification with the spatial integral of the trace conditional. The [continuum bubble note](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/drafts/CONTINUUM_BUBBLE.md#L3036) also leaves the local tensor open.

## 1. The two components

Take P's compact connected group with simple Lie algebra, a common periodic limit and its compatible tensor convention. All statements below concern correlations at distinct points unless a distributional prescription is specified. Work over the reals. Use the [DS convention](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L449-L458) for the classical labels

$$
 E_0=\frac{1}{4}\sum_{\rho,\sigma}F_{\rho\sigma}\cdot F_{\rho\sigma}\;,\qquad
 B_{\mu\nu}=\sum_\sigma F_{\mu\sigma}\cdot F_{\nu\sigma}\;.
$$

Write $E=[E_0]$ and $S_{\mu\nu}=[B_{\mu\nu}-\delta_{\mu\nu}E_0]$ for the fields in this convention. Thus $\sum_\mu S_{\mu\mu}=0$ by linearity. We may centre $E$ by a constant. We use $D_\nu$ for **physical differentiation of a field** in the sense of P, Section 14.3, and $\nabla_\nu$ for the covariant derivative of a classical curvature.

Through weight four the most general symmetric true tensor is

$$
 z S_{\mu\nu}+\delta_{\mu\nu}(w E+b\,1)\;.
$$

Indeed a single adjoint factor has no invariant linear functional. Two factors require the invariant scalar product, unique up to scale. Pairing the space-time indices with the metric gives the two tensors displayed above. A single volume form has the wrong reflection parity. There is no lower-weight scalar for an improvement term with two derivatives except the constant, whose derivatives vanish.

Through weight five there is **one** copy of the true vector. To see this, the only possible new labels are contractions of $F$ with $\nabla F$. Leaving one index free gives, up to signs, the three expressions

$$
 F_{\nu\lambda}\cdot\nabla_\mu F_{\mu\lambda}\;,\qquad
 F_{\mu\lambda}\cdot\nabla_\mu F_{\nu\lambda}\;,\qquad
 F_{\mu\lambda}\cdot\nabla_\nu F_{\mu\lambda}\;.
$$

Repeated indices are summed. The first vanishes in [P's equation quotient](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L192-L211). Bianchi gives half the third for the second, which is therefore $\partial_\nu E_0$. To check nonvanishing take an abelian potential in one fixed colour direction $H\ne0$, with only $A_2=H(x_1+(x_1^2-x_3^2)/2)$ nonzero. It solves the classical equations and $\partial_1 E_0(0)=|H|^2$. This counts the multiplicity. The numerical comparison with $D_\nu E$ needs a separate argument.

## 2. Conservation at distinct points

First $D_\nu E$ is a nonzero vector. Here is a short way to exclude a field which is constant in position but random. Use the weight-four case of the [reflected lower bound](OPE_COEFFICIENTS.md#a-lower-bound-using-the-reflected-gram-matrix). Only divergence along a sequence is needed, so the following weaker estimate suffices.

Take $r_p$ an integer comparable to $(\log p)^4$ as in [P, Sections 13.2–13.4](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1885-L1934) and $t_p=r_ph_p$. On the nonconstant quotient through weight four the connected reflected matrix of $r_p^4 F_{p,K}$ at $t_p$ is bounded below by $c\,1$ for large $p$, then sufficiently late $K$, uniformly in the period. Denote the change of columns from these vectors to coordinates in a fixed physical basis by $Z_{p,K}$. Constants are discarded only after forming the connected matrix.

At grid $p$ these insertions cost at most $p^C$ in the unscaled norm by the bounds on $g^{N_*}\|F\|_{\rm lev}$ in P and the factor $r_p^4$. Above it the inverse estimates for the section allow a fixed geometric increase per step. Below it match just the constant. More explicitly, keep the original controls down to $p$, then use the weight-three estimate on the common scalar history, with its constant section. With $m=(p-f)/n$ the zero-reading part decreases by $M^{-3-1/4}$ per step. Subtract the final constant at the start. At each intervening step the remaining constant is the negative of the sum of the subsequent constant increments and has the same geometric bound. The [fixed cell argument in the OPE](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L518) applies with initial cost $p^C$ and the above allowance on the earlier grids. The changes of controls preserve the original integral. We obtain a cell bound $C p^C M^{-(3+1/4)m}$ after subtraction, independent of the period for late cutoffs.

Use the inverse of the **finite-cutoff** reflected matrix of the fixed physical column, including $1$, at a fixed separated witness of P, Section 13.5. Its nonconstant coordinate rows kill the subtracted constant exactly. Their other factors have bounded cell norms. Hence $\|Z_{p,K}\|\leq C' p^C h_p^{3+1/4}$ on the quotient. The vector representing any fixed nonzero label modulo constants in the moving basis consequently has length tending to infinity with $p$, uniformly for late $K$. Applying the reflected lower bound and taking the cutoff limit for each $p$ proves divergence of the connected two-point function of $E$ at $t_p$. The estimate survives the chosen volume limit. A field with zero physical gradient would have constant two-point function along this separated ray.

By P, differentiating the correlations acts through weight five. Covariance of differentiation follows by differentiating the Euclidean transformation law and applying the rank test to the resulting differences. Thus both $D_\nu E$ and $\sum_\mu D_\mu S_{\mu\nu}$ lie in the unique vector space of Section 1. There is a unique real $a$ for which

$$
 \sum_\mu D_\mu S_{\mu\nu}=aD_\nu E\;,\qquad
 T^\circ_{\mu\nu}=S_{\mu\nu}-a\delta_{\mu\nu}E\;.
$$

For example, take the ratio of the reflected pairing of $D_\nu E$ with the divergence to its pairing with itself, at a rank witness with $\nu$ fixed. This determines $a$ by ordinary separated measurements. The equality is an equality of physical labels, so it holds on every period when the same finite convention is used. It gives the complete conserved family through weight four,

$$
 T_{\mu\nu}=zT^\circ_{\mu\nu}+b\delta_{\mu\nu}1\;,\qquad
 \sum_\mu T_{\mu\mu}=-4za E+4b\,1\;.
$$

This proves conservation off the diagonals and uniqueness up to scale and vacuum term in the stated tensor space. Section 5 uses the new quadratic OPE estimate to decide whether $a$ vanishes. The classical equation quotient was used to count vectors, never to assign numerical values to the physical differentiation matrices.

## 3. Translation normalisation is a test on separated correlations

For a field $A$ of weight at most $d$ at $y$ and a list $Y$ of separated point spectators, take a ball containing just $y$ from the list. Use the outward normal of the ball. Define

$$
 I_\nu(r;A,Y)=-\sum_\mu\int_{|x-y|=r}
     n_\mu(x)\,\langle T^\circ_{\mu\nu}(x) A(y)Y\rangle\,dS(x)\;.
$$

Smoothness and conservation in the annulus make this independent of $r$. Expand the pair at $y$ through weight $d+1$ by the [two-point OPE](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/OPE_YM4.tex#L126-L136). Integrating the uniform remainder over directions costs at most

$$
 C_{\eta,Y}\, r^3 r^{d+2-(4+d)-\eta}=C_{\eta,Y}\,r^{1-\eta}
$$

for $0<\eta<1$. In the reflected orthonormal coordinates of that paper take $Y$ successively equal to the dual witnesses through weight $d+1$ on the reference torus. Each integrated coefficient is exactly the corresponding $I_\nu$ there, by the measurement formula. It is therefore constant at all sufficiently small radii. Taking the limit for arbitrary spectators defines a common map

$$
 \mathcal Q_\nu \colon \mathscr P_{\leq d}\longrightarrow \mathscr P_{\leq d+1}\;,\qquad
 I_\nu(r;A,Y)=\langle(\mathcal Q_\nu A)(y)Y\rangle\;.
$$

Independence of the filtration bound follows from rank. No value on the diagonal has entered the definition. Integrating the divergence on the complement of small balls in a periodic box shows that the sum over slots of the moments with one $A_i$ replaced by $\mathcal Q_\nu A_i$ vanishes. This identity passes to the common volume limit. There is no boundary at infinity to control.

The flux transforms as a vector in the chosen common limit. Thus $\mathcal Q_\nu 1=0$ and $\mathcal Q_\nu E=kD_\nu E$ for a uniquely measurable number $k$. The translation Ward identity for constant translations in a neighbourhood of **each** point requires

$$
 k\ne0\;,\qquad \mathcal Q_\nu A=kD_\nu A
$$

with this same $k$ on every polynomial. At each fixed filtration bound it suffices to check a finite matrix of fluxes against the physical differentiation matrix. If the comparison holds then $z=1/k$ with the above sign. The identity for the sum over slots alone does not establish this comparison. Derivatives of tests at a slot, coincident ordinary insertions and local variations of Wilson loops require their own contact analysis.

For comparison, the DS variation with $V_\sigma=F_{\lambda\sigma}$ gives

$$
 \delta_{h,V}E_0=h\partial_\lambda E_0+
             \sum_\rho(\partial_\rho h)B_{\rho\lambda}\;.
$$

The trace $4E_0$ here belongs to the derivative contact at the varied slot. It comes from differentiating the observable. In particular, recentering the observable leaves the variation unchanged. A proof using DS must identify the integrated equation insertion with the divergence of the same physical tensor, with its finite local terms fixed. The [mixing of a higher-weight contact into the energy](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex#L485-L493) does not make this identification. For the analogous normalisation problem with probes at positive flow time see [Del Debbio, Patella and Rago](https://arxiv.org/abs/1306.1173).

## 4. The charge on the energy field

This section and the next use the [quadratic short-distance theorem](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L1973) in the revised OPE draft. The proof uses P and the OPE, with no input from the thermal or classification papers.

Put $P=\log_L(1/t)$. Use $E^{\rm f},S^{\rm f}$ for the free normal products with the labels in Section 1 and covariance as in that theorem. For nonzero real constants $e_*,s_d,s_o$, the limits of joint moments at separated rescaled points are given slot by slot by

$$
 \begin{aligned}
   P t^4 E(t x)&\longrightarrow e_* E^{\rm f}(x)\;,\\
   t^4 S_{\mu\mu}(t x)&\longrightarrow s_d S^{\rm f}_{\mu\mu}(x)\;,\\
   t^4 S_{\mu\nu}(t x)&\longrightarrow s_o S^{\rm f}_{\mu\nu}(x)
                         \quad(\mu\ne\nu)\;.
 \end{aligned}
$$

There is no sum in the second line. Indeed the tensor convention of P intertwines the signed permutations since their actions already agree before the change of basis. The same commutation holds for the amplitude in the OPE. On the diagonal plane forms the constant vector, the three traceless diagonal metric directions and their two-dimensional complement have different signed-permutation types. On the off-diagonal metric directions the two-axis sign spaces have one symmetric line each under exchange of the two remaining axes. Permutations carry all these lines into one another. Thus each of the three factors is a nonzero scalar, by invertibility. The extra term $-a\delta_{\mu\nu}E$ in $T^\circ$ disappears under the second scaling.

To compare the two spin-two amplitudes, apply conservation to a pair of $T^\circ$ and $S_{00}$ at distinct positions and take the rescaled limit in distributions there. Subtract $s_o s_d$ times the free conservation identity, which follows by differentiation of the free curls. This gives

$$
 (s_d-s_o)s_d\,\partial_0
   \langle S^{\rm f}_{00}(x)S^{\rm f}_{00}(0)\rangle=0\;.
$$

On the time axis the free two-point functions of $S^{\rm f}_{00}$ and of $E^{\rm f}$ with themselves both equal $3\dim G/(\pi^4 |x_0|^8)$. Indeed, in the convention $Q_A=\frac{1}{2}\sum_{I,J} A_{IJ}F_I\cdot F_J$ the two diagonal matrices have three entries $+1$ and three $-1$, or six entries $+1$, respectively. Both have $\operatorname{Tr}(A^2)=6$. The two Wick contractions and the factor $1/4$ give the stated constant. Thus $s_d=s_o$. Write $s_*$ for their common value.

For the sign of the free flux take $F_{ab}=\partial_a A_b-\partial_b A_a$. With colour indices suppressed, contraction of the equation leg against one curvature gives

$$
 \langle\partial_\mu F_{\mu\alpha}(x) F_{ab}(y)\rangle_{\rm f}
 =-(\delta_{\alpha b}\partial_a^y-\delta_{\alpha a}\partial_b^y)\delta(x-y)\;.
$$

Indeed the longitudinal term cancels in the curl and the negative Laplacian of the potential covariance is the delta function. In the three-point moment of $S^{\rm f}(x),E^{\rm f}(y),E^{\rm f}(z)$ the two legs at $x$ go to different sites. Near $y$ the line to $z$ is smooth, so differentiating these contractions as distributions creates no product of singular kernels. Bianchi reduces the divergence to the equation leg times $F_{\nu\alpha}(x)$. Integrate with a cutoff equal to one near $y$ and zero near $z$. The two choices of leg of $E^{\rm f}$ give $-F_{ab}\cdot\partial_a F_{\nu b}=-\partial_\nu E^{\rm f}$ in the remaining contraction, with the other leg at $y$ held fixed during differentiation of the delta function. This proves the free identity with the minus sign of Section 3.

Apply that section to $A=E$ with spectator $E(tz)$, centre $ty$ and radius $tR$, where $R$ is fixed and smaller than $|z-y|$. Multiply by $t^9 P^2$. The left side converges by the uniform three-point limit on the sphere. On the right take the derivative in $y$ distributionally on an open set with the same separation margin. The uniform two-point limit suffices. Consequently

$$
 s_* e_*^2\,\partial_{y^\nu}\langle E^{\rm f}(y)E^{\rm f}(z)\rangle
   = k e_*^2\,\partial_{y^\nu}\langle E^{\rm f}(y)E^{\rm f}(z)\rangle\;.
$$

The derivative is not identically zero. Thus $k=s_*\ne0$. This fixes the normalisation on the energy slot. Section 6 gives the comparison on every polynomial.

## 5. A traceless tensor would force a power law

Suppose $a=0$. Then $T^\circ$ is traceless. In any ball off the other insertions the flux with the additional factor $(x-y)_\nu$ summed over $\nu$ is independent of radius, since the divergence of this current is the trace. For an energy slot use the OPE through weight four. With the extra radius the error is $O(r^{1-\eta})$, just as in Section 3. Covariance and the scalar multiplicity give a dilation flux $\alpha E+\alpha_0 1$ with the same minus sign as for $\mathcal Q$. Centre $E$ in the chosen state.

Put $G(t)=\langle E(te_0)E(0)\rangle$, with $e_0$ a unit vector. Apply the divergence theorem to $x_\nu T^\circ_{\mu\nu}(x)$ on a fixed ball about zero with small balls at both points removed. At $te_0$ the change of origin contributes the translation flux $k t G'(t)$. Each centred slot contributes $\alpha G(t)$, since $\langle E\rangle=0$ cancels the identity term in the dilation flux. On the fixed outer sphere use the OPE for the pair through weight three. Its identity contribution integrates to zero, since the one-point tensor is constant and traceless. Uniformity for the moving point on the outer sphere follows by the fixed-margin cell bound. For $0<\eta<1$ this proves

$$
 k t G'(t)+2\alpha G(t)=O_\eta(t^{-4-\eta})\;.
$$

The quadratic theorem gives $G(t)\sim c\,t^{-8}P^{-2}$ with $c>0$. Write $q=2\alpha/k$. If $q\leq 4+\eta$, integrating the differential inequality for $t^qG(t)$ gives $G(t)=O(t^{-4-\eta}(1+|\log t|))$. If $q>4+\eta$ it gives $G(t)=C t^{-q}+O(t^{-4-\eta})$. Neither is compatible with the inverse square of the logarithm. Thus $a\ne0$.

In particular the tensor normalised on the energy slot has a **nonzero trace modulo constants**. This conclusion uses only separated measurements. Sections 7 and 8 compare it with variations of the Wilson action.

## 6. Translation and rotation of every polynomial

Use $T=T^\circ/k$ after centring. In this section $\mathsf Q$ and $\mathsf J$ are the negative fluxes of this normalised tensor for translations and rotations about the insertion. Thus $\mathsf Q_\nu=\mathcal Q_\nu/k$ in Section 3's notation. The [weight-five argument](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L267) tests $H_{\lambda\mu\nu}=(\mathsf Q_\lambda-D_\lambda)S_{\mu\nu}$. It is conserved in $\mu$ and its moments against products of energies vanish by the periodic sum identity.

There are at most four possible tensor structures through weight five. The trace is detected by one energy, the totally symmetric traceless projection by two. The remaining mixed-symmetry tensors are the projected derivative of $S$ and the divergence of the Weyl component of the curvature bilinear. Their divergences have independent short-distance limits after the appropriate powers of the logarithm are removed. Thus $H=0$. The free flux on the energy and the spin-two tensor also fixes the rotation of $T$.

Pass one rotation surface through a second. At the crossing the only field to be transformed is $T$ itself. This gives the Lie bracket for $\mathsf J$. The difference between the geometric rotation generator $L$ and $\mathsf J$ commutes with $\mathsf J$ and is itself a representation. For every finite weight bound the [joint scaling argument](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L348) computes the trace of the square of $\mathsf J_\omega$ in a moving basis, giving the trace of $L_\omega^2$. The cross trace of $\mathsf J$ and $L-\mathsf J$ is zero by the bracket. Compactness now implies $L=\mathsf J$. Differentiating the centre of rotation gives

$$
 [\mathsf J_\omega,D_c]=\mathsf Q_{\omega c}=D_{\omega c}\;.
$$

This proves the [Ward identity at each slot](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L403). For one tensor variable and mutually separated ordinary positions the distributional form includes the skew part of the test derivative acting on all spin indices. The proof factors the remaining test jets through the symmetric gradient. Simultaneous collisions of the ordinary positions are outside this prescription.

## 7. Local variation of the Wilson action

The [action calculation](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L480) uses the six plaquette deficits summed at a site, averaged over signed permutations and divided by the fourth power of the spacing. Call this stencil $V_K$. A first variation of the Wilson action at fixed representatives gives its covariance, with a minus sign. The scalar part of the scaled step is $1+O(j^{-1-\delta})$ on the common grids, after the initial transient. The corresponding step in the metric directions is $j/(j+n)$ times a matrix differing from one by $O(j^{-1-\delta})$. The factor $g_0^{-2}$ in the traceless variation cancels the resulting $1/K$ at fixed terminal grid. This gives the two continuum insertions

$$
 \widehat{\mathcal E}=\frac{\widehat E}{\nu e_*}\;,\qquad
 T^{\rm tf}=S/k\;,\qquad \nu=2c\log L\;.
$$

For a compact displacement $v$ supported off a scalar probe split the symmetric gradient into $C_v+\theta_v1_4$ with $\theta_v=\operatorname{div}v/4$. Denote the covariances with the two sums of the traceless and scalar stencils by $N_v,M_v$ as in [the measurement prescription](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L559). A test with $M_v\ne0$ exists because the scalar pair is not constant. The coefficient measured by one probe works on every polynomial list,

$$
 b_{\rm loc}=-N_v/M_v=-4a\nu e_*/k\ne0\;,\qquad
 \widehat T^\lambda{}_\lambda=b_{\rm loc}\widehat{\mathcal E}\;.
$$

## 8. The global action derivative

[Theorem 6.1](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L607) computes $b_{\rm loc}=2c$. Use the actual bare strength $B_K=g_0(K,\bar g)^{-2}$ of W on the reference torus. Let $G_K(r,z)$ be the connected pair of the two unmodified stencils $V_K$ at distance $r$ with strength $B_K+z$ on **all** plaquettes. The order is to differentiate at zero at finite cutoff, remove the cutoff at fixed physical separation, then shrink the separation.

* [Contact subtraction](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L628). Differentiate the logarithm of the ratio of the pairs at two distances. The integrated third cumulant includes coincident plaquettes. In a ball at a slot, match at finite cutoff to the identity and the actual stencil $V_K$ through weight four, averaging over signed permutations. Centring removes the identity and division by the actual pair cancels the scalar coefficient between the two distances. The complementary power after summation is $1/4-2\eta>0$. A continuum projection alone would not justify multiplying a divergent coefficient by a vanishing error.
* [Variation of the strength](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L684). The grid cutoffs, real tests and switch depth are frozen while varying the Wilson action. At index $j$ the continued strength is $\nu j+z+O(j^{1-\delta})$. The scalar reading, scaled by $h_j^4$, is $1+O(j^{-\delta})$. The real scalar correction is summable because the leading matrix vanishes on the scalar line. The small complex disc follows by applying the two-constants estimate to the step before multiplying.
* [The short probe](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L731). Use $r=R h_p$ with $R\asymp(\log p)^{12}$. A local holomorphic coefficient approximates the full-box pair on a fixed disc and the short-box pair on a real interval of length comparable to $p$. Its derivative is obtained by polynomial approximation. There is no large zero-free disc assumption on the full physical partition function.
* [The length derivative](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L788). Set $F_*(r)=r\partial_r\log G_*(r)$ and $D(r)=\lim_K\partial_z\log G_K(r,0)$. The dilation flux comparison gives $F_*(r)+b_{\rm loc}D(r)=F_0+O(r^\gamma)$. The short probe gives $D(r)=-2/(\nu p)+o(1/p)$ on the nodes. Transfer holomorphy and interpolation give $F_*(e^{-s})=F_0+b_{\rm loc}/(cs)+o(1/s)$ throughout. Integrating and comparing to $\log G_*(e^{-s})=8s-2\log s+O(1)$ yields $F_0=-8$ and $b_{\rm loc}=2c$.

## 9. Which derivative is matched?

[Comparing targets](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L820) uses the least roots of [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1141). With $A_G=3\dim G/\pi^4$ define $x_{*,\alpha}(s)$ by $(e^{-8s}G_{*,\alpha}(e^{-s})/A_G)^{-1/2}$ at target $\alpha$. The relative logarithmic scale $\ell$ is fixed independently of the stress tensor by the limiting difference of the two measurements divided by $2c$. The draft obtains

$$
 \lim_{K\to\infty}(B_K(\alpha')-B_K(\alpha))=2c\,\ell(\alpha',\alpha)\;,\qquad
 \lim_{K\to\infty}\frac{B_{K+1}(\alpha)-B_K(\alpha)}{\log L}=2c\;.
$$

For the [continuous response](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L854) match the change of the same short probe under a uniform change of the bare strength to its change under a physical dilation by $\tau$. The inverse $z_{K,r}(\tau)$ converges to $2c\tau$ in $C^1$ on bounded intervals in the stated successive limits. This gives an extension of the strength versus physical scale on the graph of the selected targets. The [shifted pair argument](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L889) gives the locally holomorphic cutoff limit for the uniformly changed action at fixed native separation.

[Section 6.6](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L914) uses the unaveraged inverse pair $X_{\rm R}(s)=g^{-2}=x(s)$ on the reference curve. The local matching factor agrees with the global inverse derivative in this scale coordinate. [Corollary 6.7](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L936) also gives the quotient of two actual bare roots by the difference of their measured coordinates, uniformly for distinct coordinates even as the separation tends to zero. In particular,

$$
 m(s)=\frac{2c}{X_{\rm R}'(s)}\longrightarrow1\;,\qquad
 \widehat T^\lambda{}_\lambda=2c\widehat{\mathcal E}
       =-\frac{2\beta(g)}{g^3}\widehat{\mathcal E}_{\rm act}\;.
$$

The factor uses $F^2=4E_0$ in [Suzuki's Euclidean convention](https://arxiv.org/pdf/1304.0533#page=5). The inverse response at a fixed finite separation on the reference box agrees up to an exponentially small error in $s$ in the ultraviolet. [Holding the old logarithmic averaging window fixed](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L965) instead gives response $4/3$ and inverse $3/4$. Retaking that average after a global perturbation would give the wrong normalisation for this comparison.

In the original shooting label $t=\bar g^{-2}$ the derivative statement is [distributional](../Continuum%20Limit%20Drafts/ENERGY_MOMENTUM_TRACE_ANOMALY.tex#L879). Neither pointwise differentiability of every least root in $t$ nor convergence of such pointwise derivatives is established. W keeps the tube fixed in its continuity argument. Its [reference cube sizes](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L627) can jump as $t$ varies. The derivative in the physical coordinate and the step in the cutoff do not require differentiating those choices.
