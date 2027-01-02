# Conditional Wilson normalisation of Dyson–Schwinger contacts in YM₄

## 1. The question and the result

In [the first note, (9)](DYSON_SCHWINGER_YM4.md#3-continuum-equation-with-one-equation-insertion) we replaced a varied lattice field directly by the calibrated representatives of its classical variation. Here we give a different construction. **The reference experiment measures the product of the force insertion and the ordinary stencil. Its definition uses no variation of the ordinary stencil.** The only counterterms used in matching a collision to separated probes belong to the ordinary field column of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L84). The difference between the adjusted product and that column is estimated by the marked induction.

This is a proposed proof in notes. The new finite normalisation is a conditional Wilson measurement on a fixed subdivided stencil, using the original bare coupling. It is described in Section 3. In particular the result does not claim that the exterior tests of P alone determine contact terms. A single equation insertion has zero response to every such test. Section 8 explains the remaining freedom. [Section 9](#9-a-divergent-physical-contact) gives a case where the unadjusted physical contact diverges while the reference reading tends to zero. Thus the matching condition (6) is essential.

Use the four main manuscripts as in P, including [W's measure and tuning](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L83). Use the simultaneous real basis of [P, lines 1992–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1992), with the identity included. We work before the optional finite tensor change of basis. Transform the resulting multilinear identities if that basis is changed. Set $u=1$ for bounds, $a=L^{-K}$ and $\beta=g_0^{-2}$. The argument is for every fixed finite list, with no bound on the weights or the number of ordinary insertions. Constants may depend on the list.

**Claim.** Let $P$ be a homogeneous reduced label of weight $d$, let $sP$ be its off-shell representative specified below, and let $V_\nu$ be an adjoint-covariant jet polynomial homogeneous of weight $w$. The insertion for the variation of the connection in direction $h V$ is the Haar divergence (1) below. In the prescription of Sections 3–5, the coefficient of $\partial^\alpha h$ at an ordinary point carrying $P$ converges, as a field in separated correlations, to
$$
 \mathcal F\big(r[\partial^\alpha h]\delta_{h,V}(sP)\big)\;.
 \tag{A}
$$
Here $[\partial^\alpha h]$ extracts the coefficient at the point from the linear expression in the test jet, $r$ imposes the field equation on the resulting polynomial, and $\mathcal F$ denotes the calibrated field map. The reference calculation gives the label in (A). Equation (6) chooses to match the physical product to that label in the prescribed field basis. The RG estimate proves sufficiency of that subtraction. It cannot fix the finite part without the matching condition. For all point diagonals we retain P's extension on the surviving ordinary variables.

The proof has two distinct limits. Concentration on a finite set of links determines a vector of coefficients in a reference experiment. The long RG evolution controls the actual microscopic collision on the physical torus. Concentration on finitely many links alone would give no estimate on this second problem.

## 2. The physical insertion and the local products to be tested

Take the skew basis, left multiplications and Wilson action $H$ of [the first note](DYSON_SCHWINGER_YM4.md#1-the-equation-on-the-original-links). Thus the trace is normalised and the plaquette sum counts each square once. The probability density relative to positive-bond product Haar measure is proportional to $e^{-\beta H}$. For $e=(x,\nu)$ put
$$
 \begin{aligned}
 X_h^a&=a\sum_{x,\nu,b}h(x)V_\nu^{a,b}(x)L_{e,b},\\
 \mathcal E_K(X)&=\beta XH-\operatorname{div}X,\qquad
 \operatorname{div}X=\sum_{e,b}L_{e,b}v_e^b
 \quad (X=\textstyle\sum_{e,b}v_e^bL_{e,b})\;.
 \end{aligned}
 \tag{1}
$$
This fixes the isolated insertion without any spectator. Its force term has the classical symbol $-\beta V_\nu\cdot D_\mu F_{\mu\nu}$ in the density. The divergence includes every differentiated transport in $v$. This is $\beta$ times the convention of [P, lines 213–219](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L213).

Let $J_P$ be the dimensionless bare polynomial of [P, lines 1155–1159](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1155). Take $sP$ from the very same construction by replacing the finite differences and plaquettes by their continuum jets **before using any equation**. The radial projection used to take the free coordinates is kept. Thus $r sP=P$. Let $v_\nu$ be the corresponding dimensionless stencil for the given off-shell $V_\nu$, so $V_\nu^a=a^{-w}v_\nu$ on the lattice. We use the oriented base sites of positive links throughout. Write $\mathcal F_{D,K}$ for the column of calibrated fields up to weight $D$, treated as a linear map from labels to observables, and $F_K(P)$ for its entry for $P$. All comparisons below use the same section for a given input. An inhomogeneous expression is treated by linearity on homogeneous components.

In lattice coordinates about $y$ choose a finite set $S$ of positive bonds containing every bond read by $F_K(P)(y)$ and $J_P$, uniformly in $K$. It suffices to take the union for the full bare column through weight $d$. For a multi-index $\alpha$ and $e=(y+an,\nu)\in S$ put $b_\alpha(n)=n^\alpha/\alpha!$ and
$$
 X_{\alpha,y}^a=a^{1+|\alpha|-w}
       \sum_{e\in S,b} b_\alpha(n)v_\nu^b(n)L_{e,b},\qquad
 H_{\alpha,K}(y)=\mathcal E_K(X_{\alpha,y}^a)F_K(P)(y)\;.
 \tag{2}
$$
The use of $H_{\alpha,K}$ does not change the unmarked action $H$. It is the local moment of the equation **product** in the displacement from $y$. In particular (2) contains the undifferentiated field. The factorial gives unit coefficient of the corresponding derivative of the test. Write
$$
 D=d+w-1-|\alpha|\;.
$$
For $D\geq0$ we match to the entire column of weight at most $D$. For $D<0$ no counterterm will be needed against separated spectators. The empty or identically zero variation can be omitted.

For a field placed with its stencil strictly inside the central region of a reference cube let $\mathcal C_{D,K}$ be a fixed coordinate-normal exterior test of [P, lines 2016–2028](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2016). Denote by
$$
 A_{D,K}=\mathcal C_{D,K}\mathcal F_{D,K}
$$
its square matrix on the full column. Both it and its inverse are bounded at large $K$. The separation from the central bonds is fixed in physical units by [P, lines 1180–1193](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1180). The same claims apply to the constant column using its normalised expectation. In particular $\mathcal C_{D,K}\mathcal E_K(X_{\alpha,y}^a)=0$ at the reference centre by Haar integration. The product in (2) can have a nonzero, even divergent, response.

### 2.1. Factors in the contact distribution

With $a=uL^{-K}$ restored, define the equation density $e_{V,K}(x)$ by $\mathcal E_K(X_h^a)=a^4\sum_x h(x)e_{V,K}(x)$. Writing $e=(x,\nu)$ gives
$$
 e_{V,K}(x)=a^{-3-w}\sum_{\nu,b}
       \big(\beta v_\nu^b(x)L_{e,b}H-L_{e,b}v_\nu^b(x)\big)\;.
$$
Here $v$ is dimensionless. In the skew metric the identity $a^{-3}\sum_b(L_{e,b}H)T_b=\sum_\mu D^-_\mu F^a_{\nu\mu}$ follows by including the plaquette behind the link with the opposite sign. Thus the sign of the continuum force is $-D_\mu F_{\mu\nu}$. The Haar equation with a positive variation has sign $+\langle X_h^a G\rangle$. In [P's zero insertion](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L213) the force is divided by $\beta$ and the derivative of the vector carries $g_0^2$. If that convention is used throughout, every contact on the right for one such insertion is multiplied by $g_0^2$.

For the joint equation product, the measure $a^4$, the density $a^{-3-w}$ and the Taylor monomial $a^{|\alpha|}n^\alpha/\alpha!$ give exactly $a^{1+|\alpha|-w}$ in (2). There is no further $a^4$ in the displacement sum. Equivalently a lattice delta has value $a^{-4}$ on its diagonal. The dimensions agree since
$$
 (3+w)+d=(4+|\alpha|)+D\;.
$$
For a derivative of a delta with respect to the equation variable the distributional coefficient has sign $(-1)^{|\alpha|}$. The Taylor coefficient in (2) has positive sign because it acts on the test directly. The factors $h_{f_d}^{-d}$ of [P's field calibration](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1383) are already included in $F_K(P)$. The corresponding factors on the output side are included in both $\mathcal F_{D,K}$ and $A_{D,K}$.

## 3. A reference experiment using the Wilson density

### 3.1. Independent free links in a finite patch

Take the finite diagram consisting of $S$, every bond of its coefficient stencils $v_\nu(n)$ and the bare fields to be tested. Use unit mesh for the diagram. Subdivide each edge into $m$ links with $m$ a fixed odd integer at least seven. Embed the resulting patch well inside a periodic Wilson lattice. Its size in lattice units is fixed before $K$ varies. The reference measurement uses the strength $\beta$ of the physical cutoff. It can equally be performed on a patch of the original lattice. No Wilson limit for this small periodic box is invoked.

For each edge in $S$ leave only its middle link free. Freeze the other links. Distinct free links have no common plaquette. The three-link alternative paths from the start to the end of each free link, one for each of its six incident plaquettes, have all their edges off the subdivided diagram. They avoid the corresponding paths at every other free link. Indeed a middle link is at least three subdivisions from either end and different parallel coordinate rows are at least $m$ subdivisions apart. The six paths at one link share no edge.

For arbitrary background coarse links $B_e$ put identity on all the frozen pieces of each active edge. Prescribe each of its six alternative path products to equal $B_e$, by setting one edge on each path suitably. On every inactive diagram edge prescribe the full product $B_e$. The remaining exterior links can be set to one. In these frames the coarse product on an active edge is its free link $U_e$. The conditional law on the free links is exactly
$$
 \prod_{e\in S} k_\beta(U_e B_e^{-1})\,{\rm d}U_e,\qquad
 k_\beta(W)=z_\beta^{-1}
       \exp\!\big(-6\beta(1-\operatorname{Re}\operatorname{tr}W)\big)\;.
 \tag{3}
$$
This follows by counting the six incident plaquettes separately. The density is continuous and strictly positive, giving the conditional law at the stated fixed data by a ratio of finite integrals. The frozen-link prescription is used only to define reference numbers. It is absent from all physical expectations. Equivalently average over the gauge orbit of the prescribed configuration, carrying the frames with it. Since the free link is preceded and followed by identities, its left derivative acts directly on the coarse product. In general frames one transports the direction by the inverse prefix.

Denote this expectation by $\mathbb E_{\beta,B}$. Let $H_B=\sum_{e\in S}6(1-\operatorname{Re}\operatorname{tr}(U_eB_e^{-1}))$ and use the dimensionless vector
$$
 Y_\alpha=\sum_{e\in S,b} b_\alpha(n)v_\nu^b(n)L_{e,b}\;.
$$
All polynomials on diagram edges use their full ordered products. Define the scalar function of the background
$$
 G_{\alpha,\beta}(B)=
 \mathbb E_{\beta,B}
 \left[(\beta Y_\alpha H_B-\operatorname{div}Y_\alpha)J_P\right]\;.
 \tag{4}
$$
The force and divergence in (4) are precisely the original Wilson insertion on the free bonds for the lifted vector. We use the bare field here in the same sense in which P fixes a field by giving its input label before determining its mixing matrix. The field in the actual product (2) is already calibrated. Substituting that growing bare linear combination into (4) would be a different finite convention.

### 3.2. Reading a number from a family of backgrounds

For an on-shell radial jet $A$ of P take the connection $A_t(z)=t A(tz)$ on the unit diagram and its parallel transports $B(t,A)$. To take $[t^D]$ it suffices to use the polynomial representative through homogeneous potential degree $D-1$, extended by any higher terms compatible with the jet. For $D=0$ take the flat background. These tests use the polynomial parametrisation of the free Maxwell coordinates in [P, lines 194–211](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L194). The coefficient of $t^D$ is invariant under simultaneous conjugation and homogeneous of weight $D$ because the coefficient $A_l$ in the potential carries $t^{l+1}$. Thus it is a finite polynomial in those coordinates. It can be recovered by a fixed finite set of evaluations of that coefficient.

To put scalar and product measurements in the same units use the ordinary response on the homogeneous weight-$D$ space
$$
 N_{D,\beta}Q=[t^D]\mathbb E_{\beta,B(t,A)} J_Q\;.
$$
Enlarge the diagram for these tests as needed. Only $S$ is active. Put
$$
 q_{\alpha,K}=
 N_{D,\beta}^{-1}[t^D]G_{\alpha,\beta}(B(t,A))\;.
 \tag{5}
$$
A zero-dimensional weight space gives the zero vector. We regard $q_{\alpha,K}$ as a label in the full column through $D$ with all other homogeneous components zero. The invertibility for large $K$ is proved below.

**Matching rule.** Add ordinary local counterterms to (2) so the exterior responses of the resulting product are $A_{D,K}q_{\alpha,K}$. Equivalently put
$$
 \begin{aligned}
 p_{\alpha,K}&=A_{D,K}^{-1}\mathcal C_{D,K}H_{\alpha,K},\\
 \widehat H_{\alpha,K}
    &=H_{\alpha,K}
        -\mathcal F_{D,K}(p_{\alpha,K}-q_{\alpha,K})\;.
 \end{aligned}
 \tag{6}
$$
Use the numerical coefficients obtained at the reference centre at all translates and periods. Equations (2)–(6) determine all coefficients without knowing a continuum Dyson–Schwinger right side. This is an additional product normalisation. It uses a short conditional reference and the original large-scale exterior tests. Only the projection onto ordinary fields is subtracted. In particular (6) retains the entire part of the raw contact annihilated by the exterior tests. Showing that this part drops out of separated correlations is essential.

### 3.3. Which field is being normalised?

For each fixed $B$ the reference integral has the exact finite-$\beta$ identity
$$
 G_{\alpha,\beta}(B)=\mathbb E_{\beta,B}\,Y_\alpha J_P\;.
$$
This follows directly by integrating on the free links. It shows why the conditional response can be computed by an undifferentiated insertion in (4), but also why it cannot supply an independent dynamical constraint on the renormalised field. The six plaquettes give precision $6\beta$ and the inverse precision of the linearised fluctuation is $(6\beta)^{-1}$. There is no residual six, bare coupling, or subdivision length in the first variation. The subdivision in (3) is a device for choosing exterior data at fixed strength. A coarse link is a product with exactly one variable factor. The physical lattice spacing in (2) stays fixed during this measurement.

In particular there are **two different matrices**. The inverse $N_{D,\beta}^{-1}$ reads a homogeneous symbol in units of the bare reference stencils. The inverse $A_{D,K}^{-1}$ reads a physical insertion in units of the full renormalised column. For example, write $F_K(P)=\sum_{j\leq d}J_{Z_{j,d,K}P}$, where $Z_{j,d,K}$ includes all coefficients, including powers of the mesh and the identity channel. In these coordinates the differentiated physical stencil is
$$
 X_{\alpha,y}^a F_K(P)
  = a^{1+|\alpha|-w}\sum_{j\leq d}
      Y_\alpha J_{Z_{j,d,K}P}
$$
on the physical link array. In contrast (4) tests $J_P$ on the subdivided reference patch. No identity cancels the $Z_{j,d,K}$ against $N_{D,\beta}$. Setting $A_{D,K}^{-1}\mathcal C_{D,K}\widehat H_{\alpha,K}=q_{\alpha,K}$ equates the label coordinates by choice. The full subtraction in (6) is exactly the one required to achieve it. [Section 9.4](#94-exact-energy-mixing-for-su2) gives an explicit failure of this equality for the unadjusted product, even modulo constants.

**Transport of the convention.** Let $\mathfrak D_{V,\alpha}$ denote the limiting contact map, extended linearly on the weight filtration. Under a fixed invertible change of fields $\mathcal F'=\mathcal F T$ with $T1=1$, the same physical products have map
$$
 \mathfrak D'_{V,\alpha}
   =T_{\rm out}^{-1}\mathfrak D_{V,\alpha}T_{\rm in}\;.
$$
Here the restrictions of $T$ on the two finite filtrations are understood, with lower outputs embedded into the larger column. This follows by linearity in the input and expression of the answer in the new basis. For example, summing the $\rho=\lambda$ components of (17) over $\lambda$ gives $4E$ with $E=\frac14\sum_{\mu,\nu}|F_{\mu\nu}|^2$. If the energy is recentered to $F'_K(E)=F_K(E)+c\,1$, the very same contact is $4F'_K(E)-4c\,1$ in the new basis since the identity has zero variation. Reapplying the bare rule with an unchanged output label $4E$ after recentering would change the product. This distinction also applies to the optional tensor basis in P.

## 4. Computation of the reference limit

We compute (4) directly by small fluctuations, without integrating a derivative of $J_P$ against the reference law. This also checks the unit coefficient and the sign. Change variables on the active bonds to $U_e=\exp(\xi_e) B_e$ near $\xi_e=0$. The independent group displacements $W_e=U_eB_e^{-1}$ have a law independent of $B$. For a single displacement put $h_0(W)=6(1-\operatorname{Re}\operatorname{tr}W)$. Its unique zero is the identity by faithfulness. In a symmetric exponential chart,
$$
 h_0(e^\xi)=3|\xi|^2+O(|\xi|^4),\qquad
 L_b h_0(e^\xi)=6\xi_b+O(|\xi|^2)\;.
$$
The mass outside any fixed smaller chart is exponentially small in $\beta$, including any fixed polynomial cost in $\beta$. Indeed a ball of radius $\beta^{-1/2}$ gives a lower bound $c\beta^{-\dim G/2}$ for the normaliser. Quadratic comparison in the chart gives $\mathbb E|\xi|^l=O_l(\beta^{-l/2})$ with zero extension outside, and scaling by $\sqrt{\beta}$ gives
$$
 \beta\mathbb E\,\xi_b\xi_c\longrightarrow \delta_{bc}/6\;.
$$
These assertions follow by dominated convergence under the local Gaussian bound. The force $L_b h_0(W)$ is odd under $W\mapsto W^{-1}$, as follows by taking the adjoint in the trace. Its expectation vanishes exactly. With $e,f$ active we obtain
$$
 \beta\mathbb E[(L_b h_0)(W_e)\xi_{f,c}]
        \longrightarrow \delta_{ef}\delta_{bc}\;.
 \tag{7}
$$

For each force component write $u_e^b=b_\alpha(n)v_\nu^b(n)$ and Taylor expand $u_e^b J_P$ in the active displacements through first order. The constant term gives zero. By (7) only the derivative $L_{e,b}(u_e^b J_P)$ survives from the linear term. The remainder costs $O(\beta^{-1/2})$ by the third moment bound with the force vanishing linearly. The divergence term in (4) tends to $-\sum_{e,b}(L_{e,b}u_e^b)J_P$ at $B$. It cancels precisely the derivative of the vector. All these estimates hold in each fixed $C^k$ norm of the background variables. After the change to $W_e$, background derivatives act only on smooth stencil factors with fixed bounds on the compact group. Thus
$$
 G_{\alpha,\beta}(B)\longrightarrow (Y_\alpha J_P)(B)
 \quad\text{in every fixed }C^k\text{ norm}.
 \tag{8}
$$
The same argument without a force gives $\mathbb E_{\beta,B}J_Q\to J_Q(B)$ in these norms. The ordinary classical symbol of P gives $[t^D]J_Q(B(t,A))=Q(A)$ on solutions. Consequently $N_{D,\beta}\to 1$ in finite-dimensional norm. This justifies (5). The cancellation in (8) would fail in general if only the force part of (1) were measured.

### Differentiating the classical stencil

The remaining identification needs a smooth-stencil argument. Pointwise errors in individual link derivatives cannot simply be summed after multiplication by negative powers of the mesh.

Regard $B(t,A)$ as transports of $A$ on a grid of mesh $t$. Put $h_\alpha(z)=z^\alpha/\alpha!$ near zero and $B_e(t)=B_e(t,A)$. The left tangent to the full array used by $t^{1+|\alpha|-w}Y_\alpha$ is
$$
 t\,h_\alpha(tn)\,t^{-w}v_\nu(n;B(t,A))\;.
$$
As a function of the physical base point $z=tn$, the factor after $t h_\alpha$ has a smooth expansion $V_\nu(A)(z)+O(t)$ in every required finite spatial norm. This follows by Taylor expansion of the plaquette and the integral formula for transported differences, as in [P, lines 113–123](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L113). The left tangent of the exact parallel transport for $A+\epsilon h_\alpha V(A)$ is the integral of the transported variation along the edge. It differs from this array by $t^2$ times a smooth bounded array in those same norms.

For detail, an edge tangent of the form $t R_\nu(z,t)$, with all required spatial derivatives bounded, gives a tangent of order $t^2$ for a plaquette. The opposite edge values differ by $O(t)$ before multiplication by $t$, and the adjoint transports differ from the identity by $O(t)$. The same estimates hold after any fixed number of spatial derivatives with enough initial regularity. The variation of a transported forward difference of a smooth array $B$ is the transported difference of its variation plus $[R_\nu,\operatorname{Ad}_{U_e}B(z+t e_\nu)]$. Thus the normalised jet stencil has bounded first variation on such tangents, losing only finitely many derivatives. If $R=O(t)$ in these norms that variation is $O(t)$ by linearity. Signed averages and products preserve the bounds. This proves that replacing the exact transport tangent by the array above costs $O(t)$ after normalising $J_P$ by $t^{-d}$.

Along the exact family the smooth expansion of the stencil may be differentiated in $\epsilon$, since the plaquette and transported difference expansions hold jointly with this parameter. We obtain
$$
 t^{-D} (Y_\alpha J_P)(B(t,A))
   =\delta_{h_\alpha,V}(sP)(A)(0)+O(t)\;.
 \tag{9}
$$
Here the weight-$d$ expansion of $J_P$ is used **off shell**, since the varied connection may leave the solution space. The original connection jet is on shell. Its evaluation therefore effects the reduction $r$ only after differentiation. The test has exactly one nonzero derivative at the origin, of multi-index $\alpha$ with value one. Equations (5), (8) and (9) show
$$
 \lim_K q_{\alpha,K}=r[\partial^\alpha h]\delta_{h,V}(sP)\;.
 \tag{10}
$$
The weak-coupling limit and the finite coefficient extraction commute by the uniform background derivative estimates. There is no simultaneous choice of a physical background amplitude decaying faster than the link fluctuations.

**Rate in the reference data.** In fact the error in (10) is $O(\beta^{-1})$ at each fixed order. To check this directly, invert every displacement simultaneously. The product law is invariant, the force is odd, and the constant and quadratic terms of $u_e^bJ_P$ give zero in the force integral on a symmetric chart. The force has no quadratic term either. The cubic Taylor remainders paired with a linear term cost $O(\beta\,\mathbb E|\xi|^4)=O(\beta^{-1})$. In the divergence and ordinary-stencil averages the linear term vanishes by the same symmetry. For the covariance in (7) write $z=\sqrt{\beta}\xi$. On a small fixed chart the scaled Haar density differs from its constant value after removal of the scaling factor by $O(|z|^2/\beta)$, by inversion symmetry. The exponential differs from $\exp(-3|z|^2)$ by at most $C\beta^{-1}|z|^4\exp(-c|z|^2)$, using the quartic error and quadratic lower bound. Both errors are integrable with the second moment. The omitted Gaussian tail is exponentially small. Dividing the two integrals proves the same rate for the covariance. All bounds persist under the finitely many background derivatives used above. In particular $N_{D,\beta}=1+O(\beta^{-1})$.

## 5. The projection estimate for a divergent contact

We need a slight strengthening of [P, lines 2018–2028](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2018). That argument applies immediately to a zero response with controlled microscopic coefficients. It permits subtraction of a bounded response. In (6) the response being subtracted can diverge. A bound on the inverse of $A_{D,K}$ alone would be insufficient.

**Lemma.** Fix the dimension bound $D$ and the corresponding straight history of P. Let $B_K$ be in any fixed finite span of invariant link polynomials on a fixed stencil with coefficient norm at most $C a^{-D-1/8}$. Define
$$
 \mathcal P_K B_K=\mathcal F_{D,K} A_{D,K}^{-1}\mathcal C_{D,K} B_K\;.
$$
Then $\mathcal P_K B_K$ has a representation in the dimensionless bare basis with coefficient norm at most $C' a^{-D-1/8}$. The reflected cell bound of $B_K-\mathcal P_K B_K$ tends to zero geometrically at any fixed positive margins. The constants can depend on the stencil and reference grid. No bound on $\mathcal C_{D,K}B_K$ is assumed.

**Proof.** Use the bare column itself to define the projection. It has exactly the same span and the same exterior projection as the simultaneous column at late cutoff by [P, lines 1996–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1996). Work at the first controlled grid after the bounded initial transient. The map from bare column coefficients to its physical coordinates there has a bounded inverse by [P, lines 1155–1163](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1155). Use the sections $S_i$ propagated from this column with the same linear adjustments for the extra stencil. Let the number of remaining steps be $k$, with $M^k\asymp a^{-1}$ at fixed end. Set
$$
 b_1=M^{D+1/8},\qquad a_1=M^{-D-1/4},\qquad
 \theta=a_1b_1<1,\qquad B_*=C b_1^k\;.
$$
The transient costs a fixed multiplier. Write the extra mark at step $i$ as $S_i p_i+e_i$, with zero physical reading on $e_i$. By [P, lines 1093–1110](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1093),
$$
 \|e_i\|\leq C a_1^i B_*,\qquad
 p_{i+1}=D_i p_i+t_i,\quad |t_i|\leq C a_1^i B_*,
 \quad \|D_i^{-1}\|\leq b_1\;.
$$
Use P's remainder norm on the $e_i$. First match the **end reading** exactly by a member $G_K$ of the bare span. Its starting coordinate is
$$
 p_0+\sum_{i=0}^{k-1} D_0^{-1}\cdots D_i^{-1}t_i\;.
$$
Its norm is at most $C B_*(1+b_1\sum_{i\geq0}\theta^i)$. Hence its microscopic coefficients are $O(B_*)$. In particular the difference $B_K-G_K$ starts with this same bound, ends with zero reading and has remainder of size $O(a_1^k B_*)$ at the end.

Apply the backward estimate of P to that difference. At $j$ steps above the end, both coordinates are bounded by $C R^j a_1^k B_*$ with fixed $R>1/a_1$. These are admissible units for the original stencil since $R^k a_1^k\geq1$. The full finite-period discrepancy estimate [P, lines 1113–1127](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1113) therefore applies. In particular
$$
 |\mathcal C_{D,K}(B_K-G_K)|\leq C_f a_1^k B_*\;.
$$
This upper bound uses the bounded representative of the exterior test on the fixed reference cube, the terminal absolute marked integral in these units and the positive denominator. The adjustments still integrate to zero because the test misses their differentiated bonds. This is the comparison used in [P, lines 1407–1411](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1407). The lower bound (E4) alone would give the opposite direction of control.

Correct the remaining exterior error with $\mathcal F_{D,K}A_{D,K}^{-1}\mathcal C_{D,K}(B_K-G_K)$. By [P, lines 1393–1397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393) its microscopic coefficient cost is at most $C b_1^k a_1^k B_*=C\theta^k B_*$. The corrected member is exactly $\mathcal P_K B_K$ by uniqueness of exterior matching on the bare span. This proves the claimed coefficient bound. The residual has zero test, so P's negligible-stencil argument gives the reflected cell conclusion. $\square$

For $0\leq D<4$ only the identity occurs as a physical coordinate. One may use the normalised expectation on a fixed reference cube for this coordinate. Its response on the constant is one. The same proof needs only the contraction on the complement of constants and the fixed-cube upper bound. The start section is the constant itself. In P's spectral argument there are no nonconstant invariant Maxwell polynomials in this weight range, so the physical rows in positive ordinary degrees are empty. The degree-zero row is kept throughout.

### Applying the lemma

For the first time in the physical matching argument, differentiate the ordinary calibrated stencil. Put
$$
 B_{\alpha,K}=X_{\alpha,y}^a F_K(P)(y)\;.
$$
For every spectator $Z$ missing the varied bonds, ordinary Haar integration gives
$$
 \langle H_{\alpha,K} Z\rangle=\langle B_{\alpha,K}Z\rangle\;.
 \tag{11}
$$
The identity applies to the exterior tests on the reference cube, including their fixed numerical denominators. Thus $\mathcal C_{D,K}H_{\alpha,K}=\mathcal C_{D,K}B_{\alpha,K}$. It also applies with other local factors a fixed distance away and to separated reflected copies. The polynomial $B_{\alpha,K}$ has a fixed stencil. On a fixed basis of bare words a link derivative costs only a fixed factor. By P's coefficient bound and the power in (2),
$$
 \|B_{\alpha,K}\|_{\rm coeff}
 \leq C a^{1+|\alpha|-w}a^{-d-1/8}
 = C a^{-D-1/8}\;.
 \tag{12}
$$
There is no factor $\beta$ in (12). Using the raw force product for this estimate without (11) would have lost this point.

It follows from (6) and (11) that in separated products $\widehat H_{\alpha,K}$ can be replaced **exactly at finite cutoff** by
$$
 \widehat B_{\alpha,K}
   =(1-\mathcal P_K)B_{\alpha,K}+
                     \mathcal F_{D,K}q_{\alpha,K}\;.
 \tag{13}
$$
The first term has a vanishing cell bound by the lemma. For the second term use (10) and the uniform fixed-margin bounds of P. This proves (A), with uniformity on compact separated windows and in the larger periods of P. The independent-cell inequality allows simultaneous replacements at any finite number of mutually separated centres. For $D<0$ the raw differentiated stencil tends to zero even in supremum norm by (12). The same cell estimate for mixed products then applies.

Notice the two different uses of the equation. The reference measurement specifies the finite part without a continuum right side. Haar integration in (11) identifies which *microscopic* exterior projection is subtracted and controls the remainder. The proof of (13) does not replace the full varied stencil by the desired answer as a counterterm.

At a fixed cell side $b$ and positive margins the proof gives a quantitative comparison with the ordinary field **at the same cutoff**. With $Q=r[\partial^\alpha h]\delta_{h,V}(sP)$ and $\mathfrak n$ the [reflected cell quantity of P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1300), we obtain
$$
 \mathfrak n_{K,T,b}\big(\widehat H_{\alpha,K}-\mathcal F_{D,K}Q\big)
 \leq C_b\big(\theta^k+\beta^{-1}\big)\;.
$$
Indeed in the fully reflected expectation the copies have disjoint varied bonds, so (11) can be applied successively to replace the product in each copy by the differentiated stencil. Expand the residual plus the ordinary column with coefficient $q_{\alpha,K}-Q$, using the mixed cell inequality and the binomial formula before taking the root. The residual costs $C_b\theta^k$ by the zero-response bound and the column costs $C_b/\beta$ by Section 4. This estimate requires no convergence rate for the ordinary continuum moments.

## 6. Distributional equation and further collisions

We explain how to use (6) once per meeting pair on an arbitrary joint test. This also gives a bound needed when ordinary points approach one another.

**Growth of the surviving insertions.** Give (13) weight bound $D$. For separated or coincident lattice centres the analogue of [P, lines 2092–2114](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2092) holds for any fixed list of these insertions and ordinary fields. In the notation of that proposition, with $d_i$ the respective bounds and $\delta$ the minimum separation capped at one,
$$
 \left|\left\langle\prod_i U_{i,K}(y_i)\right\rangle\right|
 \leq C\max(a,\delta)^{-\sum_i(d_i+1)}\;.
 \tag{14}
$$
Here is the check for the extra residual in (13). When $\delta/a$ is bounded use (12) and the lemma. Otherwise use the same separate reflected subcells as in P, ending at a compatible grid $j=\log_L(1/\delta)+O(1)$, finer than the fixed reference ends. If this stop is within the initial transient the first estimate suffices. For a zero-test residual at weight $D$, the bound at the reference end is $C\theta^k$ by [P, lines 2020–2024](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2020). At $l$ steps above that end use (G6) with $R=M^{D+3/8}$, which is strictly greater than both $1/a_1$ and $b_1$. Indeed the backward recursion is bounded by the geometric convolution of $b_1^{l-i}a_1^{-i}$, so this choice leaves slack. The single mark at $j$ therefore costs at most $C M^{l(D+3/8)}$ in the original units. For the preceding steps use the same backward bound relative to that budget, enlarging the geometric cost for earlier depths in the multiple-mark estimate if necessary. The estimates for terminal discrepancies and the fixed sixteen copies use [P, lines 1119–1127](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1119). The terminal mass and pressure losses are polynomial in $2+j$, absorbed by the gap to $D+1$. The second term in (13) has bounded coordinates and the original estimate of P. Multiplication of the cell bounds proves (14), also for cumulants by their finite partition expansion.

Let $\varphi(x,y_1,\ldots,y_m)$ be smooth with compact support, or smooth on the torus. For each $j$ put
$$
 J_{j,\alpha}\varphi(\mathbf y)
       =(\partial_x^\alpha\varphi)(y_j,\mathbf y)\;.
$$
In the unrenormalised moment with one equation variable $x$, subtract for each ordinary slot $j$ and $|\alpha|\leq d_j+w-1$ the insertion
$$
 \mathcal F_{D,K}(p_{j,\alpha,K}-q_{j,\alpha,K})(y_j)
        \,J_{j,\alpha}\varphi(\mathbf y)
 \tag{15}
$$
times the remaining fields, summed with the ordinary measure $a^{4m}$. Here $D=d_j+w-1-|\alpha|$ and the data in (6) are computed for $P_j$. Formula (15) is supported on the actual diagonal $x=y_j$. It makes no reference to another spectator or to its position.

Apply Haar integration to the original moment before subtracting (15). Its right side is a sum of differentiated slots. Expand the test about each $y_j$ through order $d_j+w-1$ in $x$. The Taylor coefficients in that slot are exactly $B_{j,\alpha,K}$. Thus (15) gives (13) for these terms, also when some ordinary positions coincide, since the product rule was used before any expansion. No assertion of (11) with overlapping spectators is needed here.

For the remainder, each displacement is $a n$ with $n$ in a fixed finite set. Divide its test remainder by $a^{d_j+w}$, leaving a smooth function of $\mathbf y$ with every fixed seminorm bounded uniformly by higher seminorms of $\varphi$. This follows by the integral Taylor formula with $n$ fixed. The corresponding local differentiated insertion, multiplied by $a^{d_j+w}$, has supremum norm $O(a^{7/8})$ by (12) before displacement powers. It tends to zero in separated products by the cell inequality and satisfies (14) with weight bound zero. This argument avoids Taylor orders growing with the number of spectators.

Now extend on the remaining ordinary variables by [P, lines 2116–2148](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2116). For connected functions use the same midpoint subtraction with degree $\sum_i(d_i+1)$ and the indicated slot bounds. For a singleton retain its ordinary sum. For moments use the corresponding partition formula. This adds terms only on ordinary diagonals. By (14) and the Taylor estimate of P the contribution from minimum distance below $\eta$ tends to zero uniformly as $\eta\downarrow0$ after subtraction. The extra remainder terms just described have uniformly bounded test seminorms and vanish away from these diagonals, hence vanish in the extension. On the Taylor terms the surviving label (10) is homogeneous of weight $D$ or zero. Thus the extension on the limiting fields is precisely the one of P with those homogeneous slot weights. When $D=0$ a constant has vanishing connected functions of order greater than one.

Consequently, with ordinary extended moments $S_m$ and $\mathfrak D_{V,\alpha}P=r[\partial^\alpha h]\delta_{h,V}(sP)$, the limit is
$$
 \boxed{\displaystyle
 S_{\mathcal E_V;P_1,\ldots,P_m}(\varphi)
  =\sum_{j,\alpha}
   S_m(P_1,\ldots,\mathfrak D_{V,\alpha}P_j,\ldots,P_m)
                   (J_{j,\alpha}\varphi).}
 \tag{16}
$$
The connected equation follows by applying Haar integration to the formal logarithm as in [the first note, (3)](DYSON_SCHWINGER_YM4.md#1-the-equation-on-the-original-links). In distribution notation the coefficient is multiplied by $(-1)^{|\alpha|}\partial_x^\alpha\delta(x-y_j)$. The empty-list equation is zero. The estimates use the original volume-independent calibration and give the limit along P's common periodic subsequences. The restrictions on the right preserve Schwartz tests, so the infinite-volume result is tempered.

### More than one variation

For ordered products use the transpose convention [of the first note, (11)](DYSON_SCHWINGER_YM4.md#4-an-example-and-repeated-variations). In particular the marked product is $X_1^\top\cdots X_l^\top1$, where $X^\top B=\mathcal E_K(X)B-XB$. At a meeting with one ordinary field, choose $S$ large enough for the iterated stencil, including the coefficients of earlier vectors that later derivatives can hit. For the given order take a common enlarged set for all these directions. The dimensionless reference experiment uses
$$
 \mathbb E_{\beta,B}
    \left[(Y_1^\top\cdots Y_l^\top1)J_P\right]
$$
with the transpose computed for (3), and one displacement monomial for each direction. This only uses the force, the explicit vector coefficients and their derivatives in the transpose product. The ordinary field remains undifferentiated in the prescription. The target weight is $D=d+\sum_i(w_i-1-|\alpha_i|)$.

For the proof, finite Haar integration on the free links identifies the last expectation with $\mathbb E_{\beta,B}Y_l\cdots Y_1 J_P$. Concentration gives convergence with all fixed background derivatives. The smooth-stencil argument in (9) iterates. More explicitly, apply the array flow $U_e\mapsto\exp(\epsilon t R_e)U_e$ for each variation, evaluating its coefficient on the current array. Take one derivative in each parameter in the order giving $Y_l\cdots Y_1$. The leading coefficient of $U_e=1+t A_\nu(z)+O(t^2)$ changes to $A_\nu+\epsilon h_\alpha V_\nu(A)$. A smooth $O(t^2)$ error in an edge is a tangent $t^2$ times a bounded smooth array integrated along an interpolation of the edges. By the opposite-edge cancellation in Section 4 its normalised jet error is $O(t)$. These estimates hold with all the required parameter derivatives by the same difference formulas. Induction gives the coefficient of the successive classical variations with reduction only at the end.

At the physical cutoff distribute the ordered derivatives over the ordinary slots by the product rule. For each nonempty group assigned to one slot subtract (6) for its own transpose moment, using the same order within the group. More precisely on each assignment and displacement coefficient expand the product of the adjusted differentiated slots (13). Keep the term with no counterterms as the original differentiated product, and add every term with at least one negative counterterm. This gives the definition on partial diagonals including intersections. In the unsubtracted terms Haar integration is exact. Each grouped differentiated stencil has the bound (12) with its own $D$, since a fixed number of link derivatives has bounded cost on a fixed bare word. Joint Taylor expansion in the displacements to each assigned point leaves the same $O(a^{7/8})$ bound after taking the powers out of the test. Use (14) on the remaining slots. This yields (16) with the sum over assignments and the ordered variation for each slot. Averaging over the orders gives the symmetric convention. This statement concerns the specified transpose products, which include derivatives of preceding equation insertions at their mutual contacts.

## 7. A nonzero contact and two checks

Take $E=\frac14\sum_{\mu,\nu} F_{\mu\nu}\cdot F_{\mu\nu}$ with its usual representative, fix $\lambda$, and set $V_\nu=F_{\lambda\nu}$. The direction has weight two. For $h(z)=z^\rho$ the direction vanishes at the centre but its first derivative does not. Differentiating the plaquette symbol in (9) gives
$$
 \mathfrak D_{V,e_\rho}E
    =r\sum_\nu F_{\rho\nu}\cdot F_{\lambda\nu}\;.
 \tag{17}
$$
For $h=1$ the Bianchi identity gives $\mathfrak D_{V,0}E=r(\partial_\lambda E)$. Thus in the joint distribution the energy slot contributes
$$
 \delta(x-y)\,[r(\partial_\lambda E)](y)
   -\sum_\rho\partial_{x^\rho}\delta(x-y)
         \left[r\sum_\nu F_{\rho\nu}\cdot F_{\lambda\nu}\right](y)\;.
$$
Here brackets mean insertion into the remaining moment. A derivative inside a label must still be converted using [P's derivative matrices](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2044) before interpreting it as a derivative of the renormalised field.

At $\rho=\lambda$ take a constant abelian curvature with only $F_{\lambda\sigma}=T\ne0$ and its reversed component nonzero, with $\sigma\ne\lambda$. It is realised by $A_\sigma=x^\lambda T$, other components zero. It solves the equation and gives $|T|^2$ in (17). This label is nonconstant. By the uniform reflected nondegeneracy in [P, lines 1994–2008](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1994) it has a nonzero connected pairing with a separated ordinary probe at a fixed physical distance. Choose the variation test linear near the energy and zero near the other probe. With its value zero at the centre, this isolates the derivative contact in a genuine correlation. One can take the energy at a fixed point and smear the equation variable first, or use the continuity off the ordinary diagonals and approximate that point. The coefficient survives the common infinite-volume limit.

Two internal checks concern the finite prescription.

* For $P=1$ the integral (4) is exactly zero by Haar invariance even before taking $\beta$ large. The physical projection also vanishes. There is no contact with the identity.
* If the input vector is an exact infinitesimal lattice gauge transformation, its action on every invariant ordinary mark is zero. For the same gauge vector on the **whole** read stencil the conditional reference integral vanishes as well, by integration over the free links. For a continuum gauge variation $D_\nu(h\omega)$ the corresponding continuum statement follows by combining the $h D_\nu\omega$ and $(\partial_\nu h)\omega$ variations before imposing the equation. Each curvature jet then varies by the same infinitesimal conjugation, so (16) vanishes. No separate regularisation of the two terms is necessary for this check.

## 8. What is determined and what is still a convention

### A direct comparison with the nearest-pair prescription

There is a second concrete conclusion. If one appends the equation density to the ordinary list and applies [P's nearest-pair Taylor subtraction](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2116) indiscriminately to the **whole** list, the result with one equation insertion is zero, including on the diagonals.

Indeed let the equation density at $x$ be $a^{-4}$ times (1) with $h$ the lattice indicator at $x$. Its supremum is at most $C(1+\beta)a^{-w-3}$, since each incident force is bounded and the stencil is fixed. The tuning in W gives $1+\beta=O(1+K)$, so the bound is at most $C a^{-(w+4)}$. For the connected function with $m\geq1$ ordinary fields take the Taylor order in P with weight $w+3$ at the equation slot,
$$
 p=w+4+\sum_{j=1}^m(d_j+1)\;.
$$
The fixed-stencil bounds and the finite cumulant formula give an absolute bound $C a^{-p}$. The connected Haar identity makes the function zero unless some ordinary stencil reads a varied bond. On this support the minimum pair distance is at most $C a$. At an exact collision P's subtracted test is zero. Elsewhere on the support it is bounded by $C a^{p+1}$ times a fixed test seminorm by [P, lines 2124–2131](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2124). The subtracted sum is consequently $O(a)$ on each fixed torus or compact window. For the singleton the expectation of the equation is zero already. In the moment expansion every partition has one such vanishing block and all other blocks have convergent ordinary extensions. The mixed derivative version of the same estimate proves vanishing on joint tests.

By (17) the result of (16) differs from this zero extension even with the ordinary probes kept mutually separated. The order of operations therefore has observable consequences. We first measure and renormalise the equation contact, then extend the remaining ordinary variables. P itself only uses the nearest-pair rule on the ordinary reduced labels and explicitly leaves identities at collisions open.

### Normalisation and its freedom

The condition uses only Wilson integrals, the bare input stencils, the section of P and finite-dimensional coefficient extraction. It does not prescribe the value of (17), the sign of its derivative distribution or any coefficient of (16) by hand. The covariance (7) and the cancellation with the divergence determine the classical operation. The projection lemma then shows that a subtraction **within the ordinary field span** suffices at every fixed weight. This is stronger than replacing the entire varied stencil by an assigned field.

Several choices in the reference experiment are immaterial. Subdivision beyond the fixed separation leaves (3) unchanged. Extra active edges on which $J_P$ does not depend contribute no differentiated term in (8). The remaining displacements still concentrate at their backgrounds. More generally the calculation of (8) works for independent smooth positive link laws concentrating at their prescribed products if their insertion is the negative logarithmic derivative of the same law, with divergence included. This last assertion follows by Haar integration on the free links and differentiation after right translation for laws of the form $k(W_e)$ independent of $B$. The physical proof here uses the actual Wilson law (3).

There is nevertheless a genuine normalisation condition. To see why one cannot infer it from separated data, keep (1) and every ordinary field and replace $q_{\alpha,K}$ in (6) by $q_{\alpha,K}+L_\alpha P$ with any fixed linear map into the same weight space respecting the symmetries being imposed. The separated equation insertion and the ordinary correlations are unchanged. The contact changes by the derivative of a delta function with that ordinary field as coefficient. For example, rescaling the full first-derivative tensor in (17) changes a detectable contact while preserving its tensor type. Such a change violates our additional reference measurement. Requiring further joint Ward identities may restrict the choices.

The justified claim is an independently **normalised product** satisfying a continuum Dyson–Schwinger equation under the stated conditional Wilson calibration. There is no derivation of a unique contact extension from the four original manuscripts alone. In particular the proof does not show that the raw coefficients $p_{\alpha,K}$ converge without subtraction, or that an arbitrary pre-existing product extension satisfies (16). It does not identify a separately existing gauge potential distribution, a normalised stress tensor or a continuum area derivative of a Wilson loop. The analytic steps requiring the most scrutiny are the uniform projection estimate for divergent data, its use at shrinking cell sizes in (14), and the weight-four remainder estimate (28) below.

## 9. A divergent physical contact

Here is a check that distinguishes the reference coefficient in (5) from the physical response in (6). It uses the original measure all the way to the moment at issue. We take $P=E$ as in [P, lines 125–141](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L125), write $d_G=\dim G$, and keep the signed-permutation convention before any further finite change of labels. The conclusion is that **the physical coefficient before subtraction can diverge even when the reference coefficient tends to zero**.

### 9.1. The energy stencil and its Laplacian

In the skew convention put $f(P)=\Pi_{\rm sk}(P-P^{-1})/2$. Let $J_E$ be the signed-permutation average of
$$
 \frac12\sum_{\mu<\nu}|f(P_{\mu\nu})|^2
$$
at the observation site. The average acts on the whole polynomial. This is the weight-four energy in the bare column used here. The colour metric is $-\operatorname{tr}(XY)$ and the sum has six terms. By signed-permutation symmetry, the only nonconstant reflection-even invariant scalar through weight four is $E$. Thus for the physical column
$$
 F_K(E)=z_K J_E+c_K 1\;.
 \tag{18}
$$
The coefficient $z_K$ includes the full power of the mesh in dimensionless stencil coordinates. No asymptotic formula for $z_K$ will be needed.

Let $\Delta_S=\sum_{e\in S,b}L_{e,b}^2$, with $S$ containing the full stencil. At the identity,
$$
 \Delta_S J_E(1)=24d_G\;.
 \tag{19}
$$
Indeed on varying one of the four distinct links of one plaquette by $e^{tT_b}$, the projected skew part is $\pm t T_b+O(t^2)$ at the flat field. The second derivative of its squared norm divided by two is one. The count is six plaquettes times four links times $d_G$ colours. Averaging the rotated stencils preserves this number. More generally the same calculation holds whenever the plaquettes in the stencil are identity, since the generator then enters up to sign and unitary transport. By smoothness and boundedness on the group,
$$
 |\Delta_S J_E-24d_G|\leq C\sum_{P\text{ in the stencil}}|P-1|\;.
$$
For example, for each link separately one may cyclically base the plaquette at the varied link so that the varied holonomy is $e^{\pm t T_b}P'$ up to cyclic conjugation. The summand is a class function and $|P'-1|=|P-1|$.

The [small plaquette estimate in the first note](DYSON_SCHWINGER_YM4.md#proof) gives $\langle |P-1|^2\rangle=O((1+\log\beta)/\beta)$ uniformly on the physical and reference tori. The estimate uses only the Haar ball bound and Wilson tuning and applies on each fixed short reference torus as well. At the fixed reference end, each component of $\mathcal C_{D,K}$ is a bounded linear combination of expectations against uniformly bounded exterior functions by [P, lines 1183–1191](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1183) and [1260–1265](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1260). Write $\epsilon_K=((1+\log\beta)/\beta)^{1/2}$. We obtain for $D=4,6$
$$
 \|\mathcal C_{D,K}J_E\|\leq C_D\epsilon_K^2,\qquad
 \mathcal C_{D,K}\Delta_S J_E
      =24d_G\,\mathcal C_{D,K}1+O_D(\epsilon_K)\;.
 \tag{20}
$$
In particular $|z_K|\geq c/\epsilon_K^2$ for large $K$. Indeed $A_{4,K}^{-1}\mathcal C_{4,K}J_E$ has $E$ component $1/z_K$ by (18), and the inverse is uniformly bounded. An additive vacuum subtraction in $c_K$ cannot change this argument.

### 9.2. Varying along the force

Take $V_\nu=\sum_\mu D_\mu F_{\nu\mu}$ of weight three and the exact backward-difference stencil from [the first note, (4)](DYSON_SCHWINGER_YM4.md#the-sign-and-power-of-the-mesh). Its dimensionless coefficient is $v_e^b=L_{e,b}H$. This sign corresponds to the positive gradient of $H$. With $\alpha=0$ we have $D=6$ and
$$
 B_{0,K}=a^{-2} z_K\sum_{e\in S,b}(L_{e,b}H)L_{e,b}J_E\;.
$$
The subscript zero refers to the constant test jet at $y$. All differentiated links are disjoint from the exterior tests. Thus (11) and a **second** Haar integration give
$$
 \mathcal C_{6,K}H_{0,K}
 =\mathcal C_{6,K}B_{0,K}
 =\frac{a^{-2} z_K}{\beta}\mathcal C_{6,K}\Delta_S J_E\;.
$$
The first integration uses the score including $\beta$. In the second one, moving $L_{e,b}$ off the Boltzmann density costs $1/\beta$. Since $A_{6,K}^{-1}\mathcal C_{6,K}1$ is exactly the identity label, (20) gives
$$
 \boxed{\displaystyle
 p_{0,K}=\frac{a^{-2}z_K}{\beta}
             \big(24d_G\,1+O(\epsilon_K)\big).}
 \tag{21}
$$
All errors here are in the fixed label norm. In particular $|p_{0,K}|\geq c\,a^{-2}/(1+\log\beta)$. The same leading scalar appears in the physical expectation of $H_{0,K}$ with no spectators. Although the leading term is a multiple of the identity, the estimate does not bound the absolute remainder after subtracting that leading term. Formula (6) uses the full response.

On every solution $V=0$ together with its derivatives, so (10) gives $q_{0,K}\to0$. The limit of the **adjusted** contact is zero. Thus equating the bare conditional reading to the unadjusted response of the renormalised field would give a false result. In particular a proof of $p_{\alpha,K}-q_{\alpha,K}\to0$ is impossible in this generality.

### 9.3. A nonzero limiting label with the same problem

Even a direction which survives reduction can require a divergent subtraction. Fix one $\lambda$ without summing it and use $V_\nu^{(\lambda)}=D_\lambda F_{\nu\lambda}$. Take the corresponding summand of (4) in the first note. The sum over the four $\lambda$ gives the direction in Section 9.2. In the original periodic expectation with no exterior test the four raw contributions are equal by coordinate permutations about the observation site. Hence
$$
 \langle H^{(\lambda)}_{0,K}\rangle
  =\frac{a^{-2}z_K}{\beta}\big(6d_G+O(\epsilon_K)\big)\;.
 \tag{22}
$$
This is a statement about the ordinary periodic expectation. An exterior test with a preferred normal need not have this permutation symmetry. Since the adjusted expectation is bounded by Section 5 and the ordinary field means through weight six are bounded, the corresponding $p^{(\lambda)}_{0,K}$ must also be unbounded in norm.

For $\lambda=1$ take the abelian solution $A_2=(x_1+c x_1^3-3c x_1 x_0^2)T$, all other components zero, with $T\ne0$ and $c\ne0$. Its coefficient is harmonic and independent of $x_2$, and all brackets vanish. Then $V_2^{(1)}=-6c x_1 T$ and the other components vanish. At the origin $\delta_{1,V^{(1)}}E=-6c|T|^2$. The reduced label is nonconstant, so the adjusted contact has a nonzero separated test by P. Permutation gives the other directions. Equations (21)–(22) concern full moments. An identity counterterm alone is invisible to connected tests with a nonempty remaining list.

### 9.4. Exact energy mixing for SU(2)

Take the defining two-dimensional embedding for both action and stencil. The leading divergence in (21) is scalar. To decide whether a vacuum subtraction suffices, we can compute the nonconstant coefficient exactly in this case.

Put $w(P)=\operatorname{Tr}(P)/2$, which is real on $SU(2)$. The one-plaquette summand of $J_E$ is
$$
 j(P)=\tfrac12|f(P)|^2=\tfrac12(1-w(P)^2)\;.
$$
Indeed $P+P^{-1}=2w(P)1$ and the skew part is traceless. In the chosen metric the three skew Pauli matrices are orthonormal. On each of the four bonds, $\Delta_e w=-3w$ and $\sum_b(L_{e,b}w)^2=1-w^2$. The first identity follows by squaring the generators. For the second, cyclically base the plaquette at that bond and take the squared components of its skew part. Reversal changes only signs and frames. Thus
$$
 \Delta_e j=3w^2-(1-w^2)=3-8j,\qquad
 \Delta_S J_E=72\,1-32J_E\;.
 \tag{23}
$$
The four bonds act on each of the six summands. The same linear relation survives signed-permutation averaging. Its constant $72$ agrees with (19).

Substitute (23) into the two Haar integrations of Section 9.2. With $E$ on the right denoting the energy label in the simultaneous column, for all sufficiently late cutoffs we have exactly
$$
 \boxed{\displaystyle
 p_{0,K}=\frac{a^{-2}}{\beta}
       \big((72z_K+32c_K)\,1-32 E\big).}
 \tag{24}
$$
This uses $A_{6,K}^{-1}\mathcal C_{6,K} F_K(E)=E$ and its counterpart for the identity. Both hold also for the lower-weight calibration of $E$ since the same physical column is used on both sides. No estimate of $z_K$ or $c_K$ is needed for the coefficient of $E$.

For every nonempty list $Y_1,\ldots,Y_m$ which misses the varied bonds, each spectator subproduct also misses them. The same two integrations therefore imply the connected identity
$$
 \kappa_K(H_{0,K},Y_1,\ldots,Y_m)
 =-\frac{32}{a^2\beta}\,
    \kappa_K(F_K(E),Y_1,\ldots,Y_m)\;.
 \tag{25}
$$
Take a reflected ordinary probe at the fixed nondegenerate separation of P. The rightmost cumulant has a nonzero limit and $a^{-2}/\beta\to\infty$. Thus even the connected contact diverges. The coefficient $-32/(a^2\beta)$ has inverse-length dimension two, as required for mixing a weight-six contact into a weight-four field.

For this example (6) adds $+32 F_K(E)/(a^2\beta)$ to the raw product in the nonconstant channel, besides the finite target and the identity correction. It cancels (25) exactly. In fact the residual in (13) has zero correlation with every separated spectator already at fixed cutoff by (23) and Haar integration. The remaining matched label $q_{0,K}$ tends to zero. A different finite addition proportional to $E$, with the appropriate power of the reference scale, would survive connected tests. The Wilson action fixes the divergent coefficient in (25) independently of that choice.

### 9.5. Leading connected coefficient for a general embedding

For a general compact connected simple group with W's faithful unitary embedding, the exact two-term polynomial identity (23) need not hold. Its leading connected consequence has a replacement. The metric matters. Define
$$
 C_{\rm emb}=-\sum_b T_b^2,\qquad
 k_G|X|^2=-\operatorname{Re}\operatorname{tr}(C_{\rm emb}X^2),
 \qquad
 c_{\rm ad}|X|^2=\sum_b|[T_b,X]|^2,\qquad
 \gamma_G=16k_G-2c_{\rm ad}\;.
$$
Here $X$ is in the skew Lie algebra. Both quadratic forms are invariant and hence proportional to the metric by simplicity. The matrix $C_{\rm emb}$ commutes with the group and may have different eigenvalues on different summands of the embedding. We have $k_G>0$. Indeed $\sum_b\|T_b X\|_{\rm HS}^2=k_G|X|^2$ in normalised Hilbert–Schmidt norm, and vanishing would imply $X^2=0$, hence $X=0$. The same sum with $X T_b$ is equal to it. The commutator inequality thus gives $c_{\rm ad}\leq 4 k_G$ and $\gamma_G>0$.

For $j(P)=\tfrac12|f(P)|^2$ let $\Delta_G$ act on the single group argument. We first show
$$
 (\Delta_G j)(e^X)
  =d_G-(4k_G-c_{\rm ad}/2)\,j(e^X)+O(|X|^4)\;.
 \tag{26}
$$
In this calculation extend $\Pi_{\rm sk}$ to all matrices by real orthogonal projection for the normalised Hilbert–Schmidt metric. Then $f(P)=\Pi_{\rm sk} P$. We have
$$
 \begin{aligned}
 f(e^X)&=X+O(|X|^3),\\
 L_b f(e^X)&=T_b+\tfrac12[T_b,X]
                   +\tfrac12\Pi_{\rm sk}(T_b X^2)+O(|X|^3),\\
 \Delta_G f(e^X)&=-\Pi_{\rm sk}(C_{\rm emb} e^X).
 \end{aligned}
$$
The skew part of $T_b X$ is $[T_b,X]/2$. In $\sum_b|L_b f|^2$ the quadratic term from the commutators is $c_{\rm ad}|X|^2/4$, while the cross term with $T_b X^2$ is $\operatorname{Re}\operatorname{tr}(C_{\rm emb}X^2)=-k_G|X|^2$. The term $f\cdot\Delta_G f$ contributes another $-k_G|X|^2$. Their sum is $\Delta_G j$. Both $j$ and $\Delta_G j$ are even under inversion, since inversion interchanges the left and right Laplacians. Thus no cubic term remains. Using $j(e^X)=|X|^2/2+O(|X|^4)$ gives (26).

Each of the four links acts by the same group Laplacian on a plaquette function, by bi-invariance. We therefore have the exact decomposition
$$
 \Delta_S J_E=24d_G\,1-\gamma_G J_E+R\;,
 \tag{27}
$$
where $R$ is a fixed invariant scalar link polynomial whose Taylor coefficients at the trivial field vanish through ordinary degree three. Signed-permutation averaging preserves this property. We must control $z_K R$ in separated connected products. Small plaquette concentration by itself does not do this because $z_K$ grows.

**Use of the weight-four projection.** Apply the proof of Section 5 at $D=4$ to the fixed stencil $R$, keeping its initial size $B_*=O(1)$. With $k$ the number of controlled steps the residual has fixed-margin cell bound $O(a_1^k)$, and the final correction to the end-reading match costs $O(\theta^k)$ in bare coefficients. Indeed one can apply the lemma to $b_1^k R$ and divide its residual estimate by $b_1^k$. We claim the bare coefficients of $\mathcal P_K R$ are $o(1)$.

At weight four the only physical Taylor readings are in ordinary degrees zero and two. For every fixed number of initial steps the degree-zero and degree-two readings of the propagated $R$ tend to zero. To see this, the deterministic maps on jets are lower triangular in ordinary degree. The controls in each degree have no deterministic contribution at lower degrees. The errors on the bounded number of steps tend to zero as the grid indices tend to infinity, by [P, lines 1071–1080](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1071) and [the preliminary steps](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1159). The vanishing jets of the initial stencil therefore suffice. In the notation of the proof of Section 5, $p_0\to0$ and $t_i=p_{i+1}-D_i p_i\to0$ for each fixed $i$, since the $D_i$ are uniformly bounded. In the formula for the matching starting coordinate the $i$th summand is bounded by $C b_1\theta^i$ uniformly in $k$. First take the limit on a finite prefix and then let the prefix length grow. The matching coordinate tends to zero. The bounded starting inverse and the final $O(\theta^k)$ correction give the claimed $o(1)$ in the bare basis.

Average the resulting approximation over signed permutations. The fixed-normal exterior test need not have that symmetry, but both $R$ and the microscopic law do, and the reflected bound holds on each of the finitely many transformed cells. The scalar part of the bare column through weight four is spanned by $1,J_E$. Hence
$$
 R=\lambda_K\,1+\eta_K J_E+R'_K,\qquad
 |\lambda_K|+|\eta_K|=o(1),\qquad
 \mathfrak n_{K,T,b}(R'_K)\leq C_b a_1^k\;.
 \tag{28}
$$
By [P, lines 1393–1397](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1393) we have $|z_K|\leq C b_1^k$ at this weight. Thus $z_K R'_K$ has vanishing cell bound. The scalar in (28) disappears in any connected function with at least one spectator, and $z_K\eta_K J_E$ contributes $\eta_K$ times the corresponding connected function of $F_K(E)$.

**Conclusion.** For any fixed nonempty list of mutually separated ordinary point spectators away from the insertion, on the original torus and subsequently along P's common periodic limits, the preceding argument gives
$$
 \boxed{\displaystyle
 \lim_{K\to\infty} a^2\beta\,
    \kappa_{K,T}(H_{0,K},Y_{1,K},\ldots,Y_{m,K})
    =-\gamma_G\,\kappa_T(\mathcal F(E),Y_1,\ldots,Y_m).}
 \tag{29}
$$
Indeed the two Haar integrations give $z_K\Delta_S J_E$ in the rescaled slot against every spectator subproduct. Apply (27)–(28) and the mixed cell inequality. Equation (29) fixes the leading divergent coefficient. It gives no bound tending to zero for the unscaled error after subtracting only that leading term. The exact finite-cutoff cancellation in (25) is special.

For the defining embedding of $SU(N)$ the trace completeness relations in [the first note](DYSON_SCHWINGER_YM4.md#6-the-loop-equation-for-the-fundamental-representation-of-sun) give $C_{\rm emb}=(N^2-1)1$ and $\sum_b T_b X T_b=X$ on traceless matrices. Expanding the double commutator gives $c_{\rm ad}=2N^2$. Consequently
$$
 \gamma_{SU(N)}=12N^2-16,\qquad
 \gamma_{SU(2)}=32,\qquad \gamma_{SU(3)}=92\;.
$$
As an independent check of the group factor, let $w(P)=\operatorname{Tr}(P)/N$. Projecting away the scalar skew part gives
$$
 j(P)=\frac14(1-\operatorname{Re}w(P^2))-\frac12(\operatorname{Im}w(P))^2\;.
$$
By differentiating both occurrences of $P$ and using the trace contraction,
$$
 \Delta_G w(P^2)=(4-2N^2)w(P^2)-2N^2 w(P)^2\;.
$$
Near the identity $\operatorname{Im}w(e^X)=O(|X|^3)$ by tracelessness, so its square contributes only $O(|X|^4)$ after applying the Laplacian. The real parts of $w(e^{2X})$ and $w(e^X)^2$ are $1-2|X|^2$ and $1-|X|^2$ up to fourth order. Substitution gives $\Delta_G j=d_G-(3N^2-4)j+O(|X|^4)$. Counting the four bonds per plaquette recovers the same $\gamma_{SU(N)}$.

For $SU(2)$ this recovers (25). For $SU(3)$ it gives the leading coefficient $-92 g_0^2/a^2$ multiplying the connected energy correlation for precisely the force direction and stencil of Section 9.2. The result uses the marked estimates of P in (28). The group-theoretic coefficient in (26) alone would not justify passage to renormalised spectators.
