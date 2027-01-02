# Dyson–Schwinger equations for the YM₄ observables

We work with the original Wilson measure and the point fields of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L84). We use the four main manuscripts through P and the Wilson loop convergence theorems. The equations on the lattice are exact. For point polynomials we give one choice of contact terms and prove convergence with that choice. For a simple Wilson loop we obtain a continuum identity for the force contracted with the loop without any extra contact prescription.

The principal formulas are the [polynomial equation (7)](#3-continuum-equation-with-one-equation-insertion), the [contour equation (15)](#5-a-continuum-equation-on-a-wilson-contour) and the [force contacts (21)](#7-a-local-force-contact-fixed-by-the-measure). The last calculation gives every fixed moment of the smeared link force in the unfixed measure, including separated polynomial spectators. All statements about limits use the hypotheses and the order of limits of the corresponding manuscripts. These are working derivations.

The [conditional Wilson normalisation](DYSON_SCHWINGER_CONTACTS.md) gives a second route to (7). It fixes a finite part using the bare reference stencil, then matches the physical product by ordinary local counterterms. [Section 9](DYSON_SCHWINGER_CONTACTS.md#9-a-divergent-physical-contact) exhibits a divergent physical contact, including an exact connected subtraction for $SU(2)$ and the leading coefficient for $SU(N)$ in the defining embedding.

## 1. The equation on the original links

Use [W, the lattice theory](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L83). Put $a=uL^{-K}$, $\beta=g_0(K,\bar g)^{-2}$ and
$$
 H(U)=\sum_p(1-\operatorname{Re}\operatorname{tr} U(\partial p)),
 \qquad
 \langle G\rangle_{K,T}
   =Z_{K,T}^{-1}\int G(U)e^{-\beta H(U)}\,{\rm d}U\;.
$$
The trace is normalised in the fixed embedding, each plaquette occurs once and $\mathrm dU$ is normalised product Haar measure on positive bonds. Choose a skew basis $T_b$ orthonormal for $-\operatorname{tr}(XY)$. Let $L_{e,b}$ differentiate $U_e\mapsto e^{sT_b}U_e$ at zero, including the induced change of every inverse. Use smooth functions of the links, with complex linear extension. For a vector field $X$ write
$$
 X=\sum_{e,b}v_e^b L_{e,b},\qquad
 \operatorname{div} X=\sum_{e,b}L_{e,b}v_e^b,\qquad
 {\cal E}_K(X)=\beta XH-\operatorname{div}X\;.
 \tag{1}
$$
Require $v_e$ to transform by conjugation at the starting point of $e$. Then (1) is gauge invariant. Divergence differentiates all dependence on the varied bond, including the transports in $v_e$.

**Cutoff equation.** For any finite list of smooth insertions $G_i$,
$$
 \boxed{\displaystyle
 \left\langle {\cal E}_K(X)\prod_{i=1}^m G_i\right\rangle_{K,T}
 =\sum_{j=1}^m
   \left\langle (X G_j)\prod_{i\ne j}G_i\right\rangle_{K,T}.}
 \tag{2}
$$
Indeed the integral of $L_{e,b}(v_e^b G e^{-\beta H})$ vanishes by left invariance. Sum and take $G=\prod_iG_i$. For the empty list the right side is zero. For connected functions this gives
$$
 \kappa_K({\cal E}_K(X),G_1,\ldots,G_m)
 =\sum_j\kappa_K(G_1,\ldots,XG_j,\ldots,G_m)\;.
 \tag{3}
$$
To prove it, use $G=\exp(\sum_i t_iG_i)$ with commuting $t_i^2=0$, divide by its expectation and extract the coefficient of $\prod_i t_i$. The denominator has constant term one. All field mixing matrices and Wilson divisors are numerical and remain fixed under $X$.

The insertion in [P, lines 213–219](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L213) is $\beta^{-1}{\cal E}_K(X)$. We keep the factor $\beta$ in (1) so the contact coefficient in (2) is one. With P's convention the right side has the extra factor $g_0^2$.

### The sign and power of the mesh

Write $P_{\nu\mu}(x)$ for the oriented plaquette starting along $+\nu$ and then $+\mu$, and $\Pi_{\rm sk}$ for orthogonal projection onto the skew algebra. In the skew convention of [P, line 192](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L192) put
$$
 F^a_{\nu\mu}(x)=a^{-2}\Pi_{\rm sk}
     \frac{P_{\nu\mu}(x)-P_{\nu\mu}(x)^{-1}}{2},\qquad
 D^-_\mu B(x)=
 \frac{B(x)-\operatorname{Ad}_{U(x,x-ae_\mu)}B(x-ae_\mu)}{a}\;.
$$
This curvature is $i$ times the Hermitian one in [P, lines 113–123](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L113). For $e=(x,x+ae_\nu)$, on every configuration with at least three sites per axis,
$$
 a^{-3}\sum_b (L_{e,b}H)T_b
       =\sum_{\mu\ne\nu}D^-_\mu F^a_{\nu\mu}(x)\;.
 \tag{4}
$$
Indeed the forward plaquette contributes $-\operatorname{Re}\operatorname{tr}(T_b P_{\nu\mu}(x))$. The adjacent plaquette has the inverse of $e$ in the same orientation. Differentiating this inverse gives the opposite sign with the plaquette based at $x-ae_\mu$ transported to $x$. Projection and subtraction give (4).

Let $V_\nu$ be any adjoint-covariant polynomial in finitely many curvature jets, with any additional free indices fixed. Let $V^a_\nu$ be a covariant finite stencil from the plaquettes and transports of P. For a smooth scalar test $h$ set
$$
 X^a_{h,V}=a\sum_{x,\nu,b}h(x)V^{a,b}_\nu(x)L_{(x,\nu),b}\;.
$$
By (4) the force part of (1) is exactly
$$
 \beta a^4\sum_{x,\nu,\mu}h(x)
 V_\nu^a(x)\cdot D^-_\mu F^a_{\nu\mu}(x)\;.
$$
Its classical density after division by $\beta$ is $-h V_\nu\cdot D_\mu F_{\mu\nu}$, summing repeated indices. The divergence in (1) is essential for the quantum insertion. Derivatives of the equation follow by shifting covariant differences onto the multiplying stencil and the test, with all shifted terms included in the divergence.

For any fixed list of polynomial insertions and divided Wilson loops away from the support of $h$, the differentiated bonds miss the spectators for small $a$. Thus (2) vanishes exactly there. This proves the separated continuum equation on the torus and in each common periodic limit.

## 2. The contact operation on point fields

Work first with expressions in jets before imposing the field equation. Write $r$ for reduction to P's label space by [P, lines 188–211](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L188). Fix a linear choice $s$ of invariant jet representatives with $rs=1$ and $s1=1$, for example the polynomial representatives in the radial coordinates of P. Specify $V$ as a covariant expression before reduction. Make these choices independently of the spectators.

The variation $\delta_{h,V}$ is differentiation along $A_\nu\mapsto A_\nu+t h V_\nu$ at $t=0$. For any covariant expression $B$ its rules are
$$
 \begin{aligned}
 \delta_{h,V} F_{\mu\nu}
   &=D_\mu(h V_\nu)-D_\nu(h V_\mu),\\
 \delta_{h,V}(D_\mu B)
   &=D_\mu\delta_{h,V} B+[h V_\mu,B].
 \end{aligned}
 \tag{5}
$$
Apply the product rule, keeping test functions fixed. The variation of an invariant scalar is invariant since the direction transforms homogeneously. Define the finite linear maps $C_{V,\alpha}$ by
$$
 r\,\delta_{h,V}(sP)(y)=
 \sum_\alpha (\partial^\alpha h)(y)\,(C_{V,\alpha}P)(y)\;.
 \tag{6}
$$
For jets through $D^jF$ at most $j+1$ derivatives of $h$ occur. If $V$ has weight $w$, a weight-$d$ representative gives coefficients of weight at most $d+w-1-|\alpha|$. This follows by replacing one connection of weight one by $hV$ and counting derivatives hitting $h$.

The choice of section matters. A general variation need not preserve the field-equation ideal. Varying $D_\mu F_{\mu\nu}$ gives a linearised equation with derivatives of $h$. In (6) we choose the finite contact coefficients by varying representatives and calibrating the reduced images. We do not assume that bare variation commutes with the matrix in [P, lines 1379–1391](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1379).

## 3. Continuum equation with one equation insertion

Let $S_m$ denote the ordinary moments with [P's extension on point diagonals](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2116). We keep this extension fixed. For a joint smooth test $\varphi(x,y_1,\ldots,y_m)$ let
$$
 J_{j,\alpha}\varphi(\mathbf y)=
    (\partial_x^\alpha\varphi)(y_j,\mathbf y)\;.
$$
Differentiate before restriction. On infinite volume use compactly supported tests initially.

**Proposition.** There is a product renormalisation for the insertion (1) for which
$$
 \boxed{\displaystyle
 S_{{\cal E}_V;P_1,\ldots,P_m}(\varphi)=
 \sum_{j=1}^m\sum_\alpha
 S_m(P_1,\ldots,C_{V,\alpha}P_j,\ldots,P_m)
        (J_{j,\alpha}\varphi).}
 \tag{7}
$$
The connected version has connected functions on the right. In distribution notation each term carries $(-1)^{|\alpha|}\partial_x^\alpha\delta(x-y_j)$. The coefficient is a distribution in the $y$ variables interpreted by the displayed restriction on tests. This avoids multiplying singular distributions in the same variables. The coefficient may include the identity. On factorised tests the rule replaces the $j$th test $f_j$ by $f_j\partial^\alpha h$. The empty right side is zero.

### Cutoff construction and proof

Write $R_K(P)(y)=[P]_K(y)$, and let $S_{m,K}^{\rm ext}$ be the cutoff moment functional in [P, lines 2135–2148](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2135). For $m=1$ it is the ordinary Riemann sum with measure $a^4$. Use the density $\mathcal E_{V,K}(x)$ defined by $\mathcal E_K(X^a_{h,V})=a^4\sum_x h(x)\mathcal E_{V,K}(x)$. Define
$$
 B_{j,K}(x,y_j)=
 a\sum_{\nu,b} V^{a,b}_\nu(x)L_{(x,\nu),b}R_K(P_j)(y_j)\;.
$$
This is gauge invariant and vanishes unless $|x-y_j|\leq c_j a$ in the periodic metric, since the differentiated stencil has fixed range in lattice units. At each $\mathbf y$ use (2) with $h(x)=\varphi(x,\mathbf y)$. The raw joint functional equals
$$
 a^{4m}\sum_{\mathbf y}\sum_{j,x}\varphi(x,\mathbf y)
 \left\langle B_{j,K}(x,y_j)\prod_{i\ne j}R_K(P_i)(y_i)\right\rangle_{K,T}.
 \tag{8}
$$
There is no further factor $a^4$ in the $x$ sum. It is already included in the definition of the smeared equation.

In (8) make the following replacement at the $j$th slot.
$$
 \sum_x\varphi(x,\mathbf y)B_{j,K}(x,y_j)
 \ \longmapsto\
 \sum_\alpha J_{j,\alpha}\varphi(\mathbf y)\,R_K(C_{V,\alpha}P_j)(y_j)\;.
 \tag{9}
$$
Apply P's ordinary product extension to the resulting $m$ slots. The difference in (9) is an explicit counterterm involving only the two meeting slots, supported in a lattice neighbourhood of their diagonal. It is defined before integration against spectator fields. The coefficient is independent of the state of the spectators. In this version the subtracted cutoff equation is exact with $S_{m,K}^{\rm ext}$ on the right. Equivalently subtract the same counterterm from both sides of Haar integration. The left side then consists of the original equation product plus contact subtractions. No alteration of the action or of a separated observable is involved.

One can insist that the additional subtractions be supported on the exact continuum diagonals already at finite cutoff. In the subtracted part of (9) replace the raw test by its Taylor polynomial around $x=y_j$ through order $b$. Its coefficients multiply the local stencils
$$
 B_{j,K,\alpha}(y_j)=
 \sum_x \frac{(x-y_j)^\alpha}{\alpha!}\,B_{j,K}(x,y_j)\;.
$$
Use the shortest displacement for small $a$. Choose $b$ at least the largest order in (6). To see that the untouched remainder vanishes, the coefficient bound in [P, line 2104](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2104) and the fixed bare basis give
$$
 \sup |R_K(P_i)|+\sup_{e,b'}|L_{e,b'}R_K(P_i)|
 \leq C_i a^{-\Delta_i-1}
$$
in fixed units. Differentiation costs a fixed constant on each dimensionless bare word. Also $\sup|V^a|\leq C a^{-w}$ for maximum weight $w$ by construction. Only boundedly many $x$ occur per $y_j$. The absolute remainder on a fixed compact support is bounded by
$$
 C a^{b+2-w-\sum_i(\Delta_i+1)}
        \|\varphi\|_{C^{b+1}}\;.
$$
Take $b$ large enough to give a positive exponent. This last Taylor order may depend on the whole fixed list. The shrinking-neighbourhood replacement (9) itself is independent of the list length. For connected functions the same proof applies to (3) by the finite partition formula. The ordinary extensions on the remaining variables introduce only their usual diagonal terms.

Finally $J_{j,\alpha}$ is continuous on smooth tests and maps Schwartz tests to Schwartz tests on the diagonal. The convergence in P proves (7) at fixed period and on the same infinite-volume subsequences, with a tempered limit in the latter case. No uniform estimate in $m$ is asserted. The construction works for every finite $m$ and every finite set of weights.

**Scope of the normalisation.** The support statement in (8) is forced. The finite part in (9) is an additional choice. P explicitly leaves Ward identities at collisions open in [its discussion of coincident points](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2088). Applying the nearest-pair subtraction to the raw list including the equation slot [gives zero](DYSON_SCHWINGER_CONTACTS.md#a-direct-comparison-with-the-nearest-pair-prescription). The calculation above exhibits contact counterterms for which (7) holds and proves convergence with them.

## 4. An example and repeated variations

For the energy label $E=\frac{1}{4}\sum_{\mu,\nu}F_{\mu\nu}\cdot F_{\mu\nu}$ choose this representative. Antisymmetry gives
$$
 \delta_{h,V} E
 =h\sum_{\mu,\nu}F_{\mu\nu}\cdot D_\mu V_\nu
  +\sum_{\mu,\nu}(\partial_\mu h)F_{\mu\nu}\cdot V_\nu\;.
$$
Take $V_\nu=F_{\lambda\nu}$ for fixed $\lambda$. The Bianchi identity gives $\sum_{\mu,\nu}F_{\mu\nu}\cdot D_\mu F_{\lambda\nu}=\partial_\lambda E$. Put $B_{\mu\lambda}=\sum_\nu F_{\mu\nu}\cdot F_{\lambda\nu}$. For a remaining list $Y$ of point fields the terms of (7) in which the variation hits $E(y)$ are
$$
 \delta(x-y)\,\langle [r(\partial_\lambda E)](y)Y\rangle
 -\sum_\mu\partial_{x^\mu}\delta(x-y)\,
          \langle [r B_{\mu\lambda}](y)Y\rangle\;.
 \tag{10}
$$
Each entry of $Y$ contributes its own terms by (6). For $h$ constant near $y$ only the first term contributes there. In (10) the derivative inside a label is the classical total derivative before reduction. Replacing its calibrated field by the spacetime derivative of the calibrated energy requires the derivative mixing of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2013). The equation alone does not fix a stress tensor normalisation.

### Any finite number of equation insertions

For the bilinear pairing with density $\exp(-\beta H)$ let $X^\top G=\mathcal E_K(X)G-XG$. From (2) we have $\langle (X^\top B)G\rangle=\langle B XG\rangle$. Consequently
$$
 \left\langle (X_1^\top\cdots X_l^\top 1)G\right\rangle
      =\left\langle X_l\cdots X_1G\right\rangle\;.
 \tag{11}
$$
For two directions the left insertion is $\mathcal E_K(X_1)\mathcal E_K(X_2)-X_1\mathcal E_K(X_2)$. The second term is local to the meeting of the two supports for local stencils, including the one-plaquette range of the action. For disjoint supports with fixed gaps the ordered insertion eventually equals the ordinary product. Averaging (11) over the $l!$ orders gives a symmetric prescription.

Here is the extension of (9) for (11). Distribute the successive differentiations among the $m$ ordinary factors by all functions from $\{1,\dots,l\}$ to $\{1,\dots,m\}$. Keep the inherited order at each factor, including differentiation of earlier vector coefficients. If $i_1<\cdots<i_k$ hit $P_j$, replace that varied stencil by the coefficients of
$$
 r\,\delta_{h_{i_k},V_{i_k}}\cdots
       \delta_{h_{i_1},V_{i_1}}(sP_j)\;.
 \tag{12}
$$
Reduce once at the end. In particular a later variation also acts on an earlier $V$. Expand in the derivatives of the $h_i$ and use the calibrated fields of the coefficients. For an empty fibre keep $P_j$. Apply $S_m$ to the resulting list and sum over assignments. For a joint test take the indicated partial derivatives in the equation variables and set each equal to the corresponding $y_j$. This specifies the whole ordered functional, also at intersections of diagonals.

To verify convergence, after each variation the varied stencil extends by at most the fixed range of the new vector. Thus for each assignment every equation variable lies within $C_l a$ of the corresponding ordinary point in the raw term. This follows inductively even if a derivative lands on the preceding vector. All the new stencil sums have boundedly many terms in lattice units. A fixed number of derivatives of every dimensionless word is bounded. If the vector weights are $w_i$, a common crude bound for the products after the variation sums, excluding the ordinary point measures, is
$$
 C a^{\,l-\sum_i w_i-\sum_j(\Delta_j+1)}\;.
$$
Use joint Taylor subtraction in the displacements to the assigned points through any order large enough to beat this bound. Exactly as for (9), the difference from the shrinking-neighbourhood prescription tends to zero. The remaining finitely many test restrictions converge by P. When $m=0$ and $l>0$ the right side of (11) is zero. This proves the extension for all finite orders. It does not claim that unsubtracted products of the left insertions converge.

## 5. A continuum equation on a Wilson contour

We now derive a contact coefficient without choosing the replacement (9). Let $C$ be a fixed simple native loop with normalised character in the irreducible unitary representation $\pi$. Write $W_K(C)=\chi_\pi(U(C))/d_K(C)$ for its divided insertion with the divisor of [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L161). Define $c_\pi$ in the metric of Section 1 by
$$
 \sum_b {\rm d}\pi(T_b)^2=-c_\pi\,1\;.
$$
The sum commutes with $\pi(G)$ by invariance of the metric, and is nonpositive by unitarity. If the underlying positive bond $e$ occurs once in either orientation in $C$, then
$$
 \Delta_e W_K(C)=-c_\pi W_K(C),\qquad
 \Delta_e=\sum_b L_{e,b}^2\;.
 \tag{13}
$$
For a positive occurrence the derivatives insert the square of the generator before the link. For a negative occurrence they insert it after the inverse, with the two signs cancelling. The numerical divisor is unchanged.

Take $v_e^b=L_{e,b}W_K(C)$ on that bond alone in (2). With any smooth multiplier $Y_K$ we obtain
$$
 -\beta\sum_b\left\langle (L_{e,b}H)(L_{e,b}W_K(C))Y_K\right\rangle
 =c_\pi\langle W_K(C)Y_K\rangle
  -\sum_b\left\langle (L_{e,b}W_K(C))L_{e,b}Y_K\right\rangle .
 \tag{14}
$$
Both contractions are bilinear, including for complex characters. The last term accounts for spectators using the marked bond.

**Continuum limit.** Let $Y_K$ be any fixed list of admissible divided Wilson loops disjoint from $C$ and any finite number of polynomial insertions at distinct points off all these loops. Require the disjointness and positive margins of [P's mixed theorem](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3401). We allow the empty list. Write $m_e$ for the midpoint of the bond and sum over the positive bonds underlying the refined contour, once each. For every continuous test $f$ on the contour,
$$
 \boxed{\displaystyle
 \lim_{K\to\infty}
  -\beta a\sum_{e\in C,b} f(m_e)
    \left\langle (L_{e,b}H)(L_{e,b}W_K(C))Y_K\right\rangle_{K,T}
 =c_\pi\,\langle W(C)Y\rangle_T\int_C f(z)\,{\rm d}s(z) .}
 \tag{15}
$$
Here $\mathrm ds$ is arclength on the fixed coordinate polygon. The statement also holds after the common infinite-volume limit for the permitted fixed contours and spectators.

Indeed the last term of (14) is identically zero at every marked bond for all large $K$. The entire sum factors into a single convergent mixed expectation and the midpoint Riemann sum. This is weak convergence of finite complex measures since their total variations are bounded by $c_\pi\,\operatorname{length}(C)|\langle W_K(C)Y_K\rangle|$. Corners contribute no atoms. Disjointness is only needed for dropping the last term. Formula (14) itself requires no such condition.

### Several marks, including repeated bonds

Choose $l$ marked bonds $e_i$ of the same simple loop, allowing repetitions. Put $L_i=L_{e_i,b_i}$ and $\rho=\exp(-\beta H)$. Define the scalar insertion
$$
 M_K(e_1,\ldots,e_l;C)
 =\sum_{b_1,\ldots,b_l}
     \rho^{-1}(L_1\cdots L_l\rho)\,(L_1\cdots L_l W_K(C))\;.
 \tag{16}
$$
For two marks the density factor equals
$\beta^2(L_1H)(L_2H)-\beta L_1 L_2H$. The second term is required when the differentiated plaquettes overlap. For separated bonds no two of which lie on a common plaquette, the density factor is the product of the individual negative forces.

For a spectator which reads none of these bonds, integrating by parts $l$ times yields
$$
 \begin{aligned}
 \langle M_K(e_1,\ldots,e_l;C)Y_K\rangle
 &=(-1)^l\sum_{b_1,\ldots,b_l}
   \langle (L_l\cdots L_1 L_1\cdots L_l W_K(C))Y_K\rangle\\
 &= c_\pi^l\langle W_K(C)Y_K\rangle\;.
 \end{aligned}
 \tag{17}
$$
At the inner pair sum over $b_1$ first. The Casimir $\Delta_{e_1}$ commutes with each remaining derivative, including derivatives of the same link by invariance of the metric. Move it to the right and use (13). Repeat. This proof does not commute individual derivatives at a repeated link. Gauge invariance of (16) follows by contraction of the two derivative tensors at their respective initial vertices.

Multiply (17) by $a^l f(m_{e_1},\ldots,m_{e_l})$ and sum over all tuples. The limiting measure on $C^l$ is
$$
 c_\pi^l\langle W(C)Y\rangle_T\,({\rm d}s)^{\otimes l}\;.
 \tag{18}
$$
For marks on several disjoint contours use their product instead of $W_K(C)$ and the corresponding Casimir at each mark. Equations (15)–(18) are limits of expectations with the displayed contractions. They give no bound on a force with open colour indices.

## 6. The loop equation for the fundamental representation of SU(N)

Take the defining embedding for both the action and the marked loop, so $w(A)=\operatorname{Tr}(A)/N$. Our skew basis obeys
$$
 \begin{aligned}
 \sum_b w(T_b A)w(T_b B)&=w(A)w(B)-w(AB),\\
 \sum_b w(T_b A T_b B)&=w(AB)-N^2w(A)w(B),\\
 c_{\rm fund}&=N^2-1\;.
 \end{aligned}
 \tag{19}
$$
Indeed adjoining $i1$ completes the basis for the skew matrices. Complex linear extension of orthogonal completeness for the full basis gives the entry tensor $-N\delta_{il}\delta_{jk}$. Removing $i1$ adds $\delta_{ij}\delta_{kl}$. Contracting with the two matrices gives both formulas, and taking identity matrices in the second gives the Casimir. The factor differs from conventions using unnormalised trace to set the metric.

For a positive bond $e$ let $P$ run over the six incident plaquette holonomies, each oriented to start with $e$. Write $\sigma_e=1$ for a positive traversal by $C$ and $-1$ for a negative traversal. Let $A$ be its based holonomy with the insertion point immediately before $e$ or immediately after $e^{-1}$ respectively. Then $L_{e,b}w(C)=\sigma_e w(T_b A)$ and
$$
 L_{e,b}H=-\frac{1}{2}\sum_{P\ni e}
             \big(w(T_b P)-w(T_b P^{-1})\big)\;.
$$
Define $J(P,A)=w(PA)-w(P)w(A)$. For spectators missing $e$, equations (14) and (19) give
$$
 \frac{\beta\sigma_e}{2d_K(C)}
  \sum_{P\ni e}
   \left\langle\big(J(P^{-1},A)-J(P,A)\big)Y_K\right\rangle
 =(N^2-1)\langle W_K(C)Y_K\rangle\;.
 \tag{20}
$$
Thus the left side with the parent divisor, summed with $a f(m_e)$, has exactly the limit (15). The $w(P)w(A)$ terms are products inside the same expectation. No large-$N$ factorisation is used.

There is also an exact finite-cutoff equation for arbitrary words. Work with bare traces and one selected occurrence in a word, with sign $\sigma$ and based holonomy $A$. Insert the vector $\sigma w(T_b A)$ on $e$. In the divergence in (1) the selected occurrence gives $-c_{\rm fund}w(A)$. For each other occurrence of the same underlying bond in that word, let $B,D$ be the two ordered pieces between the generator positions, so $A=BD$ at the chosen cut. The additional divergence for sign $\tau$ is
$$
 \sigma\tau\big(w(A)-N^2w(B)w(D)\big)\;.
$$
This follows from the second contraction in (19), and includes empty pieces. For each occurrence in another trace of based holonomy $A'$ the derivative on the right of (2) contributes
$$
 \sigma\tau\big(w(A)w(A')-w(AA')\big)
$$
times the untouched factors by the first contraction in (19). The force part is the plaquette difference already computed, with the sign of $\beta\sum_b(L_{e,b}H)\sigma w(T_b A)$ opposite to the left side of (20) before division. Together these are the splitting, joining and plaquette terms at finite $N$. In particular, if $D_{\rm other}$ denotes the sum of the additional divergences and $J_{\rm other}$ the derivative terms including their spectator factors, the bare version of the left side of (20) is
$$
 c_{\rm fund}\langle w(A)Y_K\rangle
   -\langle D_{\rm other}Y_K\rangle-\langle J_{\rm other}\rangle\;.
$$
Polynomial spectators contribute their actual link derivatives to $J_{\rm other}$.

## 7. A local force contact fixed by the measure

There is also a contact calculation for point probes which does not use (9). It concerns the force itself in the original unfixed link variables. Define
$$
 Z_{\nu b}(x)=\sqrt{\beta}\,L_{(x,\nu),b}H,\qquad
 Z_a(f)=a^2\sum_{x,\nu,b}f_\nu^b(x)Z_{\nu b}(x)\;.
$$
The probes $f$ are smooth, compactly supported on infinite volume. Individual components transform in the adjoint at $x$. We take the gauge average of the **whole product** of probes. Equivalently evaluate it in the original measure against invariant spectators, since that measure is invariant. There is no parallel transport between sites in this prescription. It is different from a gauge-fixed or parallel-transported propagator.

Let $Y_K$ be a product of any fixed finite number of P's calibrated fields at mutually separated points a positive distance from the probe supports, or one. Put
$$
 B_{\nu\mu}=7\delta_{\nu\mu}-1,\qquad
 Q(f,g)=\sum_{\nu,\mu,b}B_{\nu\mu}
        \int f_\nu^b(x)g_\mu^b(x)\,{\rm d}^4x\;.
$$
The $-1$ in every entry comes from using all **outgoing** links at the given base point. The pairing is bilinear.

**Proposition.** In the cutoff limit at fixed period, followed if desired by the common infinite-volume limit, we have
$$
 \lim_{K\to\infty}
 \left\langle Y_K\prod_{i=1}^n Z_a(f_i)\right\rangle_{K,T}
 =
 \langle Y\rangle_T\sum_{\text{pairings }\pi}
               \prod_{\{i,j\}\in\pi} Q(f_i,f_j)\;.
 \tag{21}
$$
The sum is zero for odd $n$. For the empty list it is one. In particular for each fixed direction the two-point contact is $6\delta_{bc}\delta(x-y)$, in the normalisation $a^{-2}Z_{\nu b}(x)$ with measure $a^4$ per variable. This is a contact limit of the unfixed theory. It gives no particle pole.

### Proof

**Small plaquette estimate.** Let $N_p$ be the number of plaquettes. Restrict every link to a Haar ball of radius $c\beta^{-1/2}$ around the identity. The product measure costs at most $C N_p(1+\log\beta)$ in the negative logarithm, and $\beta H\leq C N_p$ there, by smoothness and quadratic vanishing of the plaquette action. Thus $-\log Z_{K,T}\leq C N_p(1+\log\beta)$ for $\beta\geq 1$. Nonnegativity of relative entropy with respect to normalised Haar measure gives $\beta\langle H\rangle\leq-\log Z_{K,T}$. Translation and coordinate symmetries and the identity $|P-1|^2=2(1-\operatorname{Re}\operatorname{tr}P)$ in normalised matrix norm imply
$$
 \sup_p\langle |U(\partial p)-1|^2\rangle
          \leq C(1+\log\beta)/\beta\longrightarrow0\;.
 \tag{22}
$$
The estimate holds on every shortened periodic cube as well. Here we used the divergence of $\beta$ along W's tuned sequence.

**Bounded local multipliers.** For fixed $n$, allow bounded products of a fixed number of link derivatives of individual plaquette actions, located at the probe sites or within a bounded number of bonds of them. They are bounded uniformly in the sites, since the group is compact and the derivative orders are fixed. Against $Y_K$ the expectations of these products are uniformly bounded. If a bounded factor is bounded in modulus by $C|U(\partial p)-1|$ they tend to zero uniformly. We justify the assertion because $Y_K$ itself need not be uniformly bounded.

One may first average the whole multiplier over gauge transformations. Equivalently use the mixed chessboard inequality on the individual cell functions of the original links. Choose a fixed compatible cell side $b$ much smaller than the separation from the spectators and between spectators. Translate the cell grid to keep all finitely many designated sites a fixed distance from the walls, by excluding a small fraction of shifts for each site in each coordinate. For large $K$ all stencils fit. Combine factors in the same cell. For terms with overlapping plaquettes assign each such connected group to one cell. No separation between force sites is required. Gauge averaging in these disjoint cell interiors factors over cells. Use [P, lines 1300–1319](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1300) and [the individual subcell estimate](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1360). The spectator roots are bounded at fixed margins. A bounded multiplier costs at most its supremum. For the small factor shorten its array to side $2b$, with bounded pressure cost. In the resulting sixteen-copy expectation keep this factor on one copy and bound everything else by constants. Equation (22) and Cauchy–Schwarz give $o(1)$ even after taking the fixed root. This proves both assertions. Finite sums with boundedly many terms obey the same estimates.

**A recurrence at fixed sites.** For indices $i=(x,\nu,b)$ write $L_i$ for the derivative and $Z_i=\sqrt{\beta}L_iH$. Let $A$ be one of the bounded products just considered, including the constant one. Since $L_iY_K=0$ for these sites, (2) gives
$$
 \begin{aligned}
 \left\langle Y_K A Z_{i_1}\prod_{j=2}^n Z_{i_j}\right\rangle
 &=\sum_{j=2}^n
 \left\langle Y_K A (L_{i_1}L_{i_j}H)
                       \prod_{k\ne 1,j}Z_{i_k}\right\rangle\\
 &\quad+\beta^{-1/2}
 \left\langle Y_K (L_{i_1}A)\prod_{k=2}^n Z_{i_k}\right\rangle .
 \end{aligned}
 \tag{23}
$$
Componentwise Haar integration works also without covariance of the individual test vector. Each derivative of $H$ here is a sum of at most six bounded local terms. Iteration reduces the number of $Z$ factors. The multiplier bound proves a uniform bound for every fixed-site moment even for repeated or neighbouring bonds. Every branch with a derivative of $A$ costs $O(\beta^{-1/2})$ or less. Starting with $A=1$, the surviving terms are the pairings of Hessians.

For two outgoing bonds at the same site the Hessian satisfies
$$
 L_{(x,\nu),b}L_{(x,\mu),c}H
       =B_{\nu\mu}\delta_{bc}+R,\qquad
 |R|\leq C\sum_{p\ni x}|U(\partial p)-1|\;.
 \tag{24}
$$
For the same bond there are six plaquettes. Orient each starting on the bond. Each second derivative contributes $-\operatorname{Re}\operatorname{tr}(T_cT_b P)$ up to order of the two matrices, equal to $\delta_{bc}$ at $P=1$. For distinct outward bonds there is just one common plaquette. Its holonomy based at $x$ changes to $e^{sT_b}P e^{-tT_c}$, giving $+\operatorname{Re}\operatorname{tr}(T_b P T_c)$, equal to $-\delta_{bc}$ at $P=1$. These formulas also give the stated remainder. The small multiplier bound applies to products containing any such remainder.

**Summation.** Group the ordered $n$ sites by equality of their base vertices. A singleton vertex makes the expectation exactly zero by averaging at that vertex. The adjoint representation has no fixed vector, and all forces based elsewhere are unchanged even if they use a common plaquette. For $k$ distinct vertices, the smeared contribution is bounded by $C a^{2n-4k}$ on a fixed compact support. Thus only partitions into pairs survive. In that case the tuples with two distinct bases within two lattice steps of each other cost an additional $O(a^4)$ by counting and the uniform bound in (23). For the remaining tuples different bases have no common plaquette. The only surviving Hessian pairing in (23) pairs the two forces at each vertex. Equation (24) and the small multiplier bound allow replacement by the constants uniformly. The independent Riemann sums give (21). The same proof works for joint smooth tests by restricting them to each pairing diagonal. The limits are uniform at fixed support and positive margins in the large periods used in P.

The power $a^{-2}$ here is the contact scaling. The classical divergence in (4) uses $a^{-3}$. Thus (21) cannot be read as the two-point function of a separately constructed covariant dimension-three quantum field.

## 8. What the continuum equations determine

The polynomial identity (7) prescribes the products with a redundant insertion once ordinary Schwinger functions are given. Its finite contact coefficients have been specified explicitly. It does not determine the ordinary functions uniquely. The loop identity (15) fixes the indicated contour-supported expectation in the original Wilson normalisation. The force moments (21) are fixed by Haar integration, gauge invariance and weak bare coupling. The pairing formula applies only to the stated force probes. It implies no Gaussianity of the renormalised curvature polynomials.

The loop convergence theorem [W](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L99) treats fixed simple disjoint contours. The individual words on the left of (20) can share an edge and depend on $K$. A continuum equation in terms of separate area derivatives or independently renormalised split and joined loops would need an estimate for those colliding words and the change in perimeter and corner divisors. The signed limit (15) does not supply it. Likewise (2) includes a polynomial variation hitting a Wilson loop, but no separate continuum limit for a general curvature insertion on the line has been assumed. These equations use gauge-invariant observables throughout. They make no construction of a gauge-fixed gluon or ghost hierarchy.
