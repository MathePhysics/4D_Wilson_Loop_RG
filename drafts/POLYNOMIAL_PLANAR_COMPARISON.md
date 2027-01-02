# What the Planar Wilson Lines Tell Us About Double Cones

The comparison concerns the planar Yang–Mills–Higgs model with one fundamental scalar and the four-dimensional pure gauge theory. The key point is the representation in which a commutant is taken. The planar example supplies a strict local inclusion even though the two nets separately satisfy wedge duality in their vacuum representations.

## 1. The planar arguments

Use the reconstruction paper H (Haag_Kastler_2D_3D.tex L128) and the planar companion F (Wilson_Factoriality_2D.tex L110). Denote the density net by $\mathcal D$ and the complex Higgs-ended line net by $\mathcal M$. First put both on the line vacuum space.

* H, Theorem 2.5 (Haag_Kastler_2D_3D.tex L1304) proves wedge duality and the boost formula on the original cyclic space. F, the wedge proof (Wilson_Factoriality_2D.tex L2240) proves the corresponding result on the enlarged cyclic space. H, lines 128–132 (Haag_Kastler_2D_3D.tex L128) explicitly leaves double-cone duality aside.
* In F, lines 406–426 (Wilson_Factoriality_2D.tex L406) an almost surely invertible matrix $Z$ of transported scalar columns supported in an overlap joins two intervals. The identity $Z(Z^*Z)^{-1}Z^*=1$ expresses the longer pairing through pairings in those intervals. This uses the actual Higgs columns and a joint time-zero functional calculus. It proves a generation statement within the line theory.
* For a base interval $I$, F, lines 554–564 (Wilson_Factoriality_2D.tex L554) proves $\mathcal M(D(I))\cap\mathcal C(I)'=\mathcal C(I)$ for the time-zero Gram algebra. This confines a central projection to a multiplication operator. The scalar and electric variations (Wilson_Factoriality_2D.tex L1393) then exclude nonconstant central projections. This proves factoriality at every radius in the line theory. Haag duality would instead identify the commutant of the entire spacelike complement.

There is a direct witness for **strictness on every double cone**. Charge conjugation $C$ fixes the vacuum and the density generators pointwise. For disjoint real test bumps in an arbitrarily short interval, put $X=\operatorname{Im}L_I(b,c)$. The law of the transported columns gives $\sin(uX)\Omega\ne 0$ for some $u$, and this vector is odd under $C$ by F, lines 460–468 (Wilson_Factoriality_2D.tex L460). Hence
$$
 \mathcal D(O)\subsetneq\mathcal M(O)
$$
on the line space. This conclusion requires neither duality nor factoriality. See also the density subnet note (Planar_Density_Subnet.md) for the intermediate real pairing net.

Let $p_D$ project onto the global density vacuum sector. It commutes with every density algebra, $p_D\Omega=\Omega$, and $p_D\ne1$. Thus $1-p_D$ belongs to $\mathcal D(O')'$ on the line space and annihilates $\Omega$. Since $\Omega$ separates $\mathcal M(O)$, we actually have
$$
 \mathcal D(O)\subsetneq\mathcal M(O)
                 \subsetneq\mathcal D(O')'
 \quad\text{on the line space}.
$$
The last witness disappears on restriction to the density space. One cannot insert a duality theorem on the smaller space into this chain.

## 2. Testing the same symmetry in pure Yang–Mills theory

For $SU(N)$ with $N\ge3$ the full invariant polynomial family already sees charge conjugation. In the anti-Hermitian convention consider the real weight-six label
$$
 p(F)=-i\operatorname{Tr}_{\rm fund}(F_{12}^{\,3}).
$$
It changes sign under $F_{12}\mapsto\overline{F_{12}}=-F_{12}^{\,t}$. For $F_{12}=i\operatorname{diag}(1,1,-2,0,\ldots,0)$ it equals $6$. A constant curvature with this sole component is realised by $A_2=x_1F_{12}$ and all other components zero. It solves the field equation, so the label survives the equation convention of [P, Section 3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L200). In particular this applies to $SU(3)$. For $SU(2)$ complex conjugation is inner, implemented by the matrix with rows $(0,1)$ and $(-1,0)$, so the pure gauge observables do not have the planar fundamental-scalar witness either.

### Why the odd direction survives mixing

Here we use the full polynomial construction in P with its nondegeneracy estimate. Take the charge-invariant Wilson action and periodic limit with the representation family closed under conjugation. The operation is the **linear unitary** induced by conjugating link variables, leaving complex coefficients alone. This differs from the antiunitary geometric reflection used in modular theory. The Wilson action, Haar measure, time reflection and transfers are invariant under the change of variables. Choose conjugate contour normalisations compatibly, or carry their numerical ratios when implementing the change of variables.

At weight bound six choose the nested bare column of [P, lines 1142–1146](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1142) and [1366–1376](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1366). Use the fundamental anti-Hermitian traceless projection for the plaquette, or the projection with a conjugation-invariant colour metric. Transport and the spacetime difference operators commute with link conjugation. The linear projections on the spacetime indices act trivially on colour. Hence the bare column is stable under this involution and contains an odd direction, by the cubic and the injectivity of the ordinary leading readings. This uses the entire tensor space, including the cubic invariant. Restriction to adjoint traces alone would change the question, as [P, line 2746](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2746) points out.

For clarity one can avoid assuming that a chosen renormalisation matrix commutes with $C$. At late cutoff $K$ the simultaneous calibrated column $F_K$ including the constant is an invertible change of this same bare basis by [P, lines 1979–1995](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1979). Pick a real unit label $v_K$ such that $F_K(v_K)$ is odd, and pass to a subsequence with $v_K\to v$. The fields for the fixed labels converge, so by finite dimensionality the same limits hold for $v_K$ as for $v$. In particular the one-point function of $v$ vanishes. The limit cannot be a constant label, since it has norm one and the identity field has expectation one. The uniform positive lower bound on the reflected connected matrix modulo constants in P now gives a nonzero positive-time vector for $v$. The use of a subsequence only finds a direction in the fixed limiting column.

The reflected cell bounds for the finite basis show that replacing $v_K$ by $v$ at fixed positive margin costs $o(1)$ in Hilbert norm. Equivalently, test against positive-time Wilson lists using [P, lines 3388–3408](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3388), first with a strict time gap and then by density. In this last argument the union of lists with a positive time margin is dense, and for a list on the opposite side of the reflection the gap to the insertion is automatic. The odd identity therefore passes to the limiting vacuum vector. No identification of the odd field with a bare unmixed cubic is required.

To obtain a local witness take the vacuum column of the point form in energy bands. Its heat damping at some positive time has just been shown to be nonzero and odd. Since $C$ commutes with $H$, each finite-band column is odd, and some finite band is nonzero. In any small time interval choose a smooth compact Gevrey approximate identity about an interior time. On that band its Fourier multiplier tends uniformly to a phase, so some such smeared field has nonzero odd vacuum vector. The full smeared vector exists by [the energy bound](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#7-real-time-and-global-cyclicity). Spatial translation places the experiment in any given double cone.

If $C$ commuted with every polynomial graph entry in that cone, it would preserve the closed graph and fix this smeared vacuum vector, a contradiction. Under [the proposed local affiliation](POLYNOMIAL_DOUBLE_CONE_AFFILIATION.md) the same argument applies on the Wilson vacuum sector, since it reduces the polynomial graphs and is invariant under $C$. Hence the planar charge argument could distinguish an **even** subnet from all polynomials, but cannot separate all polynomials from Wilson loops. This says nothing about a different invisible sector.

## 3. What transfers from the wedge proof

There is a useful comparison which does not use double-cone duality. Work with the periodic reflection space of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317). Write $\mathcal H_W$ and $\mathcal H_P$ for the closed spans of the respective **global Minkowski graph algebras** on $\Omega$, using all Poincaré transforms. Neither is defined here by adjoining heat operators. For either family $\mathcal A$ use
$$
 \mathcal A(V)=\bigvee_{\overline D\subset V}\mathcal A(D)
$$
on an open wedge $V$. Denote its restriction to its own vacuum sector by $\mathcal A_0(V)$.

**Wedge claim.** The following argument gives
$$
 \mathcal A_0(V)'=\mathcal A_0(V'),\qquad
 \Delta_{\mathcal A_0(V)}^{it}=U(\Lambda_V(-2\pi t))|_{\mathcal H_A}
 \tag{1}
$$
for each family on its own sector. For the polynomial family the inputs are the point construction and the strict-margin compression proved in [the two-cut note, Sections 3–5](POLYNOMIAL_DOUBLE_CONES.md#5-commutation-of-the-closed-graphs). This argument does not need the stronger several-contour affiliation step. Here $V'$ is the opposite wedge, and the boost sign is that of F.

**Cyclicity.** On each sector $\Omega$ is cyclic for either of its opposite wedges. Indeed every bounded double cone has an open set of translates compactly contained in the wedge. If a vector is orthogonal to the wedge orbit, the matrix element against a translated local vector vanishes on that open set, hence identically by the successive timelike-line argument in [the local criterion](POLYNOMIAL_DOUBLE_CONE_CRITERION.md#1-separation-by-the-vacuum). The translated local vectors at zero span a dense space by definition. Each wedge is separating by opposite-wedge cyclicity and locality. This uses no uniqueness of the vacuum.

**Reflection.** Use $V=\{x>|t|\}$, Euclidean time $y$, $U(\Lambda_V(s))=e^{isK}$ and $T_*=\exp(\pi K/2)$ implementing $R(y,x)=(-x,y)$ on the open upper left quadrant. Let $J$ be spatial reversal of $x$ and complex conjugation of Euclidean observables, antiunitarily extended. Then $JKJ=-K$, $J\Omega=\Omega$ and $J$ interchanges opposite wedge algebras. For the point family the last assertion can be checked before removing heat widths. Spatial reflection carries a microscopic stencil to that with the reflected label by [P, line 2174](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2174). Complex conjugation preserves the real column and conjugates coefficients. Apply the reflected cell comparison with the two outer Wilson lists, or approximate by reflected native loop combinations and use interval norm convergence. Thus $J$ acts on the time-zero point forms by spatial reflection and conjugation. It preserves $H$ and reverses the real time parameter of a translate by antiunitarity. Passing through the band construction and graph closure gives the reflected smeared graphs. For transformed generators conjugate the Poincaré action by the same spacetime reflection, as follows from reflecting the local Euclidean rotations on the smooth core of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1111). Both sector projections reduce $K$ and commute with $J$.

**Quarter turn.** The calculation is the periodic version of [the four-dimensional wedge argument](FACTORIALITY_4D.md#real-completeness-for-wedges-and-its-use-at-a-spherical-cut) and F, lines 2272–2345 (Wilson_Factoriality_2D.tex L2272). We record why adding the point fields changes no modular estimate. Use the full reflection space for this step. The quadrant vectors $\zeta=[X]$ give a core for $T_*$ and $T_*\zeta=[RX]$. The rotation arc extends a little past both ends in positive time. The local rotation identity and closedness thus give exponential domains with an extra margin at both ends. The vectors are total by spatial translation analyticity. A graph-continuous functional vanishing on the quadrant vectors vanishes on each real boost orbit by continuation from small imaginary boosts staying inside the quadrant. Averaging the orbit with a Gaussian gives vanishing on $e^{-bK^2}\zeta$ for every $b>0$. These multipliers map Hilbert norm continuously into graph norm and converge to one in graph norm on the domain. This proves the core claim.

Let $B$ be a compression from the right face of [I, lines 1352–1375](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352). Use the two-cut estimate with sides exchanged and empty exterior lists. Identifying the left reflection space by $R$ gives a common vector $w$ with
$$
 \langle w,T_*\zeta\rangle=\langle B^*\Omega,\zeta\rangle,\qquad
 \langle w,J T_*\zeta\rangle=\langle\zeta,B\Omega\rangle .
$$
The second equality tests the reflected conjugate list. Hence $T_*w=B^*\Omega$ and $T_*Jw=B\Omega$. Applying $T_*^{-1}J=JT_*$ twice gives
$$
 S B\Omega=B^*\Omega,\qquad S=J e^{-\pi K}.
 \tag{2}
$$
The domain of the exponential follows from the same identities. By [I, lines 1454–1461](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1454) every projection in the strict-margin algebra lifts to such a compression once it commutes with the compressed left face. For Wilson graphs this commutation is in I. For polynomial graphs it is precisely the conclusion preceding the compression step in the two-cut note. Spectral approximation and closedness give (2) on each strict-margin algebra.

**Wedge products.** Every point generator assigned compactly in $V$ satisfies the strict point margin. For each Wilson generator first boost along the wedge axis to eliminate the axial component of the unit time direction $u$ of the generator. The assigned tips now imply $x>|t|+2ru^0\ge |t|+r e^{|\eta|}$ at its centres, with $\eta$ the remaining rapidity. Since $S$ commutes with real wedge boosts, (2) holds for each bounded generating entry, its adjoint and its real boost translates. The frame may vary between generators.

Average these entries with Gaussian approximate identities in the boost parameter. The averages are entire elements of the wedge algebra for $\alpha_s=\operatorname{Ad} e^{isK}$ by translating the integrating kernel. Closedness gives $\alpha_{i\pi}(A)\Omega=JA^*\Omega$ for each average. For two entire elements satisfying this identity, locality gives
$$
 \alpha_{i\pi}(AB)\Omega
 =\alpha_{i\pi}(A)JB^*J\Omega
 =JB^*J\alpha_{i\pi}(A)\Omega
 =J(AB)^*\Omega .
$$
Indeed $JB^*J$ is in the opposite wedge. Remove the smoothing by bounded strong-star convergence, then use Kaplansky density and closedness. This proves (2) on each whole wedge algebra. Restrict now to its own cyclic sector.

**Tomita domain.** On this sector the graph closure of $A\Omega\mapsto A^*\Omega$ is exactly $S$. Inclusion follows from (2). For the other direction the space $\mathcal A_0(V)\Omega$ is dense and invariant under real wedge boosts. Its Gaussian boost averages lie in the same space, by weak operator integration and vacuum invariance. For fixed $b>0$, $e^{-bK^2}$ maps Hilbert norm continuously into the graph norm of $S$. It follows by density that the graph closure contains $e^{-bK^2}\xi$ for every $\xi$ in the sector. Let $b$ decrease to zero on $\operatorname{Dom}S$. This proves equality of the closed operators. Polar decomposition and the Tomita commutant theorem give (1), since $J$ exchanges the wedges. No assertion about modular groups of bounded regions has entered.

## 4. The comparison on the same space

First suppose $\mathcal H_P=\mathcal H_W$. By relative locality, $\mathcal P_0(V)\subseteq\mathcal W_0(V')'$ and conversely with the two families exchanged. Equation (1) gives equality on every wedge. This implication uses the two-cut argument alone.

Now assume also [local affiliation](POLYNOMIAL_DOUBLE_CONE_AFFILIATION.md) so that both nets act on $\mathcal H_W$ and $\mathcal H_P\subseteq\mathcal H_W$. Write $\mathcal P$ and $\mathcal W$ for the two nets on this space. We obtain the precise alternative
$$
 \mathcal H_P=\mathcal H_W
 \quad\Longleftrightarrow\quad
 \mathcal P(V)=\mathcal W(V)\ \text{for one wedge}
 \quad\Longleftrightarrow\quad
 \mathcal P(V)=\mathcal W(V)\ \text{for every wedge}.
 \tag{3}
$$
Indeed equality on even one wedge implies polynomial cyclicity on the Wilson space by Wilson wedge cyclicity. If $\mathcal H_P$ is proper, every wedge inclusion is strict. Also, with $p_P$ the projection onto $\mathcal H_P$, $1-p_P$ is a nonzero member of $\mathcal P(O')'$ annihilating the vacuum. By [separation for bounded cones](POLYNOMIAL_DOUBLE_CONE_CRITERION.md#1-separation-by-the-vacuum) this gives
$$
 \mathcal W(O)\subsetneq\mathcal P(O')'
 \quad\text{for every bounded double cone }O.
$$
In this case $\mathcal P(O)\subsetneq\mathcal W(O)$ for at least one bounded cone, since otherwise the joins on wedges would agree. More precisely a bounded local Wilson operator must send $\Omega$ outside $\mathcal H_P$ by global cyclicity. It witnesses strictness in every larger cone containing its localisation, and its transforms do so in every cone containing a Poincaré image of that localisation. This argument alone gives no arbitrarily small witness. The [measurement theorem argument](POLYNOMIAL_FACTORIALITY.md#3-a-single-projection-test-and-a-strictness-alternative) gives one at arbitrarily small scales in the ergodic representations covered by F whenever the polynomial sector is proper.

In the cyclic case (3) has a further consequence. For a double cone $O$ the complement algebra of either net equals the join of its algebras on exterior wedges. For a double cone compactly inside $O'$ this follows from wedge separation of spacelike separated double cones, as used in [the four-dimensional argument](FACTORIALITY_4D.md#from-wedges-to-a-double-cone). Inner approximation here only requires that each assigned compact set in a double cone fits in a slightly smaller one. Conversely every compactly contained generator of an exterior wedge lies in a double cone inside that wedge. Hence
$$
 \mathcal P(O')=\mathcal W(O'),\qquad
 \mathcal P(O')'=\mathcal W(O')'
 =\bigcap_{V\supset O}\mathcal W(V).
$$
For completeness, the separation used here follows directly by taking the compact convex difference of the two closed cones, with one cone strictly inside the spacelike complement of the other. This difference misses both closed causal cones. Separate it strictly from each by a linear functional positive on the difference and nonpositive on the corresponding causal cone. One functional is future causal and the other past causal in the dual space. The inequalities have slack on the compact difference, so one can perturb the functionals slightly into their respective timelike cones. Their span is a Lorentzian plane since they cannot be opposite multiples. In that plane choose coordinates so the two covectors, after positive rescaling, are $x+a t$ and $x-b t$ with $a,b>1$. The spatial coefficients can both be taken positive by choosing the time axis between their future timelike directions after reversing the past one. Both $x+t$ and $x-t$ are then positive combinations of the separating functionals. Choose a threshold for each between its maximum on the first closed cone and its minimum on the second, ordering the difference as second minus first. The two null inequalities define the desired opposite translated wedges.

The two original cone algebras could still differ inside this common dual algebra. The [local two-column criterion](POLYNOMIAL_DOUBLE_CONE_CRITERION.md) remains relevant exactly here.

The planar precedent therefore suggests checking the vacuum sector before using a duality argument. A cyclicity result on the wrong Hilbert space cannot do that job. For pure Yang–Mills theory neither properness nor equality of the two global graph sectors has been established here. The strict inclusions for the planar density net do not settle this question.
