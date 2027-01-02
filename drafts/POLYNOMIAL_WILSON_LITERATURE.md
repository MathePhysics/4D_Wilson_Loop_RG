# What Physics Predicts for Polynomial Fields and Wilson Loops

## 1. Which equality is plausible?

The physical expectation depends on the region in which we allow the generating operators to be supported. For pure four-dimensional $SU(N)$ Yang–Mills theory in the ordinary vacuum on Minkowski space, I would investigate **equality for double cones** and **strictness for rings carrying electric centre charge**. For the global Euclidean interval algebra I would try to prove polynomial cyclicity. These are working conjectures. I did not find a proof in the literature for the specific renormalised fields and operator closures of our construction.

The distinction is easiest to see for a circular Wilson loop. In a ball one can use operators throughout the spanning disc. In a thin solid torus around its boundary one cannot. The same circle can have different generation properties in the two regions. See Casini, Huerta, Magán and Pontello, [*Entropic order parameters for the phases of QFT*, §2 and Appendix B](https://arxiv.org/pdf/2008.11748#page=7), and Benedetti, Casini and Magán, [*ABJ anomaly as a U(1) symmetry and Noether's theorem*, §3.1, pp. 19–21](https://arxiv.org/pdf/2309.03264#page=20).

| Setting | Expectation and qualification |
| --- | --- |
| A ball and its causal double cone | The local degrees of freedom throughout the ball should generate a suitably regularised loop inside it. Identifying those degrees of freedom with our polynomial fields is an extra step. |
| A solid torus in spatial $\mathbb R^3$ | A Wilson loop of nonzero $N$-ality going once through the hole is expected to lie outside the algebra generated in the ring by small balls. This is a comparison with an algebra admitting the electric loop. |
| A spatial three-torus | A winding loop can have a nonzero electric centre charge on a whole spatial slice. Our [fixed-volume argument](POLYNOMIAL_OBSERVABLE_ALGEBRAS.md) concerns this case and keeps the full periodic representation. |
| All of infinite space, vacuum representation | The usual glueball picture favours a common vacuum sector for local singlet fields and contractible Wilson probes. I found no argument from confinement alone proving density of all polynomial lists in the full Wilson reflection space. |

## 2. What the physics literature actually asserts

### The local field content

The most direct statement about our choice of fields is in Arthur Jaffe and Edward Witten, [*Quantum Yang–Mills Theory*, p. 6, especially footnote 1](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6). They formulate the expected local quantum fields in terms of gauge-invariant polynomials in the curvature and its covariant derivatives. They expect a correspondence of spaces subject to a dimension bound, with renormalisation obstructing a preferred termwise identification. This is close to the filtration in [P, §3.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L190) and the finite mixing in [P, §10.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1362). One must still specify relations, including the field-equation convention. The statement concerns local fields. It does not say a field of any fixed finite weight represents a loop of fixed diameter.

The small-loop operator product expansion is familiar in physics. Berenstein, Corrado, Fischler and Maldacena, [§2](https://arxiv.org/pdf/hep-th/9809188#page=3), study such an expansion in supersymmetric conformal Yang–Mills theory at large $N$. In nonsupersymmetric $SU(3)$, Bali, Bauer and Pineda [analyse the plaquette expansion and the gluon condensate](https://arxiv.org/abs/1403.6477). A conformal expansion and a short-distance expansion of an expectation value have different hypotheses and conclusions. Neither result gives convergence in a von Neumann algebra at a fixed loop size in confining Yang–Mills theory.

### Why a ball matters

For a spatial region $R$, using the causal developments of balls, write
$$
\mathcal A_{\rm add}(R)=\bigvee_{B\subset R}\mathcal A(B),
\qquad
\mathcal A_{\rm max}(R)=\mathcal A_{\rm add}(R')'.
$$
The first join is over balls, and $R'$ is the causal complement. Locality gives inclusion. Casini and Magán, [*On completeness and generalized symmetries in quantum field theory*, §2](https://arxiv.org/pdf/2110.11358#page=4), explain their starting assumption of additivity for ball covers. Casini, Magán and Martínez, [*Entropic order parameters in weakly coupled gauge theories*, pp. 3–4](https://arxiv.org/pdf/2110.02980#page=3), describe Haag duality for balls as generally expected and locate the gauge-theory obstruction in regions of nontrivial topology. Their discussion also explains why smearing and the operator definition of a loop matter.

Casini and Magán make the logical status particularly explicit in [*A generalization of the DHR theorem for higher form symmetries*, Assumption 8 and Assumption 8′, p. 17](https://arxiv.org/pdf/2511.21810#page=17). They distinguish essential duality from the stronger duality for topological balls. The stronger statement is not a theorem about the particular four-dimensional Yang–Mills construction here. As an explicit statement of the physics expectation, Magán's [Strings 2025 slides, pp. 8–9](https://member.ipmu.jp/yuji.tachikawa/stringsmirrors/2025/Javier-Magan.pdf#page=8) discuss generation of Wilson and disorder loops in a containing ball.

There are **two distinct identifications** to check. Additivity under covers by smaller balls concerns the full algebras assigned to those balls. It does not identify any of them with the algebra of a particular family of point fields. Likewise, duality of the Wilson net alone would not prove duality of a smaller polynomial subnet.

### The electric one-form symmetry survives in infinite volume

Gaiotto, Kapustin, Seiberg and Willett, [*Generalized Global Symmetries*, introduction and §5.3](https://arxiv.org/pdf/1412.5148#page=32), identify the electric $\mathbb Z_N$ one-form symmetry of $SU(N)$ gauge theory with only adjoint dynamical fields. A Wilson line of $N$-ality $k$ transforms under the generator by $\exp(2\pi i k/N)$ for unit linking, up to the orientation convention. Local gauge-invariant point fields are neutral. The confining phase is usually associated with an unbroken electric one-form symmetry.

This does not contradict [the triviality of the full hyperplane cut in our infinite-volume notes](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#2-what-becomes-of-the-centre-action). A spatial loop in $\mathbb R^3$ has zero net intersection with an entire separating plane. A surface ending on a curve linked with the loop can have nonzero intersection. In spacetime the corresponding symmetry defect links the Wilson line. Treating it as a single ordinary internal symmetry unitary fixing the vacuum and acting by a nontrivial phase on every contractible loop would, for instance, force vanishing of the small-square mean. This would contradict the small-square limit of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L898).

For a ring $R$ and a complementary linked ring, the electric and magnetic operators are described by the Wilson–'t Hooft relation. In a convention with unit linking,
$$
T_z W_\pi T_z^*=\omega_\pi(z) W_\pi .
$$
The obstruction requires a nonzero $W_\pi$ and a suitable dual operator commuting with everything generated by the small balls in $R$. It then follows immediately that $W_\pi$ is outside that additive algebra for $\omega_\pi(z)\ne1$. There is no contradiction with locality. One cannot assign both noncommuting extensions to complementary regions of a single local net. See [Casini et al., §2 and Appendix B.2](https://arxiv.org/pdf/2008.11748#page=74) and [Benedetti et al., §3.2](https://arxiv.org/pdf/2309.03264#page=21).

For our specific net a further qualification is essential. [I, equation (9.7)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1320) assigns a thick double-cone neighbourhood to a smeared spatial loop. It does not assign that operator to every thin tube following the contour. The physics argument for a ring therefore suggests a different problem from proving strictness for the double cones of I.

### Screening and the group

Gluons transform in the adjoint representation. Their tensor products cannot change $N$-ality. In pure $SU(3)$ the fundamental $\mathbf3$ carries triality one, the antifundamental $\overline{\mathbf3}$ triality two, and the adjoint $\mathbf8$ triality zero. A gluon can screen adjoint colour, but no finite number of gluons screens fundamental triality. The continuum argument of [Casini et al., around equation (2.44)](https://arxiv.org/pdf/2008.11748#page=21) uses an adjoint parallel transporter terminated at both ends by curvatures. These endpoints are a physical explanation of how to break an adjoint line into short gauge-invariant pieces. Each such piece still contains transport. A proof that it lies in our point-field algebra has to justify that last step.

For a compact connected simple group the kernel of the adjoint representation is $Z(G)$. The adjoint is therefore a faithful real representation of $G/Z(G)$. Its matrix coefficients and their products form a conjugation-stable algebra separating points of the quotient and containing constants. By Stone–Weierstrass and orthogonality of irreducible coefficients every irreducible representation trivial on the centre occurs in some tensor power of the adjoint. This is a statement about available colour channels. It gives neither a uniform continuum estimate for joining line segments nor a proof about closed operator algebras.

For $G_2$ an explicit physics example is Holland, Minkowski, Pepe and Wiese, [*Exceptional Confinement in G(2) Gauge Theory*, pp. 1 and 15](https://arxiv.org/pdf/hep-lat/0302023#page=15). The $\mathbf7$ source can be screened by three adjoint gluons. Lack of an electric centre obstruction should not be confused with absence of every possible magnetic or topological distinction. In particular $PSU(N)$ and simply connected $G_2$ differ in their fundamental groups.

### Glueballs, winding flux and the choice of global form

Athenodorou and Teper, [*SU(N) gauge theories in 3+1 dimensions*, pp. 7 and 22](https://arxiv.org/pdf/2106.00364#page=7), use contractible loops to interpolate ordinary glueball states and winding operators to interpolate flux tubes. They also discuss the [neutral pair of oppositely charged flux tubes](https://arxiv.org/pdf/2106.00364#page=22) which can mix with glueball operators. This is the physical distinction behind the torus result. It supports using contractible loops and local singlets to study the same states. Showing that probes couple to some of the same states is weaker than proving cyclicity for every state.

Aharony, Seiberg and Tachikawa, [*Reading between the lines of four-dimensional gauge theories*, pp. 1–2](https://arxiv.org/pdf/1305.0318#page=2), give an important qualification. At fixed local dynamics the global form and the choice of genuine line operators can differ while local correlation functions on $\mathbb R^4$ agree. A fundamental $SU(N)$ line, for example, does not descend to $PSU(N)$. The list of allowed extended probes and their localisation data carry information which the vacuum correlators of local fields alone need not specify. This compares different choices of theory. It does not exhibit a vector orthogonal to polynomial states within one fixed $SU(N)$ vacuum Hilbert space.

## 3. A Concrete Lattice Calculation for SU(N)

The closest constructive argument I found is [Casini, Huerta, Magán and Pontello, Appendix B.2, equations (B.18)–(B.20)](https://arxiv.org/pdf/2008.11748#page=72). The intended generating set includes magnetic plaquette functions and gauge-invariant electric operators on the links. This is a useful clue for our problem. The multiplication algebra of classical field values misses the electric operation. The calculation below is my check and an alternative derivation for the defining representation.

### A caution about (B.20)

In [their (B.15)–(B.17)](https://arxiv.org/pdf/2008.11748#page=71) the electric operators resolve the representation on a link. For a shared link $\ell$, the argument following (B.19) would require that only the singlet in $r\otimes\bar r$ can leave the representation $s$ of the wave function unchanged. This is false when a nonsinglet $t$ in $r\otimes\bar r$ also satisfies $s\subset t\otimes s$.

Here is an explicit check in the finite-group setting of the appendix. Take $G=S_3$, let $r$ be the real two-dimensional irreducible representation and write $\chi$ for its ordinary character. Use two plaquettes sharing just $\ell$ with opposite orientations. Apply the proposed operator identity to the gauge-invariant wave function given by the first plaquette character. Hold every other link at the identity. This specialisation is legitimate on a finite group and commutes with the link projectors. The wave function as a function of the shared link $U$ is $\chi(U)$, and the product of the two loop multipliers is $\chi(U)^2$.

The sum $\sum_s E_\ell^s M_{\chi^2}E_\ell^s$ on this vector reduces to $E_\ell^r\chi^3$. Now $r\otimes r=1\oplus{\rm sgn}\oplus r$, so $E_\ell^r\chi^3=3\chi$. Equivalently the multiplicity is $(2^4+3\cdot0^4+2\cdot(-1)^4)/6=3$. The right side of (B.20), including its factor $d_r=2$, therefore gives $6\chi$. The joined loop has holonomy one on the chosen configuration of the other links and gives $2\chi$. Thus I would not import that projector identity as written. The general physical expectation can be examined independently of this step.

### A replacement using the electric Casimir

Consider the compact Lie group $SU(N)$ and two closed paths traversing one common link once each in opposite directions. Write their normalised defining characters, after cycling factors, as

$$
 f(U)=\frac{1}{N}\operatorname{Tr}(A U),\qquad
 g(U)=\frac{1}{N}\operatorname{Tr}(U^{-1}B),\qquad
 w=\frac{1}{N}\operatorname{Tr}(AB).
$$

Here $A,B$ are independent of this link and may include other link variables. Let $M_f$ denote multiplication by $f$. Let $D_a$ differentiate along $U\mapsto e^{itT^a}U$ with Hermitian generators satisfying $\operatorname{Tr}(T^aT^b)=\delta_{ab}/2$. The positive link Casimir $C_\ell=-\sum_a D_a^2$ is invariant under left and right translations and preserves the physical space.

On smooth functions the product rule gives
$$
 [[C_\ell,M_f],M_g]=-2M_{\sum_a(D_a f)(D_a g)} .
$$
Using the defining completeness relation in [Haber, equations (3) and (6)](https://arxiv.org/pdf/1912.13302#page=2), we obtain
$$
\begin{aligned}
\sum_a(D_a f)(D_a g)
 &=\frac{1}{N^2}\sum_a
     \operatorname{Tr}(U A T^a)\operatorname{Tr}(B U^{-1}T^a)\\
 &=\frac{1}{2N}\big(w-fg\big).
\end{aligned}
$$
Consequently
$$
 \boxed{M_w=M_fM_g-N[[C_\ell,M_f],M_g].}
\tag{1}
$$

In particular the double commutator extends to a bounded multiplier. To see the von Neumann algebra assertion without assuming continuity of formal unbounded products, take a bounded operator in the commutant of the two multipliers, their adjoints and the spectral projections of $C_\ell$. It preserves the domain of $C_\ell$ and commutes with it there. Smooth loop multipliers preserve this domain by the product rule and the first-derivative bound from the Casimir form. Smooth functions form a core, also after gauge averaging. Thus the commutant commutes with the bounded extension in (1). By the bicommutant theorem the joined loop is in the generated algebra.

For example (1) builds a rectangular fundamental Wilson loop one plaquette at a time, row by row. If the new plaquette shares a connected run of edges with the old boundary, use any one such edge for the derivative. The rest of the reversed run cancels by backtracking in the joined word. This is an identity of operators on the Hamiltonian lattice. It applies also to $SU(3)$ with the coefficient $3$. The construction uses the interior of the rectangle, which explains why it does not remove the obstruction for an electric loop in a ring.

### What has to be proved in the continuum

For the Hamiltonian $\alpha\sum_\ell C_\ell+V$ with $V$ a magnetic multiplier, the corresponding double commutator reduces to $\alpha$ times the one in (1) if the paths have just one common link. Our Euclidean transfer Hamiltonian at finite cutoff is a spectral logarithm. Identifying it with that Hamiltonian on shrinking overlapping supports would itself require an argument.

Even for a single join, write $M_f=\kappa_f W_f$, $M_g=\kappa_g W_g$ and $M_w=\kappa_w W_w$ for fixed nonzero numerical divisions. The resulting identity is
$$
 W_w=\frac{\kappa_f\kappa_g}{\kappa_w}
       \big(W_f W_g-N[[C_\ell,W_f],W_g]\big).
\tag{2}
$$
For example, with $\bar g$ and the other choices held fixed, the two fine directions along an eliminated edge no longer occur in the perimeter of the joined contour. Both terms involve a common link. The perimeter and corner factors change under the join, and the electric observable is concentrated on the shrinking link. In particular the finite-cutoff result does not follow in the continuum by multiplying separated limits. A controlled continuum version of (2) for a single macroscopic join, with the contact terms and the electric insertion treated together, would be a useful next calculation. A subsequent iteration would have to control the increasing number of joins as well.

## 4. What This Suggests for the Proof

Henning Bostelmann's [*Phase space properties and the short distance structure in quantum field theory*, equations (4.7)–(4.8)](https://arxiv.org/pdf/math-ph/0409070#page=9) directly discusses the subnet generated by pointlike fields. He explains why the microscopic phase-space condition alone permits a sector invisible to such fields. He proposes the relation between cyclicity and determination of the net there. This is a particularly close parallel to [our global argument](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#3-the-interval-algebras-and-a-criterion-for-equality), with different hypotheses and a different conclusion about localisation. Bostelmann and Cadamuro [Theorem 3.7](https://arxiv.org/pdf/1806.00269#page=10) give an example of how affiliation and finite-energy density can be used to get wedge generation and duality in a two-dimensional setting. The hypotheses cannot simply be transferred to four-dimensional Yang–Mills theory.

For our global comparison the concrete target remains the vanishing of [the residual (5)](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#4-an-arbitrarily-small-open-set-of-point-tests-suffices) for a total family of fixed Wilson lists. For double cones the following conditional implication would be enough on a common Hilbert space. Suppose the polynomial fields are affiliated locally with the Wilson net and the polynomial net satisfies Haag duality for the double cone $O$. By locality and the inclusion in the complement,
$$
 \mathcal M_{\rm pol}(O)
 \subseteq\mathcal M_{\rm W}(O)
 \subseteq\mathcal M_{\rm W}(O')'
 \subseteq\mathcal M_{\rm pol}(O')'
 =\mathcal M_{\rm pol}(O).
$$
Here the complement algebra is generated by double cones in the complement. These are genuine hypotheses. The [six spatial directions](POLYNOMIAL_SPATIAL_LOOP_FIELDS.md) have a direct argument. See the [several-contour argument](POLYNOMIAL_DOUBLE_CONE_AFFILIATION.md) for a proposed extension to all labels.

For double cones the [joining estimate](POLYNOMIAL_WILSON_JOINING.md) uses conditional integration in the Wilson measure. Its remaining limitation is the passage from overlapping microscopic tiles to the [local criterion](POLYNOMIAL_DOUBLE_CONE_CRITERION.md). For a ring the problem is to construct a linked dual operation with the required localisation and control on its nonzero Wilson partner. A centre argument applied indiscriminately to both problems would predict the wrong distinction.
