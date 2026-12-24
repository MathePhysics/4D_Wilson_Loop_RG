# What to expect for the vacuum on a spatial three-torus

23 December 2026 · [Vacuum analysis](FIXED_VOLUME_VACUUM.md)

**Working expectation.** For ordinary pure Yang–Mills theory at zero theta angle I would expect a single lowest state in the untwisted vacuum sector at fixed finite spatial size. Extending that expectation to the complete transfer space requires identifying the global form of the gauge group and comparing any flux sectors that survive. I found no proof of the uniform simplicity statement for the full class of the Paper.

## What the physics arguments say

* [Córdova, Freed, Lam and Seiberg, §2.1](https://arxiv.org/pdf/1905.13361#page=10) state the standard expectation for $SU(N)$ at $\theta=0$. Their anomaly analysis treats general simply connected simple groups. It does not derive simplicity of a finite-volume transfer kernel for every group.
* [Van Baal, *QCD in a Finite Volume*, p. 11](https://arxiv.org/pdf/hep-ph/0008206#page=11) describes the small-volume electric-flux splitting due to tunnelling. Classically equivalent minima in a description of the flat directions do not count the quantum vacua.
* [Tachikawa, introduction](https://arxiv.org/pdf/1412.2830#page=2) discusses a residual magnetic discrete gauge theory for pure $SU(N)/\mathbb Z_N$ at zero theta. The infrared description alone does not settle exact equality of the lowest energies at fixed size. The supersymmetric index calculations later in that paper are not vacuum counts for the bosonic theory here.
* [Van Baal, §6, especially (114)](https://arxiv.org/pdf/hep-ph/0008206#page=70) gives a large-volume estimate for magnetic-flux energies under confinement and an assumed factorisation. The leading term in the geometry studied is exponentially small in an area. Its vanishing in the large-volume limit is consistent with a positive splitting at every fixed finite size. The asymptotic expression supplies no strict lower bound for this construction.

## Why the actual periodic measure matters

The [Paper, lattice measure](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84) integrates periodic $G$-valued links with a positive Wilson plaquette weight and no explicit theta term. It does not impose a lift of the spatial holonomies to a commuting triple in the simply connected cover.

Write $\widetilde G\to G$ for that cover and $\Gamma=\pi_1(G)$ for its central kernel. For flat holonomies $h_i$ the commutators $[\widetilde h_i,\widetilde h_j]$ are independent of the choices of lifts and give the magnetic class in $H^2(T^3,\Gamma)\simeq\Gamma^3$. See [Borel, Friedman and Morgan, §1.5](https://arxiv.org/pdf/math/9907007#page=8). Even for simply connected groups the space of flat triples can have several connected components. Counting flat triples or their components does not determine the ground multiplicity.

For any $1\ne z\in\Gamma$ choose $a,b\in\widetilde G$ with $[a,b]=z$ by [Gotô's commutator theorem](https://arxiv.org/pdf/2309.02344#page=1). Put their images on the wrapping links in spatial directions one and two, respectively, and the identity elsewhere, at every time. On the only potentially nontrivial crossing plaquettes the commutator projects to the identity in $G$. Thus all plaquettes are trivial and the configuration is periodic with zero Wilson action. Its two spatial holonomies have lift commutator $z$. This is a case of the [flat fields in the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L5027).

This example establishes which flat configurations the cutoff allows. It does not assign a conserved flux to every rough configuration, show that a given component has positive continuum probability, or compare its quantum energy. In particular it does not identify a discrete theta prescription solely from the absence of an explicit phase.

## Consequence for the proof

If flux sectors reduce the continuum transfer, write $E_0(m)$ for their lowest energies in **one common normalisation**. Full simplicity requires exactly one minimising sector and a simple ground state there. A sufficient route is to prove simplicity in the trivial sector and $E_0(m)>E_0(0)$ in every other surviving sector. The inequality may depend on $R$. If sectors are exactly conserved, a proposed positive crossing estimate for every balanced event could fail even with a unique vacuum. The equal-norm requirement in [(V3)](FIXED_VOLUME_VACUUM.md#3-a-test-on-the-actual-cutoff-faces) is therefore worth retaining.
