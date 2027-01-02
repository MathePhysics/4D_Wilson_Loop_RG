# Recheck of the polynomial and Dyson–Schwinger manuscripts

This was a local analytic recheck of the main arguments and their dependencies, with the four source manuscripts taken as inputs. I checked the links between the two papers in both directions. The polynomial paper uses Haar integration for its separated equation. It has no dependence on the coincident-product theorem in the Dyson–Schwinger paper. The latter uses the polynomial estimates through the marked evolution, the exterior tests, the reflected bounds, the independence theorem and the ordinary distributional extension.

This is not an independent referee report or a line-by-line verification of every estimate in the 164-page polynomial paper. In particular the fixed-grid comparison and the marked integration in the polynomial paper are research arguments. The previous attempted external review did not run, and no private material was sent for this check.

## Changes

**Polynomial paper, Sections 15.2–15.3 and 17.4.** The Taylor order in the subtraction depends on the weights. If a lower-weight component occurs in a sum and one uses the maximum weight of the sum, the additional Taylor coefficients can change its extension. The revised text fixes the subtraction grade by grade and then extends by multilinearity. The maximum weight still gives the growth bound. For covariance in tensor coordinates the fields are transformed first and the order is then chosen using the homogeneous tensor inputs. Transforming an already extended answer can give a different distribution on a diagonal. These changes leave distinct-point limits unchanged. Two sentence openings in Section 19 were corrected.

**Dyson–Schwinger paper, Sections 4–5.** The bound for a divergent exterior response now includes the backward convolution explicitly. Subtracting the member of the reference section with the same terminal reading leaves the complementary coordinates unchanged. At $l$ steps above the end the bound is $C b_1 a_1^{k-l} B_* /(1-a_1 b_1)$. The fixed exterior measurement can be estimated one step earlier using its bounded conditional function. The estimate on a shrinking cell uses the earlier growth factor only for steps above that cell's stop. The extra geometric allowance for period corrections costs no additional factor at the stop.

For several variations, a connected function counts the equation variables as separate labelled entries. An assignment of variations to ordinary slots and a partition of the ordinary slots induce a partition of all entries. The converse is obtained by restriction to each block, with blocks of equations alone contributing zero. A cumulant treating a whole transpose product as one entry would retain additional terms. The revised paper states this distinction and explains how changes of basis affect finite contacts.

## Cross-checks

* The factor $\beta=g_0^{-2}$ converts (3.1) of the polynomial paper into (2.2) of the Dyson–Schwinger paper. The sign is positive on the variation of the spectator. The test derivative of order $|\alpha|$ gives the factor $a^{1+|\alpha|-w}$ after including the point measure. The delta derivative has sign $(-1)^{|\alpha|}$.
* The conditional Wilson measurement uses one varied link per active edge and six incident plaquettes. The finite Haar identity tests the bare stencil. The equality of the adjusted exterior readings to the target in (3.7) of the Dyson–Schwinger paper is an extra condition. No implication from the separated equation alone is claimed.
* For the energy insertion of Section 6 the two Haar integrations give $z_K\Delta_S J_E/(a^2\beta)$ against separated spectators. At flat links the Laplacian is $24\dim G$. In the defining two-colour case $\Delta_S J_E=72-32J_E$, so a vacuum subtraction alone cannot remove the connected divergence. The trace calculation for the defining embedding of $SU(N)$ gives the same quadratic coefficient $12N^2-16$ as the invariant metric calculation. For $SU(3)$ the coefficient $-92$ is for the scaled connected limit. It does not give the full subtraction at finite cutoff.
* The leading connected assertion for a general embedding requires the weight-four estimate (6.8), in addition to the algebraic expansion. Its proof uses vanishing low-degree deterministic readings on each fixed initial segment, then a summable $C b_1(a_1 b_1)^i$ bound for the remaining terms. The growth of the energy coefficient is absorbed by $a_1^k b_1^k$ on the residual.
* The force contacts of Section 7 use outgoing links, with diagonal Hessian coefficient six and off-diagonal coefficient minus one. The Wilson contour calculation uses the reversed order of derivatives on integration by parts and moves the Casimir through remaining derivatives. It controls the contracted combination. Neither an area derivative nor a stress-tensor Ward normalisation was inferred.
* In the polynomial paper the review also covered the scaling and order of the limits, the contraction on the nonphysical coordinates, the reflected rank test, the change of orientation, the representation and contour arguments, and the comparison back from fluctuation units. The separate square prescription in the last appendix remains conditional.

## Files and verification

| Manuscript | TeX SHA-256 prefix | PDF SHA-256 prefix | Project pages | Standalone pages | Existing labels preserved |
|---|---|---|---:|---:|---:|
| [Polynomials](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex) | 4937f79b8b04 | 698fb0dbb6ba | 164 | 165 | 270 |
| [Dyson–Schwinger](../Continuum%20Limit%20Drafts/DYSON_SCHWINGER_YM4.tex) | f3b2a8021c0b | 57e241755636 | 22 | 23 | 65 |

Both sources built in clean directories using the project class and separately with the article fallback. No missing labels, undefined citations, missing characters or box overflow were reported. The PDF text checks covered every page. I inspected the rendered Dyson–Schwinger pages and the affected polynomial passages. With shell escape disabled the optional EPS converter reported that it was disabled. Neither source needs EPS conversion.

The source pointers in the polynomial paper use the pinned versions of C, S, W and I, including the earlier Core. The Dyson–Schwinger bibliography identifies the polynomial revision on which the estimates were based. The relevant section and equation numbers remain valid. No publication or remote update was made.
