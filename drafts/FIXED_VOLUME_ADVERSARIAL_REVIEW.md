# Review of the finite-volume mass gap argument

This review covers the files at commit [8cef7b68](https://github.com/MathePhysics/4D_Wilson_Loop_RG/commit/8cef7b689f3ec11f4187972bb2c69917176cac7c). Later revisions fall outside its scope.

The [single TeX manuscript](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/8cef7b689f3ec11f4187972bb2c69917176cac7c/drafts/FINITE_VOLUME_MASS_GAP.tex) contains the statements and arguments. This record concerns the 53-page [compiled version](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/8cef7b689f3ec11f4187972bb2c69917176cac7c/drafts/FINITE_VOLUME_MASS_GAP.pdf) with source SHA-256

    27AB7A35A27290251F9F494BF925C3C83F37E7EFFAAF45BB35701FE071DB18F3

The review used separate read-only examinations of the lift, exchange, charged comparison, and spectral arguments. The reviewers checked the changes in their respective areas. This was an internal mathematical review. It did not independently rederive the companion manuscripts.

## Findings and disposition

| Location | Objection | Change |
|---|---|---|
| §5.2, pp. 14–15 | The projected chord has several minima upstairs. The identity of physical minimisers does not control independent analytic variations. | Compare the two defect tests only on the identity sheet. Use the faithful distance for the global price. Bound the whole coordinate path before expanding the free variables. Lift the relative frame near identity and verify the overlap identity. Equation (5.4) gives the compensated derivative at fixed anchor. |
| §6.1 | A lower comparison on an everywhere weak field cannot be applied immediately in the presence of nearby failures. | Reflect a smaller passing patch, compare the tails, and charge the exponential error to a nearest failure. Use the direct bound within bounded distance. |
| §6.3 | A diagonal extraction of individual twists need not attain the upper limit for every power. | Use the inequality between the extracted value at temporal twist zero and the upper limit. Equality is unnecessary. |
| §§7–9 | Equivariance in distribution alone does not identify two adjacent open ribbons. Fixed-grid convergence also gives no estimate for a growing array. | Share the bond section and the site labels at all cuts. Use pointwise reflection of the ordered choices, per-slot incidence, and the difference estimate on the common chart. Only the pressure telescope uses mass bounds on a bounded number of sites. |
| §11 and Appendix A | Bounded ratios at two levels can still have several cluster points. The shorter-period argument had used positive $b$ only. | Lemma A.2 estimates the successive differences of the logarithms of the actual final factors. Proposition A.1 explicitly includes $b=0$. Proposition A.3 uses time repetitions by powers of $L$. |
| Appendix A, pp. 45–47 | A winding network can intersect a period translate. Matching locations of tests does not mean their values agree. | Use the diameter of the determining set for nonembedding networks, the vacuum factor comparison for embedding ones, and the separate corner isolation radius. Lift the full history but only the relevant arcs. Preserve the equal-length rule and estimate the excesses of the two test products. |
| §12 | A period-dependent onset for the last-step estimates or a count of all terminal sites per individual insertion could spoil the claimed bound. | Choose a common microscopic count, require $\log n\geq S$, and retain the factor $S^3n$ in the final sum. Reflect the array in both unused directions before charging the terminal mass. The resulting logarithmic losses are $O(s^2)$ for the array bound and $O(s^3)$ for the inverse character bound, where $s=R/u$. |

## Scope of the result

The quantitative estimates compare fixed periods before varying them. Equation (11.4) separates the thermal error from the tail of a fixed-period comparison series. No uniform power of the cutoff for all time periods has been obtained. Theorem 11.1 concerns bounded native interval words with positive time separations and their vacuum cyclic representation. It does not determine products of coincident sharp insertions, all matrix elements outside that representation, or a unique labelling of the entire spectrum by magnetic class.

The volume estimate in Proposition 12.1 tends to zero. The proof still uses the connected integration estimates, including those with the tests fixed under complex variations. No independent proof of a positive infinite-volume gap is claimed.

The build used the local preprint class and mathematical packages. The source has an internal bibliography and no external TeX chapters. The [finite algebra checks](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/8cef7b689f3ec11f4187972bb2c69917176cac7c/drafts/check_fixed_volume_flux.py) test the cochain, Fourier, matrix, and slot identities. They do not test uniform analytic estimates.
