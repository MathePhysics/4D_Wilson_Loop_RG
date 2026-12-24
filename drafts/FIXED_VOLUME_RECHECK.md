# Recheck of the proposed finite-volume uniqueness proof

**Subsequent work.** This audit concerns the earlier version. The [new Wilson argument](FIXED_VOLUME_WILSON_GAP.md) uses a lift of the original deterministic equation and resets the finite corrections before a logarithmic number of final scales. Those two new arguments are not certified by this audit.

23 December 2026. Scope: the [sector lift](FIXED_VOLUME_SECTOR_LIFT.md), [filling](FIXED_VOLUME_COVER_FILLING.md), [exchange argument](FIXED_VOLUME_COVER_COMPARISON.md) and [change of lengths](FIXED_VOLUME_FLUX_LENGTHS.md).

## Status after the check

The argument **conditional on the terminal estimates** gives $g_0=1$. It does not yet give an unconditional theorem for the original class of groups. The checks below distinguish a consequence of the existing manuscripts from an extension proposed in these notes. In particular neither the count of lifts nor the ratio below two supplies the missing multiscale estimates.

## The delicate comparison between two periods

The [manuscript's period lemma](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3063) and [raw correction estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3150) are stated with the shortest period. With terminal spatial size $S$ and temporal sizes $n,2n$, $n\gg S$, these bounds alone give $O(e^{-cS})$ per site on each geometry. Summing absolute errors gives $O(n S^3 e^{-cS})$, which cannot be used in the dyadic iteration. The stronger $O(n S^3 e^{-cn})$ in the exchange proof needs a **relative** estimate. Here is a way to formulate precisely what must be verified.

At one common output mesh write $\mathcal R$ for projection of translation-covariant connected readings from time length $2N$ to $N$, with the same spatial period. Keep one representative root for each pair related by the shorter period. Identify arguments and kill repeated nilpotent labels. This is a linear projection of lists, not a projection of the full exponential. Work with record origins before the quotient, or split an unrooted reading over its possible origins. For a per-site incidence bound the projected norm is at most the original. For each projected occurrence through a given site choose an incident lift, then translate to the fixed lift. The only duplications are bounded above by counting all incidences upstairs. Keep the same rule in the input and output grids. The projections of the common cover data then coincide.

Let $v_i$ denote the incoming finite corrections on the two geometries, $\Pi_i a$ the projected common cover data and $\mathcal F_i$ their raw finite maps, with $i=1,2$ indexing the two periods. Subtract the projected longer answer from the shorter. Before adjustment the difference is exactly

$$
\begin{aligned}
 &\mathcal F_1(\Pi_1 a+v_1)-\mathcal F_1(\Pi_1 a+\mathcal R v_2)\\
 &\quad+\mathcal F_1(\mathcal R(\Pi_2 a+v_2))
           -\mathcal R\mathcal F_2(\Pi_2 a+v_2).
\end{aligned}
$$

The first line is bounded by $C\|v_1-\mathcal Rv_2\|$ by the differential on the enlarged ball. The second line requires the estimate

$$
  \|\mathcal F_1(\mathcal R b)-\mathcal R\mathcal F_2(b)\|_{\rm pre}
                  \le C e^{-cN},\qquad b=\Pi_2 a+v_2.
 \tag{R}
$$

For a connected record with total determining size below $\eta N$ the time coordinates lift relative to its root. Every walk closing by a spatial period closes in both arrays. All coincidences in space must be *retained*. An ambiguity in time would require a recorded walk with time displacement at least $N$. This is the correct short-record argument. It does not require injectivity of a spatial lift. For long records one needs the spare exponential **before** projection in the norm on the left of (R), with the original determining lengths of the incoming finite correction. An estimate on the sizes after identifying arguments does not bound the cost of a large record that has folded onto a small one.

**How to use the reserve.** First remove every incoming occurrence of size at least $\eta N$ on the longer grid, before identifying time arguments. If the bound on that grid is $B$ at $k_0$ the change is at most $B\exp(-\eta(k_0-k)N)$ at $k$, since [the storage exponent](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3090) is at least $2k$. The projected change obeys the same raw estimate. This deletion should be made on the *whole* incoming list, including the finite correction. It is allowed only in the crude raw map on enlarged balls, not in a step that uses a cancellation of the physical weak action. The [raw differential](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3099) and [uncentred deterministic bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3125) then pay this cost on both grids. Restrict the remaining data term by term, retaining their origins and their original sizes in the majorant.

For a connected output involving the remaining inputs the needed spare weight is the $s/2$ in [the one-step comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3063). The short terms cancel in (R). Every unmatched diagram has basic plus added determining size at least $\eta' N$ even if some of its paths wind spatially. This costs $e^{-s\eta'N/2}$ in the integrated logarithm estimate. For the determinant the corresponding reserve is the difference of the two row exponents in [the log precision estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3101). For an uncentred deterministic input of length $l$ the substitution uses at most $e^{k_i l/4}$ times a fixed factor, leaving an exponential in $l$ and the unused part of the output exponent on the added trees. This is the argument for (R) **provided the common record expansion is available on the two grids including these projected inputs**.

At the compensation stage the assignments are fixed on the common cover. On a projected coefficient that survives, its distinct labels stay distinct. Each attached assignment at a specified label is evaluated using the same lift of that label. If a repeated label occurs, the monomial vanishes after projection both before and after multiplication by the assignments. This justifies commuting the linear projection with this *specific* operation. It would be incorrect to commute it with the entire raw nonlinear map. With (R) at the enlarged price the [compensation estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3187) leaves the required bottom price, giving $d_{\rm out}\le C_M(d_{\rm in}+e^{-c_MN})$. Iterating from zero gives $\sum_{j\ge0} C_M^{j+1}e^{-c_M M^j n}$ at the terminal time size $n$. This decay absorbs the total count $nS^3$.

The source to audit for (R) is the construction of the connected raw expansion, especially the marginal precision balls, folded tails and the enlarged support count on incoming finite corrections. The required statement is natural from the proof on the full cover. The manuscript does not state (R) for these data. I have not verified every class of raw records in that stronger norm.

## The modified microscopic input

The nearest-centre rule and the restriction on defect components are present even in the untwisted lifted integral. Consequently this integral cannot simply be identified with a Wilson integral in a faithful representation of the cover. Equality of the two actions at quadratic order does not establish that identification.

The counts in (L1)–(L3) check out: $|C^1|/|Z^1|=|\Gamma|^{3V_0-3}$, and summing temporal classes produces an **average** after extracting $|\Gamma|^{3V_0}$. The action residual has the correct sign. On a sufficiently small chart the fourth-order difference in the regular actions gives per-cell error $O(h^4t^4)$ and the stated pointwise scaled first-variation estimate. Neither bound by itself proves the uniform estimates for the implicit stationary solution, the mixed charts and the change of classical reference at the switch.

Here is a separate check of the switch on the weak branch. Assume both stationary solutions have the uniform smooth-frame estimate of [the regular lift](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1792), for the same projection constraint, with the faithful reference action scaled to have the same quadratic term. Call the two actions $A_1,A_2$ and their respective minimisers $U_1,U_2$. On a comparison cube of side $4l$ in terminal units the fourth-order estimate applies at **both** solutions. Thus

$$
 0\le A_1(U_2)-A_1(U_1)
 \le (A_1-A_2)(U_2)+(A_2-A_1)(U_1)
 \le C l^4 h^4t^4 .
$$

Use the [regular-fibre lower bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1929) for $A_1$ in aligned gauges. The counting norm of the difference of the plaquette arrays is then $O(l^2 h^2 t^2)$. Their individual defect norms in any terminal cell are $O(t)$. Cauchy–Schwarz bounds the change in that cell's energy by $O(l^2h^2t^3+h^4t^4)$ when using the same ownership. The fold comparison of [the switch proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2527) adds its own $O(e^{-c l})$ tail. Taking $l$ proportional to the microscopic depth makes the combined bound exponential in depth. This controls the **value** comparison subject to the uniform weak estimates. A proof of the input hypotheses needs the connected estimates for the operators and the uniform mixed-chart construction as well.

For the nonregular part, [the taper identity](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2982) supplies frozen arguments in a fixed neighbourhood of a witness. If the enlarged mask and real-centre construction give the hypotheses of [the one-step theorem](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2934), a bounded extra factor measurable on the retained collar can be carried through its marginal integration. The proof after (L4) correctly bounds such a factor by one. The gap lies **before** that invocation. In particular (L4) is a real plaquette bound. One still needs (A3) with the same precision and unrestricted exterior for every partial declaration and continuation, and the connected, differentiated bounds for the remaining terms in the modified construction. The original theorem lists these as inputs. An upper bound by one on the extra weight at physical real fields alone does not check them.

## Terminal estimate and iteration

* In (F2) the resolvent proof works with the counting norm. The scalar distance of the smoothed matrix to $K$ has mean and oscillation both $O(\sqrt{sE})$. Projection uses a fixed tube. The mesh count in (F1) follows from $\sum 1\le(\sum s_i^3)^{1/4}(\sum s_i^{-1})^{3/4}$. The use of $\pi_1(K)=\pi_2(K)=0$ is on the covering group only.
* In (C1) the local exponent gain has the right sign. The gain $\sigma X(|B|-|B'|)$ from the action cancels the possible growth of the deleted set up to $\sigma X|I|$. The argument needs simultaneous absolute coefficient majorants before taking the suprema. It would fail for mere bounds on the signed polynomial at the actual labels.
* The version of the two-copy comparison with exactly pinned bands required an identity for the selected conditional densities at a Haar-null field. The revised proof uses balls of positive Haar measure, pays $O(r^3\rho^2)$ at a half-box base, and compares the mean ordinary log contributions by using independent links in a smaller ball. It takes $\rho$ small only after the filling boxes and cut width are fixed. This avoids a need for regularity of individual terms at an exact pin.
* Write $Z_\pm^{\rm hit}$ for the masses with a qualifying cut. If the restricted comparison has relative error at most $1/10$ against the plus mass, then $Z_-\ge Z_-^{\rm hit}\ge0.9 Z_+^{\rm hit}\ge0.9^2 Z_+$. The last bound uses only the no-hit probability in the plus law. Weighting each hit by the reciprocal of the number of hits is what permits summation without a factor equal to the number of candidate cuts.
* Let $a=(0.9)^{-2}$. From $d_l^2\le a d_{2l}$ and $d_l\le C$ one gets $d_{l_0}\le a^{1-2^{-j}}C^{2^{-j}}$ for every $j$. Thus $g_0\le a<2$ follows if (L7) holds on the dyadic sequence. One good value at a single $l$ would not suffice for this proof. The multiplicity argument needs the non-strict order (E1) for the lower bound $g_0\ge1$. It does not use cutoff independence of the whole spectrum.

## Scope of the length argument

For (D1), if the third sample is from the absolute mixture, the error summed over the first two indices for a bad pair involving the third is bounded by the same expression as for the first pair: the unused index sums to the denominator of the mixture. The complex conjugation changes the sign of transverse fluxes. The character weights in the difference are nonnegative. For (D2), the loss in the exponent is exactly $[p(x_0)+p(2y-x_0)-2p(y)]/2$. The pressure is continuous on the common grid by the secant bounds. Thus nearby **compatible** lengths share the signed cancellation in the stated window along that extraction. This is a local result. It proves neither strict ordering nor continuation to arbitrarily small lengths. The draft now distinguishes even counts of $L$-cells from even counts of links.
