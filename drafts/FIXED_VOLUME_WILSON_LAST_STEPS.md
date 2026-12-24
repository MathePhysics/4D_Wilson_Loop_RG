# Comparing the last steps of the Wilson integration

[Earlier check of (R)](FIXED_VOLUME_RECHECK.md) · [Exchange of copies](FIXED_VOLUME_COVER_COMPARISON.md)

The purpose here is to remove the need to apply the nonlinear raw map to the projection of an arbitrary long-period correction. Work with the unmarked Wilson iteration of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2209). Use its incidence and finite-correction estimates as inputs. This argument concerns the straight evolution after the switch. It does not change the gauge group or the observable ensemble.

## 1. A summable tail before comparing any two periods

Fix the terminal spatial count $S$ and the terminal mesh. Let $n=lS$ be the terminal time count. Compare the quotients of lengths $n,2n$ and work in one cutoff residue. Write $j$ for the number of ordinary steps remaining, so the grid counts at that stage are $M^j$ times the terminal ones. The cover prescription is common. At fixed $n$ first take the microscopic cutoff sufficiently fine that all the steps we retain are after the switch.

Write $v_j^{(i)}$ for the ordinary and mandatory corrections to the projected cover lists for $i=1,2$. The manuscript gives, with constants independent of the periods,

$$
    \|v_j^{(i)}\|\le C e^{-c S M^j},
    \qquad
    \|\Phi_j^{(i)}(v)-\Phi_j^{(i)}(w)\|\le B\|v-w\|.
    \tag{1}
$$

Here $\Phi_j^{(i)}$ is the finite correction update to $j-1$ at fixed cover data. Use [the finite-period bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3208), [the raw differential](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3099) and [the compensation bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3194) on the enlarged balls. The argument changes only the finite correction; the coupling, physical kernel, extraction of the vacuum term, and reference action remain those of the actual Wilson run. In particular no new tuning is used.

Fix any $A>2$. Take $m$ minimal with $c S M^m\ge (A+3)\log n$, increasing $m$ to one if needed. Then $m=O(1+\log\log n)$. Replacing $v_m^{(i)}$ by zero costs at most

$$
              CB^m e^{-cSM^m}\le n^{-A-2}
$$

at the endpoint for large $n$. At intermediate steps the same estimate holds with $B$ enlarged to at least one. The errors fit the fixed distance to the boundary of the enlarged input balls by induction. The cost after summing over all terminal sites is $O_S(n^{-A-1})$. Using the shortest-period estimate directly at $j=0$ would have cost $O(nS^3e^{-cS})$.

## 2. Reset the finite lists on both grids

Put $T=\lceil(\log n)^2\rceil$. Retain actual records, with all determining data, rather than combining equivalent numerical functions after a projection. Start the approximate correction at zero on **both** grids. At each of the last $m$ steps form the raw finite update with that correction, subtract the projected raw cover answer and apply compensation. In doing this truncate the connected expansions as below. The following two different truncations are useful.

* An incoming term common to both computations comes from the cover or was retained at the previous step. For the cover terms delete those of original size above $T$ in the raw finite input. The [storage exponent](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3090) is at least twice the raw input exponent. Thus this costs $C e^{-cT}$ on the raw input ball, also for a cover term that projects to a very small set. If the raw map is written in terms of the fixed cover input plus an additive perturbation, use the perturbation minus this same deleted tail. This is within the fixed margin at raw input. The raw derivative and crude deterministic estimate suffice. The physical cover recursion itself is never truncated.
* In the output use the original determining size of each connected calculation, including the checks and connecting paths specified at [the end of the integration proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3063). Drop outputs with determining size above $T$. The same cutoff is used on the raw answer projected from the cover, measuring its size before projection. A size convention enlarged by fixed factors is harmless.

Here are the details of the second cost. No bound proportional to the entire temporal length is taken until after the induction.

1. For $T_{\rm raw}$ the [uncentred substitution](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3123) costs at most $C_M e^{k_i l/4}$ per old input bound at length $l$. The same calculation allows the fixed enlargement of the output exponent. Its unspent part charges the added trees and the old exponential charges the preimage. No cancellation of the truncated sum is required.
2. In the [inverse and log expansions](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2156) the finite powers are grouped on whole balls of radius at most $(q+1)q$ for fixed $q=q(M)$. Each such factor has bounded time reach. The long matrix series is a product of these factors and connected tails with summable row and column norms with an unused exponent. For the initial approximants to each marginal precision one takes the entire prescribed checking balls at the selected integration sites. Whether an argument is selected is determined by the indices in these balls. The same argument for the log diagonal uses [the spare row exponent](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3101). These estimates give a cost $Ce^{-cT}$ for dropped terms in the weaker output incidence norm.
3. For the integrated logarithm retain the integration groups, their near-relation and exclusion tests, every jump of the matrix products, and their connecting trees. The [three connected sums](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3040) retain an exponential on total basic and added sizes, with $s/2$ available for preprojection sizes. The [flag bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3033) pays for the declaration neighbourhoods of cost $C_M(1+K_c)^4$ per flag. The rates are uniform since the bottom strength threshold is fixed. Alternatively on this window $X_j\le X^*+C_M m$ by the increment bound, so $K_c=O_M(1+\log(2+m))$ and even losing the factor $(1+K_c)^4$ in the rate would give $o(n^{-A-3})$. Retain the original radius of the reflected tails. The Gaussian integrations are over just the listed variables, by the marginal expansion. Its real quadratic lower bound concerns the full precision and is used to bound each term **before** the truncation. There is no assertion that the truncated precision is the physical one.
4. In [the finite adjustment](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3187), multiply the raw labelled difference by the same covering assignments at its labels. Use the bound on $U$ and $W_{\rm inc}$ there with a small extra exponent on attached determining sizes, available from the spare exponent of the ordinary assignments. This only increases the finite constant $U$ and is paid by the spare price per label, taking the minimum strength large enough. The switch assignment itself is absent on this window. Repeated labels vanish on either grid as soon as identified. For the remaining labels expand the exponentials before dropping the terms of excessive total size. This gives the cut on the compensated answer with the same exponentially small error. One could instead stop at the raw list and leave these fixed covering multipliers attached without expanding them until the next raw input.

## 3. Exact agreement of what is left

Anchor a retained record at a specified time and lift that time to $\mathbb Z$. An input of diameter $T$ is read in coordinates of its own grid. Its outermost time displacement in the next output grid is at most $2+T/M$. In a connected calculation the union of all paths, checking balls, and preimages with retained total size $T$ has time diameter at most $C_M T$ after rescaling, with the fixed ranges included. Even the cruder bound $C_M T^2(1+K_c)^4$ is $o(n)$. No path in this union can change a time identification on either grid.

To compare two retained records match the chosen old indices before evaluating the numerical coefficients. They are the same at the reset. Inductively, use their already matched representatives in the indicated time interval. The local time coordinates induce a bijection of the distinct sites, links, seed variables, integration indices and nilpotent labels. In the three spatial directions use the **identity on the actual periodic grid**, retaining identifications even for arbitrarily many windings. Thus the same finite marginal integrals, contact factors, Taylor coefficients and exclusion signs occur at the next step. A return at a displacement in the spatial period lattice identifies exactly the same variables, irrespective of the number of time layers. This gives agreement in both directions, for each fixed lift of the root. For unrooted records divide their weight equally over the distinct possible root sites in the determining support. This prescription depends only on the retained patch. It is applied to the linear lists of logarithmic readings, never to the exponential of the whole list.

There is a chart issue in this comparison. A specified patch is tested using the actual real field on all its determining links, with all sites queried by restriction tests. It can be copied to either quotient and completed at other times. Real masks are copied with those links. The [real completion property](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2154) is needed for the matrix bounds. Do not project an entire list with a large time support and subsequently assume its mixed chart has stayed admissible. Here both approximate iterations are performed on their own quotient, on the raw balls for that quotient. All patch identifications are between short retained records.

**Subtraction convention.** In each approximate update retain the difference as a list of differences. More explicitly, with $a$ denoting the full common cover input, $a_T$ its truncation, $\Pi$ projection and $v$ the approximate incoming correction, write the pre-adjustment difference as

$$
 [\mathcal F_\Lambda(\Pi a_T+v)-\mathcal F_\Lambda(\Pi a_T)]
 +[\mathcal F_\Lambda(\Pi a_T)-\Pi\mathcal F(a_T)] .
$$

Here $\mathcal F$ denotes the raw cover map, not the full extraction of the next cover parameters. The replacement of the full inputs costs the deleted raw tail by the differential bounds on both maps. For the first bracket integrate the record derivatives along the segment from zero to $v$, cutting in a common set of indices with zero entries for absent terms. The derivative tail estimate follows by Cauchy with the reserve on the enlarged ball. In the second bracket cancel identical diagrams on injective patches exactly as in [the raw comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3153). Use the following convention for the second bracket. Pair only the terms that the shortest-period comparison cancels, taking the same fixed size threshold $\eta S M^{j-1}$ in both time geometries at step $j$. A pair so identified contributes zero and is omitted as a pair before any new cutoff. For each remaining term apply the $T$ cutoff to its own charged size, using preprojection size on the cover. Removed terms in this remainder are bounded individually with the spare exponential. The decision to omit a pair uses only the common threshold, the retained local indices and the grid identifications in that patch. Equivalently, for each uncancelled term of size at most $T$ test eligibility for the short cancellation using the full list of determining indices of the proposed match. Never delete only one member of an already cancelled pair. The spatial quotient and the liftability of a short patch in its three spatial directions are the same at both time lengths. This subtraction is therefore compatible with the preceding identification. Upon storing the new list, keep its full determining set on its own quotient; the expansion history used for the tail bound need not be attached as new field arguments. The two large positive sums of absolute values of the full raw answers are never used as the norm of their difference.

For the errors at successive stages this gives

$$
 e_{j-1}\le B e_j+C e^{-cT/(1+K_c)^4},\qquad
 e_m\le C e^{-c S M^m}.
$$

The geometric propagation factor is at most $m\max(1,B)^m$, a fixed power of $1+\log n$. Hence the two errors at the endpoint are $O(n^{-A-1})$. The same bound holds at the intermediate stages, proving the ball assertion in Section 1 by induction. The retained lists still have **bounded** bottom incidence by the triangle inequality against each physical list. No exponential in the number of retained steps is charged to the final norm.

## 4. Application to the cut

Use the retained paired lists for the two circles and the doubled circle. At the two alignments the contributions from readings missing the cut cancel. A retained determination can be followed through both sheets because its time diameter is $o(n)$ and roots are counted once per translate. Its actual determining set is still connected, including the local decisions. For readings reaching the cut and the exterior of its width-$d$ bands, the bottom support penalty bounds their sum by $C S^3 e^{-c d}$. Indeed assign each one to an incidence in the two sections at the cut. It requires at least $c d$ cells to reach the exterior. Here $d$ is fixed before $n$ tends to infinity. The classical energy is the same cover calculation evaluated on each quotient and costs an additional factor of $X$. The approximate lists have no need to define a positive measure. Use (C1) on the **exact** lists, treating the endpoint errors by absolute incidence at the stored price. For the comparison on the near-identity bands in the [exchange proof](FIXED_VOLUME_COVER_COMPARISON.md#4-exchange-of-copies) the sufficient error is therefore

$$
       C S^3\big[(1+X)e^{-cd}+X d\rho+O(n^{-A})\big].
$$

This tends to the required tolerance in the order $d$ large, $\rho$ small, then $n$ large. It replaces (R) in that proof. The input here is the original unmarked expansion and its summability with recorded determining sizes. The argument does not apply the first-step construction to a new measure. For a lifted input one must separately establish entry into the same ordinary iteration with the same type of finite-correction bound.
