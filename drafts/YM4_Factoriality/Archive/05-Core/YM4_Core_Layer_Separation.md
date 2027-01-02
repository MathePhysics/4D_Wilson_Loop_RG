# Separation of the two ends of a Core density

Use the scale convention of [Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L480). Fix one order-$n$ label, its domains, histories' discrete choices and support, with $n$ large. Take data of the label which have a history and nonzero cutoff. Distances and scales below refer to this label. Two data need not lie in a common chart. Work with the small construction parameters of the [density theorem](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617), reducing the fixed upper coupling threshold to fit the small constants of [Two Minimisers](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15943). In particular use the uniform regularity of the fields of the term from [history regularity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L19077). This is a result for the Core average, with no identification of its histories with the noisy straight transitions of IV.

Consider the part of the real log weight
$$
         H_{\rm int}=-A(g_n(\cdot)^{-2},U_n)+\mathbf E_n+\mathbf R_n
$$
of [the actual order-$n$ density](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12839). Use real parts if the terms are written in complex coordinates. $\mathbf R_n$ here denotes the interior terms left by the operation. Boundary terms, the measures on components, the final cutoff, and membership of the label are kept separately. As in [the mixed action calculation](YM4_Core_Mixed_Action.md), the action counterterms in $\mathbf E_n$ combine with the first summand to give $-g_0^{-2}A(U_n)$ in the coupling recursion.

Put $p=\lfloor n/3\rfloor$, $q=\lfloor2n/3\rfloor$. There is a decomposition into sums of terms $H_{\rm int}=H_-+H_+$ such that:

* The oscillation of $H_-$ at **fixed data of all layers through $q$** is at most $\epsilon_n$.
* The oscillation of $H_+$ at **fixed data of all layers from $p$ onwards** is at most $\epsilon_n$.

Here include the prescribed microscopic field outside the support with layer zero. Put $N_n=|T^{(n)}|$, $\rho_*=\min_{j\le n,a=0,1,2}\rho_{a,j}$ for the radii of [the pairs of the construction](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L18969), and $C_n=1+g_0^{-2}+\max_{1\le j\le n}(E_0+E_j^{\rm c}+\varrho_j)$. A non-sharp bound for all sufficiently large $n$ is
$$
     \epsilon_n\le C N_n C_n\left[
(1+\rho_*^{-1})L^{4n}e^{-\delta_2 M n}
                   + L^{4n}\exp(-c L^{n/8})\right].                \tag{1}
$$
The first exponential beats the displayed scale loss by [the block size](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7310), $\delta_2 M\ge16\log L$. In particular the bound goes to zero for bounded final grid count and polynomial $C_n,\rho_*^{-1}$. The count of final grid points must be kept for earlier stops.

### Comparison on opposite sides of an intervening layer

Suppose two configurations have the same data on $\Gamma_s$, for an index $s$ equal to $p$ or $q$. We will only use comparisons where the data also agree on every layer to one side of $s$. Put $D=\Omega_{s+1}$. When $D$ and $\Omega_s^c$ are nonempty they are separated by more than $27Ma_s$. The construction also works with $\Omega_s$ the torus. If $D$ is empty there are no higher layers. If $D$ is the torus there are no lower layers. The corresponding comparison on the side with all the data fixed is then exact by uniqueness. Take the following cut on the grid of cubes of side $Ma_s$, writing $D^{[h]}$ for $h$ enlargements by touching cubes on this grid.

For the comparison where layers $\ge s$ agree, use the support $Y=D^{[8]}$. For the comparison where layers $\le s$ agree, use the closure $Y$ of the complement of $D^{[16]}$, intersecting with the original support $W^+$ for the variational problem. The artificial boundary on either side lies well inside $\Gamma_s$. For $l\le s$ take the intersection of $\Omega_l$ with the minimal sequence of order $s$ of $Y$ before the intersection with $W^+$. For $l>s$ keep $\Omega_l$ in the first case and take the empty set in the second. For disconnected regions the erosion defining the minimal sequence is performed on the whole union of cubes. Only its grid geometry is needed. If the enlargement fills the torus, use the unchanged sequence for the upper comparison when there are no differing lower data. Empty sides require no estimate.

To check the geometry, the construction of [the minimal sequence](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7379) removes at most $2(27+L)M_{\rm c}a_{s-1}$ in reaching its domain of order $s$. This is less than $Ma_s$ by the choice of $M$. Intersections preserve the separation $27$ with block size $M_{\rm c}$. At the upper join $D$ is still more than $27M_{\rm c}a_s$ from the new complement. The support conditions at the original boundary follow from those of $W^+$, and at the new boundary from the first erosion. The refined domains are contained in the old domains. The only retained bonds on the new support which are not original determining bonds are in cells within $2Ma_s$ of the artificial cut. Their scale is below $s$ and their parent $s$-blocks and nearest neighbours lie wholly in the original layer $s$. Indeed near the artificial cut the old domains through $s$ fill the neighbourhood and all higher domains miss it. In the remainder of the support the determining cells and their bonds are those on the side of agreement. This uses nested grids with the same origins. One may take the regular block size of the original sequence as $M_{\rm c}$ for the comparison since $M$ is a multiple of it.

Let $U_1,U_2$ be the two original axial minimisers. By [the comparison proposition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7261) both restricted fields are minimal for their induced refined data. At the new bonds each is close to the **same** straight extension. In the parent $s$-blocks use the gauge of the averaging chains, fixing their centres. All chain transports inside these blocks can be set to the identity by [the transport identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L4768). These changes affect no original determining data. Then [the averages inside two blocks](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L4743) differ by at most $C_{\rm s}\alpha$ from the straight extension, where $\alpha$ bounds the plaquette defects in units $(a_0/a_s)^2$. For blocks meeting at a coarse bond the extension uses its common layer-$s$ datum. For a fine bond within one parent the extension is the identity. The two induced arrays differ by a logarithm of size at most $4C_{\rm s}\alpha$ on this strip and agree elsewhere. Their regularity follows from [Two Minimisers, part (i)](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15950). The smallness needed for the comparison follows by the same constants as in [the smaller-support argument](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13035). In particular the difference is small on the *new* bonds even if there is no small logarithmic change between the two original sets of differing data.

On this support write $U_2=(e^{ia_0 H}U_1)^w$ by the comparison theorem and uniqueness. For every fine link based in an unchanged cell in original layer $l$ on the retained side,
$$
     a_0 |H|\le C\exp[-\tfrac12\delta_2\,27M(|l-s|-1)_+] .         \tag{2}
$$
Indeed the distance in the refined sequence can only increase, since its local spacing can only decrease. The starts of the changed bonds lie in the original layer $s$. Apply [the weighted distance inequality](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L517) in the original sequence. The support correction on outermost frozen bonds is diagonal and is zero away from the modified strip. In applying (2) to a local gauge-invariant function the entire $w$ drops out.

### Assigning the integrated terms to the two sides

Assign each fine plaquette in the supported action, each regular summand at a base point of either family, and each uncollected interior $\mathbf R$ summand of the label separately. For a domain $X$ at scale $j$, use as reading set the domain including its width (at most three enlargements on $\pi_j$). Include the plaquette stencil for the currents at interior bonds. This lies inside $\Omega_j$ for the interior terms by [the margin of $\Lambda_j$](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12849). A plaquette outside the support uses only fine data and is assigned to $H_-$. Constants can be assigned either way.

If every site needed has original layer index at most $7n/12$, assign the term to $H_-$. Otherwise, if every site has index at least $5n/12$, assign it to $H_+$. In the first case use the lower-side comparison at $s=q$ and in the second the upper-side comparison at $s=p$. The sites under consideration are in the unchanged cells of these restrictions. For instance sites well below $q$ are outside $\Omega_q$, whereas the deleted neighbourhood of $\Omega_{q+1}$ lies inside $\Omega_q$ with a margin. The same holds on the other side by nesting. In (2) the distance in indices is at least $n/12-O(1)$. Thus after a real change of frame on the entire reading set the two configurations differ on each fine link by at most
$$
                         \sigma_n=C e^{-\delta_2 M n}
$$
for large $n$, since $27/24>1$. All constants are fixed before taking $n$ large.

The remaining domains have $j\le 5n/12$ and contain in their reading set a point outside $\Omega_{\lfloor 5n/12\rfloor+1}$ and one in $\Omega_{\lfloor7n/12\rfloor}$. By the separation of the last two nested domains on the way to the latter point the physical diameter is at least $27Ma_{\lfloor7n/12\rfloor-1}$. An enlarged domain has diameter at most $CMa_j(1+d_j(X))$ by [the domain count](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L610). Consequently $d_j(X)\ge c L^{n/8}$ for all large $n$. No fine plaquette has this property. Assign the remaining domains to $H_-$ and bound their two values by their absolute estimates, reserving a fixed part of the domain exponential. The summation over domains rooted at one cube then costs $C C_n e^{-c L^{n/8}}$.

### Local continuity of the integrated terms

Here is the continuity bound used in the site sum. Use Core's construction with $q_1=q_0$ and the small parameter choices of [the pair inclusion for the second family](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L21673). In particular take the smaller space with constants $f_{\rm R}\alpha_{0,j}, f_{\rm R}\alpha_{1,j}$ inside the regular spaces used for both families. These scale-dependent constants can be made smaller than the fixed regular constants by decreasing the upper coupling threshold.

For the two configurations in the common frame on the reading set write $U'=e^{iB}U$ there. The local logarithm has norm at most $C\sigma_n$. At the interior bonds, locality of the Wilson current gives
$$
        \|J(U')-J(U)\|_\infty\le C a_0^{-3}\sigma_n.
$$
Use the following local family in one complex variable:
$$
           (e^{itB}U,\ J(U)+t[J(U')-J(U)]) .                       \tag{3}
$$
In particular its second entry need not be the current of its first at nonreal $t$. The two endpoints are the desired pairs. Take $|t|\sigma_n\le c\,\min(1,\rho_*)L^{-3j}$.

To check the domain of (3), the background is a root of kind (i) and satisfies the explicit bounds with half the smaller radii by [the pair theorem](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L18969) and [layer regularity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L19196). As in [the verification for the interior families](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23909), take $K=\psi=0$, with the current itself as the last component of the second entry. The reading set is in $\Omega_j$, so the explicit bounds use the unit $a_j$. The added field $tB/a_0$ costs at most $C L^j|t|\sigma_n$ in value and $C L^{2j}|t|\sigma_n$ in first differences by the triangle inequality. The complex plaquette changes by at most $C|t|\sigma_n$ and the added second entry costs $C L^{3j}|t|\sigma_n$ in the required units. The real reference field and its extension are unchanged. These bounds leave room in (E1)--(E4) and give precisely [the free-field formation (iv)](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L18921) at $i=j$, with no chain and no change of the gauge frame as $t$ varies. The margin lemma and the [inclusion in the space of regular pairs](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L21486) apply with this same real root. This verifies the analytic family for the first and second regular families and for the interior operation terms. It does not verify a simultaneous rotation of pending variables of a relic term.

Thus the term is bounded on that disc by $C_n e^{-\kappa d_j(X)}$. Cauchy's estimate between $0$ and $1$ gives the difference bound
$$
     C C_n e^{-\kappa d_j(X)}
               (1+\rho_*^{-1})L^{3j}\sigma_n .
$$
If the disc radius is less than two, the same inequality follows from the two endpoint bounds with an increased constant. The real frame changes used in reaching (3) do not change either value by gauge invariance. This step is why the estimate is for the summed logarithmic contributions of fluctuation integrations, beyond the least-action term alone.

At scale $j$ the number of base points is at most $N_n L^{4(n-j)}$. For a term without a base point charge it to one of its cubes. Apply the domain sum at each base point. The sum with the derivative loss is bounded by $C N_n L^{4n}$ since $\sum_{j=1}^n L^{-j}$ is bounded. The fine plaquette sum costs at most $C N_n L^{4n}g_0^{-2}\sigma_n$. The domain tail above costs $C N_n L^{4n} C_n e^{-c L^{n/8}}$. This proves (1) with the full site count.

### Integration of the intermediate variables

Work on the positive labelled measure of the [density theorem](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617), in the coupling recursion with $F_j=1$. Let $\mathcal A_-$ record the fixed label information and determining data through $q$, and $\mathcal A_+$ the same label information and determining data from $p$ onwards. Under the normalised measure $P$ set
$$
        \widehat H_\pm=\mathbb E_P[H_\pm\mid\mathcal A_\pm].
$$
Conditional averaging here is only a way to choose measurable values on occupied fibres. The oscillation bounds prove $|H_\pm-\widehat H_\pm|\le\epsilon_n$ almost surely. They do not require that recombining two arbitrary sets of data gives an admissible history.

Replace $H_{\rm int}$ by $\widehat H_-+\widehat H_+$ while keeping the remaining factors exactly as they are. In the resulting law $\widehat P$ the two pieces of the interior exponent read overlapping ranges of layers. The comparison **after any remaining integrations**, including the sum of positive labels, is
$$
 e^{-4\epsilon_n}\le
 \frac{d\widehat P(\cdot\mid\mathcal O)}{dP(\cdot\mid\mathcal O)}
                       \le e^{4\epsilon_n}\quad\text{almost surely}.
$$
This follows by dividing the multiplier by its conditional expectation. It remains true upon adjoining any common probability kernel to both laws. In particular, bounded conditional prediction risks for any such joint experiment are comparable with these same factors, by taking the infimum of the squared loss. There is no division by the probability of a microscopic side event. This does not construct a local kernel for the side readings.

The estimate isolates a contribution which can be removed from the **exponent**. It does not separate the marginal probabilities of the two ends. Even if all other factors split, writing $z$ for the overlap, integration would give a kernel of the form $\int A(x,z)B(y,z)\,d\lambda(z)$, retaining the covariance of the normalised conditional means over $z$. In the actual Core formula the component measures may in addition read the background in three extra layers of cubes, and the boundary terms carry fluctuation and boundary fields. Their supports are the enlarged $X^\natural$ of [the boundary definition](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12742). For these terms a frame change of the pair alone while holding the fluctuation fields fixed is not an invariance. This is why they were excluded from the two sums.

Finally the [step identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13190) carries a bounded invariant microscopic weight inside the integral. A side observation may be introduced that way after gauge averaging. It need not be measurable on $\mathcal A_-$: for the term with $\Omega_1=\cdots=\Omega_n=\mathbb T$ all determining data are at layer $n$. The microscopic side likelihood can depend on the eliminated fluctuations even on that term. Thus neither the geometry of a spatial sphere nor a time separation alone allows the two marked sources and the side likelihood to be assigned to the two ranges in (1).
