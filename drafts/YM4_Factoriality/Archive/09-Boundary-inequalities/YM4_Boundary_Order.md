# How much locality can the normalised boundary response have?

Use the periodic Wilson sequence of IV, under the heat trace and momentum estimates specified below. A restriction on a proposed boundary expansion comes from using the transfer matrix along two axes. The argument is prior to imposing any boundary regularity and uses the unselected positive measure at each fixed period. It gives an obstruction even when the response is uniformly bounded only after summation.

Fix a spatial coordinate $x$ and the time coordinate $t$. Take any bounded table $B_K$ of microscopic links in a time interval of width tending to zero. A table has order at most $k$ in $x$ if it is a finite sum of terms each using links in at most $k$ intervals in $x$ of lengths at most $\delta_K\to0$. The intervals can move with the term, and the other two spatial coordinates are unrestricted. Bound the whole table by one on all arrays. There is no bound on the number or the sizes of the summands. Use real or complex measurable terms, taking bounded representatives at each cutoff. A uniform limit at each cutoff also suffices.

**Claim.** For fixed $k$, let $A_K$ be the time transfer of the table, normalised in vacuum units. At fixed physical period $P$, for all $E_*<\infty$ and $\eta>0$,
$$
  \sum_{\substack{E_a,E_b\le E_*\\ |E_a-E_b|\ge\eta}}
               |(A_K)_{ab}|^2\longrightarrow0 .                    \tag{1}
$$
Here $E_a$ are the excitation energies of the lattice transfer. This statement and its proof refer to the limiting sequence, including tables that change with the cutoff. At fixed period the conclusion concerns equal-energy blocks. The selected physical consequence is given below.

## Two shrinking coordinate intervals

First assume the whole table is supported in one shrinking interval in each of $t,x$. Centre them at zero by translation and padding to site layers. Decompose into parities under the two commuting reflections. It suffices to treat one parity component. Write its reflection signs as $\epsilon_t,\epsilon_x$, without including complex conjugation. Consider
$$
  C_K(t,x)=\mathbb E_\mu[\overline{B_K}\,\tau_{t,x}B_K] .
$$
The two-dimensional discrete Fourier coefficients are nonnegative and sum to at most one by translation invariance and the bound on the table. Along a subsequence take limits $c(n,m)$ for all fixed integer labels. Thus $\sum_{n,m}c(n,m)\le1$. We can further extract all bounded-energy matrix elements in both choices of transfer direction. Use the positive heat traces at fixed physical lengths, the [microscopic momentum tightness (68an.280)](../../../LATTICE_MASS_GAP.md#L9059) and the [matrix-element spectrum bound (248)](../../../CONTINUUM_BUBBLE.md#L4343) in both directions. The latter applies after padding the insertion to a fixed small time width. On bounded energies padding multiplies its entries by strictly positive heat factors, so it does not change which limits are nonzero. For the use below even the bound $|p_a-p_b|\le 2(E_a+E_b)+C_P$ from the pressure comparison preceding (250) suffices, on adjusting constants.

With $\omega_n=2\pi n/P$, the time expansion is
$$
 c(n,m)=\frac{\epsilon_t}{Z}\sum_{p_b-p_a=\omega_m}
        |A_{ab}|^2\, W_n(E_a,E_b),\qquad
 W_n(u,v)=\operatorname{Re}\frac1P\int_0^P
                e^{-(P-s)u-sv}e^{-i\omega_n s}\,ds .             \tag{2}
$$
Momentum conventions may reverse both differences. Here $Z$ is the limiting vacuum-normalised trace at $P$. To justify (2), first stay a positive distance from the ends of the time circle. There the reflected first insertion gives the adjoint transfer times $\epsilon_t$. The two actual empty lengths lose at most the shrinking width. Their heat weights make energy truncation uniform by the shorter heat traces and the transfer bound $\|A_K\|\le1$. The fixed spatial Fourier mode selects the momentum difference modulo the site count. Tightness discards escaping bounded-energy differences. The omitted arcs cost at most their relative length in the original integral since $|C_K|\le1$. The limiting integrated series converges absolutely since $|W_n(u,v)|\le e^{-P\min(u,v)}$ and row and column squared sums of the limiting matrix are bounded by one. The same calculation with $x$ as time gives (2) with $n,m$ interchanged, the other matrix and $\epsilon_x$.

For $u\ne v$,
$$
 W_n(u,v)=\frac{(e^{-Pu}-e^{-Pv})(v-u)}{P((v-u)^2+\omega_n^2)} .
$$
At $u=v$ it is zero unless $n=0$, when it equals $e^{-Pu}$. Thus all weights are nonnegative. If either parity is odd all $c(n,m)$ vanish. Otherwise suppose a bounded-energy time entry with $u\ne v$ has nonzero limit. It has a fixed integer momentum difference $m_0$ after extraction. Equation (2) gives $c(n,m_0)\ge c_0/n^2$ for all large $n$.

Use the other transfer on this same row of Fourier coefficients. A contributing pair of energies $u',v'$ has $u'+v'\ge|\omega_n|$ by (248). Pairs with $\min(u',v')\ge|\omega_n|/4$ cost at most $C e^{-P|\omega_n|/8}$ in total, by the trace at $P/2$ and the row and column bounds. On all remaining pairs $|u'-v'|\ge|\omega_n|/2$. Therefore $W_m(u',v')\ge W_{m_0}(u',v')/5$ for $|m|\le |n|$. This gives $c(n,m)\ge c_1/n^2$ throughout that range for large $n$. The sum over the two integer labels diverges, a contradiction. With the weaker pressure bound use the threshold $|\omega_n|/10$ and a smaller constant. The same contradiction in the odd case follows directly from (2) and $c(n,m)=0$. The fixed heat trace bounds the number of states below $E_*$, so extracting a single nonvanishing off-diagonal pair would witness any failure of (1).

## From individual intervals to arbitrary sums

We give the details because a count of summands cannot be put in front of (1). For a single shrinking time window, (1) implies that its insertion can be moved in time within positive empty margins without changing the limiting trace against any bounded complementary insertion. On fixed energy pairs the two heat factors change by a quantity tending to zero uniformly on nearly equal energies as their difference goes to zero. The remaining entries vanish by (1). The omitted energy tails are uniformly small by the shorter heat traces. In this argument one can vary any one bounded argument with all the others fixed, or integrate a table against the complementary matrix-entry measures at fixed energies. These measures have variation at most one by kernel domination.

We use induction on $k$. At $k=0$ the assertion is immediate. For the induction step the following observation handles interactions between a fixed number of separated intervals in $x$.

Let a bounded table use a fixed finite number of groups of links in $x$ intervals separated by positive gaps, all in the same shrinking time band. Suppose in each group, when the others are fixed, its sections have order at most $k-1$ in $x$, uniformly with the same shrinking bound. It suffices that this section property is preserved under integration against fixed finite measures of the other groups, as holds for the finite sums used below. Then the table has (1). To see this take the time-reflected conjugate and an identical copy at a time separation $s$ in a closed interval strictly inside $(0,P/4)$. Displace each group and its reflected partner by the **same** small real time shift $t_j$, using distinct $t_j$. The cost of this displacement tends uniformly to zero as $\max|t_j|\to0$ after the cutoff limit. Indeed use $x$ as transfer time, with one occupied interval per group containing both its copies. There are fixed empty gaps. Truncate the energies in every gap, then integrate the other groups against their matrix-entry measures. The remaining group is supported in a time arc shorter than $P/2$, so (68an.280) gives equicontinuity for its displacement by bounding the difference of its translation phases. This uses no time regularity of any microscopic table. The estimates are uniform by the finite number of retained entries and bounded variations, and the gaps bound the energy tails.

For fixed distinct displacements all the individual group occurrences now have distinct times. In the time transfer, truncate at the intervening positive gaps. Each occurrence contributes a matrix-entry measure. For any occurrence, integrate all other occurrences first. The result has order at most $k-1$ in that group's coordinate and a uniform bound. By induction any term with an energy change bounded away from zero there tends to zero. More explicitly, to extract a limiting entry of this multiple integral one may vary the integrated table with the cutoff and the other bounded energy indices. There are only finitely many indices after truncation. All surviving terms consequently have equal energies on every gap. Their heat factors depend only on the total empty length. Varying $s$ in the indicated interval, without changing the order of occurrences, makes no change in the limit. Removing the displacement by the equicontinuity just proved shows that the original reflected two-insertion trace is constant in $s$ in the limit. Its transfer expansion has nonnegative coefficients $|A_{ab}|^2$ multiplying $e^{-(P-s)E_a-sE_b}$. A second symmetric difference in $s$ on the interior is strictly positive for any nonzero off-diagonal limiting entry. This proves (1) for the grouped table.

Partition the spatial circle into $J$ intervals at fixed $J$. Use $L$ translates of the partition with boundaries spaced $P/(JL)$, rounded to the lattice. In each remove strips of half-width $P/(10JL)$ at its boundaries by fixing their arguments to reference values. At late cutoffs the strips of different translates are separated by more than the shrinking interaction range. For each input array the table obtained by applying any subset of these $L$ replacements is a multilinear Boolean polynomial of degree at most $k$ in the replacement indicators. Indeed a term can see at most $k$ strips from distinct translates. Taking the uniform average over single replacements changes the original table in supremum norm by at most $C k^2/L$. To check this, use independent Bernoulli replacements of parameter $p$. The expected table is a polynomial of degree at most $k$, bounded by one on $[0,1]$, and its derivative at zero is $L$ times the average change. Apply the polynomial Markov inequality. The argument is pointwise and needs no control of individual coefficients.

For each partition after the replacement the surviving bins are separated. Decompose the table by anchored differences in these $J$ bins, with one reference assignment per bin. The term indexed by $I$ is the alternating sum over subsets of $I$, varying just the selected bins and setting all others to their reference values. Only $|I|\le k$ occur, since each original term can meet at most $k$ surviving bins. The bound is $2^{|I|}$. If $|I|\ge2$, each surviving original summand must meet at least two bins and hence has order at most $k-1$ in every single bin. The grouped argument handles these finitely many terms at fixed $J,L$.

For the single-bin terms $b_j$ one has $\sum_j\|b_j\|_\infty\le C k^2$, uniformly also in $J$. Choose individual input values nearly attaining their separate suprema, and a subset in a common phase sector. Starting from the reference assignment, switch each of these bins independently to its chosen value with probability $p$. The derivative of the expectation at zero is the sum of the chosen singleton values. The polynomial again has degree at most $k$ and bound one. Use the endpoint derivative inequality and a finite partition of the complex phases. This proves the assertion on taking the individual errors to zero.

For $J\to\infty$ the largest possible bounded-energy off-diagonal norm in (1), taking its square root and normalising a single-bin table by its supremum, tends to zero in cutoff upper limit by the two-shrinking-interval argument. Otherwise a diagonal sequence of shrinking intervals would violate that argument. The bound on $\sum_j\|b_j\|_\infty$ now handles the entire single-bin sum. Take the cutoff limit first at fixed $J,L$, then $J\to\infty$ and then $L\to\infty$. Transfer on the retained finite-energy subspace costs at most a fixed factor for the supremum error $Ck^2/L$. This proves (1) in full.

## Selected vacuum and the obstruction to a boundary expansion

Use the [time-averaged positive selectors](YM4_Boundary_Correlation.md#which-physical-vectors-are-reached) for the chosen ergodic vacuum. Let $F$ be a bounded compact upper restart with fixed clearance from the shrinking time window, and fix $s>0$. In the original unselected trace with the two selector factors, move $B_K$ backwards by time $s$ within the empty margins. At fixed period and selector bounds, once the placements allow this displacement, the cost tends to zero by (1). All remaining factors form one bounded complementary insertion. The positive selector denominator is bounded below at this stage. Translate the whole picture forwards again by $s$. This returns $B_K$ to the original links and displaces $F$ and the selectors. The simultaneous selector shift vanishes in the prescribed averages by the estimate used in (M) there. Therefore
$$
       \lim_{\rm ord}\mathbb E_\nu[\overline{B_K}(F-\tau_s F)]=0.     \tag{3}
$$
By the [short-interval estimate](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row), both upper readings in (3) can be replaced by their predictions from $X_0$. A thin window not centred at zero can be enlarged symmetrically when it approaches zero. Use the cutoff limit at fixed bounds first. For physical columns apply (3) at fixed restart depth and then use the reflected approximation at the two ends. The translates of a common restart represent the original heat translates in the limiting space. The identity extends by density from the sufficiently translated lists. In particular, writing $j$ for the selected row isometry,
$$
   \lim_{\rm ord}\langle B_K,j\xi\rangle=0
       \qquad \big(\xi\perp\ker H\big).                              \tag{4}
$$
Indeed the closure of the range of $1-e^{-sH}$ is $(\ker H)^\perp$. Under vacuum uniqueness this is the entire centred physical space. Equations (3)–(4) only require a fixed uniform bound on the table, which can depend on $k$. They do not require it to be a physical multiplication operator.

For a centred $\xi$ as in (4) the second-norm error of any such sequence satisfies
$$
          \liminf_{\rm ord}\|j\xi-B_K\|_2^2\ge\|\xi\|^2 .           \tag{5}
$$
The same conclusion holds if a different fixed order and a different finite uniform bound are allowed at each requested approximation accuracy. Take the ordered limits at each such choice first. Thus even though the [displacement argument](YM4_Response_Cancellation.md) permits orders growing with the cutoff, no fixed-order truncation scheme of this kind can approximate a nonzero centred physical column. The conclusion is about a uniform bound on *all* inputs. It would be incorrect to apply this result to a table merely known to be bounded on likely configurations.

For the [frame tables](../06-Spatial-reconstruction/YM4_Frame_Response.md) the same conclusion for centred physical pairings holds when each term uses at most a fixed number of shrinking regions, counting all its side dependencies. First compute the true columns by completions in balls of physical radius $a_i(1+i)^3$ around their links, using the shared proposal construction. The cost of any mismatch is $O_P(\exp(Ci-c i^3))$ at fixed outer parameters, including a union over the array. The side copies already use shrinking patches. Fix the independent seeds and completions before counting supports. The resulting table of microscopic links is in a shrinking time band and uses only the fixed number of enlarged shrinking regions in each term. Apply the preceding uniform estimate, average the seeds and restore the true columns. For such a conclusion about $P_D(j\xi)$ itself one must also have a nonzero pairing to approximate. If $\|P_D(j\xi)\|$ has a positive limit, that pairing is $\|P_D(j\xi)\|^2$ and (4) precludes the approximation.

### Consequence for the proposed tree weights

Suppose the **normalised** response on the microscopic row or its quotient band has an expansion on connected sets of $w$-cells with bounds
$$
       \sum_A e^{\sigma |A|}\|b_A\|_\infty\le B_K,\qquad
          \sigma>0,\qquad w\log(2+B_K)\to0 .
$$
Take a cutoff $n_K$ with $\sigma n_K-\log(2+B_K)\to\infty$ and $w n_K\to0$. The discarded sum tends uniformly to zero. If the response is bounded, so is the sum left over. Every term is in one shrinking $x$ interval since its support is connected and has diameter at most $C w n_K$. This gives (4) with $k=1$. The argument also works for a fixed number of connected components per term. In particular a uniform rooted incidence bound at this resolution, with at most a polynomial number of roots in $1/w$, is impossible for a response with a nonzero centred physical pairing.

This does not contradict the [rooted classical estimate of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2483). There the cells are in units of a *retained* mesh, on the charts with fixed decisions. A single such cell can subtend a fixed physical length when the whole depth is integrated. The [marked estimate](../04-Wilson-RG/YM4_Marked_Suppression.md) also allows exponential cost in the contour length in mesh units, and its intermediate normalised statement applies on the sparse event. Neither asserts the forbidden bound on the complete normalised boundary response.

## Where the obstruction first appears in a derivative calculation

Take the raw time row $X$ and a bounded positive-clearance restart $F$ as in (3). The selectors are the positive distant ones. At fixed cutoff $u(X)=\mathbb E_\nu[F\mid X]$ has a smooth version on the whole product group. The [Wilson plaquette action](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89) gives an exact formula after cancelling all the spatial plaquettes of the row in numerator and denominator. Denote the remaining fields by $Z$. Write the two incident temporal plaquette terms for the spatial link $e$ as $\beta\, \operatorname{Re}\operatorname{tr}(X_e B_{e,\pm}(Z))$ by cyclicity and inversion. No other row link occurs in either term. Thus, with a positive finite measure $\rho$ independent of $X$ containing all remaining weights,
$$
       u(X)=\left.\partial_\lambda\log
           \int \exp\left(\lambda F(Z)+\beta\sum_{e,\pm}
                        \operatorname{Re}\operatorname{tr}(X_e B_{e,\pm}(Z))\right)
                 \,d\rho(Z)\right|_{\lambda=0}.
$$
For an invariant derivative $D_{e,v}$ define the real force $J_{e,v}$ by differentiating the two temporal terms including $\beta$. For distinct links one has
$$
   D_{e_1,v_1}\cdots D_{e_n,v_n}u(X)
            =\operatorname{cum}_{X}(F,J_{e_1,v_1},\ldots,J_{e_n,v_n}).     \tag{6}
$$
This is the connected cumulant at the prescribed row in the actual lattice integral. It follows by differentiation since no derivative can hit a force at another link. The contractions with the directions transform covariantly under site changes. In particular the norm of this multilinear form does not depend on frames. This argument neither differentiates a discontinuous RG decision nor assumes a density for continuum boundary values.

Let $d_x(e,e')$ be circular distance in the one spatial projection of the link midpoints. For $\delta>0$ set
$$
     B_K(\delta)=\sum_{e,e':\,d_x(e,e')\ge\delta}
         \sup_{X,\ |v|,|v'|\le1}
           |\operatorname{cum}_X(F,J_{e,v},J_{e',v'})| .
$$
If $B_K(\delta_K)\to0$ for some $\delta_K\to0$ at the cutoff stage, then $u$ has zero pairing with every $\xi\perp\ker H$ in (4). In fact the same conclusion holds if $B_K(\delta)\to0$ at each fixed positive physical separation, by a slow diagonal.

For the proof split the $x$ circle into consecutive bins of widths between $2\delta_K$ and $4\delta_K$, increasing $\delta_K$ to at least $2h_K$ if necessary, and assign each row link by midpoint. Start at a common reference row. Switch the bins successively to their input values. In each increment keep just the already switched **neighbours** of the current bin, setting all other earlier bins back to reference in both terms. Each error is a mixed finite difference between the current bin and the removed earlier bins. Telescope within those two groups link by link. Each pair occurs at most once, with links in non-neighbouring bins, so integration along group geodesics bounds the total supremum error by $\operatorname{diam}(G)^2 B_K(\delta_K)$. The approximate sum including the reference constant depends termwise on a single shrinking interval, and is uniformly bounded because its error from $u$ is uniformly small. Equation (4) applies. Gauge averaging the approximation, if desired, preserves these properties.

There is also a version without a sum of individual suprema. Replace $B_K$ by the sum over non-neighbouring **bins** of the supremum of the mixed finite difference under two independent bin changes, in arbitrary common background data. The same telescoping proves the assertion. At each fixed bin count this is a finite sum. Hence if the projected response has a nonzero centred physical pairing, even uniform disappearance of these bin differences for every fixed pair of separated macroscopic bins cannot hold. This conclusion concerns a supremum over boundary values. It supplies no lower bound for the probability of the backgrounds witnessing a large difference.

In particular a bound $C h_K^{-p}\exp(-c\,d_x(e,e')/h_K)$ with constants uniform in the boundary values and fixed physical volume would fail for (6) already at $n=2$ whenever the restart carries a nonzero centred physical pairing: the polynomial number of row links is harmless at every fixed separation. This conclusion is about the full row response. For a different conditioning the obstruction applies to its own nonzero physical component, not automatically to a component from which a side-measurable response has already been subtracted.
