# Spatial displacement of a joint observation at arbitrary grid spacing

Use the compact positive-clearance reading $F$, $|F|\le M$, $f=P_{X_0}F$, and selected probability of [the row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Keep the sides $S$ of half-width $3w$ in space and $2w$ in time. Pick $b=b_K\to0$, $w/b\to0$. The smaller observation $S_b$ takes the same time range, with spatial distance at least $3w+2b$ from the sphere. All spatial distances are on the period, using a fixed chart containing the sphere with room.

Starting from $S_b$, allow a sequence of observations of microscopic quotient links within the time range. Each call can read an arbitrary joint function on a region of spatial diameter at most $w$, and the next region and the decision to stop may use all previous answers, $S_b$ and independent seeds. Keep the entire record, including the seeds, as $\mathcal A$. Write $n$ for the number of regions. For an unbounded stopping count use truncation, or view the full sequence with a possible infinite count. Then
$$
  \|P_{\mathcal A} f\|_2^2
       \le \|P_S f\|_2^2+
            C M^2\,\mathbb E_\mu\min(1,C_R n w/b)+o_K(1)M^2.        \tag{1}
$$
Here $\mu$ is the unselected periodic law, and the error is uniform in all these observation rules at fixed period, clearance and selector bounds. The expectation can be changed to the selected law with a fixed factor. The estimate holds for a query on an entire region even when its number of links tends to infinity. It requires no private links and applies at the finer grid spacings of [the grid comparison](YM4_Grid_Scales.md).

### A uniform translation estimate with the distant selectors

Let $U$ denote the microscopic field and let $\tau_z U$ denote the array read at spatial offset $z$. For every table $D$ bounded by one on the short interval, including one using independent seeds, one has
$$
 \sup_{|z|\le b}
  |\mathbb E_\nu[\bar F D(\tau_z U)]-\mathbb E_\nu[\bar F D(U)]|=o_K(1)M .
                                                                    \tag{2}
$$
Use lattice offsets only. The assertion also holds with $F=1$. To verify it, translate the distant group in the unselected integral, retaining the two selectors with $F$. Their joint reading is in the complementary arc with a fixed empty length on both ends and is compact in each spatial direction at fixed selector parameters. Use periods large enough that its extent in each direction is less than half the period, as allowed before the volume limit. Let $A$ be its normalised transfer, with the empty ends removed. At either empty end reserve a fixed length $\delta>0$. Then
$$
   \sup_{|z|\le b}
   \|T(\delta)(U_z A U_z^*-A)T(\delta)\|_1=o_K(1)M
$$
with $U_z$ the row translation. In fact in the Hilbert–Schmidt norm with half these lengths, truncate both energies by a fixed upper bound. The tails are uniformly small by the fixed-period heat traces and kernel domination. On the retained energies use [the bounded insertion momentum estimate (68an.280)](../../../LATTICE_MASS_GAP.md#L9059) on each coordinate. Bounded momentum differences give phases converging uniformly to one and the other matrix entries have arbitrarily small squared sum. The remaining two half lengths give the trace-norm claim by Schatten Hölder. The transfer of $D$ has norm at most one and the normalising mass is bounded below. This proves (2) without translating the selected law as though it were invariant. The same estimates hold after integrating the seeds.

### Adaptive observation

Take $D=P_{\mathcal A}F$ in a bounded table version with $|D|\le M$. Draw an independent lattice offset $z$ uniformly in a cube of diameter at most $b$ and side comparable to $b$ about zero. Run that same table on $\tau_z U$. Its initial side data are available in $S$ by the spare spatial margin. Stop and return zero if a requested region is not entirely available from $S$ after translation. This is a randomised estimator using $S$ alone.

Under $\mu$ the full translated array and the seeds of the rule are independent of $z$. Thus one may fix the *entire path of requests on the full translated array* before counting offsets. For any one region choose one of its points. A missed request places that point after translation within $4w+O(h)$ of the sphere. The fraction of offsets is bounded by $C_R w/b$: thicken the offset lattice cubes by their mesh diameter and use the volume of a spherical neighbourhood in a ball of radius $O(b)$. Here $h\le w$ and the sphere has fixed positive radius. A union bound gives the expectation on the right in (1). A bounded density change gives the selected estimate. No conditional independence of the requested regions is used.

For a bounded estimator $D$ its prediction payoff is $2\operatorname{Re}\mathbb E_\nu[\bar F D]-\mathbb E_\nu |D|^2$. At the optimal table this is $\|P_{\mathcal A}F\|_2^2$. Apply (2) twice before stopping, and charge at most $3M^2$ on a missed request. The resulting payoff is at most $\|P_S F\|_2^2$ because the extra random seeds are independent. Finally replace $F$ by $f$ inside both projections using the [short-interval estimate](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row). This proves (1). The corresponding vanishing error for $n w/b\to0$ in probability passes to fixed divided columns by bounded restart approximation and contraction.

### What this excludes

On the slow diagonal of the row transfer $w=h^{1-o(1)}$. For example $b=1/K$ in fixed length units allows $h^{-1+\eta}$ regions for any fixed $\eta>0$. One such region can include arbitrary paths at *all* the intermediate grid refinements at once. Hence neither a finite collection of crossing detectors nor this growing number of adaptively chosen small regions gives a gain over the original sides when the starting observation has the indicated spare width. This is a comparison of optimal payoffs. It does not assert that the prediction difference between two nonnested fields has small norm.

The full graph in the missing region can require order $w^{-2}$ spatial regions of diameter $w$ even to cover a single spherical section. Also (1) needs the spare width on the starting observation. It cannot be applied to an unrestricted optimiser with all of $S$ given for free and then further readings in the gap.

### Suppression of the conditional gain with a common starting observation

One can also obtain a nested estimate for the adaptive readings. Keep the time range fixed at $2w$ on both sides throughout this argument. Write $B(d)$ for the same two observations with spatial distance at least $d$ from the sphere. Put $d_0=3w$, $d_i=3w\exp(i\sqrt K)$ and stop before $d_i>1/K$ in fixed units. There are $\asymp\sqrt K$ adjacent pairs along the slow diagonal. For the fixed packet choose one pair by
$$
       \|P_{B(d_i)} f\|_2^2-\|P_{B(d_{i+1})}f\|_2^2
                                    \le C M^2/\sqrt K .
$$
Such a pair exists by telescoping. The choice is made without seeing any realised field or query rule. The location and radius of the sphere are unchanged.

Use $B(d_{i+1})$ as the starting data, call the final adaptive observation $\mathcal A_i$, and allow at most $\exp(\sqrt K/2)$ requested regions of diameter at most $d_i$. Use offsets of size $(d_{i+1}-d_i)/2$. The displaced estimator uses only $B(d_i)$ until a miss. The probability estimate in (1) now costs $C\exp(-\sqrt K/2)$, and the uniformity of (2) for $|z|\le 1/K$ covers the selected pair. Thus
$$
 \sup_{\mathcal A_i}
       \|P_{\mathcal A_i} f-P_{B(d_{i+1})} f\|_2^2
            \le C M^2\big(K^{-1/2}+e^{-\sqrt K/2}\big)+o_K(1)M^2 .    \tag{3}
$$
In the supremum all observations contain the same starting data, so orthogonality justifies the norm difference. In particular all refinements in each requested region can be given simultaneously. To treat a fixed finite family choose the pair by the sum of its squared projection losses. For a fixed divided column one can first choose the pair using its own bounded second norm, then carry out the displacement comparison by fixed bounded restart approximation, uniformly in the choice of pair. The restart error is paid at the two endpoints only.

This has a direct implication for screening. The entire fine grid together with $B(d_{i+1})$ recovers $f$ in second norm by the grid argument alone. Its gain over $B(d_{i+1})$ is at least $\mathbb E\operatorname{Var}(f\mid S)-o(1)$ because $B(d_{i+1})\subset S$. Hence if a positive variance survives, that much gain must remain even after the optimal adaptive observations in (3). This addresses joint dependence on all levels in the queried regions but leaves the finer graph outside them.
