# A multiplicative bound for defects on reached grids near the cutoff

Take the actual straight history at fixed physical period. Let $K$ be the microscopic index and $i$ a reached index in powers of the mesh ratio. Work in a terminal range $K-i=o(K)$, including the slow diagonal $j$ of [the row transfer](../Archive/10-Time-faces/YM4_Row_Insertion_Transfer.md) and the indices $i=j-O(\log j)$ of [the short products](../Archive/06-Spatial-reconstruction/YM4_Relative_Orientation.md). Here the slow diagonal is taken with a sublinear number of steps. By the bare window and [bounded strength increments](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2236), $c I\le X_i\le C I$, $I=1+i$. The same proof works throughout a sufficiently small fixed terminal fraction of the steps.

For any fixed small threshold $\zeta>0$ and any fixed $A$, there is an integer $B$ independent of $i,K$ such that
$$
 \mathbb P\{\text{some box of side }I^A
          \text{ contains more than }B
          \text{ plaquettes of defect at least }\zeta\}
                          \le C_P e^{-c I}.                         \tag{1}
$$
Here lengths are in sites of the output mesh. The constants can depend on $A,\zeta$ and the group. A fixed bounded change of density for the selectors costs only its upper bound at the end. The difference from the [previous sparsity argument](YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) is that the comparison with a local calculation is **relative in probability**, before applying the chessboard bound.

## Local cylinders

Use disjoint compatible cells of a fixed large side $b a_i$ and a target in the central part of each selected cell. Use the grid offsets and shortening of the preceding sparsity argument, with $b$ now a fixed compatible power. For any specified $l$ cells compare the actual conditional probability of prescribed central events at $i$, given the whole microscopic field, with the product of probabilities from independent cell computations. The central events here use the bounded neighbourhood of one specified plaquette per cell. The two probabilities bound each other up to the factor
$$
                            \exp(C l I e^{-c b}).                   \tag{2}
$$
For the cell computations complete the cell on its own compatible cube and use the same history parameters, independent randomness and the matching subgrid phases. At each reached output $k\ge i$ keep an inner patch in each cell, containing the target at $i$. Increase the preceding input patch by a margin $c_* b a_i(a_k/a_i)^{1/2}$ in passing from $k$ to its finer input. The sum of these margins and local stencil allowances fits inside the cell. Increase $b$ first so the margins dominate all fixed stencil sizes. For arbitrary full inputs agreeing on those input patches, the decision seeds for the kept outputs can be coupled identically there. The masks agree on the common interior even at ties. For every kept centre, the [weighted drift comparison](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555) bounds the difference by
$$
                 C\exp(-c b(a_i/a_k)^{1/2}).
$$
This includes arbitrary exterior choices. One may equivalently compare all computations to the local rule with the exterior equations deleted. The initial combined step has only a fixed extra ratio. The log of a normalised final chord varies by at most $C(1+k)$ times centre distance, uniformly in the output, by [the chord formula](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966). The logarithmic cost per cell at the step is therefore at most
$$
         C(1+k)(1+b a_i/a_k)^4\exp(-c b(a_i/a_k)^{1/2}).
$$
Use the independent final draws in the disjoint patches. The bound is uniform before averaging the discrete choices, whose interior rules have the same law, and before averaging any exterior inputs given the retained patch history. Thus it bounds the ratio of the two conditional transition densities for the entire kept array. Multiplication in forward order and geometric summation prove (2). One never requires that the probability of any mismatch be small compared to the rare event by an additive estimate.

## Returning to the original volume

On the reflected cube of side $2 b a_i$ the probability of the specified plaquette defect is at most
$$
        \exp\{-c_\zeta X_i+C b^4(1+\log X_i)\}.
$$
Indeed the regular action lower bound supplies the cost $c_\zeta X_i$ on passing configurations, a compulsory failed label supplies the corresponding cost otherwise, and the small-ball lower bound for the partition function costs $C b^4(1+\log X_i)$. These are exactly [the small-cube estimates](YM4_Local_RG.md#the-cost-of-a-fixed-defect), with a fixed count instead of a growing one. The coefficient of $X_i$ is independent of the sufficiently large fixed count $b$. Use (2) for one cell on that cube to bound the expected local event probability there.

The local probability is a bounded function between zero and one of the microscopic cell. Apply the [shortened chessboard bound of IV](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L738) on the full cube to the product of the local probabilities. The pressure comparison costs $C_b(1+\log I)$ per cell by stopping both cubes with the same number of steps at mesh $a_i$ and bounding the reduced masses. The sixteenth root on the reflected cube needs only one of the factors, since all others are at most one. Finally use (2) again for the $l$ cells on the full cube. The result before selection is at most
$$
   \exp\left\{l\left[-c_\zeta X_i/16+
             C_b(1+\log I)+ C I e^{-c b}\right]\right\}.
$$
Fix $b$ large enough to absorb the last term using the uniform linear lower bound on $X_i$, and then take $i$ large. This gives $e^{-c' I l}$. For more than $B$ bad plaquettes in a polynomial box, some offset has $l\ge c B/b^4$ distinct cells with such central positions. There are at most $\exp(C_P' i+O_A(l\log I))$ choices of boxes and positions at a fixed $l$. Choose a fixed $B$ large enough and sum. This proves (1). The geometric sum over late reached indices is also exponentially small.

In particular the smaller exceptional set in (1) refers to the original full grid, including regions not observed on the sides. It is not a uniform claim for every fibre of an imposed boundary observation.
