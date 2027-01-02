# One common centre across the sphere

Use [the side estimator](YM4_Frame_Synchronisation.md) with its hypotheses and a finite connected cover of the sphere by transverse parameter squares with spare margins, allowing different signed coordinate directions. Use columns from the inner to the outer side in all the squares in the same history. Include the side comparisons below in $T_*$. They are made from the raw inner portions $L_0$ of the two sides and independent seeds coupled with the true history. Draw two histories independently given $T_*$. With $N$ columns, counted once per chart in which they are used,
$$
       \mathbb E\min_{z\in Z(G)}
         \frac1N\sum_x\|U^1_x-z U^2_x\|^2\longrightarrow0 .          \tag{1}
$$
The same central multiplier works in the entire sum. This requires controlling the connected sets on which the local adjoint estimate fails. Pointwise convergence alone would allow a separating curve.

## High moments of the local estimator

Put $\delta_i=i^{-1/512}$. The probability that the error in the adjoint estimate at a given column exceeds $\delta_i$ is $O_B(i^{-B})$ for each fixed $B$. The same is true of a discrepancy exceeding $\delta_i$ in either neighbouring comparison in the two copies. Indeed the latter uses a filling of $O((\log i)^2)$ plaquettes, the local bound $b_i/\sqrt X$ and $\sqrt X\ge c i^{1/8}$. A specified end copy fails with probability smaller than any power.

For the adjoint estimate keep the factors in the integration by parts of the preceding note. Use true links first. For two fixed indices let
$$
          Z_0=N_i^{-1}\sum_k L_k^{-,a}L_k^{+,b}
                       -{\bf1}_{a=b}c_x,\qquad N_i=\lfloor i^{1/128}\rfloor .
$$
Apply the local equation to $L_k^{-,a}$ with multiplier $L_k^{+,b}Z_0^{2p-1}$ for a fixed integer $p\ge1$ and average in $k$. The principal derivative on the companion cancels the centring term. The principal derivative on $Z_0$ gives
$$
 \frac1{N_i}\sum_l\left[
 K_i(z_k^--z_l^-)\,L_l^{+,b}
  +{\bf1}_{a=b}K_i(z_k^--z_l^+)\,L_l^{-,a}\right],
$$
bounded by $C b_i/N_i$ on the good box by summability along the line. Replacement errors on the distinguished field, the derivative on the companion and the divergence leave $Z_0^{2p-1}$ intact. A derivative error inside $Z_0$ leaves $Z_0^{2p-2}$ and the $N_i$ errors are averaged. The remaining factors on the good box are at most logarithmic powers and the exceptional contributions are smaller than any power by the polynomial global bounds for fixed $p$. Thus with $H_i=C_p(1+\log i)^{C_p}$,
$$
 \mathbb E |Z_0|^{2p}\le H_i\left[i^{-1/64}\mathbb E|Z_0|^{2p-1}
 +(N_i^{-1}+i^{-1/64})\mathbb E|Z_0|^{2p-2}\right]+O_{p,B}(i^{-B}).
$$
Hölder gives $\|Z_0\|_{2p}\le C_p(1+\log i)^{C_p}i^{-1/256}$. Divide by $|c_x|\gtrsim(\log i)^{-12}$ and use Markov's inequality with arbitrarily large fixed $p$ to obtain the claim.

## Simultaneous estimates

Mark a site if the adjoint estimate or a neighbouring comparison fails the preceding thresholds. With true end links this event is gauge invariant and uses only a box of radius $O(N_i+(\log i)^2)$ around the site.

The preceding local probability estimate holds also on a compatible periodic cube of side $2b a_i$ with $b$ comparable to $i^{1/32}$. The local equation fits since $R_i=i^{1/64}=o(b)$. For the weak patch bound there use the still smaller cells of side comparable to $(\log i)^2$ in retained units, taking the two counts on the compatible grids. Shortening to twice the smaller side costs $e^{O(1+\log i)}$ also on this intermediate cube by the common further stop and small-ball bounds. On a fully passing intermediate cube the mandatory coefficient is one; all terms reaching round the period in the local equation have exponential tails. The strength and leading kernel use the common cover parameters. Thus the estimates of the local equation and the preceding probability calculation hold with the same exponents.

Take $k$ specified sites separated by at least $C b$ in grid units. Localise each computation into a microscopic cell of side $b a_i$ with the original phase, using [the simultaneous sparsity proof](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube). A fixed finite choice of offsets puts a fixed fraction of the sites in central parts of distinct cells of one grid. Each cell uses its own conditional probability of the local event given the microscopic input, with independent completion. The reflected sixteenth root on twice the cell is $O_B(i^{-B})$ for every fixed $B$, by keeping just one factor, applying the short-cube probability estimate and paying the local comparison error $C e^{-cb}$. The mixed chessboard estimate and the polynomial pressure cost thus give arbitrarily high inverse powers per cell. For a specified subfamily of $k'$ disjoint cells the chance of mismatches in all of them is at most $(C e^{-c b})^{k'}$: assign first mismatch steps and positions as in the same sparsity proof. Interior individual draws there use disjoint seeds at a common step. The polynomial cost of summing over all required links is absorbed by decreasing $c$. Split between local events and mismatches and use Cauchy–Schwarz. The fixed losses from offsets, roots and Cauchy–Schwarz can be paid by increasing the initial moment. Consequently for every $B$ and all late cutoffs,
$$
       \mathbb P(\text{all } k\text{ specified sites marked})
                              \le C i^{-Bk}.                       \tag{2}
$$
For the coupled end copies the error costs $C N_i e^{-c(\log i)^2}$ per specified site. For separated sites the candidate local completion patches are disjoint. Choose one affected end link per site and use the product of the first-mismatch bounds, with all target choices summed. This gives (2) with the copies as well. The one bounded change of density for selection is made after bounding the full event.

## Agreement on connected sets

Mark the union of the two copies' bad sites. The estimate (2) persists for any fixed desired power by assigning each site to one copy and using Cauchy–Schwarz on the two marginal probabilities before summing assignments. At every good site $x$,
$$
       B_x=U_x^1(U_x^2)^{-1},\qquad
       \operatorname{dist}(B_x,Z(G))\le C\delta_i ,
$$
since both adjoint matrices are close to the same estimator and the adjoint embeds the compact quotient smoothly. For neighbouring good sites the two end comparisons give
$$
       \|B_x-\widehat A_{xy}^- B_y(\widehat A_{xy}^-)^{-1}\|
                    \le C\delta_i .
$$
The nearest central element is therefore constant on each connected good set by the fixed separation of distinct elements of the centre.

Divide each parameter square into square blocks of side comparable to $b$, merging boundary remainders. Mark a block if it contains a marked site. For any $k$ distinct specified blocks select a fixed fraction separated by at least $C b$ and allow $O(b^2)$ choices of a witnessing site per selected block. Equation (2) bounds the simultaneous probability by $C i^{-Bk}$ for any fixed $B$ at late cutoffs, increasing the initial exponent.

Two prescribed blocks are connected by good blocks with probability tending to one uniformly in their positions. Indeed in a rectangular square grid, if two good blocks are separated, following the boundary of the first good component gives a separating chain of bad blocks allowing diagonal adjacency, either closed or reaching the boundary. With $k$ distinct bad blocks, it passes within $Ck$ of one endpoint: a loop surrounds it, a path ending on the same or adjacent sides cuts off a piece of diameter $O(k)$, or the path reaches opposite sides and already has length comparable to the side of the chart. Count connected sets starting there by a doubled spanning walk. The sum of $C(1+k)^2 8^{2k} i^{-Bk}$ tends to zero. Add the probability either endpoint is bad. This does not require an entire prescribed path to be good.

Fix a reference site in each chart. Its centre label agrees with that of all but a fraction tending to zero in mean by the two-block result. In each overlap on a fixed spanning tree of charts choose a pair of columns through points within $O(a_i)$ of the same interior point of the overlap. Join the inner ends and the outer ends by lattice paths of length $O((\log i)^2)$ following the two offset spheres to accuracy $O(a_i)$. These remain in the side completion margins. Include their coupled copies in $T_*$. The resulting loop has a filling of size $O((\log i)^4)$, so the weak patch and copy estimates make its discrepancy $o(1)$ with probability tending to one. The central elements then agree on the chosen overlaps with probability tending to one. There are finitely many joins. This proves (1).

## Consequence for distant packets

The conditional joint law of $f,U$ given $T_*$ is invariant under multiplying every column by the same $z\in Z(G)$ with $f$ unchanged. Take a microscopic site change equal to $z$ throughout the inner side and one throughout the exterior, extending it through the gap. It fixes $S,L_0$ and all copied side transports. Use the joint equivariance of the coupling and gauge invariance of $f$.

Let $D(T_*,U)$ be uniformly bounded and uniformly Lipschitz in the root mean square chord distance on the whole array, with arbitrary dependence on $T_*$. Then
$$
                  \mathbb E[(f-P_Sf)D(T_*,U)]\longrightarrow0 .    \tag{3}
$$
Indeed average the reading over the common central multiplication, preserving the pairing. By (1) its mean conditional variance given $T_*$ tends to zero by the independent-pair identity. The prediction $P_{T_*}f-P_Sf$ tends to zero by the side lift estimate. Conditional Cauchy–Schwarz finishes the proof. A common modulus of continuity at zero after centre averaging suffices as well. For a fixed physical column first use a bounded restart and then its reflected approximation in the prescribed order.

There is a useful version for individual crossings. Choose $z$ by the reference in one fixed chart, with a fixed default on a bad reference. The path count and the finite joins in fact give
$$
      \sup_x\mathbb E\|U_x^1-z U_x^2\|^2\le C i^{-1/256}.
$$
Here one may take the probability exponent in (2) arbitrarily large and the good tolerance is $i^{-1/512}$. Thus (3) holds for a uniformly bounded table with separate Lipschitz bounds $l_x$ in the column variables whenever $\sum_x l_x=o(i^{1/512})$. Telescope one coordinate at a time in the comparison of the two copies after centre averaging. The bound allows fixed finite words of arbitrary specified columns and side-dependent bounded matrix factors, even for separated crossings. For bounded packets the prediction error from the extra side copies is independent of the choice of those factors.

The physical *source* $f$ may be obtained by reflected restart approximation. This does not allow an uncontrolled scalar division on the *other* side of (3). The [IV bound on a restart factor](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546) allows $C_b\exp(C_X/a_i)$. Multiplying the above continuity estimate by that upper bound gives no vanishing estimate. In particular (1) excludes an order-one collective rotation but does not control an arbitrary cutoff-dependent decision on the array, the sum of unscaled errors over the sphere or an extensive action sensitive to increasingly small variations of the columns.
