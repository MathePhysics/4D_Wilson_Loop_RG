# Spatial reconstruction of reached links up to site frames

Use the unselected microscopic Wilson law and the actual straight IV history. We give a separate computation using only the spatial zero row of the microscopic field. This computation estimates the spatial row of any sufficiently fine reached field $V_i$ in the **same joint probability**, modulo site frames. The errors do not accumulate with the number of finer grids.

Use $a_i$ for the reached spacing, $X_i$ the strength as in [the local sum bounds](../04-Wilson-RG/YM4_RG_Local_Sums.md), and $i$ the index in a fixed mesh-power convention. Fix a small $\delta>0$ below the thresholds in that calculation and below the finite power restrictions in the proof below. Put $B_i=i^\delta$. For every fixed even $p\ge8$ there is a reconstruction $W_i$ with independent auxiliary seeds and comparison gauges $h_i$ such that
$$
    \sup_e\left(\mathbb E_\mu
       \|h_i(e_-)W_i(e)h_i(e_+)^{-1}-V_i(e)\|^p\right)^{1/p}
                               \le C_p\, B_i^{1/10}/\sqrt{X_i} .    \tag{1}
$$
The supremum is over spatial links at time zero at a given cutoff, and the bound holds uniformly for all finer starting cutoffs. Fixed positive bounded selection can be charged once afterwards. The input support of a reconstructed link lies in a spatial neighbourhood of radius $C a_i$ on the microscopic row. $W_i$ uses no true bulk data or other times. The comparison gauges can and do use the history. In particular (1) estimates Wilson readings of the reconstructed links where the gauge factors cancel. It does not provide the accompanying frame as an additional observed variable.

## A spatial step

Go from a finer index $j$ to a coarser $i$ with ratio $b=a_i/a_j$ comparable with $B_j$, or smaller in the terminal step. The block sizes are odd. The reconstruction step uses cubic centred **spatial** blocks of side $b$. Given $W_j$ choose, in each such block, site matrices $g_x$ minimising
$$
               \sum_{xy\ {\rm internal}}
                         \|g_x W_j(xy)g_y^{-1}-1\|^2 .
$$
Take any fixed measurable minimiser, for example by successive minimisation of real coordinates on the compact minimiser set. For each positive coarse edge take the mean of $g_x W_j(xy)g_y^{-1}$ over all $b^2$ links crossing its common face. Project the mean to $G$ in a fixed tubular neighbourhood. Else use the value at the central crossing. This defines $W_i$. Inversion defines the reversed edge. Only the three-dimensional row is used. Initially take the microscopic row in independent uniform site gauges $u_x$ and $h_K(x)=u_x^{-1}$. Thus under a gauge change of the true input the same reconstructed fields can be kept by transforming these uniform gauges on the right.

For the comparison, write $A_x=h_j(x)g_x^{-1}$. From each final centre $y$ to each fine site $x$ in its spatial block use the nested spatial path: descend through the intermediate reached grids, each time going from a block centre to the next centre or site by a fixed coordinate order **in the actual finer field of that step**. Denote its product by $\Gamma(y,x)$. Thus $\Gamma$ transforms at $y$ and $x$, using the nesting of the site transformations on the true grids. Take $h_i(y)$ to be the projection of the mean of $\Gamma(y,x)A_x$ over that block, using the central value $A_y$ if the tube fails. This choice is equivariant under site changes on all true grids with the associated transformation of the initial uniforms. The aligned error at a coarse link in left coordinates therefore transforms by the adjoint at the coarse starting site. Its determination from all finer grids and the auxiliary seeds uses a bounded neighbourhood in units of its own spacing, by the geometric ratios. This last statement does not require computing the IV drifts from local inputs: it uses the intermediate fields in the given history.

Write $E_e=\|W'_j(e)-V_j(e)\|$ and $e_e=\Pi(W'_j(e)V_j(e)^{-1})$, with $W'_j=h_j W_j h_j^{-1}$ in site notation and $\Pi$ the orthogonal Lie projection. The real trace chord and the group and algebra norms are equivalent up to fixed constants in the charts used below. In particular $|e_e|\le C E_e$ and $W'_j(e)V_j(e)^{-1}=1+e_e+O(E_e^2)$ globally, using compactness outside the chart.

We detail the deterministic estimate that handles poor input links. Work around two neighbouring blocks, in any common site frames putting the true finer links and intermediate reached links in the region within $\lambda$ of identity, with $b^C\lambda$ sufficiently small for the fixed powers below. Denote $a=\log V_j$ in these frames, and let $\bar c_y$ be the arithmetic mean of the sums of the corresponding actual unscaled log links on the nested paths $\Gamma(y,x)$. Write $T_b^3$ for the spatial translated-segment mean in angle units,
$$
                  (T_b^3 a)_\mu(y)=b^{-3}\sum_{k\in I_b^3}
                                    \sum_{r=0}^{b-1} a_\mu(y+k+r\hat\mu).
$$
Use $D^0$ for initial minus terminal on sites. At the specified output edge, as a matrix,
$$
       W'_i=1+T_b^3(a+e)+D^0\bar c+
          O\left(C b^{-1}\sum_{\rm pair} E_e^2+C b^C\lambda^2\right).
                                                                    \tag{2}
$$
The first sum includes the two blocks and their common face. Its prefactor is decisive. No simultaneous pointwise smallness of the $E_e$ is assumed.

### Proof of the error in (2)

In the common frames put $G_x=h_i(y)g_x h_j(x)^{-1}$ on each block, using the frames also at $y$ as needed. Let $D_*=\sum E_e^2+C b^C\lambda^2$ on the pair, with exponents allowed to increase only on the term in $\lambda^2$. Minimality with comparison assignment the identity in the current finer frames gives
$$
               \sum_{\rm internal}\|G_x-G_{x'}\|^2\le C D_*.
$$
The block means of the matrices $G_x$ have squared deviations summed over sites at most $C b^2 D_*$ by Poincaré. In fact
$$
        \sum_{\rm block}|G_x-1|^2\le C b^2 D_*,
        \qquad \sum_{\rm face}|G_x-1|^2\le C b D_* .                \tag{3}
$$
For the first, if $D_*\ge c b$ use boundedness. Otherwise $G$ is within mean squared distance $C D_*/b$ of a fixed group matrix by the mean estimate. In the definition of the new alignment the mean of $\Gamma(y,x)G_x^{-1}$ projects to identity when the tube holds. Each $\Gamma$ differs from one by $C b^C\lambda$. Hence for sufficiently small $c$ the tube holds and the fixed group matrix is within $C\sqrt{D_*/b}$ of identity by the Lipschitz bound for projection. The face estimate follows by averaging along normal lines and summing the squared differences, with constants $C/b$ on the volume sum and $C b$ on the difference sum.

Set $z_x=\Pi(G_x)$. The mean of $z_x$ on a block is $\bar c_y+O(C D_*/b)$. Indeed $\Pi$ of the mean of $\Gamma G_x^{-1}$ vanishes by stationarity of the projection to identity. Expand the bounded-length products in each $\Gamma$ through the $O(\log b)$ steps and bound the errors by $C b^C\lambda^2$ plus the mean of $|G_x-1|^2$. If $D_*\ge c b$ the estimate follows by boundedness. Projected link values in these site frames satisfy
$$
     \Pi(G_x W'_j(xx')G_{x'}^{-1})
                     =a_{xx'}+e_{xx'}+z_x-z_{x'}+r_{xx'},\qquad
                    \sum_{\rm pair}|r_{xx'}|\le C b D_* .
$$
To see the latter bound write $G_x G_{x'}^{-1}=1+(G_x-G_{x'})G_{x'}^{-1}$. The error in linearising this term is at most $C|G_x-G_{x'}||G_{x'}-1|$. For the remaining term use $C(E_e+\lambda)(|G_x-1|+|G_{x'}-1|)+C(E_e^2+\lambda^2)$. Use Cauchy–Schwarz with (3) on the internal links. On the crossing use the face bound also for the differences of the two $G$ matrices.

Stationarity of the internal minimum under a site change makes the divergence of the projected internal link values zero, since the squared chord action is linear in the real trace. Thus for each internal cut perpendicular to the chosen normal, the sum of its projected outgoing links is zero by summing over the portion of the block before that cut. The difference of successive plane means of $z$ is therefore the plane mean of $a+e+r$ across the cut. In the projected mean on the crossing, express the two adjacent plane means of $z$ by their respective block means and these differences. The resulting coefficients on parallel links are exactly the triangular weights of $T_b^3$: each internal leaving plane counts once for each starting offset whose segment crosses it, divided by $b$, times the transverse mean. The crossing plane counts at weight one times the transverse mean. Thus each coefficient has size at most $b^{-2}$ and the cost from $r$ is at most $C D_*/b$.

Finally projecting the crossing mean to the group gives the expansion about one with linear term its Lie projection and error bounded by $C$ times the mean squared distances of the individual crossing values from identity. This costs $C D_*/b$ by (3), also when the projection fails by increasing the constant. This proves (2).


## Estimate along the actual scale sequence

In any specified pair of these blocks the required common frames exist with $\lambda\le C B_j^C P_j/\sqrt{X_j}$ except with probability $O_q(j^{-q})$ for every fixed $q$, where $P_j$ is a logarithmic power. Use a coordinate tree on the finer input, restricting its frames to the nested sites. The plaquettes and chord displacements at all intermediate steps have the shrinking threshold bound $P_j/\sqrt{X_j}$. The strength ratios are $1+O((1+\log j)/X_j)$ by the actual bounded increments. Each output link differs from the central incoming segment by at most $C P_j/\sqrt{X_j}$ in this region, by the bounded path fillings and drift comparison in [the curvature estimate](../04-Wilson-RG/YM4_RG_Curvature.md). Use polynomial margins for the drift and sum the discrepancies through the fixed ratios. This proves the claim. For (2) on this event all polynomial losses on $\lambda^2$ fit in $o(X_j^{-1/2})$ by choosing $\delta$ sufficiently small, since $X_j\ge c j^{1/4}$.

For clarity, enumerate the actual steps in this jump by $l=1,\ldots,n$ in coarsening order, with step ratios $r_l$, $s_l=r_1\cdots r_l$, $s_n=b$. Write $a_l$ for the unscaled spatial log links on the successive fields in the common frames, $a_0=a$. Let $c_l(a_{l-1})$ be the mean over the starting spatial connector sums in the step of ratio $r_l$ and put
$$
        \delta_l=T_{r_l}^3 a_{l-1}+D^0 c_l(a_{l-1})-a_l .
$$
There is a local covariant Lie reading $\Delta_l$ in the actual history with
$$
                  \delta_l=\Delta_l+O(C\lambda^2),
             \qquad \|\Delta_l\|_p\le C_p P_j/\sqrt{X_j}.          \tag{4}
$$
Take the Lie projection of the arithmetic mean of the translated spatial products with the same starting and ending connectors, multiplied by the inverse of the actual output. The lattice stencil is fixed. The first assertion follows by expansion and the second by comparison with the central segment and the true chord and plaquette bounds. These estimates include the initial combined step. Neither the full projection nor its drift is replaced in the probability.

In these frames
$$
       T_b^3 a+D^0\bar c-a_n
                          =\sum_{l=1}^n T^3_{b/s_l}\delta_l .       \tag{5}
$$
Indeed spatial translated averages compose by nested centred blocks and carry site gradients to gradients of spatial block means. The mean in $\bar c$ of the connector sums at step $l$ is exactly the mean of $c_l$ over the subsequent intermediate centres in the final block. Telescoping proves (5). This identity explains the use of the true intermediate fields in the **comparison** frames, although they are unavailable to the reconstruction.

In applying [the local sum bound](../04-Wilson-RG/YM4_RG_Local_Sums.md) to (4), transport at each step by paths of its own output grid to the common starting site of the final edge. The transports in the chosen common frames differ from identity by $C B_j^C\lambda$ at most. The resulting sum errors cost $C B_j^C\lambda^2$ on the good event by (4) and bounded path comparison in those frames. The same convention applies to $e$ at the initial grid, with these terms already in a coordinate-tree frame. A fixed root conjugation has no effect on a norm. For every ratio $d$ the row weights of $T_d^3$ have first norm $d$, largest value $\le d^{-2}$ and second norm at most $d^{-1/2}$. In (1) of the local sum bound use $B$ comparable with $B_j$, irrespective of the individual $d$. Thus the $p$-norm of (5) at a single link is bounded by
$$
        C_p P_j B_j^{3/40}X_j^{-1/2}
                   \sum_{l=1}^n (b/s_l)^{-1/2}
              + C_p B_j^C P_j^C X_j^{-1}=o(B_j^{1/10}X_j^{-1/2}).
                                                                    \tag{6}
$$
In using the path error in that bound one may use the sharper actual factor $X_j^{-1/2}$ from the same proof. The geometric sum is bounded. The number of all possible exceptional link positions used for this estimate is polynomial in $j$.

Put $t_j=\sup_e\|E_e\|_p$. For $b$ comparable to $B_j$, the term $T_b^3 e$ in (2) has $p$-norm at most
$$
                 (C_p B_j^{3/40}b^{-1/2}
                    +C_p B_j^C i^{-1/8}P_j)t_j+O_q(j^{-q})
                            =o(1)t_j+O_q(j^{-q}).                 \tag{7}
$$
Here $\delta$ is fixed small enough once; all powers in the path errors are independent of the moment order.

There is a separate estimate for the nonlinear error in (2), since a single anomalous link may occur anywhere in the pair. Suppose inductively $t_j\le C_p B_j^{1/10} X_j^{-1/2}$. A specified $E_e>b^{-3}$ has probability at most $C_p' j^{-p/10}$ by Markov, for small $\delta$. Except on a set of probability at most $O(j^{-p})$, there are at most $C B_j^{3/20}$ such edges in the pair. Indeed otherwise choose twelve of them separated by $B_j^{1/20}$, using the spatial packing count with a sufficiently large constant. Use (2) of the local sum bound with these twelve, paying at most $C B_j^{36}$ for their locations and choosing the exceptional power there first. This gives the assertion. On the good event, edges below threshold contribute in $p$-norm to $b^{-1}\sum E_e^2$ at most $C b^{-1}t_j$ by $E_e^2\le b^{-3}E_e$. For the others use boundedness of $E_e$, and the inequality for a sum of at most $k$ terms in terms of their $p$-th powers, obtaining at most
$$
               C b^{-1} (C B_j^{3/20})^{1-1/p} b^{3/p}t_j
                                                     = o(1)t_j .
$$
For the exceptional event one can bound the whole output error by its group diameter, paying $O(j^{-1})$ in $p$-norm. In this way (2) is needed only on the common good event. The indicator can be removed on all linear terms on the upper-bound side after taking their norms.

Combine (2) and (5)–(7), subtracting $V_i=1+a_n+O(\lambda^2)$. It follows for a full jump that
$$
      t_i\le o(1)t_j+o(B_j^{1/10}/\sqrt{X_j}).
$$
All constants and thresholds are uniform for $j$ above a fixed value, and $B_j/B_i$ and $X_j/X_i$ tend to one uniformly for the jumps. Choose the list of jumps by starting at the target $i$ and moving towards the microscopic end by reached ratios comparable with $B_i$ at each current index. The last move in this ordering may be shorter. In the computation back down this shorter jump is first, starts with $E_e=0$, and uses just (6) and the small chart errors. This proves (1) by induction with a fixed bound, for every fixed $p\ge8$ even. The rule for the computation does not depend on $p$. The support assertion follows by summing a fixed multiple of the output spacings along the jumps. If an intermediate choice of $W_j$ is used in an induction, its construction is the suffix towards the microscopic end of this same deterministic choice of indices.

## Spatial smeared currents

In particular one can change the location of a measurement in the operator estimates for the aperture. Let $D=\lfloor i^\rho\rfloor$ with $\rho$ a sufficiently small fixed positive power and let $m_*=D^{1/3}$ for the inner radius of the logarithmic cutoff at the **reached** grid. The normalised row currents $J^B_\alpha=d_x^*((1-\chi_0)\widetilde B_\alpha)$ of [the packet estimate](../04-Wilson-RG/YM4_Packet_Suppression.md#the-response-away-from-the-observed-band) have
$$
                \sum_\alpha\|J^B_\alpha\|^2
                     \le C \left(D^{-1}+m_*^{-1}\right).          \tag{8}
$$
Indeed (7) there bounds the full spatial derivative sum by $C/D$. In each dyadic tube of width $l$ the squared primitive sum is at most $C l$, and a derivative of the cutoff has size at most $C/l$. Sum from $m_*$ upwards. One may use a smooth nearest-integer version of the cutoff.

Fix such a spatial box of polynomial side $D^{10}$ and a single bank. Compare the current readings there using either $V_i$ or $W_i$ at time zero, **each in its own spatial tree frames** from corresponding roots, with the unobserved comparison rotation at the root applied for the norm comparison. Use the portions of the primitive in this bank and their codifferentials. The endpoints may be joined inside the bank in polynomial path length. Then for $\delta$ sufficiently small compared with $\rho$ the sum of the expected squared differences of these readings tends to zero, uniformly in the finer cutoff.

To verify, make a common coordinate-tree gauge of $V_i$ in a fixed enlargement, using full links if convenient. The small plaquette bound gives link sizes $O(D^C P_i/\sqrt{X_i})$ there. The aligned $W_i$ has the same type of bound on the polynomial box except for a superpolynomially small event by (1) with high moments, increasing $P_i$ to $i^{c_0}$ for a sufficiently small fixed $c_0>0$ larger than $\delta/10$. All Taylor errors in the scaled linear readings, and the changes of the root transports inside each of the two gauge choices, cost at most $D^C i^{2c_0}/\sqrt{X_i}$ in total norm. Indeed each plaquette is a product of four small links and changing its return path conjugates its small log by a product of a polynomial number of those links. The linear difference in the common frames is the pairing of $J^B_\alpha$ with the transported $\sqrt{X_i} e_e$ of the comparison, up to the same errors. Use (1) of [the local sum bound](../04-Wilson-RG/YM4_RG_Local_Sums.md) now with box side $O(D^{10})$, taking $\rho$ sufficiently small first. This costs at most
$$
         C (D^{10})^{3/40} B_i^{1/10}
                       \left(\sum_\alpha\|J^B_\alpha\|^2\right)^{1/2}
                          +O(i^{-c})
$$
with the displayed colouring. To obtain the decreasing bound, use the smaller separation and boxes specified next.


In fact the proof of (1) of the local sum bound works for sites in any box of side $D^{10}$ with separation $D^{1/20}$ in each colour and local conditional boxes of side $D^{1/1000}$. All site and path counts remain polynomial in $D$, and the proof of (3) there uses only the ratio of the local side to the separation and the three-dimensional packing. Its rotation argument absorbs fixed polynomial counts by reducing $\rho$. Thus the first factor in the displayed bound can be taken to be $D^{3/40}$; the term from path differences is $D^C i^{-1/8} P_i B_i^{1/10}$ or smaller. With (8) and $\delta$ sufficiently small compared with $\rho$, this tends to zero by a fixed power of $i$. In particular there is no dependence on how many earlier scales the errors have traversed. All of these norm assertions in common frames are comparisons. The measured single-bank data suffice to form their own internally transported readings, without observing the comparison gauges.
