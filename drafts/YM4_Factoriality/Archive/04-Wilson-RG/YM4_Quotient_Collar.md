# Transporting quotient observations through the Wilson blocking steps

Use the original selected periodic law $\nu$ and the notation of [the centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md). The limits are cutoff, period, selector separation and selector approximation in the order of [the positive preparation](YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state). Use the hypotheses of the [reverse sampling estimates (10)–(11)](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) and the [local forward comparison](../../Working/YM4_History_RG.md#first-on-the-fixed-comparison-cube). In particular those estimates are needed only on a fixed periodic cube at a time.

Fix the prescribed sphere $\Sigma=\{t=0,|x|=R\}$ in the interior of the coordinate chart. Let $a_j=uL^{-j}$ be the reached meshes. Take **any** sequence of reached indices $r=r(K)$ with $r\to\infty$, $K-r\to\infty$ in the cutoff limit and at least one noise step above $a_r$. Use
$$
                    w_r=a_r(1+r)^{65}.
$$
The spare powers absorb fixed constants and changes between lattice distances. In particular $w_r$ tends to zero before the period limit. No choice of $r$ depending on the approximation rate of a physical vector will be made.

There is a common randomised observation of the quotient configuration $Q=\pi U$ with independent auxiliary randomness $\xi$. It has three finite lists of labels $J_-,J_0,J_+$. Given $\xi$, the first and last use only quotient links in $|t|\le 2w_r$ with $|x|\le R-3w_r$ and $|x|\ge R+3w_r$, respectively. The last region may extend to the spatial period. The middle list uses only quotient links within $\max(|t|,\big||x|-R\big|)\le8w_r$. Its number of possible values satisfies
$$
                       \log|\mathcal J_0|
                      \le C_R a_r^{-2}(1+r)^{132}.                \tag{1}
$$
These statements are for all sufficiently fine cutoffs at each fixed sufficiently large period. The labels need only be functions in a random gauge frame. The averaged readings below are gauge invariant.

For every bounded positive-clearance compact gauge-invariant upper history $F$, let $f_K=\mathbb E_\nu[F\mid X_0]$. There are tables $D_K$, of modulus at most $\|F\|_\infty$, such that
$$
          \lim_{\rm ord}\mathbb E_{\nu,\xi}
             |f_K-D_K(J_-,J_0,J_+)|^2=0 .                         \tag{2}
$$
Hence every physical vector, in particular $p\Omega$, is in the second-norm closure of these observations, using bounded restart approximations. This keeps the entire spatial period and permits joint dependence of the table. The issue in deleting the middle list is the dependence of that table on the middle **at fixed side data**.

## Simultaneous sampling of plaquette lift labels

Choose a measurable section for individual quotient links. Write $U_e=z_e V_e$ for the section lifts $V_e$, and $m_P=(dz)_P$ for the central plaquette labels. They determine the lifts up to a flat central one-cochain. On a contractible patch two compatible solutions differ just by a central site gauge. The section is a coordinate convention.

We first prove a local sampling statement for **all** the $m_P$ needed within a time neighbourhood $|t|\le 3w_r$ of the row. With the full quotient data retained, the joint law of the sampled labels and $Q$ differs from the actual joint law by $o(1)$ in total variation. The label at each plaquette uses randomness and quotient data within a fixed number of microscopic steps of that plaquette. One may specify any fixed polynomial power for the error at the cutoff stage by enlarging this number. The constants need not be uniform in the period or the selector bounds.

To see it, fix a plaquette $P$ and any deterministic set $E$ of earlier plaquettes in the neighbourhood, omitting $P$. Use an inner cube $B_1$ about $P$ and a larger cube $B_2$, both of fixed radii in lattice units. Take the radius of $B_1$ greater than the reach of a selected filling in [the exchange (2)](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff), and give it that same margin inside $B_2$. Couple two copies of the actual selected law independently conditional on
$$
                   Q|_{B_2},\qquad (m_{P'})_{P'\in E\cap B_1},
$$
where $m_{P'}$ here denotes the label at $P'$ in the common section. Apply the exchange only to the component of the relative two-cochain containing $P$, doing nothing if it is zero. The combined event of large relative components is estimated by the **unconditional** sparsity of the two marginals, which is unchanged by the coupling. Use the small component event defined on the relative support inside $B_2$. The selected component is internal and its filling lies in $B_1$. At any pinned plaquette the relative difference vanishes, so the transformation preserves all pins, including pins on the filling. The change preserves the conditional pair weight by the same permutation argument as in (2). In the first sample it leaves the entire $Q$ and all earlier labels fixed, interchanging just the desired outcome with its counterpart, possibly also interchanging other, unobserved, outcomes. Thus
$$
 \mathbb E_\nu\big\|
    \mathcal L(m_P\mid Q,m_E)
       -\mathcal L(m_P\mid Q|_{B_2},m_{E\cap B_1})\big\|_{\rm TV}
                              \le C h_K^{\,q}                    \tag{3}
$$
for any preassigned $q$, after the choice of fixed radii and threshold counts. Use the sign table of the conditional differences. All boxes used here stay away from the selectors. This is an averaged statement and needs no estimate at exceptional fixed boundary values.

One can compute the latter conditional law by using the free sum (7) of the centre exchange on a larger box. For this version start (3) with the local quotient on that larger box, leaving the earlier labels in $B_1$ fixed. The proof is identical. Apply (8) there to the **joint** outcomes at $P$ and the earlier plaquettes in $B_1$. These are functions of the actual plaquette holonomies and the given quotient data. The central labels may depend on the section, but are unchanged by a central site gauge and so are exchanged exactly, as required in that proof. An error $\epsilon$ in the joint law changes the conditional kernels integrated against the true conditioning marginal by at most $2\epsilon$, by adding and subtracting the same kernel against the other marginal. Define the kernel arbitrarily on impossible data.

Colour the plaquettes so that two of one colour lie beyond each other's larger boxes. A fixed finite number of colours suffices by bounded degree. In colour order draw all plaquettes of one colour with independent uniforms, using the local conditional kernels with the earlier labels in the small boxes. Refine the order arbitrarily within a colour. Replacing the last kernel first in the chain rule costs only the sum of (3) over the sites, since each estimate is then used against the true preceding data. Choose $q>4$ plus any requested spare power. The number of sites is at most $C_S h_K^{-4}$. Propagation through the fixed number of colours gives the asserted bounded dependence range. This step would fail if the exchange changed already revealed plaquettes.

## A common coarse observation of the whole row

Work first with the full fine field $U$ and its actual forward draw $V_r$ on the whole periodic cube. For a bounded row input $f_K$ use the reverse sample of the row given $V_r$ from [the reverse construction](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables), and denote the mean of $f_K$ on this sample by $d_r(V_r)$. This function uses coarse links within time distance $C a_r(1+r)^{60}$ of zero, by composition of the conditional sampling neighbourhoods. For large $r$ this is inside $w_r/10$. We claim
$$
              \lim_{\rm ord}\mathbb E|d_r(V_r)-f_K(U)|^2=0       \tag{4}
$$
for the inputs of (2). In (4) the original forward law has the selected fine input.

Indeed fix a compatible $t>0$ small compared with the clearance and the selector distances. In the sampled reverse law the zero row and all the data of the translated row and the selectors use disjoint independent draws given $V_r$ once $r$ is large. Apply the total variation comparison (10) on the original cube before selection to the squared difference of the two row readings multiplied by the selector density. Conditional Jensen on the zero row bounds the squared difference of $d_r(V_r)$ from the translated reading by this same average. Return to the actual joint law using (10). The cost is $O_{S,\mathrm{selectors}}(\|F\|_\infty^2 e^{-c_S r^{3/2}})$ at the cutoff stage. This uses the fixed bounds of the selectors only at that stage. The triangle inequality now bounds the upper limit of the norm in (4) by twice the limiting norm of $f_K-\tau_t f_K$. Send $t$ to zero **after** the ordered limits, using [the actual periodic identity (27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell) on the positive-clearance column. This proves (4) without a joint continuity estimate at the mesh.

Quantise each retained coarse link at diameter at most $\exp(-r^2)$, using a partition invariant as a family under central left multiplication, with the centre acting freely on the cells. One construction uses a finite small-diameter partition on the compact quotient and the distinct lifts in local sheets. The log count per link is $O(1+r^2)$. Conditional on the pre-noise centres the last link densities are independent, with log Lipschitz bound $C(1+r)$ each by the chord formula. Redraw within the cells from restricted Haar measure and average $d_r$ over this redraw. The total variation cost in the joint law with $U$ is $O_S(a_r^{-4}(1+r)e^{-r^2})$ by the relative density bound within each cell. Jensen proves (4) for this new bounded table as well.

### Simultaneous local forward calculations

Use the [shared-proposal construction](../../Working/YM4_History_RG.md#an-overlapping-cover-without-a-spatial-separation-hypothesis) with a separate local completion for each retained output link. With one common collection of seeds, the resulting outputs agree simultaneously with the true forward outputs except on an event of probability $o(1)$ at fixed period. Indeed each failure probability has bound $C e^{-c r^{3/2}}$, and the number of output links is at most $C_S a_r^{-4}$. The required input radii are $O(a_r(1+r)^{62})$, less than $w_r/10$ for sufficiently large $r$.

For use with the quotient we specify the seed convention. Make the computations pathwise equivariant under **central site gauges**. In each link rejection sampler use Haar proposals multiplied on the left by a reference transport between the two endpoint sites in the input of that step. Take the reference along the straight short path. The proposals are still independent Haar conditional on the preceding inputs. For two calculations with identical local inputs the reference agrees, so the shared-proposal discrepancy bound used above is unchanged. Under a central site gauge both the proposals and the drift centre acquire the same end multiplier, so the same uniform numbers lead to the same acceptance index. The discrete choices in [the actual block rule](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1734) use fixed index orders and invariant comparisons, and the drift is gauge covariant. For the local completion, first put the central component of the fine links on a tree of the input box to the identity by a central site gauge, using the section coordinates. Complete outside in that frame, calculate the link and transform its two endpoints back. The unknown constant at the root cancels. For comparison with the full computation extend the local central gauge to the lattice arbitrarily. Pathwise equivariance of the full computation and the agreement estimate in the box give the same discrepancy bound for this prescription.

The resulting **local** map sends a flat central change of the fine input to multiplication of each output by the transport of that change along the coarse link, exactly at fixed seeds. Indeed the change is a central site gauge in each input box. These transported multipliers form a flat coarse cochain. Conversely every flat central cochain on the retained coarse band arises in this way. Extend its three periods to the whole fine torus using the three spatial seams, and assign the remaining coarse site gauge arbitrarily at fine sites off the coarse grid. This uses that the retained band is a complete spatial period times an interval, taking full layers with a spare layer on either side.

The selected input law and $f_K$ are invariant under these spatial twists for sufficiently late period and selector stages by the argument preceding (4) of the centre exchange. Average the quantised table over the finite group of flat central multiplications on the retained coarse band. Jensen and the exact equivariance of the local computations preserve (4). Importantly this average is taken **after** replacing the forward outputs by the simultaneous local computations. No covariance of an arbitrary nonlocal reverse sampler is assumed.

### What is read from the quotient

The flat-invariant table on the retained coarse band factors through two finite lists. Keep the orbit of the quantised cell on each edge. Using a representative of each cell orbit, write the actual cell as its translate by a central label. Keep the coboundary of those labels on every coarse plaquette in the band. Equal lists imply that the residual label difference is flat, which proves the factorisation, including its periods. Each list entry can now be computed using only $Q$ and the sampled fine plaquette labels in a contractible neighbourhood. Indeed choose any lift with the specified fine plaquettes on a box covering the one or four local computations. Two solutions differ by a central site gauge, which changes neither the coarse orbit nor the coarse plaquette label. Use fixed default values on inconsistent data. The sampling error from (3) is a **joint** total variation error, so inconsistent boxes in this procedure do not require a new estimate for each observer.

To check the second norm with the new seeds, first replace $f_K$ in (4) by the bounded quotient prediction in [(1) of the centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md). Now the squared error averaged over the forward seeds is a bounded function of $Q$ and the fine plaquette labels, so (3) and the colour construction apply. Restore $f_K$ by the triangle inequality. Finally one can randomise the frame of the quotient input by independent Haar gauges at the sites before applying this rule. The averaged reconstruction is gauge invariant, and the mean squared error is unchanged by gauge invariance of the selected law and $f_K$. Use one common set of frames and seeds for the entire output. The labels in a fixed frame are auxiliary coordinates and are not asserted to be physical operators. The resulting averaged table can equivalently be defined by integrating this rule on gauge orbits.

For large $r$ each output label uses only inputs at distance less than $w_r$ from its edge or plaquette centre, including the fixed microscopic radii for the sampling of fine labels. Split the labels according to spatial radius below $R-5w_r$, between $R-5w_r$ and $R+5w_r$, and above $R+5w_r$. This gives the supports stated in (2). The number of middle labels is bounded by $C_R a_r^{-4} w_r^2$, since the space-time tube has three-dimensional spatial volume $O_R(w_r)$ and temporal length $O(w_r)$. Multiplication by the log count per label proves (1). The estimates hold before increasing the depths of the initial bounded restart approximations. The isometry therefore gives the assertion on the physical space by taking the closed span.

## Exact remaining variance

Let $\mathcal S_K$ consist of the quotient links in the two outer regions used by $J_-$ and $J_+$, together with their full time windows as in (2). Given $\mathcal S_K$, draw two independent configurations with the true conditional law. Use **identical** auxiliary seeds on them, independent of both fields. The side labels agree. With $D_K$ as in (2) one has
$$
 \mathbb E\,\operatorname{Var}(f_K\mid\mathcal S_K)
     =\tfrac12\mathbb E\left|
       D_K(J_-,J_0,J_+)-D_K(J_-,J'_0,J_+)\right|^2+o(1).        \tag{5}
$$
Indeed the two copies of $f_K$ satisfy this identity exactly with their own difference, and (2) controls replacement on each marginal. This is a squared norm identity for the actual conditional distribution. It permits dependence of the middle labels on both sides and on their seeds. It does not show that the middle labels can be discarded or that the exterior and interior quotient fields are independently distributed.

## A gradient bound before the last noise

Use one common true forward draw from the selected law, before quantisation and local completion. Denote the **whole** blocked field at index $j$ by $V_j$ and the next finer reached index by $j^+$. For any square-integrable microscopic row scalar $f$ put
$$
        m_j(V_j)=\mathbb E[f\mid V_j],\qquad
        g_j(y)=\int m_j(v)k_j(v\mid y)\,dv .
$$
Here $y=Y_j$ consists of the drift centres computed from $V_{j^+}$ and its selection variables. The product $k_j$ is the [normalised Wilson chord noise](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1972). It is essential that the derivative in the next formula is with respect to $y$ **after integrating the last noise**. No derivative of a selection variable, a mask, the microscopic scalar or the conditional density of the drift centres is taken.

There is an ordinary second-norm bound
$$
     \boxed{\displaystyle
       \sum_j\frac{\mathbb E\|\nabla g_j(Y_j)\|^2}{1+j}
                 \le C\,\mathbb E|f-\mathbb E f|^2 .}              \tag{6}
$$
Use the high reached steps and the fixed step constants of the straight history. The norm includes the sum over all links, with no factor for their number. Unlike [the weighted derivative of the posterior at the output](YM4_Fixed_Vector_RG.md#integration-by-parts-at-every-depth), this estimate on the smoothed function allows a direction selected using all the finer data without a derivative of that direction.

To prove (6), condition on $V_{j^+}$ and the choices fixing $Y_j$. The score $S_j=\nabla_y\log k_j(V_j\mid y)$ at this centre has mean zero. Its covariance has operator norm at most $C(1+j)$. Indeed the link blocks are independent. In one block the mean squared score in a unit geodesic direction equals the negative mean second derivative of the log density by twice differentiating the constant total mass. The Hessian of the squared chord is bounded on the compact group, and the strength is $O(1+j)$ by the straight strength bound. These differentiations are finite-dimensional at each cutoff. For every fixed $j$ at that cutoff the output density is bounded below by a positive number, so square-integrable $m_j$ poses no domain problem.

Subtract $m_{j^+}(V_{j^+})$ in the score pairing. Applying conditional Cauchy–Schwarz in the unit direction of the resulting vector, or separately to its real and imaginary parts, gives
$$
      \mathbb E\|\nabla g_j(Y_j)\|^2
       \le C(1+j)\,\mathbb E|m_j(V_j)-m_{j^+}(V_{j^+})|^2 .
$$
The conditional laws of the forward chain given the finer field do not depend on $f$. In particular $\mathbb E[m_{j^+}\mid V_j]=m_j$. The squared differences telescope by orthogonality, proving (6). Conditional Jensen also gives
$$
     \mathbb E|g_j(Y_j)-m_{j^+}(V_{j^+})|^2
         \le\mathbb E|m_j(V_j)-m_{j^+}(V_{j^+})|^2 .              \tag{7}
$$

Choose a random reached index $J$ in $[\log(2+K),K/2]$ independently of the fields with probabilities proportional to $(1+j)^{-1}$. Write $Z_K$ for their normalising sum, which diverges since the steps have bounded spacing. For any one fixed physical vector take $f$ to be a row representative. With the average including $J$ one has
$$
       \lim_{\rm ord}\mathbb E|g_J(Y_J)-f|^2=0,\qquad
       \mathbb E\|\nabla g_J(Y_J)\|^2
                  \le (C/Z_K)\,\mathbb E|f-\mathbb Ef|^2 .       \tag{8}
$$
In fact (4) bounds the error of the optimal full posterior $m_{j^+}$ uniformly on this range: its proof with fixed $t$ uses only the largest of the widths and the largest reverse comparison error there. Both tend to zero at fixed period. Then take the ordered limits and decrease $t$. Contraction extends approximation from the bounded restart columns to fixed physical vectors. Now use (7) and the telescoping sum. This is a simultaneous limit of reconstruction and a vanishing gradient, with no assertion of a rate on reconstruction.

For instance take any fixed number of coarse layers in both the normal spatial and the temporal directions around the sphere. There are $O_R(a_j^{-2})$ links there. Arbitrary tangent displacements $B_{j,e}$ of length at most $C_0a_j$ per such link and zero elsewhere have bounded total squared length. They may be chosen after seeing $Y_j$ and the finer history. Thus $\mathbb E|d g_J(Y_J)[B_J]|^2$ tends to zero. Covariant choices give invariant pairings since the conditional means are gauge invariant and the noise is equivariant.

For $p\in M_R\cap M_R'$, set $z=(p-c)\Omega$ and use any fixed finite family $C_l$ of sums of products from the two sides, with $\sum_l C_l^*C_l\le1$. Apply (8) to representatives of $(p-c)C_l\Omega=C_l z$, using the two commutations. The squared gradient bounds add with numerator at most $C c(1-c)$ in ordered upper limit before the common factor $1/Z_K$. This is control of the derivative with the distribution of the drift centres held fixed. It does not differentiate that distribution. Also (5) changes an entire conditional configuration, which need not be a bounded-length displacement of the type just estimated. The gradient estimate alone does not set the right side of (5) to zero.
