# The likelihood of a grid refinement given the microscopic sides

Use the selected Wilson probability and the grids of [the spacing comparison](YM4_Grid_Scales.md). Keep the actual observation $S$, or either $S^\pm$ there. All lengths in the graph below count microscopic bonds. Put $h=uL_{\rm RG}^{-K}$, $\beta=g_0(K)^{-2}\asymp K$, and use $w/h\gg K^3$. Let $D$ record the $G/Z(G)$ transports on a complete grid of spacing in $[l,3l]$ in a time window of half-width $O(K^3h)$. Consider
$$
                  A K\le l\le C K^2
$$
for sufficiently large fixed $A$. All results below allow the number of observed paths to grow as on the whole grid. They address the gain at the upper end of the intermediate range.

There are two different conclusions. First, in an exact representation of the conditional likelihood one can delete the connected terms that reach across the missing region, with a uniform relative error. Second, there is a bound for the gain by revealing microscopic data in *disjoint random components*. This distinction matters because observing the local orbits of many overlapping windows can already determine a global orbit.

## Preparing edges with partially observed runs

Write $S_0$ for the side observation in use. Count as noisy each grid edge with at least $l/4$ underlying links outside $S_0$. Let $D_b$ be all remaining transports. The links of $D_b$ within the gap are confined to the two spatial joins of width $O(lh)$, or $O(K^2h)$ for modified sides. Call a grid vertex fixed if incident to any observed microscopic link or any edge of $D_b$. The other grid vertices are free. In particular fixed vertices in this graph lie on the two sides or at their joins. No site gauge away from the grid has been fixed.

On every noisy edge choose at least $c_0 l$ private microscopic links outside the observation, no two chosen links anywhere on a common plaquette. Omit the two end steps of every edge and take a spaced subset along its path. This works by the separation and incidence of the grid lines. Denote all the other microscopic links by $H$. They contain the selectors, $S_0$, $D_b$ and every positive-clearance packet $F$ under consideration. Conditional on $H$ the chosen links are independent, by the actual six-staple Wilson density. Thus the noisy transports are independent with densities $p_e(d;H)$ against probability Haar on $G/Z(G)$. Each density reads just the rest of the path and the unchosen links of plaquettes incident to the chosen links.

## Removing the representation count

Uniformly in $H$ one has
$$
                 \sup_d |p_e(d;H)-1|\le \epsilon_l=C_1e^{-c_1 l/K}.       \tag{1}
$$
In particular the prefactor has no power of $K$. To see this retain the Casimir in the [one-link integration by parts](../03-Conditional-prediction/YM4_Path_Covariance.md#one-link-and-a-path). The matrix coefficient of one draw in a nontrivial irreducible representation $\pi$ has operator norm at most $(1+c C_2(\pi)/K)^{-1/2}$. Multiplication by the unchosen factors is unitary. Inversion takes the adjoint. For $m\ge c_0l$ choices, Haar inversion on $G$ bounds the error by
$$
        \sum_{\pi\ne1}(\dim\pi)^2(1+c C_2(\pi)/K)^{-m/2}.
$$
Since $(1+x/K)^K\ge 1+x$, the sum with $m/2$ replaced by $pK$ is bounded uniformly for any fixed $p>\dim(G)/2$ by the Laplace eigenvalue count on the fixed compact group. Equivalently the Weyl dimension bound has polynomial degree at most the number of positive roots and the Casimir grows quadratically in highest-weight length. The remaining power gives the exponential by the smallest positive Casimir. Increase $A$ as needed. Quotient pushforward preserves the bound.

## Exact integration of the free vertex frames

Put $u_e=p_e-1$ and orient each edge once. Conditional on $H$, average the product likelihood over independent Haar gauges $g$ at the free grid vertices, with identity at the fixed ones:
$$
 {\cal Z}(d;H)=\int\prod_{e=(x,y)}
           [1+u_e(g_x^{-1}d_e g_y;H)]\,dg.                         \tag{2}
$$
The product runs over noisy edges. This replacement preserves the joint law of $F,S_0,D_b,d$. Indeed the marginal of $H$ is invariant under these site changes, they preserve all the other specified readings, and changing variables on the chosen links shows equivariance of the conditional densities. One can use $G$ gauges and project them to the quotient. No independence of the original fields on the two sides is claimed. The expression is a likelihood in this averaged representation, not the original conditional density given every raw value of $H$.

Expand in edge subsets. Give edges a common adjacency when they share a vertex. Each connected component $B$ has weight
$$
 z_B(d;H)=\int\prod_{e=(x,y)\in B}u_e(g_x^{-1}d_e g_y;H)\,dg,
       \qquad |z_B|\le\epsilon_l^{|B|}.
$$
Disjoint components factor. **If a free vertex has degree one in $B$, its weight is zero** by Haar integration. Thus an interior tree makes no contribution, and a tree meeting the fixed vertices in only one vertex also makes none. This conclusion uses the actual side observation when deciding which frames remain free.

## A uniform bound including the normaliser

Introduce edge variables $t_e$ multiplying $u_e$. We give a direct logarithm bound to control overlapping products. For an induced graph on vertices $U$ let $Z_U$ be (2) with only its internal edges. For a vertex $x$ in it,
$$
    Z_U=Z_{U\setminus x}+
       \sum_{B\ni x} z_B\,t^B\,Z_{U\setminus V(B)},
       \qquad t^B=\prod_{e\in B}t_e .
$$
Here $B\ni x$ means that $x$ is an endpoint of a member. At most $8^{2n}$ connected edge sets of size $n$ touch a prescribed vertex, by a walk on the doubled edges. Use the absolute power-series norm with weight $R^{|\mathbf n|}$ for a monomial of total degree $|\mathbf n|$, with $R=(C_2\epsilon_l)^{-1}\ge2$ and numerical $C_2$ sufficiently large. Inductively the ratios $Z_U/Z_{U\setminus x}$ differ from one by at most $1/2$ in this norm. Indeed remove the other at most $n$ vertices of $B$ successively in the quotient of the smaller partition functions. Each inverse ratio costs at most two by geometric summation, and $\sum_{n\ge1}8^{2n}(2/C_2)^n\le1/2$. This proves the induction and the logarithm of each ratio costs at most $\log 2$ in norm.

The coefficient of a disconnected monomial in $\log{\cal Z}$ vanishes by setting all edge variables off its support to zero and using factorisation. The sum of absolute coefficients of total degree at least $m$ is at most
$$
                   |V_{\rm grid}|(\log2)\,R^{-m}.                    \tag{3}
$$
This follows by telescoping the log ratios. At real weights the branch is the real logarithm by positivity along the segment from zero to one. Each monomial meeting both sets of fixed vertices has at least $c w/(lh)$ edges if its support is connected. Thus deleting all such terms from the log costs at most
$$
                    C_P h^{-4}\exp[-c w/(Kh)]                       \tag{4}
$$
in uniform log error, increasing $A$ once to absorb $C_1 C_2$. This is smaller than any power of $h$ for the widths used here. More generally one can remove **all** terms of physical diameter greater than $B K^2 h$ at cost $C_P h^{-4}e^{-c B K}$, with arbitrarily large fixed $B$. A support here includes the whole microscopic paths and their adjacent plaquettes, so one should take $B$ larger than a fixed multiple of the maximum edge spacing divided by $K^2$.

A uniform log error $\delta_K$ yields the density-ratio bounds $\exp(\pm 2\delta_K)$ after conditioning on the remaining observed values and normalising. This follows by integrating the pointwise bounds against the same nonnegative conditional measure of $H$ given the other readings. It holds for every conditioning outside null sets and includes $D_b$. Hence the prediction of a bounded $F$ changes by at most $\|F\|_\infty(e^{2\delta_K}-1)$. Apply the [short-interval comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) for $f=P_{X_0}F$. For the whole sequence of $O(\log K)$ levels with $l\ge AK$, the sum of the squared changes in the consecutive differences tends to zero. Indeed at each level the second-norm error is bounded by $C\|F\|_\infty(w^{1/4}+e^{2\delta_K}-1)$, and $\log K$ times the square of this bound tends to zero. The norms of the original arrays are bounded by orthogonality. This comparison is performed for bounded restarts before increasing their depths.

## A positive representation by disconnected observations

Use the same $H$ and independently of it choose Bernoulli indicators of parameter $p=\epsilon_l$ on the noisy edges. On an inactive edge sample independent Haar. On an active one use density $1+u_e/p$, which is nonnegative, and average over the free vertex frames as in (2). This is an exact sampling of all the required readings. The indicators are independent of $H,F,S_0,D_b$. They need not be independent of the resulting grid products.

At fixed indicators an active component meeting no fixed vertex, or only one, can be pruned at all its free leaves by integration. Each deleted reading is independent Haar. In particular the only useful components either contain cycles or contain paths between distinct fixed vertices. If one wishes to generate the remaining readings, it suffices to supply the unchosen path and staple links for each unpruned component and its vertex-frame randomness. These fine neighbourhoods of different components are disjoint when the grid spacing is large enough. The input values in disjoint neighbourhoods may be correlated. The output sampling uses independent random variables across components given those inputs.

With probability at least $1-C_P h^{-4}\exp[-c w/(Kh)]$ no active component reaches both sides, by the same connected-set count applied to the Bernoulli process. Its maximum diameter is at most $B K^2h$ with failure probability at most $C_P h^{-4} e^{-cBK}$. Let $H_{\cal A}$ record only the raw neighbourhoods needed after pruning, for the active set $\cal A$. With $P$ denoting prediction in the actual law,
$$
 \|P_{S_0,D}F-P_{S_0}F\|_2^2
 \le \mathbb E_{\cal A}\|P_{S_0,D_b,H_{\cal A}}F-P_{S_0}F\|_2^2.      \tag{5}
$$
Indeed the right experiment can generate the left one without $F$, and the sampled marginal is exact. The exceptional active sets can be charged at most $4\|F\|_\infty^2$ times their probability on the right. This is a way to use disconnected readings without assuming that a joint function of overlapping local gauge orbits loses information.

Equations (4) and (5) eliminate direct connected observations joining the two sides at these spacings. They do not eliminate joint dependence carried by many separate components through the remaining Wilson law of $H$. The parameter $p$ need not be small when $l/K$ decreases to zero. At those finer levels the connected estimate above is not justified.

## Combining the upper refinements and removing the components at the joins

The following uses the spare space in the actual two sides. It removes the need to pay separately for a prediction gain at either join. Let $S'$ keep the same time interval as $S$ and take radial distances at least $4w$ instead of $3w$. Use $S_0=S'$ in (2). Let $d_*$ be the finest retained bisection with minimum spacing at least $AK$ and $Q'_d=P_{S',D_d}$. Use the **single** Bernoulli sample at $d_*$. In that sample keep only the active components having no fixed vertex and a nonempty core after free-leaf pruning. For each remaining core edge record the microscopic quotient links on its path with a fixed microscopic enlargement. Call this random list $J_{\cal A}$. The enlargement covers the plaquettes used by the private links and the exchange radius below. The choice of the list is independent of the Wilson field. Then
$$
 \begin{split}
 \mathbb E\operatorname{Var}(f\mid S)
 \ \le\ &\sum_{d>d_*}\|(Q'_d-Q'_{d-1})f\|_2^2\\
       &+\mathbb E_{\cal A}
          \|(P_{S,J_{\cal A}}-P_S)f\|_2^2+o(1).                   \tag{6}
 \end{split}
$$
In particular all the levels down to spacing $AK$ are covered by **one** term for randomly located closed graphs. The sum over finer levels is nonnegative. Equation (6) is an upper bound at the original prescribed sphere and with the original $S$ on its left.

Here is the comparison of experiments. On the event that every active component has diameter at most $B K^2 h$, those touching fixed vertices have their entire enlarged link sets inside $S$. The same holds for $D_b$. This uses $w/(K^3 h)\to\infty$. For every other component, pruning leaves either nothing or a graph of minimum degree two. The probability that any given noisy edge occurs in one of these free cores is at most $C p^4$, where $p=\epsilon_l$ at $d_*$. Indeed a surviving component contains a cycle and the rectangular grid has girth at least four. Sum $(64p)^n$ for $n\ge4$ starting from that edge. Thus the expected number of retained quotient links is at most $C p^4 l$ times the number of noisy edges. This is a count of the actual paths with a fixed microscopic neighbourhood, not of their enclosing boxes.

One must still justify the change from raw staple values to the quotient data. For fixed indicators let $C_{\cal A}=(S,J_{\cal A})$. In the original unconditional microscopic experiment first draw the whole field, including the private links. Generate the artificial readings by the active likelihoods of (5), which use only $H$. Denote this output kernel by $K_{\cal A}(U,\cdot)$, including the deterministic side observations $S'$ and $D_b$. On the good geometry all the quotient values for paths and staples needed by this kernel lie in $C_{\cal A}$.

Draw two independent microscopic fields given $C_{\cal A}$. Use the [centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff) selecting the components meeting any plaquette incident to a private link of an unpruned edge. The enlargement of every retained path contains all fillings on the common good event. After exchange, the first field and the second differ by central multipliers whose product around each of these plaquettes is one. The unchosen links of an edge are known modulo the centre. For the chosen links, change the one-link integration variables by precisely their relative central multipliers. Every staple weight is preserved and so is its normalising integral. The output product changes only by a central factor, hence has the very same quotient law. This proves equality of the two kernels after exchange, including the affine rescaling $1+u_e/p$ and the vertex averages. No inverse power of $p$ is paid in the exchange error because the kernels are probabilities and the equality on the good event is exact.

The exchange fixes $F$ in the first field and preserves the conditional pair weight. Consequently replacing $K_{\cal A}$ by its conditional average given $C_{\cal A}$ costs at most twice the exceptional probability in variation of the joint law of the packet and the output. The estimate uses (M2) for the entire period, uniformly in the indicator set. Restore the bad graph event at the cost of its probability from (5). This replacement simulates $(S',D_{d_*})$ from $C_{\cal A}$ and the independent indicators without access to $F$. By conditional contraction and the bounded variational formula for squared prediction norms,
$$
       \|Q'_{d_*}F\|_2^2
              \le\mathbb E_{\cal A}\|P_{S,J_{\cal A}}F\|_2^2+o(1).
$$
Use $f$ in place of $F$ on both sides by the short-interval comparison. The final grid suffices alone by [the grid argument](YM4_Grid_Scales.md). Therefore
$$
 \|f\|_2^2
 =\sum_{d>d_*}\|(Q'_d-Q'_{d-1})f\|_2^2+\|Q'_{d_*}f\|_2^2+o(1).
$$
Subtract $\|P_S f\|_2^2$ and apply the preceding comparison. This proves (6). The subtraction uses $S$ itself, so it consumes the information from both joins even when their total gain is large. There is no comparison of conditional gains term by term under $S$ and $S'$. The statement passes to fixed Wilson columns by the same bounded restart approximation and direct-sum contraction as for the grid estimates.
