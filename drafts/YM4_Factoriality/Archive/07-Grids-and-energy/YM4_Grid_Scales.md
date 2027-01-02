# Which spacings can still contribute?

Keep the exact quotient sides $S$ of [the row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Mesh distances below are in units of the microscopic spacing $h=h_K$. The block ratio in the bare mesh is denoted by $L_{\rm RG}$. The result is an estimate along the Wilson sequence for bounded packets $F$ of fixed positive clearance, followed by the usual second-norm approximation of fixed columns.

## Allowing a power of the cutoff in grid screening

In [the graph argument](YM4_Grid_Screening.md), spacing $l$ can grow up to $C K^{1/32}$ and the window can be taken inside $|t|\le C' K^3 h$. Here are quantitative choices. All constants can depend on the group, the indicated spacing comparison and the fixed geometry. The power is chosen for slack.

A forest loop in (2) there has length $O(l)$ and a filling of at most $C l^2$ plaquettes within $C l$ of its initial edge: move successive coordinate steps into sorted order and cancel inverse pairs. Each plaquette belongs to at most $C l^4$ of these fillings by volume. Thus the squared curl has lower bound $c l^{-6}$ on the free linear coordinates. The partition of unity for the Hessian may use boxes of radius $C_* l^3$, since the original Wilson Hessian has fixed range, bounded row sums after division by $\beta$ and a localisation cost $C/(C_*l^3)^2$. Choose $C_*$ large. On such a box and a fixed enlargement, a coordinate tree puts the microscopic links within $C l^6\zeta$ of identity for maximum plaquette defect $\zeta$. For a reference path one must allow $O(l)$ steps, giving $C l^7\zeta$. Take $\zeta=c_* l^{-14}$, and balls of radius $c' l^{-6}$ with small constants. The forest discrepancy costs $C l^2\zeta$ and the grid-face holonomy costs at most that much. This supplies the frame and ball conditions of the graph proof. The variation of the Hessian in these balls is bounded by a small multiple of $\beta l^{-6}$, and the order-one Haar term fits since $\beta\asymp K$.

For the shrinking threshold the [chessboard count (M1)](../../../FIXED_VOLUME_FLUX.md#2-uniform-sparsity-at-the-microscopic-scale) costs $\exp(-c\beta\zeta^2 m)$ for $m$ specified plaquettes. Indeed $1-\operatorname{Re}\operatorname{tr}$ is proportional to squared chord distance and $\beta\zeta^2\gtrsim K^{1/8}$ dominates the $O(\log K)$ per-site partition allowance. The same fixed colouring works. For $K$ shells the two-copy probability of no joint passing shell is at most $\exp(-c K^{1+1/8}+O(K\log K))$ by the same count in a polynomial box.

For the weighted covariance estimate, exponential conjugation at rate $\gamma=c l^{-6}$ changes the finite-range Hessian by at most $C\beta\gamma$ in operator norm. Thus use shells of thickness $A K l^6$ with comparable gaps. They accommodate the localisation boxes. Gradient and inverse lower-bound factors grow at most polynomially in $K$. After the exponential bound $e^{-cAK}$, the union over the row still tends to zero for large fixed $A$. The required entire window has width $O(K^2 l^6 h)$, within the stated bound. This proves the estimate for the quotient edge products themselves. In particular for a complete such grid observation $D_l$ in the stated window,
$$
                \|P_{S,D_l}f-f\|_2=o(1),\qquad f=P_{X_0}F .       \tag{1}
$$
The bounded conditional separation proof for the smaller window does not require a new estimate after adjoining more observations in this expression.

## Long edges and the actual joins with the observed sides

Start with a grid of spacing between $m$ and $2m$ where $m=\lceil A_0 K^2\rceil$, using full intervals in the time window and a time vertex at zero. It is enough to use a window of half-width between $C'K^3 h$ and $2C'K^3 h$. For its edges retain as $D_*$ just those quotient products with at least $\lfloor m/10\rfloor$ microscopic links outside $S$. Products already supplied by $S$ can be included at no cost. In particular this retains all complete edges through the middle of the missing region, including temporal ones. We do not assume that a partially observed edge has many private links.

For each retained unknown edge choose at least $c m$ of its unobserved links with no common plaquette among all chosen links. Indeed distinct coarse edges have disjoint microscopic edges. Omit a bounded number of steps at both ends and take a spaced subset along each straight segment. Parallel lines have macroscopic spacing in lattice units and perpendicular segments on this grid can approach within one lattice spacing only at an endpoint. All chosen links are away from $F$ and the selectors. Conditional on all remaining raw links they are independent Wilson one-link draws. By [the one-link Fourier estimate and convolution bound (1)](../03-Conditional-prediction/YM4_Path_Covariance.md#one-link-and-a-path), each product has Haar density between
$$
      1\ \pm\ C(1+K)^{\dim G/2}\exp[-c m/(1+K)] .
$$
Quotient pushforward preserves the bounds. Multiplying over at most $C_P h^{-4}$ edges leaves a joint density between $1\pm e^{-c'K}$ for sufficiently large $A_0$. The comparison holds even after conditioning on $S$ since it was uniform in all the remaining raw links. In particular $\|P_{S,D_*}F-P_S F\|_2\le C\|F\|_\infty e^{-c'K}$ by subtracting the conditional product law and dividing by the bounded-below density. All products are in the short interval $[-2w,2w]$. By the short-interval estimate in the row transfer,
$$
                \|P_{S,D_*}f-P_S f\|_2=o(1).                     \tag{2}
$$
Here one needs no change in the side law. The estimate is for the *whole* collection of retained long edges and arbitrary functions of their products.

## An orthogonal sum

Bisect the long grid intervals successively, keeping the old vertices, until the minimum spacing is comparable to $K^{1/32}$. Round at integer sites. The bounded aspect constants in (1) allow such rounding. Denote the complete grids in order of refinement by $D_0,\ldots,D_{d_{\rm last}}$. Every old transport is the ordered product of its children. The chain begins with $D_*$, then $D_0$ which also reveals the partially observed products omitted above. With $Q_d=P_{S,D_d}$ and $Q_*=P_{S,D_*}$ the squared errors telescope:
$$
 \mathbb E\operatorname{Var}(f\mid S)
   =\|(Q_0-Q_*)f\|_2^2
        +\sum_{d=1}^{d_{\rm last}}\|(Q_d-Q_{d-1})f\|_2^2+o(1).      \tag{3}
$$
Here $d_{\rm last}=O(\log K)$ denotes the number of bisections. The first term is the contribution of the short unobserved portions of edges at the joins. It cannot be dropped by applying the private-link estimate to the entire length of those edges. The last unexplained variance is covered by (1), and (2) covers the initial gain. Orthogonality bounds the norm of the whole array of differences by one as a map from second norm to the direct sum. Consequently the same claims about the two endpoints and (3) hold for each fixed physical column by bounded restart approximation, with no error multiplied by the number of bisections.

## Removing the join term from an upper bound at the original radius

There is a way to avoid estimating the join term when bounding the original variance from above. In $S$ retain all quotient coordinates except those on coarse edges of $D_0$ which are only partly observed. For each such edge drop its entire observed portion. Call the result $S^-$. Form $S^+$ by including instead the entire partially observed edge. These are observations of individual quotient coordinates, all still inside $[-2w,2w]$. They satisfy $S^-\subset S\subset S^+$ and differ from $S$ only within $2mh$ of the two spatial joins. No change of the prescribed radius is involved.

Now every coarse edge still needed in either experiment is entirely unobserved. Thus (2) applies with the whole $D_0$ for both choices, and (1) applies since the final grid already suffices on its own. With $Q_d^\pm=P_{S^\pm,D_d}$ this gives
$$
 \sum_{d=1}^{d_{\rm last}}\|(Q_d^+-Q_{d-1}^+)f\|_2^2-o(1)
 \le \mathbb E\operatorname{Var}(f\mid S)
 \le \sum_{d=1}^{d_{\rm last}}\|(Q_d^--Q_{d-1}^-)f\|_2^2+o(1).
$$
This uses monotonicity of the full error only, not a comparison term by term. In particular the joins do not present an additional obstacle to the upper bound. These estimates suppress the endpoint errors. Vanishing of the nonnegative intermediate sum still requires a further argument.

## The contribution of the same levels without conditioning

The intermediate contribution survives in the unconditioned Wilson measure. More precisely, keep the same selected vacuum and the same graphs, and put $R_d=P_{D_d}$. Then
$$
    \sum_{d=1}^{d_{\rm last}}\|(R_d-R_{d-1})f\|_2^2
                       =\operatorname{Var}_\nu(f)+o(1).            \tag{4}
$$
Indeed the final-grid proof of (1) used the full quotient grid alone. For the initial grid every edge has its full length available for the independent-link integration, so the proof of (2) gives $\|R_0 f-\mathbb E_\nu f\|_2=o(1)$. Telescoping proves (4), including for fixed physical columns by the same direct-sum contraction. Thus for a nonconstant column the very same refinements carry its entire limiting variance. A bound summable to zero that is uniform over arbitrary subsets of the additional side measurements would contradict (4).

There is a precise distinction between the two sums. With $P=P_{S^-}$ let $E_d=P_{S^-,D_d}$ and $C_d=E_d-R_d$. The $C_d$ are orthogonal projections since the two ranges are nested at each $d$. Then
$$
 \|(E_d-E_{d-1})f\|^2
  =\|(R_d-R_{d-1})f\|^2
        +\|C_df\|^2-\|C_{d-1}f\|^2.
$$
The last difference has no prescribed sign from nesting. In particular a gain computed without the sides does not give the conditional gain by deleting the terms incident to the sides in an absolute expansion. The conditional problem requires a comparison with their joint readings.
