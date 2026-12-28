# A quantitative refinement at a prescribed crossing

Use the [two-parameter pin geometry](WILSON_SPHERE_RATE.md#the-pin-law) and the [path law](AVERAGED_WILSON_PATHS.md#construction). Write $\gamma=13/25$, $\sigma=27/50$, $a_j=a_0 M^{-j}$ and $r_j=a_j(1+j)^{-\gamma}$. The earlier argument used a fixed Hölder exponent to integrate the estimate at all distances. Instead we vary the paths on separated intervals next to each pin.

**Claim.** There is a choice of the path law with the same conclusions on the assigned algebras and the same recovery between positive heats, for which the estimates on the approximating columns are
$$
 \begin{aligned}
            \|v-v_r\| &\le C a_r\exp(C(1+r)^{23/50}),\\
      \|(1+H)^{-1/2}(v-v_r)\| &\le C a_r^{3/2}\exp(C(1+r)^{23/50}).
 \end{aligned}                                                     \tag{1}
$$
The statement is about this choice of columns. Constants can depend on the fixed path range. We give the details because a small probability of a single contact does not bound the joint moment of the costs at many resolutions.

## Choosing the pinned law

Use one height $z_c$ at the four original corners independent of the two pin coordinates $u,z$. Keep the original heights $z$ at the two pins and the $y$ coordinates $u,2a+u$. Use independent small uniform ranges. On each normal arm interpolate both transverse coordinates by the original masked primitive from the corner to the pin. The two pins thus have common transverse separation $D$ between samples, the corners have common height separation $D_c$, and the corner height has bounded density independently of $D$. The slope and tube margins can be secured by decreasing the three ranges.

Require each of the two longitudinal pin positions $x_*$ to satisfy
$$
       {\rm dist}(x_*,a_j\mathbb Z)\ge c_0 a_j(1+j)^{-3}
                                               \quad(j\ge0).        \tag{2}
$$
Use the coordinate system of the subdivision, with a fixed translation of the grid if needed. The union of the discarded sets has arbitrarily small probability by making $c_0$ small. Indeed the derivative of $x_*$ with respect to $u$ is bounded away from zero on the chosen small ranges at fixed nonzero square side. The two densities are bounded and the sum of the relative excluded lengths is finite. Condition the pin law on the retained set. Its two-dimensional density stays bounded. For one-bin estimates below one can simply keep the indicator and the common normalising factor in the original probabilities. There is no division by the fraction retained in an individual bin.

In each one-sided approach to a pin let $s$ be longitudinal distance to the pin, and let $I_k=[a_{k+1},a_k]$. Begin at a fixed $k_0$ large enough that the regions used below are disjoint for different pins. Add to the two series an independent displacement
$$
                \varepsilon_0\sum_{k\ge k_0} a_k B_k(s) Z_k .
$$
Here $Z_k$ are independent uniform vectors on the unit disk in the two transverse coordinates, $B_k=1$ on $I_k$, with support in $[a_{k+2},a_{k-1}]$ and $0\le B_k\le1$. Define the rising and falling portions by the normalised primitives of $H_{k+2}$ in the absolute longitudinal coordinate on the two intervening intervals. The [mask estimate](AVERAGED_WILSON_PATHS.md#L51) gives $|B_k'|\le C_M/a_k$ since both intervals contain many complete cells of that level. Use independent data on the two approaches. The supports have bounded overlap so the derivative bound is uniform and can be made arbitrarily small with $\varepsilon_0$. The displacement vanishes at the pin. It does not remove the fine, independent series on each arm.

To check flattening at a seam of level $l$, take $j\ge l+C\log(2+l)$ with the constant also absorbing $c_0$. A neighbourhood of radius $a_j$ about that seam stays at distance at least $c_0 a_l(1+l)^{-3}/2$ from each pin by (2). Every additional bump meeting it has $k\le l+C'\log(2+l)$. The masks used in all those bumps vanish throughout that neighbourhood. Indeed take a level between $\max(l,k+2)$ and $j-C''\log(2+j)$, using nestedness as in (2) of the path note. This proves the original flattening estimate. A new short arm in the opening uses only its original endpoint series. Near the transition from the old path the additional old bump derivative is still killed on the same seam neighbourhoods.

## Charging a single distance range

Fix the pin and corner data and the whole second path $g$. The following estimates are uniform in these choices. On the first path condition on the variables outside $I_k$ as specified below. Use the physical occupation cost
$$
   L(I_k)=\sum_{j\ge0}\frac{(1+j)^{-\sigma}}{a_j}
        \int_{I_k} {\bf1}_{\{|f(x)-g(x)|\le C_0 a_j\}}\,dx .
$$
The abscissae in this formula are the absolute coordinates corresponding to $s\in I_k$. The target can be arbitrary for the upper bound at one $k$. For every fixed $p>0$ the conditional moment satisfies
$$
                    \mathbb E e^{p L(I_k)}
                            \le \exp(C_p(1+k)^{-\sigma}) .         \tag{3}
$$

Here is the conditioning in (3). Choose $h_*=k+C_1$ so all grid intervals at or below that mesh which meet $I_k$ are interior to the old arm and lie within $[a_{k+2},a_{k-1}]$ in the distance coordinate. Leave free the variable $Z_k$ and all independent slope variables of levels $i\ge h_*$ in the two grids on intervals meeting $I_k$, fixing everything else. For intervals of one grid, any ancestor at those levels of an interval meeting $I_k$ also meets $I_k$. Their velocities have the original upper and lower bounds. On a subfamily of the $I_k$ whose enlarged ranges are disjoint these free systems affect only their own integrals. One can use for example six residue classes of $k$.

### The first few levels in a range

The part with $j\le k$ is bounded deterministically by $C(1+k)^{-\sigma}$. For $k<j\le k+C_2\log(2+k)$, at the first ordered point use $Z_k$ for a bound $C(a_j/a_k)^2$. At a later point at distance $v$ from the preceding one, choose the largest available mesh less than $v$ with level at least $h_*$. Use the good grid at the new point, conditioning in reverse order as in [(4)–(5) of the path note](AVERAGED_WILSON_PATHS.md#L89). We may first use the full infinite series by uniform convergence of the descendant coefficients in the affine dependence. Up to a fixed factor the later cost is at most $\min(1,C (1+j)^\gamma a_j/v)$. Indeed for $v>a_j$ the index of the chosen mesh is at most $j+C_1+1$, and if its size is limited by $a_{h_*}$ this costs only a fixed factor $M^{C_1}$. Using $Z_k$ **last** avoids conditioning it on the preceding hits.

For the normalised occupation $N_j=a_j^{-1}\int_{I_k}{\bf1}_{\{|f-g|\le C_0 a_j\}}\,dx$ this gives
$$
          \mathbb E N_j^q\le
            q!\, C M^{-(j-k)}
                 [C(1+j)^\gamma(1+j-k)]^{q-1}.
$$
Apply Hölder over these $O(\log(2+k))$ levels, with the inverse weights bounded by $C\log(2+k)$. The resulting exponential parameters times the bracket tend to zero by $\sigma>\gamma$. The first moment factors sum geometrically after taking the Hölder powers. This proves (3) on the indicated levels.

### The finer levels

Keep the full additional bumps in every truncation $f_i$, truncating only the ordinary slope series. The error remains $C r_i$. Replace the remaining physical scales $a_j$ by $r_i$ comparable to them as after [(11) of the path note](AVERAGED_WILSON_PATHS.md#L233). Put $Z_i^*=a_i^{-1}\int_{I_k}{\bf1}_{\{|f_i-g|\le C_3 r_i\}}\,dx$. The required coefficient on $Z_i^*$ is at most $C_p(1+i)^{\gamma-\sigma}$. Use a large enough threshold $C_3$ for the nested event bound. Starting sufficiently far above $k+C_2\log(2+k)$ in the sense of increasing the index, the repeated conditioning in (5) of the path note applies down to $h_*$. It conditions also on the extra displacement at the start. All partial intervals are contained in the arm and one integrates only on $I_k$. Thus there is **no endpoint additive cost** in this recursion.

For clarity, in the block $2^h\le i<2^{h+1}$ use the residue spacing $l_h=\lceil C_4(1+h)\rceil$ of that proof and take $C_2$ large enough that all retained indices start above $h_*$. Stop each backward recursion as soon as $h_*\le i_0<h_*+l_h$. The exponential coefficient arriving there is at most twice the original block coefficient and is reduced further by factors $1/2$ on steps below the first index used in the block. At $i_0$ remove the conditioning on $Z_k$. At the first point the disk now has radius $C_3 r_{i_0}$. At each later point use a slope variable below $h_*$ in mesh size, with index between $h_*$ and $i_0-1$. For smaller gaps use one. This gives
$$
    \mathbb E (Z_{i_0}^*)^q
     \le q!\, C (1+i_0)^{-2\gamma} M^{-(i_0-k)}
                    [C(1+i_0-k)]^{q-1}.
$$
When $i_0=h_*$ the interval has only a fixed number of mesh lengths and the first-point bound and that length suffice. These estimates also hold with fixed changes of the first and last grid sizes.

The Hölder weights for each residue can be taken proportional to $(1+h)^{-2}/l_h$ over the infinite list of blocks. After division by these weights the arriving parameter times $1+i_0-k$ still tends uniformly to zero for large $k$, since $(1+i_0-k)=O(1+h)$ and the unweighted parameter is $O_p(2^{-h(\sigma-\gamma)})$. Restore the weights after taking the log of the exponential estimate. The sum of the remaining terminal costs is at most
$$
    C_p (1+k)^{-2\gamma}
         \sum_{2^{h+1}\ge k} (1+h)2^{-h(\sigma-\gamma)}
                                \le C'_p (1+k)^{-\sigma}.
$$
An adjustment of $C_2$ or removal of a bounded number of intervening indices into the preceding finite-range proof covers the change of variable from $a_j$ to $r_i$. For bounded $k$ the finite initial costs are bounded deterministically and the same high-index sums converge. This proves (3). The expectation at each terminal step averages over the unconditioned $Z_k$ only after the later slope variables have been integrated.

### Summation and probability of nearby heights

On the approaches at a pin with transverse separation $D$, distances $s\le cD$ contribute at most $C$ in total. Indeed the longitudinal pin positions differ by at most $\delta_0D$, and the small slopes keep the transverse positions at distance at least $D/2$ throughout such a range on **either** segment. Sum only $a_j\ge c'D$ there. On the remaining intervals first condition on all but one residue system. Use the disjointness specified in the proof of (3), then Hölder over the finitely many residues and approaches. Write $J_D=1+\max(0,\log_M(a_0/D))$. The total conditional log cost is at most
$$
                    C_p(1+J_D)^{1-\sigma}.
$$
In the part of each arm away from the varying pins, the original endpoint estimate applies with $J_c=1+\max(0,\log_M(a_0/D_c))$. The extra bumps are held fixed when using that estimate. Indeed the truncated density proof leaves the full bumps in the deterministic target. Split the interval a fixed positive distance from the pin so the missing cells at the pin end do not enter the high-index recursion. The corner term has finite exponential moments of every fixed order by integration over the independent corner heights. Thus **after averaging those heights**, at fixed pin parameters, the log of the moment needed for the ordinary through pieces is at most $C_p(1+J_D)^{1-\sigma}$. The same holds for the extra charge for the preliminary subdivisions at the pins. This estimate avoids Hölder on the two-dimensional pin probability itself.

In a common bin of size $a_r$, $J_D-r$ has an exponential upper tail for the full uniform law on the bin. Keep the indicator of (2) as described above. For the new side segments starting at the joining level use the same moment proof as in the [quantitative cut](WILSON_SPHERE_RATE.md#L25), retaining its lower index $r$. Only the additional indices beyond $r$ are charged for those segments. More explicitly the dyadic argument of [the endpoint estimate](AVERAGED_WILSON_PATHS.md#L274) then sums, for an endpoint with last index $J_e$, at most
$$
 C_p \sum_{j=r}^{\max(r,J_e)+C\log(2+\max(r,J_e))}
                    (1+j)^{\gamma-\sigma}[\log(2+j)]^C
                  + C_p .
$$
To see this, start each residue at its first retained index. Below a block the weight halves per step of length $l_h$, so the extra indices at either end cost $O(l_h)$ terms of that block's size. At the last step to $r$ use the fixed multiplier from the one-coordinate estimate in the rate proof. If $J_e$ lies below the first retained index in a block, only the geometric tail reaching $J_e$ is charged. A geometric sum over such later blocks is bounded by the displayed endpoint allowance, increasing the fixed log power. The integrand in this sum tends to zero. The excess of $J_e$ over $r+C\log(2+r)$ has a uniform exponential tail by the same affine attachment calculation as before, also with the additional bumps fixed. Thus this part costs at most a fixed power of $2+r$ in the moment. The end matrix costs have log at most $C(1+\log(2+J_e))^{A+1}$ and the extra vertex subdivisions cost $C(1+J_e)^{1-\sigma}$. Combined, the one-bin bound needed in (6) of the rate proof has now become $\exp(C(1+r)^{1-\sigma})$. The estimate for bin integrals is weighted by the **original full bin probabilities**, so short intersections with the retained pin set do not cost an inverse probability.

## Integration of the differentiated products

At equal time the near part of [the rate estimate](WILSON_SPHERE_RATE.md#L83) costs at most $C a_{r-2h_r}^2\exp(C(1+r)^{1-\sigma})$, with $h_r=O(\log(2+r))$. This is bounded by $C a_r^2\exp(C'(1+r)^{1-\sigma})$. On all other bins use the conditional estimate just proved at fixed pins in (5) of that argument. The sum is bounded by
$$
           C(1+r)^C\sum_{l\le r} M^{-3(r-l)}
                              a_l^2\exp(C(1+l)^{1-\sigma})
                   \le C' a_r^2\exp(C''(1+r)^{1-\sigma}) .
$$
For time gap $2t$ shorten the sum at $a_l$ comparable with $t$ as in (8) there. On the last disk integrate with the true $J_D$ before using the last level. Indeed
$$
   \int_{\{D\le Ct\}}\exp(C(1+J_D)^{1-\sigma})\,d\mathbb P
        \le C't^2\exp\big(C'(1+|\log t|)^{1-\sigma}\big)
$$
by summing the annuli with their bounded-density probabilities. The resulting squared heat estimate is $C a_r^3 t^{-1}\exp(C'(1+r)^{1-\sigma})$ for $t\ge C a_{r-2h_r}$ up to a fixed positive time, with the fixed-time bound thereafter. The integral for the squared negative norm costs at most one extra factor $C(1+r)$, absorbed by increasing the constant in the exponential. This proves (1).

The improved error has an explicit loss slower than every fixed inverse power of the opening. It still permits growth faster than every fixed power of its logarithm. In particular it is insufficient to discard that loss when differentiating in time.
