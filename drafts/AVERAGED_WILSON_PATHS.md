# A time-zero reading obtained by averaging spatial paths

This argument uses the microscopic Wilson measure on the four-torus and the straight comparison of [the volume manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2405). We first treat a winding in one spatial coordinate $x$. The two transverse coordinates of the graph are spatial. Both copies in the second moment are on the **same** time face. We use the [quantitative marked and pressure estimates](MICROSCOPIC_WILSON_LOCALISATION.md) with the same group, bare action and transition kernels.

The point is to obtain a finite second moment. The proof of the [sharp-time divergence for a planar loop](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1211) concerns a fixed loop. Here the averaging distribution has new variations at every fine scale. The scalar division for the resulting paths is the actual straight auxiliary division, specified below. We make no change to the coefficients of a native Wilson loop.

## The statement and the meshes

Fix a spatial circle of period $R$ on a native cube, an allowed irreducible character, a straight winding $C$ at a native transverse position, and any sufficiently small tube radius $\delta>0$. Take a sufficiently fine straight stop of mesh $a_0$, centred so $C$ has lattice transverse coordinates. Use the straight hierarchy
$$
        a_j=a_0 M^{-j}\quad (0\leq j<N),\qquad
        a_N=h_K=a_{N-1}/(LM) .
$$
Here $M$ is a sufficiently large odd power of $L$. Choose the cutoff subsequence as in the straight comparison. The choices of $M$ and $a_0$ can be fixed before making $\delta$ smaller. Lengths in estimates of densities below can be measured in units of $a_0$.

Use graphs $x\mapsto (x,f(x))$ of small fixed Lipschitz constant on this circle. At every subdivision point use nearest transverse sites with a fixed tie choice. On the first input one can use slots of longitudinal length $Lh_K$ with a bounded number of transverse links joining the rounded positions, keeping all transverse steps strictly inside the longitudinal interval. At later ordinary grids use one slot per $a_j$ in $x$. The prescribed connectors to the retained sites are included when passing to the next grid. On reflected copies use exactly reflected paths and connectors. Write $W_K(f)$ for the normalised trace and $D_K(f)$ for the straight product of the actual single-bin and neighbouring-pair factors through $a_0$. Use the unmodified coupling and the actual periodic scalar history on this cube.

**Theorem 1.** There is a law $\mathbb P_\delta$ of these graphs within the tube of $C$, independent of the microscopic cutoff, such that
$$
       Y_K=\int\frac{W_K(f)}{D_K(f)}\,d\mathbb P_\delta(f),
                   \qquad \sup_K\mathbb E_K|Y_K|^2<\infty .        \tag{1}
$$
The bound can depend on $\delta$. We describe below the time-face interpretation and the relation to $C$ between positive heats.

### Uniform inputs to the straight iteration

We record why the open estimates apply to these graphs. They concern the straight lattice hierarchy, with no comparison of orientations between different period lattices. A slot on any one grid has its endpoints in that grid within bounded rounding error, with the prescribed longitudinal coordinates. The first words have bounded length and successive words of a complete bin have total length $O(M)$ in the child grid. The endpoints on successive grids nest in the tree cells by oddness. Each fixed-radius patch meets a bounded number of slots by projection onto $x$. Nonincident bins on the coarser graph are separated by at least one longitudinal bin length before rounding. In the child grid this is at least $M-O(1)$, with the identification at the end of a winding understood. Thus all three [slot packing bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3242) hold. The bounds on arbitrary runs use only their length, the smooth frame and cancellation of the interior end matrices. The path change of the first input has a fixed multiplicity on each link. These are the geometric uses in (A1), (A2), [the top pullback](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3292) and packing. No bound on the variation of the tangent enters. Where we use several separate graphs, we stop while the different graphs are separated by a large fixed multiple of the stop mesh, including translates in a reflected array. We do not apply this assertion to the overlapping pair in (1).

In particular the log of each individual factor at grid $j$ is bounded by $C\theta_j$ where throughout the proof we can increase the fixed powers of logarithms in
$$
                   \theta_j=\frac{[\log(2+j)]^A}{1+j}.
$$
Use [the per-factor estimate and the lower strength bound](MICROSCOPIC_WILSON_LOCALISATION.md#L61). They are uniform in the fine end of these histories. For the repeated quotients below the cover history is unchanged. The smallest period in stopping units tends to infinity faster than $\log(2+j)$, so the marked folds of radius $O(\log(2+j))$ fit there and on the earlier grids. The scalar folds are fixed. The [period errors](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397) are exponentially small in the shorter period measured at the relevant output.

## A random Lipschitz graph

Put $\gamma=13/25$ and $\sigma=27/50$, so $1/2<\gamma<\sigma<4/7$. The construction has two properties. For a seam $c$ on grid $l$ and all $j\geq l+C\log(2+l)$ it gives
$$
       \sup_{|x-c|\leq a_j}|f(x)-f(c)|
                    \leq C a_j (1+j)^{-\gamma}\log(2+j).        \tag{2}
$$
The second is a uniform exponential moment. Write $r_j=a_j(1+j)^{-\gamma}$. For every $B_0<\infty$, $p<\infty$, and any deterministic graph $g$ in the tube,
$$
 \mathbb E_\delta\exp\left(
   p\sum_{j\geq1}\frac{(1+j)^{-\sigma}}{r_j}
       \int_0^R {\bf1}_{\{|f(x)-g(x)|\leq B_0 r_j\}}\,dx
                        \right)<\infty .                          \tag{3}
$$
The bound is uniform in $g$. Norms on the transverse plane use the small tube chart.

### Construction

Use two nested grids at each length $a_j$, one with endpoints at multiples of $a_j$, the other shifted by $a_j/2$. The latter are nested by oddness. Identify the transverse plane with $\mathbb C$. We add two independent series, one on each grid, and a constant random translation in a small disk with bounded density. Multiply the sum of the series by a fixed small positive number depending on $\delta$. We describe one series.

For an interval $I$ on grid $j$ let $\psi_I$ be one on the first $(M-1)/2$ children, minus one on the last $(M-1)/2$, and zero elsewhere. Use independent random variables $U_I,V_I$, each uniform on $[-1,1]$, and put
$$
      z_I=c_0\big((1+j)^{-5/4}U_I+i(1+j)^{-\gamma}V_I\big).
$$
Start $v_I=1$ on grid zero. Set $v_J=v_I(1+\psi_I|_J z_I)$ on each child $J$. There are deterministic positive upper and lower bounds on $|v_I|$. Indeed the absolute logs of the moduli of the multipliers are bounded by $C((1+j)^{-5/4}+(1+j)^{-2\gamma})$ for small fixed $c_0$.

Let $H_j$ be the indicator of the complement of the union, over $k\geq j$, of the intervals of radius $c_1a_k/(1+k)^4$ around the endpoints of **both** grids at level $k$. Use small fixed $c_1$. These functions increase with $j$. They are symmetric about the midpoint of each interval at level $j$, and the excluded fraction of each such interval is at most $C c_1(1+j)^{-3}$ by counting. Let
$$
           \Psi_I(x)=\int_{\inf I}^x \psi_I(t)H_j(t)\,dt
                      \quad (x\in I)
$$
and extend it by zero. Symmetry gives zero at the right end. On the middle half $|\Psi_I|\geq c a_j$. Our series is
$$
                          \sum_{j\geq0}\ \sum_{I\text{ on grid }j}
                                           v_I z_I\Psi_I(x).
$$
It converges uniformly. At almost every $x$ the derivative of each partial sum is bounded independently of the number of terms. In fact the increments without the $H_j$ telescope to a difference of the bounded velocities $v_I$ along the containing intervals. The indicators retain a terminal part of these increments. Thus all partial sums have a common Lipschitz bound. The scaled graph can have slope less than $1/100$ and stay inside any prescribed tube.

For (2) let $c$ be an endpoint at level $l$. For $j\ge l+C\log(2+l)$ take $k=j-\lceil C'\log(2+j)\rceil\ge l$ with $c_1 a_k/(1+k)^4\ge a_j$, adjusting constants and ignoring finitely many initial indices. Then $H_i$ for $i\le k$ vanish throughout the indicated interval. The next $O(\log(2+j))$ derivatives through level $j$ are $O((1+j)^{-\gamma})$ each and the sum of the remaining suprema costs $C r_j$. This proves (2) also for the second grid. In particular the masking need not impose constancy on a neighbourhood at all fine levels.

### Small intervals of transverse values

Write $f_j$ for the partial sum through levels **strictly less** than $j$, including the translation. Then $\|f-f_j\|_\infty\le C r_j$. Let $\mathcal F_h$ record the translation and all variables of levels below $h$. Fix $h<j$. At any $x$ and any level $i$ between $h$ and $j-1$, choose a grid for which $x$ lies in the middle half of a cell $I$ of level $i$. Condition on all variables except the two in $z_I$. The dependence of $f_j(x)$ on $z_I$ is complex affine. Its coefficient before the fixed scaling is
$$
        v_I\big(\Psi_I(x)+O(c_0 a_i/M)\big).
$$
Indeed every descendant term at $x$ depends on this variable by the single multiplier $1+\psi_I(x)z_I$, and its remaining multiplier products are uniformly bounded. Thus the coefficient has modulus at least $c a_i$. The conditional probability of hitting any disk of radius $B_1 r_j$ is bounded by
$$
      C\min\left(1,\frac{r_j}{a_i(1+i)^{-\gamma}},
                     \frac{r_j^2}{a_i^2(1+i)^{-\gamma-5/4}}\right).
                                                                    \tag{4}
$$
The constants can depend on $\delta,B_1$. Other tested points outside $I$ have no dependence on the two variables. This calculation will be used for one point at a time with distinct conditioning, without assuming independence of the transverse values.

### Exponential summation

Take $B_1$ sufficiently larger than $B_0$, and for large $j$ put
$$
     E_j=\{x\,|\,|f_j(x)-g(x)|\leq B_1 r_j\},\qquad
     Z_j=a_j^{-1}|E_j|.
$$
The event inside (3) lies in $E_j$. Moreover $E_j\subset E_h$ for $j>h$ by the tail bound, since $r_j/r_h\leq M^{-1}$. The target is arbitrary, so these statements are pointwise in the parameter $x$.

Let $l=j-h$. We claim that for $0<t\le c/(1+l)$,
$$
     \mathbb E_\delta(e^{tZ_j}\mid\mathcal F_h)
       \leq\exp\big(Ct(1+j)^{5/4-\gamma} M^{-l} Z_h\big).        \tag{5}
$$
Partition the circle into the first grid intervals $J$ of length $a_h$. Write $Z_j(J)=|E_j\cap J|/a_j$. In its $q$-th moment order the points $x_1<\cdots<x_q$ in $J$. For the first point (4) with $i=h$ gives an upper bound $C(1+j)^{5/4-\gamma}M^{-2l}$. Integrate this point only on $E_h\cap J$. For each later point choose the largest available mesh strictly shorter than $x_k-x_{k-1}$. Then none of the preceding points is in the chosen cell. Using the one-dimensional part of (4) gives
$$
                   \min\big(1,C a_j/(x_k-x_{k-1})\big).
$$
For gaps too short for a choice use one, included by taking $C\ge M$. These bounds multiply by successive conditioning **from the last point back**, since at each step the earlier indicators are measurable without the chosen variables. Integrating in the ordered variables costs at most $C(1+l)$ per later point in the measure $dx/a_j$. We obtain
$$
 \mathbb E_\delta(Z_j(J)^q\mid\mathcal F_h)
    \le q!\,C(1+j)^{5/4-\gamma}M^{-l}
                    \frac{|E_h\cap J|}{a_h}\,[C(1+l)]^{q-1}.
$$
For intervals at distance greater than $a_h$ the later variables affecting them are disjoint. Use a bounded colouring of the circle of intervals with this separation within a colour, conditional independence within each colour and Hölder across colours. Summing the exponential series first on each interval proves (5).

For $2^k\le j<2^{k+1}$ take $l_k=\lceil C_2 k\rceil$ large enough that the multiplier $C(1+j)^{5/4-\gamma}M^{-l_k}$ is at most $1/2$ even for all lower indices once $k$ is large. Separate the indices in this block by their residue modulo $l_k$. In one residue apply (5) backwards in steps of $l_k$ to the exponential of the sum of $Z_j$ in the block. If the initial coefficient is at most $c/(2(1+l_k))$, it never grows beyond twice that value. Continue below the block with no new summands, halving the remaining coefficient at each step until the index is below $l_k$. The final bound $Z_j\le R/a_j$ there grows at most as $C M^{l_k}$, dominated by the $2^{-\lfloor 2^k/l_k\rfloor+1}$ reduction. Thus each such exponential moment is bounded by a common constant.

For the sum of the blocks use Hölder weights proportional to $(1+k)^{-2}/l_k$ per residue, summing to one on the tail. After division by a weight the largest coefficient needed in (3) is at most $C_p(1+k)^2 l_k\,2^{-k(\sigma-\gamma)}$, which is eventually below the allowed value. The finitely many initial terms have deterministic bounds. Use finite partial sums and monotone convergence. This proves (3).

## What reflection costs at a join

Number the output levels from the fixed stop towards the fine mesh. Let $c$ be a level $l$ endpoint in $x$ and write $A,B$ for the adjacent path pieces, both parametrised away from $c$ on $[0,a_l]$, with the left piece reflected in $x$ to use common coordinates. For each output $j\ge l$ denote by $u_j(A,B)$ the log of the adjacent-pair **divisor** at $c$ in the original path, with the two indicated arms. Use the log of $f_{bc}/(f_b f_c)$, not of the multiplier used to divide by it. It depends only on the preimage of the two incident bins of size $a_j$. The four combinations with either arm on either side all have the same geometric bounds. Opposite traversal with conjugation and coordinate reflection give $u_j(A,B)=u_j(B,A)$ when the same grid and reflected choices are used.

**Lemma 2.** For graphs satisfying (2), uniformly up to the last available output,
$$
  \left|\sum_{j=l}^{N-1}
     \big(u_j(A,A)+u_j(B,B)-u_j(A,B)-u_j(B,A)\big)\right|
                         \leq C (1+l)^{-\sigma}.                \tag{6}
$$
The bound also applies if the sum starts at a finer output $l'\ge l$, by taking the shorter arms there.

### Centring the comparison grid at the join

For large $l$ one can shift the transverse grid to put the common fine endpoint at an exact site of every retained grid in (6), at cost $O([\log(2+l)]^{C}/(1+l))$ for the **whole** alternating sum. This concerns the auxiliary calculation of the ratio only. We give the justification to avoid a regularity assumption on lattice rounding.

Complete each of the four choices to a small contractible circuit of size $O(a_l)$ with a common second join. Each half consists of the given arm, its own return to a distant parallel path and a fixed piece of the parallel path back to the second join. For example extend outwards a further $3a_l$ in $x$, go a distance $8a_l$ in a transverse direction to the return line, and come back parallel to $x$. The transverse connection can include a small slope in the other transverse coordinate to arrive at the same line in all choices. Make the subdivisions on the two sides separately with lengths comparable to $a_l$ and with identical choices near the second join. These arms have uniformly separated nonincident parts, bounded packing and angles bounded below. Use the identical fine paths on every occurrence of a given arm. In the alternating sum of log divisors through $a_l$ all individual factors cancel except the joins counted in (6), by whole-bin restriction. The second join cancels too.

Move to an auxiliary cube of side $P a_l$ with compatible $P$ of order $(1+\log(2+l))^2$, much larger than the small circuits. The original circle has side $R$ with $R/a_l$ exponentially large. By the per-factor period bound the change of the sum is at most $C\sum_{i\ge0}e^{-c P M^i}$, both before and after the transverse shift. On the smaller cube both divided expectations of each small circuit, before and after moving the grid, are
$$
                     1+O\big([\log(2+l)]^C/(1+l)\big).           \tag{7}
$$
Indeed the terminal count is bounded for each circuit and the marked remainder is $O(\theta_l)$ in the rooted norm. On a passing field the deterministic singletons give genuine lifted transports. Their contractible product has trace $1+O(\max_p \|1-U_p\|^2)$ for the terminal plaquettes in the maximum. To see the uniformity, gauge each determining patch to a tree, fill the paths there and use the bounded first derivative with exponential support weights. The sum of the filling costs is bounded by the weighted series, including its polynomial moments. A flat lift on the cover preserves the closing, and the linear term of a character at identity vanishes. Supports travelling round the period can alternatively be bounded by $C e^{-cP}$ in this estimate.

The terminal near-identity lower mass after the common extensive subtraction is at least $\exp(-C P^4\log(2+X_l))$ with $X_l$ the terminal strength, by restricting all links to a ball of radius $c/\sqrt{X_l}$. On passing fields the ordinary scalar cost is bounded by $CP^4$. Thus one can restrict to $X_l\sum_p\|1-U_p\|^2\le C'P^4\log(2+X_l)$ by the [classical comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193), with arbitrarily large polynomial saving by increasing $C'$. Failure terms in either integral have absolute mass at most $\exp(CP^4-cX_l)$ by the reserved failure price. The [strength bounds](MICROSCOPIC_WILSON_LOCALISATION.md#L103) give (7).

Use a transverse shift by a fine lattice vector, keeping the entire fine circuit fixed up to the equivalent common translation. End connectors on the changed grids cancel internally. The bare expectations are unchanged by translation, so (7) controls the change of each log divisor in the alternating ratio. This proves the centring assertion. The finitely many small $l$ can instead be treated by omitting a fixed finite prefix of coarser terms and starting at a sufficiently fine endpoint of the same seam.

### The local comparison of four pairs

On the centred grid use (2) first for $j\ge l+C\log(2+l)$. At each such $j$ the two arms have identical horizontal restarts over $[0,a_j]$ at level
$$
                  j+p,\qquad
                  p=\left\lfloor\frac9{20}\log_M(2+j)\right\rfloor .
$$
Indeed the common microscopic endpoint differs from the unrounded one by $O(h_K)$. When $j+p<N$ the rounding margin at that restart is a fixed fraction of $a_{j+p}$ and the variation in (2) is $o(a_{j+p})$. Omit the final $O(\log(2+N))$ levels, if necessary, to keep $j+p<N$. Their total charge by the individual bound is at most $C[\log(2+N)]^C/(1+N)$. This keeps microscopic ties out of the restart assertion. The initial $O(\log(2+l))$ untested levels cost at most $C[\log(2+l)]^C/(1+l)$ by the same bound.

A first difference of two arbitrary restarted inputs would give only one contraction factor. We use the mixed difference. On the preimage of the two $j$-bins there are two colours of slots, left and right. Here a colour is only a label for the side of the join. In the four divided input lists at $j+p$, the deterministic singleton reference on a side depends only on that arm. The part of the correction log with slots on only one side has the same property by the whole-bin selection rule. The remaining records use slots on both sides. Their sum in the **total** weighted norm is $O(\theta_j)$, where the total norm uses the sum of the record bounds once per record instead of the supremum of a sum at one slot. For mixed failure records use the analogous total sum with their failure price. Decrease the support exponents by a fixed small fraction to see this. A connected record from a slot at longitudinal distance $u$ from the join to the other side spends at least $cu-C$ in support size, in current units. There are a bounded number of slots per unit of $u$, and their exponential tails sum. Nontrivial winding around the smaller quotient costs at least this same lower bound up to fixed constants. Thus no factor $M^p$ occurs. The incident error estimate is $O(\theta_j)$ by the marked source at every step of the fine prefix.

Interpolate the four lists by the bilinear interpolation on the unit square in two real parameters, using the same index sets with absent records zero. Each one-variable derivative is controlled in incidence norm, and the mixed derivative is supported on records with both colours. The enlarged coefficient balls and the linear jet conditions are preserved by convexity. The iterated lists can be differentiated as in [the comparison on larger balls](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397). Physical identities are required only at the four corners. The support in the two colours of a mixed derivative persists at every step by restriction to either arm. A term using no slot of one side cannot depend on the parameter of that side. This is also true of the numerical divisions on a selection and of the corrections to a mandatory list restricted to that selection.

### Contraction of a mixed variation

Here are the norm estimates for this interpolation. Use slightly reduced exponents for total sums, keeping the strict input and output reserves in [the marked ladder](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3242). In that ladder the loss $O(M^{-1})$ for the top derivative comes from the bound per old record
$$
       C_* M^{2h(Y)-2h(D)-2(1-h(D))}e^{-c|S|}                    \tag{8}
$$
and then summation over at most $M$ old choices at one new bin. Here $D$ is the old slot set, $Y$ the new one, $S$ the determining support and $h$ the long-set indicator. Formula (8) includes the subtraction of the flat scalar on short sets and the preparation, by [the derivative of packing](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3331). With a total sum on the input, sum (8) just once against each old occurrence. Each linear term fills exactly the bins hit by that occurrence. If $Y$ is short the power is $M^{-2}$. Otherwise $|S|\ge c'M$ gives the same bound. Thus the top derivative at the singleton reference has total-to-total norm at most $C M^{-2}$. The constant is independent of large $M$.

For clarity, all other uses of the total norm in this estimate need constants only at **fixed** $M$. One can obtain the required bounds from the same majorants by distinguishing the record varied in total norm. In a product of fillings and a connected sum, root at that occurrence, sum the other attached records by incidence and let its location vary last. The number of choices of an attachment is bounded by the size of its determining record times a fixed constant or by the summable row of the joining kernel in [the three connected sums](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3048). A power of that size is paid by the strict support slack. In the changes at failures keep the whole compensation with the failure price and the distinguished incidence. Its polynomial and exponential box costs are those of [the marked error estimate](MICROSCOPIC_WILSON_LOCALISATION.md#L61). No volume cost is paid for a term with no location fixed, since the distinguished record has nonempty slots. Equivalently, for a single normalised input record the reduced-exponent output can be summed by distance from its projected footprint. Every derivative term has a connected determining set reaching that footprint, with the old support before projection retained at its prescribed rate. The spare output exponent sums all rerootings. The same calculation with a second derivative in an incidence direction costs another fixed polynomial. The source derivatives retain the factor $C_M\theta_j$ by the one-mark estimate, on reducing the radii inside the larger balls. For products of two separate incidence variations that together contain both colours use the preceding exponential summation across the join, with the original exponents for the two inputs.

To spell out the recurrences, take the finite shift weights small enough that the lower deterministic shifts are bounded by $M^{-2}$ in the two weighted conventions. There are only finitely many lower shifts at fixed $M$. This is the [choice of ladder weights](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3374) with the minimum of the two required ratios. Increase the starting strength after choosing the weights. Use incidence for ordinary first derivatives and total for mixed derivatives. By the preceding top estimate and the $O(M^{-1})$ incidence estimate one can arrange, for sufficiently large fixed $M$ and then large $j$, that the incidence contraction is strictly less than $q_1=M^{-4/5}$ and the total contraction strictly less than $q_2=M^{-3/2}$. The changes of the deterministic derivative away from the reference are $O_M(\theta_j)$, since the undifferentiated remainder stays in that ball, and the source derivatives satisfy the same bound.

Write $s_t$ for the singleton reference and $w_t$ for the error lists, with $t$ now counting steps after the common horizontal restart grid. The mixed derivative of $s_t$ is zero. The first derivatives of $s_t,w_t$ satisfy respectively
$$
           \|\partial_a s_t\|_{\rm inc}\le C_M q_1^t,\qquad
           \|\partial_a w_t\|_{\rm inc}\le C_M\theta_j q_1^t .
$$
For the second bound the forcing from a change of reference costs $C_M\theta_j$ times that change, by differentiating the difference of the two ladder terms at their common background. The strict contraction slack sums the convolution. This is the same separation of the two estimates as in [the differentiated divisor proof](MICROSCOPIC_WILSON_CUTS.md#L78).

For $b_t=\|\partial_1\partial_2 w_t\|_{\rm tot}$ these bounds give
$$
           b_{t+1}\le q_2 b_t+C_M\theta_j q_1^{2t},
                           \qquad b_0\le C_M\theta_j .
$$
Indeed a mixed derivative on one input uses total contraction. With one first derivative on each of two inputs, a derivative on an error already has $\theta_j$. Two reference derivatives in the deterministic difference cost the size of the undifferentiated increment times the third derivative on a larger ball. That derivative is bounded by Cauchy with the same strict margins. Both reference derivatives on the source retain its $\theta_j$. These latter contributions are summed across the join as above. As $q_1^2<q_2$ we get $b_t\le C_M\theta_j q_2^t$.

At the numerical log factor the deterministic reference has constant value zero. The same differentiation bounds therefore give $C_M\theta_j q_2^{p-1}$ for its mixed derivative at the last step, uniformly on the square. Integrate over the square of parameters. Since $p=\lfloor(9/20)\log_M(2+j)\rfloor$, the summable bound for each alternating log is
$$
                    C_M \theta_j (2+j)^{-27/40}.
$$
Its tail from $l$ is $O((1+l)^{-\sigma})$. Include the initial and final omitted levels and the grid-centering error. This proves (6).

## A separated pair on a reflected array

Take an interval of length $w=a_l$ in $x$ and two paths in it. Assume their transverse positions stay within a box of side $C_0w$, and that the two projected tubes in the transverse plane have separation at least $c_0w$ for fixed $C_0,c_0>0$. The same hypothesis then holds under alternating reflection in the interval ends. We will only need the assertion for sufficiently late $l$ and for intervals with a fixed number of finer ordinary levels still available.

Use the transfer in $x$. For two forward lines in the tensor product of one representation and the conjugate, retain the two end indices at each face. A segment with its two incoming and two outgoing colour indices is an operator between the two face spaces tensored with the colour spaces. Include the usual half action on the two end faces. The endpoint sites may change from face to face. Multiplication and the cyclic trace contract the open indices in the original order. Reflection with conjugation gives the adjoint, since reversal in a unitary representation takes the matrix adjoint. Haar integration over the normal bonds implements the gauge projections or, equivalently, one can multiply the kernels on the raw face space. In particular with $p=R/w$ even the $p$-th power of the Schatten $p$-norm of this interval kernel is exactly the unnormalised integral of the repeated reflected pair with **ordinary** colour traces. Write $\mathcal B$ for that quantity divided by the empty integral and raised to $1/p$.

Choose a transverse width $v=C_1 w$, $C_1$ a sufficiently large power of $L$, fitting the two paths with margins at least $w$ in all three transverse coordinates, including Euclidean time. Place the transverse cell faces on the $w$ grid. Reflect in these directions on the full cube using trace Hölder successively. There are $(R/v)^3$ copies of the pair of winding paths. No colour index crosses a transverse reflection face. The upper bound for $\mathcal B$ is now the $(p(R/v)^3)$-th root of the normalised full array with unnormalised traces. The array is invariant under alternating reflection and conjugation in every cell face, including the through-index rule in $x$.

For this paragraph suppose $l$ large enough for the following sides to divide the original periods. Shorten the full array to a periodic box with side counts in the array cells
$$
           n_x\asymp (1+l)^{0.55},\qquad
           n_\perp\asymp (1+l)^{0.14}
$$
in $x$ and in each of the other three directions respectively. Use counts of the form twice a power of $L$ dividing the original even counts, rounding by a fixed factor. Write $J=n_x n_\perp^3\asymp (1+l)^{0.97}$. For the unnormalised array its log per cell can only increase under shortening. Indeed in the direction being shortened pair successive interval kernels with their adjoints. Monotonicity of the Schatten norms proves the assertion with the remaining periods fixed. If the other periods include the winding direction, the colour traces there close inside the kernel. If the direction being shortened is $x$, keep **all** through colour indices in that face space. In particular a change of $n_x$ has not introduced a normalising trace at each cut.

Restoring the empty partition functions costs, per array cell, at most
$$
                    C\,\frac{\log(2+l)}{n_\perp^4}.              \tag{9}
$$
To see this write $p_K$ for the log of the empty partition function divided by physical volume. Its monotonicity in each side bounds the pressure loss by that for the cube of the shortest side. Compare this cube to side $R$ by successive factors of $L$. For a cube of side $s$ in this chain,
$$
                s^4(p_K(s)-p_K(Ls))\le C\log(2+l).
$$
Indeed take the straight construction on both cubes with a common compatible stop of side count between two fixed sufficiently large constants. The shortest possible stopping mesh here can be chosen above the microscopic end since $s\ge n_\perp v$ at large $l$. Both reduced log masses are $O(1+\log(2+X))$ by the [fixed quotient bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2249), including compact ranges by the small passing ball. The common cover constant cancels and $X\le C(1+l)$ by bounded increments and the fixed terminal bound. For the finitely many largest physical sides use one sufficiently fine common fixed stop. Sum the geometric series in $s^{-4}$ and multiply by $w v^3$ to obtain (9).

On the shortened box stop a fixed number $c$ of grids finer than $a_l$, with $M^{-c}$ small enough for the required separation. The number of sites $V$ and total number of slots are $O(J)$, and $V\log(2+X)=o(X)$ by the strength estimate, with $X$ the output strength. Work with normalised traces for the moment. On a passing field the deterministic background on each slot is a unitary transport. In the coefficient of all slots in the marked exponential, choose the nonbackground records first. All remaining positions have just their singleton fillings. Thus the sum of the absolute bounds is at most $\exp(C\theta_l J)$, since the total incidence of the perturbing records is at most $C\theta_l$ times the number of slots. The scalar body multiplies this bound exactly. It is the physical positive density on passing fields. The deterministic assertion is for the summed singleton on the physical weak diagonal. It does not follow from the norm of an individual support term.

On fields with failures, keep one spare failure weight and use the absolute exponential of all other scalar and marked bounds. After removing the common volume constant this costs at most $\exp(C V+C J-c'X)$. The empty reduced mass is at least $\exp(-C V\log(2+X))$ by the same small ball as in (7). This proof is uniform in these boxes. The absolute incidence bounds are independent of the period, the shortest period exceeds the fold sizes, and no constant depending on an aspect ratio from a whole-quotient fold is needed. The failure error therefore tends to zero faster than every negative power of $l$. The comparison on the shortened array gives, after its $J$-th root, a factor at most $\exp(C\theta_l)$ in addition to its straight divisors. Passing back to ordinary traces costs $\exp(2\log(\dim\pi)/n_x)$ since there are just two winding traces per transverse array cell. This count explains the use of different longitudinal and transverse sizes.

The covering histories on the two boxes agree. The log cost of replacing all individual factors by those on the larger period, per cell, is at most
$$
                C\sum_{i\ge0} M^i e^{-c' M^i n_\perp}
$$
by [the local period comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397). All reflected copies have the same individual and internal-join factors up to orientation and conjugation. This uses the coordinate symmetries of the straight rules, with ties reflected together with each word. Thus the upper bound on $\log\mathcal B$ consists of the log divisors for the two original pieces on the levels $j\ge l+c$, with **half** the two reflected joins at the two ends per piece, plus
$$
      C\left(\theta_l+\frac{\log(2+l)}{n_\perp^4}
                         +\frac{1}{n_x}\right)
                      \le C'(1+l)^{-\sigma}.                     \tag{10}
$$
All constants can depend on the separation ratios. Initial bounded $l$ require only a fixed estimate by the same comparison with a fixed stop on the full cube. If $l+c$ is beyond the last available output, use the direct bound $\mathcal B\le(\dim\pi)^{2/p}$ by unitarity. The remaining fine divisions on a piece cost $O(\theta_l)$ in this case since there are a bounded number of slots there.

## Summing the reflected estimates

Make the support radius of the law no larger than $a_0/10$. For two graphs $f,g$ partition $x$ starting with length $a_0$. Stop a cell of size $a_l$ the first time the minimum of $|f-g|$ on it is at least $a_l$. Subdivide otherwise, stopping in any case at $l=N-1$. Denote the partition by $\mathcal P$. On separated leaves the transverse tubes are separated by a fixed multiple of $a_l$ since the Lipschitz constants are small. On every leaf the maximum distance is at most $C M a_l$ by the parent test. Neighbouring leaves have levels differing by a bounded number. In fact the distance at a shared endpoint is at least the larger separated cell length and at most $CM$ times the smaller length by its parent. This also covers a final unseparated leaf.

Apply cyclic trace Hölder in $x$ with exponents $R/|I|$ for $I\in\mathcal P$. Their reciprocals sum to one. In the original cyclic trace the single normalisation by $(\dim\pi)^2$ is harmless. The product of the bounds for $\mathcal B$ now controls the two-copy expectation. Subtract the complete original log divisors. At each level and in each bin internal to a leaf below its comparison stop the factors are identical. At every interface the fine-end difference is half the alternating sum of Lemma 2 on each path. Where the two comparison stops differ only a bounded number of levels intervene. The cost there is $C\theta_l$ per leaf of level $l$. For completeness, the omitted coarser bins above the partition form its subdivision tree. Their total cost, including their incident joins, is at most $C\sum_{I\in\mathcal P}(1+l(I))^{-\sigma}$. To see this distribute each internal bin cost equally among its children and keep distributing until reaching leaves. A leaf gets a geometric sum $\sum_{k\le l}M^{k-l}\theta_k\le C\theta_l$. The finitely many levels immediately below each leaf that precede the comparison stop have bounded slot count per leaf. This accounting yields
$$
  \left|\mathbb E_K
             \frac{W_K(f)\overline{W_K(g)}}{D_K(f)D_K(g)}\right|
     \leq \exp\left(C+C\sum_{I\in\mathcal P}
                                  (1+l(I))^{-\sigma}\right).
                                                                    \tag{11}
$$
The estimate includes microscopically identical or touching words, since final small leaves need no separation.

The sum in (11) is at most
$$
       C\sum_{l\ge0}\frac{(1+l)^{-\sigma}}{a_l}
                   \int_0^R{\bf1}_{\{|f-g|\le CM a_l\}}\,dx .
$$
For each sufficiently large $l$ choose $j$ with $r_j\ge a_l>r_{j+1}$. Then $j=l-O(\log(2+l))$, $r_j\le C_M a_l$, and each $j$ is used a bounded number of times. Thus (3) bounds the integral of (11) uniformly in the cutoff. Fubini with the two independent graph choices proves (1). $\square$

## The limiting multiplier

Take one of the simultaneous full transfer extractions and the thermal face representation at time $R$ in [the time-face construction](CONTINUUM_BUBBLE.md#L6042). Denote its measure by $\mu$. The squared norm in (1) is the thermal second moment of the multiplication operator at the cutoff. There is $Y_\delta\in L^2(\mu)$ with these limiting matrix elements between any fixed retained energy levels. Indeed clip $Y_K$ in modulus at $T$. The compressions are multipliers supported in any slightly larger tube, in the sense of the corresponding multiplication sigma field. Their second norms are bounded by (1), by the weighted coordinate law or by testing against bounded continuous functions of finitely many face coordinates. Take a weak second-norm limit along $T\to\infty$. On each pair of fixed levels the clipping error costs at most $C_{ij}/T$ by the common second moment and the pointwise bounds on the thermal coordinates $e_{i,K}=v_{i,K}/\sqrt{p_{i,K}}$. The products of limiting basis functions are total in first norm and in testing these second-norm limits. More explicitly, if all pairings of a second-norm difference against $e_i e_j$ vanish, its product with each bounded $e_i$ is zero by completeness in $j$, and $\sum p_i e_i^2=1$. This proves uniqueness. The multiplication operator is closed on its maximal domain, contains the finite energy span in its domain, and is affiliated with the tube multiplication algebra by weak closedness of its second-norm subspace.

### Recovery between positive heats

Use a straight winding at the centre of the tube as the reference with **the same fixed auxiliary stop**. Call its limiting form $W_0$. As $\delta\downarrow0$ one has, for $a,b>0$ and $T(s)=e^{-sH_R}$,
$$
           \|T(a)(Y_\delta-W_0)T(b)\|_2\longrightarrow0 .         \tag{12}
$$
Here the subscript is Hilbert–Schmidt norm. We give details because (1) need not be uniform in $\delta$.

First choose a narrow interval in time of width $R/(2L^k)$ with the insertion at a compatible interior position and with both margins smaller than $a,b$. Enlarge $k$ if necessary and use a finer common stop for the reflected list. The alternating reflections have fixed positive separation in time. The divided product bound on that fixed geometry and the bounded change of finitely many terminal levels give a uniform interval norm by [the reflected interval inequality](FINITE_VOLUME_MASS_GAP.tex#L168). In this application the bound on the repeated array is from the straight comparison of the graph slots. A shift or reflection of the fine inputs is accompanied by its transported subdivision choices. By choosing the interval positions and the finer grid compatibly, all finer divisions agree up to reflection. If alignment is only on a finer grid than $a_0$, the remaining fixed number of levels has a bounded cost. The spare heats give uniform Hilbert–Schmidt tails on bounded-energy truncation, using the shorter empty traces. This step also applies to the limiting matrix elements of $Y_\delta$ by the preceding paragraph.

To identify the matrix elements, one can first use a time circle of length $R$ and two strictly positive compatible gaps. Choose them and a common stop so the translated copies align on every grid through the stop. In the reflected formula for the squared Hilbert–Schmidt difference, the two graph copies lie on different time faces, a fixed positive distance apart. At any fixed number $k$ of ordinary grids before the stop, all their transverse endpoints agree with the straight ones when $\delta$ is sufficiently small. Use identical bare restart words there. All ensuing geometries, choices and scalar histories then coincide. The [two-input estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3395) bounds the difference of the divided expectations by $C q^k$ with $q<1$. This refers to the ratios with each input's **own** earlier divisors. The reference is at an exact transverse lattice site on all the fixed grids. If a choice of tie on a finer grid changes, the restart argument is unchanged. Thus the four terms of the squared difference cancel in the iterated limits, first $K$, then $\delta$, then $k$. With $a+b=R/2$ this proves (12) for an aligned pair, hence convergence of each energy matrix element by division by the two fixed heat weights. The uniform tails just established prove (12) for all positive $a,b$.

If the representation has nontrivial central character and the winding comparison of [Proposition 15 of the factoriality note](FACTORIALITY_4D.md#the-electric-twist-and-the-two-orders-of-limits) applies, $Y_\delta$ is nonconstant for all sufficiently small $\delta$. Indeed the positive separated pair there gives a nonzero energy matrix element for the straight insertion with its physical division. The ratio of the auxiliary divisor to the physical one is bounded by [the straight circuit comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L681), so the same separated pair has a positive lower bound with the auxiliary division. The fixed-interval bounds and tails exclude loss at diverging energies. By (12) the averaged reading is nonzero for small $\delta$. Every path has the same winding, so its multiplier transforms by that nontrivial character. A scalar cannot do so. This assertion concerns arbitrary allowed representations with that character, without a rank restriction on the group.

The winding case uses the topology of the spatial section. This proof does not show that a set of such multipliers exhausts the time face, and (12) does not assert a time-zero limit as the distribution narrows to one path. In particular (1) alone does not identify a double-cone algebra.

## Contractible rectangles

The time-zero construction also applies to a native spatial rectangle. We give the changes to the argument, since the turns prevent one from using a single transfer direction for the whole contour.

**Theorem 3.** Let $C$ be a fixed native spatial rectangle with a positive margin in the torus and take a sufficiently fine straight stop respecting its vertices. For every sufficiently small $\delta>0$ there is a law of closed paths in its spatial $\delta$-neighbourhood, with the four original longitudinal side lengths, for which (1) and (12) hold with the straight auxiliary division on each realisation. If the original divided rectangle has a nonzero matrix element between distinct energy levels, the limiting multiplier is nonconstant for sufficiently small $\delta$. This includes the small squares with a vacuum excitation in [the square comparison](FINITE_VOLUME_MASS_GAP.tex#L180), using the [comparison of physical and auxiliary divisions](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L681).

### The four sides

Take the rectangle parallel to the $x,y$ axes with $z$ its other spatial coordinate. Put all four corners at one common random height $z_0$ with bounded density supported in a small interval about the original height. On each side independently add the two transverse series in the proof of Theorem 1, using the corresponding longitudinal parameter. Omit the random translation in that proof. Use the two grids on the side with the first grid aligned to its endpoints. On the second grid omit the functions whose intervals meet the open exterior of the side. One may still generate their variables in defining the bounded multiplier products for their descendants. The side endpoints are then fixed at the chosen height. In the derivative bound the retained levels along a point are still a terminal portion, since the shifted grids are nested. Use a deterministic slope bound smaller than $1/(1000 M^2)$ by scaling the series. The support widths and the height interval can be taken smaller than $a_0/100$. The arms stay disjoint apart from their own endpoints, by the slope bound at a turn and fixed separation of opposite arms. On the microscopic grid round the common endpoints identically. The longitudinal portions have their transverse steps strictly inside their elementary parameter intervals, as before. All slot and reflection arguments allow any redundant bounded backtracking at the microscopic turn, since these are matrix words with the same bond variables and the first connectors have bounded length.

The flattening estimate (2) is unchanged. In the reflected join calculation omit a bounded number of levels if necessary to ensure the test arms lie on one original side. Given two path choices put $D_0=|z_0-z'_0|$ and $J_0=1+\max(0,\log_M(a_0/D_0))$ for $D_0>0$. The coincidence event has probability zero. The tail of $J_0$ is exponentially small. We claim the conditional exponential bound of (3) on a side, with the other path fixed, at cost at most
$$
                   C_p\exp\big(C_p(1+J_0)^\nu\big)
                      \qquad\text{for some }\nu<1 .              \tag{13}
$$
All constants may depend on the fixed law and the exponent of the moment.

For this claim take the first path with its height fixed. At depth $h$ the only change to (5) comes from the two extreme intervals touching the side endpoints. In the others a shifted interval of length $\le a_h$ used at a test point stays within the side. In each extreme interval order the points by increasing distance $u$ from the endpoint. For the first point choose the largest available grid length below $u$, if there is one. For subsequent points use the preceding gap, which is at most $u$. The one-dimensional part of (4) still applies. For the first integration use
$$
              \int_0^{a_h}\min(1,C a_j/u)\,\frac{du}{a_j}
                              \le C'(1+j-h).
$$
As before, take the integrand to be one when the available lengths are too large. Moreover the whole interval contributes zero unless $D_0\le C a_h$, by the slope bound on the two graphs, including the truncated first graph, and their fixed endpoints. Hence (5) acquires an additional exponent
$$
                      C t (1+l){\bf1}_{\{D_0\le C a_h\}} .
$$
The moment and colouring argument is otherwise identical.

In a residue class of the $k$-th block of indices the backward recursion pays the extra term only at steps reaching $h\le J_0+C'$. For blocks with $2^k\le4(J_0+C'+1)$ bound the number of such steps by $1+2^{k+1}/l_k$. Below the first active index a geometric decrease of the coefficient costs only a fixed multiple of the last step. For larger $k$ the coefficient has been halved at least $\lfloor 2^{k-1}/l_k\rfloor-1$ times before such a step can occur, up to fixed initial indices. After Hölder the weights cancel against the increased coefficients in these log bounds. Summing the first set of blocks over the $l_k$ residues costs at most
$$
            C_p\sum_{2^k\le4(J_0+C'+1)}
                       (1+k)^2 2^{k(1-\sigma+\gamma)} .
$$
The second set has bounded total cost. This proves (13) for any fixed $\nu$ strictly between $1-\sigma+\gamma$ and one. The moment needed for all four sides follows by Hölder and the exponential tail of $J_0$. In particular no uniform estimate conditional on two exactly equal endpoint heights is assumed.

### Subdividing through the turns

We detail the reflection procedure for pieces with endpoints on different faces. For a rectangular cell with side lengths dividing the periods in even counts, keep all colour indices of the paths that enter or leave the cell. Form the full array by alternating reflections and adjoints, contracting matching indices. Use ordinary traces on the resulting closed cycles. Take the root of the normalised expectation with degree the number of copies. This number is nonnegative by the last reflection. If the cell is split into intervals in one direction, each of length dividing the period in even counts, its root is bounded by the product of the roots on the pieces. In fact in the full array use trace Hölder in that direction. The transfer between two consecutive cuts has its two lists of open indices on the corresponding faces. Their numbers may differ. The other directions have already been glued periodically, and closed cycles entirely in an interval contribute their ordinary trace there. Using the exponent period divided by interval length gives the repeated reflected interval with its open indices paired. The multiplicity of copies of each original interval gives exactly the root asserted. This proof also starts from a single cyclic array by taking the absolute value in the first Hölder inequality. An empty cell has root one. We use only cuts avoiding the turns and crossing a path transversely. The simultaneous subdivisions can be made successively in the coordinate directions.

Choose $\lambda=(M-1)/(2M)$. About each of the four projected corners use an $x,y$ square of side $a_0$ with coordinate ranges $[-\lambda a_0,(1-\lambda)a_0]$ relative to it. Choose the fixed stop sufficiently small compared to all side lengths and exterior clearances. The remaining coordinate ranges can be tiled by intervals of size $a_1$. This partitions the torus into the four corner columns, ordinary through pieces and empty columns. At this stage leave the other spatial coordinate and time uncut.

In a corner column of side $a_j$ continue subdividing if $D_0<a_j$, provided the two next ordinary grids are available. Use the same placement about the original vertex with coordinate ranges $[-\lambda a_{j+1},(1-\lambda)a_{j+1}]$ there, subdividing both leftovers on each axis into intervals of length $a_{j+2}$. The endpoints are aligned because $\lambda M$ is an integer. The two outgoing arms are entirely in the respective middle transverse ranges by the small slope condition. Thus the subdivision gives one smaller corner, at most $C_M$ through pieces and empty columns. The rounding on the first mesh preserves the strict clearances on stopping a fixed additional number of levels before the microscopic input if necessary. We may take this fixed allowance throughout. All indicated side counts are even. Each through piece has the longitudinal endpoints of its current mesh and can be subdivided by its own stopping rule as in (11).

Here are the costs in this subdivision.

* In a through piece both copies are in a common transverse box of side at most $C_M$ times the longitudinal length at its first subdivision. In the normal spatial coordinate this follows from $D_0<a_j$ at a subdivided corner and the slope bound. Along the other coordinate in the plane the two copies have a fixed clearance in the inherited transverse range. The separated-leaf proof (9)–(10) applies inside this range. In detail one may choose different fixed powers of $L$ for the three transverse widths. For a transverse direction already cut at a face, keep that interval if its width is comparable to the required leaf width. Otherwise choose a subinterval of size a fixed power of $L$ times the leaf width enclosing the paths with margins, and tile the exterior by empty cells. The inherited range at the first through piece has width $M$ times its length and both paths lie within its middle portion. Later smaller longitudinal leaves stay in that middle portion. Transverse cuts can be placed on a fixed finer grid, subdividing any leftovers on that grid. Only the constants in (9)–(10) change.
* On a final corner of side $a_j$ with $D_0\geq a_j$, the copies are separated in $z$ by a fixed fraction of $a_j$. The preceding test gives $D_0\leq M a_j$ unless $j=0$, when the original height range suffices. In the reflected array each arc joins the two outgoing faces. Four reflected arcs close a circuit. The circuits of the same copy in different reflected cells have nonincident parts separated by a fixed fraction of $a_j$, except for consecutive arms at a turn. This follows by first considering the two straight rays and their coordinate reflections. The distances of the vertex to the faces are between $a_j/3$ and $2a_j/3$, and the transverse departures from each ray are at most $a_j/(1000M^2)$ plus rounding. At a turn two rays separate linearly. The stop a fixed number of levels finer and the shortened array comparison therefore apply, with the same close-to-unit background estimate. The ordinary trace can now cost a fixed dimension per circuit, hence a bounded log charge for this final corner. If the microscopic stopping rule intervenes first, bound directly by unitarity with a bounded number of remaining finer divisions.
* The true turn of the path is inside the final corner, where its fine join factors occur on both sides of the comparison. The new joins are only on the ordinary arms. For a corner stopping at $a_j$, its outgoing endpoints are on grid $j+1$. One may start its comparison a fixed number of levels later since the original lengths to the vertex are integer multiples of $a_{j+1}$. A neighbouring through leaf at its endpoint has comparable size within a fixed factor. Indeed if stopping was by height, the distance there is bounded below by a fixed multiple of $a_j$ by the slope bound. If stopping was by the microscopic rule there are only a bounded number of lower levels. Other adjacent through leaves have comparable sizes by the parent test, since the distance at the start of a through piece is at most $C_M$ times its length. Apply (6) on the arms. The initial and final bounded differences of levels cost $C\theta_j$ per corresponding leaf or a constant at a final turn. On each original side regard the part in a final corner of size $a_j$ as at most $M$ terminal intervals of length $a_{j+1}$ for the coarse-bin count. The geometric distribution of parent costs in (11) applies again.

Thus the total charge beyond the four through-side sums in (11) is bounded by a fixed constant plus $C_M\sum_{j\le J_0+C_M}(1+j)^{-\sigma}$. For the through-side sums use (13) in place of (3). The integral over the two heights is finite since every power of $J_0$ in these log bounds is strictly less than one. This proves (1) for the rectangle on a single time face.

For (12) use the two heat-separated copies as before. At a fixed restart, endpoint positions on the two side grids converge to those of the native rectangle as the transverse range shrinks. Use the ordinary straight words for these positions. The endpoints at a true turn are the same for both incident edges. On the weak reference the first connectors and any subdivision choices cancel internally. The contraction therefore gives the same convergence as in the winding argument. At the straight reference the auxiliary divisor may differ from the physical one. For the excitation assertion use the bound on its ratio to the physical divisor and the nonzero physical transition, as in the proof following (12). This proves Theorem 3. $\square$

These results produce spatially supported time-zero multipliers in the complete finite-period extraction, including multipliers in arbitrarily thin neighbourhoods of a contractible contour. The second moment is in the thermal face law. It is not a bound on the form energy of the multiplier. Also, the approximating paths need not be native loops of a single fixed class in the reconstructed net. No equality of the multiplication algebra with a Wilson double-cone algebra is used or inferred.
