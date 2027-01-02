# Common centres for spatial Wilson lists and point fields

The [ordered expansion](OPE_FILTERED_PRODUCTS.md) retains the spatial arguments of all the inputs. Here we also translate the spatial centres. For a Wilson insertion this keeps the entire fixed contour relative to its centre. In particular the size of the assigned region can be specified without including the distances between the original centres.

## 1. Separated time planes

Use an interval of width $\ell$ and the joint representation of [the common-time construction](OPE_FILTERED_PRODUCTS.md#1-input-and-statement). Each entry $A_i$ is a spatial Wilson list allowed in I, or an ordinary polynomial label. A list in one plane may consist of any finite number of mutually disjoint admissible loops. Take the actual numerical divisions for that list. Fix a spatial origin for each entry. Write $\mathbf x_i$ for the placement of that origin at time $s_i$, with $0<s_1<\cdots<s_m<\ell$. Choose $r_i$ so that the Wilson list about its own origin lies in the open spatial ball of radius $r_i$. Use $r_i=0$ for a point.

Choose a single output centre $(a,\mathbf y)$ in the interval. Choose fixed reference times $a=a_1<\cdots<a_m<\ell$ and put all the reference spatial origins at $\mathbf y$. There are common-time forms $Y_n$ with inputs at those spatial origins and
$$
 \left\|X_\ell-T(a)Y_nT(\ell-a)\right\|
                 \leq C e^{-c n^{1/32}}\; .
 \tag{1}
$$
The formula is [equation (8) of the position argument](OPE_FILTERED_SPATIAL.md#4-the-output-formula) with derivatives of Wilson entries interpreted as derivatives of translations. Constants can be chosen uniformly for fixed input shapes and labels, bounded displacements and times in a compact subset of the open ordered simplex. For $m=1$ omit all filters and use the interpolation polynomial alone.

After real time smearing with a compact Gevrey test $\chi$, the graph of each output is affiliated to the algebra of the inputs in every open region containing
$$
 \bigcup_{\tau\in\operatorname{supp}\chi}
    \big((\tau,\mathbf y)+\overline O_{2r}\big)\;,\qquad
 r=\max_i r_i\; ,
 \tag{2}
$$
where $\overline O_{2r}=\{(t,\mathbf x)\mid |t|+|\mathbf x|\leq2r\}$ and the zero-radius case denotes a point. This uses exactly the factor two in [I, lines 1320–1325](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1320). Use I's graph algebra for pure Wilson inputs and the join with the polynomial graph algebra for mixed ones. In particular for a family of scaled spatial templates one may take $r$ proportional to the largest template size. No uniformity of the error constants as the templates or gaps shrink is asserted.

## 2. Proof of the estimate

Follow the straight path from $(a_i,\mathbf y)$ to $(s_i,\mathbf x_i)$ in each slot. All time gaps and end margins on this path have a common strictly positive lower bound. To see norm holomorphy in a neighbourhood, take a fixed sufficiently small $\epsilon>0$ out of the margins on both sides of each insertion. At each reference spatial origin use its bounded $B_\epsilon(A_i)$. For real displacement $\mathbf u_i$ from that origin the interval is conjugated by $e^{i\mathbf u_i\cdot\mathbf P}$. Move these translations into the adjoining free transfers. The spatial arguments of the latter in order are
$$
 \mathbf u_1,\quad \mathbf u_2-\mathbf u_1,\quad\ldots,\quad
                \mathbf u_m-\mathbf u_{m-1},\quad -\mathbf u_m\; .
$$
A transfer of residual complex width $q$ and complex displacement $\mathbf u$ is $e^{-qH+i\mathbf u\cdot\mathbf P}$. It is bounded and norm holomorphic for $\operatorname{Re}q>|\operatorname{Im}\mathbf u|$ by the [forward cone bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1134). Indeed on compact subsets a spare positive heat factor absorbs every first and second derivative of the exponential uniformly over the joint spectrum. These strict inequalities hold on a common complex neighbourhood of the path. No analyticity in the shape of a loop enters.

For a Wilson entry define its directional derivative with velocity $(v^0,\mathbf v)$ by the operation
$$
 C\longmapsto -v^0(HC-CH)+i(\mathbf v\cdot\mathbf P\,C-C\,\mathbf v\cdot\mathbf P)
 \tag{3}
$$
on its bounded energy blocks. This is the derivative obtained by differentiating the free transfers with that entry alone displaced. Every iterate has the estimate [of the position argument, equation (7)](OPE_FILTERED_SPATIAL.md#3-the-cost-of-differentiating-a-block). Differentiation and the chain sum commute at the reference positions by the spare heat margins. Thus the interpolation formula (5) of that note and its proof of the derivative cost apply also to these lists. The bound $\exp(C(1+j+k)^{4/5})$ on the undifferentiated blocks follows from [I's width estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1276). The scalar gap estimate now gives (1) exactly as for points. This argument keeps the shape, orientation, representation and numerical division of every loop.

## 3. Localisation of the derivatives

For a spatial derivative of a Wilson entry use real translation differences of that entry. On a fixed pair of bands each difference quotient converges in norm to the spatial commutator in (3). Its norm is bounded by $(j+k+2)$ times the original block norm for a unit direction, by integrating the commutator along the real translation segment. For iterated differences multiply these bounds. For a time derivative in (3) the multiplier is $-(E_{\rm out}-E_{\rm in})$. With $\widehat g(z)=\int g(t)e^{itz}\,dt$ it is realised on the real time test by $-i g'$. Neither operation requires the graph of an unsmeared field.

Use the approximants in [the graph proof, Section 3](OPE_FILTERED_LOCALITY.md#3-approximation-with-small-support-in-every-time-variable) with these additional test derivatives and spatial differences in the relevant slots. At fixed Taylor cutoff and real time mollification remove the difference steps first. The uniform polynomial costs just proved are summable against the Gevrey bounds in that proof, on the common domain for the operators and adjoints. At each fixed output order the same polynomial costs are absorbed in both subsequent limits, first the filter series and then the mollification. For any open set containing (2), small spatial shifts, the time mollifiers and small common time translations all fit within the positive remaining margin. The weak commutation identity holds before taking any limits since the approximants use only products of the original smeared fields in that region. Passing through these limits and applying [I's graph criterion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1334) proves the assertion. $\square$

## 4. Coincident time planes and the choice of radius

For purely spatial Wilson inputs at distinct Euclidean positions with some equal times, one may group each time plane into a single spatial list. This gives (1) with $r$ measured for the **whole list in each plane**. There is also an approximation with the radii of the individual contours even for such ties. The following argument gives convergence without the rate in (1) as a function of the derivative degree.

Separate the tied times by arbitrarily small displacements preserving disjointness. The interval operators converge in norm. Indeed place each group of tied times in a fixed short slab with spatial room, as in [the array estimate (2)](OPE_FILTERED_SPATIAL.md#1-analyticity-in-interval-operator-norm). Use that estimate directly for the difference of the displaced and original Wilson lists. The finite array expands into finitely many terms with disjoint copies. By the fixed-period continuity of [I, line 732](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L732) its alternating sum tends to zero. Thus the root tends to zero. Products with the other fixed-width slabs preserve convergence.

The same reasoning covers ties between polynomials and fixed native spatial Wilson lists in P's mixed class. First move just the points to separate them in time from each other and from the Wilson planes. In the array use [the mixed replacement and continuity argument](OPE_YM4.md#8-operator-interpretation-with-a-positive-time-margin), with the Wilson geometry fixed. At this stage one may keep each Wilson plane as a single entry. To use individual contour radii instead, keep these displaced polynomial times fixed while splitting the remaining Wilson ties inside smaller vacant intervals, using the pure Wilson estimate just proved. This order avoids needing a uniform modulus of mixed continuity as two different time margins disappear.

For each $k$ choose the displacements making the total error at most $2^{-k-1}$ in the fixed interval, and then choose an order in (1) giving a further error at most $2^{-k-1}$. Keep the same output centre at every stage. Consecutive differences are absolutely summable in interval operator norm and each term has the assignment (2). These choices require no exterior states. They give no relation between $k$ and that order. In all cases the localisation concerns the individual smeared outputs. The heat-regularised norm limit need not be a bounded element of the algebra in (2).

Contours of nonzero temporal extent are outside this spatial translation argument. [The gap expansion for bounded intervals](OPE_FILTERED_PRODUCTS.md#4-transport-of-the-scalar-approximation) still applies between ordered groups of such contours. Neither result replaces a Wilson contour of fixed size by one ordinary polynomial field.
