# Two sets of determining data in the Core

This estimate is for the Wilson action of the actual constrained minimum in [Core, The Background Field](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6937). It uses the simultaneous sequence of domains. The scale convention is Core's, with zero the finest scale.

Fix the sequence, its support and a regular chart of that theorem, including the support version when needed. Write $V_B=e^{iB}V_0$ in its data coordinates, $U(B)$ for the minimum and
$$
        A_\lambda(B)=\sum_p\lambda_p\bigl[1-\operatorname{tr}
                                     \operatorname{Re}U(B)(\partial p)\bigr]
$$
for fixed plaquette weights. Let $E,F$ be disjoint sets of positive determining bonds and use their starting sites to measure distances. Put $D=d(E,F)$ in the [weighted distance](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L507). Take data increments $b,e$ on $E,F$ with the four corners in the chart, using the sup norm of the Lie algebra coordinates. For $RM$ large enough for the summation lemma with the exponents below,
$$
 \left|\Delta_b\Delta_e A_\lambda(B)\right|
   \le C\|\lambda\|_\infty\,\sqrt{\|b\|_\infty\|e\|_\infty}\,
                       \min(|E|,|F|)\,e^{-\delta_2 D/8}.             \tag{1}
$$
In particular there is no area factor from $E$ when $F$ has bounded cardinality. For layers differing by at least $q$ replace $D$ by $RM(q-1)_+$. The estimate also gives a spatial bound from the actual metric when the layer numbers agree.

### Proof

Use the representative $e^{ia_0\mathcal H}U_0$ throughout. The change to axial gauge cancels exactly in each plaquette trace. For a fine base site in $\Delta(y)$, $y\in\Gamma_j$, put $t=a_0/a_j$. For the derivative $K$ along $b$ the theorem gives, on this plaquette,
$$
  a_0|K|\le Ct\, h_y,\quad a_0^2|\nabla_{U_0}K|\le Ct^2 h_y,\qquad
  h_y=\|b\|_\infty\sum_{c\in E}e^{-\delta_2 d(y,c_-)} .
$$
The cells of neighbours have comparable mesh and bounded weighted distance by the separation of successive layer boundaries. The same two estimates hold for $\mathcal H$ with $h_y$ replaced by a constant, by integrating from the chart centre and summing over all determining bonds. The [support theorem](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7040) adds only the local diagonal term on the outermost fine bonds. The initial plaquette defect is $O(t^2)$ by regularity, using the next finer layer if the plaquette crosses an interface.

Transport the four edge increments to the starting frame of the $U_0$ plaquette, using reverse edges with the opposite sign and the corresponding transport. In the sum of terms linear in the increments the opposite edges pair to give covariant first differences, up to changing one transport by the initial plaquette, costing $O(t^3)$ for $\mathcal H$ in link units and $O(t^3 h_y)$ for $K$. The terms of degree at least two cost $O(t^2)$ and their derivatives $O(t^2h_y)$ by the exponential series. Thus the moved plaquette defect is $O(t^2)$ and its derivative is $O(t^2 h_y)$. The trace action on the real group is half the squared chord, in the trace normalisation of Core. Its derivative costs $O(t^4 h_y)$. There are at most $6t^{-4}$ positive plaquettes based in the cell. The cell derivative is therefore bounded by $C\|\lambda\|_\infty h_y$ at every point of either parallel segment. The bound accounts for the entire fine volume of the cell.

For a cell's mixed difference use twice the integrated first derivative bound along either side of the rectangle. Bound the smaller by the geometric mean, and use $\sqrt{\sum a_j}\le\sum\sqrt{a_j}$ for nonnegative summands. Up to the prefactor in (1) the sum to bound is
$$
        \sum_{c\in E,b'\in F}\sum_y
             e^{-(\delta_2/2)(d(c_-,y)+d(y,b'_-))}.
$$
The two-step [chain summation of Core](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L540) bounds the inner sum by $C e^{-\delta_2 d(c_-,b'_-)/4}$. Reserve half the exponent for $D$ and use the one-step summation over the larger set, allowing bounded bond multiplicity. This proves (1).

### Where it enters the density

In [the order-$n$ density](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12839), at fixed label and coupling recursion, the action and the explicit action counterterms in $\mathbf E_n$ combine exactly to $-g_0^{-2}A(U_n)$ by linearity in the plaquette weights. Thus for that part of the logarithm one can use (1) with $\|\lambda\|_\infty=g_0^{-2}$. This includes all orders of these counterterms.

At fixed intervening variables, (1) also bounds the change in the log odds between two coarse settings under any fine variation in the chart. Integrating that comparison with the same positive measure on the fine settings preserves the two extremal ratio bounds. This assertion alone does not allow the measure on the intervening variables to change with the two settings. The density additionally contains the regular sums, operation and boundary terms, cutoffs and the label measures. In particular the defining regions of [a step](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12912) are history-dependent. A prescribed sphere of observation does not force a specified layer separation in those regions.

### Removing the direct interaction before all remaining integrations

There is a uniform consequence for integration even if the intermediate fields have an arbitrary joint law with both endpoints. On a fixed regular chart write the data as $(x,y,z)$ for bonds in $E,F$ and the remainder, respectively. The variable $z$ may include the entire history index and the auxiliary variables. Use fixed reference entries $x_*,y_*$ in chart coordinates. Only the action at the reference entries is evaluated, with the same sequence of domains. One does not require that the history cutoffs pass at these artificial entries. Define
$$
 A^{\rm sep}(x,y,z)= A_\lambda(x,y_*,z)+A_\lambda(x_*,y,z)
                                -A_\lambda(x_*,y_*,z).
$$
Then $|A_\lambda-A^{\rm sep}|\le\epsilon$ with $\epsilon$ the right side of (1) using the chart diameter. All other factors can be kept at the realised entries. If $P$ is the positive law on the full integration space, replace its weight by $e^{A_\lambda-A^{\rm sep}}$ times that weight and normalise, giving $Q$. For every observation $\mathcal O$,
$$
        e^{-2\epsilon}\le
           \frac{dQ(\cdot\mid\mathcal O)}{dP(\cdot\mid\mathcal O)}
                       \le e^{2\epsilon}\qquad P\text{-almost surely}.
$$
Indeed the derivative is the multiplier divided by its conditional expectation. In particular a conditional covariance of two bounded packets of norms at most $M_0$ changes by at most $3 M_0^2(e^{2\epsilon}-1)$. This applies to singular observations by disintegration and uses no comparison of two different distributions of $z$. For a scalar packet the integrated optimal mean square prediction error is between $e^{-2\epsilon}$ and $e^{2\epsilon}$ times its previous value, by taking the infimum over the same predictors. The assertion survives a sum of positive label measures under a common bound on the replacement, including if the replacement is zero on the remaining labels. The positivity used here is that of [Core, The Densities of All Orders](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617) with the coupling recursion. No bound on the number of labels occurs.

A version without a prescribed layer gap uses an arbitrary list $F$ of retained bonds and a weighted radius $s$. Start those entries at zero in the chart and restore them one by one in a fixed order. In the action increment for $c\in F$, set to zero all entries at distance at least $s$ from $c_-$ except $c$ itself. This changes each increment by at most $C\|\lambda\|_\infty e^{-\delta_2s/8}$ by (1) with the other set consisting of **all** deleted entries, at any scales. The sum of the localised increments plus the original action with $F$ set to zero therefore has total error at most $C\|\lambda\|_\infty |F|e^{-\delta_2s/8}$. With a polynomial number of specified coarse bonds and polynomial bare strength, a sufficiently large multiple of the logarithm of the cutoff index makes the error vanish. This is a local approximation to the action's dependence on the list, also valid for the normalised integral as above. Its locality is in the actual Core metric. On the coarsest grids a ball of this radius may include the entire physical region being observed.

These comparisons concern one chart or a fixed disjoint assignment of charts in the labelled space. Reference choices and chart membership are themselves part of the retained description. Neither replacing the action nor estimating its error removes correlations due to these choices, the remaining density factors or the integration over $z$.
