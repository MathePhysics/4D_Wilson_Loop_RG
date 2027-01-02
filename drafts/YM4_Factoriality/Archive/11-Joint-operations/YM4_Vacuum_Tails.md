# Removing the operator supremum from the estimates on separated measurements

Use the selected ergodic law and the separated polar groups of [the multiple-control result (1)](YM4_Multiple_Controls.md). The last group can be unrestricted. Use $L=1+\log(R/d)$ and $\beta=1/1024$. For a Hermitian operation with finite vacuum second moment put $a=(A-\omega(A))1$ and let $\pi_A$ be the vacuum law of $A-\omega(A)$. Allow an unbounded self-adjoint operator affiliated with the same join, with the vacuum in its domain. Define
$$
           \mathcal T_p(A)=\inf_{r\ge0}
                \left\{p r^2+\int_{|x|>r} x^2\,d\pi_A(x)\right\}.
$$
The following bound holds with no operator-norm term:
$$
      J\le C\big(\gamma+\mathcal T_{L^{-2-2\beta}}(A)\big),\qquad
      D_A(s,d)\le C(d/s)\big(\gamma+\mathcal T_{L^{-2-2\beta}}(A)\big).
                                                                    \tag{1}
$$
Here the quantities on unbounded inputs mean their vacuum-column forms. Up to a factor two, $\mathcal T_p$ is the integral of the squared decreasing rearrangement on the top probability interval $[0,p]$. Indeed that integral is at most the displayed cost at every $r$, and at a quantile with $\pi_A(|x|>r)\le p\le \pi_A(|x|\ge r)$ both terms are at most that integral. For [noncommuting compactly represented groups](YM4_Quantum_Histories.md) with at most one unrestricted group one can use $p=L^{-2+\epsilon}$, $0<\epsilon<2$.

To prove (1) clip the centred operation at $r$. The error on the vacuum, squared, is at most the displayed tail. The initial multiplier $1-T_d$ and all the finite-interval multipliers $T_l(1-T_l)$ are contractions. Apply the multiple-control estimate on $J$ to the clip and use the triangle inequality on these columns twice. Take the infimum and use [the spectral bound (B)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides), first on the bounded truncations and then by vacuum second-norm convergence. This does not require a contraction principle for nonlinear functions of a quantum time translate.

In particular for every $q>2$ the error is at most
$$
            C\,L^{-(2+2\beta)(1-2/q)}
                         \|A-\omega(A)\|_{L^q(\omega)}^2.         \tag{2}
$$
If the fourth moment divided by the square of the variance stays bounded, (AL) follows with no size restriction. In fact this ratio may be at most $C_0 L^\beta$ since the second norm squared is at most $C L J$ by the band sum. Thus the error with $q=4$ is at most $C\sqrt{C_0} L^{-\beta/2}J$. Absorb at large $L$ and use the elementary bound at bounded $L$. For the noncommuting compact groups the same argument works with any fixed $q>4$ and bounded ratio of $q$-norm to second norm, choosing $\epsilon$ small enough. These statements give a necessary concentration on small-probability events for a sequence violating (AL) in these classes. They do not claim that the ratio is bounded on an entire diffuse algebra.

## Higher coincident moments from the Wilson subdivision

For the actual [averaged spatial rectangle](../../../AVERAGED_WILSON_PATHS.md#contractible-rectangles) the construction gives more than a finite second moment. Use its graph law, small slope, fixed spread, compatible grids, straight auxiliary divisions, and the hypotheses of [the selected sharp construction](../../Working/YM4_Sharp_Row.md). Let
$$
           Y_K=\int W_K(f)/D_K(f)\,d\rho(f)
$$
at the microscopic cutoff $K$. Here $K$ indexes the cutoff only. For each fixed positive integer $p$,
$$
                   \limsup_{\rm ordered}\mathbb E_\nu |Y_K|^{2p}
                                                    \le C_{p,\rho}. \tag{3}
$$
The same proof works for the full transfer on its comparison cube. This is a moment of the **average**, and does not use a moment bound on an individual continuum loop. All fresh samples occur first at a fixed finite cutoff. The one-group law of a limiting multiplier then has finite moments of every finite order, and their convergence follows from the next larger even bound and the sharp row identification. Joint products of any fixed finite number of such multipliers are covered by Hölder's inequality on their common sharp row.

Here is the extension of the two-sample reflection proof. It is necessary to separate the transverse boxes as well as the longitudinal pieces; the pair estimate on its own would not bound a higher moment. Write $q=2p$. On the selected sequence apply [the cell bound (2)](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) to $|Y_K|^{2p}$ and take the reflected-root triangle inequality before the $q$ integrations. There are $p$ ordinary samples and $p$ conjugate ones. The orientations of their repeated copies on the array are those of the original reflection, including ties. It suffices to bound the root for a fixed sample tuple by an integrable function independent of the cutoff.

### Through intervals

On a straight side let $f_a$ denote the two transverse coordinates of sample $a$. Use the [stopping rule before (11)](../../../AVERAGED_WILSON_PATHS.md#summing-the-reflected-estimates) with
$$
                     D(x)=\min_{a<a'}|f_a(x)-f_{a'}(x)|.
$$
The minimum has the same small Lipschitz bound as the individual differences. If a longitudinal interval $I$ of length $w=a_l$ has stopped by separation, all different paths in it have transverse separation at least $c w$, also when their longitudinal coordinates differ. If its parent was subdivided then $D(x)\le C_M w$ throughout $I$. The latter statement concerns the minimum only. Other paths may be far from that pair.

The transverse cuts can be chosen as follows. In a direction not constrained by an earlier through cut, the projections of the $q$ pieces are intervals of length at most $C w$ each. Take a grid of spacing $v$ a fixed large power of the lattice ratio times $w$, with $v>10q(C+2)w$. Choose its phase avoiding all those intervals with margin $w$. The excluded phases have total length at most $q(C+2)w$. One can take a phase on a fixed finer compatible grid. If the whole available interval is bounded by a fixed multiple of $v$, one can instead keep it intact when its two ends already have the required margins. In a previously cut transverse direction of length much larger than $v$, the paths lie inside its middle portion. Use the occupied grid intervals there and tile the two outer leftovers on the finer grid. In an inherited interval comparable to $w$ use the inherited interval and its fixed fractional margins. In the corner subdivision this is the direction in the original plane. The original heights in the other spatial direction need not be close. For the finitely many initial sizes at which a proposed large width does not fit, constants may depend on the fixed geometry. All occupied cells have transverse widths comparable to $w$ with constants allowed to depend on $q$. There are at most $q$ occupied cells. The general interval splitting with exposed colour indices in [the proof through turns](../../../AVERAGED_WILSON_PATHS.md#subdividing-through-the-turns) justifies these cuts. In the transverse directions no through index is cut.

Apply the [separated-array bound (9)–(10)](../../../AVERAGED_WILSON_PATHS.md#a-separated-pair-on-a-reflected-array) in each occupied cell with its own subset of paths. We specify the counting for this change. After reflection every path has a fixed positive fractional clearance from the transverse walls, and the transverse distances between different paths of the cell are bounded below by $c w$. At the through faces keep all their colour indices. A stop a fixed number of levels finer than $l$ resolves all the tubes and their reflected copies with the same required packing margins. At late levels each small fixed neighbourhood then meets just the same single-path geometry as in the separated proof. The shortened counts $n_x\asymp(1+l)^{0.55}$ and $n_\perp\asymp(1+l)^{0.14}$ require only $O_q(n_x n_\perp^3)$ sites and slots up to fixed geometry constants. Their product has exponent $0.97$. In particular the comparison of the terminal volume times its logarithmic cost with the strength still follows from [the straight strength bound (5)](../../../MICROSCOPIC_WILSON_LOCALISATION.md#L103). The absolute bound on the nonbackground records is still $\exp(C_q\theta_l n_x n_\perp^3)$ by summing the incidence estimate over slots. The deterministic background has unitary transports and the terms with a failure keep the same spare failure weight. The cost of ordinary rather than normalised traces per array cell is at most $q\log(\dim\pi)/n_x$. The empty pressure and period comparison are unchanged. At a terminal microscopic leaf without a separated comparison use direct unitarity with the bounded number of remaining levels per path. Thus the error in the log of the root after the prescribed single-piece divisions and reflected half joins is at most $C_q(1+l)^{-27/50}$ per through leaf.

### Corners and recombination

Use the corner rule with the minimum of the $q(q-1)/2$ height differences in place of the single difference. At a nonterminal corner at least one pair remains within $a_l$ in height. The emitted through pieces therefore start with a minimum distance at most $C_M$ times their length. All the arms retain the same interior clearance in the inherited transverse range by the slope bound. In the height coordinate partition into boxes as above, if required. At a corner stopped by separation the different copies are separated in height by at least a fixed multiple of its side throughout the corner. Reflection in the two through directions closes each sample separately. The same fixed finer stop resolves the turns, and ordinary trace cost is bounded by a fixed constant per terminal corner. If microscopic stopping occurs first, the direct bound with all colour indices retained costs a fixed constant too. The true turn uses its original join in both divisions.

Neighbouring through leaves have comparable lengths by applying the parent argument to the same minimum $D(x)$ at a shared endpoint, also next to a final corner by the minimum height rule. For every individual path the defect at a newly inserted join is consequently bounded by [the alternating join estimate (6)](../../../AVERAGED_WILSON_PATHS.md#what-reflection-costs-at-a-join). The bounded number of excess levels at each interface and the coarser parent costs are charged to the leaves by the geometric distribution of parent costs in the proof of (11) there, now at most $q$ times. In particular the new subdivision has not replaced any original divisor by a guessed joint normalisation.

Put $J_{aa'}=1+\log_M^+(a_0/|z_a-z_{a'}|)$ for the corner heights, ignoring the null equality events. The total extra cost in the log is bounded by a constant plus
$$
     C_q\sum_{a<a'}\left((1+J_{aa'})^{1-27/50}
          +\sum_{\rm sides}\sum_{l\ge0}
            \frac{(1+l)^{-27/50}}{a_l}
               \int 1_{\{|f_a-f_{a'}|\le C_M a_l\}}\,dx\right).
$$
Indeed each noninitial leaf is charged to the minimum-distance event at its scale, which is contained in the union of the pair events. Interior nodes at a corner contribute only up to the largest height index. The exponential of each pair cost has every fixed moment by (3) and (13) of the path construction, using the exponential height tail. Hölder over the finitely many pairs gives an integrable bound with no assumption of independence of overlapping pairs. This proves (3) in the ordered limits. Only the constants at fixed graph geometry and spread have been used. Their dependence is relevant when applying (2) to a sequence of different measurements.
