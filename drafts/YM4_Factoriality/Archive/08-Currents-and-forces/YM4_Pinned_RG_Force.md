# Force loss through a sequence of Wilson steps with partial observations

Work in the unselected fixed-period probability of IV. Number steps as in [the near-row calculation](../04-Wilson-RG/YM4_RG_Time_Trace.md), with $W=V_0$ microscopic or reached in the range $K-o(K)$, $Y=V_n$ and $b=b_n$ the ratio to the starting mesh. Let $X\asymp K$ be the initial strength, $X_l$ the strength for the noise in step $l$. Use initial units of distance. For a sufficiently small fixed $\epsilon_0>0$ take
$$
                 1<n,\qquad b\le K^{\epsilon_0}.                   \tag{1}
$$
In particular $n$ may increase with the cutoff. Except for the stated pins, all fields before $Y$ are integrated out.

Take a deterministic observation $B$ of raw links of $W$ such that each incident vertex can reach a final-grid site along at most $C b$ observed edges. Allow $B=\varnothing$. A complete band about time zero or its two sides outside a shrinking spherical opening have the property with aligned times and cubical rounding. Travel in time to a contained coarse time, using zero for a thin band. If near the opening move a sufficiently large multiple of $b$ sites away from it in a largest signed spatial coordinate and then round to a final-grid site. The centre of the sphere has fixed physical clearance. Use this property for $R\supset B$ as well.

Let $J_B(y)=-\log p(y\mid B)$ relative to product Haar and put
$$
 L=\nabla_y\log k_n(Y\mid V_{n-1},\alpha_n),\qquad
 D_{R,B}=\operatorname{Cov}\big(\mathbb E[L\mid R,Y]\mid B,Y\big).
$$
Here $\alpha_n$ are the final choice seeds and $k_n$ the normalised product of chord densities. $D_{R,B}$ is the conditional Fisher information of the extra observation given $B,Y$.

* For a bounded $a=a(R)$, $g=\mathbb E[a\mid B,Y]$ and every fixed $c$,
$$
  \mathbb E\|\nabla_Y g\|^2\le K^{C}\mathbb E\operatorname{Var}(a\mid B,Y)
                              +O_c(e^{-cK})\|a\|_\infty^2 .         \tag{2}
$$
There is no factor counting the output links. The sum of expected traces of the diagonal blocks of $D_{R,B}$ farther than $K^{100}$ from $R\setminus B$ is $O_c(e^{-cK})$. The first estimate also holds for any bounded observation before the last chord draw.
* Use the incoming flat leading Hessian $H_0$ without strength, and the full derivative $P_l$ of the actual drift centre at flat data, including the connector gradients. Put
$$
 v^{\rm t}S_Bv=\inf_{u_n=v,\ u_0|_B=0}
      \left\{(u_0,H_0u_0)+\sum_{l=1}^n
              \frac{X_l}{X\sigma_l}\|u_l-P_lu_{l-1}\|^2\right\},    \tag{3}
$$
where $\sigma_l$ is the chord variance parameter. Use periodised cover derivatives. In common local frames on a specified box of side $d_0=\lfloor K^{1/2000}\rfloor$ except with probability $O_D(K^{-D})$ for every fixed $D$,
$$
     X^{-1}\nabla_Y^2 J_B=S_B+O(K^{-1/10}),\qquad
     X^{-1}D_{R,B}=S_R-S_B+O(K^{-1/10}).                            \tag{4}
$$
Errors are in operator norm on the box. The output frames can be chosen using $Y$ alone. These are polynomial-patch statements.

Indeed if $Q$ is the negative log Hessian of the final chord in the output variable, the exact formulas are
$$
 \begin{split}
 \nabla_Y^2J_B&=\mathbb E[Q\mid B,Y]-\operatorname{Cov}(L\mid B,Y),\\
 D_{R,B}&=\mathbb E[\nabla_Y^2J_R\mid B,Y]-\nabla_Y^2J_B,\\
 \partial_v g&=\operatorname{Cov}(a,v\cdot L\mid B,Y).
 \end{split}                                                       \tag{5}
$$
Differentiate only the last normalised chord and use total covariance. Its force entries and block diagonal Hessian entries are bounded by $CK$. These identities integrate the true earlier laws, without differentiating any supplied fine link.

## Simultaneous coordinates

Fix a forest on the input with roots all observed vertices and all final-grid sites. Every remaining vertex uses a shortest descending path to this set, of length at most $Cb$. Set the forest edges to identity by site gauges at nonroots and make the induced changes on all intermediate grids at their embedded sites. This leaves $B,Y$ unchanged and preserves the product Haar disintegration by triangularity on the input and fixed multiplications on the other grids. Restore the independent forest gauges if extra observations use them.

In (3) impose also zero input velocities on the forest by simultaneous gradients on all grids, with the site field zero at the roots. Such gradients cost zero by equivariance. Write $H$ for the matrix before minimisation in these coordinates and $A$ for its principal restriction with $u_n=0$. Then
$$
 A\ge c b^{-C}1,\qquad
 \sup_e\sum_f\|H_{ef}\|e^{c\,{\rm dist}(e,f)/b}\le C.              \tag{6}
$$
The second estimate uses the uniform exponential derivative sums of IV and fixed ratios, since only two successive transition terms touch a link. For the first, write $C_l$ for central straight summation over a segment of step $l$. Fixed-ratio projection paths differ from that segment by bounded fillings of bounded overlap. The drift differential minus one at identity applied to $z$ has norm bounded by $C\|dz\|$ by (2) of [the time calculation](../04-Wilson-RG/YM4_RG_Time_Trace.md) and the [flat plaquette upper bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311). Filling the coarse square gives
$$
          \|(P_l-C_l)u\|+\|d P_l u\|\le C\|du\|.
$$
This includes the initial sharp step. For cost $E$ in (3) with $u_n=0$, the incoming Hessian dominates the curl square and all chord residuals have summed squares at most $C E$. Iteration therefore gives
$$
       \max_l\|du_l\|+\|u_n-C_n\cdots C_1u_0\|\le C b^C E^{1/2},
$$
since a constant per step is polynomial in $b$. In particular all straight sums between final neighbours are controlled.

Follow the endpoints of an input edge to their roots and then on $B$ to nearby final-grid sites. Join these by a bounded number of final segments. The loop has length $O(b)$ and a filling of $O(b^2)$ plaquettes within distance $O(b)$. All parts other than the specified link and the segments have zero velocity. The filling and segment multiplicities are polynomial by box counts. This bounds $\|u_0\|\le C b^C E^{1/2}$. Propagate through the transition errors to get (6). Any principal restriction of $A$ has inverse entries bounded by $C b^C e^{-c\,{\rm dist}/b^C}$ by conjugation by an exponential distance weight in (6). Increasing $C$ allows polynomial sums, in particular for the Schur complement $S_B$. Also $0\le S_B\le C1$ by the zero trial on the earlier grids.

## Regularity in the simultaneous coordinates

In all estimates with $b^C$ fix the powers from the construction and geometry first, then reduce $\epsilon_0$ so they fit in the spare powers of $K$. For each integrated link use as reference the path between its two fine roots along the chosen $B$ paths and a bounded number of $Y$ links. This includes intermediate sites, embedded on the input. If all plaquette defects and last chord displacements through these levels are at most $\zeta$ in an enlargement, each link differs from its reference by at most $C b^C\zeta$ in the forest gauge. Indeed each compact projection differs from the central segment by $C\zeta$ on the regular input by path fillings and flat agreement. At the projected field the regular gradient is $O(\zeta)$ away from the margin by the [local derivative estimate of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1961). The weighted contraction gives the same for drift displacement, with negligible tails using $(1+\log K)^2$ sites of margin in each level. Iterate and fill the input discrepancy loops.

On boxes of side $C d_0$ use a coordinate tree of $Y$ to fix the coarse frames. Transport them to observed vertices along the chosen $B$ paths and then constantly along forest trees. All references and pins used locally are within $C b^C d_0^2\zeta$ of identity by the same comparisons and the final tree fillings. Use these frames fixed in all derivatives. The output frames use $Y$ alone.

On any polynomial neighbourhood one can take $\zeta=P_K/\sqrt X$ for a fixed sufficiently large power of $1+\log K$, except with probability smaller than every inverse power, by [the shrinking threshold argument](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) and the actual chord law. At threshold $K^{-1/4}$, for $k$ specified failing owners separated by $K^2$ in initial units, the bound is
$$
                      C\exp(-c k K^{1/2}/(1+\log b)).              \tag{7}
$$
For a common scale take comparison cells of side comparable to $(1+\log K)^2$ in that output's units, as in [the multiplicative comparison](../../Working/YM4_RG_Fixed_Defects.md#local-cylinders). The passing penalty $c K^{1/2}$ beats the volume allowance $O((1+\log K)^9)$ and the log cost $C K e^{-c(1+\log K)^2}$ for localisation. Shortening costs $C(1+\log K)$ per cell and a fixed sixteenth root. Use a common offset on a fixed fraction and retain the most frequent scale. Independent centred chord draws have the same or better bound. A fixed number of copies with the given marginals changes only constants by assignment of witnesses. All probability estimates are used before disintegration or averaged over the actual pins.


## Joint covariances away from the opening

We first prove, writing $C_{ef}=\operatorname{Cov}(L_e,L_f\mid B,Y)$,
$$
      \sum_{{\rm dist}(e,f)>K^{100}}\mathbb E\|C_{ef}\|
                       =O_q(e^{-qK})\quad\text{for every fixed }q. \tag{8}
$$
In a first comparison truncate every drift centre at $K^2$ in its own grid units, with fixed local completion. The log change in the full joint density is $O(e^{-cK^2})$ uniformly, by the [normalised comparison](../04-Wilson-RG/YM4_RG_Side_Marks.md#forward-law-and-constant-probability-of-copying). The final forces also change uniformly by $C K e^{-c K^2}$ entrywise. If $W$ is a reached input, use [the local log representation (3)](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison) of the full earlier density, including its mandatory coefficient on the sparse event. It differs from the exact log weight by $O(e^{-c K^{24}})$ there, up to the choice of constant in the large cutoff radius. Its terms have radii at most $K^{31}$. The required global count of at most order $K^3$ fixed-threshold defects in each prescribed polynomial box fails with probability $O_q(e^{-qK})$ for every $q$, by the multiplicative fixed-defect estimate with a growing count. Use the same proof as [the fixed bound](../../Working/YM4_RG_Fixed_Defects.md) with $K^3$ replaced by a sufficiently small fixed multiple of it. In the microscopic case just retain the Wilson action.

Draw two earlier histories independently given $B,Y$. Around the first force take $K$ disjoint concentric cubical shells with gaps and thicknesses $10 K^{40}$, with the inner radius at least this large. Integrate all variables on all earlier grids in the middle third of the selected shell. Assign positions by their input sites or the owners of local choices. In the shell including margins require:
* each integration coordinate and the nearby held links in both histories to belong to their separate balls of radius $K^{-1/8}$ about the reference;
* the pins and references in each local box of side a sufficiently large fixed multiple of $d_0$ to admit the common forest-respecting frames above with distances at most $K^{-1/8}$ from identity.

The latter condition uses only $B,Y$. The relevant local frames may be chosen separately on each box. All choice variables needed in the weak interior are inactive and integrate independently. The frame and ball conditions hold on the event of threshold $K^{-1/4}$ in the enlarged shell, by the polynomial estimates above and small $\epsilon_0$. All-failure probability is $O_q(e^{-qK})$ for every $q$, by choosing a witness per shell, allowing $e^{O(K\log K)}$ choices and using (7).

On the product of balls for the middle, in log coordinates about the references, the full negative log potential including the Haar terms has Hessian at least $c X b^{-C}1$. Indeed localise to boxes of scale $d_0$ by a squared partition in the input units. The absolute derivative rows divided by $X$ have exponential moments at rate $c/b$. This follows for the incoming ordinary corrections in a regular patch by [the rooted fold comparison](../../Working/YM4_Local_RG.md#a-regular-separating-region), freezing the common auxiliary arguments on the patch. Its error can be charged in the log as there. Mandatory terms cannot meet the varied region. The other terms are the actual chord costs with weighted derivative sums for the truncated flows. In particular the cutoffs on the deterministic centres preserve derivative sums by the contraction on the smaller complex charts. In a local frame the Hessian divided by $X$ differs on a localised vector from the corresponding part of $H$ by at most $C(K^{-1/8}+X^{-1})$ in quadratic norm plus $C e^{-c d_0/b}$ tails. This uses the uniform third derivative rows and the bounded Haar Hessian. The partition error is at most $C b^C/d_0^2$ by summing squared differences of the partition entries. By (6) these errors are absorbed. No restriction on earlier links outside the shell was used in this Hessian argument. It applies to the four combinations of the two frozen inner and outer ends and to their interpolated end terms.

All terms affected by the middle integration are within range $K^{32}$ after the comparisons. Interpolate the end changes on the common product of balls. Their gradients have polynomial norms on separated regions. The [weighted Neumann bound](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) with exponent $c b^{-C}$ in input units follows by exponential conjugation as in (6). The log of the ratio with the two inner ends interchanged is at most $K^C e^{-c K^{40}/b^C}$ in absolute value. Select the first passing shell in outward order. All earlier failures are preserved by the inner swap. In the reached-input case start on the stronger sparsity event above. Any mixed configuration in the comparison lies on the required sparse event since the middle remains below the fixed threshold and the union of two strong counts fits within the allowance. Conversely the pair weight of mixed configurations without a strong preimage costs only the strong failure probability by applying the same count in reverse. Equivalently restrict the held end data to pairs whose four combinations obey the count outside the regular middle. This restriction is symmetric and excludes only pairs failing the strong count. Thus no indicator of a global sparse event is differentiated or used to cut the integration balls.

Use the product of the two force differences to express the conditional covariance. The swap reverses its sign with error of the size just proved plus the two log approximations. Multiplication by polynomial force bounds and summation over at most $\exp(CK)$ pairs proves (8). The same exchange with an arbitrary bounded table of $B,Y,R$ on the far side gives
$$
 \mathbb E\big|\mathbb E[L_e\mid Y,R]-\mathbb E[L_e\mid Y,B]\big|
                                         =O_q(e^{-qK})
$$
when $e$ is at distance greater than $K^{100}$ from $R\setminus B$. Indeed the extra raw readings are fixed by the swap, with their forest gauges restored on their original sites. The force on the near side is exchanged. Integrate against the sign table of the conditional mean difference. The entry supremum then gives the asserted trace bound after summation.

For (2) use the covariance in (5) and conditional Cauchy–Schwarz with a unit vector chosen in the direction of the gradient at $B,Y$. The bound for the squared gradient is $\operatorname{Var}(a\mid B,Y)\|\operatorname{Cov}(L\mid B,Y)\|_{\rm op}$, with the real and imaginary parts handled separately. The near entries of this matrix have absolute row sums bounded by a fixed polynomial by cardinality and the force supremum. Use (8) for the rest, paying only the bound on $a$. This proves (2).

## Local forces after actual integration

In (4) a loss of any superpolynomially small probability on a specified polynomial patch is permitted. Work with the same truncation of the drifts, including the $K^2$ margin. In comparing the Hessian formula (5) with the untruncated one the difference is negligible even at fixed pins by the uniform density ratio and force bounds. For a reached input keep the exact smooth density of $W$. Its left score on a regular patch agrees with the frozen local log derivative to $O(K^{-5})$ or better on the sparse event. To check, vary an individual link by $K^{-15}$ and use the uniform log comparison at both arrays with a smaller fixed threshold for the original sparseness. The exact one-link log Hessian is $O(K^2)$ by the last incoming chord. The frozen local Hessian is $O(K)$ there by the regular derivative sums. This proves the derivative comparison as in [the retained equation](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density). The exact score everywhere has polynomial size. At the microscopic input there is no approximation.

In the common local frames take $z$ to be $\sqrt X$ times the small logarithms, smoothly bounded outside the chart. Use $z_{\rm int}$ and $z_Y$ for the internal and output parts. The input pins can give an affine term, which is constant conditionally. By the local regularity estimates and Markov's inequality, on a set of $(B,Y)$ of complement $O_D(K^{-D})$ for every $D$, the conditional failure probability of the plaquette, noise and sparsity estimates in the needed enlargement is at most $K^{-D_1}$ for any chosen fixed $D_1$. We use a polynomial enlargement at least $K^{40}$ for handling the comparisons and fixed multiples of $d_0$ for the frame computations.

Let $I$ be the negative log of the joint weight with respect to Haar and the uniform choice variables. On local success, for an internal coordinate $e$ in a box of side a fixed multiple of $d_0$ with spare frame margins, and an output $f$ in the smaller box,
$$
 \begin{split}
   X^{-1/2}D_e I&=(A z_{\rm int})_e+(H_{{\rm int}Y}z_Y)_e+c_e
                                                +O(K^{-2/5}),\\
   -X^{-1/2} L_f&=(H_{Y{\rm int}} z_{\rm int})_f+
                    (H_{YY}z_Y)_f+c_f+O(K^{-2/5}),\\
     -X^{-1}D_e L_f&=H_{ef}+O(K^{-2/5}),\qquad
               X^{-1} Q_{ff'}=H_{ff'}+O(K^{-2/5}).
 \end{split}                                                       \tag{9}
$$
The $c$ terms read only the input pins in the local frames. Use zero extension beyond the frame box for the linear comparisons. The errors are bounded by $C b^C d_0^4 P_K^2/\sqrt X$ plus tails of size $K^C e^{-c d_0/b}$ by Taylor with the uniform derivative sums. The clipped logs on success are bounded by $C b^C d_0^2 P_K$. The third line uses bounded mixed derivatives of the final chord; left and covariant derivatives at a single slot differ by a first-score term absorbed at this precision. Here $D_e$ is an invariant derivative with the coordinate frames held fixed.

For Haar integration by parts in a varied internal link one may insert a smooth cutoff supported on the weak stencils that decide every rule affected by that link. It is one with slack on local success and has derivatives bounded by polynomials. On its support all those rules are the smooth ordinary ones, for every value of the unaffected choice seeds. In particular no derivative of a tree choice at a nonregular stencil is needed. One may take products of smooth small-plaquette cutoffs with fixed small radii for the fixed-ratio steps, using the regular output stencils as well. The projected array tests are also strictly regular there by bounded path fillings. Alternatively restrict the current and adjacent layers to slightly larger product balls in the common frame on the finite neighbourhood of every decision affected by the variation. Distant drift terms use fixed decision masks and have the same weighted derivative sums. The cutoff derivative is supported on the exceptional part, where all factors after this localisation have polynomial bounds. Its conditional contribution is negligible by the choice of $D_1$. The field $z$ on links outside the differentiated patch may be clipped to zero.

Pair the first formula in (9) with the centred scaled force $-L_f/\sqrt X$. Integration by parts differentiates this force, giving the third formula with a positive sign. With $T_{ef}=\operatorname{Cov}(z_e,-L_f/\sqrt X\mid B,Y)$ we get
$$
                         (A T)_{ef}=H_{ef}+O(K^{-1/3})              \tag{10}
$$
on the internal rows in the enlargement. The errors include the scaled force bound on success, or the estimate by $C b^C d_0^2 P_K$ from (9). For boundary entries outside this enlargement use polynomial bounds. Solve on its principal restriction using (6). The boundary errors at distance comparable to $d_0$ are $K^C e^{-c d_0/b^C}$, also for replacing the restricted solution by $A^{-1}H_{{\rm int}Y}$ in the smaller box. This follows by splitting the boundary source into rows within and outside half the margin and using the exponential tails in (6). The row sums of the inverse are at most $C b^C$. Substitution into the second line of (9) proves
$$
  X^{-1}\operatorname{Cov}(L_f,L_{f'}\mid B,Y)
                =(H_{Y{\rm int}} A^{-1}H_{{\rm int}Y})_{ff'}
                                      + O(K^{-1/5})
$$
for the two outputs in the specified box, using success bounds and the spare powers for $b$. The number of outputs in the box is at most $C d_0^4$. Combining with (5) proves the first part of (4). Use this also for $R$, retaining the identical $Y$-tree frames. The exceptional block errors have polynomial suprema by the chord bound, so the conditional mean error has the same claimed tolerance outside a superpolynomially small set by Markov, retaining the spare entry powers above. This proves the second part.

The two conclusions separate a summable tail from a local comparison. In particular the coarse force loss is a difference of **minimised** forms to the indicated accuracy on a patch. The error in (4) has not been summed over exponentially many patches, and (1) does not permit a single jump across an arbitrary power of $K$.
