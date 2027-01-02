# The transverse transport and its effective action

Use the actual selected Wilson sequence and the straight blocking history of [the row construction](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Write $a_i=uL^{-i}$ in power-of-$L$ indices, $i=K$ at the microscopic end, and $V_i$ for the reached fields. Work on each fixed compatible period with fixed positive selector bounds before the subsequent limits. We use the simultaneous sparsity and drift estimates of [the reverse calculation](../../Working/YM4_Local_RG.md).

There are two distinct objects one could call a relative frame. A product of links along a path across the aperture has an exact conditional law. An effective degree of freedom obtained by combining many intersecting paths and integrating fluctuations before normalisation need not have this law.

## The bare effective action

Consider an array $U_x$ of oriented path products across the gap between the spatial sides. Use paths with a straight private portion in the missing region, away from the selectors and distant packets. A private portion is traversed only once and does not occur on any other path at that mesh. The paths themselves may have common portions elsewhere. For parallel transverse columns in a coordinate patch one can take *all* columns. On a fixed sphere one may assign the signed coordinate direction with largest radial component and use disjoint charts or disjoint private subsegments. All assertions below require the stated private portions.

On the microscopic grid choose at least $n$ private links per column sharing no plaquettes in the whole selection. For straight parallel columns this costs a fixed fraction of their length: colour the transverse lattice at bounded distance and use different longitudinal residues on adjacent columns. Suppose $n/K^2\to\infty$. This is possible for paths through a fixed fraction of the width $w=a_j(1+j)^{65}$ of the row comparison. Denote by $H$ all unchosen microscopic links. In particular the actual sides $S$ and all tangential links can be kept. Let $p_H$ be the density of the entire array $U$ given $H$ relative to product Haar. Uniformly in $H$,
$$
  \|\log p_H\|_\infty+
  \sum_{1\le d\le2}\ \sum_{\alpha_1,\ldots,\alpha_d}
       \|D_{\alpha_1}\cdots D_{\alpha_d}\log p_H\|_\infty
             \le C_P\exp(C K-c n/K).                                 \tag{1}
$$
The derivatives are invariant unit link directions in fixed orthonormal bases. The same conclusion with changed constants holds after conditioning on any function of $H$, including the quotient sides.

Indeed conditionally on $H$ the selected link laws are independent by the exact Wilson density. The sum over representations in the [path bound](../07-Grids-and-energy/YM4_Grid_Likelihood.md#removing-the-representation-count) applies to each path. For one or two derivatives pay the extra factor $C(1+C_2(\pi))$ in that sum, using the Casimir bound on each differentiated representation matrix. The same proof with two further fixed powers gives $C e^{-cn/K}$ per path. The path products are conditionally independent, so their log densities add. The count of all paths is at most $C_P e^{C K}$. For mixtures pass first to the density and its derivatives, average and take the logarithm using the common lower bound. This proves (1) without choosing a continuum holonomy.

There is a direct action interpretation. Use one of the chosen links per path to impose the value of its product, keeping the others as integration variables. Left and right translations and inversion preserve Haar, so there is no field-dependent Jacobian. If $I$ is the action in these coordinates and $D$ conditions on the sides, then with $I_{\rm eff}=-\log p_D$ one has
$$
 D_aD_b I_{\rm eff}(U)=
      \mathbb E[D_aD_b I\mid U,D]
         -\operatorname{Cov}(D_a I,D_b I\mid U,D).                  \tag{2}
$$
The indices use the displayed order on scalar functions. The weights outside the changed links stay fixed. At finite lattice this is differentiation of compact integrals with strictly positive normaliser. Equation (1) controls the entire difference in (2), including the sum over all columns. Keeping only the explicit second derivative of the action can therefore give a spurious stiffness. In this choice of frame the induced action, after integration of the other links, tends uniformly to a constant. Haar measure here is a reference measure on group variables, not a reference measure on Lie algebra coordinates.

## Conditioning on both neighbouring blocking levels

The bare estimate alone says little about the dependence on a retained coarse field. The following version permits that field to be kept. At each reached mesh $i\ge j$ take a deterministic list of path products $U_i$ with straight private portions of length at least $(1+i)^7$ in mesh units. Use a segment of that length for the argument. The remaining portions are unrestricted. Denote the predecessor on the coarser side by $i^-$. Take $j\to\infty$ with the comparison steps available. There may be exponentially many products in $i$. Only the private links have to be disjoint. Let $\mathcal H$ contain all fields at all levels except the private segments at their own levels. It may in particular contain the *whole* $V_{j^-}$, all coarser outputs, the tangential links not used as private segments, and all fine side and distant readings. One can equivalently keep every unchosen link, where the deterministic candidate sets chosen below are the ones omitted. Do not include the final random seeds which generate the candidate link values. Then
$$
 \left\|\mathcal L_\nu\big(\mathcal H,(U_i)_{i\ge j}\big)
      -\mathcal L_\nu(\mathcal H)\otimes
                    \bigotimes_{i\ge j}{\rm Haar}^{\otimes |U_i|}\right\|_{\rm TV}
                        \le C_P e^{-c j}.                            \tag{3}
$$
Here $|U_i|$ denotes the number of paths. Constants allow the fixed selector bounds. The result is in averaged variation. It does not assert the uniform log derivative estimate (1) at prescribed exceptional coarse fields.

### One column, keeping the other columns

Fix one path at level $i$. Select $m\ge c i^5$ of its private links at spacing between $C i^2$ and $2C i^2$ on the straight segment. The fixed factor covers the largest step ratio. Condition temporarily on the fields at every other level and on all the other level-$i$ links. In the forward step producing $V_i$ keep the preparations up to but excluding the last chord draws. For the step to $V_{i^-}$ keep the independent uniforms used for its local choices, with the choices computed from those uniforms and the input. Other levels and other independent choices can be integrated out. The remaining density in the candidate links is proportional to
$$
       \prod_{e} p_e(z_e)\,
           \exp\left[-\frac{X_i}{2s_*}
                       \sum_c\|Y_c(z)-V_{i^-,c}\|^2\right].          \tag{4}
$$
For $i<K$, $p_e$ is the incoming chord density. For $i=K$ it is the microscopic one-link staple density because the candidates share no plaquettes. Its changed links miss the selector supports. The exponential is the **outgoing** likelihood. Its normalising constant before conditioning is independent of its centres by Haar invariance. This uses [the normalised kernel of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966), with $s_*$ the noise parameter of the step. Conditional on the entire history this is a two-transition calculation. It does not divide the absolute estimates on scalar records by an unknown conditional partition function.

Introduce a mark at each candidate independently, uniform in a geodesic ball of radius $\eta/i$ about its actual value, with fixed small $\eta$. For the posterior given the marks this inserts precisely the individual ball restrictions about the marks, because the ball volume is constant. In the array with candidates replaced by their marks declare a site usable if the incoming plaquettes throughout the fixed regularity neighbourhood of the site are below a sufficiently small fixed threshold. Enlarge that neighbourhood by a fixed amount to ensure the regular rule for every compact mean and every drift mask that can be changed by varying that site. The local choices of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1726) and the initial exceptional block have fixed ranges at fixed block ratios. With the threshold chosen below the regular margin, all such choices and tests stay on the passing branch for the full mark balls. The deterministic compact means vary by $O(1/i)$ there by their fixed chart bound. Masks outside these neighbourhoods do not depend on the varying inputs. Retain the actual values of the unusable sites too. The usability decision now depends on the marks and the initially fixed links, so the remaining domains are full product balls.

Except on an event of probability $C e^{-c i^2}$, at most $C i^3$ candidates are unusable. Indeed each failure entails a true defect above a smaller fixed threshold in its fixed neighbourhood by the mark displacement. Apply the count in [simultaneous sparsity](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) in a polynomial box containing the private segment. To spell out the exponent, the proof there gives $e^{-c b_i l}$ for a specified collection of $l$ bad positions in distinct central cells, $b_i\asymp i^{1/64}$. A box with more than $C i^3$ defects supplies $l\ge c i^3/b_i^4$ such positions for one of the offsets. The entropy cost is $O(l\log i+i)$ in the exponent. Hence the estimate there gives $C e^{-c i^2}$ even with the count over the period. At the microscopic end use (M1) directly. The selected law costs only its fixed density bound.

### The cost of keeping the outgoing likelihood

On the remaining balls, replace each output centre in (4) by its computation truncated at distance $c_0 i^2$, with the fixed constant chosen small compared with the separation of candidates. The [weighted comparison of the drift](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) gives uniform error $C e^{-c i^2}$ for each centre. Equivalently freeze all other candidates at their marks for the computation of a given output if one candidate is close, and freeze all of them if none is close. This latter prescription uses the same masks. The resulting centre depends on at most one remaining candidate. Since the strength is $O(i)$ and there are at most $C_P e^{C i}$ output links, the **total log error** is at most $C_P e^{-c' i^2}$. The same estimate up to a fixed factor holds for the variation distance of the two normalised conditional laws. It is important that this comparison is uniform on the mark balls.

The modified law is a product. On each ball its one-link density relative to Haar restricted to the ball has maximum-to-minimum ratio bounded by a fixed constant. Indeed the incoming log derivative is $O(i)$ from the chord or staple formula. A change of one candidate by distance $d$ changes an outgoing centre at lattice distance $l$ by at most $C e^{-c l}d$. This follows from the weighted Lipschitz bound in the regular neighbourhood at fixed masks; the count of affected compact averages is fixed. Summing over all outputs in (4) gives an additional log oscillation at most $C i d$. Apply this with the ball diameter $2\eta/i$. No lower bound on the unnormalised density at the centre of a high-dimensional configuration is needed.

Each of these one-link laws dominates a fixed positive multiple of a translated smooth bump in the same ball. Take a squared smooth compactly supported bump in exponential coordinates scaled to radius $\eta/i$, normalised against Haar. Its directional Fisher integrals $\int |D p|^2/p$ are at most $C i^2$ by change of scale. In the [one-link integration by parts](../03-Conditional-prediction/YM4_Path_Covariance.md#one-link-and-a-path) use this bound directly, integrating the density derivative also at the zeros by the squared bump construction. The bump contracts the Fourier matrix of every nontrivial representation by at least $c/i^2$. By the positive mixture the whole law has Fourier norm at most $1-c'/i^2$. The density supremum is at most $C i^{\dim G}$. Thus, with $m-Ci^3$ usable positions, convolution along the ordered path with all intervening fixed factors gives a density relative to Haar within
$$
             C i^{\dim G}\exp(-c m/i^2)
$$
of one in supremum norm, by the two outer second norms and the mean-zero Fourier contraction for the middle factors. This comparison also applies to inverse orientations. Restore the outgoing likelihood with the preceding log error.

### Summation over the whole array

The marks and unusable coordinates are auxiliary in the one-path comparison. Drop them by conditional averaging. The previous estimates bound the integral of the variation distance from Haar for that path given all the other fields and the untouched coordinates by $C_P e^{-c i^2}$. A smaller conditioning field has the same bound by Jensen. In particular one may keep $\mathcal H$ and any set of the other products on any of the grids. Each of those products uses none of the current path's candidates. This explains why no spatial separation *between* columns is needed. The regularity constraints and marks for different paths never have to be imposed together.

Disintegrate the array in any deterministic order given $\mathcal H$. Replace conditional factors by independent Haar, starting at the last factor. The prefix always has the original marginal when estimating a replacement. There are at most $C_P e^{C i}$ replacements at each mesh, and $\sum_{i\ge j}C_P e^{C i-c i^2}\le C'_P e^{-c' j^2}$. This gives (3), even with the stronger squared exponent. The proof uses ordinary conditional integrals under the positive RG kernels, with the finer and coarser neighbours retained. It is different from averaging the outgoing link noise before continuing the blocking.

### Consequence for the reflected covariance

Let $\mathcal U$ be the entire array and $S$ the physical quotient sides. Choose the private segments inside the missing region in the microscopic grid. For a bounded packet $F$ at fixed positive clearance, with $f=P_{X_0}F$, (3) gives
$$
             \|P_{S,\mathcal U} F-P_S F\|_2^2
                        \le C_P\|F\|_\infty^2 e^{-c j^2}.
$$
Indeed the bounded least-squares payoff changes by at most this order in passing to the product law and the marginal of $(S,F)$ is unchanged. For $f$ itself take all microscopic private links in $|t|\le w$ and use $f(X_{t'})$ with $t'$ the first lattice time above $2w$ as a reading in $\mathcal H$. The [row displacement estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law) gives
$$
             \mathbb E\operatorname{Var}(f\mid S)
                -\mathbb E\operatorname{Var}(f\mid S,\mathcal U)
                   \le C_P\|F\|_\infty^2 (w+e^{-c j^2}).           \tag{5}
$$
The same argument allows arbitrary common data from $\mathcal H$ in both observations, using the squared-error payoff for $f(X_{t'})$. For the physical Wilson column first use bounded restarts, take the cutoff, period and selector limits at fixed approximation, then remove the approximation by the [reflected estimate](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#the-marked-observable-in-one-common-blocking-history) and contraction. No bound uses the ordinary supremum of the microscopic divided word in the final limit.

In particular a nonlinear statistic of these frames alone, even together with all unchosen tangential links, cannot convey additional order-one information about a bounded exterior packet. This is a statement about their *additional* contribution. A change of variables to axial gauge can place plaquette information in angular links which have themselves been transported by partial products of the column. Those links need not be in $\mathcal H$. Also the estimate stops when the crossing length is no longer at least $(1+i)^7$ retained links. Neither a transport averaged over overlapping alternative paths before normalisation nor a collective variable on the grid comparable to the width is treated as a single path product by this argument.
