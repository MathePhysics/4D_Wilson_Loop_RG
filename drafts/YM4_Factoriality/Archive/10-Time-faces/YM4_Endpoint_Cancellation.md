# Cancellation against arbitrary joint readings of two exterior rows

Fix a coordinate plane cutting space into left and right at time zero. Let $A=A^*$ belong to the left Wilson wedge, and let a compact spatial box on the right have distance $r>0$ from the plane. For an input satisfying [the two spherical conditions](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data), one may take a plane outside the larger ball, using its outer membership. We use the [single-plane result (86)](../../../FACTORIALITY_4D.md#L1798) under its reconstruction and reflection hypotheses.

There is a numerical $c>0$ such that the following holds for $0<g<c r$. Smear $A$ by a real bounded-variation time density $\chi$ supported in $(-g/4,g/4)$, and put $a=A_\chi1$. Use [the actual periodic predictors](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell), writing $a_t=V_t(a)$. For $0<h\le\min(1,g/16)$ on the compatible mesh let $D$ read the links of the compact box on the two time rows $0,h$. It can be a **joint** function changing at every cutoff, with a common bound $K$. Then in the ordered selected probability
$$
  \left|\mathbb E_\nu\big[(\overline{a_0}-a_h)D\big]\right|
    \le C_g h\,\operatorname{Var}(\chi)
       \left(\|A1\|\|D\|_2+ e^{-g/h}\|A\| K\right).               \tag{1}
$$
The constants may depend on the box. In particular for $a$ real the sum of the squared norms of the predictions of its successive increments from the respective two exterior rows tends to zero as the increment mesh tends to zero. In the imaginary case the left side of (1) involves the **sum** of the two row values.

## The common Hilbert space needed in the middle

Keep all bounded compact upper readings in the selected reflection isometry and restrict to the closed span $\mathcal H_c$ obtained with a strictly positive time clearance. Write $j_c$ for its isometry into the two-face ultraproduct. Use the [symmetric selectors and the axial reflection spaces](../07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space). Equivalently take the surviving subspace of the time reflection space, since any positive time shift gives positive clearance and the positive powers converge to the identity on their surviving part. Denote its generator by $H_c$. The physical sector embeds here, with heat intertwined, by the bounded restarts at fixed depth and the limiting reflected norm estimate for sufficiently positive translates of divided lists. The image reduces the time translations.

For a uniformly bounded compact right-hand row function $f$, write $B_f=j_c^* M_f j_c$ for compression of multiplication on the near face. For every left time-boundary contraction $X$ on the original two-cut sequence, one has
$$
       [j_c^*Xj_c,e^{itH_c}B_f e^{-itH_c}]=0
                                     \qquad(|t|<c r).             \tag{2}
$$
Here the support of the row function has the indicated margin $r$. This assertion only needs the tangential frequency bound for the extra readings.

Indeed take two bounded compact upper left readings $F,G$ with strict margins. In the [two-cut identity of the construction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352) the same quadrant integrals and squared-kernel bound apply to these readings. Their reflected products are bounded by their supremum norms times the empty selected norm. Place $f$ at Euclidean time $u$ on the right. One bounded functional on the spatial reflection space gives both orders with $X$ for $u$ positive and negative sufficiently small. The time translation of the right packet in that space extends holomorphically to $|\operatorname{Im}u|<c r$ by [the tangential frequency bound](../07-Grids-and-energy/YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions), leaving an arbitrarily small fraction of the spatial clearance unused. The positive spatial shift removes the nonsurviving component of the packet.

For $u>0$ the time-space expression is
$$
       \langle F,(j_c^*Xj_c)e^{-uH_c} B_f e^{uH_c}G\rangle .
$$
This follows by shifting $G$ back before multiplying on the face and shifting the pair forward. A component killed by every positive shift gives zero. For $u<0$ it is
$$
       \langle e^{uH_c}B_f^*e^{-uH_c}F,(j_c^*Xj_c)G\rangle .
$$
Each expression extends from its real interval into the corresponding half strip with real width restricted by the clearance of $F,G$. Continue to $u=-it$ and use strong continuity there. The two readings range over a total family, since any positive-clearance compact reading can first be translated into the upper left quadrant and the matrix elements of its spatial translates are analytic by the same tangential bound in the time reflection space. This proves (2).

By (86) the physical $A$ has a self-adjoint left lift reducing the physical projection, of norm at most $\|A\|$ (or use the bounded self-adjoint lift by functional calculus). Compress it to $\mathcal H_c$ to obtain $\widetilde A$. It still reduces the physical sector, with $\widetilde A1=A1$, and (2) applies. For a general self-adjoint lift one can also integrate projections, or approximate in norm by finite spectral sums using the unital compression homomorphism on the reducing algebra.

## Endpoint products

First take $D=\sum_{ij}D_{ij} f_i(X_0)c_j(X_h)$ for two finite partitions into indicators of the indicated readings. Use
$$
            Y_h=\sum_{ij}D_{ij} B_{f_i}e^{-hH_c} B_{c_j}
$$
on $\mathcal H_c$. The [damped column bound (4)](YM4_Separated_Rows.md#a-bound-on-the-selected-heat-map) holds also on this space. For these multipliers the squared norm is just the reflected pair probability at separation $2s$ by the positive shift, so the partition bound (2) there suffices.

The column $Y_h1$ is the compression to $\mathcal H_c$ of the boundary prediction of $D$. In fact $e^{-hH_c} B_{c_j}1$ has the actual representative of the translated reading $c_j(X_h)$ conditioned on the time faces. Multiplying by $f_i(X_0)$ before the final compression gives precisely the prediction of the product. Similarly $Y_h^*1$ uses the conjugate reading with the two times reversed. Hence
$$
    \max(\|Y_h1\|,\|Y_h^*1\|)\le\|D\|_2,\qquad
    \omega([\widetilde A_\chi,Y_h])
                      =\mathbb E_\nu[(\overline{a_0}-a_h)D] .      \tag{3}
$$
For the second term use a common shift by $h$ following time reflection. Fixed bounded shifts of the selectors disappear in the ordered averages. The physical representatives are functions of the near row by [the remote-face argument](YM4_Remote_Face.md#return-to-the-original-predictions), so the change of the opposite face is harmless. First use the bounded approximations of those representatives and then their second-norm limit. Applying [the strip bound (6)](YM4_Separated_Rows.md#a-sum-with-a-heat-interval-between-the-measurements) on $\mathcal H_c$ proves (1) for these finite sums. Compression to just the physical sector at the middle heat would not justify (3).

## Joint readings with unbounded numbers of labels

At each cutoff approximate the bounded joint reading by a rectangular simple function, still bounded by $K$, with second-norm error tending to zero. This uses ordinary simple-function approximation on two finite rows at that cutoff. Write $D_{ij}$ for its table. The numbers of labels in the two partitions $E_i,F_j$ may now have no common bound.

At fixed $h$ centre the selectors at $h/2$ to have reflection in that plane. This changes bounded expectations by a vanishing amount in the selector averages. Use a subdivision with the midpoint on the lattice. Let $R_i$ and $S_j$ be the reflected norms of the indicators of $E_i$ on the first row and $F_j$ on the second, respectively. The [partition estimate (2)](YM4_Separated_Rows.md#joint-boundary-readings-at-separated-euclidean-times) gives
$$
                   \sum_i R_i +\sum_j S_j\le C_h                 \tag{4}
$$
in ordered upper limit, uniformly in the number of labels. The two sums are at least one by the triangle inequality. Normalise them to probability vectors $\rho_i,\sigma_j$.

For a uniformly bounded function $u$ of the whole first row, reflection gives
$$
  |\mathbb E_\nu[u(X_0) D]|
       \le C_h^2\|u\|_\infty
          \left\| \big(\sqrt{\rho_i}D_{ij}\sqrt{\sigma_j}\big)_{ij}
                                                     \right\|_{\rm op}.   \tag{5}
$$
This is the finite-cutoff inequality with the actual sums in (4) as constants for the centred selectors. The reflected vectors of $u1_{E_i}$ have norms at most $\|u\|_\infty R_i$ by positivity of the original measure. Divide them by $\sqrt{\rho_i}$ and the opposite vectors by $\sqrt{\sigma_j}$, omitting null terms. The squared sums of vector norms are at most $\|u\|_\infty^2(\sum R_i)^2$ and $(\sum S_j)^2$. The amplified scalar matrix inequality gives (5), also for a bounded function on the other whole row. It holds with additional bounded separate factors on the two rows, by the same proof. No small-time estimate is needed on $C_h$ in this step.

Here are details passing (5) to the limit. Use the probability Hilbert limit for the reference products $\rho\otimes\sigma$. Project the internal table $D$ onto the closed span of products of uniformly bounded separate label functions. This projection is the limit of conditional expectations $D_m$ on finite rectangular partitions of the two label sets, with fixed finite counts at each $m$. Indeed these finite spans are directed by refinement, and their projections are given by the limiting averages on each atom. Choose the averages at the cutoffs themselves and use arbitrary bounded values on null atoms. Thus $|D_m|\le K$. The operator norms on the right of (5) for $D-D_m$ tend to zero in the iterated order of the original limits followed by $m\to\infty$. To see this, whenever such a norm exceeds $\epsilon$, unit singular vectors as functions of the two labels can be taken bounded by $2K/\epsilon$ in supremum norm, by the singular vector equations. Their product has unit norm in the reference product and belongs to the separate span. Pairing with it costs at most the norm of the projection of $D-D_m$ onto that span in the limit.

The $D_m$ are Cauchy also in actual second norm. Apply (5) with $u=1$ to $|D_m-D_n|^2$, bounding the weighted operator norm by the Hilbert–Schmidt norm, then use $|D_m-D_n|\le2K$ and convergence in the reference product norm. The actual limit equals the actual orthogonal projection of $D$ on the separate label span, by (5) applied to $D-D_m$ with any two fixed bounded separate factors. In particular its actual norm is at most $\|D\|_2$. By (5) the two pairings with $a_0,a_h$ pass to this same limit. First use bounded near-row approximations, then remove the clips by the uniform bound on the tables. At each fixed $m$ the bounded coefficients pass to their scalar limits on the finite partitions. This proves (1) with the actual second norm, without a dimension factor or an interchange of the mesh and label limits.

For the real assertion let $a$ be real and of finite half-energy, as holds for the time average above by the bounded-variation multiplier. Clip each prediction separately at $K$ so that it still uses only its own pair of rows. Their squared norms sum to at most that of the input in expectation. Thus summing the first terms of (1) by Cauchy–Schwarz costs $O(\sqrt{b h})$ over $b/h$ increments, and the exponential terms cost at most $C K b e^{-g/h}$. The squared norm of the vector of unprojected increments is uniformly integrable by [the argument after (27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). The sum of squared clipping errors is bounded by the sum of the input squared tails above $K$, by conditional Jensen for $(|z|-K)_+^2$. This tends uniformly to zero by the same uniform integrability. Thus the sum of squared prediction norms tends to zero.

This treats exterior data on a compact part of one side of a plane. It does not identify the full interior family of microscopic row readings with Wilson kernels in a smaller double cone. Nor does it turn arbitrary time histories outside the sphere into readings of two rows.

## Using different exterior directions in one operation

For $A\in M_{R+d}$ the two rows in (1) may use different sides of the enclosing coordinate cube. In fact on **each** row one may use an arbitrary joint reading on the following finite union. Each compact piece is entirely beyond one of the six faces with a fixed positive margin. The pieces can be recursively divided into two groups with a positive gap between their projections on some coordinate axis, until reaching individual pieces. All these margins are in physical units. The $g$ in (1) need only be sufficiently small in terms of the clearances from the cube. The counting constants can depend on all the fixed gaps.

### Agreement of the extensions

Let $\mathcal H_0\subset\mathcal H_c$ be the closed complex span of all products of the compressed compact row multiplications at arbitrary real times applied to $1$, including the empty product. It reduces these operators and the translations. There is no assumption that this space equals the physical sector or exhausts $\mathcal H_c$.

For each of the six coordinate exterior half-spaces use the opposite lift of $A$ as above. Call its compression to $\mathcal H_c$ $A_j$. Use a single system of symmetric selectors for the coordinate cuts. Shifting a plane by a fixed compatible amount preserves the construction by translation of the representatives, with the vanishing change of the averaged selectors. The positions of the planes can thus be taken in the strict margins. All the $A_j$ have the same value $A1$ on the vacuum. If two exterior directions are perpendicular, the corresponding operators commute by (2) with the **same** family of readings placed well inside the intersection of the two exterior half-spaces, over an open range of real times.

The products of that common family on the vacuum have dense span in $\mathcal H_0$. To see this, fix any finite list of the compact readings. Each position can be translated independently into the indicated intersection, retaining an open set of translations. For a vector orthogonal to the common products the function obtained by pairing it with
$$
        U(z_1)B_1 U(z_2-z_1) B_2\cdots U(z_m-z_{m-1})B_m1
$$
vanishes there. Use the independent differences as variables. The joint spectrum on $\mathcal H_c$ satisfies $|\mathbf P|\le C H_c$ by the three [tangential bounds](../07-Grids-and-energy/YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions). In each difference variable take four independent directions with positive time component larger than $C$ times the spatial length. The half-plane uniqueness theorem on each of these lines extends the zero from an open product of intervals to all real differences. This proves density. Spatial placements initially on the compatible mesh suffice by continuity of translations.

Consequently $A_j$ agree as maps on $\mathcal H_0$, since their difference kills the vacuum and commutes with the indicated common products. An intervening perpendicular direction treats opposite faces. Their common compression $A_0$ to $\mathcal H_0$ commutes with every allowed individual reading for $|t|\le g$ and with all the products at those times. Also $A_0 1=P_{\mathcal H_0}A1$ and the same holds after time averaging. When $Y_h1,Y_h^*1$ lie in $\mathcal H_0$, this is enough for (3), since only their pairings with the vacuum column of the smeared operator enter.

### A spatial gap and the joint reading

First, for compact row multipliers $f,c$ on opposite sides of a coordinate gap,
$$
                              B_{fc}=B_f B_c.                     \tag{6}
$$
Indeed in (2) use multiplication by $f$ on the left. The right packet carrying $c$ has strictly positive spatial margin. At $u=0$ the two-cut functional is the matrix element of $B_{fc}$ by the same lattice integrals. Its limit from $u>0$ is the matrix element of $B_f B_c$ by strong continuity on $\mathcal H_c$. Use the total family of upper left readings from that proof.

For a bounded joint function $D$ on the two separated groups, even varying with the cutoff, $B_D$ belongs to the weakly closed algebra generated by the $B_f,B_c$ on the respective groups. The following argument is needed because the number of elementary products in $D$ may be unbounded. Consider matrix elements on any fixed finite collection of bounded positive-clearance readings $F,G$ displaced well to the left of both groups. Such vectors span densely as in (2). Use rectangular simple functions, with possibly growing partition sizes at the cutoff, and take $|D|\le1$.

Apply the [selected cell bound](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) to $(\Theta F)D G$, putting the packet in a sufficiently large comparison cell. In the sixteen copies separate the two groups of $D$ and the spectator readings in the gap direction, also separating their reflected positions in that direction. The projections have fixed empty gaps by the placement. Expand the empty powers in the transfer eigenbasis as in [the rule for joint functions](YM4_Joint_Observations.md#fixed-quotients-and-free-margins). Each interval containing one group of labels therefore carries a matrix-entry measure on eight copies of the labels. Its variation on any event $E$ is bounded by
$$
                    C\left[(\rho_1\otimes\cdots\otimes\rho_8)(E)\right]^\alpha
$$
where the parentheses mean the product measure evaluated on $E$, with some fixed $\alpha>0$ and references independent of the matrix indices. To see this, majorise the variation by using the absolute values of the two unit boundary vectors. The interval Hilbert–Schmidt square has two copies of the event. Drop the second indicator. On this doubled quotient the first eight copies have distinct sign triples in the three remaining coordinates. Separate the two projected positions in each of these coordinates in succession. At each separation sum the free transfer eigenvalues, and for an occupied interval use the same square-and-drop argument. More explicitly, a product-reference event bound with exponent $\beta$ at the next step gives an exponent $\beta/2$ on the matrix-entry measure. The resulting densities have uniformly bounded $L^p$ norm for some $p>1$ by integrating their distribution tails. Multiply the densities on separate groups and sum the absolutely convergent free trace weights. This gives a positive exponent at the preceding stage. At the last stage only one label group is left and its marginal is a reference. All empty widths are fixed, so [the rescaled mass bounds](YM4_Separated_Rows.md#retaining-the-time-direction) apply. This argument concerns arbitrary joint events on the eight copies.

Truncate the two densities for the groups of a chosen occurrence of $D$ at height $L$. The variation error tends to zero uniformly as $L\to\infty$ by the $L^p$ bounds and the fixed free traces. Holding all other labels fixed, the integral in that one occurrence costs at most
$$
        L^2\sup_{|v_i|,|w_j|\le1}
              \left|\sum_{ij}\rho(i)\sigma(j)D_{ij}v_i w_j\right| .
$$
Here $\rho,\sigma$ are the two corresponding label references pulled back to the original positions. The other occurrences cost their supremum bounds. The spectator interval factors have uniformly summable bounds by their fixed supremum norms and the empty transfer traces. Thus a vanishing weighted matrix operator norm as in (5) gives vanishing of the chosen matrix elements, taking the sixteenth root at the end. Finitely many references can be replaced by their average with a fixed change of constants.

Use the rectangular conditional expectations in the reference products from the proof of (5). They approximate the original table in that operator norm in the same iterated limits and have the same supremum bound. Hence the desired matrix elements are approximated by bounded sums of products as in (6), with the **compressed sum** bounded by one. Applying this to finite lists of matrix elements yields weak closure. Induct on the indicated spatial divisions. The algebra so obtained reduces $\mathcal H_0$, and its real time translates over the allowed interval commute there with $A_0$. Now the proof of (1) applies unchanged to arbitrary joint readings on the two rows of these regions, using the partition bound for a compact box containing the whole union.

The positive spatial gaps here are used to pass a joint reading through the transfer expansion. The argument does not bound the same approximation uniformly as those gaps close.

## Intermediate observation times

In (1) allow $D$ to use all the compact spatial readings just described at times
$$
          0=t_1<\cdots<t_m=h,\qquad
          \sigma=\min_j (t_{j+1}-t_j)\ \ge\ h\exp(-g/(16h)).       \tag{7}
$$
The same bound holds uniformly, including the prediction statement for a real column. The times and the finite number $m$ are fixed before the ordered Wilson limits and may then vary with $h$. In particular one can observe a growing number of rows with arbitrary joint dependence. Use compatible positions and midpoints.

### Passing the heat through the intermediate readings

First take separate finite label sets and let $B_{j,i}$ be the compression to $\mathcal H_0$ of the indicator of label $i$ at the $j$th observation, brought to zero time. Put
$$
         Y=\sum_{\mathbf i}D_{\mathbf i}B_{1,i_1}
                 T_{t_2-t_1}B_{2,i_2}\cdots T_{t_m-t_{m-1}}B_{m,i_m},
$$
using the heat on $\mathcal H_0$. In a positive gap the heat of a compressed reading is the shifted reading with its full upper list, since any component lost at zero time is killed by the positive shift. More precisely, for $F$ a positive-clearance reading, multiplication on the near face gives the boundary representative of $f(X_0)F$ before projecting to the surviving space. A positive shift gives $[\tau_s(f(X_0)F)]$. Induct from the last label, using reduction by $\mathcal H_0$ at each compression. The endpoint argument in (3) therefore applies to the entire table. It also bounds the norm of a suffix on the vacuum, or of the adjoint of a prefix on the vacuum, by the supremum bound of its coefficient table.

Insert $A_0$ in the $j$th gap by replacing its heat with
$$
      e^{i(z-it_j)H_c} A_0 e^{-(t_{j+1}-t_j+i(z-it_j))H_c}
             \qquad (t_j<\operatorname{Im}z<t_{j+1})
$$
on the reducing space. On the intervening horizontal lines the two expressions agree for $|\operatorname{Re}z|\le g$ by commutation. Thus they glue continuously and holomorphically to one function $F$ by Morera's theorem. Its outer two values are the two orders used in (3).

In each gap one distance to an end is at least $\sigma/2$. If it is the distance from the lower end, fix the prefix labels, sum the suffix with these coefficients and use its vacuum bound $K$. For the prefix $L_{\mathbf i}$ with the fixed labels sum $\|T_{\sigma/2}L_{\mathbf i}^*1\|$. The squares are probabilities of identical label strings in the two reflected copies, whose time levels have minimum gap at least $\sigma$. Thus [the product estimate (1)](YM4_Separated_Rows.md#joint-boundary-readings-at-separated-euclidean-times) followed by Cauchy–Schwarz gives at most $\exp(C\sigma^{-6})$ for the sum of the norms. If the upper distance is larger interchange prefix and suffix. Rounding $\sigma/2$ down by a fixed factor on the mesh is harmless. We have
$$
           |F(z)|\le K\|A\|\exp(C\sigma^{-6})
$$
on the rectangle. On the two outer horizontal sides the bound is $\|A1\|\|D\|_2$. For the logarithm of the modulus divided by $\|A1\|\|D\|_2+e^{-g/h}K\|A\|$, a harmonic majorant is
$$
       (C\sigma^{-6}+g/h)
       \frac{\cosh(\operatorname{Re}z/h)
             \cos((\operatorname{Im}z-h/2)/h)}{\cosh(g/h)\cos(1/2)} .
$$
It is bounded by $C_g$ for $|\operatorname{Re}z|\le g/4$ by (7). Integrate by parts as in [the short interval estimate](YM4_Separated_Rows.md#a-sum-with-a-heat-interval-between-the-measurements) to get (1).

### Tables growing with the cutoff

For completeness the two-label argument alone would not justify the passage for a general table. Work at fixed $m,h$ and let the finite partitions in the table be arbitrary at each cutoff. For a bounded function $u$ of the whole first row consider the signed or complex measure on the labels
$$
                  \mu(\mathbf i)=
            \mathbb E_\nu[u(X_0)\mathbf1_{\{I=\mathbf i\}}].
$$
Use the same argument for the last row and include $u=1$. There are product references $r=\bigotimes r_j$ for which the density $\mu/r$ is bounded in supremum norm uniformly in label counts in the ordered limit, by domination (1) in the separated-rows note. In addition, at **each** split $(1,\ldots,j)\mid(j+1,\ldots,m)$ the density, viewed as a matrix between the two corresponding probability $L^2$ spaces, differs in Hilbert–Schmidt norm by $o(1)$ from one with bounded trace norm. These bounds may depend on $m,h$.

To verify this last assertion centre the selectors at the middle of that gap. The total variation change for bounded readings is $o(1)$ in the ordered limit. Include the product references for all these finitely many choices in the average of the references at each individual time. Then both densities are bounded, so the first-norm change implies second-norm change. At the chosen reflection the matrix of the measure is a cross Gram matrix of vectors indexed by prefix and suffix labels. Each squared norm is bounded by the probability of the corresponding repeated string at the reflected times, times $\|u\|_\infty^2$ on the side with the insertion. This holds for a bounded whole-row function by positivity of the selected measure. Include in the individual references the factors from the repeated-string estimates as well. Each vector norm is then bounded by a constant times the product of the reference probabilities for its string, by the geometric-mean bound. Divide each vector by the square root of that product. The two resulting vector families have bounded sums of squared norms. Their cross Gram matrix, which is the density in normalised coordinates, has the claimed trace norm by the Hilbert–Schmidt product inequality. The construction of the references is independent of the choice of $u$.

We spell out the tensor consequence. At each split the rank-$k$ approximation error in second norm is at most $C_{m,h,u}/\sqrt k+o(1)$ by the singular value bound. For one coordinate $j$ project onto the leading prefix space up to $j-1$ and the leading suffix space from $j+1$, leaving $j$ free. The projections commute, and the error is at most twice the indicated bound. With orthonormal bases in those two spaces the coefficients are at most $k^2$ functions of the single label $i_j$. They are uniformly bounded by the original density bound by Cauchy–Schwarz in the other labels. At the first or last coordinate use the constants for the absent space. Approximate the functions by step functions on a common finite partition using a finite mesh of their bounded ranges, with error as small as desired at fixed $k$. Thus projection onto that partition on coordinate $j$ alone approximates the density to the same accuracy up to the chosen error. Multiply the commuting one-coordinate projections, adding the finitely many errors. This puts the density in the closed span of separate products in the reference probability limit.

Project the bounded table $D$ onto this same span using rectangular conditional expectations as in the two-label proof. The pairings against $\mu$ are preserved by the density assertion. For $u=1$ this is still true after multiplication by any product of bounded separate label functions. Product domination gives convergence of the rectangular approximations also in actual second norm, so their actual limit is the conditional projection of $D$ and has norm at most $\|D\|_2$. This proves (1) with no restriction on the growth in the number of labels. Approximation of the whole-row arguments by bounded ones and the clipping argument for the successive intervals are unchanged. The use of (7) is solely in the strip bound after these fixed-geometry passages.

## Both sides in the same prediction

Let $A=A^*\in M_{R+d}\cap M_{R-d}'$. Keep the exterior readings above and in addition allow **all the averaged adjoint square variables** of [the sharp multiplication result](../02-Reconstruction/YM4_Sharp_Multiplication.md) assigned in the smaller ball, with clearance for $|t|\le g$ and their supports in a fixed compact box. Each has its own fixed positive transverse range and satisfies the hypotheses of that result. The variables need not be spatially disjoint. Use the joint probability sigma field of their limiting row values and the admitted exterior readings at the times of (7). Then (1) holds for any bounded $D$ of that sigma field, with the same estimate for the successive predictions. There is no growth factor for the number of squares, the degrees of functions of them, or the number of terms in a joint expansion.

To prove this take one bounded real function $B$ of an admitted square. Its multiplier on $\mathcal H_c$ reduces the physical sector and restricts there to an element of $M_{R-d}$ by [the multiplication identity (1)](../02-Reconstruction/YM4_Sharp_Multiplication.md). It also reduces $\mathcal H_0$, since it is a compressed bounded compact row reading. Indeed bounded Lipschitz functions are represented by the same functions at the cutoff, and bounded Borel functions follow by bounded strong approximation or spectral projections. The common extension $A_0$ above acts on $\mathcal H_0$ by compression of any $A_j$. On $1$ and $B1$, both of which lie in the physical sector and in $\mathcal H_0$, $\alpha_t(A_0)$ therefore agrees with physical $\alpha_t(A)$ followed by projection to $\mathcal H_0$. The inner order now gives
$$
                       [\alpha_t(A_0),B]1=0,\qquad |t|\le g .
$$
This is an operator identity on $\mathcal H_0$ as well. Both operators commute with the common family of compact row readings translated sufficiently far in an exterior coordinate direction with real times in a small open interval, by (2) and the common extension. Take the displacement far enough for the entire indicated time range. Their products on $1$ are total in $\mathcal H_0$ by the positive-energy argument above. Thus the commutator kills a dense set. The exterior step uses the outer order of $A$.

Products of these interior functions remain true multipliers on the surviving space. In particular compression of their product with an exterior row reading is the product of the corresponding compressions. The sum-with-heat proof now works with finite partitions in both sets of measurements. For the limiting interior variables one can first use intervals with continuity endpoints for their laws, which have literal compact representatives by convergence of the path averages in probability. The column sums and the strip bound use the partition estimates on the enclosing box, independently of the interior approximation. Finally approximate any bounded function of the indicated joint sigma field in second norm by conditional expectations on finite partitions with the same supremum bound. Thus the estimate is simultaneous for the two sides.

This is a statement about the sigma field generated by those limiting interior variables. It does not allow new interior labels obtained by resolving the cutoff errors of the path averages, or identify that sigma field with all the interior links.
