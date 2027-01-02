# The two-sided pairing at the largest signal scale

This argument uses [the product estimate construction](YM4_Rescaled_Products.md). It keeps both crossing relations, including products that occupy both allowed regions in the same correlation. The normalisation here is different and matters when the ratio in (AL) is large.

Fix $R$, $s_n\to0$, $d_n/s_n\to0$, and $H_n=s_n H$. Let $v_n$ be centred Hermitian admissible columns with
$$
       \sup_{n,l>0}\|\mathbf1_{[l,2l]}(H_n)v_n\|^2\le C .         \tag{1}
$$
Their full norms need not be bounded. Use the arrays (1) of the product estimate, of arbitrary fixed finite degree with positive energy transfers.

**Claim.** The following pairings tend to zero:
$$
                       \langle v_n,Y_n\rangle\longrightarrow0      \tag{2}
$$
if at least one position in each tuple escapes the layer in scaled units, or if the diameter of every tuple in scaled units tends uniformly to infinity. It suffices that one or the other alternative hold on each tuple. The separated sites can have the **same limiting normal**. A fixed compactly supported continuous multiplier on $H_n$ away from zero can also be inserted.

For the remaining arrays we obtain a more precise conclusion. On each all-near sector in the construction below, the measured distribution of $v_n$ is invariant under **independent** boosts along the outward normals of the separate positions after coalescence. This statement concerns a vector defined on compact positive energy intervals. It does not assert that the whole sequence has a Hilbert limit without the band restrictions.

## Why (1) applies to the ratio problem

For a sequence of putative violations set $\delta_n=D_{a_n}(0,d_n)$ and choose $s_n$ maximising $(s/d_n) D_{a_n}(s,d_n)$ on $[d_n,R]$. Denote the maximum by $M_n$. For $M_n/\delta_n\to\infty$ take the centred columns divided by $\sqrt{M_n}$. The [dyadic bound and the energy of the selected interval](YM4_Boundary_Correlation.md#where-a-large-ratio-must-occur-on-the-original-symmetric-transfer) give (1) and
$$
         \|\mathbf1_{[c_*,6]}(H_n)v_n\|^2\ge 1/12                 \tag{3}
$$
with fixed $c_*>0$. Here $d_n/s_n\le\delta_n/M_n\to0$. The argument of this note applies on subsequences with $s_n\to0$. A positive limiting comparison time is a separate case.

**All the product arrays in a range of scales.** If in addition
$$
                 \frac{\delta_n s_n^2}{M_n R d_n}\longrightarrow0,        \tag{3a}
$$
then (2) holds for **every** array (1) of the product proof. In particular this applies whenever $s_n^2\le C R d_n$. This conclusion uses the [finite boost estimate through the sphere](YM4_Finite_Boost.md#moving-the-measured-part-through-the-sphere) as well as the independent boosts below.

## Passing the signed wedge orders

Use a Hilbert ultralimit, first with the grouping, omissions and coalescence of [the product construction](YM4_Rescaled_Products.md#grouping-the-sites). The target probes and the approximating positive-transfer probes there have energy supports in a common compact subset of $(0,\infty)$, since the transfer intervals add. Thus the errors in their norms give errors in pairing with $v_n$ by (1). The omitted coefficient mass can be arbitrarily small.

Use the direct sums of tensors, sector isometry $V$, positive time generators $H_j$ and $H_*=\sum H_j$ of that construction. On any compact interval $I\Subset(0,\infty)$ define the vector
$$
    v_I=\mathbf1_I(H_*) V^*(\chi(H_n)v_n)_{\mathcal U}
$$
with $\chi$ continuous, compactly supported away from zero, equal to one on $I$. The definition is independent of $\chi$ by intertwining, and compatible on nested intervals. Denote the resulting vector on bands by $v$. Its squared norm between $l$ and $L$ is bounded by $C'(1+\log(L/l))$ by (1), using a cutoff supported between $l/2$ and $2L$. In particular a continuous multiplier with summable squared suprema on the dyadic intervals gives a Hilbert vector; apply it by exhaustion of the bands. The same operation commutes with the projected limit.

For a physically realised differentiated probe $F_n$ corresponding to a tensor array $\xi$, the pairing with $v_n$ passes to $\langle v,\xi\rangle$ by spectral truncation. At low energies this follows from (7) of [the product construction](YM4_Rescaled_Products.md#low-frequencies-in-the-physical-correlations) and
$$
  |\langle v_n,\mathbf1_{(0,l]}(H_n) F_n\rangle|^2
       \le C' l\int_{(0,l]}E^{-1}\,d\mu_{F_n}(E) .
$$
At high energies use the bounded norm of $H_n F_n$ from the differentiated Gram estimate and the summable dyadic tail after moving one inverse power onto $v_n$. This justifies the passage without treating $v_n$ as a bounded sequence.

For a sector with a far position, take the near positions strictly in the outward wedges, with positive margins, and translate the far position by any fixed time. The imaginary pairing with $v$ vanishes for every such time by the original two orders. This applies first to the commonly differentiated arrays, and to their time derivatives. For instance use $iH_* \widehat k(\epsilon H_*) v$ with a real even smooth time average supported on $(-\epsilon,\epsilon)$, inside the margins. This is a Hilbert vector. Move the derivative and average to the probes. The entire far-sector proof following (8) of the product construction applies to that vector: the far time spectrum is strictly positive, so the full pairing is zero; translations then remove the near wedge margins. Take $\epsilon$ to zero on bounded bands. This proves $v=0$ there.

Consider a sector where all positions are near. Keep the subsets and directions in the product proof unchanged. Choose **any** sign $\tau_j=\pm1$ at each position of the ordered tuple of cubes. The wedge conditions may be imposed with these signs or the reverse signs. The original crossing condition applies to a product with mixed signs because **each** factor is on a permitted side and the original insertion commutes with the entire product. The boost and conjugation formulas give
$$
   L_\tau=\operatorname{Fix}(J_* e^{-\pi K_\tau}),\qquad
   L_\tau'=L_{-\tau},\qquad
   K_\tau=\sum_j\tau_j K_j,\qquad P_\tau=\sum_j\tau_j P_j .
$$
Here $K_j$ are the first-axis boosts in the independent factors, and $L_\tau$ uses the right wedge for sign $+$ and the left for sign $-$. The reflection $J_*$ is the same for either choice. The chart construction permits independent boosts of all near factors, since their time and normal coordinates stay bounded under every fixed such motion. The cyclicity and graph proof uses translation in the selected signs, then the common boost with these signs. The closure argument is the one in [the real chart calculation](YM4_Rescaled_Pairing.md#the-real-spaces-in-each-chart).

Write $B_\tau(t)=e^{itK_\tau}$, $D_\tau(x)=e^{ixP_\tau}$, and $L_\pm^0=H_*\pm P_\tau$. Choose the sign of the right boost so that $B_\tau(t)L_\pm^0 B_\tau(-t)=e^{\pm t}L_\pm^0$, with the corresponding assignment of the two labels. Interchanging the two labels throughout has no effect. For every $\epsilon>0$,
$$
       D_\tau(2\epsilon)\, i L_\pm^0\,\widehat k(\epsilon H_*)v
                        \ \in L_\tau .                            \tag{4}
$$
Here is the detail that permits **opposite signs at nearly parallel normals**. Take a generating array $\xi$ in $D_\tau(-2\epsilon)L_{-\tau}$ with strict margins, with the individual timelike derivatives but before imposing common subset derivatives. For the directions $D_J$ of the product proof, replace the vector by the real finite difference
$$
                          \prod_J(1-D_J(t_J))^p\xi ,
                       \qquad T\le t_J\le 2T .
$$
Take $T$ fixed and sufficiently large for this array. At any term of the expansion each factor either stays at its initial location or moves outward by at least $T/2$ in its normal coordinate. All nonzero changes have positive normal component, even in a subset that includes both signs. The initial normal and time coordinates are uniformly bounded. Consequently every moved factor ends strictly on the exterior side, and every unmoved factor stays on its prescribed side. Both assertions allow time translations up to $\epsilon$ and a small further signed translation. The transverse extent is still $O(L_n)+O(T)$, so the spherical correction goes to zero. Thus the original two crossing identities hold on **every endpoint term** for all sufficiently large indices.

The physical sum of this finite difference represents exactly the isometric image of the tensor difference and obeys the band-tail bounds needed above. Indeed the integral formula for the difference in the product proof writes it as a compact integral with all common derivatives. The bounds (3), (5)–(7) there are uniform over these fixed compact integration ranges. Riemann approximation in the physical sum norm follows by applying the same Gram estimate to one more translation derivative, and in the tensor sum by the single-factor estimates. The paths used for this norm calculation can go through the forbidden region. The crossing relations are used only in the finite expansion at the endpoints.

Apply the smooth time average and differentiate in either the time or signed spatial direction at those endpoints. These moves are available on the individual physical factors and commute with the finite differences. Moving these derivatives onto $v$ means a bandwise identity followed by summation, using $|P_\tau|\le H_*$ and rapid decrease at the upper end. The resulting vectors are bounded in Hilbert norm at fixed $\epsilon$. Average each $t_J$ over $[T,2T]$ and then let $T$ increase. The difference products tend strongly after averaging to the identity by the zero-kernel proof for $Q_J$ in the product construction, which uses the **common outward** boost independently of $\tau$. This recovers the imaginary zero on the original generating arrays. Symplectic duality gives (4).

## Removing the displacement and the derivatives

Fix a band $I=[l,L]$ in the strictly positive axis, $Q=\mathbf1_I(H_*)$. On $0\le\operatorname{Im}z\le\pi$ form
$$
   F_{\epsilon,\tau}(z)=\frac{Q H_*^{-1}}{2i}
        \sum_{\pm}e^{\mp z}\,B_\tau(z) D_\tau(2\epsilon)
                  i L_\pm^0\,\widehat k(\epsilon H_*)v .
$$
By (4) each vector after $B_\tau(z)$ is in the required exponential domain. Thus the function is continuous on the closed strip and holomorphic inside. On the edges it has the values
$$
 \begin{split}
 F_{\epsilon,\tau}(t)&=Q B_\tau(t) D_\tau(2\epsilon)
                                      \widehat k(\epsilon H_*)v,\\
 F_{\epsilon,\tau}(t+i\pi)&=J_* F_{\epsilon,\tau}(t).
 \end{split}                                                       \tag{5}
$$
The lower equation uses the two light components together, so no division by a possibly zero light component occurs. For the upper equation use $e^{-\pi K_\tau}\zeta=J_*\zeta$ on each of the two vectors in (4). The factors $e^{\mp z}$ both pick up a minus sign, exactly compensating conjugation of $1/(2i)$. The conjugation commutes with the real boost action and fixes $H_*$.

The band on the right in (5) requires only energies between $l e^{-|t|}$ and $L e^{|t|}$ before boosting. Its norm is bounded by $C_I\sqrt{1+|t|}$ uniformly in $\epsilon$, and its lower value tends uniformly on compact real intervals to $Q B_\tau(t)v$. The two boundary convergences extend uniformly to compact subsets of the closed strip. To check this multiply a difference by $\exp(-(z-t_0)^2)$ and apply the maximum principle. For each fixed pair of parameters the interior growth before multiplication is at most a constant times $e^{|\operatorname{Re}z|}$ by the two endpoint norms in the boost strip. On the edges the polynomial bounds control the tails uniformly and convergence applies on compacts. The same estimate on a single function, at $\operatorname{Re}z=t_0$, gives the bound $C'_I\sqrt{1+|t_0|}$ throughout the strip, independently of $t_0$.

Perform the same construction for $-\tau$ and replace $z$ by $-z$. The two limits agree on the real axis, and their values at heights $\pi$ and $-\pi$ agree by (5). They glue by Morera and extend periodically to an entire function. The bound $C'_I\sqrt{1+|\operatorname{Re}z|}$ implies that its derivative is zero by Cauchy's estimate on large circles. Thus, on every such band,
$$
                     Q B_\tau(t)v=Qv\qquad(t\in\mathbb R).         \tag{6}
$$
Real boosts carry compact positive bands into compact positive bands. The equalities may therefore be composed on the distribution $v$. Taking the all-positive boost and the inverse of the one with one position reversed gives invariance under boosting that position alone. This is an output of the two crossing relations for the rescaled correlations. No geometric dilation of the Wilson law has been used.

## Two independent groups

Here a group means one position after coalescing centres at bounded scaled distance. Use the locally finite joint spectral measure of the time and first spatial translations of all the groups on $v$, defined consistently on compact total-energy bands. Every group has strictly positive energy almost everywhere, by the single-factor assertion in the product proof. The measure is invariant under the independent boosts by (6).

If $v\ne0$ and there are two groups, restrict to a set of finite positive measure with total energy bounded above and below, on which one light component of each of the two groups lies in $[c,C]$, $0<c<C<\infty$. Such a set exists by exhaustion. Boost the two groups independently with signs expanding those components, with rapidities $jL_0,kL_0$, $1\le j,k\le m_0$, $e^{L_0}>C/c$. The resulting sets are pairwise disjoint and have equal measure. All have total energy between $c/2$ and $C'e^{m_0L_0}$. By (1) their union has measure $O(1+m_0)$, contradicting growth like $m_0^2$. Therefore $v=0$. This proves (2) on these sectors. If the diameter of a tuple diverges in scaled units, at least two positions remain after the coalescence step. The same conclusion for the stated arrays follows from their approximation in the isometric images and the band bounds at the start of this note.

## What one normal still allows

In the one-group case the joint spectral measure of $H_*,P_\tau$ for the all-positive signs is invariant under their boost. On the open cone write $E=m\cosh\theta$, $p=m\sinh\theta$, $m>0$. It is $d\rho(m)\,d\theta$ there. This follows by translation invariance on the rapidity coordinate, first on compact intervals of $m$ away from zero. On the two open null rays it is a constant times $dE/E$ on each. Denote the sum of those constants by $c_0$. The measure $\rho$ is finite: in the energy interval $[l,2l]$ every $m\le l$ contributes at least $2\log 2$ of rapidity length. Use (1) and increase $l$.

Consequently the band distribution obeys the exact formula
$$
       t\int E e^{-tE}\,d\mu_v(E)=
           c_0+2\int_{(0,\infty)}\int_0^\infty
                   e^{-\sqrt{r^2+t^2m^2}}\,dr\,d\rho(m) .         \tag{7}
$$
Use $r=t m\sinh\theta$ on positive rapidities. This quantity is nonincreasing in $t$, strictly so if $\rho$ has positive mass. In particular a nonzero response in this sector has a nonzero limiting signal as $t\downarrow0$. The distribution need not have finite total norm. The dyadic estimate alone does **not** rule it out: a constant density in rapidity has exactly the allowed growth. The proof concerns the measured sectors and does not bound the norm in (3) by their contributions.

To prove the assertion under (3a), only one near position after coalescence remains. Keep the finite coalescence bound fixed. The class products have uniformly bounded norm and strictly positive compact energy transfer. After the final time convolution and the truncation of the earlier time weights in [the coalescence argument](YM4_Rescaled_Products.md#coalescing-positions), the base kernels are in cones of bounded scaled radii about the corresponding representative centres. There is bounded multiplicity of tuples per representative centre at this fixed coalescence bound. A single convolution on the vacuum is exactly a compact positive spectral multiplier. Use the two Hermitian parts of the base kernels and apply (9) of the finite boost estimate. For nonidentical final weights one may choose the **same** final multiplier for all these tuples, equal to one throughout the common positive band. Uniform approximation for an additional continuous multiplier on the compact band follows by the norm bound on the arrays and (1). Removing the fixed time truncation and the coefficient omissions gives (2). None of these approximations need a rate in $d_n$.
