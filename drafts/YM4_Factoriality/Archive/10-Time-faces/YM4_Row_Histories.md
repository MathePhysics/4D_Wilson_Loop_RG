# The row representation of short Wilson histories

Use the [selected stationary Wilson transitions](../../Working/YM4_Two_Row_Currents.md#a-reversible-transition-with-the-selected-vacuum-equal-to-one) and the isometry $j$ of the cyclic sector into the probability space of the row, $j\Omega=1$. The ordered limits of the cutoff, period and vacuum selection are taken first. Write $T_u=e^{-uH}$ and $U(s)=e^{isH}$. Each observation in this note is a bounded physical measurement acting by multiplication under $j$, with its compact reading on the selected histories. For the averaged adjoint squares this uses [the multiplication result](../02-Reconstruction/YM4_Sharp_Multiplication.md) with its hypotheses, including the spread kept strictly positive. The measured sets together fit in a fixed spatial box. None of the estimates require disjoint spatial supports.

At times $0=t_0<\cdots<t_m=h\le1$ use finite partitions with projections $P_{a,i}$ and gaps $u_a=t_a-t_{a-1}$. For a scalar table $|D|\le1$ form
$$
 W(D)=\sum_I D(I)P_{0,i_0}T_{u_1}P_{1,i_1}\cdots T_{u_m}P_{m,i_m}.
$$
Dummy observations are allowed. All the following bounds are independent of the number of times, the smallest gap, the number of outcomes and the table.

## Measurement of a germ

On the selected probability space, $I$ is the actual record. By repeated Markov conditioning,
$$
             jW(D)v=\mathbb E[D(I)(jv)_h\mid X_0],                \tag{1}
$$
where $X_0$ is the entire row. At each conditioning the prediction belongs to the physical space by heat intertwining and the next multiplication preserves that space. Linear expansion is needed only at fixed finite grids. Hence $\|W(D)\|\le1$. On a window straddling zero we translate its left end to zero.

Suppose a bounded variable $Y$ belongs for every $a>0$ to the completed probability field of the specified temporally continuous measured variables at times in $[-a,a]$. Then $Y$ is a row variable, its multiplication reduces $j\mathcal H$, and $W(D_n)$ and $W(D_n)^*$ converge strongly to the corresponding multiplier and adjoint for uniformly bounded finite tables converging to $Y$ in probability in shrinking windows. No restriction on the temporal meshes is needed here.

Indeed $Y$ has continuous translates in probability second norm by approximation by functions of finitely many measured variables, using first bounded continuous functions of them. It belongs to the continuous part of the germ, hence to the row by [the two-end conditioning formula (7)](../07-Grids-and-energy/YM4_Separate_Times.md#the-continuous-part-of-a-germ). Explicitly for a positive displacement $s$ the pairing with its translate equals the pairing of its two row predictions through $T_s$, by approximating on disjoint shrinking windows. As $s$ decreases to zero the first pairing tends to $\|Y\|^2$ and the second is at most the squared norm of the row projection. Translating a whole shrinking window to start at zero changes its limiting variable by a vanishing second norm. Now in (1) replacing $(jv)_h$ by $(jv)_0$ costs at most $\|D\|_\infty\sqrt{2\langle v,(1-T_h)v\rangle}$. Truncation of the latter row function handles the replacement of the table by $Y$. The reversed conjugate table proves the adjoint assertion, since time reflection fixes the row and preserves the stationary law. Existence of finite approximations follows by conditional averaging on finite partitions. This establishes the action on the physical space. It does not assert membership of the multiplier in the local algebra of the measurements.

## A bound for cutting off individual real time differences

Fix $b>0$ and an even real Gevrey function $\chi$ of order $1/\beta$, $5/6<\beta<1$, equal to one on $[-b/2,b/2]$ and zero outside $(-b,b)$. Replace any set of the heat factors by
$$
        R_u=\int_{\mathbb R}\chi(s)\frac{u\, U(s)}{\pi(s^2+u^2)}\,ds .
$$
Write $W_R(D)$ for the changed word. Then
$$
                    \|W_R(D)-W(D)\|\le C_b h .                   \tag{2}
$$
The constant can depend on the common spatial box and the chosen cutoff profile. The bound holds for **arbitrary incoming vectors** on both sides. The same proof gives a bound $C_b h^k$ on the sum in norm of all expansion terms containing at least $k$ remainders, with a constant depending on $k$.

To prove this, let $Y_i$ be the interval operators of a partition of one whole subhistory, including its internal heats. We use the [Wilson interval estimate (27)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors). For $0<s\le1$ it gives
$$
 \sum_i\|T_sY_iT_s\|\le e^{C s^{-5}},\qquad
 \sum_i\|T_sY_i v\|\le e^{C s^{-5}}\|v\|.                        \tag{3}
$$
The second bound for a whole interval requires more than the single-row estimate. We prove it below. We require it only for histories of genuine measurements as in (1).

### A positive operator estimate on the entire history

For probability weights $p_i>0$ put
$$
           A=\sum_i p_i^{-1}Y_i^* T_{2s}Y_i.
$$
There is a choice with $\|A\|\le\exp(C s^{-5})$. Cauchy–Schwarz in the $p_i$ gives (3).

First, the norm of $A$ is determined by the ordinary vacuum moments,
$$
                     \|A\|=\lim_n\langle1,A^n1\rangle^{1/n}.    \tag{4}
$$
In fact take the same formula on the entire continuous row space, with the stationary Markov transition and multiplications there. The operator is positive self-adjoint and maps nonnegative functions to nonnegative functions. For any bounded $v$,
$$
             \langle v,A^n v\rangle
                    \le\|v\|_\infty^2\langle1,A^n1\rangle .
$$
Bounded vectors are dense on this larger space by clipping. For any $a$ below the norm there is such a vector with nonzero spectral component above $a$. This proves (4) there. The physical subspace reduces the heats and measurements and contains $1$, so the moments and the norm agree. This reasoning never requires that all clipped vectors belong to the physical sector.

Use first compatible times and finite partitions by continuity sets of the genuine readings. Choose $\delta=2uL^{-j}$ comparable to $s$ with $8\delta\le s$. Extend the history of length $l\le1$ by empty heat on its output to a length $l'$ in $\delta\mathbb Z$ with $\delta\le l'-l\le 2\delta$. Put $K_i=T_{l'-l}Y_i$. It suffices by the heat order to use $K_i^* T_{4\delta}K_i$ in place of $Y_i^* T_{2s}Y_i$. The $n$th moment of the new sum is the expectation of $n$ consecutive pairs with equal labels on their reflected halves, each pair weighted by $1/p_i$. Consecutive pairs may share an endpoint. This is the ordinary Markov identity (1) including products of measurements at the very same time. We estimate this positive reading before the cutoff is removed.

Use a spatial cell of fixed side $d$ as in [the spatial cuts for (8)](YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets), large compared with the spatial support and the auxiliary spatial intervals there. Use a temporal cell of width $b_n$ a power of $L$ times the length unit with room on both ends for empty intervals of length at least one and $b_n\le C(n+1)$. Both cell widths divide the original large periods in even counts at the period stage. Apply the [selected cell inequality](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) with these widths, shortening to two cells in each direction. We detail the dependence on $n$. Trace Hölder first uses time width $b_n$ and the two selector intervals, with $n$ fixed until after selection. The distant selector ratios tend to one with this fixed removed width. The time array is then reflected in the three spatial directions with width $d$. In the unnormalised array the decreasing even-count bound is just Schatten norm monotonicity on each normal transfer. Use the rescaled transfers with the same extensive subtraction at all periods, as in [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3677). The inverse original mass to the power of the cell volume fraction costs $\exp(C b_n d^3)$ by the pressure comparison. The remaining integral is the sixteenth root of the **unnormalised rescaled** array of periods $(2b_n,2d,2d,2d)$. Thus no lower mass of a long thin rectangle is needed.

Apply the three spatial axial and two diagonal cuts of [the separated-row geometry](YM4_Separated_Rows.md#retaining-the-time-direction). Only spatial positions enter these five cuts. Choose $q,W,a,c$ there to fit the spatial projection. The long time direction is retained. After the cuts there are two spatial copies per time group, separated by the fixed final $x$ gap, and the second time group is the reflection of the first. The time direction has no twist. All empty factors have logarithm at most $C(n+1)s^{-5}$. In fact the periods of the quotients have coordinates in $\delta\mathbb Z$, the volumes are $O(n+1)$, and the [empty trace comparison](YM4_Separated_Rows.md#retaining-the-time-direction) costs at most $C(n+1)\delta^{-4}(1+|\log\delta|)$. One can increase the fixed spatial cell in advance for the strict margins. No cut subdivides the history or its labels.

Here is the estimate at one such final branch, in the rescaled transfer units of that quotient. Denote its empty time transfer by $S_t$, and write $K_{ij}^{\rm lat}$ for the interval kernels of length $l'$ with the two spatial labels, transporting the appropriate spatial reflections. They are nonnegative and sum to $S_{l'}$. Define
$$
       G_{ij}=S_\delta K_{ij}^{\rm lat},\qquad
       \mu(i,j)=\operatorname{Tr}(G_{ij}^*S_{l'+\delta}).
$$
This measure is the unnormalised two-packet law with temporal period $2(l'+\delta)$. For unit vectors $\phi,v$,
$$
       \sum_{ij}\frac{|\langle\phi,G_{ij}v\rangle|^2}{\mu(i,j)}
                             \le1 .                               \tag{5}
$$
Indeed apply Cauchy–Schwarz with kernel weight $G_{ij}(x,y)S_{l'+\delta}(x,y)$, then sum the other factor using $\sum G_{ij}=S_{l'+\delta}$. Zero masses are omitted. This is [the kernel inequality (9)](YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets).

The final spatial cut along $x$ on this shortened quotient gives
$\mu(i,j)\le \exp(C s^{-5})p_i p_j$ with a probability vector common to all the finitely many spatial branches and reflections. Indeed use the two free spatial powers at the fixed gaps. For each eigenindex pair the sum over a packet's labels of the absolute occupied matrix entries is bounded by the empty occupied norm, by the nonnegative kernels applied to the absolute boundary vectors. Splitting each free eigenvalue equally between the two packets gives product weights with sums bounded by the two half-gap traces times the empty norm, as in [the estimate after (3)](YM4_Separated_Rows.md#the-order-of-the-last-two-transfers). Here the shortened time period is a multiple of $\delta$ and is bounded independently of $n$. Average the normalised references and include a uniform probability with weight $1/2$ to keep every entry positive. These references are independent of $n$ because the shortened branch and its label readings are the same for each occurrence.

Expand one more $S_\delta$ in an eigenbasis and apply (5) at each output eigenvector. This yields
$$
   \sum_{ij}\frac{\|S_{2\delta}K_{ij}^{\rm lat} v\|^2}{p_i p_j}
       \le e^{C s^{-5}} \operatorname{Tr} S_{2\delta}\,\|v\|^2
       \le e^{C' s^{-5}}\|v\|^2.                                \tag{6}
$$
The operator estimated by this form is exactly one weighted reflected pair on both spatial copies. Therefore the consecutive product costs at most $\exp(C n s^{-5})$ in norm. The temporal reflection has the adjoint layout. Retain one empty heat of width $\delta$ for the closing trace and bound the remaining empty lengths by their transfer norms, costing at most $\exp(C(n+1)s^{-5})$ in all. This proves the same bound after taking the fixed reflection roots. The finite reference vector may be passed to a limit along the selection, retaining its positive floor. Equivalently take one common extraction for the countable moments. The estimates apply at every fixed $n$ before taking its root in (4).

For other physical partitions and times use bounded approximation of the individual labels at fixed finite grids, and continuity of the heats. In (3) all sums are then finite. The passage for physical measurements obtained as probability limits uses (1), truncating the fixed incoming vector before taking bounded probability limits. Only the estimates for actual compact cylinders are used before this passage.

### Arbitrarily many changes of heat factors

Let $Q_k=1_{[k,k+1)}(H)$, $k\ge0$. Taking $s=(1+k+l)^{-1/6}$ in (3), and removing the two heats on the indicated blocks, gives
$$
 \sum_i\|Q_k Y_i Q_l\|\le C e^{C(1+k+l)^{5/6}},\qquad
 \sum_i\|Q_kY_i v\|\le C e^{C(1+k)^{5/6}}\|v\| .                \tag{7}
$$
The second also holds for $Y_i^*$ by time reversal.

By the spectral theorem $T_u$ is the uncut Poisson integral. On each block
$$
       \|(R_u-T_u)Q_k\|\le C_b u\, e^{-c_b k^\beta}.
$$
Indeed the difference density divided by $u$ vanishes near zero and its derivatives of order $a$ have first norm at most $C_b^{1+a}(a!)^{1/\beta}$ uniformly for $0<u\le1$, by the two simple poles off the support and the Gevrey product estimate. Integrate by parts and optimise the integer order. This uses positivity of the physical spectrum.

Expand in the changed gaps. For a nonempty set $J$ of remainders the unchanged stretches are precisely $|J|+1$ whole interval operators. Insert an energy block at each remainder, which commutes with that block. Sum in absolute value over the history labels, using the second estimate of (7) on the two outer stretches including the adjoint on the left and the first estimate on every internal stretch. The table has modulus at most one, so these sums factor. Every block index occurs twice in the exponents and
$\sum_k\exp(C(1+k)^{5/6}-c_b k^\beta)<\infty$.
Consequently the norm of the term is bounded by $C_b^{|J|+1}\prod_{j\in J}u_j$. The sum over sets of size $k$ costs at most $C_b^{k+1} h^k/k!$. This proves (2).

This result cuts off **individual** real differences. In the real product the placements relative to the first measurement are partial sums of these differences. Support of each difference in $[-b,b]$ does not give the same support for all the placements.

## Conditioning jointly with an entire receding half of the periodic row

Keep an arbitrary fixed family of the physical multiplication measurements in a compact spatial box. Let $\mathcal B$ be the probability field of their records in $[0,l]$. They may also be bounded physical row multipliers measurable in every space-time enlargement of this box at the indicated times. In that case use a fixed slightly larger box for the proof. In particular one may take $l=0$. The fixed gauge group and ergodic vacuum are as above.

In a spatial direction $x$ let $\mathcal R_b$ contain **all** the cutoff observations from $b\le x\le S/2$ between times $0,l$ on the periodic lattice of period $S$, in the completed selected probability. Use the [original periodic law and the common remote face (26)–(27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell), with $(jv)_t=V_t(v)$ in this section. Use the sigma field generated by all bounded families there, allowing arbitrary dependence on the whole region at the cutoff. Take increasing compatible $b\to\infty$ after selection. No bound on the tangential spatial extent is needed. For $v$ in the physical sector, with either $a=0$ or $a=l$,
$$
 \lim_{b\to\infty}
 \left\|\mathbb E[(jv)_a\mid\mathcal B\vee\mathcal R_b]
                         -\mathbb E[(jv)_a\mid\mathcal B]\right\|_2=0 . \tag{8}
$$
For $l=0$ this includes $v=p\Omega$ for any central projection. In particular it is an estimate on the full conditional projection, allowing arbitrary joint dependence on the two records and unbounded square-integrable competitors at each $b$.

Here are the details. Put $\mathcal R_\infty=\bigcap_b\mathcal R_b$. On the probability space of all compact space-time readings use the invariant projection $P$ of one fixed positive compatible $x$ translation. Every element of its range is time translation invariant and represented by a row function by [the spatial reflection argument](../07-Grids-and-energy/YM4_Parity_Pairing.md#products-after-averaging-a-spatial-separation). Briefly, spatial transfer gives the limit of the autocorrelation of a bounded compact reading against a distant translate, also with an additional fixed temporal displacement. The two limits agree since the tangential translation acts trivially on the kernel of the spatial generator by [the tangential spectrum bound](../07-Grids-and-energy/YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions). Cesàro averaging proves time invariance. An invariant average can be approximated by compact readings in a fixed time window, hence by time translation in each of the two half histories. Conditional independence over the full row puts it on that row. Use bounded truncation and closure.

For any bounded compact $F$ and $D\in L^\infty(\mathcal R_\infty)$,
$$
                       \mathbb E[F D]=\mathbb E[(PF) D].         \tag{9}
$$
Indeed for compact $F$ and $D_b$ in the remote half, reflection positivity across $x=b$ gives
$$
     |\mathbb E[F D_b]|^2
               \le \mathbb E[(\theta_b\bar F)F]\,\|D_b\|_2^2
$$
once the compact support is on the opposite side, with $\theta_b$ spatial reflection. Use [the symmetric selectors](../07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space) translated to $b$ first, then remove this fixed displacement by the selector averages on bounded readings. This argument takes place on the periodic lattice with its two spatial cuts, so applies also to the unbounded-in-volume support of $D_b$. In particular we keep the original periodic law on the entire right region. Only compact readings are compared between the processes. For predictions against arbitrary right readings up to the last row, apply the periodic identity (26) first, with the additional remote row. The error in dropping that row on a fixed compact **predicting** input tends to zero in second norm by the remote-face result, hence in pairing with every bounded right reading. For a lower prediction reverse the construction. A time-invariant compact function is represented on the row here too. Approximate by bounded upper and lower compact readings at positive clearance converging to that same function, and condition on the two faces. Conditional independence and the vanishing difference of the two approximations force their conditional variances to zero. Remove the remote face on the individual approximants. Then use probability completion. The first factor tends, for $b$ on the translation progression, to the pairing of the two translation-invariant projections by the positive spatial transfer. It is at most $\|PF\|_2^2$ in the limit. Taking $D_b=D$ gives the inequality with $\|PF\|_2$ on all compact $F$ and thus on their closed span. Apply it to $F-PF$ to get (9). Translation invariance of the Wilson sector does not require ergodicity of the larger compact probability space here.

For $B$ bounded in $\mathcal B$ and $v$ physical one has
$$
               P(B)=\mathbb E B,\qquad
               P(B(jv)_a)=\mathbb E[B(jv)_a]                    \tag{10}
$$
whenever the argument of $P$ is on the compact probability space. For clarity the second identity means projection from the ambient space onto the invariant **compact** functions. For $a=l$, pair against a bounded invariant compact function $G$ at time zero. By (1) the expectation of $\bar G B(jv)_l$ equals the pairing of $G$ with $jW(B)v$. The projection of $G$ on the physical space is its mean times the vacuum since it is invariant in time and the vacuum is unique there. For $a=0$ use reversal of the history. This proves (10), first for finite records and then by probability approximation. The assertion for $B$ follows by taking $v=\Omega$.

To apply (9) to $B(jv)_l$, one need not know that $jv$ is a limit of compact **row** readings. Approximate it in row norm by predictions of bounded compact upper readings $F$ with time clearance. These predictions are available by the [bounded restart construction](YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup). In the expectation against $B D$ use the whole $F$ translated to start from the last row, by the Markov identity. In pairing with bounded invariant compact functions one can do the same since they are represented on the row. Thus (9) applied to $B F$ gives the result by second-norm contraction and (10). When $B$ uses measured variables obtained in shrinking windows, these are still row functions and lie in the compact probability space, which are precisely the two properties needed here. At the first endpoint use a lower reading. Consequently
$$
                  \mathbb E[(jv)_a B D]
                       =\mathbb E[(jv)_a B]\,\mathbb E D
                       \quad(D\in L^\infty(\mathcal R_\infty)).    \tag{11}
$$
This includes independence of $\mathcal B$ and $\mathcal R_\infty$ by $v=\Omega$.

Finally the intersection of the joint fields is the join with the intersection here. To verify this nonautomatic step choose $b_0$ with a positive gap. The joint law of the two records for $\mathcal B,\mathcal R_{b_0}$ is absolutely continuous relative to the product of their marginals by [the reverse RG comparison (12)](../../Working/YM4_History_RG.md#separated-sets-of-arbitrary-shape), using the unrestricted last group. In detail, its variation bound on rectangles, after discarding mixture components of small weight, gives
$\nu(E)\le C_\epsilon\mu(E)+\epsilon$
on finite unions of measurable rectangles, where $\mu$ is the product. This passes to the generated product field by simultaneous measure approximation. Under that product the projections onto the joins are identity on the first factor tensored with the decreasing projections on the second. Their limit projects onto the join with $\mathcal R_\infty$. For the actual law of density $L$ the projection of a bounded function $Z$ is the ratio of the product conditional means of $L Z$ and $L$, with arbitrary value where the denominator vanishes. Reverse martingale convergence and bounded convergence in the actual law give the same intersection assertion. This argument can be performed on the product of two copies of the probability space with the two indicated subfields, or on the countable families needed for a specified decreasing sequence of conditional means. Equation (11) on products now proves (8).

The order in (8) keeps the near observations in a fixed compact set throughout. It does not allow the near region to fill the interval up to the moving wall.
