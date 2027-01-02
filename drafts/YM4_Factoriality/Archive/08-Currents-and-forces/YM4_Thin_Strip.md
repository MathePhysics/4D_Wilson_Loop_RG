# Conditional suppression through a thin flat Wilson strip

Use the [positioned row and selectors](../10-Time-faces/YM4_Row_Insertion_Transfer.md) at a fixed large compatible physical period, with the conventions of [the integrated strip calculation](YM4_Transverse_Ricci.md). In this note $m$ measures spatial distance in **microscopic** links, $h=h_K$, $\beta\asymp K$, $2\le m\le (1+\log K)^A$ for any fixed $A$. Delete the open strip between the spatial coordinate planes $r=0,m$, deleting also the links entering that open strip. Keep the quotient links on the complement in $|t|\le K^{26}h$, including the two faces. Call the observation $D_q$. For each bounded gauge-invariant upper packet $F$ with the clearance and flat central invariance in the row construction, set $f=P_{X_0}F$. Then
$$
                  \mathbb E_\nu\operatorname{Var}_\nu(f\mid D_q)=o(1).
                                                               \tag{1}
$$
The constants can depend on the fixed selector bounds. The group can be any of the compact connected simple groups covered by the construction. The argument uses the small-cube, strength and straight kernel estimates of IV as in [the curvature calculation](../04-Wilson-RG/YM4_RG_Curvature.md). It requires no assumption on the spectrum of an angular conditional probability. The temporal extent relative to the width and the microscopic upper bound on $m$ are important here.

First keep full links on the complement in $|t|\le 2K^{25}h$ and call them $D$. Use the radial gauge of [the strip calculation](YM4_Transverse_Ricci.md#a-gauge-identity-with-two-boundary-derivatives), leaving the faces fixed. Write $U_y$ for the radial products and $V_r$ for the tangential links in this gauge. We use this change on complete columns well inside the time interval, or on the whole period, retaining independent original prefix variables if needed away from the region. The selectors and packet have no arguments in the local integrals. Write $\pi:G\to G/Z(G)$.

We prove a conditional separation estimate for any single $\pi U_y$ in $|t|\le K^6h$ after fixing $D$ and **any** subset of the other $\pi U$ in that interval. With $E$ denoting these data, for every fixed $b$,
$$
 \mathbb E_\nu\|\mathcal L_\nu(\pi U_y,F\mid E)-
       \mathcal L_\nu(\pi U_y\mid E)\otimes\mathcal L_\nu(F\mid E)\|_{\rm TV}
                         \le C_b e^{-bK}.                           \tag{2}
$$
In particular the number of positions in a spatial section may be exponential in $K$. The proof uses a third sample to specify common integration charts. The other two samples are integrated on a region selected using a bounded weight. We give details since replacing the averaged curvature bound for bounded fields by a spectral estimate on the original whole fibre would be unjustified.

## Local readings and the third sample

Use $s=\lfloor K^{1/2000}\rfloor$, and write $P_K$ for increasing fixed powers of $1+\log K$. Choose the partition of unity $\chi$ of [the strip calculation](YM4_Transverse_Ricci.md#summing-the-patches-without-a-large-localisation-error) with $|\nabla\sqrt\chi|\le C/s$, by normalising squares. Use nested boxes of fixed multiples of $s$ with bounded overlap also after enlargement. Write $N_\chi=\sum\chi\asymp s^3$. On the regular event in each such patch use (6)–(10) there, with $\nu$ in the exponents of that calculation reduced to $1/500$. This only increases the fixed moments used. We require the bounds with their stated allowances and the microscopic plaquette bounds in the enlargements. We use $C_\pm$ for the two end tangential curvatures, $A_\pm=d^*G_s*C_\pm$ for their separate potentials, $A=(A_-+A_+)/2$ and $B$ for the sum of mixed curvatures. Include the same bounds (7) for each end separately. All readings use a minus-face coordinate tree and radial prefixes. The actual full action inside the strip is the chord and plaquette action $I$ there.

For a one-form $Y$ in a patch put
$$
        M_\chi(Y,v)=N_\chi^{-1}
         \langle \sqrt\chi [Y,v],T_m\sqrt\chi [Y,v]\rangle
$$
for constant colour vector $v$, with zero extension. Here $T_m$ is (3) of that calculation. It is nonnegative by its symbol. Replacing the first-index weight by this symmetric weight costs $C P_K s^{-1}\|Y\|_\infty^2 |v|^2$ by the absolute first moment of the kernel, with negligible tails at the margins. On regular patches
$$
  M_\chi(A,v)-\tfrac14 M_\chi(B,v)
       =(b_m-c_{\rm ad}/4)|v|^2+O(s^{-1/5})|v|^2.                  \tag{3}
$$
Use also the matrix of contractions of $A_-$ against $A_+$ with the same symmetric weight and kernel, **without** brackets, with one colour index from each. It is
$$
                    (b_m/c_{\rm ad})1+O(s^{-1/5}).                 \tag{4}
$$
Indeed the two convolution maps have the bounds preceding (10) there. Symmetrise the quadratic reading separately for each pair of colours. The same moment bound applies, and the normal-frequency integral for the two separate transverse end potentials is exactly the $\cos(mq)$ term in that calculation. This gives (4), including its off-diagonal entries. Include it among the regularity conditions.

The probability of irregularity in any prescribed patch is $O_D(K^{-D})$ for every $D$. We need the following simultaneous form. For $k$ prescribed patches mutually more than $K$ apart, all $k$ are irregular with probability at most $K^{-Dk}$ in the unselected law, for all late $K$. To see this take compatible microscopic cells of side comparable with $K^{1/10}$, using finitely many offsets. The readings determining the event are functions of the original links in a fixed enlargement of the patch, including the radial paths. They fit centrally for one of the offsets. The estimates of [the curvature calculation](../04-Wilson-RG/YM4_RG_Curvature.md) apply on twice the cell as well. Its radius $K^{1/80}$ fits with room to spare. At all levels through the required mesh ratio the small comparison cells of logarithmic side in reached units fit. In the drift comparison for (1) there one can use $(1+\log K)^2$ sites of enlargement at each reached level, since the exponential tail is then smaller than every power of $K^{-1}$. The same small-cube estimates follow by stopping on compatible grids with a sufficiently large bounded count in the pressure subtraction. The period-dependent constants in that local argument only count sites or bound this subtraction. Here the counts are polynomial and the strengths through those stops are comparable with $K$ by the bounded increments. On the large period the shortened chessboard estimate therefore costs at most
$$
                e^{C(1+\log K)}\big(O_{D'}(K^{-D'})\big)^{1/16}
$$
per retained cell, by [the pressure comparison](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube). One factor on the short cube suffices. Keep a fixed fraction of the prescribed patches with the same offset and increase $D'$ first. This proves the simultaneous assertion. It concerns the initial Wilson probability. There is no chessboard assumption on a conditional or blocked law.

Take three independent samples conditional on $E$, denoting the third by a star. All three have the original selected marginal. For unions of irregularities over the three, assign each patch to a witnessing sample, retain the most frequent sample and pay the selector bound once. Increasing $D$ absorbs the assignments. This works without independence of the marginals before conditioning.

The minus tree frames are identical in the three samples. On a patch where both a particular sample and the star are regular, put $L_y=U_y U_y^{*-1}$ in those frames. Along each edge $e=yz$ the two top links are related by $V_m(e)=L_y V_m^*(e)L_z^{-1}$. Both top links are within $C P_K s^2/\sqrt\beta$ of identity. Hence $L$ differs from a constant $L_0$ by at most $C P_Ks^3/\sqrt\beta$ throughout the patch. In $A_+$ this replaces the pointwise adjoints by $\operatorname{Ad}_{L_0}$ at cost $C P_K s^4/\sqrt\beta$ by the first norm of the convolution. The lower potential is unchanged. Comparing (4) in the two samples gives
$$
           \|\operatorname{Ad}_{L_0}-1\|\le P_Ks^{-1/5}.
$$
The adjoint representation embeds the compact quotient with injective differential. The nearest centre element is unique for late $K$ and agrees on overlaps. It is constant on a connected union with the stated margins. After a single central multiplication of $U$ there, the log of $L$ has length $o(\delta)$ for
$$
    \delta=s^{-1/6},\qquad \lambda=s^{-1/8},\qquad
    \rho=s^{1/100}/\sqrt\beta .
$$
In particular the $A$ readings of the two samples agree within $P_K s^{-1/5+1/500}$ in their original frames. This last comparison uses the almost constant rotation and the bound for $A_+$ itself.

Use the adjusted frames (8) of the star in each patch. Write $h_y=\operatorname{Log}L_y$ in those frames, so the change from the original log at each site is a fixed orthogonal map. The quantity $h_y$ in this proof is a Lie vector, distinct from the mesh $h$. For the regular pair,
$$
  \max_e |d h(e)|=o(\rho),\qquad
  B^{\rm sample}=B^*-\sqrt\beta\, d h+O(P_K s^{-1/6+1/100}).         \tag{5}
$$
In fact the top links of both samples in the adjusted star frame differ from their common minus link by at most $P_K/\sqrt\beta$ by radial telescoping. The minus link has log at most $C s^{1/500}/\sqrt\beta$ up to logarithms. The relation for $L_y,L_z$ and smoothness of log give the first bound. For the second expand the top link relation about equal rotations, bounding the nonlinear error in scaled units by $C\delta(\sqrt\beta\,|dh|+s^{1/500}P_K)$ and the quadratic link errors. Conjugating mixed curvatures by the star adjustment costs at most $P_Ks^3/\sqrt\beta$. By (3), the comparison of $A$ and (5), uniformly on $|v|=1$,
$$
       |M_\chi(B^*-\sqrt\beta\,dh,v)-M_\chi(B^*,v)|
                                      =o(s^{-1/25}).               \tag{6}
$$
All these claims are local. The reference sample will remain fixed during the two other integrations.


## Smooth restrictions of the angular density

We describe the middle integration of a cubical shell in the three base directions, of polynomial diameter and thickness at least $K^{22}$, with buffers. Everything here lies over the observed raw faces. Fix the star regular throughout it with all enlargements. In the angular middle integrate all free $U_y$ over geodesic balls of radius $\delta$ about the star, after the central alignment. The pinned quotient values give one fixed lift each in these balls, namely the star value. Use a buffer of fixed large multiples of $s$ around the middle where angular data are fixed within the same balls. Keep a still larger buffer for the tangential integration. All fixed outside angular data used in a given buffer come from its own end. In particular the domain of free angles is the same for the four pairings of ends.

Use all partition members intersecting the middle with an extra margin of several $s$, so every link incident to a varied site has the full partition. Around each member use an enlarged connected box of vertices $I_\chi$ with all edges $E_\chi$ internal to it, large enough for all estimates using the partition member, also for the paths and the enlarged gradient norms in (11) of the strip calculation. A larger box $I_\chi'$ includes a further margin of several $s$. All volumes are comparable with $s^3$. In this part all $h$ coordinates in a patch use the same star frames. Let $\xi=s^{-1/25}$, $\epsilon=s^{-1/10}$, $\gamma=s^{7/50}$. For each unit vector $v$ from a net of mesh $s^{-1/3}$ on the fixed Lie sphere set
$$
 \begin{split}
 Q_{\chi,v}&=M_\chi(B^*-\sqrt\beta\,dh,v)
       +\frac{\epsilon\beta}{N_\chi}\sum_{e\in E_\chi}|dh(e)|^2
       +\frac{\gamma}{N_\chi}\sum_{i\in I_\chi}|h_i|^2,\\
 q_{\chi,v}&=M_\chi(B^*,v).
 \end{split}
$$
Take the net with at most $(C s^{1/3})^{\dim G}$ elements. Use the smooth maximum
$$
       Q_\chi=\tau^{-1}\log\!\left(\sum_v
                  \exp(\tau (Q_{\chi,v}-q_{\chi,v}))\right),
                         \qquad \tau=s^{1/5}.
$$
Its difference from the maximum is $O_G(s^{-1/5}\log s)=o(\xi)$. Its Hessian is the average of the individual Hessians in the exponential weights plus $\tau$ times a positive covariance. All uses of $Q_\chi$ below are with this formula.

For $e=ij\in E_\chi$ put
$$
 t_{\chi,e}=\rho^{-2}|h_i-h_j|^2
       \exp\left(C_0\big[|h_i|^2+|h_j|^2+
                  |I_\chi'|^{-1}\sum_{k\in I_\chi'}|h_k|^2\big]\right)
$$
with $C_0$ a large fixed constant. Use the nonnegative penalty
$$
 P= K^{12}\sum_{\chi,e}(t_{\chi,e}-1/4)_+^4+
                  K^6\sum_\chi (Q_\chi-\xi)_+^4 .                  \tag{7}
$$
Additional buffer sites needed by the exponential are fixed angular data. On a regular pair the penalty vanishes by (5), (6), $\epsilon\beta\rho^2=s^{-2/25}$ and $\gamma\delta^2=o(\xi)$. These expressions can be defined in any common fixed bases, since the reference fixes all frames. One can also average the resulting bounds over a global choice of basis. The exchange will insert $e^{-P}$ as a success probability conditional on the links. No change to the Wilson ensemble is assumed.

We record quantitative Hessian bounds in the product group metric. In these formulas dots denote derivatives along a product geodesic with tangent $u$ in the free sites, extended by zero. The log coordinates are normal coordinates up to fixed isometries. Thus $|\dot h_i|\asymp |u_i|$ and
$$
 |\ddot h_i-\ddot h_j|\le C |h_i-h_j|(|u_i|^2+|u_j|^2)
                 +C\delta|\dot h_i-\dot h_j|(|u_i|+|u_j|).
                                                               \tag{8}
$$
Indeed the same Christoffel symbols occur in the common frame, vanish at zero and have bounded derivatives. Each $|h_i|^2$ has Hessian bounded below by the metric there. For the edge functional in (7), writing $W$ for the bracket in its exponent, $|\dot W|\le C\delta\sqrt{\ddot W}$ and $\ddot W$ dominates $|u_i|^2+|u_j|^2+|I_\chi'|^{-1}\sum_{I_\chi'}|u|^2$. Differentiate the product and use (8) and Young's inequality on the mixed term. For $C_0$ large and then $\delta$ small,
$$
      \ddot t_{\chi,e}\ge c\rho^{-2}|\dot h_i-\dot h_j|^2+
                                      c\,t_{\chi,e}\ddot W.        \tag{9}
$$
In particular this works on the entire product of balls.

If every $t_{\chi,e}\le1$ in a patch, the affine argument $Y=B^*-\sqrt\beta\,dh$ of $M_\chi$ is bounded by $C s^{1/100}$. Its linear derivative square gives a nonnegative term. The possible negative term in $\ddot Q_{\chi,v}$ from this reading has absolute value at most
$$
 \frac{C P_K s^{1/100}\sqrt\beta}{N_\chi}
      \sum_{ij\in E_\chi}
       \left(\rho(|u_i|^2+|u_j|^2)
               +\delta |\dot h_i-\dot h_j|(|u_i|+|u_j|)\right).
$$
This follows from (8) and the kernel row bound. The penalty on the edge differences in $Q_{\chi,v}$ has positive term $2\epsilon\beta N_\chi^{-1}\sum |d\dot h|^2$ with an error bounded by the same expression. Absorb the cross terms using half that positive term. The cost in the site coefficient is at most $C P_K^2 s^{2/100}(1+\delta^2/\epsilon)$, smaller than $\gamma/2$ at late cutoffs. Thus
$$
             \ddot Q_\chi\ \ge\
                      c\,\gamma N_\chi^{-1}\sum_{I_\chi}|u_i|^2.
                                                               \tag{10}
$$
Enlarge $I_\chi$ by a fixed factor at the start if required for the estimates of the next section.

Call a patch accurate at the integration point if all its $t_{\chi,e}\le1$ and $Q_\chi\le2\xi$. On such a patch (7) has nonnegative Hessian. On the remaining patches the total penalty there satisfies
$$
               \nabla^2 P_\chi(u,u)\ge K^4\sum_{I_\chi}|u_i|^2.
                                                               \tag{11}
$$
In fact if some $t_{\chi,e}>1$, (9) supplies $c K^{12}s^{-3}$ throughout $I_\chi'$ from that edge alone. Even globally on the chart the potentially negative part of $\nabla^2 Q_\chi$ has norm at most $C P_K K$ by the individual Hessian bound with $|dh|\le2\delta$ and the positive covariance formula. Also $|Q_\chi|\le C P_K K$. Hence the second sum's negative contribution there is at most $C P_K^4 K^{10}$ on $I_\chi$. If all edges pass but $Q_\chi>2\xi$, use (10) with coefficient at least $4K^6\xi^3$. This proves (11). The same formulas give a full absolute row sum with one distance moment for $\nabla^2 P$ of at most $K^{18}$ for late $K$. Indeed each $t$ and its first two derivatives are $O(K)$, the individual $Q$ derivatives are $O(P_K K)$, the additional covariance Hessian costs at most $C\tau P_K^2 K^2$, and even charging $O(s^3)$ for the number of edges, $O(s^3)$ for a row and $O(s)$ for the distance fits in the bound. The first derivatives of all potentials in polynomial regions have polynomial bounds. No bound on the gradient of the function in a covariance estimate has been used here.


## Tangential integration uniformly in the angular chart

Use the tangential integral over all intermediate $r$ on base edges of a slightly wider middle, leaving a margin larger than the above angular boxes plus $10s$. For each of these edges use $V_r(e)=\exp(a_r(e))V_0(e)$, $|a_r(e)|\le\lambda$. The fixed exterior neighbours must have $|a_r(e)|\le\delta$ and the fixed angles out to the required buffer are within $\delta$ of the star. For each of the four end choices the tangential integral is on the very same product. In the entire angular chart $V_m(e)$ differs from $V_0(e)$ by at most $C\delta$ by the star estimate. The Hessian of the tangential potential in the $a$ coordinates with the Haar term is at least $c\beta/m^2$ and has finite-range rows of size $C\beta$. This is the radial Dirichlet argument in [the strip calculation](YM4_Transverse_Ricci.md#distant-entries), since $\lambda m^2\to0$. It applies under interpolation of the two exterior tangential potentials as well.

Here are two details needed when differentiating this restricted integral.

1. Its normalised boundary mass at each individual ball is $O_D(K^{-D})$ uniformly for every $D$. Write $I_a$ for the potential including Haar. Its gradient at zero has each component bounded by $C\beta\delta$ by the regularity of the star and the exterior data. For $w_j=\exp(-c_1\,{\rm dist}(i,j)/m^2)$ on tangential integration variables and $R=\sum w_j |a_j|^2$, integration of the Hessian from zero, conjugating by $\sqrt w$, gives
$$
     \sum_j w_j a_j\cdot\partial_j I_a
                 \ge c\beta R/m^2-C P_K\beta\delta^2.
$$
The perturbation by conjugation costs $C c_1\beta/m^2$ by finite range, and $\sum w_j\le P_K$. Integrate by parts with vector $w_j a_j R^{p-1}$ for fixed integers $p\ge1$. The outward boundary flux is nonnegative, so
$$
             \mathbb E R^p\le C_p P_{K,p}
                            (\delta^2+\beta^{-1})^p ,
$$
by induction, where $P_{K,p}$ is a power of $1+\log K$ for fixed $p$. At the single ball $i$ use the divergence theorem with $a_i|a_i|^{2p}$, divided by $\lambda^{2p+1}$, and $|\partial_i I_a|\le C\beta$. This proves the boundary mass claim since $\delta/\lambda=s^{-1/24}$. Surface factors for the group chart are uniformly bounded. This also permits internal Haar integration by parts with any of the polynomially bounded fields used below.

2. Write $W$ for minus the log integral in the tangential variables, with their domains and exterior variables held fixed. For angle variations supported in the angular middle, including variations zero on any pins, there is the uniform relation
$$
      \nabla^2_U W(u,u)=\langle D_0 u,K D_m u\rangle
                                  +O_D(K^{-D})\|u\|^2,\qquad
                K=-W_{0m}.                                       \tag{12}
$$
As in (2) of the strip calculation, use the two independent endpoint gauges $e^{p u},e^{q u}$. The rotations of the intermediate tangential variables now move their ball boundaries. In the change of variables, the integral has relative rotation $q-p$ and the domain rotated by the inverse first gauge. The mixed derivative at zero has one domain derivative only. It is a sum of normal fluxes, differentiated in the other parameter through the integrand and its normalisation. By part 1 it is negligible, since the velocities, endpoint forces and volume count have polynomial bounds for $\|u\|=1$. The fixed exterior tangential variables see no angular gauge rotation because of the margin. This proves (12). In the endpoint derivatives defining $K$ the centres of the integration balls remain fixed.

The matrix $K$ is the covariance of the endpoint forces. For all entries, by the [weighted Neumann bound](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) in the $a$ coordinates,
$$
                 |K_{ef}|\le C\beta m^2
                       e^{-c\,{\rm dist}(e,f)/m^2}.                \tag{13}
$$
For the local comparison use the adjusted star frame followed, at the given integration point, by $\exp(-h_y/2)$ at all heights. The frames are held fixed in taking derivatives. In these frames all tangential links near a patch differ from identity by at most $C\lambda$, even without accuracy there. For $e,f$ on the patch and its near enlargement, (12) uses
$$
                  K_{ef}/\beta=T_m(e,f)+O(P_K\lambda).
$$
For clarity, in the local logarithms $z=\sqrt\beta\log V_r$, the derivative of the Wilson potential divided by $\sqrt\beta$ is the linear expression (5) of the strip calculation plus a remainder whose derivatives in the unscaled $a$ coordinates have size $C\sqrt\beta\,\lambda$ and fixed support. The same holds for both endpoint forces divided by $\sqrt\beta$. This derivative bound follows by Taylor's formula on the fixed product of links in each term. The local frame changes and charts have bounded derivatives on that product. Pair each remainder with a centred scaled endpoint force in conditional covariance. The Poincaré bound from the tangential Hessian makes the error $O(m^2\lambda)$, even if the mean of the remainder is large. The derivative of the scaled top force in an internal left direction divided by $\sqrt\beta$ is minus the incident identity block at the last internal height up to $O(\lambda)$. Thus the conditional Haar integration by parts gives the equation with operator $\mathcal A$ of that calculation, with errors $O(P_K\lambda)$ and the negligible flux. Solve on an enlargement of the patch with margin $s$ using exponential inverse decay. Boundary entries of the covariance of $z$ with the scaled force are bounded by a polynomial by compactness of the charts. Applying the same remainder estimate at the lower endpoint proves the entry comparison. In row and column sums its cost is $O(P_K\lambda)$ by taking distances up to $(1+\log K)^2 m^2$ and using (13) for the rest. Fixed constants and logarithmic powers can increase throughout. This computation includes all tangential links, with their nonquadratic interactions, in the intervening volume.

## Lower bound after tangential integration

On an accurate patch the top and bottom scaled logs in the last common frame satisfy
$$
       \sqrt\beta\log V_{0,m}
        = A^*\mp\tfrac12 (B^*-\sqrt\beta\,dh)
                            +O(P_Ks^{-1/6+1/100}+s^{-1/2+1/100}).
                                                               \tag{14}
$$
Indeed on the bottom the extra frame is $\exp(-h/2)$, and on the star top it is $\exp(h/2)$, since the angular discrepancy was $\exp h$. The expansion at equal rotations as in (5) uses only $|dh|\le\rho$, $|h|\le\delta$ and the star bounds. Importantly the mean in (14) is the fixed coexact $A^*$ up to the error shown. By $Q_\chi\le2\xi$,
$$
      M_\chi(B^*-\sqrt\beta\,dh,v)
                        \le M_\chi(B^*,v)+3\xi,\qquad |v|=1 .
$$
Extending from the net costs at most $C P_K s^{-1/3+2/100}$ by the bound on the input. By (3) the difference of quadratic readings in (14) is bounded below by $b_m-c_{\rm ad}/4-C\xi$ on unit vectors. This error multiplies the **weighted squared norm** of a constant vector in the patch.

For precision, put $G_\chi^2=\sum_e\chi_e\beta|\partial u_e|^2$ in the frame of (14), where $\partial$ is the negative site differential. Let $G_*^2,V_*^2$ be the unweighted gradient and site squared norms on $I_\chi$ in this same frame with the factor $\beta$ on gradients. The first-index portion of (12) satisfies on each accurate patch
$$
  m^{-1}G_\chi^2+(b_m-c_{\rm ad}/4-C\xi)\sum_y\chi_y|u_y|^2
                         -C P_K s^{-1/12}(G_*^2+V_*^2)            \tag{15}
$$
as a lower bound, apart from tails of superpolynomially small norm. To verify the losses, replace $K/\beta$ by $T_m$ at cost $C P_K\lambda(G_*^2+s^{2/100}V_*^2)$ and use (14) in $\sqrt\beta D_{0,m}$. Apply the summation in (11) of [the strip calculation](YM4_Transverse_Ricci.md#summing-the-patches-without-a-large-localisation-error) with $A^*$ and $Y=B^*-\sqrt\beta\,dh$. Its gradient square uses $T_m\partial=m^{-1}\partial$. The linear cross terms use only $A^*=d^*P^*$ with $|P^*|\le C s^{1/2+1/500}$ and the skewness cancellation for $T_m-m^{-1}1$ with $|Y|\le C s^{1/100}$. Replacing the site vectors in the quadratic terms by their box mean costs at most $C P_K s^{1+2/100}\beta^{-1/2}G_*V_*$. Symmetrising the kernel weights for constant vectors costs $C P_K s^{-1+2/100}V_*^2$. Apply the lower bound for the constant vectors, and return their weighted squared norm to that of the site vectors with the same box Poincaré error. These errors fit in (15). No partition derivative hits a bare quadratic gradient square.

On an inaccurate patch the portion of (12) has absolute value at most $C\beta P_K V_*^2$ plus negligible tails by (13). These tails, including any from extensions of local frames, are bounded by $K^C e^{-cs/m^2}\|u\|^2$ after the polynomial sums. Use (11) on such patches. To sum gradient losses on accurate ones, compare $G_*^2$ there with $C\sum_{I_\chi}\beta|D_0 u|^2+C s^{2/100}V_*^2$ using (14). Resolve the invariant differences by the full partition. On accurate patches use the reverse comparison, and on the rest charge $C\beta V_*^2$ to (11). The overlap is bounded. Since $P_K s^{-1/12+2/100}=o(m^{-3})$, (12)–(15) and the product Ricci term give throughout the integration domain
$$
                 \operatorname{Ric}+\nabla^2(W+P)
                                  \ \ge\ \tfrac12 b_m\,1.          \tag{16}
$$
The zero extensions at fixed angles justify arbitrary subsets of pins. This is a pointwise estimate for the middle integration with the success weight. It does not rely on any deterministic bound for the gradient of a solution of a Poisson equation.


## Exchange of two samples

For a shell with the stated buffers write $J_{ij}=W_{ij}+P_{ij}$ for the four combinations of inner and outer data, $i,j=0,1$, on the common angular balls. Terms on one frozen side alone can be included or omitted consistently. For fixed middle angles the four tangential actions differ by additive changes at the two ends. The logs of the tangential integrals have mixed difference at most $K^C e^{-c K^{22}/m^2}$ by interpolation of the two end terms and the tangential weighted Neumann bound. The penalty has zero mixed difference by its finite range. At a varying site the gradient of the change $J_{1j}-J_{0j}$ has norm at most $K^C e^{-c d/m^2}$ when the site has distance $d$ beyond a buffer of width $Cs$ from the inner end, with a polynomial bound everywhere. Indeed differentiate the mean angular force along the interpolation of the inner end terms in the tangential integral, using the same covariance bound from (13). Any direct force change and any penalty change have support in the buffer. The outer change has the corresponding estimate. The angular Hessian of each $W_{ij}$ also has row and column bounds $C\beta P_K$ with exponential weight of rate $c/m^2$, by the direct second derivative formula, the bounded local second derivatives of the endpoint action and (13) applied to two top forces.

Interpolate the $J_{ij}$ by the bilinear weights on the unit square. Every interpolated angular potential $J$ satisfies (16), since these combinations are convex. For the Neumann equation on the product balls with density $e^{-J}$, weight the site gradient components by $\exp(K^{-20}d_y)$ for a distance function on base sites. The conjugated Hessian differs in norm by at most $C K^{-2}$, by the row estimate for (7), its $Cs$ range and the exponential bound for $W_{ij}$. The Ricci matrix commutes with the weights. Thus for functions with gradient supports a distance $d$ apart, the covariance is bounded by
$$
             C b_m^{-1}e^{-K^{-20}d}
                  \|\nabla F_1\|_2\|\nabla F_2\|_2 .               \tag{17}
$$
More generally one can bound it by $C b_m^{-1}\|w\nabla F_1\|_2\|w^{-1}\nabla F_2\|_2$ using the site weights $w$ just given. Use this form for the exponentially decaying changes of the two ends.

For details on the product boundary, put $L=-\Delta+\nabla J\cdot\nabla$ and solve $Lu=F_1-\mathbb E F_1$ with normal derivative zero on the balls of free sites. At each fixed cutoff existence in the weak sense follows by compactness and the positive smooth density on the connected product. For smooth Neumann functions the differentiated equation paired with $w^2\nabla u$ gives the squared covariant derivative term, the Ricci and potential Hessian terms, and nonnegative boundary terms. The boundary of a ball is convex and has second fundamental form only at its own site, so these terms have the scalar weight of that site. This calculation passes to the weak solution as follows. Its ordinary Neumann Laplacian is in $L^2$ since $Lu$ and $\nabla u$ are. Approximate in the graph norm of that Laplacian by finite tensor products of expansions in the separate smooth Neumann eigenfunctions. The unweighted Bochner formula with $J=0$ bounds the second derivatives of the differences by the graph norm. On the left of the differentiated identity integrate the derivative of $Lu$ back onto $w^2\nabla u$ using zero boundary flux. This expression converges by the second derivative bound. Drop nonnegative terms before passing to the limit and move the derivative back to $F_1$. Norm equivalence and fixed weights at each finite cutoff suffice for passage. We get $\|w\nabla u\|_2\le C b_m^{-1}\|w\nabla F_1\|_2$, proving (17). The Euclidean-coordinate use of the same argument for the tangential balls has zero Ricci term.

For $Q_{ij}=\int e^{-J_{ij}}$ the mixed derivative of the interpolated log integral is the covariance of the first changes minus the mean of the mixed change. The latter has the uniform tangential estimate above. Use (17) for the former, with weights increasing away from the inner end. With the two changes separated by at least a fixed fraction of $K^{22}$,
$$
                   \left|\log\frac{Q_{00}Q_{11}}{Q_{01}Q_{10}}\right|
                                      \le K^C e^{-c K^2}.          \tag{18}
$$
This use of the four effective angular potentials avoids differentiating a chart prescription or imposing angular conditions on moving domains.

Here is the selection of the shell in the original conditional integral. Use $K$ disjoint concentric cubical shells in the three base coordinates about the site of (2), with gaps and thickness $10K^{22}$ each, rounding outwards. The angular middle has thickness $2K^{22}$. All margins used above fit in the shell, and the entire construction lies inside the raw time window and the chart of the periodic base. Prescribe the following conditional probability of success in each shell.

* Require the local regularity of the star on the needed patches, and require the fixed exterior tangential neighbours in the two samples to lie within $\delta$ of their bottom references. Require each sample's internal tangential variables of the middle integration to lie in the individual $\lambda$ balls.
* For the two samples independently require a single central alignment of $U$ to the star throughout the angular integration and its fixed buffers, within the $\delta$ balls. This element is unique if it exists. Determine it on a fixed buffer site and check the remaining balls, so it is a parameter held during integration.
* When these requirements hold use probability $\exp(-P_1-P_2)$ with (7) in the two aligned samples. Otherwise use zero.

Every factor here belongs to the prescribed shell, including the extra margins. If the three samples are regular throughout a fixed enlargement, success has probability one by (5)–(7) and radial telescoping. If every shell fails, there is at least one irregularity per shell. Sum over the polynomial number of witnessing positions per shell, use the simultaneous estimate after (4) for the three marginals and enlarge its power first. The probability is $O_b(e^{-bK})$ for every fixed $b$. Equivalently the weights of first success in outward order are the success factors multiplied by all previous failure factors. No independence of different regions of a single field was used.

In the term for first success freeze the third sample and the inner and outer data of the other two samples. Multiply $U$ in each inner region and the shell by its central alignment in the integration coordinates. This transformation on the inner data preserves the pinned quotient values, the product Haar or finite counting measures on their fibres and every interior action term. Indeed $V_m$ only uses $U_y$ and $U_z^{-1}$ across a base edge, so a constant central factor cancels. Keep the alignment parameters of the outer buffers, and swap the two aligned inner data, undoing the alignment with the original parameters. One can partition the integral first by the two central elements, with their values specified at the outer buffer sites. The operation then has product-measure Jacobian one on the held interior variables. The remaining fixed inner buffer conditions are interchanged in aligned coordinates. In particular all angular quotient pins in the common middle have the same unique lift in their balls, and the exterior tangential neighbours still meet the conditions of (18). Earlier failures are preserved since they use the pair symmetrically in separate shells and are invariant under constant central multiplications in either member. All free central lifts in the middle use their Haar-integrals or common counting masses. Integrate that middle including the two success weights. The only change of the pair density after cancellation of the terms on each side is the ratio (18). Normalisations at fixed $E$ cancel. In particular no probability for a chosen regularity pattern on the interiors has been inserted.

The exchange leaves $F$ of the first sample fixed and changes its indicated $\pi U_y$ to that of the second sample. Apply the bound to an arbitrary bounded measurable table of $E,F,\pi U_y$, sum the disjoint first-success weights and charge the all-failure term. This proves (2).

## The full section

Use the chain rule for conditional laws, replacing the last conditional first, to apply (2) to the whole list of $\pi U$ in $|t|\le K^6 h$. The sum of errors is $o(1)$ since the list length is $\le e^{C K}$. Now keep that list fixed. To include the $V_r$ in a fixed microscopic time band at zero, order the individual interior tangential links of this band and allow arbitrary predecessors among them as extra pins. The [tangential exchange](YM4_Transverse_Ricci.md#distant-entries) applies on shells of thickness $K^{3/2}$ with $K$ choices within the pinned interval. To give details about the remaining central lifts, require the two $V_m(e)$ within the small balls about $V_0(e)$ as in that argument. The pinned quotients imply the two $U_y$ differ by central elements. On a passing shell these elements agree on every adjacent pair by centre separation, so the $V_m$ are exactly equal. Align the second sample by the one constant there, keeping these angular data fixed through the middle integration. The inner swap restores the original central convention as above. Any previously fixed $V_r$ restrict the common tangential product to a principal subset, preserving the radial Dirichlet Hessian bound. The same microscopic plaquette estimate gives the failure bound $\exp(-c K^2/m^{10}+O(K\log K))$ and the exchange error is $K^C e^{-c K^{3/2}/m^2}$. These bounds are summable over the row, with selectors charged at their fixed bounds. Thus the entire list of quotient products and band tangential links is conditionally independent of $F$ given $D$ up to $o(1)$ in averaged variation.

The gauge-invariant reading of the [full quotient band](../03-Conditional-prediction/YM4_Cap_Covariance.md#keeping-only-the-missing-part-of-two-time-sections) approximates $f$ in second norm with error $O(\sqrt h)$ for a sufficiently large fixed number of microscopic layers. In radial gauge this reading uses only $D$ and the last list. Hence $\mathbb E_\nu\operatorname{Cov}_\nu(F,f\mid D)=o(1)$, with conjugation in the second entry. The [short interval comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md) permits replacing $F$ by $f$ in this expression since the raw data and the row lie in a shrinking time interval. This proves the vanishing variance with $D$.

Finally enlarge the deleted strip by a fixed number of links on both faces sufficient for the [central exchange](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides). Apply the raw assertion with that enlarged width. Its retained complement has the same two tangential spatial period generators as the original complement. Hence every flat central change there extends to the full period by those generators and site gauges. The fixed enlargement and the time margin put the needed fillings inside the observed quotient $D_q$. The exchange gives $\|P_{D_q,D_{\rm enlarged}} F-P_{D_q}F\|_2=o(1)$ by the same bounded table proof as for (2) of the cited calculation. The short interval comparison gives the same statement for $f$. Combining with the raw assertion proves (1). Here the fixed enlargement is absorbed by increasing the logarithmic exponent if necessary.

This proof is for the indicated parallel spatial faces. Neither the regularity argument for (4) at arbitrary $m$ nor the exchange using $K$ separated shells of polynomial thickness is a uniform result for an aperture of comparable radial and temporal widths.
