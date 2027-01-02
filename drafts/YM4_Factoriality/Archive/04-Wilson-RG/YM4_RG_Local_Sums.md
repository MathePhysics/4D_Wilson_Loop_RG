# Sum of separated local errors on a spatial section

Use the unselected positive straight history at a fixed period. The strength on a reached grid $V_i$ is $X_i$ with $c i^{1/4}\le X_i\le C i$ by [the pressure comparison](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect). We include the microscopic grid. All positions below are in sites of $V_i$. We use $i\to\infty$ with any finer starting cutoff $K\ge i$. Take $B=i^\delta$ for a sufficiently small fixed positive $\delta$, with spacings rounded to integers. The constants can depend on the fixed moment order and the fixed period.

Consider an input box of side $O(B)$ around time zero. At spatial sites $x$ of this box take bounded local readings $A_x$ of the entire finer history, valued in the Lie algebra in the frame at $x$, with gauge covariance by the adjoint representation there. One may use a fixed number of types per site. Assume the readings use the fields and choice seeds only in a fixed-radius neighbourhood of the site in $V_i$ units on every finer grid. Extra independent local seeds are allowed. Suppose
$$
             |A_x|\le C,\qquad \sup_x\|A_x\|_p\le t,
$$
where $p\ge2$ is a fixed even integer. With $\operatorname{Ad}_{P_x}$ transport to one root by fixed paths of length $O(B)$ within a fixed enlargement, the following is valid:
$$
  \left\|\sum_x c_x\operatorname{Ad}_{P_x} A_x\right\|_p
       \le C_p\left(B^{3/40}\|c\|_2+
                  B^C i^{-1/8}(1+\log i)^C\|c\|_1\right)t
                                    +O_q(i^{-q})\|c\|_1 .          \tag{1}
$$
Here $q$ can be chosen arbitrarily, for sufficiently late $i$. The powers in the coefficient of $t$ are independent of $p,q$. There is also a bound on large local readings. For any fixed number $k$ of sites at mutual distances at least $B^{1/20}$ and numerically specified thresholds $t_x$,
$$
        \mathbb P(\forall x:\ |A_x|>t_x)
             \le C_k\prod_x\mathbb P(|A_x|>t_x)+O_q(i^{-q}).        \tag{2}
$$
For (2) one may use any bounded invariant local events as just described. The utility of (1) is the power strictly smaller than $1/2$ lost in the second norm of spatial averaging weights.

## Conditional localisation of the histories

For separated sites as in (2) use boxes of side comparable with $m=B^{1/1000}$ about them. Given $V_i$, the joint distribution of the finer inputs at these sites can be replaced by independent draws from functions of $V_i$ in the respective boxes, up to averaged variation $O_q(i^{-q})$ for every $q$. This includes polynomially many sites at this separation. For each site apply the local reverse separation of [the packet calculation](YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid) inside its own box. One can include the data at all other sites on the exterior side of the comparison. Then use the chain rule with the last conditional replaced first.

Here are the parameter details when $K-i$ is not small. For a step at index $l\ge i$ use margins proportional to $m(a_i/a_l)^{1/2}$ in that step's units, with a sufficiently small prefactor. For ratios $a_i/a_l\le i^{160}$ all counts in a local comparison are polynomial in $i$ and $l=i+O(\log i)$. The small threshold argument uses $X_l\ge c i^{1/4}$, more than needed for logarithmic powers. The globally sparse event in [the reverse calculation](../../Working/YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) costs $O(e^{-c l})$ and allows the fixed fraction of the $l^3$ count used to splice, by the same proof with a smaller count. In the ordered case of growing depth one can charge this estimate also where the fixed-defect version with linear strength is unavailable. The polynomially enlarged complete regularity condition still costs less than every fixed power by the one-owner estimate there. The truncation of the one-step drift at $l^2$ uses only the upper strength bound and works with a variation error $O(e^{-c l^2})$ at that step. For larger ratios the margins dominate $C l^{60}$ and the full reverse sampling comparison applies with a summable error as $l$ increases. To keep readings at every finer grid, retain in the disjoint simulations all the previously drawn inner input coordinates needed at that step. The proof via averaging against the true coarser marginal applies without change because in reverse order the finer law conditional on the current grid is independent of the coarser history. A fixed-radius observation of the present grid fits in the same boxes.

We can take each local kernel equivariant. Average any local approximation by all site changes on its argument and its output with the indicated inverse actions. Haar invariance, covariance and contraction preserve the integrated comparison. Equivalently take the true conditional marginal given the local reached box, which costs at most twice the one-site approximation error, and choose its covariant version by this averaging.

Inside each local box choose a tree from its centre and express its field in tree gauge. The relative loop products on the nontree edges determine the orbit, including their common centre frame. In a common frame at one point of the large box use these cycles conjugated by paths from that point to the local centres. The local kernel in the transported frame is a function of just these conjugated products. This uses covariance at the centre. The restored tree gauges do not add any data to the transported readings. Distinct local draws use private seeds. One may also work with the kernel itself rather than a realisation of its seeds.

## The actual local integration identity

We give the needed good-event version of integration by parts for the vector of these local cycles. Throughout this proof the number of sites and loop coefficients is polynomial in $B$. The following statements allow any such fixed polynomial with $\delta$ decreased first. Write $Q$ for the current classical Hessian and $G=(Q+d_4d_4^*)^{-1}$, as in [the packet calculation](YM4_Packet_Suppression.md#a-moment-estimate-in-the-actual-reached-law). For each box let $l$ run over the signed tree cycles there. In that box normalise the list by the inverse square root of its matrix $(l,G l')$. Use the same normalisation on the scaled clipped based loop logs. Call the resulting column $Z_x$, and concatenate these to $Z$. The normalising matrix exists: the currents annihilate gradients and a unit assignment on the nontree edges has energy at most $C$, so the least eigenvalue of the matrix before taking its inverse is bounded below. All matrix entries, ranks and norms are polynomial in $B$ by bounded path fillings. Use real orthonormal colour components.

Let $\Sigma$ be the matrix of the form $(l,G l')$ on the concatenated normalised list. Its diagonal blocks are identities. For sites in one separated family,
$$
             \|\Sigma_{xy}\|\le C m^4/(1+|x-y|)^4\quad(x\ne y),
              \qquad \|\Sigma-1\|\le C (m/B^{1/20})^4 .            \tag{3}
$$
Indeed use the compact filling (6) of the packet calculation, without the time restriction, on a norm-one combination in each box. Its proof by curl duality and cutoff applies on an enlargement of size $O(m)$. The kernel of $d_4Gd_4^*$ between the two boxes is bounded by $C(1+|x-y|)^{-4}$ by the dyadic annulus estimate. Each first norm of the filling is bounded by $C m^2$. Sum the resulting block operator bounds by spatial packing in three dimensions. This use of three dimensions matters.

We claim there are smooth input vector fields $W_j$ on the reached variables, indexed by the real components of $Z$, and a common cutoff $0\le\zeta\le1$, with
$$
   D_{W_j} Z_l=\zeta\,1_{j=l},\qquad
   -\operatorname{div}_{\mu_i}W_j
           =\zeta(\Sigma^{-1}Z)_j+E_j .                            \tag{4}
$$
Here $\mu_i$ denotes the actual reached marginal. The errors and all the variables and derivatives needed in (4) are polynomially bounded, and except on a set of probability $O_q(i^{-q})$ for every fixed $q$,
$$
             \zeta=1,\qquad |E|\le i^{-\epsilon_1},
                          \qquad |Z|\le B^C(1+\log i)^C .          \tag{5}
$$
A fixed $\epsilon_1>0$ independent of $\delta$ can be used for sufficiently small $\delta$. Decrease $\delta$ further so any of the fixed polynomial counts below multiplied by the right side for $|E|$ still tend to zero by a power.

For detail use the construction of the proof of (3) of the packet calculation with $R_0=\lfloor i^{1/400}\rfloor$. It applies to $X_i\ge c i^{1/4}$ since $R_0^6/\sqrt{X_i}=O(i^{-1/8+6/400})$. In particular (4) there gives, after removing a linear gradient in the estimate of an error, a bound $P_i\sqrt{R_0}$ on the scaled link array, with $P_i$ a fixed logarithmic power. For the averaged-curvature estimate at radius $\sqrt{R_0}$ use the next reached grids; their strengths differ by at most $O(\log i)$ by bounded increments. For microscopic input start with the actual Wilson action. For reached input use the frozen derivative expansion as in the packet calculation. Its finite-difference argument has polynomial derivative bounds since $X_i\le C i$.

For each normalised $l$ take the variation $G l$, cut off smoothly at scale $R_0$ and transported to input coordinates, with factor $X_i^{-1/2}$. By a local filling $l=d_4^*p$ with first norm at most $B^C$, the commutator bound there is $C B^C/R_0$ in first norm. Thus its potential derivative equals the corresponding $Z$ entry with error
$$
        B^C P_i\big(R_0^{-1/2}+R_0^6/\sqrt{X_i}\big)
$$
on success, using the linear gradient subtraction. The directional derivatives of the list on these variations are the matrix $\Sigma$ up to the smaller Taylor errors from the common frames. This uses the full curl derivative of each loop at identity with its signed incidences, since the gradient of a return transport produces only a bracket with the small holonomy. Invert the actual derivative matrix on the regular chart and multiply the fields by a common smooth cutoff, one on the good event. One can take a product of small-plaquette cutoffs on the analysis box with threshold $i^{-1/16}$, times a smooth cutoff of the matrix's squared distance to $\Sigma$ equal to one on a sufficiently small ball. On the support the matrix inverse is bounded by two at late $i$. On the good event the Haar divergence before correction has size at most $C B^C R_0^2/\sqrt{X_i}$ by the first norms of the kernels and the path lengths. Derivatives of the inverse cost at most $C B^C R_0^4/\sqrt{X_i}$ in the divergence by twice differentiating the bounded products and the matrix inverse, counting the variation kernels by their first norms $C B^C R_0$. These bounds prove (4)–(5), for instance with $\epsilon_1=1/2000$ after reducing $\delta$. No good-event indicator is differentiated. The exact density has polynomial one-link score bounds also on the exceptional set by the last chord formula.

A consequence for the original marginal used below is
$$
               \|(h,Z)\|_{p}\le C_p|h| .                          \tag{6}
$$
Use the derivative given by the linear combination $\Sigma h$ in (4) with multiplier $(h,Z)^{2k-1}$ for unit $h$. On the regular set the error is bounded by $i^{-\epsilon_1}$ times a fixed constant times the preceding absolute power, and the complementary part costs $O_q(i^{-q})$ at each fixed moment. The main derivative is $(2k-1)(h,\Sigma h)$ times the preceding even power. Induction, or division of the scalar power inequality, proves (6), also at higher fixed orders. This calculation takes place under the original unselected probability.


## Mixing independent copies by linear changes of the readings

The next comparison uses actual independent copies of the Wilson histories. On a product of at most $B^C$ such copies put $\mathfrak S=\operatorname{diag}(\Sigma,\ldots,\Sigma)$. If a real matrix $U$ on the reading coordinates satisfies $U\mathfrak S U^{\rm t}=\mathfrak S$ and has positive determinant, then for every bounded nonnegative table $H$,
$$
          \mathbb E H(UZ_{\rm all})\le
                       2\mathbb E H(Z_{\rm all})+O_q(i^{-q})\|H\|_\infty .
                                                                    \tag{7}
$$
The same holds in the inverse direction. Indeed write $U=e^A$ with $A\mathfrak S+\mathfrak S A^{\rm t}=0$, $\|A\|\le C$ by the real rotation planes after whitening. Its trace is zero. Insert the product of the $\zeta$ cutoffs and differentiate the integral of $H(e^{tA}Z_{\rm all})$ for $0\le t\le1$. Use (4) by parts in each original coordinate, since the velocity on the original list is $A Z_{\rm all}$. The contribution from differentiating that coefficient is the negative trace times the product of cutoffs. The leading scores sum to zero pointwise by skewness in the metric $\mathfrak S^{-1}$. On (5) the remaining multiplier is bounded by $i^{-\epsilon_1} B^C P_i$, including the number of copies. Thus the absolute derivative is bounded by a quantity tending to zero times the nonnegative cutoff integral plus $O_q(i^{-q})\|H\|_\infty$. Integrate the scalar differential inequality and remove the cutoffs. This proves (7) first on smooth bounded functions, then on all bounded tables by regular approximation for the two finite laws. Polynomial bounds on the variables on failure suffice. One can include independent seeds in the tables.

For a vector of readings $Z$ in the original law and a bounded Lipschitz function $G_0$ on their Euclidean coordinate space, (7) also yields
$$
      \|G_0(Z)-\mathbb E G_0(Z)\|_p\le
        C_p\,\operatorname{Lip}(G_0)+O_q(i^{-q})\|G_0\|_\infty .     \tag{8}
$$
For smooth $G_0$ interpolate between $Z$ and an independent $Z'$ by $Z\cos t+Z'\sin t$. The pair of the interpolated point and its velocity is a rotation satisfying (7). In bounding the moment of the derivative apply (7) to the $p$-th power of the derivative at an independent pair. The velocity can be clipped outside the deterministic polynomial bounds for either pair, and (6) then bounds the moment by $C_p\operatorname{Lip}(G_0)^p$. Integrate to $\pi/2$ and use Jensen. Smooth approximation gives the assertion, also componentwise for a fixed output dimension.

To treat functions on individual small boxes, take independent copies $Z^{(0)},Z^{(1)},\ldots,Z^{(N)}$ where $N$ is the number of separated boxes in the family. Write $I$ for identity. Choose $0<a<1$ by
$$
        1-a^2=C_0 (m/B^{1/20})^4,\qquad
            T=(I-a^2\Sigma^{-1})^{1/2},
$$
with $C_0$ large enough by (3). Then
$$
    Y_x=a Z_x^{(x)}+(T Z^{(0)})_x,\qquad
               \|T\|\le C(m/B^{1/20})^2                          \tag{9}
$$
has coefficient matrix $J$ satisfying $J\mathfrak S J^{\rm t}=\Sigma$. This follows since each retained diagonal block of $\Sigma$ is the identity. Extend its rows after whitening to a special orthogonal matrix in the larger space, choosing the determinant on the unused rows; undo the whitening. By (7) the joint distribution of $Z$ is dominated by twice that of this $Y$ up to the negligible bounded-table error. The comparison applies to two such independent lists too. It is a comparison of the given interacting distributions.

Here are useful details for the small shifts in (9). For each individual box use (4) with just its own normalised list, so $\Sigma=1$. Write $z$ for that list, $\zeta_x$ for its cutoff. On the event of (5) we can also impose $|z|\le C m^C P_i$ with the explicit bound $C m^{10}P_i$: a fundamental cycle in a coordinate tree has length $O(m)$ and area $O(m^2)$, the normalisation has bounded norm, and the list has $O(m^4)$ components. Conjugating by a longer common path preserves this bound. For $|y|\le B^{-1/25}$ the law of $a z+y$ is dominated, against nonnegative bounded readings, by twice the law of $z$ plus $O_q(i^{-q})$ times the supremum. Indeed interpolate by $a_s z+s y$ with $a_s=1+s(a-1)$. Its velocity in the original coordinates is $((a-1)z+y)/a_s$. Apply (4) as for (7). The trace is at most $C m^4 |1-a|$, and the score contribution on success is at most
$$
         C\big((1-a)m^{20}P_i^2+B^{-1/25}m^{10}P_i\big)+o(1)=o(1).
$$
On the complementary event use the polynomial bounds. By (6), the union over all sites and components of the event that a shift $(T Z^{(0)})_x$ exceeds $B^{-1/25}/2$ has probability $O_q(i^{-q})$ for every $q$: each component has every fixed moment bounded by $C_p\|T\|$, there are $O(m^4)$ per box, and $\|T\|\le C B^{-98/1000}$.

For a bounded function $f_x(z,\xi_x)$ with independent auxiliary seed and original $p$-norm at most $t_*$, its shifted average
$$
          m_x(y)=\mathbb E[\zeta_x f_x(a z+y,\xi_x)]
$$
is Lipschitz on this ball with constant $C_p t_*+O_q(i^{-q})\|f_x\|_\infty$. For smooth functions the derivative in a unit direction is the integral of $f_x(a z+y,\xi_x)$ against $a^{-1}$ times the corresponding component of the score in (4), including its error. Use (6), Hölder and the preceding shift bound. For bounded measurable functions the good cutoff image has an integrable density in the reading variables. Indeed the nonzero cutoff is on the submersion chart by (4), so local changes of variables and a partition into charts give absolute continuity. Mollify the readings or use the distributional derivative with the same bound and the continuity of translations in first norm. The shifted moment bounds used in this passage hold for bounded tables by (7)'s argument, and a mollifier in a still smaller ball can also use those bounds directly. Removing $\zeta_x$ in an expectation costs at most $O_q(i^{-q})\|f_x\|_\infty$, uniformly in the shift.

## The sums and joint tails

For the chosen separated family, conditional on $Z^{(0)}$ the readings $f_x(Y_x,\xi_x)$ are independent. The preceding shifted law bound proves (2) directly for the box readings after discarding the exceptional shift event, by applying (7) to the product of indicators. For the $p$-norm of a centred sum, first subtract the conditional means. On the good shifts the cost is at most
$$
             C_p\Big(\sum_x c_x^2\|f_x\|_p^2\Big)^{1/2}
                                   +O_q(i^{-q})\sum_x |c_x|\|f_x\|_\infty
$$
by the elementary independent moment bound (expand the even power, retaining only repeated indices). On the exceptional shifts use the supremum. For the sum of conditional means use the $m_x$ above extended by nearest projection of the shift to its ball. As a function of $Z^{(0)}$ its Lipschitz constant is at most $C_p\|T\|$ times the same weighted second norm, plus the negligible error, by Cauchy–Schwarz in the blocks of $T Z^{(0)}$. Apply (8). This proves the moment bound about the mean for $Y$. Use (7) with the absolute $p$-th power of the difference of the sums in two independent lists. Jensen proves the same centred bound for $Z$ without needing equality of the means of the two models. These arguments work for fixed-dimensional vector outputs by a basis sum.

Apply the bounds to the transported local readings furnished by the conditional localisation. They are bounded functions of $Z_x$ and a private seed except for the negligible clipping event, and their centred means under the true law vanish by global gauge rotation at the root and the zero Lie centre. The approximation may use the prescribed common path to a centre followed by the paths inside that box. A different path gives a change bounded by $C B^C P_i i^{-1/8}|A_x|$ on local success by a filling, and costs less than every power on failure. Use the true marginal moment bound for this change. The conditional localisation errors have arbitrarily large powers even after taking fixed roots and polynomial sums. For (2) use norms so a path rotation has no effect. Finally colour the spatial sites with at most $C B^{3/20}$ colours at separation $B^{1/20}$. Sum the moment bounds and use Cauchy–Schwarz over colours. This proves (1) and (2).
