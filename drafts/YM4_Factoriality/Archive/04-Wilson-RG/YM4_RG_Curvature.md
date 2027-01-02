# Low frequencies of the actual microscopic curvature

Use the [microscopic Wilson probability](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89) at fixed period, $\beta=g_0^{-2}\asymp K$, and the positive straight kernels of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2186) on the same field. Norms of Lie elements come from the quadratic term of the faithful trace action. All differences here are unscaled lattice differences on increasing orientations. Fix
$$
             R=\lfloor K^{1/80}\rfloor,\qquad
             B=(1+\log K)^{12}.
$$
Use a bounded multiple of a cube of radius $R$ on the input mesh. Use paths of length at most $C R$ inside this cube from a common root to the initial points of its links. Use their frames to compare all quantities in one Lie algebra. Put
$$
       F_p=\sqrt\beta\,\operatorname{Ad}_{P_{p_-}}\operatorname{Log}U(\partial p),
$$
with the small logarithm smoothly cut off equivariantly outside an identity chart. Use the superscript $a$ for components in a fixed orthonormal basis. Statements with probability $1-O_D(K^{-D})$ hold for every fixed $D$, at each specified cube, also simultaneously on polynomially many specified cubes. These are local statements; an exponential union over the entire period is not being taken.

## Averaged plaquettes, without subtraction

For a scalar array $w$ on one orientation of plaquettes supported in the cube with
$$
            \|w\|_\infty\le C R^{-4},\qquad
            \|\nabla_{\rm lat} w\|_\infty\le C R^{-5}
$$
including zero extension, the following holds simultaneously on the same event for all such weights:
$$
       \left|\sum_p w(p)F_p\right|
             \le C\big(B/R+R^4 B^2/\sqrt\beta\big).                \tag{1}
$$
The estimate uses the reached sequence all the way to blocks of linear size comparable with $R$ in initial units. A local equation for the derivative of a plaquette alone would leave the constant part undetermined.

Use the realised straight history up to the first reached scale with mesh ratio $b_l$ to the input of order $R$, where $b_0=1$ and consecutive ratios $B_l=b_{l+1}/b_l$ are in a fixed finite set. On this range the strength of each step is comparable with $K$ by the bare window and [the increment bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2236). Except on an event of probability smaller than every inverse power, every specified plaquette on all these levels in a fixed polynomial enlargement has defect at most $C B/\sqrt\beta$ and each last chord noise has size at most $C B/\sqrt\beta$. For the input use the microscopic plaquette estimate, and for reached fields use [the shrinking threshold argument](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) with small comparison cubes of side comparable to $(\log K)^2$ in sites, enlarged to the displayed threshold. The chord bound follows from the actual exponential density. All unions used here are polynomial in $K$.

An output link differs from the incoming straight product between its endpoints by at most $C B/\sqrt\beta$ in this region. Indeed in each fixed projection stencil two connecting paths differ by at most a bounded number of transported plaquette errors, and the regular compact map coincides with the common product on flat data and has bounded first derivatives. The same estimate holds through a fixed combined step. For the drift, the deterministic projected plaquettes are $O(B/\sqrt\beta)$ on the enlarged patch by the same comparison. The first derivative estimate [before the normalised kernel in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1961) bounds the initial force by a summable exponential convolution of these defects, with an exponential tail from the complement of the regular patch. Apply the weighted contraction in [the transport of the noise cost](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) to the displacement from the deterministic output. This gives the stated cost, including the final noise. Use a polynomial enlargement on the input grid wide enough for an additional $K$ sites at each reached level. No assumption that the entire torus is regular is needed.

Choose the root frames at the initial sites, restricting them to the nested subgrids. In these frames let $a_l$ denote $\sqrt\beta$ times the log of a level-$l$ link. At the input the root returns fill with at most $C R^2$ plaquettes, so $|a_0|\le C R^2 B$. By telescoping the group distances to identity through the straight products,
$$
                 |a_l|\le C b_l R^2B\le C R^3B .
$$
This is needed only on the boxes swept out by the weights and their fixed stencils. All lie in a fixed multiple of the input cube, including the last bounded set of coarse links. One can enlarge the frame cube at the start. The small chart is valid since $R^3B/\sqrt\beta\to0$. Denote by $F^{(l)}$ the scaled curvature in these same frames. Uniformly there,
$$
       F^{(l)}=d a_l+O(R^6B^2/\sqrt\beta).
$$
For each translation $k$ of the fine base within one centred $B_l$ block, add the translated straight segment from $y+k$ to $y+k+B_l e_\mu$ with identical endpoint connectors of opposite orientations. The sum of $a_l$ along it differs from $a_{l+1}(y,\mu)$ by $O(B+R^6 B^2/\sqrt\beta)$. This estimate holds for every such translation, regardless of any choice made in the kernel. Average these sums. On taking the ordinary linear curl the connectors telescope. Thus for some cochain $E_l$ with $\|E_l\|_\infty\le C B$,
$$
   F^{(l+1)}(y)=B_l^{-4}\sum_{k}\sum_{p\subset p'_y+k}F^{(l)}(p)
                    +d E_l(y)+O(R^6 B^2/\sqrt\beta),              \tag{2}
$$
where the inner sum fills the translated square of side $B_l$ with plaquettes of the fixed orientation. This use of the linear differential is after taking the actual group products. It does not linearise the probability.

For precision the error $R^6$ may be reduced to $R^4$ as in (1). Take coordinate-order paths first. Neighbouring prefixes then have a return filling of size $O(R)$, by moving the extra step past the remaining coordinate segments, so in those frames $|a_0|\le C RB$ and $|a_l|\le C R^2B$. The argument above now costs $R^4$. For other root paths, the change of frame has size $O(R^2B/\sqrt\beta)$ on the region. Conjugating $F_p$ of size $O(B)$ gives an additional error at most $C R^2 B^2/\sqrt\beta$ in the weighted reading.

Put $R_l=R/b_l$ and $w_l(y)=b_l^4 w(y)$ at coarse base points (with the input lift of $y$). The weights and first differences obey the same two bounds with $R_l$. In the sum of translated fillings over $y,k$, each input plaquette has multiplicity $B_l^2$, one translated base for each location in the filled square. Replacing its coefficient by the one at that base's coarse centre costs $O(B/R_l)$ in the integrated sum by the variation bound on $w_l$. Summation by parts on $dE_l$ costs the same. Thus the reading at level $l$ equals $B_l^{-2}$ times the next reading up to $C(B/R_l+R^4B^2/\sqrt\beta)$. Multiplication gives weights $b_l^{-2}$ on the errors. Their sum is bounded as in (1) since $\sum b_l^{-1}$ is bounded. The last reading costs $O(B/R^2)$. The event on which the input bound holds is obtained by marginalising the true joint probability, since violation at the input excludes success of the joint good event.

## The local equation with all curvature components

Use the unselected microscopic integral. On $\mathbb Z^4$ put
$$
     \Delta=d^*d+dd^*,\qquad
     \mathcal K=d\Delta^{-1}d^*
$$
on two-forms, assigning the bounded multiplier arbitrarily at the single zero frequency. Tensor $\mathcal K$ with the identity on colour. This is an orthogonal projection on the closure of the curls. For a finite list $I$ of plaquette and colour indices in the central quarter of the box and a polynomial $P$ of fixed degree in their components with polynomially bounded coefficients, one has for $a\in I$,
$$
 \left|\mathbb E F_a P-\mathbb E\sum_{b\in I}\mathcal K_{ab}
                                \partial_b P\right|
 \le C\epsilon_K\mathbb E\left(|P|+\sum_{b\in I}|\partial_b P|\right)
                                 +O_D(K^{-D}),
 \qquad\epsilon_K=B/R+R^5 B^2/\sqrt\beta .                       \tag{3}
$$
Either enlarge the cube in (1) by fixed factors or use a fixed small multiple of $R$ for the following cutoffs.

To prove (3), write $G$ for the scalar Green kernel on the infinite lattice. For each fixed order $k$ its $k$-th differences are $O_k((1+|z|)^{-2-k})$. This follows by splitting the symbol $1/\sum_\mu |e^{ip_\mu}-1|^2$ into smooth dyadic annuli. At frequency radius $\rho$ the inverse transform after the differences is bounded by $C_{k,N}\rho^{2+k}(1+\rho|z|)^{-N}$ by integration by parts, and the smooth outer piece has arbitrary decay. Sum the geometric estimates. Choose $G_R=\chi(\cdot/R)G$ equal to $G$ on the pair separations in use and supported inside the enlarged box. Its Laplacian is $\delta_0+w$ where $w$ obeys the two estimates of (1), by the product difference formula and harmonicity away from zero.

Take $u=d^*(G_R(\cdot-z_a)e_{\mu\nu})$ in the measured orientation and colour. Then $\sum|u|\le CR$, $\sup|u|\le C$, $d u$ on the list is the corresponding column of $\mathcal K$, and
$$
                  d^* d u=d^*((\delta_{z_a}+w(\cdot-z_a))e_{\mu\nu}).
$$
The equality follows from commutation with $\Delta$ and $d^{*2}=0$. Use at each positive link the left derivative in the direction transported from the common root by the inverse of its prefix. For the combined derivative $D_u$ the absolute Haar divergence is at most $C R^2$ by the length of the prefixes. Use the coordinate-order frame for the moment. For the negative log Wilson density $J$,
$$
    \beta^{-1/2}D_u J
             =\langle u,d^*d a_0\rangle+O(R^3 B^2/\sqrt\beta)
             = F_a+O(\epsilon_K)
$$
on the good event. The first error follows by Taylor expansion of the actual four factors at each plaquette in the base frames held fixed for the first variation. For the second equality use (1), including its first-difference assumption on $w$, and the small link chart. For the reading itself the derivative of the rooted transport must be included. The product derivative gives
$$
            \beta^{-1/2}D_u F_b
                    =\mathcal K_{ab}+O(\epsilon_K).
$$
Indeed the incidence error for the plaquette is at most $C R B/\sqrt\beta$ in the coordinate-order gauge, and differentiating its return transport costs at most $C R B/\sqrt\beta$ from the bracket with $F_b$. Paths of length $O(R)$ in another common system of frames give the same conclusions with the cruder $O(R^2B)$ link bound and hence force error $O(R^5B^2/\sqrt\beta)$. This proves (3) by Haar integration by parts on the torus. The cutoffs are on the readings only. All differentiated quantities on the exceptional event are polynomially bounded by compactness and the lengths and the smooth clipping, and no good-event indicator was differentiated.

## Concentration for a family of quadratic readings

For a real symmetric matrix $T$ on the list put $Z=F^{\rm t}TF-\operatorname{Tr}(T\mathcal K)$, $M_1=\sum_{a,b}|T_{ab}|$ and $M_2^2=\sum_a(\sum_b |T_{ab}|)^2$. For fixed $p\ge1$ integral and polynomially bounded matrices,
$$
 \|Z\|_{2p}\le C_p\left(B M_2+\epsilon_K B M_1+
        \sqrt{\epsilon_K(M_1+B^2 M_1^2)}\right)+O_D(K^{-D}).       \tag{4}
$$
Use (3) with $P=(TF)_a Z^{2p-1}$ and sum in $a$. The derivative on $(TF)_a$ removes the entire trace contribution. The remaining leading expression is $2(2p-1)\mathbb E[(TF)^{\rm t}\mathcal K(TF) Z^{2p-2}]$, bounded in absolute value by $C_p B^2 M_2^2\|Z\|_{2p}^{2p-2}$ up to the negligible exceptional term. For the errors use $\sum_a|(TF)_a|\le C B M_1$ and $\|\partial Z\|_1\le C B M_1$ on the good event. This gives the bound by dividing the scalar power inequality, with exceptional powers increased first. For a linear reading $u\cdot F$, the identical argument with the polynomial $(u\cdot F)^{2p-1}$ gives
$$
              \|u\cdot F\|_{2p}
                    \le C_p(\|u\|_2+\sqrt{\epsilon_K}\|u\|_1)
                       +O_D(K^{-D}).                              \tag{5}
$$
All these estimates pass as upper moment bounds for the indicated residuals under any of the fixed bounded selectors. No centring or differentiation with a selected boundary law has been used. Thus for example every polynomial list of empirical quadratic readings with $M_1$ at most a fixed power of $\log K$ and $M_2\le K^{-\theta}$ for fixed $\theta>0$ concentrates about its indicated trace to a fixed inverse power of $K$ except with probability $O_D(K^{-D})$ for each $D$. This includes mixed plaquettes with separate orientations. Constant low frequency errors from cutting the Green kernel are already included in (3).

For convolution averages it is useful to improve the first term in (4) to $C_p(\|T\|_{\rm HS}+\sqrt{\epsilon_K}M_2)$. Indeed by (5) on each row and Minkowski on the squared length,
$$
      \big\|\ |TF|\ \big\|_{2p}
              \le C_p\big(\|T\|_{\rm HS}+
                              \sqrt{\epsilon_K}M_2\big)+O_D(K^{-D}).
$$
Use Hölder with exponents $p,p/(p-1)$ in the leading expression of (4), with the endpoint interpreted directly. The other terms in its proof are unchanged.
