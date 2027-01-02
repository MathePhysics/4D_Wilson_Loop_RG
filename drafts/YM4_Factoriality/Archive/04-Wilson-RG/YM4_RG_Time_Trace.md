# Near-row response across successive straight Wilson grids

This estimate concerns the two time ends left when the side observation has a short time range. We keep both the transported connection and the actual final chord draws in the straight construction. The estimate on a regular region is uniform in the tangent vector, including directions chosen with knowledge of the realised history. The proof uses an output frame change at each step. Omitting that change would give a different operator even in the derivative at identity.

Use initial mesh units for a succession of reached grids numbered $l=0,\ldots,n$ with ratios $L_l=b_l/b_{l-1}$, $b_0=1$. These can be a portion of the [straight history of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1544) in the terminal range of indices $K-o(K)$, in particular starting on the grid of [the side marks](YM4_RG_Side_Marks.md). We take $n\le K^{1/40}$. Thus the ratios range over a fixed finite set with minimum greater than one. The strengths are comparable with $K$. Take a specified region of diameter at most $K^A b_n$ containing the supports of all input velocities, with $A$ fixed. The region may be enlarged by polynomial multiples of $b_n$. It lies in the cover without wrapping for late $K$.

For this local computation truncate each drift centre at radius $K^2$ in its output units as in the side comparison, with a fixed local boundary rule. One can delete the exterior equations and use the initial values there with a fixed completion beyond the computation. Use the same regular stationary coefficients. The weighted contraction of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555) changes the original normalised path law on the full period by $O(e^{-c K^2})$ in variation, also keeping the input. All statements about tangent propagation below refer to this explicit construction. No derivative of a variation-norm error is taken. In the interior of a regular patch the truncation has the same weighted derivative bounds as the drift itself. In fact the restrictions of the implicit map and of the integrated map have the same contraction estimates on a smaller fixed analytic neighbourhood, since deleting the exterior rows only shortens the absolute derivative sums. The exponential tail estimate for a change beyond the cutoff applies on this neighbourhood by the weighted contraction. Cauchy on one or two distinguished slots then gives the derivative tail, with any polynomial counting cost absorbed by slightly reducing the exponent. On a completely regular interior this is also seen by completing with the same data farther out and comparing the two truncated computations.

## The tangent map in transported frames

Use left velocities $u_e=\dot V_e V_e^{-1}$ and counting norms. The deterministic projection $W$ at one step has, at identity, differential
$$
                  dW(u)=P u+D^0 c(u),\qquad
      (P u)_\mu(y)=L^{-4}\sum_{k\in I_L^4}
                  \sum_{r=0}^{L-1}u_\mu(y+k+r\hat\mu),             \tag{1}
$$
where $D^0 c$ is the initial minus terminal difference on a link, and $c_y$ is the mean of the differentials along the starting connectors. This is [the ordinary compact ODE](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1709). Use the starting-endpoint left velocities of the same connector products for $c_y$ on a regular nonflat array. These are local linear functions of the input velocities. For a fixed combined step the construction is composed at its finitely many substeps, carrying site changes by equivariance. At flat data the output is the composition of the $P$ maps modulo the accumulated connector gradient. If the succession includes the initial sharp step, its map is the straight path sum without averaging. For this one step only, (4) below has a further fixed multiplicative constant, harmless in (5)–(7).

The row sums of $P$ are $L$ and the column sums are $L^{-3}$. Indeed for each $r$ there is one centred block containing the displaced fine site. Schur's inequality gives
$$
                          \|P\|_{2\to2}\le L^{-1}.
$$
At identity let $Q$ be the ordinary Hessian of the outgoing regular stationary classical energy, in the trace metric. It is positive semidefinite by the [plaquette bounds of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193). Denote the noise parameter in the step by $\sigma$. The actual [implicit and integrated drift equations](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) give, for infinitesimal left velocities about the identity field,
$$
       Z(t)=(1-tQ)^{-1}Y(t),\qquad
                  Y'(t)=-\tfrac12 Q(1-tQ)^{-1}Y(t).
$$
In fact the projection inverse at zero has derivative one, the half squared chord has Hessian one there, and $\int_0^1 u\,du=1/2$ in the derivative of the averaged gradient. The contraction interval ensures $1-tQ>0$. Therefore the derivative from the projected array to the drift centre is
$$
                  A=(1-\sigma Q)^{1/2},\qquad \|A\|\le1.           \tag{2}
$$
It preserves gradients by gauge equivariance. All comparisons in (1)–(2) use the periodised cover expressions or their infinite cover with exponentially small truncation tail.

Write $D_V c(e)=c_{e_-}-\operatorname{Ad}_{V(e)} c_{e_+}$. At a realised regular field, remove $D_W c$ from the proposal velocity by a site change of the output frame. Apply the drift differential to the remaining velocity. Denote the resulting map by $P_l^\sharp$. Equivariance permits making this change before the drift. For the final normalised draw at centre $Y$, one can use $V=Y N$ with $N$ distributed with the centred chord probability, independently per link. Keeping this right multiplier in the moving frame leaves the left velocity unchanged. In original coordinates the noise is conjugated at the terminal site by a rotation chosen before this draw, preserving the chord law. Thus with additional left velocities $z_l$ contributed by varying the noise, the recursion in the new frames is
$$
                       u_l=P_l^\sharp u_{l-1}+z_l .                \tag{3}
$$
The additional velocity is the left velocity of the right multiplier conjugated by the centre. For an actual coupling with unchanged noises use $z_l=0$. Formula (3) for general velocities is a pathwise differential with the stated choice of fibre coordinates. It does not claim that field-dependent noise displacements preserve probability. The frame choices can be made along a smooth input curve by the ordinary differential equation for the site rotations, since the connectors give their instantaneous generators. They lift to the later grids by gauge covariance. Equivalently one differentiates one step at a time in the just chosen representatives. With the truncated centre use covariant deletion of equations or complete the fixed exterior outside the supports of the changes. All sites on which the frames change are included with the cutoff margin.

## Uniform bound on regular histories

Except on an event of probability $O(e^{-cK^{1/2}})$ for the specified region, all input and output plaquette defects through these steps on the enlarged region are at most $K^{-1/4}$ up to fixed constants. To check the probability use [the multiplicative short-cube argument](../../Working/YM4_RG_Fixed_Defects.md#local-cylinders) with a compatible comparison cell of side comparable to $(1+\log K)^2$ at each output, retaining only one specified central link neighbourhood. In the short cube the passing penalty is $c K^{1/2}$ by the regular action bound, the failure penalty is $cK$, and the log volume allowance is at most $C(1+\log K)^9$. The multiplicative localisation costs $C K e^{-c(1+\log K)^2}$ in the log, by the last normalised chord even on the rare event. Shortening to that cube costs $C(1+\log K)$ by the common stop comparison and a fixed sixteenth root. At the microscopic input use the chord defect in the bare action. There are at most $\exp(C_A K^{1/40}+O_A(\log K))$ positions and scales in the enlarged region. All histories have their actual unselected marginals in this argument before applying the truncation error. Fixed selection weights can be charged once. The margins accommodate the propagation in (3), since a step reaches $C K^2 b_l$ and the mesh ratios are geometric.

On that event, for vectors supported in the enlarged propagation regions,
$$
     \|P_l^\sharp\|_{2\to2}\le L_l^{-1}(1+C K^{-1/32}).
                                                                    \tag{4}
$$
Here the maps may be restricted to the successive deterministic propagation regions, setting unused entries to zero. Their absolute row and column sums, weighted by $\exp(c\,{\rm dist}/b_l)$ in initial distances, are bounded uniformly. The connector terms have fixed range, and the latter assertion follows from the regular derivative bounds of the gradient flow. For (4) take $D=\lfloor K^{1/32}\rfloor$ and localise by a smooth squared partition on boxes of side $D b_l$, sampled at both grids with common physical locations. On a fixed multiple of one such box put the input in coordinate tree gauge. The links there have defect at most $C D^2 K^{-1/4}$ by plaquette filling. The projected links, connectors and all regular calculations there are within $C D^2 K^{-1/4}$ of their flat values, taking an additional margin $D$ in output units for tails. In these fixed frames the derivative of the corrected projection and drift differs from $AP$ in absolute row and column sums by at most $C D^2 K^{-1/4}+C e^{-cD}$. This follows by integrating their second derivative rows along the small chart and summing the weighted tails from outside. These estimates are in the smaller regular chart of the straight construction. The transformations of all site and link tangent norms by these fixed frames are isometries. For the localisation error, the commutator from summing squares of the output localisations instead of applying the map to the input localisations has direct-sum norm at most $C/D$ times the input norm. Indeed the vector of differences of partition values at a pair has length at most $C\,{\rm dist}/(D b_l)$ and the kernel has absolute first moments on both indices. Use Minkowski and Schur. Equations (1)–(2) now give (4). Fixed-step combinations have bounded ratios and only increase the constant.

Let $\Pi_{jl}=P_j^\sharp\cdots P_{l+1}^\sharp$ with $\Pi_{ll}=1$. For any nonnegative distance function $d$ of Lipschitz constant one in the original mesh and either sign,
$$
      \| e^{\pm c_0d/b_j}\Pi_{jl}e^{\mp c_0d/b_j}\|_{2\to2}
                                      \le C b_l/b_j .             \tag{5}
$$
The locations in the two exponentials are on their respective grids. At the step $k$ the perturbation of the conjugated operator is bounded by $C c_0 b_k/b_j$ using the absolute exponential moments, for $c_0$ sufficiently small. Multiply (4) with these additions, using $\sum_{k\le j} b_k/b_j\le C$ and $n K^{-1/32}\le1$. This is the reason for keeping the leading coefficient in (4). A fixed loss greater than one at every step would change the decay power.

## Trace on all time windows

Take $R\ge1$ and $B_j=\{|t|\le R b_j\}$, measuring $t$ in the initial grid. Use the starting sites of links with a one-link rounding allowance. On the same regular event, for all propagated variations (3),
$$
 \sum_{j=0}^n\|u_j\|_{B_j}^2
    \le C\left((1+R)^2
          \sum_{x,t,\mu}\frac{|u_{0,\mu}(x,t)|^2}{(1+|t|)^2}
                         +\sum_{j=1}^n\|z_j\|^2\right).           \tag{6}
$$
For the input term use (5) with negative exponent and $d=(|t|-(R+2)b_j)_+$. At time $t$ the sum of the resulting squared coefficients is bounded by
$$
        C\sum_j b_j^{-2}\exp[-2c_0(|t|/b_j-R-2)_+]
                      \le C (1+R)^2/(1+|t|)^2 .
$$
Split at $b_j=|t|/(2R+4)$ and sum geometrically on the large side, using exponential decay on the other side. For the inhomogeneous terms apply (5) without weights and sum in $j$ using the summable convolution $b_l/b_j\le 2^{-(j-l)}$ for $l\le j$. This proves (6) with constants independent of the number of grids.

On a time interval in the input grid choose temporal gauge from time zero, also for variations. One may apply the bounds on a larger lifted box, extending the velocities by zero after the interval. Write $p_{x,t,\mu}$ for the left velocity of the temporal plaquette in this section. The two successive spatial links obey $V_\mu(x,t+1)=P_{x,t,\mu}V_\mu(x,t)$ for a suitable orientation of the temporal plaquette. Hence
$$
         u_{0,\mu}(x,t+1)=p_{x,t,\mu}+
                     \operatorname{Ad}_{P_{x,t,\mu}}u_{0,\mu}(x,t).
$$
There is no curvature times a temporal primitive in this formula. The triangle inequality and the discrete Hardy inequality for partial sums on each half interval give
$$
     \sum_{j=0}^n\|u_j\|_{B_j}^2
        \le C(1+R)^2\big(\|u_{0,\rm spatial}(0)\|^2+
                            \sum_{x,t,\mu}|p_{x,t,\mu}|^2\big)
                                      +C\sum_j\|z_j\|^2 .          \tag{7}
$$
For the Hardy bound one can apply Schur to $t^{-1}1_{1\le k\le t}$ with weight $k^{-1/2}$, obtaining a constant independent of interval length. On a time circle the gauge need only be used on the indicated lifted portion with a free outer edge, or one includes the last wrap velocity separately in (6). The admissible region may have polynomial diameter in the final mesh units throughout.

In particular the cap velocities with row held fixed incur no factor counting the near-row layers. For a moving row the term at time zero remains. The estimate is a property of the full interacting forward map in moving frames. It is not a Hessian bound for the negative log of the cap marginal.
