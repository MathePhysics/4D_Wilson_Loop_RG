# The exterior covariance as a reflected force in the original measure

Use the unselected periodic Wilson transfer at fixed period $P$, mesh $h=u L^{-K}$ and $\beta\asymp K$. Take $P/h=2n$ and $X=X_0$, $Z=X_{P/2}$ the two opposite raw spatial rows. Let $B(x,z)=T^n(x,z)$ in vacuum units, $b(x)=\|B(x,\cdot)\|_2$, and $J(x)=-\log b(x)$ as in [the exterior calculation](YM4_Exterior_Curvature.md). All derivatives are with respect to the initial row $x$. Use the spatial layer $I$ of thickness $w=h^{1-o(1)}$ about the prescribed sphere. The number of lattice layers may grow subexponentially in $K$.

Write $s_e^+$ and $s_e^-$ for the score at link $e$ from each adjacent temporal plaquette in the two halves. One can include half the initial spatial action in each; it cancels in the difference. Let $Q_e$ denote the negative derivative of the corresponding force on the upper side, keeping the same convention for the initial spatial term, and use the matrix $Q$ for the negative Hessian of the first log kernel. With the half spatial term included, write $C(x,z)=\operatorname{Cov}(s^+\mid X=x,Z=z)$. Then
$$
 \begin{split}
 \nabla^2 J(x) &=
     \mathbb E[Q\mid X=x]-
          \mathbb E[C(x,Z)\mid X=x]
                           -2\operatorname{Cov}(\nabla_x\log B(x,Z)\mid X=x),\\
 v^{\rm t} C(x,z) v
    &=\tfrac12\,\mathbb E[\,|v\cdot(s^+-s^-)|^2\mid X=x,Z=z\,] .     \tag{1}
 \end{split}
$$
Indeed reflection makes the two halves independent with identical law at fixed $x,z$ and the normalised joint density of these rows is proportional to $B(x,z)^2$. For the first formula differentiate the first half twice at fixed $z$ and then the norm defining $b$, using the actual conditional law of $Z$. No bound on an inverse bridge density is involved. In particular the first covariance, even when contracted by functions of the common row, is accessible as a moment in the original microscopic measure.

For each fixed $\epsilon>0$ and $p<\infty$, take gauge covariant link velocities $v_e(X)$ supported on $I$, each using row links at distances at most $h^{1-o(1)}$ from that edge. Suppose
$$
                       \sup_e |v_e|\le h^{1+\epsilon}.
$$
Then for some $c(\epsilon)>0$,
$$
     \left\|\sum_{e\in I} v_e\cdot(s_e^+-s_e^-)\right\|_p
                                     \le C_{p,\epsilon}e^{-c(\epsilon)K}.
                                                                    \tag{2}
$$
One can use the entire spatial section with the hypothesis $h^{3/2+\epsilon}$ instead. This estimate also allows a separate arbitrary bounded multiplier from the common rows per patch of side $h^\theta$ with $\theta>0$ sufficiently small depending on $\epsilon$, using the partition in the proof. Multipliers of bounded $L^{2p}$ norm work as well by using higher moments. The claim is about an array of readings, without a smoothness condition on their dependence on the nearby row links.

## Proof of (2)

We give the parameter extension of [the section sum estimate](../04-Wilson-RG/YM4_RG_Section_Sums.md). For a section of spatial dimension $s=2$ or $3$ in that estimate use factors $b^{-\lambda}$ at every grouping in place of $b^{-2}$, where
$$
                 s/2<\lambda<s,\qquad \lambda<s/2+\epsilon .
$$
It is enough to use a smaller $\epsilon$ if necessary. Group the original layer first into the grid at $j_+=K-o(K)$ far enough from $K$ for all the spatial stencils and the thickness to be a bounded multiple of its mesh. The multiplicative loss is $\exp(o(K))$ in taking this first grouping with $b^{-\lambda}$ weights because both the radius in sites and the number of sites per group are subexponential. Use the actual local scalar $h^{-s/2-\epsilon}v_e\cdot(s_e^+-s_e^-)$ bounded by $C\beta$ per component. Its mean vanishes by time reflection, also on any symmetric torus with the corresponding lifted time phase. One can instead difference two independent copies and use Jensen as in the section calculation. In that version the choice of reflected time phase does not enter centring.

Use a separation $u^\eta$ at the one-step sum estimate for boxes of side $u$ with $\eta>0$ sufficiently small, localising the histories on $u^{\eta/50}$ boxes. The proof of [the local sum calculation](../04-Wilson-RG/YM4_RG_Local_Sums.md) loses at most $u^{3\eta/2}$ by colouring and the cross-covariance row sum is $O(u^{-4\eta(1-1/50)})$. The auxiliary shift in (9) there can be bounded by $u^{-\eta}$ with arbitrarily high polynomial probability using (6) and the smaller local boxes. In the small shift comparison the coordinate length allowance $u^{10\eta/50}$ and its square still fit. Thus the normalised mean over an $s$-dimensional box gains $u^{-s/2+3\eta/2}$ in moment norm with arbitrary inverse-power error. Partial boxes and deterministic omissions are allowed. Choose $\eta$ small first. On a comparison torus of side of order $d$ in the current grid units, group through a fraction $1-\zeta$ of its log length in a fixed number of jumps, each of ratio comparable to $d^{(1-\zeta)/n_0}$. Take $\zeta>0$ small and $n_0$ large for the available period as in the proof of (2) there. The moment bound for the unnormalised sum on an annular piece is then
$$
               C_p d^{s-(1-\zeta)(s/2-3\eta/2)}
                                            \le C_p d^{\lambda-2\alpha}
$$
for a sufficiently small fixed $\alpha>0$ after the choices of $\eta,\zeta$. For $s=2$ the layer occupies only $O(d^2)$ sites in the rescaled section and at most $O(d'^2)$ subboxes of side $d/d'$ by the bounded-slope count for the sphere. This verifies the same count through all the groupings. Choose the jump power of the mesh index small after these constants to fit the analytic patches on the short cubes.

An exceptional jump is now one exceeding $b^{-\alpha}$ times the maximal child plus $e^{-K^2/2}$. For the clipped signs in that proof the required witness has size $\gtrsim b^{\lambda-\alpha}/(1+\log b)$. Deleting the innermost positions at distance $b^\tau$ with $0<3\tau<\lambda-\alpha$ costs a smaller power, so the same disjoint annular witnesses have arbitrary polynomial probability bounds by the preceding moment estimate. The mixed chessboard count and the product of amplification factors over the path are unchanged, using $b^{s-\lambda}$ times a fixed geometric constant for the worst grouping. Stop the count at $j_-=\theta K+O(\log K)$ with $\theta$ small enough that the factor from summing the absolute patch outputs, $\exp((s-\lambda)\theta K\log L+O(\log K))$, fits the contraction of the other steps. This gives (2), also with a multiplier per last patch by the absolute patch sum bound (6) of the section proof. There is no charge per link in the exceptional term.

## The two subtractions in the Hessian

In particular $\mathbb E[v^{\rm t}C(X,Z)v]$ is exponentially small by (1)–(2) for the specified directions. For $v=v(X)$ the second subtraction of (1) has the bound
$$
  2\mathbb E\left[v^{\rm t}\operatorname{Cov}
                  (\nabla_x\log B(X,Z)\mid X)v\right]
      \le C\,\sup\|v\|_2^2\, (1+\beta)|I| h^{5/2}
                                      \sqrt{1+\log(P/h)}
$$
by (1) of [the exterior calculation](YM4_Exterior_Curvature.md), with the norm here in counting units. This part holds for arbitrary dependence on the common row. For the displayed deterministic envelope on $I$, the right side tends to zero. The reflected estimate treats the other subtraction under the stated spatial dependence of the directions. The estimate does not establish a lower bound for $\nabla^2 J$ on the unit sphere of the full conditional tangent space.
