# A nonlinear Wilson trace estimate with the frame separated

This is a local estimate in the actual link variables. It complements [the logarithmic estimate at the flat field](YM4_Aperture_Form.md). The functional is a first variation on the spatial row. Its divergence constraint, rather than smoothness of a primitive, supplies the cancellation here. The cost of a variation of the transverse transport is kept separately.

## Geometry and statement

On a rectangular patch take the normal spatial direction $r=0,\ldots,m$, two tangential spatial directions $y$ and time $s=0,\ldots,n$ with $n\asymp m$. Here $r,s$ are lattice indices and $w=mh$ is the physical normal width. Fix the tangential and temporal links at the two normal ends. Use periodic tangential coordinates or work in a larger tangential box with the current supported away from its sides. All comparisons of Lie algebra elements use an invariant metric. Write
$$
 u_\mu(z)=\dot U_\mu(z)U_\mu(z)^{-1},\qquad
 b_{\mu\nu}(z)=\dot P_{\mu\nu}(z)P_{\mu\nu}(z)^{-1},
$$
where $P_{\mu\nu}$ is the actual plaquette based at $z$ in the positive order. These are link angles, without powers of $h$. Write $\|b\|$ for the counting second norm over the patch. Suppose each plaquette has chord distance at most $\eta$ from identity and $\eta m^2\le c$ for a small fixed $c$. Only plaquettes used in the proof need this restriction.

Choose a section for the variation as follows. On the zero row put the background radial links equal to identity by a choice of frames, and the radial velocities on each column equal to $\omega_y/m$. Here $\omega_y$ is the left derivative of the product along that column, in the starting frame. Use internal infinitesimal gauges, zero at the two ends, to distribute the velocity evenly. This is possible by summing the discrepancies along the column. In particular, when the column transport is fixed all these velocities vanish. Continue by temporal gauge from the zero row, making temporal links identity and their velocities zero; no terminal time data are fixed in making this choice. The velocity gauge changes on the two normal ends are zero since their temporal links are fixed. All $b$ on the right below are evaluated in this section. Changing the section of a variation at a nonflat field can change $b$ by a curvature commutator.

Let $J$ be a spatial row current with zero covariant divergence at interior vertices, i.e.
$$
             (J,d_0\varphi)=0,\qquad
 (d_s\varphi)_j(z)=\varphi(z)-\operatorname{Ad}_{U_j(z,s)}\varphi(z+\hat j)
$$
for spatial site functions vanishing at the two ends (use counting inner products). This is the identity obtained by differentiating gauge invariance with the ends held fixed. Define $\|J\|_3^2=h^3\sum|J|^2$ and $\|\omega\|_\Sigma^2=h^2\sum_y|\omega_y|^2$. Then
$$
 \boxed{\displaystyle
     |h^2(J,u(0))|\le C\|J\|_3
             \left(\sqrt w\,\|b\|+w^{-1/2}\|\omega\|_\Sigma\right).}    \tag{1}
$$
In particular if $|J|\le L$ on a patch of fixed tangential area, the bound is $C L(w\|b\|+\|\omega\|_\Sigma)$. The constant is independent of $h,m$ subject to the restrictions above.

## Normal estimate on each time row

In the proof all norms without a subscript are counting norms. Fix one time $s$. Write $v=u_r(s)$, $p=u_{\rm tan}(s)$. We prove that there is an internal gauge parameter $\varphi_s$ with
$$
 \begin{split}
  \|\varphi_s\|&\le C m\|v\|,\\
  \|u(s)-d_s\varphi_s\|&\le C(m\|b_{r,{\rm tan}}(s)\|+\|v\|).
 \end{split}                                                       \tag{2}
$$
This is an estimate in the given section; it makes no additional change of velocity in the plaquette norm. For the calculation rotate the background frames, at this one time, by its fixed radial prefixes. Radial links then equal identity. All velocities and plaquette derivatives are merely conjugated, since the frame changes here are held fixed during differentiation.

For a tangential direction $j$ write $A_{r,j}=\operatorname{Ad}_{U_j(r,y,s)}$ in those frames, acting on the value at the next tangential site, and set $D_{r,j}=1-A_{r,j}\tau_j$ with the position shift explicit. Consecutive $A_{r,j}$ differ by at most $C\eta$ since their quotient is the adjoint of the radial plaquette. Logarithmically differentiating that plaquette gives the exact relation
$$
    p_{r+1,j}-p_{r,j}=-D_{r,j}v_r+b_{rj}+e_{rj},
               \qquad |e_{rj}|\le C\eta(|p_{r,j}|+|v_r(y+\hat j)|).
$$
Indeed $b_{rj}=v_r+p_{r+1,j}-\operatorname{Ad}_{P_{rj}}(p_{r,j}+A_{r,j}\tau_jv_r)$. The normal endpoints of $p$ vanish. Write $v_r=\bar v+(v_r-\bar v)$ with the column average $\bar v$, and take $\varphi_0=0$, $\varphi_{r+1}-\varphi_r=-(v_r-\bar v)$, so that $\varphi_m=0$. Put $p'_r=p_r-D_r\varphi_r$. Then
$$
         p'_{r+1}-p'_r=-D_r\bar v+q_r,\qquad
         \|q\|\le C(\|b_{r,{\rm tan}}\|+\eta\|p\|+\eta m\|v\|).
$$
This uses $\|\varphi\|\le C m\|v\|$ for the difference of the two $D$'s. Summing in $r$ gives $\sum_r D_r\bar v=\sum_r q_r$. The deviation of $D_r\bar v$ from its average costs $C m\eta\|v\|$ in the full counting norm. Summing the difference equation again proves
$$
          \|p'\|\le C m\big(\|q\|+m\eta\|v\|\big).
$$
Since $\|p\|\le\|p'\|+C m\|v\|$, absorb $C m\eta\|p'\|$ and use the bound on $m^2\eta$. The residual radial velocity equals $\bar v$ and has norm at most $\|v\|$. This proves (2). The $D_r\bar v$ term is the reason that simply bounding every tangential difference of the gauge parameter separately would lose a factor of $m$.

## Returning to the zero row

Return to the original temporal frames. They give
$$
   b_{0j}(s)=u_j(s+1)-\operatorname{Ad}_{P_{0j}(s)}u_j(s),\qquad
   \|d_s-d_0\|_{\rm op}\le C m\eta.
$$
With $B=\|b\|$ the following bounds hold:
$$
 \begin{split}
     \|u_r(s)\| &\le m^{-1/2}\|\omega\|+\sqrt n B,\\
     \|u(0)\| &\le C(m B+\sqrt m\|\omega\|),\\
     \|u(s)-u(0)\| &\le C(\sqrt m B+m^{-1/2}\|\omega\|).
 \end{split}                                                        \tag{3}
$$
The first uses only orthogonality of the adjoints. For the second sum the original radial plaquette equation at time zero with $v_r=\omega/m$, starting at $p_0=0$ and absorbing $C m\eta\|p\|$. For the last, telescope the temporal equation using the second bound and $\|u(s)\|\le\|u(0)\|+\sqrt n B$. The term $m\eta\|u(0)\|$ fits the stated bound because $\eta m^2$ is small.

In (2) transform the site parameter back to the temporal frames. Then
$$
  |(J,d_s\varphi_s)|=|(J,(d_s-d_0)\varphi_s)|
                     \le C m^2\eta\|J\|\|u_r(s)\| .
$$
Average the pairing with $u(s)$ over all $s$, applying (2) and (3). The average of $m\|b_{r,{\rm tan}}(s)\|$ is at most $C\sqrt m B$. This gives (1) after multiplying by $h^2$. The argument also allows a spatial cutoff on $J$ producing a divergence of norm at most $C\|J_{\rm original}\|/m$ inside the patch, by the first line of (2). This is useful for tangential partitions with mesh gradients of order $1/m$.

## Absorption in the nonlinear Wilson form

Keep the transverse products fixed at time zero, so $\omega=0$. On this subspace (3) immediately gives
$$
             \sum_{s=0}^n\|u(s)\|^2\le C m^3\|b\|^2 .              \tag{4}
$$
The power here is a loss for the link norm. It does not occur in (1). For the actual sum of Wilson plaquette actions in this rectangle, use the path $U_e(\lambda)=\exp(\lambda u_e) U_e$ on the unconstrained links and hold the temporal and zero-row radial links fixed. This path preserves the frame condition. In the chord metric the second derivative of half the squared defect of a plaquette is
$$
  \|\dot P\|^2+\langle P-1,\ddot P\rangle,\qquad
                \|\ddot P\|\le C\sum_{e\in\partial p}|u_e|^2 .
$$
Thus its sum with strength $X$ has second variation $Q_U$ satisfying
$$
         |Q_U(u,u)-X\|b\|^2|
                    \le C X\eta m^3\|b\|^2                       \tag{5}
$$
with the metric normalised to the Wilson action. Consequently if $\eta m^3$ is sufficiently small,
$$
   \sup_{\omega=0}\{2h^2(J,u(0))-Q_U(u,u)\}
                         \le \frac{Cw}{X}\|J\|_3^2 .              \tag{6}
$$
The supremum is in the section above with the stated fixed side links. No inverse estimate at an arbitrary nonflat unconstrained field has been used.

For a fixed-frame variation in a regular patch of the retained classical action use the lower estimate [in IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1957). More precisely take variations supported inside the rectangle with a free margin to the edge of the regular chart, extended by zero, and take a completely regular background with defect bound $\eta$ and the uniform derivative estimates. Differentiating the displayed discrepancy estimate there and summing the local majorants gives $c X\|b\|^2-C X\eta\|u\|^2$, with all plaquettes included in this instance. The limiting difference of plaquette matrices gives $\dot P$ and the exponential majorant has bounded column sum. A bounded Hessian row sum for the lower order terms costs another $C\|u\|^2$. Hence the cost relative to the leading positive term is at most
$$
                           C m^3(\eta+X^{-1}).                    \tag{7}
$$
The same argument applies with a regular buffer when the chart estimate holds for the supported variations with an exponentially small Hessian tail. A uniform estimate for the *values* of an omitted log-density error does not justify differentiating that error. No such derivative is used here.

At the [near-width mesh](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) one has $m\asymp(\log i)^2$, $X_i\ge c i^{1/4}$ and the threshold $\eta_i=(\log i)^6/\sqrt{X_i}$ on a specified box of polynomial side. The right side of (7) is $O(i^{-1/8}(\log i)^{12})$. The local probability estimate puts that box inside the small-defect range with probability tending to one. It does not put the whole sphere simultaneously in one regular chart.

## Relation to the conditional problem

For the Wilson action in the rectangle one can pass to the conditional variance on a regular chart. Fix the lateral links and the column products at time zero, use free time ends and restrict the remaining links in the section to a product of small geodesically convex balls on which the stated plaquette bound holds everywhere. The gauge disintegration gives product Haar on the remaining links: at time zero keep the prefixes and the product along each column, then use the independent temporal tree starting at zero. The final radial link at time zero is determined by the product. These Haar changes are triangular, and the fixed endpoint frames can be chosen once for each fibre. The pure Wilson density in the section is therefore the exponential of the restricted action relative to the product Riemannian volume.

Let $g$ be a smooth gauge-invariant row reading with differential $h^2(J,u(0))$. Its intrinsic current before taking the section has the divergence identity above. In this conditional measure,
$$
         \operatorname{Var}(g)
              \le \frac{C w}{X}\,\mathbb E\|J\|_3^2 .             \tag{8}
$$
Indeed (5) computes the Riemannian Hessian in the product metric, because the permitted paths are product geodesics in the section. The allowed tangent fields obey (4), so this Hessian is strictly positive there. The weighted Neumann Bochner identity, applied to the solution with right side $g-\mathbb Eg$, gives the upper bound by the expectation of the dual Hessian form of $dg$. The product Ricci term is nonnegative for the bi-invariant metric, and the convex faces give nonnegative boundary terms. One may approximate the product by smooth convex subdomains using regular levels of smooth convex approximations to the maximum of the squared radial distances. Apply (6). In particular if $\mathbb E|J_e|^2\le C_F X$ for each link on a patch of fixed area, the right side is at most $C'_F w^2$.

The power of $w$ in (6) comes from a covariantly conserved row current once the column transports are fixed. The conditional integral after the two outside time regions have been integrated contains their boundary weights too. At the retained mesh there is also a likelihood of the microscopic side data. Those terms are not included in (5). Likewise when $\omega$ is free, (1) retains a frame term and (4) no longer follows. The earlier estimate on two typical orientation arrays does not bound the inverse Hessian on all angular variations. In particular (8) does not give the variance between different charts or between different values of the transverse products.
