# Stability of a boundary response in the Wilson quadratic form

Work at fixed physical period $P$ on a periodic lattice of mesh $h$, with a sphere $\Sigma=\partial B_R$ in a spatial coordinate chart at time zero. Let $w\ge h$ and take a fixed $r_0>0$ small compared to the chart margin, the radius and the period. Use Lie-algebra-valued cochains with the real invariant metric of the Wilson action. All exterior differences below are divided by $h$. Spatial and space-time squared norms use $h^3$ and $h^4$, summing once over increasing orientation indices. Write $d_x$ for the spatial differential. Take a link variation $a$ whose spatial row $a_0$ at time zero vanishes on edges outside the $w$-neighbourhood of $\Sigma$. One may also impose further homogeneous constraints. For variations fixing the quotient links the infinitesimal constraint is the same, since the group centre is finite.

## The logarithmic bound

For a spatial two-cochain $B$ with $|B|\le L$ and $|\nabla_x B|\le L/r_0$, put
$$
 \ell_B(a)=(d_x^*B,a_0)_3,\qquad E(a)=\|da\|_4^2.
$$
The subscripts here denote dimension of integration. Then for $w$ sufficiently small
$$
       |\ell_B(a)|^2\le
          \frac{C_{R,P,r_0} L^2}{\log(r_0/w)}E(a).                   \tag{1}
$$
There is no factor involving the number of tangential links. The estimate permits a coherent variation of the relative transport across the entire opening. It uses the gauge-compatible form of the current: a constant spatial harmonic current is not of the displayed form.

Set $b=d_x a_{\rm spatial}$ on each row and $e_{\mu}=(da)_{t\mu}$ on the time intervals. The discrete Bianchi identity is
$$
                      (b_{m+1}-b_m)/h=d_x e_m .
$$
The support of $b_0$ lies within $w+3h$ of the sphere. Choose $\chi_m$ at the base points of spatial plaquettes as a function of $\rho=(t^2+\operatorname{dist}(x,\Sigma)^2)^{1/2}$, where $t=mh\ge0$. It is one through $8w$, zero beyond $r_0$ and $\log(r_0/\rho)/\log(r_0/(8w))$ in between. For $\psi_m=\chi_m B$ and $m$ ranging from zero to an empty terminal row, telescoping the pairing gives the exact identity
$$
 \ell_B(a)=-\sum_{m\ge0} h\left[
    (e_m,d_x^*\psi_{m+1})_3+
    (b_m,(\psi_{m+1}-\psi_m)/h)_3\right].                           \tag{2}
$$
The summation stops before going round the period. In a dyadic shell $\rho\asymp r$ above $8w$ the weighted number of positions is at most $C_R r^2$, including mesh enlargements. Indeed there are $O(r/h)$ rows and the spatial tube has volume at most $C_R r$. Each difference of $\chi$ there has size at most $C/(r\log(r_0/(8w)))$, also across the endpoints by clipping. Summing over the shells costs $C/\log(r_0/w)$ in squared norm. The squared norm of $\chi$ itself costs $O(w^2+r_0^2/\log^2(r_0/w))$ by the same shell sum starting from the outer edge. Apply Cauchy–Schwarz to (2), using the difference product rule. This proves (1) at the cutoff.

The leading form used here is exactly the Hessian of the [microscopic Wilson action](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89) at the trivial field in physical link coordinates $U_e=\exp(h a_e)$, up to the inverse strength and the fixed metric normalisation. The Hessian of the straight lifted classical action on a retained mesh also dominates $c E$ by [the periodic plaquette comparison and its differentiated form](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311). In both cases this is a statement about the leading quadratic coefficient, with all tangential positions retained.

## An actual perturbation estimate

For a positive form $Q$ on the allowed variations write
$$
        \mathcal R_Q(\ell)=\sup_a\big(2\ell(a)-Q(a,a)\big).
$$
This is the squared dual norm on the quotient by the kernel, provided the functional annihilates the kernel. If $Q_0\ge c X E$ and
$$
         |(Q-Q_0)(a,a)|\le \varepsilon Q_0(a,a),\qquad
                      0\le\varepsilon<1 ,
$$
then
$$
          \mathcal R_Q(\ell_B)
         \le \frac{C L^2}{c X(1-\varepsilon)\log(r_0/w)}.          \tag{3}
$$
Only the lower form comparison is used. It follows from (1) and maximisation in the overall size of $a$. There is no series in the total Wilson action here, and the positive power of the inverse strength does not multiply an additive error. The inequality holds unchanged if one integrates unused variables at the level of the quadratic form by minimisation: the infimum over the extensions of each boundary value preserves the lower comparison. In particular one never needs an exponential tree bound for the full boundary response.

A related probability statement follows on a convex chart with product measure in linear coordinates and density proportional to $\exp(-I)$, including the coordinate Jacobian in $I$. If $\nabla^2 I\ge c X(1-\varepsilon) E$ after removal of exact null directions, and $Dg[a]=(d_x^* B_z,a_0)_3$ at configuration $z$, then
$$
      \operatorname{Var}(g)
          \le \frac{C\,\mathbb E L_z^2}
                   {c X(1-\varepsilon)\log(r_0/w)} .               \tag{4}
$$
Here $L_z$ bounds $|B_z|+r_0|\nabla_x B_z|$. To see this solve the centred equation for the weighted Neumann Laplacian as in [the local covariance calculation](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band). Integration by parts pairs $Dg$ with the gradient of the solution. The integrated square of the Laplacian dominates its Hessian-of-$I$ energy by the Bochner formula and convex boundary. Apply the dual form inequality pointwise and Cauchy–Schwarz. One can first use positive definite forms on the quotient and smooth convex boundary approximations. This is a conditional implication on a chart. It has not been established for the whole pinned Wilson probability.

## The aperture cost for a distant loop current

The smooth $B$ assumption of (1) can be proved for the actual leading quadratic coefficient tested from a distant spatial path, even though a line current itself has no uniform pointwise bound. Let $Q_0$ be $X$ times the flat Hessian of the straight cover action on the periodic quotient (including the microscopic case). Let $C$ be a closed spatial lattice path of zero winding and bounded physical length at a fixed positive distance $\delta$ in time from the row. In a unit colour direction put $L_C(a)=h\sum_{e\in C}\pm a_e$ in that direction. This is a colour component of the first variation of matrix transport at identity. The trace of a single infinitesimal generator vanishes for the groups here.

Write $\mathcal K_w$ for the variations with the row fixed outside the aperture and $\mathcal K_0$ for those fixing the entire row. Use the same global form on the two spaces. Then
$$
 0\le \mathcal R_{Q_0|_{\mathcal K_w}}(L_C)
             -\mathcal R_{Q_0|_{\mathcal K_0}}(L_C)
       \le \frac{C_{\delta,P,R,C}}{X\log(r_0/w)}.                   \tag{5}
$$
All quantities are defined on a finite lattice before the subtraction. In particular the individual line self-energies need no uniform upper bound.

For given spatial row $b$ let $H b$ be its minimum-energy extension. Modulo the null directions this is the orthogonal complement of $\mathcal K_0$. Exact spatial gradients and constant spatial links have zero-energy extensions and pair to zero with $L_C$. Orthogonal splitting in the variational formula leaves precisely the dual norm on the extra variations of the functional $L_C(Ha_0)$. We verify it has the form of (1).

At nonzero spatial momentum $p$ in physical units put $r(p)=|e^{ihp}-1|$ with the Euclidean norm over the three components. Work on the spatial complement of lattice gradients. The bulk symbol $Q$ in mesh units, after removing the strength and the scalar mesh factor, is bounded above and below there in the four-dimensional gradient complement by constant multiples of the lattice Laplacian symbol. For inversion add the outer product of the lattice gradient with itself. This preserves the transverse response. The inverse $G$ of the resulting symbol has
$$
   |\partial_\theta^k G(\theta,hp)|
          \le C_k(r(p)+|\theta|)^{-2-k},\qquad |\theta|\le\pi .
$$
Use the vanishing constant and linear jets, ellipticity and exponential summability of the classical Hessian rows in the [flat symbol calculation](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311). These properties apply to the [straight variant](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2186). The gradient term can be omitted when inverting on the transverse subspace. A row source transverse in space and zero in the temporal component is orthogonal to the full gradient at every $\theta$.

With $N=P/h$, take the spatial transverse compression $G_T$ and write
$$
       K_s(p)=N^{-1}\sum_{\theta=2\pi j/N}e^{is\theta/h}G_T(\theta,hp).
$$
The transverse row of $H b$ at $s$ is $K_s K_0^{-1}b$ in these coordinates, by solving with a transverse Lagrange multiplier on the zero row. Its longitudinal trace can be corrected by an exact gradient at zero cost. One has $K_0\asymp r(p)^{-1}$ as positive matrices by summation of the two ellipticity bounds, since $r(p)\gtrsim 1/N$. For $\operatorname{dist}(s,P\mathbb Z)\ge\delta$ cyclic summation by parts $k$ times gives
$$
        \|K_s\|\le C_k (h/\delta)^k r(p)^{-1-k}.
$$
Indeed each Fourier difference has mesh $2\pi/N$ and dividing by $|1-e^{2\pi i s/P}|$ costs at most $C P/\delta$. The summed inverse derivative is bounded by $C_k r^{-1-k}$ using $r\gtrsim1/N$. Thus $\|K_s K_0^{-1}\|\le C_k(1+\delta |p|)^{-k}$ for the least momentum representatives, also using the zeroth bound.

Apply the adjoint multiplier to the spatial line current, whose Fourier components are bounded by its physical length in fixed volume. The resulting $J$ has zero mean, is transverse and has the indicated rapid decay. Take $B=d_x\Delta_x^{-1}J$ with the positive spatial Hodge Laplacian on the nonzero modes. Then $d_x^*B=J$, and the multipliers from $J$ to $B$ and to its first spatial differences are bounded respectively by $C/|p|$ and $C$. Absolute summation with $k>4$ proves the required bounds in (1) uniformly in the cutoff. Apply (1) and the variational estimate to prove (5). By polarization and positivity of the difference of the inverse forms the same bound holds for the mixed response of two such currents, also on opposite sides of the row.

## Stability for perturbations near the opening

There is an estimate for the *difference* in (5) under a spatially localised perturbation. Let $\mathcal N$ be inside $|t|\le\delta/3$ and spatial distance $l$ from the sphere, with $h\le l\le r_0$. Let $E_{\mathcal N}$ restrict the plaquette sum in $E$ to this set. Suppose $Q=Q_0+B_1$ is symmetric, $Q\ge c_* X E$ and
$$
       |B_1(a,b)|\le X\epsilon\, E_{\mathcal N}(a)^{1/2}E(b)^{1/2}.
$$
Uniform constants at fixed geometry suffice. Then
$$
 \mathcal R_{Q|_{\mathcal K_w}}(L_C)-\mathcal R_{Q|_{\mathcal K_0}}(L_C)
       \le \frac{C}{c_* X}
             \left(\frac1{\log(r_0/w)}+\epsilon^2 l\right).          \tag{6}
$$
In particular an order-one relative change on a shrinking spatial neighbourhood is allowed if the combined form stays coercive in curl. One may instead take the whole spatial section within the time restriction and replace $l$ by a constant in the estimate.

Let $u^0$ solve $Q_0(u^0,\cdot)=L_C$ on $\mathcal K_0$. We first show $X^2 E_{\mathcal N}(u^0)\le C l$. By the preceding harmonic extension calculation $u^0$ is the full periodic solution with the loop source and the opposite smooth row current $-J$ at zero, up to null directions. For the loop source the spatial Fourier modes of its curl in $|t|\le\delta/3$ are bounded by $C_k X^{-1}(1+\delta |p|)^{-k}$. In fact insertion of a curl in the inverse multiplier gives a symbol of order minus one, including for the temporal difference. The physical factor $h$ in the row-source inverse cancels the $1/h$ in the curl. After one or more summations by parts in temporal momentum as above the bound is $C_k X^{-1}(h/\delta)^k r(p)^{-k}$; the smallest nonzero $|p|$ is fixed from below by the period. The zero mode is absent. This bounds the pointwise curl in the indicated time range by $C/X$. For the opposite smooth current use the full-period energy estimate mode by mode. The squared temporal second norm of the curl in mode $p$ is at most $C X^{-2}|\widehat J(p)|^2 h/r(p)$ by pairing the equation with its solution and using the $K_0$ bound. Summing the square roots over $p$ bounds the temporal second norm of the spatial supremum by $C/X$ because $J$ is rapidly decreasing. The spatial tube has volume at most $C l$ uniformly in $h$, proving the claim.

For the perturbed energy, use $u^0$ merely as a competitor in the smaller space and complete the square in the larger one. This gives
$$
  \mathcal R_{Q|_{\mathcal K_w}}(L_C)-\mathcal R_{Q|_{\mathcal K_0}}(L_C)
    \le \mathcal R_{Q|_{\mathcal K_w}}
             \big(\ell_B-B_1(u^0,\cdot)\big).
$$
Use (1) for $\ell_B$ and the local energy bound for $u^0$ in the second functional. This proves (6). The same proof works if the perturbation bound is given only with $a=u^0$. In that case it is a bound on one actual response, with no requirement on the other columns of the perturbation matrix.

## What perturbation must preserve

For a modified form $Q$ let $u_0$ solve $Q(u_0,\cdot)=L_C$ on $\mathcal K_0$. Completing the square gives the exact identity
$$
  \mathcal R_{Q|_{\mathcal K_w}}(L_C)-\mathcal R_{Q|_{\mathcal K_0}}(L_C)
    =\mathcal R_{Q|_{\mathcal K_w}}\big(L_C-Q(u_0,\cdot)\big).       \tag{7}
$$
Thus the object whose regularity must be stable is the boundary current on the right. A comparison of the two bulk inverses separately loses the cancellation of the self-energies. If the right-hand functional is $\ell_B$ plus a remainder of small dual norm, (3) controls the first piece and the triangle inequality controls the other. More generally only the energy of a weighted extension as in (2) is needed, not a global bound on all mixed derivatives of a conditional expectation.

The [regular-patch Hessian estimates of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1961) give errors of order $t$ times a local sum of squared link variations in mesh coordinates. Such a sum is controlled by the constrained precision at a blocking step. It is not controlled with a mesh-independent constant by the unconstrained curl form on all wavelengths. Moreover $d_A^2 a=[F_A,a]$ for a background covariant derivative, so the covariant version of (2) has an additional curvature term. Its lattice analogue comes from varying the transports in the cube identity. The full conditional Wilson measure has not been replaced by a globally convex density. Equations (1) and (5) therefore establish a leading response estimate, with (3) a relative perturbation bound on its boundary functional. They do not by themselves establish the nonlinear conditional variance or its rate for the divided insertions.
