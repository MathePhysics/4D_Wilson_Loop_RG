# A fixed power cannot suffice even for some translated single fields

The infimum over powers and patch radii in [the fixed-patch characterisation](OPE_RG_FIXED_PATCH.md#6-an-equivalence-for-the-original-continuum-question) must be outside the approximation problem. We prove this using only positivity, the translation spectrum and P's Euclidean covariance of the ordinary fields. No ultraviolet two-point asymptotic is used.

## 1. A regular vector of a single finite label has zero energy

Work in the common periodic infinite-volume representation. Let $C$ be any finite linear combination of polynomial labels in P. Write $C^\sharp$ for its conjugate with the time reflection acting on its tensor indices and $\psi_C(t)=[C(te_0)]$ for its vector. Let $T(t)=e^{-tH}$.

**Lemma.** If for some $a>0$ and $\xi\in\operatorname{Dom}H^{1/2}$ one has $\psi_C(a)=T(a)\xi$, then $H\xi=0$.

Indeed $T(t)$ is injective for $t>0$. Applying the time translation rule on either side of $a$ gives $\psi_C(t)=T(t)\xi$ for all $t>0$. Consider the scalar separated function
$$
                        k(z)=S_*(C^\sharp(0)C(z))\; .
$$
For $z=(t,\mathbf x)$ with $t>0$, split the two positions equally across the time mirror. With the sign of spatial momentum chosen for positive translations this gives
$$
          k(t,\mathbf x)=\int e^{-tE+i\mathbf x\cdot\mathbf p}
                                            \,d\mu_\xi(E,\mathbf p)\; .
 \tag{1}
$$
Here $\mu_\xi$ is the positive joint spectral measure of $\xi$. Its first energy moment is finite. Since $|\mathbf p|\leq E$ by [I, line 1134](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1134), for every unit vector $\omega$ with $\omega_0>0$,
$$
  \lim_{r\downarrow0}\frac{k(r\omega)-\|\xi\|^2}{r}
            =-\omega_0\int E\,d\mu_\xi
                    +i\boldsymbol\omega\cdot\int\mathbf p\,d\mu_\xi\; .
 \tag{2}
$$
Dominated convergence uses $2E$ as a bound on the difference quotient. This argument has used just the positive-time half of the sphere.

For any $r>0$ the function of direction $k(r\omega)$ belongs to a fixed finite-dimensional space of real analytic functions on the sphere, independent of $r$. In fact by [P, lines 2424–2430](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2424) both labels lie in finite tensor representations of $SO(4)$. Write the value at $r R e_0$ as a finite linear combination of their matrix entries in $R$, multiplied by moments at $r e_0$. One can work on $SO(4)$ itself, pulling back functions of $\omega$ by $\omega=R e_0$. Adjoin constants and the four coordinate functions to the finite space. Its restriction to $\omega_0>0$ is injective by real analytic uniqueness on the connected group. A finite collection of evaluations there therefore determines the coefficients by a fixed linear inverse. Applying this inverse to (2) proves convergence of the difference quotient at **every** direction, in particular at $-e_0$. No analytic continuation in $r$ through a collision has been used.

On the negative axis exchange the two bosonic insertions and translate the pair. Positivity in the other order gives, for $r>0$,
$$
 k(-r e_0)=S_*(C(0)C^\sharp(r e_0))
                         =\|\psi_{C^\sharp}(r/2)\|^2\; .
$$
This is nonincreasing as a function of $r$, by the contraction semigroup. Its limit at zero is $\|\xi\|^2$ by the directional argument. Consequently its right difference quotient at zero is nonpositive. But (2) continued to $-e_0$ makes that quotient $\int E\,d\mu_\xi\geq0$. The integral must vanish. The spectral theorem gives $H\xi=0$. $\square$

The conclusion allows additional invariant vectors. There is no claim of uniqueness of the vacuum.

## 2. A concrete nonzero positive-energy component

Use the real tensor label $B=F_{01}\cdot F_{12}$ with the independent curvature components of P in its tensor convention. It is odd under reflection of coordinate zero and even under reflection of coordinate three. It is an independent nonconstant quadratic label. By the rank result of [P, lines 1788–1792](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1788) and time translation injectivity its time-reflected norm is nonzero. If $\psi_B(a)$ were supported at zero energy, then all $\psi_B(t)$ would be the same nonzero invariant vector. The cone bound would also make it invariant under spatial translations. For $z_0>0$ equation (1) for $C=B$ would give
$$
                         S_*(B(0)B(z))=-\|\psi_B(a)\|^2
 \; .
$$
Take $z$ to the positive third coordinate axis at a nonzero distance by separated continuity. Reflection in that direction instead gives $S_*(B(0)B(r e_3))\geq0$ since $B$ is even there. This contradicts strict negativity. Thus $B$ has a positive-energy component. One may use any other label with this property.

## 3. Consequences for the ordinary expansion and for the signed tests

For $t>0$ take $X=B((a+t)e_0)$. Then $[X]=T(a)\psi_B(t)$, and $\psi_B(t)$ lies in every energy domain by using a smaller positive margin. The positive-energy part survives since a heat operator is injective. Section 1 proves
$$
                 [X]\notin \mathcal V_D(a)
                              \quad\text{for every finite }D\; .
 \tag{3}
$$
Nevertheless $[X]$ belongs to $\mathcal V$ by [the geometric expansion for translations](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail). This gives a simple distinction between finite and closed spans.

The same issue occurs in the signed calculation. Take the first label to be the identity. By [the intermediate energy representation](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation) the limiting signed vector is $T(a)\xi_\varphi$, where $\xi_\varphi$ is obtained by multiplying the undamped energy bands of $B\Omega$ by $h_\varphi(E)=\int\cos(u\sqrt E)\varphi(u)\,du$. Their polynomial growth and the rapid decrease on positive energy put $\xi_\varphi$ in every energy domain. Choose a compact interval of strictly positive energy on which the spectral measure of $\psi_B(t)$ has positive mass, and take a nonnegative even smooth test of integral one supported sufficiently close to zero that $h_\varphi>1/2$ on that interval. Then $\xi_\varphi$ has a positive-energy component. The same proof gives (3) for this signed vector. It belongs to $\mathcal V$ since every approximating sum with the identity first is a finite linear combination of translated single-field vectors.

The obstruction also applies to a pair of nonconstant labels. Take $A=1+F_{13}\cdot F_{12}$ and the same $B$. Reflect the third spatial coordinate. This acts unitarily in the time-reflection space and preserves every ordinary filtration by P's tensor convention. Since the added part of $A$ is odd and $B$ is even, projecting the pair onto its even part gives exactly the example with first label one. This holds at a fixed gap and for the signed sum. Membership of either full vector in a finite ordinary filtration would force such membership for its even part, contradicting (3). This argument establishes failure of finite membership for the pair without deciding its closed-span membership.

For any fixed patch radius and fixed power, [the patch estimate (2)](OPE_RG_FIXED_PATCH.md#1-the-assertion) bounds the distance of all the corresponding microscopic or retained trials to a **single finite** $\mathcal V_D$ by a quantity tending to zero in the ordered limits. A finite-dimensional subspace is closed. Thus the limiting error of such trials on the translated vector is at least its strictly positive distance in (3). The same conclusion applies to the retained alternatives in [equation (1) of the conditional test](OPE_RG_CONDITIONAL_WITNESS.md#1-an-estimate-involving-only-one-marked-half), using norm recovery and the finite Gram limit. One must allow the power or the radius to change with the tolerance even for a problem where the full expansion is already exact.

This result rules out a proof strategy imposing one common polynomial cost and one fixed patch for arbitrarily accurate approximation of every signed input. It supplies no lower bound on the distance to the **closed** span for an interacting pair.
