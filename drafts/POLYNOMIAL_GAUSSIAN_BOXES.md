# A uniform Gaussian estimate for two separated boxes

The graph lemma of [F, Section 5](YM4_Factoriality/YM4_Factoriality.tex#L448) gives a Gaussian reference for the based cycles of a growing graph. We need a compactness result for **arbitrary bounded functions** of those cycles. The number of variables in the function need not be bounded. The relevant operator is the covariance between two separated regions, measured in the covariance norms of the individual regions.

## 1. Current spaces

Let $D_+,D_-$ be disjoint closed rectangular boxes in $\mathbb R^4$ with positive distance. Take lattice spacing $1/R$ in these coordinates, $R\to\infty$. For each box use the real space $E_R^\pm$ of closed link currents supported on a subgraph inside it. Equip this space with
$$
              (u,v)_R=\sum_{x,y,\mu,\nu} u_\mu(x)
                          G_{\mu\nu}(x-y)v_\nu(y).
$$
Here $x,y$ are integer lattice coordinates. The inverse $G$ and the classical quadratic form $Q$ are those of [F, lines 438–446](YM4_Factoriality/YM4_Factoriality.tex#L438). Include independent colours by the ordinary tensor product with $\mathfrak g$. The symbol of $Q$ on transverse directions has coefficient $c_Q>0$ at order two. Use the same metric in all comparisons. For a varying classical reference work along a subsequence with $c_Q$ convergent, writing $c_Q$ also for the limit. We use uniform ellipticity and the derivative bounds from the exponential rows. At the common limiting classical reference of P the continuum current covariance is its sampled Newton covariance.

For a smooth compactly supported one-form $\phi$ put
$$
       J_Ru(\phi)=R^{-1}\sum_{x,\mu}u_\mu(x)\phi_\mu(x/R).
$$
The continuum spaces $E^\pm$ are the divergence-free distributions supported in the indicated boxes with finite norm
$$
   \|u\|^2=\int_{\mathbb R^4}\frac{|\widehat u(k)|^2}{c_Q|k|^2}
                                      \frac{d^4 k}{(2\pi)^4}.
$$
Equivalently, on divergence-free distributions the dual seminorm of the tests is $\sqrt{c_Q}\|d\phi\|_2$, using the sum over the six unoriented coordinate pairs. All tests below can be cut off on a fixed neighbourhood of a box.

**Weak compactness.** Any unit sequence has a subsequence for which $J_Ru_R$ converges on smooth tests to an element of the corresponding continuum unit ball. The analogous statement holds for tensors of each fixed order, with Hilbert tensor norms, including joint subsequences for countably many orders.

Indeed the dual squared norm of a test restricted to the graph is at most
$$
 \langle R^{-1}\phi(\cdot/R),Q\,R^{-1}\phi(\cdot/R)\rangle
                 \longrightarrow c_Q\|d\phi\|_2^2 .                \tag{1}
$$
Use $QG=1$ on closed currents and Cauchy–Schwarz in the energy form. The convergence follows by the symbol expansion and rapid decay of the Fourier transform, or Taylor expansion with the exponential row bound. In particular these restricted norms are bounded by $C\|\phi\|_{C^1}$ on fixed compact supports. Discrete closure annihilates discrete gradients. A sampled smooth gradient differs from the rescaled lattice difference by $O(1/R)$ in this test bound, so the limit is closed. Support follows by testing away from the box. Use a countable smooth dense family and the dual norm bound. The continuum energy dual is precisely the indicated space by transverse Fourier projection. For tensors, the map from the lattice energy test quotient to the dual of the graph has norm at most one. Apply its Hilbert tensor power to a finite sum of decomposable tests, using polarisation of (1) before taking limits. This gives the Hilbert norm estimate for the limit tensor. The support and closure restrictions apply in each leg. In particular this argument does not introduce a factor depending on the number of lattice sites.

## 2. Compactness of the cross pairing and a strict contraction

Write $C_R$ for the cross pairing represented as an operator between the two separate current spaces. For weakly convergent bounded sequences in these spaces,
$$
       (u_R,v_R)_R\longrightarrow
       \int \frac{\overline{\widehat u(k)}\cdot\widehat v(k)}
                        {c_Q |k|^2}\frac{d^4k}{(2\pi)^4}.           \tag{2}
$$
There is also convergence for the tensor powers of the cross pairing on weakly convergent tensors of each fixed order.

Here are details about taking this limit in the appropriate operator norm. Away from the diagonal, the rescaled kernel $R^2G(x-y)$ with arguments $x/R,y/R$ converges with any fixed number of rescaled finite differences to the corresponding continuum derivatives. The low-frequency leading symbol is
$$
       \frac{P_T(k)}{c_Q|k|^2}+\frac{P_L(k)}{|k|^2}
$$
for the transverse and longitudinal projections. The longitudinal term does not affect the result on closed distributions. To check the convergence, split the Fourier integral after rescaling at a fixed frequency $A$. Below $A$ use dominated convergence with $C/|k|^2$ times the difference multipliers. On an annulus $|k|\asymp s\ge A$ the contribution to a derivative of order $m$ is bounded by $C_{m,N}s^{2+m}(1+s\,\mathrm{dist}(D_+,D_-))^{-N}$. This follows by integrating by parts $N$ times in a separating coordinate of the difference, using smooth dyadic cutoffs and the differentiated inverse symbol. The part at lattice frequency is estimated on the periodic frequency torus. The derivative bounds of any fixed order used here follow from the exponential rows, ellipticity and differentiation of the inverse, just as for the bounds through order six in F. Summation proves the assertion on slightly enlarged separated boxes.

Multiply by smooth cutoffs equal to one on the boxes and periodise on a fixed larger cube. Expand this sampled kernel in the two separate discrete Fourier variables. One may first rescale the larger cube to an integer number of periods of the grid by using a fixed integer side and the native values $R$. Uniform bounds on fixed differences give coefficients bounded by $C_N(1+|m|+|n|)^{-N}$ in the reduced frequency ranges, by summation by parts. The norm of testing one current with a cut-off mode is at most $C(1+|m|)$ by (1). Thus the cross pairing is uniformly approximable in operator norm by the finite sums of products of fixed smooth tests, by taking $N>11$. The coefficients of each retained mode converge. This proves (2), and taking tensor powers of the same finite-rank approximations proves the tensor assertion. A smooth modification of the kernel away from the two boxes has no effect.

It follows that for some $q<1$ depending on the fixed boxes,
$$
                         \|C_R\|\le q                               \tag{3}
$$
for all large $R$. Otherwise take unit vectors on each side with pairing tending to one, changing a sign if necessary. Their limits have norm at most one and pairing one. They must be the same nonzero vector of the ambient continuum Hilbert space. Their disjoint supports rule this out. This is a fixed-ratio separation argument. There is no assertion that $q$ stays below a common constant less than one as the boxes approach contact.

## 3. Arbitrary functions of the two graphs

Use the isonormal Gaussian indexed by the closed currents with the inner product above. A bounded measurable function $f_R$, $|f_R|\le1$, of the cycles in $D_+$ has an expansion into homogeneous Wick chaoses with coefficient tensors $u_{m,R}$. Use the convention in which the Wick tensor of order $m$ has squared norm $m!$ times its coefficient norm squared. Then
$$
                  \sum_{m\ge0}m!\|u_{m,R}\|^2\le1.
$$
One can obtain this expansion in finite dimensions by taking products of the orthogonal Hermite polynomials of whitened coordinates. Completeness follows from exponential integrability of linear Gaussians and uniqueness of Fourier transforms. Extract all tensor limits by Section 1. Fatou gives the same bound on the sequence of limiting tensors. When $f_R$ is invariant under simultaneous adjoint rotations, so are all these tensors by uniqueness. Reality passes to the limit as well.

For another such sequence on the opposite box, with coefficients $v_{m,R}$, Wick's rule gives
$$
 \mathbb E(\overline{f_R}g_R)
       =\sum_{m\ge0}m!\,\langle u_{m,R}, C_R^{\otimes m}v_{m,R}\rangle .
                                                                    \tag{4}
$$
The entire tail after order $d$ costs at most $q^{d+1}$ by Cauchy–Schwarz and (3). Thus (4) converges to the continuum cross pairing on the limiting tensors. This statement includes discontinuous decision tables with a growing alphabet. When the other side is a polynomial of fixed degree with bounded second moment, only the corresponding finitely many orders of $f_R$ enter.

## 4. The reflection vector

Take the two boxes to be reflected images strictly on opposite sides of time zero. Use reflected graph data, with covariant reflection of links. For an upper conserved current $u$ its one-particle image is the transverse spatial part of
$$
       c_Q^{-1/2}\int e^{-|\mathbf k|t+i\mathbf k\cdot\mathbf x}
                                  u_{\rm sp}(dt,d\mathbf x)
$$
in measure $d^3\mathbf k/((2\pi)^3\,2|\mathbf k|)$. This formula first applies to smooth currents. The Fourier integral in the normal momentum gives the exponential, and conservation cancels the temporal and longitudinal terms with the time-reflection sign. Smoothing a compactly supported distribution by convolution keeps a strictly positive margin and converges in the energy norm. Thus the formula extends by continuity, with operator norm at most one by Cauchy–Schwarz against the reflected current. Denote the resulting map by $J_+$.

Consequently for the reflection of $f_R$ the limit of its reflected square in (4) is
$$
               \|v\|^2,\qquad
     v=\bigoplus_{m\ge0}J_+^{\otimes m}u_m,\qquad \|v\|\le1 .       \tag{5}
$$
The map is applied to the coefficients in the Wick convention just specified. This is an invariant Maxwell Fock vector for invariant data. For a real function its components have the usual reality under $\mathbf k\mapsto-\mathbf k$ and complex conjugation. Pairings with opposite smooth magnetic currents and their Wick products converge to the corresponding scalar products with $v$. The same proof covers currents averaged by smooth spatial weights at one time. Their finite energy follows by integrating the normal momentum first, leaving the measure just displayed. The lattice approximation follows by the smooth-current calculation in [F, lines 1915–1925](YM4_Factoriality/YM4_Factoriality.tex#L1915).

The limit vector may depend on the extracted subsequence. The compactness in (2) is essential. Weak convergence of two sequences alone would not justify a limit of their pairings without the positive gap.
