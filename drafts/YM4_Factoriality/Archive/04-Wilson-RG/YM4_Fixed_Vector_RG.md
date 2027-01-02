# A fixed projected Wilson vacuum through the RG integrations

Fix an ergodic state $\xi_*$ and one projection $p\in Z(M_R)$. Write $c=\omega(p)$ and $z=(p-c)\Omega$. The construction below also works for any fixed centred vector $z$. In particular the variation estimate proved here cannot, on its own, distinguish centrality.

I use the local averaging and reconstruction statements of [INFINITE_VOLUME.tex](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex). The conditional expectations below are taken under actual positive probability laws. No finite-lattice projection is assigned to $p$.

## Positive preparation of the ergodic state

There is a convenient version of the distant selectors in the [ergodic reconstruction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633) for which one can use ordinary conditional expectation. On a periodic Wilson lattice let $J_n$ be the unmodified time-reflection map, including the two boundary faces as in [the half integral](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352). Its square norm is computed in boundary Haar measure. Here $n$ comprises the microscopic and selection indices.

For fixed $m$ take a real finite list combination $G_m$ for which $|D_{G_m}|^4\,d\rho$ is a probability, as in the manuscript. Choose a sufficiently large cell of side $B$ for the [local averaging lemma](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539). With $k$ a fixed restart depth for this selector, form in the positive half
$$
 Z_n=\frac1N\sum_{j=1}^N \tau_{2B l j} H_{k,K}(G_m),
 \qquad g_n=\delta+Z_n^2,\qquad\delta>0 .
$$
Translate the whole pattern first to put the initial list strictly inside its cell. Use real readings. The ordered limits are cutoff, period, separation $l$, number of copies $N$, selector depth $k$, $\delta\downarrow0$ and concentration $m$. At fixed earlier parameters in the construction of the selectors, $\|g_n\|_\infty$ is bounded independently of cutoff and period.

For fixed positive-time lists $F_1,F_2$, the scalar product of $J_n(g_n I_K(F_i))$ is a reflected expectation with $g_n$ and its time reflection. Here $I_K$ includes the actual scalar factors of the [divided words](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L857). Expand both squares. Repeated indices on either side cost $O_{k,m,B,F_1,F_2}(1/N)$ by boundedness at fixed $k$ and the mixed chessboard inequality. For distinct cells replace the readings by $I_K(G_m)$, at total cost $O_{m,B,F_1,F_2}(\eta^k)$ after the first two limits. The two lists near the reflection plane may be treated as one disjoint list in a single cell centred there. Choose $B$ sufficiently large for it as well. The even offsets keep the same reflected-cell orientation for each translated copy. At infinite separation the intervening heat factors converge to the vacuum-space projection and the result, after removing the replacement error, is
$$
 \int_\Xi \mathcal W_\xi(\Theta F_1\cup F_2)
             (\delta+|D_{G_m}(\xi)|^2)^2\,d\rho(\xi).
$$
This is the [moment argument for the distant averages](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1605), using that $D_{G_m}$ is real. The two remaining limits give the Gram matrix of $\xi_*$. One may increase $B$ with $m$ to accommodate any given countable dense list family by taking the first $m$ requirements at step $m$. The errors depending on $B,m$ are removed before $m$ increases. The same argument with both lists empty gives $\|J_n(g_n)\|^2\to1$.

Let $\mu_n$ be the original periodic Wilson law, $\Sigma$ its two time faces, and define
$$
 d\nu_n=\frac{g_n\Theta g_n}{\|J_n(g_n)\|^2}d\mu_n,\qquad
 \psi_n=\frac{J_n(g_n)}{\|J_n(g_n)\|}.
$$
The law of $\Sigma$ is $\psi_n^2\,d\Sigma$ and $\psi_n>0$ by the positive half integral. Conditional on the faces, the two open halves are independent with the indicated weights. The limiting isometry sends $[F]$ to the class of $J_n(g_n I_K(F))/\|J_n(g_n)\|$. For a representative $z_n$ of the image of the **same** $z$, set $h_n=\overline{z_n}/\psi_n$ on the boundary. Gauge averaging the representative is allowed since the range of the isometry is gauge invariant. Subtract its mean if necessary, which changes its class by zero. Directly by half integration,
$$
 \lim_n \mathbb E_{\nu_n}|h_n|^2=\|z\|^2=c(1-c),\qquad
 \lim_n \mathbb E_{\nu_n}[h_n I_K(F)]=\langle z,[F]\rangle .             \tag{1}
$$
All limits of representatives may be taken along the same ordered ultrafilter. The second equality uses the half integral, without requiring a bounded ordinary second moment of $I_K(F)$. The sign or phase of $h_n$ is unrestricted.

## The marked observable in one common blocking history

Take a list $F$ in the middle of a positive-time cell of side $b$ with lower time face at zero. Take $b$ large enough for its own averaging lemma. This cell and its stop stay fixed throughout the selection above. Independently complete the microscopic links strictly in the cell by Haar links on the comparison cube of side $2b$. Generate one chain on that cube by the straight normalized RG transitions, with all choices and noises sampled according to their kernels. Denote the successive fields by $V_{n,N_n},\ldots,V_{n,0}$ in the order of integration, so larger indices are finer meshes. The history parameters are those of the comparison cube. For depth $i$ let
$$
 B_{i,n}(V_{n,i})=s_{i,K}W_i(V_{n,i}),\qquad
 s_{i,K}=s_{N_n,K}d_{N_n,K}/d_{i,K}.
$$
These are the actual [restart factors](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546). Conditional on the original microscopic field the mean is $H_{i,K}(F)$, simultaneously for every $i$.

One needs the following uniformity with respect to the selectors:
$$
 \limsup_n\left|\mathbb E[h_n B_{i,n}]
                    -\langle z,[F]\rangle\right|
                   \leq C_b\|z\|\eta^i .                           \tag{2}
$$
Here and below $\mathbb E$ includes the added random variables. To prove (2), put $D=I_K(F)-H_{i,K}(F)$. The error pairs $z_n$ with $J_n(g_nD)/\|J_n(g_n)\|$. Use trace Hölder for the first interval of length $b$ and the remaining interval of length $w=S/2-b$ on a torus of period $S$. The exponents $S/b,S/w$ give the Hilbert–Schmidt norm of the product. The first factor, normalised by the partition function to the power $-b/S$, is at most $C_b Q_K(D)$ by [transverse reflection and shortening](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154). The bound applies to a cell function, using its full reflected array. The averaging lemma bounds it by $C_b\eta^i$.

For the second factor keep the plane $S/2$ fixed and vary the empty **near** end. For fixed $l$ take $D=Bl$, smaller than the distance to the first selector and larger than $b$. If $\Gamma_u$ denotes the kernel on $[S/2-u,S/2]$, $\log(Z^{-u/S}\|\Gamma_u\|_{S/u})$ is convex between $S/2-D$ and $S/2$. Indeed varying the length multiplies by a positive transfer power, whose imaginary powers are contractions, and the reciprocal exponent is affine. At $S/2-D$ put all selectors in the first interval of length $S/(2L)$, possible for large $S$ at fixed $N,l$. Trace Hölder with the remaining empty interval and the even power $2L$ bound this endpoint by $\|g_n\|_\infty$. For fixed $k,m,\delta,B$ the bound is independent of $l$ and $N$. Its interpolation weight is $b/D\to0$ as $l\to\infty$. At $S/2$ the factor is precisely $\|J_n(g_n)\|$. Thus the denominator cancels in the ordered limits and no growing supremum norm of a concentrating selector occurs in (2).

## Conditional expectations of the fixed vector

Define $m_{n,i}(V_{n,i})=\mathbb E[h_n\mid V_{n,i}]$. By the direction of the normalized transition,
$$
 \mathbb E[h_n\mid V_{n,0},\ldots,V_{n,i}]=m_{n,i}(V_{n,i}).
$$
No invertibility of a blocking step is required. At fixed $i$ the output space is a fixed compact product of groups. The last noise has density
$$
 k_{n,i}(y\mid Y)=Z_{n,i}^{-1}\exp\left(-\frac{x_{n,i}}{2s_*}
                                  \sum_e\|y_e-Y_e\|^2\right)
$$
given its centres $Y$, including the random choices before the noise. See [the normalised noise kernel](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966). The time $s_*>0$ is the fixed parameter of this step. The strength is at most $C_f+C(i+1)$ by [the increment estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1557). Consequently for fixed $i$ the marginal density $\rho_{n,i}$ is bounded below by a positive constant and both $\rho_{n,i}$ and $\rho_{n,i}m_{n,i}$ have bounded derivatives of each fixed order. Differentiate the output noise only and use (1). The constants here can depend on $i$.

Take the common limits of finite-dimensional laws, these smooth functions and the bounded factors at each fixed $i$. Write $V_i,\rho_i,m_i,B_i$ for the limiting quantities. No convergence of the masks as functions of their input is needed. The martingale identities pass against continuous functions of the finite history and then all bounded measurable ones. This also makes the functions independent in $L^2$ of the choice of representative of $z$. We obtain
$$
 \sum_{i\geq0}\mathbb E|m_{i+1}(V_{i+1})-m_i(V_i)|^2
       \leq c(1-c).                                                \tag{3}
$$
For every fixed $i$ and every $j\geq i$ one has
$$
 \mathbb E[m_j(V_j) B_i(V_i)]=\mathbb E[m_i(V_i) B_i(V_i)] .         \tag{4}
$$
If $z\ne0$ there is a list with $\langle z,[F]\rangle\ne0$ by the definition of the reflection space. It may be placed in the middle of a sufficiently large cell. The matrix element after a positive time translation is analytic and cannot vanish on an interval unless it vanishes at zero. The same argument allows two placements with different real or imaginary parts since the large-time limit is zero. One can use a finite linear combination with a scalar phase in (2). Hence for some fixed $i$ the right side of (4) has nonzero modulus at least $|\langle z,[F]\rangle|/2$. Its value persists unchanged at **every** finer depth, with the same underlying vector. This conclusion does not follow from exhibiting separate nontrivial elements at each depth.

## Integration by parts at every depth

There is a second estimate that depends on the particular conditional kernel. Use the product of the bi-invariant trace metrics on the output groups. For a smooth complex vector field $v$ at level $i$ write
$$
  \mathcal E_i(v)=\int(\|\nabla v\|_{\rm HS}^2+(1+i)\|v\|^2)\rho_i\,dy .
$$
For gauge-covariant fields, and in fact for all fields,
$$
 \boxed{\displaystyle
 \sum_{i\ge0}\ \sup_{\mathcal E_i(v)>0}
   \frac{\left|\int \langle v,\nabla m_i\rangle\rho_i\,dy\right|^2}
        {\mathcal E_i(v)}
 \ \le C_f' c(1-c).}                                               \tag{5}
$$
The constant is independent of the number of output links. The derivative acts on a smooth scalar function of retained links, never on a representative of $p$.

To prove it, work before the limits and temporarily suppress $n$. Condition on the finer field $V_{i+1}$ and on the random choices fixing the drift centres $Y$. Write $k(y\mid Y)=\mathrm{const.}\,\exp(-U_Y(y))$ for the last link noise. Differentiating the numerator and denominator of the conditional expectation gives, in real components,
$$
 \nabla m_i(y)=
 \mathbb E[(m_{i+1}(V_{i+1})-m_i(y))\nabla_y\log k(y\mid Y)\mid V_i=y].
$$
This uses independence of all new choices from the original boundary data given the finer field. In the pairing with $v$ one may add $\operatorname{div}\bar v$ to $\bar v\cdot\nabla\log k$ since the increment has zero conditional mean given $V_i$. The resulting right hand side is
$$
 \mathbb E[(m_{i+1}-m_i)(\operatorname{div}\bar v-
                       \bar v\cdot\nabla U_Y)(V_i)] .              \tag{6}
$$
Use full Haar integration by parts conditionally on $Y$. For a real vector field, two integrations by parts, commuting one pair of covariant derivatives, give
$$
 \int|\operatorname{div}v-v\cdot\nabla U_Y|^2 k\,dy
 =
 \int\left[\operatorname{tr}((\nabla v)^2)
       +(\operatorname{Ric}+\nabla^2 U_Y)(v,v)\right]k\,dy .
$$
Indeed pair $-v$ with the gradient of the weighted divergence, commute the derivatives in $\nabla_i\nabla_jv^j$, and integrate $\nabla_j\nabla_i v^j$ in the $j$ index. The term where the derivative hits $k$ cancels the term containing $\nabla_i v^j\,\nabla_j U_Y$. Apply this separately to real and imaginary parts. The trace term is bounded by the squared Hilbert–Schmidt norm. The Ricci endomorphism on a product has the same upper bound as on one factor. The noise potential is a sum of individual squared chords, so its Hessian is block diagonal with upper bound $C x_{n,i}/s_*$. No derivative of a gauge choice, drift or mask occurs. Thus the conditional square integral is at most the corresponding energy times a fixed constant. Cauchy–Schwarz in (6), the fixed-level smooth limits and (3) give (5).

For example, simultaneous variations with $\int\|v_i\|^2\rho_i\le1$ and $\int\|\nabla v_i\|_{\rm HS}^2\rho_i\le C(1+i)$ have a squared response summable with weights $1/(1+i)$. In particular such a response cannot stay bounded below on every fine grid.

## Centrality on the same retained fields

For arbitrary $w$ in the vacuum sector use the same construction without subtracting its mean, writing $m_i[w]$. At fixed $i$ it gives $m_i[w](v)=\langle w,u_i(v)\rangle$ for a vector $u_i(v)$ in the vacuum sector. Indeed the output noise bounds at that fixed depth bound evaluation and each derivative by $C_{i,l}\|w\|$. The bounds at the next derivative give norm differentiability of the Riesz vectors by Taylor's formula. All the representatives live in the same reflection isometry. In particular, $m_i[\Omega]=1$.

For any finite sum $C=\sum A_k B_k$ with $A_k\in M_R$, $B_k\in M_R'$, both memberships of $p$ give, at every retained configuration,
$$
 m_i[(p-c)C\Omega](v)=m_i[Cz](v)=\langle z,C^*u_i(v)\rangle .       \tag{7}
$$
The first passage uses commutation through both sets of factors. The same equation holds after any retained link derivative. For a finite family $C_l$ of such sums with $\sum_l C_l^*C_l\le 1$, the bounds (3) and (5) for the left side of (7) can be summed over $l$ with unchanged right hand sides. This follows from $\sum_l\|C_l z\|^2\le\|z\|^2$. This use of centrality does not identify a derivative of the output density with an operator in either input algebra.

In particular let $b_i$ be the vector specified by $\langle w,b_i\rangle=\mathbb E[m_i[w]B_i]$. For any fixed $C$ as above, (4) and (7) give
$$
 \mathbb E[m_j[(p-c)C\Omega]B_i(V_i)]=\langle z,C^* b_i\rangle
                         \qquad (j\ge i).
$$
The equation is exact with a **fixed** observable of the retained field on its left. Its expectation against each subsequent martingale difference is zero, even if the right side is nonzero. Thus summing bounds for the changes cannot by itself eliminate the inherited scalar.

## The term that the estimate leaves intact

For a fixed bounded reading $B_i$ at one physical mesh, the noise identity does not replicate its covariance as a new difference at each finer mesh. In fact
$$
 \mathbb E[(m_{j+1}-m_j)B_i(V_i)]=0\qquad(j\ge i)
$$
by the exact martingale property. Even on its own level the pairing in a Haar integration by parts contains a second term. For a nontrivial irreducible character on a simple closed path and a link $e$ traversed once, the link Laplacian obeys $-\Delta_e B_i=C_\pi B_i$ with $C_\pi>0$ for the chosen metric. Hence
$$
 C_\pi\mathbb E[m_i B_i]
 =\int \nabla_e m_i\cdot\nabla_e B_i\,\rho_i\,dy
 +\int m_i\,\nabla_e\log\rho_i\cdot\nabla_e B_i\,\rho_i\,dy .       \tag{8}
$$
Here the products are bilinear. The second term contains the derivative of the marginal law of the retained field. It is present even though the last noise kernel is normalised. In addition the divided observable at a finer restart has its own potentially growing factor $s_{j,K}$. Equation (5) does not bound (8) by a quantity that vanishes with $j$.

The construction keeps one vector through the hierarchy and excludes a contribution visible only in the last microscopic noise. The same estimates hold for noncentral vectors. Centrality of the original operator constrains orderings of the reconstructed Wilson insertions. It has not been shown to cancel the marginal term in (8), or to identify it with the derivative of the conditional mean. Thus these identities leave the fixed-radius question open.

## Evaluating the marginal term with a common boundary

Here is a way to compute the contribution of the density derivative with an error bound uniform over **all** boundary vectors of norm at most one. This uses the Wilson noise itself. The joint law in this section is different from the single-output marginal in (8). It has the same scalar Wilson response at every cutoff.

Let $\Sigma$ be the two time faces under $\nu_n$. Given $\Sigma$, draw $N$ independent positive halves from their conditional Wilson law including $g_n$. In each half use an independent completion and independent normalised blocking kernels as above. Do not resample the boundary vector $h_n$. For a fixed level $i$ let $Y_1,\ldots,Y_N$ be the resulting outputs, let $\rho^{[N]}_{n,i}$ be their unconditional joint density, and set
$$
 G=\frac1N\sum_{\alpha=1}^N B_{i,n}(Y_\alpha),\qquad
 b_{n,i}(\Sigma)=\mathbb E[B_{i,n}(Y_1)\mid\Sigma].
$$
The last function is $J_n(g_n H_{i,K})/J_n(g_n)$, by the Wilson half integral. Thus for every $N$,
$$
 \mathbb E[h_nG]=\mathbb E[h_n b_{n,i}],\qquad
 \|G-b_{n,i}\|_2^2\leq |s_{i,K}|^2/N .                              \tag{9}
$$
This is the conditional variance formula, since $|W_i|\leq1$. Independence across replicas holds only conditional on the faces.

Choose a link $e$ traversed once in a nontrivial irreducible representation. For a fixed disjoint list such a link is available on the interior of a straight segment at sufficiently fine restart meshes. Indeed that part of the rounded path is monotone, and the other sides and other loops are a fixed positive distance from an interior subsegment. Use the sum $\mathcal L=\sum_{\alpha=1}^N\Delta_{e,\alpha}$ of the link Laplacians and write $\nabla_*$ for the gradient in these $N$ links. Then $-\mathcal L G=C_\pi G$. Put
$$
 D=\frac{1}{C_\pi}\nabla_*\log\rho^{[N]}_{n,i}\cdot\nabla_*G .
$$
For a constant independent of the number of copies and of the cutoff,
$$
 \boxed{\displaystyle
   \|D-b_{n,i}\|_2\leq C_{\pi,f}\sqrt{1+i}\,|s_{i,K}|/\sqrt N .}       \tag{10}
$$
This is a statement about an unmarked density derivative paired with a divided Wilson insertion. No estimate of a derivative of $p$ enters.

To prove it, condition on all the drift centres just before the last noises. Denote the resulting product kernel by $k$. Because the conditional density given the centres is normalised, differentiation under the integral on the compact groups gives
$$
 \mathcal L G+\nabla_*\log\rho^{[N]}_{n,i}\cdot\nabla_*G
 =\mathbb E\!\left[
       \mathcal L G+\nabla_*\log k\cdot\nabla_*G
              \,\middle|\,Y_1,\dots,Y_N\right].
$$
On the right the quantity being conditioned is an average of $N$ independent terms given the centres. Each has conditional mean zero by Haar integration on its chosen link. Its conditional second moment is at most $C_{\pi,f}(1+i)|s_{i,K}|^2$. For example, the first and second link derivatives of the character cost constants depending only on the representation, since the remaining factors are unitary. For the noise, Haar integration gives
$$
 \int|\nabla_e\log k|^2 k=\int\Delta_e U\,k\leq C_f(1+i)
$$
with $k$ proportional to $e^{-U}$. This is the single-link chord Hessian bound; it is independent of the other links. Conditional Jensen therefore gives $\|C_\pi(D-G)\|_2^2\le C_{\pi,f}(1+i)|s_{i,K}|^2/N$. Combine with (9).

Writing $m^{[N]}=\mathbb E[h_n\mid Y_1,\dots,Y_N]$ in the replicated version of (8), one obtains
$$
 \begin{aligned}
 \frac1{C_\pi}\int \nabla_*m^{[N]}\cdot\nabla_*G\,\rho^{[N]}_{n,i}
       &=\mathbb E[h_n(G-D)],\\
 \frac1{C_\pi}\int m^{[N]}\nabla_*\log\rho^{[N]}_{n,i}
                         \cdot\nabla_*G\,\rho^{[N]}_{n,i}
       &=\mathbb E[h_n D].
 \end{aligned}                                                     \tag{11}
$$
Product Haar integration is understood. Take a bound $S_i$ on $|s_{i,K}|$ from the physical scalar history at each fixed $i$ and use any finite $N_i$ with $\sqrt{1+i}\,S_i/\sqrt{N_i}\to0$. No polynomial growth of $N_i$ is claimed. First take the ordered limits in (1) at fixed $i,N_i$, including the common boundary choice, then let $i$ increase. The first line of (11) tends to zero. By (1), (2) and (10), the second line tends to $\langle z,[F]\rangle$. The argument does not pass a replica limit through the marked expansion. At each level the division is performed on a single marked copy and (9) is exact.

In particular one would be wrong to equate the smallness of the first line with smallness of the physical response. In this representation the density derivative carries the **entire** response. Replacing the joint density by the product of the one-copy densities would change that term.

### The fixed vector is recoverable on the enlarged history

Take a countable total family of positive-time lists in cells admitting (2). Totality holds because for each fixed list one can translate it into the middle of a sufficiently large cell on an interval of positive times. Orthogonality throughout that interval implies orthogonality at zero by spectral analyticity. Rational grid times in the interval suffice. Include a countable dense set of original lists and use continuity in the placements. For each list take the copies at all depths as above, sharing the same $\Sigma$. Independent completions and kernels may be used for different cells. Finite collections are defined on the finite lattices before taking the ordered limits.

For any fixed vector $w$ the uncentred representative $h_n[w]=\overline{w_n}/\psi_n$ lies in the Hilbert ultraproduct of these probability spaces. The conjugate of $b_{n,i}$ converges, in the successive limit of (2) and then $i\to\infty$, to the representative of $[F]$. Here the norm estimate is the bound for $J_n(g_nD)$ in the proof of (2), independent of the pairing vector. By (10) the conjugates of the density readings $D$ give the same limit. Thus the closed span of finite-history functions contains the representatives of the entire reflection space. More precisely at any fixed $i,N_i$ the functions $D$ have smooth limits along the extraction by the fixed-level derivative and lower bounds for the product kernel with finitely many links and copies.

One can exhaust this family by increasing finite collections of retained variables. The limiting conditional expectations of $h_n[w]$ on these collections converge in second norm to its representative. Equivalently this follows by taking the increasing supremum of the squared norms of its projections onto finite-history functions. The totality assertion just proved gives the full norm. This is recovery as a scalar amplitude. It provides neither projection-valued conditional expectations nor a multiplication representation of the Wilson algebra.

This computes the effect of the marginal term under replication. Nothing in the conditional variance calculation forces $\langle z,[F]\rangle$ to vanish for a central $p$. An argument using the simultaneous ordering identities for such a $p$ is still missing.

## What cancels between the two projected states

Use the common replicated probability construction. For this section use the **linear** representative $Lw=\overline{h[w]}$ so that $L\Omega=1$. Denote conditional expectation onto the first $j$ observations by $E_j$ and take $E_0$ to be expectation onto constants. One can exhaust by groups of fresh independent histories, each run to just the depth needed for its reading. By the recovery above $E_j Lw\to Lw$ in second norm. Set
$$
 d_j w=(E_j-E_{j-1})Lw,\qquad
 R_j=L^*E_jL,\qquad q=1-p .
$$
In particular $R_j\Omega=\Omega$. Put
$$
 \varepsilon_j^2=\sum_{k>j}\|d_k p\Omega\|^2 .
$$
The exact identity for the two projected vacuum amplitudes is
$$
 \langle p\Omega,R_j q\Omega\rangle
 =c(1-c)-\sum_{k=1}^j\|d_k p\Omega\|^2
 =\varepsilon_j^2.                                               \tag{12}
$$
In deriving this identity use $d_k q\Omega=-d_k p\Omega$ for $k\ge1$. For each finite collection of observations there is a number $\gamma_j>0$ such that $\varepsilon_j^2\ge\gamma_j c(1-c)$. Indeed the joint law of the observations conditional on the microscopic faces has density bounded below by $\gamma_j$ relative to product probability Haar measure, by the independent final noises at fixed retained depths. For any function $f$ of those observations, the squared error in predicting the boundary representative of $p\Omega$ by $f$ is at least $\gamma_j$ times the error under independent Haar data. That error is at least the variance of the representative. Pass to the ordered limits and minimise over $f$. There is no lower bound uniform in the size of the collection.

For every bounded $X$ in $M_R\vee M_R'$ centrality gives $pXq=qXp=0$, using both commutations on products of the two algebras. Thus the two projected matrix elements obey
$$
 \begin{aligned}
 \langle p\Omega,R_j Xq\Omega\rangle
    &=-\sum_{k>j}\langle d_k p\Omega,d_k(Xq\Omega)\rangle,\\
 \langle q\Omega,R_j Xp\Omega\rangle
    &= \sum_{k>j}\langle d_k p\Omega,d_k(Xp\Omega)\rangle .
 \end{aligned}                                                    \tag{13}
$$
Their absolute values are at most $\varepsilon_j\|Xq\Omega\|$ and $\varepsilon_j\|Xp\Omega\|$, respectively. The bound tends to zero uniformly on the operator unit ball and uses no spatial approximation of $p$. Subtracting the first equality from the second gives
$$
 \omega(pX)-\langle p\Omega,R_j X\Omega\rangle
        =\sum_{k>j}\langle d_k p\Omega,d_k(X\Omega)\rangle .
$$
For a smooth self-adjoint interior observable, (98) and the case $j=0$ now give
$$
 \int_0^\infty
   \operatorname{Im}\langle T(s)p\Omega,i[H,X]T(s)q\Omega\rangle\,ds
      =\sum_{k\ge1}\operatorname{Re}\langle d_k p\Omega,d_k(X\Omega)\rangle .
                                                                    \tag{14}
$$
The sum is absolutely bounded by $\sqrt{c(1-c)}\|(X-\omega(X))\Omega\|$. In (13) the mixed terms vanish in the limit because of the commutation identities. In (14) the full sum starts at the trivial observation, so vanishing of the tails says nothing about its value. At $X=p$ the covariance version of the sum is exactly $c(1-c)$, and there is no need to differentiate $p$.

The $R_j$ are observation operators on the reflection Hilbert space. No step identifies them with physical heat evolution, or shows that they commute with $p$. In fact (12) would forbid that commutation for any nontrivial $p$ at finite $j$.
