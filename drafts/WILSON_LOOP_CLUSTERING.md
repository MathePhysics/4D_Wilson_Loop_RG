# Decay of correlations by choice of boundary conditions

For a suitable distribution of the fields on two distant time faces, the Wilson loop functions have a common subsequential limit $\mathcal W_*$ with the original normalisations. For disjoint lists at large relative displacement $y$,
$$
 \mathcal W_*(X\cup(Y+y))-\mathcal W_*(X)\mathcal W_*(Y)=O_{X,Y}(|y|^{-2}).
$$
The proof through [locality in the components](#locality-in-the-components) gives [Theorem 1.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L174) and [Section 10](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1520). The later sections concern the separate question of clustering without conditioning. For any prescribed countable family, including all native lists, one may fix the face fields deterministically.

Fix an extension $\mathcal W$ constructed in [Theorem 7.1](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L577). All lists consist of disjoint labelled loops. Write $P=\mathbf1_{\{0\}}(H)$ and $P_\Omega=|\Omega\rangle\langle\Omega|$ in the [reflection Hilbert space](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1119). For positive-time lists $X,Y$ and $t\ge1$ we obtain
$$
\mathcal W(\Theta X\cup\tau_tY)-\overline{\mathcal W(X)}\mathcal W(Y)
=\langle[X],(P-P_\Omega)[Y]\rangle+O_{X,Y}(t^{-2}).
$$
We prove [operator norm factorisation](#factorisation-on-the-invariant-subspace) after compression to the invariant subspace. The [decomposition](#decomposition-of-the-original-limit) gives a common inverse-square decay bound for every component, with the same small-square constant. [Conditioning the two time faces](#selecting-a-component-by-boundary-conditions) selects a component without changing the Wilson action in the interior. The constant term is the covariance of the component means. For $X=Y$ it is their variance. The error bound is uniform on compact sets of placements with fixed labels and positive margins. For comparison, the inverse-square bound of Araki, Hepp and Ruelle for regular local operators in Minkowski space is stated in [Duell, Theorem 11](https://arxiv.org/pdf/1603.07512v1#page=13). His [assumption HK4](https://arxiv.org/pdf/1603.07512v1#page=4) already identifies $P$ with $P_\Omega$.

In [Theorem 1.1](https://arxiv.org/pdf/2202.10375#page=5) Adhikari and Cao prove exponential decay for finite gauge groups at weak coupling. Their threshold uses a positive minimum of the plaquette action off the identity. For our connected group the infimum is zero.

## The invariant subspace

Write $\mathcal H_0=P\mathcal H$. For a linear combination $B$ of lists in a ball of radius $r$ about zero and $a>r$ put
$$
 B_a=A_{2a}(\tau_a B),\qquad D_B=P B_a|_{\mathcal H_0}.
$$
By [Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1166) and the forward cone, $D_B$ is independent of $a$ and of translations of $B$. Indeed time translations change only the two empty intervals and spatial translations act trivially on $\mathcal H_0$. Also $D_{\Theta B}=D_B^*$ and $D_X\Omega=P[X]$ for a positive-time list $X$. The interval norms are bounded uniformly for compact sets of placements with positive margins, by the fixed arrays in that proof.

### Small positive energies

In units of $u$, write $Q_\lambda=\mathbf1_{[0,\lambda)}(H)$ and put
$$
 v_B^\lambda=e^{aH}Q_\lambda B_a|_{\mathcal H_0}.
$$
By composition this too is independent of $a$. Write $v_B$ with a bounded energy restriction understood. For a boost $U(s)$ and its Euclidean rotation $R_\theta$ with the sign of [Section 9.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1418) consider
$$
 F(s+i\theta)=Q_\lambda U(s)v_{R_\theta B}U(-s)|_{\mathcal H_0}.
$$
Each boost preserves $\mathcal H_0$ by covariance of the joint spectrum. The cone bound requires only energies below $\lambda e^{|s|}$ after $v_{R_\theta B}$. Thus $F$ has period $2\pi i$ and norm at most $C\exp(a\lambda e^{|s|})$.

It is weakly entire. Indeed its matrix elements between a vector below energy $\lambda$ and a vector in $\mathcal H_0$ are precisely [(9.12)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1421) with $B$ in place of the spatial loop. All the rotations fit in $|x_0|<a$. For smooth integrals of lists with time margin greater than $a$, simultaneous rotation gives
$$
 b_{R_{\theta+h}B}(G,J)=b_{R_\theta B}(e^{-hK}G,e^{hK}J),
$$
where $K$ generates the boost. The graph norm estimate there extends the derivative to $T(c)\operatorname{Dom}K$ for $c>a$. On a compact interval of rapidities both test vectors are in $\operatorname{ran}T(b)$ for $b>a\sup e^{|s|}$. The Cauchy–Riemann identity of Section 9.8 therefore applies first on $T(b)\operatorname{Dom}K$ and then by density in the norm $\|e^{bH}\cdot\|$. With $P$ in place of $Q_\lambda$ the same function is bounded on the plane. Liouville's theorem at $s=0$ gives $D_{R_\theta B}=D_B$.

For $0<\lambda<1/8$, in the variable $w=e^{s+i\theta}$ the Laurent coefficients of orders $\pm k$, $k\ge1$, have norms at most $Ce^a\lambda^k$ by integration on $|w|=\lambda^{-1},\lambda$. Subtracting the values at two points of the unit circle gives
$$
 \|v_{R_\theta B}^\lambda-v_B^\lambda\|\le C'\lambda .
$$
Every spatial coordinate plane rotation is a conjugate of a rotation mixing time and space by a quarter turn. Orthogonal elimination uses a bounded number of coordinate plane rotations, with the radius unchanged. Thus $D_{RB}=D_B$ for $R\in\mathrm{SO}(4)$ and, for the Haar average $v_*=\int v_{RB}\,dR$ on each bounded energy interval,
$$
 \|Q_\lambda(v_B-v_*)\|\le C''\lambda.
$$

Take any unit $\psi\in\mathcal H_0$ and put $w=\int (RB)_a\psi\,dR$. For $t>2a$ and spatial translation $S(y)$,
$$
 \langle w,T(t-2a)S(y)w\rangle=f(\sqrt{t^2+|y|^2}),
 \qquad f(t)=\langle w,T(t-2a)w\rangle.
$$
Indeed the left side averages $\langle\psi,D_{\Theta RB\cup(\tau_t R'B+y)}\psi\rangle$ over independent rotations. Rotating the separation by $O\in\mathrm{SO}(4)$ acts on these rotations by $\theta O\theta$ and $O$, preserving Haar measure. As in [Theorem 9.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1235) the cone and the positive margin justify two derivatives and give
$$
 -3f'(t)/t=-\Delta_y\langle w,T(t-2a)S(y)w\rangle|_{y=0}\le f''(t).
$$
Thus $t^3(-f'(t))$ is decreasing. Its value at $2a+1$ is bounded uniformly in $\psi$ by the interval norm bound. Integration to infinity gives $f(t)-\|Pw\|^2\le Ct^{-2}$ for $t\ge2a+1$. Hence
$$
 \|(Q_\lambda-P)v_*\psi\|^2
 \le e^{2a\lambda+1}\big(f(2a+\lambda^{-1})-\|Pw\|^2\big)
 \le C'\lambda^2 .
$$
We obtain $\|(Q_\lambda-P)v_B\|\le C_B\lambda$. In particular $\|(Q_\lambda-P)[X]\|\le C_X\lambda$ for positive-time $X$, since $v_X^\lambda\Omega=Q_\lambda[X]$.

### Factorisation on the invariant subspace

For $t\ge1$, integration of the spectral distribution gives
$$
 \|T(t/2)(1-P)B_a\psi\|^2
 =t\int_0^\infty e^{-t\lambda}\|(Q_\lambda-P)B_a\psi\|^2\,d\lambda
 \le C_Bt^{-2}.
$$
Above $1/8$ use $e^{-t/8}\|B_a\|^2$. The same estimate holds on $[X]$. For lists $B,C$ of radii less than $a$, composition gives
$$
 D_{B\cup\tau_t C}-D_BD_C
 =P B_a(1-P)T(t-2a)C_a|_{\mathcal H_0}
$$
for $t>2a$. Split the free interval in half and use the estimate also on $B_a^*$. Rotating the separation vector now gives
$$
 \|D_{B\cup(C+y)}-D_B D_C\|\le C_{B,C}|y|^{-2}
 \tag{A}
$$
at large distance in any direction, uniformly on compact separated sets of placements within the two lists. Reversing their order in (A) proves that all $D_B$ commute. Taking the vacuum matrix element gives the formula at the start.

For $R\ge1$ let $F_R$ be the lattice insertion of $\tau_R X$ in [(7.14)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L905). At period $S_k$ and cutoff $K_j$ let $b$ consist of the links on the time faces at zero and half the period. Use the torus law throughout, with complex variance $\mathbb E|Y-\mathbb EY|^2$. The [half-action identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4325) gives conditional independence of the two halves given $b$ and identifies their laws by reflection. Hence
$$
\operatorname{Var}_{k,j}(\mathbb E_{k,j}[F_R\mid b])
=\mathbb E_{k,j}[(\Theta F_R)F_R]-|\mathbb E_{k,j}F_R|^2.
$$
Use the exact reflected representative. Taking the limits at fixed $R$ gives
$$
0\le\lim_{k\to\infty}\lim_{j\to\infty}
\operatorname{Var}_{k,j}(\mathbb E_{k,j}[F_R\mid b])
-\|(P-P_\Omega)[X]\|^2
=\|T(R)(1-P)[X]\|^2\le C_X R^{-2}.
$$
In particular the required decay is precisely disappearance of the part independent of $R$.

We keep the cutoff and period sequences in [(7.14)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L905), writing $S_k=T_{s_k}$ and $p_j(S)=S^{-4}\log Z_{K_j}(S)$.

## Reduction to a fixed physical mesh

The variance over the remaining fields can be isolated without losing a factor depending on the volume. We show that a nonzero limiting connected correlation forces failure of the law of large numbers for a **bounded Wilson loop observable at a fixed physical mesh**. The measure is the actual marginal of the straight construction on the original periodic lattice.

For a positive-time list $X$ write $a_X=\|(P-P_\Omega)[X]\|^2$. Use a common straight blocking ratio $M=L^n$ for its labels as in [the change of reference prescriptions](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L758), the compatible cutoff subsequence of [Section 7.1](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L597) and a sufficiently fine fixed stop $f$. Number the grids backwards from $f$, with spacings $h_r=h_f M^{-r}$ for $0\le r<N$ and $h_N=uL^{-K}$ at the microscopic input. The last ratio in this numbering is $LM$. Below $K=K_j$, and $N$ increases with $j$. The field $V_r$ is obtained by starting at the Wilson field $V_N$ and using the normalised physical kernels down to mesh $h_r$. Expectations of functions of $V_r$ use the resulting probability, including all failures.

Choose a sufficiently large $b=uL^p$ and a translate of $X$ near the centre of $(0,b)^4$, also fitting the translates of $\theta X,\bar X,\Theta X$ there. Use a common centre in $u\mathbb Z^4$ at distance at least $b/3$ from the faces. Denote the product of normalised characters before loop division on the rounded loops at mesh $h_r$ by $W_r$. We construct real numbers $s_{r,K}$, bounded in $K$ for fixed $r$, independent of the large period, with the following property. For $I_m=\{0,\ldots,m-1\}^4$ put
$$
Y_{r,K,m}=\frac{s_{r,K}}{m^4}\sum_{i\in I_m} W_r(\tau_{-2bi}V_r).
$$
For some $0<\eta<1$ independent of $m,r$,
$$
\limsup_{k\to\infty}\limsup_{j\to\infty}
 \left|\operatorname{Var}_{k,j} Y_{r,K_j,m}-a_X\right|
 \le C\eta^r+C m^{-2}+ C_r m^{-4}.
\tag{1}
$$
All comparisons below use complete closed Wilson loops. In particular the conditional averages are gauge invariant since the kernels are equivariant and the exterior integrations preserve Haar measure.

### The normalisation and the local averages

Use the cube of side $2b$ as reference for the divisors. Let $d_{r,K}$ be the product of the individual divisors from mesh $h_r$ to $h_0$ when starting with bare words at $h_r$, always on the actual scalar history from $K$. Thus $d_{0,K}=1$. Write $s_{N,K} W_N$ for the insertion in [(7.14)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L905) and set
$$
s_{r,K}=s_{N,K}\,d_{N,K}/d_{r,K}.
$$
The first two factors together are bounded by the [short polygon comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L700) and [(7.5)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L722). The factors in the denominator have bounded logarithms by [the rounded path estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L4012). The number at each mesh is bounded by a constant times the total length in that mesh, hence
$$
|s_{r,K}|\le C_b\exp(C_X/h_r).
$$
Here $C_X$ is independent of $b$ since [the packing constants](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3989) are fixed before enlarging the cube. Translate the rounding choices and reflect them with the lists. The straight rule uses straight initial paths, the [symmetric ordinary projection](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1878) and the [symmetrised drift](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1976). Coordinate sign changes preserve coordinate order in the connectors. Thus the coefficients calculated at identity, and the divisors, agree for these copies. Conjugation preserves them by reality. At ties transport the rounding choices, including those on the auxiliary grids, to the reflected cells. This keeps each nearest child in its assigned parent since both assignments are transported. All the sign changes are about coordinate planes, and the shifts between cells used in (1) preserve every grid including the reference grids. The [tie comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L720) permits these choices in (7.14). For different initial prescriptions, replace $A_i$ by $A'_i$ in the common construction and use the bounded ratios [at the common stop](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L760).

Define $H_r$ on the microscopic links strictly inside one cell by completing them with independent Haar links on the reference cube and averaging $s_{r,K}W_r(V_r)$ over this completion and the projection kernels. Keep all links whose two ends are strictly in the cell. Thus $H_N=s_{N,K}W_N$. Each $H_r$ depends only on that cell, with the same bound as $s_{r,K}$.

For a fixed number of disjoint such cells, expectations of products of the $H_r$ differ from expectations of the corresponding insertions in one shared history by at most
$$
 C_b\exp(-c b/h_r)
\tag{2}
$$
for the following uses. We take at most two equal depths on a larger torus, or sixteen depths in $\{r,r+1\}$ on the reference cube. In the latter comparison $r<N$. The common straight prescription on all periods uses the same cover coefficients.

To prove (2), couple the projected links in each cell to those in its own completion. At the step with output mesh $h_i$, $i\ge r$, give up a boundary strip of width $w_i=c_0 b M^{-(i-r)/2}$, with $\sum_{i\ge r}w_i<b/8$. The retained region still contains the rounded loops. Conditional on matching inputs in the previous region, use the same local seeds there for the [compact and rough choices](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1901). The projection before the drift uses a bounded number of output mesh lengths, including the $n$ ordinary substeps and the initial straight paths. The same holds for the local failure tests. Shrinking the region by half the strip therefore suffices. On the remaining interior the drift centres differ by at most $C\exp(-c w_i/h_i)$ by [matching of the gated trees](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L4283) and [the implicit flow](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L4959). This comparison only uses identical inputs and decisions on each common patch. Terms reaching a different decision have the exponential tail, since deleting a row multiplies its tree by a local zero or one. The same argument applies across periods by lifting the common patch. The finite symmetry average preserves the bound.

Given the centres, the [noise densities](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2699) are products. Two single-link laws have total variation distance at most $C x_i$ times the distance of the centres, since its log density has derivative at most $C x_i$ along a unit-speed variation of the centre, and the normaliser is constant. Here $x_i\le C_f+C(i+1)$ by [the bounded increments](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3481) and bounded strength at $f$. Couple each pair by its common density and use independent seeds for different links and different disjoint interiors. Pair the link noises only on the interiors. Their joint distribution there is a product of the pair couplings given the preceding fields. The separate completions therefore retain their product law conditional on the microscopic field. There are at most $C(b/h_i)^4$ output links in these regions at step $i$. By a union bound up to the first disagreement the probability of a mismatch is at most
$$
 C\sum_{i=r}^{N-1}(b/h_i)^4(1+i)e^{-c w_i/h_i}
 \le C e^{-c' b/h_r},
$$
since $w_i/h_i=c_0(b/h_r)M^{(i-r)/2}$. Stop each copy once its required mesh is reached. The exponential rate $c'$ depends on the local rules, while the bound at $f$ may enter the prefactor. The product of the suprema costs at most $C_b\exp(16LM C_X/h_r)$. Choose $b$ large enough to absorb this cost. This proves (2).

### Comparing consecutive meshes

For a test $G$ in the cell put
$$
 q_K(G)=\left(\mathbb E_{2b,K}\prod_{\sigma}\vartheta_\sigma G\right)^{1/16}.
$$
The product is over the sixteen reflected cells. We claim
$$
 q_K(H_{r+1}-H_r)\le C_b\eta^r,\qquad
 q_K(H_r)\le C_b.
\tag{3}
$$
Expand the first product and apply (2) to each of the $2^{16}$ terms. In a shared history the expectation for any choice of depths differs from that with all depths $r$ by at most $C_b q^r$ for the contraction $q<1$ of [Section U.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6711).

Indeed first integrate the copies at $r+1$ for one step. Insert the other bare words at its output, on disjoint slot sets. In the disjoint product algebra their singleton factors multiply the entire unmarked and marked polynomial before failure extraction, since they have degree zero in the failures. The scalar history and all failure labels are unchanged. This adds their bare singletons to its logarithm. The singleton correction and error norms on their slots are zero. The old slots obey the same bounds as before, since [the norm](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6755) takes a supremum over a specified slot. The new input thus lies in the same balls as the all-bare input. [Division commutes with restriction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7065), so the factors are precisely the individual $d_{r+1,K}$ and $d_{r,K}$ for the chosen copies. The [two-input contraction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7296) through the remaining $r$ steps and the fixed-cube evaluation bound give the claimed error, including the bounded common factor $(s_{N,K}d_{N,K})^{16}$. The exceptional first step allows bare input by [the same singleton estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6989).

The all-$r$ terms cancel by the binomial identity. Taking the sixteenth root proves the first estimate of (3) with $\eta=q^{1/16}$ after adjusting constants. For the second, (2) and the fixed-cube bound for a simultaneous restart suffice.

For a product of tests $G_i$ in distinct cells on the larger torus the chessboard inequality and shortening give
$$
\left|\mathbb E_{S_k,K}\prod_i G_i\right|
 \le \prod_i e^{b^4(p_j(2b)-p_j(S_k))}q_K(G_i),
\tag{4}
$$
where tests are pulled back to the first cell with the appropriate reflection and conjugation. For different tests use trace Hölder in one direction with exponent $S_k/b$ on each successive interval kernel, grouping together the tests in the same interval. The Schatten powers give the alternating reflected arrays in that direction since $S_k/b$ is even. Iterate in the remaining directions and [shorten each array](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L781). Empty cells give one before shortening. The pressure factor stays bounded in the ordered limits for fixed $b$.

Telescope from $H_N$ to $H_r$ in each of at most two distinct cells. Equations (3) and (4) give an error $O_b(\eta^r)$ after summation, uniformly in the cells. Applying (2) once more transfers the estimate to the original joint law of $V_r$. In particular the means and all covariances between distinct cells agree with the prescribed Wilson limits up to $O_b(\eta^r)$ in the ordered upper limit.

## Decomposition of the original limit

The unital $C^*$-algebra generated by the $D_B$ on $\mathcal H_0$ is commutative by (A) and $D_{\Theta B}=D_B^*$. Its vector $\Omega$ is cyclic since $D_X\Omega=P[X]$ on positive-time lists. We first show $D_{\bar B}=D_B^*$, or equivalently $D_{\theta B}=D_B$.

For real $B$ odd under time reflection, $D_B^*=-D_B$. Take the average of $m$ real copies of the corresponding $H_r$ in distinct cells on a time row, using the same reflected choices for the odd part. Make the gaps equal to $2lb$ with $l$ a positive integer. Its second moment is nonnegative. The diagonal terms cost $C_{B,r}/m$. By (3)–(4) each off-diagonal expectation differs by at most $C_B\eta^r$ in the ordered upper limit from the corresponding $\mathcal W$ value. By (A) these values tend as $l\to\infty$ to
$$
 \langle\Omega,D_B^2\Omega\rangle=-\|D_B\Omega\|^2.
$$
Let $m\to\infty$ and then $r\to\infty$. Thus $D_B\Omega=0$, so $D_B=0$ by commutativity and cyclicity. Apply this to the real and imaginary odd parts. Together with the rotation result this gives invariance of $D_B$ under all Euclidean motions.

Let $\Lambda$ be the character space of this commutative algebra. By its representation as $C(\Lambda)$ the vector state of $\Omega$ is integration against a probability $\nu$ of full support, since a continuous function annihilating $\Omega$ annihilates a dense subspace. Put $\mathcal W_\alpha(B)=\alpha(D_B)$. Thus
$$
 \mathcal W(B)=\int_\Lambda\mathcal W_\alpha(B)\,d\nu(\alpha),\qquad
 a_X=\int_\Lambda|\mathcal W_\alpha(X)-\mathcal W(X)|^2\,d\nu(\alpha).
\tag{B}
$$
In particular the original limit clusters exactly when $\Lambda$ is a singleton. If all these variances vanish then every generator is constant by full support.

Each $\mathcal W_\alpha$ is Euclidean invariant and reflection positive. Indeed, for lists $X_i$ strictly between times zero and $a$, let $V_i=A_a(X_i)$. Then
$$
 D_{\Theta X_i\cup X_j}=P V_i^*V_j|_{\mathcal H_0},
 \qquad
 D_{\Theta X_i\cup X_j}-D_{X_i}^*D_{X_j}
       =P V_i^*(1-P)V_j|_{\mathcal H_0}.
$$
Both matrices are positive, and evaluation at $\alpha$ preserves positivity. By (A) we have
$$
 \sup_{\alpha\in\Lambda}
 |\mathcal W_\alpha(B\cup(C+y))-\mathcal W_\alpha(B)\mathcal W_\alpha(C)|
 \le C_{B,C}|y|^{-2}.
$$
In the reflection space of each component the translations therefore converge weakly along the time axis to the vacuum projection on the span of lists. They are contractions by the midpoint argument of [Section 8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1107), using the bounded diagonal correlations. Density gives uniqueness of the translation-invariant vacuum up to phase.

### Continuity and nontriviality in every component

For a test $G$ in one cell let $Q(G)$ be the ordered upper limit of its fully reflected chessboard root on the large torus. Then
$$
 \|D_G\|\le Q(G).
$$
Indeed take $2m$ copies in one time row, alternating $G$ with its reflected conjugate in cells of opposite parity. By the [one-row estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L360) the absolute expectation is at most the root to power $2m$. First take the two limits, then let all gaps grow at fixed $m$. By insertion in successive time intervals and $T(t)\to P$ strongly the left side tends to $\langle\Omega,(D_G^*D_G)^m\Omega\rangle$. Take $2m$-th roots and let $m\to\infty$, using full support in (B).

For differences of nearby placements, shortening the root to a fixed cube gives convergence to zero by [Section 7.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L787). Thus the component functions are continuous in the placements uniformly in $\alpha$. In particular the algebra is separable by finite nets on compact placement sets, so $\Lambda$ is metrisable. For [the two small-square tests](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1025) the root tends to zero by [the reflected product and pressure bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1093). On their native grids all the original divisors are unchanged. Translation invariance removes the average over centres. Hence for the squares and constants of [Theorem 1.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L148), writing $f_{q,\alpha}$ for its two-square function in the component,
$$
 \mathcal W_\alpha(C_q)\longrightarrow1,\qquad
 (\nu_{\rm sq} q)^2\big(f_{q,\alpha}(2)-2f_{q,\alpha}(3)+f_{q,\alpha}(4)\big)
       \longrightarrow m_\pi>0
$$
uniformly in $\alpha$, where $\nu_{\rm sq}=2c\log L$. In particular no component has only the vacuum vector.

### The distribution of the boundary expectations

Put $R_p=u(L^p-1)/2$. Let $\Sigma$ consist of the spatial links at times $-R_p$ and $S_k/2-R_p$. For a fixed list $X$ write $M_X$ for the conditional mean of its original lattice insertion given $\Sigma$, without centring. For every finite family of lists,
$$
 (M_X)_X\ \longrightarrow\ (\mathcal W_\gamma(X))_X,\qquad \gamma\sim\nu,
\tag{C}
$$
in distribution as we take the cutoff limit, then the period limit and finally $p\to\infty$. Here convergence means that the successive upper limits of the errors against bounded continuous functions vanish. All lists are eventually in the same open half. By [site reflection](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4325) and (A),
$$
 \mathbb E|M_X|^2\longrightarrow\|D_X\Omega\|^2.
$$

To prove (C), take a common cell size $b=uL^v$ large enough for the family. For $p>v$ the cut can be a cell boundary since $R_p$ modulo $b$ is $(b-u)/2$. In the half containing the lists use the averages
$$
 Z_X=\frac1m\sum_{i=1}^m\tau_{2bli}H_r(X)
$$
with time translations. Use the order of limits in (C) followed by $l\to\infty$, $m\to\infty$, $r\to\infty$. Every mixed moment of the $Z_X$ and their conjugates tends to the corresponding moment on the right of (C). Indeed at degree $d$ terms with repeated indices cost $C_{d,r}/m$. For distinct indices telescope all $d$ factors by (3)–(4), at cost $C_d\eta^r$. The resulting disjoint insertions give their $\mathcal W$ value. As $l\to\infty$ at fixed $m$, the free time intervals between them give $T(t)\to P$ strongly. The result is the vacuum expectation of the product of the corresponding $D_X$ and their adjoints, in any order by commutativity. This is the asserted moment. For each real linear combination of real and imaginary parts, truncate the characteristic function before degree $2d$. The error is bounded by the absolute moment of order $2d$ times the corresponding power of the frequency divided by $(2d)!$. The limiting variables are bounded, so the errors vanish as $d\to\infty$.

By independence of the halves given the faces, $\mathbb E(\overline{M_X}Z_X)$ equals the expectation of $Z_X$ times the reflected conjugate of the insertion of $X$. The reflected cell is distinct from the averaging cells. Telescoping just the latter gives error $C\eta^r$ and the remaining pairings tend to $\|D_X\Omega\|^2$ as $p\to\infty$ by (A). Thus $\mathbb E|M_X-Z_X|^2$ tends to zero in the indicated order. This proves (C) by comparison of characteristic functions, since $M_X$ does not depend on the parameters $l,m,r$.

### Selecting a component by boundary conditions

Fix $\alpha\in\Lambda$. Take shrinking neighbourhoods $U$ of $\alpha$ specified by finitely many inequalities
$$
 |\mathcal W_\gamma(X_i)-\mathcal W_\alpha(X_i)|<\delta_i
$$
whose boundaries have $\nu$-measure zero. These form a neighbourhood basis since the coordinates separate points and only countably many radii can have positive boundary measure. Impose the same inequalities on the $M_{X_i}$ to define an event on $\Sigma$. Its probability tends to $\nu(U)>0$. By (C) and the second moment bound, the expectation of the insertion of $X$ conditional on this event tends to
$$
 \frac1{\nu(U)}\int_U\mathcal W_\gamma(X)\,d\nu(\gamma).
$$
For fixed $U$ this convergence is uniform on compact sets of disjoint placements. Indeed by reflection the squared $L^2$ norm of $M_X-M_{X'}$ is the pairing of the difference of the two insertions with its reflected conjugate. By (4) before shortening it is at most the square of the chessboard root of the difference. After shortening to a fixed cube the upper bound on the root tends uniformly to zero for nearby placements in the ordered upper limits. Cauchy–Schwarz costs only the reciprocal square root of the event probability. Finite nets suffice. As $U$ shrinks, norm continuity of $D_X$ gives convergence to $\mathcal W_\alpha(X)$ uniformly on the same compact sets. Diagonalise over a compact exhaustion for the countably many label lists.

At fixed face fields the action in the intervening cylinder contains precisely the original Wilson plaquettes with the boundary links fixed. The conditioning therefore changes only the boundary distribution and retains all loop normalisations. For any countable family, in particular all native lists, one can also fix deterministic face fields. Impose the inequalities on successively larger finite subfamilies with radii tending to zero and choose any face field in each positive probability event, using the conditional means given by the finite Wilson integrals. The conditional means then converge on that family. The preceding uniform assertion for all placements uses the boundary distributions.

### Locality in the components

The [Poincaré reconstruction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1128) applies to each component by continuity, invariance and reflection positivity. For a positive-time test $F$ in an interval of width $b$ and a list $X$ in an interval of width $s$, put $V=A_b(F)$ and $A=A_s(X)$. Then
$$
 P V^* A^*A V|_{\mathcal H_0}\le \|A\|^2 P V^* V|_{\mathcal H_0}.
$$
Both sides are linear combinations of compressed lists by composition. Evaluating at a character bounds the squared component norm of $[X\cup\tau_s F]$ by $\|A\|^2$ times that of $[F]$. Thus the interval and [time smearing bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1305) pass to every component.

To retain [both lattice reflections](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1366), choose real linear combinations of real and imaginary parts of lists $G_j$ such that $|\mathcal W_\gamma(G_j)|^4\,d\nu(\gamma)$ are probabilities tending weakly to the point mass at $\alpha$. Indeed the linear span of the $D_X$ is uniformly dense in the algebra by (A), which approximates products in norm. Take continuous real functions supported in shrinking neighbourhoods, normalise in $L^4(\nu)$, approximate uniformly by real tests and renormalise. Full support permits the normalisation.

Translate $G_j$ by $l u(e_0-e_1)$ into the upper left quadrant and call it $G$. Let $\sigma$ reflect the first spatial coordinate. Insert $G,\sigma G,\theta G,\theta\sigma G$ in their respective quadrants. For any fixed additional list $F$ the expectation of their product with $F$ tends to $\mathcal W_\alpha(F)$ in the order cutoff, period, $l$, $j$. Indeed at fixed $j$ rotate the direction of time to give distinct projections to the four displacement vectors and zero. The intervening translations then tend strongly to $P$, since their spatial factors fix $\mathcal H_0$ and their time separations diverge. Thus after the first three limits the answer is $\int\mathcal W_\gamma(F)|\mathcal W_\gamma(G_j)|^4\,d\nu(\gamma)$.

Use the product ultrafilter in this order. In the time isometry of Section 9.7 replace $J_n F$ by $J_n(F\cup G\cup\sigma G)$ and in the spatial isometry replace $J_n^x F$ by $J_n^x(F\cup\sigma G\cup\theta\sigma G)$. Here union with a test means multiplication by linearity. Reflection gives the four insertions in each scalar product, proving both isometries. For upper left tests $F,H$ use $F\cup G,H\cup G$ in the two quadrant integrals of that section. The right half carries the other two factors from the spatial isometry. Fubini gives precisely [(9.9)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1379) for the component. For contractions the squared norm of the representing vector is bounded by the product of the norms of
$$
 J_n(F\cup\sigma\bar F\cup G\cup\sigma G)
$$
and its counterpart for $H$. These are bounded along the ultrafilter by the time isometry, even when the supports of the approximating functions in the character space shrink. Spatial reflection preserves the pair in the time isometry. The continuation and commutant proofs of Sections 9.8–9.9 thus apply with the same boundary algebras. The uniform small-square limit gives nontriviality in every double cone as in Section 9.9. Restriction to the cyclic subspace preserves the unique invariant vacuum.

## Further estimates for the unconditioned periodic limit

### The variance of the average

By (A) and $D_{\bar X}=D_X^*$, at large separation uniformly in direction,
$$
 \mathcal W(\bar X\cup(X+y))-|\mathcal W(X)|^2
 =a_X+O_X(|y|^{-2}).
$$
The same holds with $\Theta X$ in place of $\bar X$. Use (3)–(4) on distinct cells of the average in (1). The mean separation error is $O_b(m^{-2})$ by summing $(1+|i-j|)^{-2}$ in four dimensions. The repeated cells cost $C_r m^{-4}$ by the bound at fixed $r$. This proves (1).

Thus if $a_X>0$, then for every sufficiently fine fixed mesh the bounded product of characters before loop division has a nonvanishing variance of its translation averages in the successive limits. At fixed $r$ the deterministic factor $s_{r,K}$ is bounded, so no lower bound on the divisor in the continuum is needed.

### Variance added by the projection

Fix $r$ and condition on any finer field $V_q$, $r<q\le N$. Conditional on this field, the absolute covariance of two terms of $Y_{r,K,m}$, including their deterministic factors, at centres a distance $D$ apart is bounded by $C_r e^{-cD/h_r}$. For $D$ larger than four times the support diameters, use disjoint neighbourhoods of radius $D/3$ in the periodic maximum norm. In each run a separate copy of the transitions from $q$ down to $r$ with the same initial data inside its neighbourhood. The copies are conditionally independent. The coupling in (2), starting at $q$ and with widths proportional to $D M^{-(i-r)/2}$, bounds the error in their product and their two means by $C_r e^{-cD/h_r}$. For smaller distances increase $C_r$ and use the uniform bound at this fixed mesh. The estimate holds for arbitrary input fields. Summation gives
$$
0\le\operatorname{Var}Y_{r,K,m}
 -\operatorname{Var}(\mathbb E[Y_{r,K,m}\mid V_q])
=\mathbb E\operatorname{Var}(Y_{r,K,m}\mid V_q)\le C_r m^{-4}.
$$
Thus one can remove even the randomness of all the projections by taking $q=N$.

[Shen, Zhu and Zhu, Theorem 1.4 and Corollary 4.4](https://arxiv.org/pdf/2204.12737#page=6) give volume-independent inequalities for the Wilson law under their [strong coupling assumption](https://arxiv.org/pdf/2204.12737#page=4). The inverse bare coupling squared here tends to infinity.

## The exact estimate in the free cylinder

Use [the box with only the time direction free](FREE_BOUNDARY_CONDITION.tex#L89). Split a torus of time length $2N_t$ in lattice units into the layers $0,\ldots,N_t-1$ and their images under $j\mapsto-1-j$. Write $\Theta_\ell$ for this reflection with conjugation. Use the unchanged spatial periods. Let $\mathbb E_B$ be the probability with every plaquette of the first cylinder counted once, omitting all crossing plaquettes. For a bounded gauge-invariant insertion $F$ there, denote by $f_F$ the density of its boundary integral relative to product Haar probability $db$ on the spatial links of the first and last layers. Thus $\int h f_F\,db=\mathbb E_B(h F)$. Write $f=f_1$.

On the boundary space use the integral operator $\mathscr K$ with kernel
$$
\mathscr K(b,b')=\prod_e k(b_e(b'_e)^{-1}),\qquad
k(g)=\exp[-g_0^{-2}(1-\operatorname{Re}\operatorname{tr}g)] .
$$
The kernel is pointwise positive and defines a positive operator by [the tensor power expansion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7815). Put $D=\langle f,\mathscr K f\rangle$. For insertions $F,G$ in the first cylinder,
$$
\mathbb E_{\rm tor}[(\Theta_\ell G)F]=D^{-1}\langle f_G,\mathscr K f_F\rangle .
$$
Indeed the crossing time links form a matching for $N_t\ge2$. At fixed values of those links perform site gauge transformations on the reflected cylinder setting them to identity. The Haar changes on the internal links preserve the measure and the two gauge-invariant integrands. Each crossing plaquette now gives the indicated kernel factor. Integrating the crossing links costs one, and the unnormalised partition function is $Z_B^2 D$.

Consequently the connected reflected correlation is exactly
$$
\frac{1}{D}\inf_{c\in\mathbb C}\|\mathscr K^{1/2}(f_F-c f)\|_2^2
=\sup_g |\mathbb E_B(F h_g)|^2,\qquad
 h_g=\overline{\mathscr K^{1/2}g}/\sqrt D .
$$
The supremum is over gauge-invariant $g$ of norm at most one orthogonal to $\mathscr K^{1/2}f$. This is orthogonal projection, since the minimiser is $\mathbb E_{\rm tor}F$ and $\mathscr K$ commutes with boundary gauge transformations. Each test has free mean zero and
$$
\mathbb E_B|h_g|\le1.
$$
Indeed for any boundary multiplier $|a|\le1$,
$|\mathbb E_B(ah_g)|\le\|\mathscr K^{1/2}(af)\|_2/\sqrt D\le1$
by pointwise positivity of $\mathscr K$ and $f$. Take the phase cancelling that of $h_g$. No reciprocal of a conditional partition function is needed.

### Passing to the separated limit

Place the cell used in (1) at an additional time displacement $2lb$ for a positive integer $l$. In this paragraph $b$ again means the cell side. Use $H_r$ for the local averages above, translating all of them with the cell. For a cell test $A$ and microscopic spacing $h$, let
$$
u(j)=\mathbb E_{\rm tor}[(\Theta_0\tau_{jh} A)(\tau_{jh} A)]
      -|\mathbb E_{\rm tor} A|^2
$$
at integer $j$, with $\Theta_0$ the site reflection at zero. Take $l\ge2$ fixed and the period sufficiently large. For $-2b/h\le j\le 2b/h$ this has a nonnegative log-convex interpolation with $u(1/2)$ the connected link-reflected correlation of $A$. Indeed let $J$ be the interval kernel of $A-\mathbb E_{\rm tor} A$ between layers $p,q$ just outside the cell, with half the face actions on each side. For the [positive one-step transfer operator](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7815) $T$ the numerator before division by the torus partition function is
$$
\operatorname{Tr}(J^* T^{2(p+j)} J T^{2(N_t-q-j)}).
$$
At $j=1/2$ these are precisely the gap lengths for the link reflection. In an eigenbasis this is a nonnegative sum of exponentials in $j$, or zero throughout. All exponents of $T$ here are positive.

At $j=0,\pm 2b/h$ the cell and its image lie on the chessboard. For the microscopic insertion $A=H_N$, with $N$ the depth index of (1), these values are bounded in the ordered limits by (3)–(4). Put $d=2b/h$. The bounds
$$
u(0)^{1+1/(2d)}u(-d)^{-1/(2d)}
\le u(1/2)\le u(0)^{1-1/(2d)}u(d)^{1/(2d)}
$$
in the nonzero case give the same limiting value as at zero since $d\to\infty$ with the cutoff. For $A=H_N-H_r$ the upper bound and the telescoping sum of (3)–(4) give $u(1/2)^{1/2}\le C\eta^r$ in the ordered upper limit. Hence, writing $H_{r,l}$ for the translated local average,
$$
\limsup_{l\to\infty}\limsup_{k\to\infty}\limsup_{j\to\infty}
\left|\,\sup_g |\mathbb E_B(H_{r,l}h_g)|-\sqrt{a_X}\,\right|
\le C\eta^r .
$$
Indeed the supremum defines a seminorm, and the site-reflected limit tends to $a_X$ by the first display of the note. Thus only bounded local observables are required at each fixed $r$.

### A box free in every direction

The cylinder still has spatial cycles. Enclose the translated cell in a cube $C$ of the [allowed free sizes](FREE_BOUNDARY_CONDITION.tex#L91) strictly inside the cylinder with wall distance tending to infinity with $l$. For example centre the cube at a lattice site nearest the cell centre and take the largest allowed side at most $lb$. Take $k$ large after fixing $l$. Every [flat field in this cube](FREE_BOUNDARY_CONDITION.tex#L703) is gauge equivalent to the identity.

Let $a$ be the links in the faces of $C$, and $\mu_C,\mu_B,\mu_{\rm tor}$ the laws of $a$ in the free cube, the cylinder and the torus. At finite cutoff all three have strictly positive densities. Set
$$
g_C(a)=\frac{d\mu_B}{d\mu_C}(a)\,\mathbb E_B[h_g\mid a].
$$
This is gauge invariant. At fixed $a$ every plaquette leaving $C$ depends on its internal links only through $a$, so the conditional law of the interior in $B$ is exactly the free cube law given $a$. For any bounded test $A$ in $C$,
$$
\mathbb E_B(A h_g)=\mathbb E_C(A g_C),\qquad
\mathbb E_C g_C=0,\qquad \mathbb E_C |g_C|\le1.
$$
In fact, writing $q=d\mu_{\rm tor}/d\mu_C$, one has
$$
\int |g_C/q|^2\,d\mu_{\rm tor}\le1 .
$$
For any bounded gauge-invariant function $v$ of $a$, the squared modulus of $\mathbb E_C(vg_C)$ is at most the connected link-reflected correlation of $v$, hence at most $\operatorname{Var}_{\rm tor}v$ by Cauchy–Schwarz. Duality gives the bound since $g_C/q$ is gauge invariant. In particular the contribution of a set $E$ of face fields to the absolute integral is at most $\sqrt{\mu_{\rm tor}(E)}$.

For the bounded $F=H_{r,l}$ there is also a single explicit test. Set $c=\mathbb E_{\rm tor}F$ and
$$
h_F(b)=D^{-1}\overline{(\mathscr K f_{F-c})(b)}.
$$
Then $\mathbb E_B h_F=0$ and $\mathbb E_B(Fh_F)$ is exactly the connected reflected correlation. Since $|f_{F-c}|\le2\|F\|_\infty f$, its absolute boundary weight is at most $2\|F\|_\infty$ times the torus weight $f(\mathscr K f)/D$. The same domination holds on the entire cylinder by conditioning on $b$, since gluing reweights only its faces. Thus the corresponding $g_C$ satisfies $|g_C|\le 2\|F\|_\infty q$. For $m_C(a)=\mathbb E_C[F\mid a]$ we get
$$
0\le\mathbb E_B(Fh_F)
\le 2\|F\|_\infty\inf_{z\in\mathbb C}
              \int |m_C(a)-z|\,d\mu_{\rm tor}(a).
$$
Indeed $g_C$ has mean zero, so one can subtract $z$ inside $\mathbb E_C(m_Cg_C)$. It suffices for the last integral to tend to zero at arbitrarily fine fixed $r$ since $\|H_{r,l}\|_\infty\le C_r$ independently of the cutoff, period and $l$.

The [box consistency estimate](FREE_BOUNDARY_CONDITION.tex#L501) compares coefficients at the reference field. The [wall estimate](FREE_BOUNDARY_CONDITION.tex#L445) controls [the change of the effective action](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23393) between a background and the identity. Neither estimates the covariance over the backgrounds left at the stop. The induced test is supported on the faces, whereas [the box theorem for loop insertions](FREE_BOUNDARY_CONDITION.tex#L479) requires a positive wall distance. [Chatterjee, (7.2) and Lemma 7.1](https://arxiv.org/pdf/2006.16229#page=18) differentiates the conditional expectation at a boundary link. The ensuing estimate uses decay under arbitrary boundary conditions as a [hypothesis](https://arxiv.org/pdf/2006.16229#page=7).


## Loss of boundary dependence through one layer

Use the original torus probability at spacing $h$. Centre nested lattice cubes $C_n$ of site radius $n$ at the insertion, stopping before they wrap. Write $a_n$ for all the links in their faces. Take a bounded gauge-invariant $F$ strictly inside the first cube and centre it at its torus mean. Set
$$
m_n=\mathbb E_{\rm tor}(F\mid a_n),\qquad v_n=\mathbb E_{\rm tor}|m_n|^2.
$$
By the plaquette decomposition $m_n$ is the conditional mean in the free cube. It is also the conditional mean given the whole exterior including the faces. In particular $m_{n+1}=\mathbb E_{\rm tor}(m_n\mid a_{n+1})$ by conditioning on the nested exteriors. This variance is the point-to-set correlation of [Montanari and Semerjian, Section 3, equation (14)](https://arxiv.org/pdf/cond-mat/0603018#page=6) for a fixed real test, extended from one spin to a bounded local observable. Their Theorem 1 relates correlation length and relaxation time for finite spin spaces.

Let $c$ comprise the links directed from $C_n$ to its complement. Form an array $x$ by listing each oriented face link of $a_n$ once for each outward normal of a face containing the link, taking one orientation per unoriented link. Form $y$ by using the corresponding link of $a_{n+1}$ translated one step outwards, transported back at both ends along $c$. Under a site gauge transformation each matching pair has the same left and right unitary actions. With the real metric $\langle A,B\rangle=\operatorname{Re}\operatorname{tr}(A^*B)$ summed over the array and $\tau=g_0^2$, the [Wilson weight](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84) factors as
$$
d\mathbb P=Z^{-1}d\alpha(U)\,p_\tau(x,y)\,d\beta(V).
$$
Here $U$ consists of the links in $C_n$, $\alpha$ is the free cube weight with Haar measure, $V$ consists of the other links including $c$, and $p_t$ is the Euclidean heat kernel of $\Delta/2$ on the real space of complex matrix arrays. The measure $\beta$ includes the Haar measures and all plaquette weights involving no link of $U$. Indeed each plaquette leaving the cube that uses an inner link has one inner side, two crossing sides and the opposite outer side. Its action is half the squared chord distance of the two entries. A plaquette touching just one inner vertex contributes to $\beta$. The heat kernel prefactor is absorbed in $Z$. No gauge fixing at prescribed face values enters the identity.

Split $p_\tau$ at $0<t<\tau$ and call the intermediate array $z$. Put
$$
A_t(z)=\int p_t(x,z)\,d\alpha,\quad
B_t(z)=\int p_{\tau-t}(z,y)\,d\beta,\quad
u_t(z)=\frac{\int F p_t(x,z)\,d\alpha}{A_t(z)},\qquad
d\pi_t=Z^{-1}A_t B_t\,dz.
$$
Thus $u_t$ is the invariant conditional mean given $z$. Put $v(t)=\int |u_t|^2\,d\pi_t$. We have
$$
-v'(t)=\int|\nabla u_t|^2\,d\pi_t,\qquad
v_n-v_{n+1}
=\int_0^\tau\!\int|\nabla u_t|^2\,d\pi_t\,dt
 +\mathbb E_{\rm tor}\big|\mathbb E_{\rm tor}(F\mid y)-m_{n+1}\big|^2 .
\tag{5}
$$
Indeed $A_t$ and $A_tu_t$ solve the forward heat equation and $B_t$ solves the backward equation. The product rule gives
$(\partial_t-\Delta/2)(A_t|u_t|^2)=-A_t|\nabla u_t|^2$.
Integrate against $B_t/Z$. On closed interior time intervals Gaussian tails justify both integrations by parts, since the endpoints are bounded and derivatives of the normalised mean up to order two are bounded by differentiating the Gaussian ratios.

Conditionally on $x,y$, the array $z$ has mean $(1-t/\tau)x+(t/\tau)y$ and covariance $t(\tau-t)I/\tau$. At zero it converges to $x$, which determines $a_n$. Given $x$, $F$ and $z$ are conditionally independent. Hence $v(t)\le v_n$, while testing against continuous approximations of $m_n(x)$ in $L^2$ gives the opposite limiting inequality. At the other end $u_t$ converges at $y$ to $\mathbb E_{\rm tor}(F\mid y)$ by continuity of the Gaussian integrals and bounded convergence. This is also the conditional mean given all of $V$, since the only factor coupling $V$ to $U$ depends on $V$ through $y$. In particular its conditional mean given $a_{n+1}$ equals $m_{n+1}$. This proves (5).

Only relative rotations at intersections of faces can enter the last variance in (5). Given the next face links, apply an independent group element at each old boundary vertex simultaneously to the tails of all its outward links. This conjugates the array $y$ by the endpoint actions, leaving $\int F p_\tau(x,y)\,d\alpha$ and the corresponding integral without $F$ unchanged by the same transformation in $C_n$. At each vertex choose one outward link and set it to identity this way. At a vertex on just one face no freedom remains. At a vertex on several faces the remaining variables are the relative products of those links. This change concerns the ratio as a function of $y$ and asserts no independence of the remaining variables.

For $n_0<n_1$ the sum of the integrated squared gradients over $n_0\le n<n_1$ is therefore at most $v_{n_0}-v_{n_1}$. There is no factor counting face links. A bound $\operatorname{Var}_{\pi_t}u_t\le C n\tau\int|\nabla u_t|^2\,d\pi_t$ on the middle half of each time interval would imply $v_{n_1}\le (n_0/n_1)^{1/(2C)} v_{n_0}$ by integrating the logarithmic derivative and using $v(\tau-)\ge v_{n+1}$. For the local insertion $H_{r,l}$ the first radius can be of fixed physical size, with $v_{n_0}\le C_r$, so this bound uniform in the containing torus and cutoff would give the required decay.

The Gaussian conditional variance itself can be removed. Define $M_t=(1-t/\tau)x+(t/\tau)y$ and let $G_t$ be independent centred Gaussian noise of covariance $t(\tau-t)I/\tau$. The Gaussian Poincaré inequality gives
$$
0\le v(t)-\operatorname{Var}_{\rm tor}\!\left(\mathbb E_{G_t}u_t(M_t+G_t)\right)
 \le \frac{t(\tau-t)}{\tau}\int|\nabla u_t|^2\,d\pi_t .
$$
The variance over the random centres remains. The wall variation estimate is for the effective action at a given field and supplies no bound for this variance.

### The same estimate for an average in the interior

The full cost in (5), including the intersections of the faces, can be made small on an arbitrary range of radii without assuming clustering. Use
$$
F=\frac{1}{m^4}\sum_{i\in I_m}\tau_{2bi}H_r
   -\mathbb E_{\rm tor}\left(\frac{1}{m^4}\sum_{i\in I_m}\tau_{2bi}H_r\right),
\qquad
\epsilon_{r,m}=C\eta^r+C m^{-2}+C_r m^{-4}.
$$
Take any fixed physical radii $4mb\le R<S$, and $n_0=\lceil R/h\rceil$, $n_1=\lceil S/h\rceil$. Centre the cubes at a site near the centre of this array. All statements below use the cutoff limit followed by the period limit with these parameters fixed.

The comparisons (3)–(4) give $\mathbb E_{\rm tor}|F|^2\le a_X+\epsilon_{r,m}+o(1)$ by the same distinct-cell sum as in (1), now directly for the local tests. Place a second array outside $C_{n_1}$, using the time-reflected lists $\theta X$ within its cells and an even cell shift in time large enough that every pair across the arrays is at distance at least $2S$. Centre its average $F'$ in the same way. Its second moment has the same upper bound, while
$$
\operatorname{Re}\mathbb E_{\rm tor}(\overline{F'}F)\ge a_X-\epsilon_{r,m}-o(1)
$$
by the separated estimate and (3)–(4), enlarging $C$ once. Since $F'$ is exterior, replacing $F$ by $m_{n_1}$ preserves this pairing. Thus $v_{n_1}\ge a_X-3\epsilon_{r,m}-o(1)$ by $\mathbb E|m_{n_1}-F'|^2\ge0$. In particular
$$
\limsup_{k\to\infty}\limsup_{j\to\infty}
\sum_{n=n_0}^{n_1-1}
\left(\int_0^\tau\!\int |\nabla u_t|^2\,d\pi_t\,dt
   +\mathbb E_{\rm tor}\big|\mathbb E_{\rm tor}(F\mid y)-m_{n+1}\big|^2\right)
\le4\epsilon_{r,m}.
$$
The bound is independent of $S$ after the two limits. If $a_X>0$, taking $r$ large and then $m$ large gives nonvanishing variance on every intermediate face with arbitrarily small total loss. Controlling this common part of the conditional means is the unresolved step.

### Averaging the gradients in an annulus

To average (5) over the annulus, for $n_0\le n<n_1$ use the Gaussian averages $W_{n,t}=\mathbb E_{G_t}u_t(M_t+G_t)$ on the original field. Write $D$ for the product group gradient and $\mu$ for the Wilson law. Set $d=n_1-n_0$ and
$$
W=\frac1{d\tau}\sum_{n=n_0}^{n_1-1}\int_0^\tau W_{n,t}\,dt.
$$
Each $W_{n,t}$ has mean zero and $\langle F,W_{n,t}\rangle_\mu=v(t)$ by conditioning on $z$. Also $\mathbb E_\mu|F-W_{n,t}|^2\le\|F\|_2^2-v(t)$ by conditional Jensen. Thus for $F\ne0$
$$
\operatorname{Var}_\mu W\ge \frac{v_{n_1}^2}{\|F\|_2^2},\qquad
\|F-W\|_2^2\le \|F\|_2^2-v_{n_1},
\qquad
\tau d^2\,\mathbb E_\mu|DW|^2\le C(v_{n_0}-v_{n_1}).
\tag{6}
$$
For the gradient bound, each derivative of $M_t$ involves only a bounded number of matrix entries and each entry uses at most three links. Unitarity, the chain rule and Jensen give $\mathbb E_\mu|DW_{n,t}|^2\le C\int|\nabla u_t|^2\,d\pi_t$. A link occurs in at most two successive layers. Apply Cauchy–Schwarz in $t$, sum over links using this multiplicity and apply (5). Integrating first away from the endpoints and taking the limit in the first Sobolev norm is justified by the integrated gradient bound.

In particular a nonzero $a_X$ forces bounded gauge-invariant functions of the annular links alone with variance bounded below and arbitrarily small $\tau d^2$ times their Dirichlet energy. Indeed take $S=2R$ and $R=4mb$ above. In the ordered upper limit, both $\|F-W\|_2^2$ and $\tau d^2\mathbb E_\mu|DW|^2$ are bounded by $C'\epsilon_{r,m}$. Choose $r$ large, then $m$ large before the cutoff and volume limits. A bound by $C\tau d^2$ for the Poincaré constant of the **marginal** on these annuli would suffice. A bound with the fields on the other links fixed only estimates the fluctuation about the conditional mean. In fact $F$ itself is measurable off the annulus, so
$$
\mathbb E_\mu\big|\mathbb E_\mu(W\mid\text{off the annulus})\big|^2
 \ge v_{n_1}^2/\|F\|_2^2.
$$
Thus in the case to be ruled out the missing variance is already present in that conditional mean.

One can take a fixed supremum bound independent of $r,m$. Expand $\mathbb E_\mu|F|^4$. For distinct cells the four-test bound (4) and (3) cost a fixed constant, also after centring by the bounded means. At most $6m^{12}$ ordered quadruples have repeated indices, so their contribution after division by $m^{16}$ is at most $C_r m^{-4}$. Hence $\mathbb E_\mu|F|^4\le C+C_r m^{-4}$ in the ordered upper limit. Conditional Jensen twice and averaging give the same bound for $W$. Clip $W$ by metric projection to a disc of radius $B$. This costs at most $\|W\|_4^2/B$ in $L^2$ and cannot increase the gradient norm. If $a_X>0$, choose $B$ so the cost is below $\sqrt{a_X}/4$ for $C_r m^{-4}\le1$. Then let $r\to\infty$ with $m$ sufficiently large at each $r$, always after the cutoff and volume limits. The clipped functions retain a strictly positive variance while their scaled energy tends to zero. Thus it suffices to exclude such bounded functions, even without a linear variance bound.

### Curvature at the wall and in the interior

Pointwise convexity fails for the actual face law. The endpoint arrays have constant squared norm. At $z=0$ the negative log density of $\pi_t$ has Hessian
$$
(t^{-1}+(\tau-t)^{-1})I
 -t^{-2}\operatorname{Cov}_{\alpha}(x)
 -(\tau-t)^{-2}\operatorname{Cov}_{\beta}(y),
$$
with the measures normalised separately. A single entry of $x$ has Haar law by independent gauge transformations at its two endpoints in the free box. Take a unit direction $w$ in that entry with positive Haar variance. At $t=\tau/2$ the quadratic form on $w$ is negative for all sufficiently small $\tau$, uniformly in $n$. It stays negative at $z=\epsilon w$ for sufficiently small positive $\epsilon$ at each fixed volume and cutoff. There $w$ is proportional to the gradient of the invariant squared norm of the entry. Thus discarding gauge directions cannot give a uniform convexity bound.

There is also a bulk obstruction at arbitrarily small plaquette defects. Choose a Lie subalgebra $\mathfrak{su}(2)$ with generators $X,Y$ corresponding to two orthogonal imaginary unit quaternions. To see existence, maximise $\|[X_0,Y_0]\|=\lambda>0$ on orthonormal pairs. With $Z_0=[X_0,Y_0]/\lambda$, invariance and stationarity in the two arguments give $[Y_0,Z_0]=\lambda X_0$ and $[Z_0,X_0]=\lambda Y_0$. Rescale all three by $2/\lambda$.

On a large cube put $U_1=e^{sX},U_2=e^{sY},U_3=U_4=1$ with small $s>0$. The variation $U_1=e^{(s+v)X}$, $U_2=e^{(s-v)Y}$ is a product geodesic and has zero covariant divergence on the constant region. Each $12$ plaquette has action $\psi(\sin^2(s+v)\sin^2(s-v))$ where $\psi(0)=0$ and $\psi'(0)>0$. Indeed the commutator of the two quaternions has real part $1-2\sin^2(s+v)\sin^2(s-v)$, and the Wilson trace on the subgroup is an even class function of the angle with nondegenerate quadratic term in the action. The second derivative at $v=0$ is $-4\psi'(\sin^4 s)\sin^2 s<0$.

This direction can be realised in the interior by a gradient of closed loop observables. Sum the difference of the $2$ by $1$ and $1$ by $2$ rectangle actions in the $12$ plane over all translates in a smaller cube, using $\|\log U(\partial R)\|^2$ near the identity with a smooth invariant cutoff. Its gradient lies in the subalgebra since each logarithm and its transports lie there. Away from the edge of the summation region the gradient is constant on each link type. Compute it by varying the two constant links independently. For orthogonal axes and small angles $a,b$ the summand is
$$
f(\sin^2(2a)\sin^2 b)-f(\sin^2 a\sin^2(2b)),\qquad
f(u)=4\|X\|^2\arcsin^2\sqrt u.
$$
For general unit axes the arguments acquire a factor equal to the squared sine of their angle, so angular derivatives vanish at orthogonality. At $a=b=s$ the two radial derivatives are opposite, the first equal to $-4 f'(\sin^2(2s)\sin^2 s)\sin^4 s\sin(2s)$. Thus the interior gradient is a nonzero multiple of the variation above. For fixed $s$ the Hessian contribution from the edge of a summation cube of side $d$ is $O_s(d^3)$ against a negative term of order $d^4$. The gradient vanishes near the exterior wall. The field can be set to the identity outside the larger cube with all defects $O(s)$. This proves the sign failure for gauge-invariant gradients even with the exterior fixed.

## Observations on a fixed separating layer

Let $N=2L^{K+s_k}$ be the torus side in lattice units, $\tau=g_0^2$, $\beta=1/\tau$, and $s_p=1-\operatorname{Re}\operatorname{tr}U(\partial p)$. We first bound $\log[Z(\beta/2)/Z(\beta)]$ for the Wilson partition function. Fix a spanning tree to identity, which preserves the remaining Haar integrations by gauge invariance. Restrict the $3N^4+1$ remaining links to a ball of radius $\sqrt\tau$ at identity. Every plaquette costs bounded exponent there, so for $d=\dim G$,
$$
 Z(\beta)\ge e^{-CN^4}\tau^{d(3N^4+1)/2},\qquad
 Z(\beta/2)\le (C\tau^{d/2})^{3(N-1)N^3}.
$$
For the second bound keep just the temporal plaquettes between consecutive layers without the wrap. At fixed temporal links integrate the spatial links backwards, one layer at a time. Each integral is $\int e^{-(1-\operatorname{Re}\operatorname{tr}g)/(2\tau)}\,dg\le C\tau^{d/2}$ by the nondegenerate minimum at identity. Hence $\log[Z(\beta/2)/Z(\beta)]\le CN^4$. Here $\log(1/\tau)\le N$ at late cutoffs.

For a set $E$ of $J$ positive links let $\mathfrak X=(U_e)_{e\in E}$ in the real matrix metric of the Wilson action. Observe $Y_t=t\mathfrak X+\sqrt t\,G$ with independent standard Gaussian $G$. Given $Y_t=h$ the posterior $\mu_h$ has density proportional to $\exp\langle h,\mathfrak X\rangle$ relative to the Wilson law since $\|\mathfrak X\|^2=J$. For comparison the [multiscale criterion of Bauerschmidt, Bodineau and Dagallier](https://arxiv.org/pdf/2307.07619v2#page=29) requires uniform bounds on tilted covariances. Here we can integrate directly over the tilts. For any bounded complex observable $F$ at fixed cutoff,
$$
 \operatorname{Var}\big(\mathbb E[F\mid Y_s]\big)
 =\int_0^s\mathbb E\|\operatorname{Cov}_{\mu_{Y_t}}(F,\mathfrak X)\|^2\,dt .
\tag{7}
$$
Indeed put $B(t,h)=\mathbb E\exp(\langle h,\mathfrak X\rangle-tJ/2)$ and define $A(t,h)$ by inserting $F$. Both solve the backward heat equation. The law of $Y_t$ is $B$ times the centred Gaussian density of variance $t$, and $\nabla(A/B)$ is the posterior covariance. Applying $\partial_t+\Delta/2$ to $|A|^2/B$ gives $B|\nabla(A/B)|^2$. Integrate against the Gaussian and use $A(0,0)=\mathbb EF$. At finite cutoff Gaussian tails justify the differentiations.

### A separating layer of observed links

Take a cube strictly between two fixed cells and observe the links $E$ in a layer of thickness $\lceil\beta^3\rceil$ lattice units along its faces. The physical thickness tends to zero. Write $I,O$ for the links inside and outside this layer, and join links sharing a plaquette. The distance from $I$ to $O$ is at least $c\beta^3$, and $J=|E|\asymp h_K^{-3}\beta^3$, with $\log J=O(\beta)$ at fixed physical geometry. For real observables $F_1,F_2$ bounded by one on $I,O$, respectively, take $s=A\sqrt{\beta\log\beta}$ with $A$ sufficiently large and fixed. Then
$$
 \mathbb E|\operatorname{Cov}(F_1,F_2\mid Y_s)|=o(1).
\tag{8}
$$

**A positive decomposition.** Given the observations take anchors $a_e$ nearest in the group to $Y_{s,e}/s$. Use the product charts $U_e=a_e\exp B_e$, $|B_e|<r$, where $\delta=c_0s/\beta$ and $r^2=c_1\delta$. Choose $c_0$ small, then $c_1$ small. Mark an observed link if the distance of its observation divided by $s$ to the group exceeds $r$ or its field is outside the chart. On unmarked links the nearest projection is unique at large cutoff and the chart balls are invariant under changes of frame.

For a plaquette with all four links observed and unmarked write $U(\partial p)-1=\ell_p+R$, with $\ell_p$ the affine Taylor polynomial at zero and $R$ the Taylor remainder. We have $|R|\le Cr^2$, $|DR|\le Cr$, $|D^2R|\le C$. Replace $s_p=\tfrac12|\ell_p+R|^2$ by
$$
 \widetilde s_p=\tfrac12(|\ell_p|^2+|R|^2)
 +\chi(|\ell_p|/\delta)\langle \ell_p,R\rangle
 +C_1 r^2\delta\,\eta(|\ell_p|/\delta).
$$
Use a smooth cutoff $\chi$ equal to one through 2 and zero from 3, and a smooth convex nondecreasing $\eta$ vanishing through 1, at least $t$ for $t\ge2$, with bounded second derivative. Such an $\eta$ is obtained by twice integrating a sufficiently large nonnegative bump in $(1,2)$. For large fixed $C_1$ the last term covers the omitted cross term. Thus $\widetilde s_p\ge s_p$ with equality for $|U(\partial p)-1|\le\delta/2$. All operations respect conjugation at the base point.

The Hessian is bounded above by $C$ and below by $-C\delta$. Indeed in direction $v$ the cross term costs at most
$$
 C\big((r^2/\delta)|D\ell_p v|^2+r|D\ell_p v||v|+\delta |v|^2\big)
$$
by differentiation on $|\ell_p|\le3\delta$. Absorb the first two contributions into $|D\ell_p v|^2$ and $Cr^2|v|^2$. The Hessian of the last term is positive semidefinite and bounded by $Cr^2/\delta$, and that of $|R|^2/2$ is $O(r^2)$.

Split the plaquette weight into $e^{-\beta\widetilde s_p}$ and its nonnegative remainder, marking the latter choice. Leave all other plaquette weights unchanged. This is an exact decomposition at fixed observations. In a region where all incident plaquettes use the first choice, the negative log density of the chart variables is, up to constants,
$$
 V=\beta\sum_p\widetilde s_p+
 \frac{s}{2}\sum_e |U_e-Y_{s,e}/s|^2-\sum_e\log j(B_e),
$$
with $j$ the Haar density in exponential coordinates. The observation Hessian is at least $s/2$ on these balls by continuity from the anchor. Since each link occurs in six plaquettes, $D^2V\ge (s/4)\mathrm{Id}$ by the choices of $c_0,c_1$. Distinct link blocks of the Hessian vanish off neighbours and have norm at most $C\beta$.

**Cost of the exceptional set.** Draw two independent samples of the field and the marks given $Y_s$. Let $D$ be the union of marked links and links of marked plaquettes of both copies. For any $q$ specified distinct observed links,
$$
 \mathbb P(\text{all }q\text{ links belong to }D)
       \le (C e^{-c s^2/\beta})^q .
$$
Indeed in either sample the joint marginal with the observations is the original Gaussian experiment. A marked link requires $|G_e|\ge c r\sqrt s$, giving the product bound on specified links. A marked plaquette requires $s_p\ge\delta^2/8$. Among any $l$ specified plaquettes one can select at least $l/(6(2L)^4)$ of one orientation with base points congruent modulo $2L$. After translation these lie strictly inside distinct cells of side $L$, at even shifts. Apply the unshortened chessboard inequality from (4) to their factors $e^{\beta s_p/2}$, filling the empty cells with one. For the full reflected product the expectation is bounded by $Z(\beta/2)/Z(\beta)$, so taking the root of order $(N/L)^4$ costs at most a constant per selected plaquette. This gives $(C e^{-c\beta\delta^2})^l$ after reducing $c$. For each specified link choose its witnessing mark and copy in at most fourteen ways. Each mark covers at most four links. Keep a most numerous type and copy among the distinct witnesses, so at least $q/16$ remain. This proves the estimate without assuming independence across copies after averaging the observations.

**A common separating region.** Put $w=\lceil\beta^2\rceil$. Adjoin to $I$ all links of $D$ reachable from $I$ through $D$ by jumps of at most $w+4$ and call the result $I_*$. Except on an event of probability $o(1)$, $I_*$ has distance greater than $w+4$ from $O$. Otherwise a simple chain of at least $c\beta$ links of $D$ is required. At length $q$ the union bound costs at most $J(Cw^4 e^{-cs^2/\beta})^q$, by polynomial growth of the link graph. The sum tends to zero for $A$ large since $\log J=O(\beta)$. On the remaining event take
$$
 P=\{e\, |\,2\le\operatorname{dist}(e,I_*)\le w+1\}.
$$
Every link of $P$ and all its neighbours are observed and outside $D$. The inner and outer boundaries of $P$ have distance at least $w-1$. Every plaquette incident to $P$ uses $\widetilde s_p$ in both copies.

**Decay within the region.** Fix the adjacent fields in their balls. For the single-copy chart measure on $P$, functions $A_1,A_2$ of the inner and outer boundaries obey
$$
 |\operatorname{Cov}(A_1,A_2)|
 \le \frac C s e^{-c s(w-1)/\beta}
           \|\nabla A_1\|_2\|\nabla A_2\|_2 .
$$
Here gradients are in chart coordinates. For clarity let $\mathcal L=-\Delta+\nabla V\cdot\nabla$ with Neumann conditions and solve $\mathcal L u=A_1-\mathbb E A_1$. At fixed finite dimension the density is bounded above and below on the product and the mean-zero weak solution exists by the ordinary Poincaré inequality. Give link $e$ weight $W_e=\exp(\lambda\operatorname{dist}(e,\operatorname{supp}A_1))$, acting by a scalar on its coordinates. Differentiating the equation and integrating by parts gives
$$
 \langle W\nabla A_1,W\nabla u\rangle
 \ge\langle W\nabla u, W(D^2V)W^{-1}W\nabla u\rangle .
$$
The omitted terms are squared derivatives and the second fundamental form of each ball applied to the tangential gradient with weight $W_e^2$. Derivatives in other blocks have zero normal derivative at this face. For the weak solution expand in products of Neumann Laplacian eigenfunctions on the balls. Since $-\Delta u=A_1-\mathbb E A_1-\nabla V\cdot\nabla u$ is in $L^2$, the partial sums converge in the Laplacian graph norm. They converge in $H^2$ by integration by parts on the product, which gives $\|\nabla^2 v\|_2\le\|\Delta v\|_2$ for these sums in Lebesgue measure by the same boundary sign. In the displayed inequality for a sum $v$ write the left side as $\langle\mathcal L v,\nabla^*W^2\nabla v\rangle$ with weighted-measure adjoint. This passes to the limit and gives the asserted inequality.

Conjugation changes the Hessian by at most $C\beta\lambda$ in operator norm, by the row and column sums of the off-diagonal changes. Take $\lambda=c s/\beta$ with $c$ small. Then $\|W\nabla u\|_2\le(8/s)\|\nabla A_1\|_2$. Pairing $\nabla u$ with $\nabla A_2$ proves the estimate.

**Exchange.** Write $Z(a,b)$ for the integral over $P$ at fixed inner and outer neighbours $a,b$, including just the terms incident to $P$. Interpolate between two choices of each by straight segments in their charts. No plaquette sees both boundaries, so the mixed derivative of $\log Z$ is the covariance of the two derivatives of the log weight. Their gradient norms are bounded by $C\beta\sqrt J$ by bounded incidence and the local Hessian bound. Integration gives
$$
 \left|\log\frac{Z(a,b)Z(a',b')}{Z(a',b)Z(a,b')}\right|
 \le C J\beta^2 s^{-1}e^{-c s(w-1)/\beta}=o(1).
$$
The modified weight is used on the whole product of balls, even where the second choice in the split would also have been possible.

Condition only on the observations and the union $D$. Exchange the configurations and marks at distance at most one from $I_*$ between the two copies, including plaquette marks wholly on this side. This preserves $D$, hence $P$. Every factor not incident to $P$ is preserved in the product, since it belongs to one side. In summing the flags at fixed $D$, links of $P$ are restricted only to their balls and all incident plaquette flags are fixed to the first choice. Thus after integration over $P$ the only change is the ratio just bounded. The product $(F_1-F'_1)(F_2-F'_2)$ changes sign under this exchange. Its conditional expectation before fixing $D$ is twice the conditional covariance for real tests, by independence given the observations. Pairing the exchanged terms, then bounding the discarded event by its probability times four, proves (8). Indeed the ratio error costs at most $C J\beta^2 s^{-1}e^{-c s(w-1)/\beta}$ and the chain event costs at most $J e^{-c\beta\log\beta}$ for sufficiently large $A$.

### Perturbations supported near a wall

We use the scalar iteration to control the observations at the lower endpoint of (10). Keep the physical period fixed during the cutoff limit. Use the straight history of [Section U.5](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6149) and choose $3<\rho<4$ before choosing $M$. On a layer of at most $B$ lattice spacings along the faces of a fixed cube let $h_e$ be real matrix sources of norm at most $\lambda$. For sufficiently small $\epsilon_M$ suppose
$$
 \lambda^4 B^{4-\rho}\le\epsilon_M .
$$
Under the density proportional to $\exp\sum_e\langle h_e,U_e\rangle$, the expectation of a bounded invariant test of the retained field at any fixed sufficiently fine physical grid differs from its original expectation by $o(1)$ times the supremum norm. Both runs use the original physical kernels. The claim concerns gauge-invariant tests because the first step is to integrate the source over the gauge group.

**Initial coefficients.** Integrate $\prod_e(1+b_e)$ over independent Haar frames, now using $b_e=\exp\langle h_e,U_e^g\rangle-1$. Group selected edges by connected components. The integral of a component with $l$ edges has norm at most $(C\lambda)^l$ on the fixed complex link charts, using the inverse for the analytic extension of adjoints. Components are incompatible at shared sites. The logarithm is a sum of connected records with an exponentially weighted incident bound $O(\lambda)$. Group components with the same vertex set, labelling sites by unit grid cubes. The sum of moduli at size $l$ through a given site is at most $(C\lambda)^l$ by a doubled edge traversal. A connected vertex set met by $l$ edges has at most $l+1$ sites and tree length at most $l$. Hence at a sufficiently small fixed source radius, even with an extra $e^{C_*l}$ for any prescribed fixed $C_*$, the grouped activity majorants satisfy [the Core criterion](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L11711), including its factor $e^{-5\kappa}$. Use the sum of absolute monomials before grouping, so the bound applies also after centring. Each record is invariant. A forest contributes only a constant by Haar integration at the leaves. Any cluster left after subtracting its value at identity has at least four edges counted with multiplicity. Rescaling the activity majorants down from the fixed radius gives incident bound $C\lambda^4$. The subtracted constant is kept as an overall factor until normalisation.

**A norm on the finite quotient.** For each record use one root in its determining support. In the [norms of the scalar iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6192) replace the sum at a density root by
$$
 \sup_{y,\,l\ge1}l^{-\rho}
 \sum_{\mathrm{root}(A)\in Q_l(y),I}
           b_{A,I}\exp(k|A|+\nu|I|).
$$
Here $y$ ranges over all sites, $Q_l(y)$ is the periodic cube of radius $l$, and $\nu$ is zero for the ordinary records and the stored failure price for the others. The norm controls incidence at a smaller exponent by summing the polynomial number of roots within each support diameter. Initially the number of possible roots near a wall in $Q_l$ is at most $C\min(l^4,B l^3)$, which gives $C\lambda^4 B^{4-\rho}$.

We give the changes to the scalar induction. Evolve the difference on the actual quotient. Leave the classical coordinates, masks, switch and vacuum of the original run fixed. Keep a separate overall constant for the perturbation. Store each ordinary difference record centred at identity, assigning its constant to that factor, and require only the total at each regularity level to be independent of the auxiliary arguments on passing fields. No quadratic coefficient is removed from this difference.

**Deterministic part.** In [the deterministic substitution](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6287) the top estimate for a single centred record of size $l$ before counting roots is $C(1+l)^p b_A M^{-4}$. At the top level centre each record again **after** [smoothing and Taylor correction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6332). The sum of these new constants is zero. Indeed at identity every auxiliary array in the convolution is admissible. Integrating the weak identity with a common random auxiliary link at all its occurrences preserves the sum, and varying the convolution centres gives the same identity for the derivative corrections. The smoothed constant need not equal the old constant term by term. Convolution has norm one at order zero, so the extra centring costs at most a factor two before applying the patch gates. For $l\le\sqrt M$ the corrected polynomial now has zero constant part and zero linear part by invariance under constant conjugations. Its quadratic term in tree gauge costs $C(1+l)^p b_A M^{-4}$ since the link logs are $O((1+l)^2 M^{-2})$ there. The difference between gauges through order five and the Taylor remainder cost $C(1+l)^p b_A M^{-6}$ by [the same estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6355). For longer supports the spare exponential pays for $M^4$. Use the projected old root for every output of this substitution. The preimage of $Q_l$ is contained in $Q_{C M l}$ and the [block expansion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6311) has bounded top prefactor. Thus the top norm costs at most $C M^{\rho-4}$, less than $1/8$ by choice of $M$. The other levels have finite costs at this fixed $M$. Use the decreasing weights of [the scalar iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6420) to make each upward shift cost at most $1/8$.

For exact matching use [the auxiliary-centre interpolation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6374). On the finite quotient distinguish one actual link, using the same argument at all its occurrences. Its rooted difference vanishes on passing arrays by varying just that argument in the weak identity. The fold needed here can be made on the same quotient. In each coordinate keep the interval of the folding cube and map the complementary arc back along the interval, filling the excess length by two-step reversals. This is possible since the periods are even and can be taken larger than four times the fixed folding diameter. The coefficients stay at their original sites. Only the fields and auxiliary arguments are folded. The link at which an auxiliary derivative is distinguished is evaluated with the folded arguments after differentiation. In particular its other reflected images are not varied with it. This gives a passing array when the cube passes and preserves the local reading there. The [folding split](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6402) therefore applies without translation invariance of the coefficients. Terms escaping the fold carry its radius in their support. Moving a root a distance $j$ in a connected support costs at most $(1+j)^\rho$ in the new norm, paid from the spare exponent. Choose the folding radius after the level weights to make the returning tails cost at most $1/8$. The folded sum on a failing cube is assigned to a failure there. The deterministic shift including tails has norm at most $1/4$.

**Terms from integration and failures.** Keep the same classical action, determinant and prescribed adjustments of the base run. The field-independent integration constants agree. For the rest use the [raw differential bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6215) on the quotient, keeping the original finite corrections in the base input. The difference of the ordinary remainders costs $C_M X^{-1/8}$ times the difference norm and that of the labelled terms costs $C_M e^{-c_M X}$ at the enlarged price. Here $X$ denotes the strength of the current step. To justify the change of norm, split an input direction according to its root and apply the differential bound to each part. Every dependent output record contains the projection of that root in its determining support, up to a bounded enlargement, by [the support convention](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6149). Keep it there also in numerical terms. The incident bound at that cell sums the costs of all such records. Roots within $j$ output cells of $Q_l$ cost at most $C_M(l+j+1)^\rho$ times the input norm, and roots farther than $j$ from the output root require a support of size at least $c j$. Summing in $j$ with the spare exponent gives the asserted bounds. This argument uses a fixed Cauchy margin, since the new norm controls the original input incidence. Subtract ordinary constants at identity and put the new ordinary remainder at level zero.

Use [the exact failure compensation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6554) also for the changed deterministic assignments. Their difference has both incidence bounds there with a factor $C_M$ times the input difference. Differentiating the compensation either distinguishes an incoming labelled coefficient or attaches one such assignment to a label. For the latter sum use the spare price for the number of choices of label and the connected support for the root displacement as above. The [switch cost](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6589) is common. The price reserve therefore retains an exponential gain on the labelled difference. These comparisons also apply to the original quotient corrections, since the entire coefficient at each label is compensated. The total on passing fields at each shifted level is independent of the auxiliary variables by the old identity. The same holds for the remaining ordinary difference by subtraction from the two actual log densities there. The exact input densities are positive and all choices are real on the real slice.

Taking $M$ large and then the strength floor sufficiently high, the difference contracts by $1/2$ per ordinary step in the sum of the weighted level norms and the labelled norm. After rescaling the input radius by a fixed factor, the combined first step costs a fixed $C_M$, allowed in $\epsilon_M$. The original strength history reaches every sufficiently fine fixed compatible grid by [Section U.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7941). At such a grid the number of steps tends to infinity while the terminal volume is fixed. Remove the separate overall constant and use the [finite-grid mass bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6657). The exponential and failure polynomial differ by $o(1)$ in absolute integral relative to the reduced mass. Normalising gives the assertion, uniformly in the admissible sources. No volume-uniform estimate of this last integral is required.

### Removing the dependence on the containing period

For fixed wall geometry the comparison may be made on one cube before taking the volume limit. Write $L_A(U)$ for the microscopic exponential averaged over the site gauges, with sources on $A$. Let $A,B$ have positive physical separation $D$ and satisfy the wall bound with room for their sum. At fixed period,
$$
\log\mathbb E(L_A L_B)-\log\mathbb E L_A-\log\mathbb E L_B=o(1).
\tag{9}
$$
The assertion is uniform over the sources. At the input $L_{A\cup B}=L_A L_B$ since the vertex sets are disjoint. In particular the input constants add exactly.

Here is the locality check for later constants. In the calculations with neither, either or both sources keep identical roots, masks, folding choices and kernels. At a root $y$ on grid $i$ of mesh $a_i$ (numbered forwards from the microscopic input), switching on $A$ changes the stored lists and the new constant at that root by at most
$$
 C\min\{2^{-i},C_1^i e^{-\sigma\operatorname{dist}(y,A)/a_i}\}.
$$
The first bound follows by the difference contraction, or by subtracting each run from the source-free run. For the second, propagate the supremum of the rooted sums with the extra factor $e^{\sigma\operatorname{dist}(y,A)/a_i}$. At the input all changed records are rooted in $A$. In a differential term with a distinguished input root $x$, a record of output support size $l$ has
$$
 \operatorname{dist}(y,A)/a_i
 \le \operatorname{dist}(x,A)/a_{i-1}+C_M(1+l).
$$
The spare exponent pays the second term and the polynomial number of possible old roots for small fixed $\sigma$. This uses the same splitting by old root as above. Keep a constant at the root of the record from which it is subtracted. A fixed folding cube costs a fixed factor. At the switch the additional factor $e^{C_M\sigma(1+\log X)^4}$ in the labelled terms is absorbed by the remaining failure price. Thus the cost per step in this second norm is bounded, including for the numerical terms.

The mixed difference of the constants has both estimates, with $A$ and with $B$, by pairing the four runs in the two possible ways. At least one distance is at least $D/2$. Take a small positive power of the second estimate and the complementary power of the first to obtain $C q^i e^{-cD/a_i}$ with $q<1$. For fixed period $S$ the sum is bounded by
$$
 C\sum_i (S/a_i)^4 q^i e^{-cD/a_i}=o(1).
$$
Indeed the factors multiplying $q^i$ are bounded, and tend to zero at each fixed $i$. The four reduced terminal log masses differ by $o(1)$ as already proved, giving (9).

For a fixed array of loop insertions at distance at least $D$ from $A$, the same argument applies to their divisors. In the [marked iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7296) let $d_i$ be the distance between the two divided lists. The contraction there concerns the marked input with scalar lists held fixed. Vary the scalar lists separately on the enlarged coefficient balls, with the classical data, anchors and tests fixed. The [Cauchy bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L6084) and [compensation estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7164) cost at most $C_M$ times the scalar distance. This also bounds the change of an individual divisor factor before summing over bins, by the [normalised trace formula](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7043). Thus $d_{i+1}\le q_0 d_i+C_M 2^{-i}$, $q_0<1$. Since the bare inputs agree, $d_i$ and each log factor difference are $O(q_1^i)$ for $\max(q_0,1/2)<q_1<1$.

For the second bound use [the reduced marked exponents](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L7329), retaining the original support at every fold. Restrict to the preimage of the single bin or adjacent pair. Multiply the sum at each slot by $e^{\sigma\operatorname{dist}(\mathrm{slot},A)/a_i}$. In a differentiated term the old root is either a scalar root or an old slot, and the same displacement inequality applies along the connected support to the selected slot. The spare exponent absorbs the extra weight and the count of roots. The reduced norm therefore grows by at most a fixed factor per step, starting from the scalar change on $A$. Combining the two bounds and summing the $O(1/a_i)$ factors per step gives
$$
 \left|\log\frac{D_{\rm tilted}}{D_{\rm original}}\right|
 \le C\sum_i a_i^{-1} q_2^i e^{-cD/a_i}=o(1),\qquad q_2<1 .
$$
Here the divisors are the auxiliary ones on this quotient. At the fixed stop the marked and scalar lists have vanishing differences, so the two expectations divided by their respective auxiliary divisors differ by $o(1)$. The [short polygon comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L700) bounds the conversion to the original loop normalisations. Only the original expectation is used to fix those numerical factors. Consequently the expectation in the tilted probability with those same factors agrees up to $o(1)$ with the untilted one, including when its limit is zero.

Put the wall strictly inside a fixed cell of side $b_*$, leaving a positive margin. Use $2b_*$ as reference period and divide $L_A$ by its expectation there to obtain $R_A$. On this reference torus (9) gives expectation $1+o(1)$ for every product of a subset of the sixteen reflected copies of $R_A$, by successively adjoining one copy. After expanding the product of $R_A-1$ the constant terms cancel. Its chessboard seminorm on this cell therefore tends to zero. By (4),
$$
 \limsup_{k\to\infty}\limsup_{j\to\infty}
 |\mathbb E_{S_k,K_j}R_A-1|=0 .
$$
For any test in a different cell of bounded chessboard seminorm the same estimate applies with that test multiplying $R_A-1$. If a fixed list lies in the same cell, strictly inside it and a positive distance from the wall, apply (4) to its normalised insertion times $R_A-1$. In the reference array expand only the sixteen differences. With any subset of the sources, (9) gives the same normalising factor up to $o(1)$, and the marked comparison gives the same normalised array expectation up to $o(1)$. The array is bounded and the alternating sum cancels. This proves uniformity in the containing period, with the physical cell and its margins fixed. There is no uniformity in the physical diameter of the wall.

**Small observations.** Fix $0<\epsilon\le1$ and take $\rho=4-\epsilon/4$, $B=\lceil\beta^3\rceil$, $\lambda=\beta^{-3\epsilon/8}$. At $t=\beta^{-1-\epsilon}$ all fields $Y_{t,e}$ have norm at most $\lambda$ except on an event of probability $C J e^{-c\beta^{1+\epsilon/4}}=o(1)$. Here $J$ counts the observed links and $\log J=O(\beta)$ at fixed period. We have $\lambda^4 B^{4-\rho}=O(\beta^{-3\epsilon/4})$.

### The response on a fixed wall

Keep the cube of (8) fixed around the first cell. Measure positions from the common offset of the first cell in (1). Let the entire cube with its observed layer lie strictly to the left of a fixed time plane at $a\in u\mathbb Z$, $a>0$. Place $F_R$, the actual insertion of $\tau_R X$ for a positive-time list $X$, to the right with $R>a$. For fixed $R$ the period is eventually large enough, and the layer stays outside the inner cell by a positive physical margin. The other time face is at half a period from $a$. Write $\Sigma$ for the two faces and set
$$
 Z_R=\mathbb E(F_R\mid\Sigma)-\mathbb EF_R.
$$
By conditional independence, the centred $F_R$ may be replaced by $Z_R$ when paired with any function of the left half and the observations. This holds also in the conditional covariance with such a function, given the observations. The [reflection identity](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4333) gives
$$
 \lim_k\lim_j \|Z_R\|_2^2
 =\|T(R-a)(1-P_\Omega)[X]\|^2 .
$$
It gives the same formula for a difference at $R,R'$ with $T(R-a)-T(R'-a)$ in place of $T(R-a)$.

Use $s_-=\beta^{-1-\epsilon}$ and $s_+=A\sqrt{\beta\log\beta}$. At $s_-$ the conditional mean of $Z_R$ tends to zero in $L^2$. Indeed on the good observation event of the wall estimate, the conditional mean is the difference of the tilted and untilted expectations of $F_R$. It tends uniformly to zero by the divisor comparison at each fixed period. For exceptional observations the squared integral is at most $\|Z_R\|_2^2$ times the supremum of their probability given the field, by conditional Jensen. This supremum tends to zero by the same Gaussian bound.

At $s_+$ let $B$ be any test of modulus at most one in the inner cell. Truncate $Z_R$ at modulus $M$. Its truncation is supported on the outside, so (8) bounds the expected absolute conditional covariance with $B$ by $M o(1)$. The rest costs at most $2\|Z_R\|_2^2/M$. Let $M\to\infty$ after the cutoff and period limits. Both endpoint estimates therefore hold for the distant insertion with its original normalisation.

Write $\mathfrak X$ for the observed link array. For a test $G$ let $L G$ be the vector of covariances of $\mathfrak X$ with $G$ under $\mu_{Y_t}$, linear in $G$. Use the Hilbert norm squared $\int_{s_-}^{s_+}\mathbb E|\cdot|^2\,dt$. By (7) and polarisation,
$$
 \langle L B,L F_R\rangle
 =\mathbb E\big[\overline{(B-\mathbb EB)}F_R\big]+o(1),
 \qquad
 \|L B\|\le\|B\|_2,\quad \|L F_R\|\le\|Z_R\|_2 .
\tag{10}
$$
Here $o(1)$ is in the ordered limits. For the last inequality apply the variance identity to $Z_R$. The argument also bounds the difference of two responses. In particular
$$
 \limsup_k\limsup_j\|L F_R-L F_{R'}\|
 \le C_X/(\min(R,R')-a)
$$
when both distances exceed one, by the positive-energy estimate. The component of $[X]$ at zero energy cancels in this comparison.

Use the Hilbert space ultraproduct for the same ordered limits as in [Section 9.7](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1366), writing $[\,\cdot\,]_\omega$ for the class of an array of vectors. There is a vector $\zeta_X=\lim_{R\to\infty}[L F_R]_\omega$ on the fixed wall with $\|\zeta_X\|^2\le a_X$. To see the converse implication put $B_r=H_r$ for the reflected list $\theta X$ within the first cell and let $R$ run through even cell shifts. By (3)–(4), telescoping just the near insertion, and then (10),
$$
 \left|\langle [L B_r]_\omega,\zeta_X\rangle-a_X\right|\le C\eta^r.
$$
The bound for the distant test in (4) is uniform by (3) at microscopic depth. Each $B_r$ is bounded at fixed $r$, so (10) applies by rescaling. Thus it suffices to prove $\zeta_X=0$ on one fixed wall for each $X$. At finite $R$ the analogous pairing approaches $\|T(R/2)(1-P_\Omega)[X]\|^2$ as $r\to\infty$, strictly positive for the translated small squares of [Theorem 1.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L148). A bound eliminating the integral at fixed separation would be false.

## The correlation at half the period

We first take the separation to half the period for a spatial average. We then remove the average and compare the conditional expectations on perpendicular cuts.

Use a real linear combination $B$ of real and imaginary parts of lists, of parity $\epsilon_\mu=\pm1$ under each coordinate reflection about the origin. These tests span the real tests by taking the sixteen sign projections. Put $a_B=\|(1-P_\Omega)D_B\Omega\|^2$. Write $S=S_k$, $K=K_j$, $h=uL^{-K}$ and use the lattice insertion of $B$ centred at its torus expectation. Take the sign projections already on the lattice, using [exact reflections](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1376) with the same numerical factors. For lattice translations carry the reference polygons and choices at ties with the insertion, as in [Section 7.1](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L718). Fix $w=uL^p$ so large that all supports lie in $(-w/L,w/L)^4$. All lattice statements are for sufficiently large cutoffs and periods.

For each $0<\delta<1$ choose a fixed grid spacing $D=2uL^\ell$ as in the extrapolation argument below. For a given axis $\mu$ average the centred insertion over the $N^3$ transverse grid points, $N=S/D$, and denote this average by $A$. For a displacement $t$ in this direction put
$$
 f(t)=\epsilon_\mu\mathbb E(A\,\tau_t A).
$$
We will prove
$$
 \lim_k\lim_j f(S/2)=a_B,\qquad
 0\le\limsup_j\big(f(3w)-f(S/2)\big)
 \le C_\delta S^{-2+\delta}.
\tag{11}
$$
The [common cutoff extraction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L773) includes each fixed period and all the separated placements used here. We take the cutoff limit before increasing the period.

### Extrapolation to time zero

First use a transverse rectangle of $M$ grid points with each side at most $N$, with the average divided by $M$. Split $f(t)=g(t)+u(t)/M$, where $g$ retains only distinct transverse points and $u$ is the single-point correlation including the sign. We use $u$ only at separated times. For $2w<t\le S/2$, $f$ has an interpolation satisfying
$$
 (-1)^n f^{(n)}(t)\ge0,\qquad n\ge0.
$$
Indeed the kernel $J$ of the insertion between $-w$ and $w$ satisfies $J^*=\epsilon_\mu J$. With $T$ the positive one-step transfer operator this gives
$$
 f(t)=Z^{-1}\operatorname{Tr}(J^* T^{(t-2w)/h} J T^{(S-t-2w)/h}),
 \qquad Z=\operatorname{Tr}T^{S/h}.
$$
Pairing the two orders of eigenindices gives a positive sum of hyperbolic cosines about $S/2$. The positive margins justify differentiating on compact subintervals. On $[3w,4w]$ the cutoff upper bound on $u$ is uniform in $S$ by the [interval estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1177) with intervals of width $w$ containing the insertions and free transfers on the gaps. Put the left ends at displacement $-w/L$ from the respective centres so that the endpoints are lattice sites.

For any fixed $R>10$, by choosing $D$ sufficiently large, every cutoff limit of $g$ on the dense translation mesh extends to an even holomorphic function bounded by $C_R$ on $|t|\le Rw$, uniformly in $S,M$. Here are the details of the radius and the uniformity. Use cells of side $D/2=Lb$ with each grid point at the same corner of the central subcell of side $b$. Distinct points occupy distinct cells. Apply [the mixed chessboard inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L8052) to one insertion and an $n$th translation difference of the other, shortening both seminorms to side $2Lb$. The pressure factors are bounded for this fixed $b$. For the difference the sixteenth power involves sixteen independent differences. In [the proof of the translation estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L8152) first choose $q$ arbitrarily large compared with $Rw$, then $b$ large compared with $q$. The complex radius there can be taken $c q$ with $c>0$ independent of $q$. Indeed in [the last Gram integral](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L8218) the four free margins are fixed positive fractions of $q$ after the packet radii are made smaller than a sufficiently small fraction of $q$. In units of $q$ the real box, complex strips and smaller Chebyshev ellipses can therefore be fixed. Only the bound on them depends on $q$. The cuts preserve the difference order. Thus on $|t|+n|s|<c q$ the cutoff limit of the difference is at most
$$
 C_q n!\left(\frac{|s|}{c q}\right)^n
$$
after reducing $c$. The bound also holds for $g$ since the weights sum to at most one. As in [the translation estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L8278), convolution on smaller real intervals and Taylor expansion give the assertion for $cq>4Rw$. Evenness follows by interchanging the points and translating.

Interpolate $f$ by a polynomial $p_n$ of degree at most $n$ at increasing mesh points $t_0=3w,\ldots,t_n=4w$ with successive gaps at least $w/(2n)$. For fixed $S,M,n$ take the cutoff limit on these points. On $[-3w,0]$ we have
$$
 |p_n(t)-g(t)|\le C_R\left(\frac7{R-4}\right)^{n+1}
                          +\frac{C C_0^n}{M}
$$
with $C_0$ absolute. Indeed the first term follows from the contour remainder on $|z|=Rw$. The sum of the absolute Lagrange coefficients is at most $(14n)^n 2^n/n!$. Take $n=\max(1,\lfloor c_\delta\log M\rfloor)$ with $c_\delta\log C_0<\delta/3$, then $R$ large enough that the error is $O_\delta(M^{-1+\delta/3})$. These choices fix $D$ independently of $M,S$.

The divided differences of $f$ have alternating signs before passing to the limit. Hence all nonconstant terms of the Newton polynomial to the left of $3w$ are nonnegative and increase to the left. In particular
$$
 0\le 6w\,\frac{f(3w)-f(t_1)}{t_1-3w}
 \le p_n(-3w)-f(3w)\le C_\delta M^{-1+\delta/3}.
$$
The last inequality uses $g(-3w)=g(3w)$. The same upper bound holds at zero, so $|g(0)-f(3w)|\le C_\delta M^{-1+\delta/3}$. By convexity and monotonicity, for $4w\le t\le S/2$ in the mesh we obtain
$$
 |f(t)-g(0)|\le C_\delta(1+t/w)M^{-1+\delta/3}.
\tag{12}
$$
Only differences at fixed mesh points were passed to the cutoff limit. In particular no second moment at coincident loops occurs.

### Increasing the rectangle to the whole torus

For a four-dimensional grid rectangle $Q$ put
$$
 V(Q)=|Q|^{-2}\sum_{x,y\in Q,\ x\ne y}
             \mathbb E\big((\tau_x B)(\tau_y B)\big),
$$
still centring at the torus mean and taking the cutoff limit. Suppose the four counts are between $m$ and $2m$. With the other three counts fixed, group the pairs according to their two $\mu$ coordinates. For equal coordinates the transverse sum is $\epsilon_\mu g(0)$, since we omit coincidences. For unequal coordinates it is $\epsilon_\mu f(t)$ at the shorter separation, between $D$ and $2mD$. Thus changing the count in this direction within the indicated range costs at most $C_\delta m^{-2+\delta}$ by (12), since $M\ge m^3$.

Starting with $m$ points on each side, double the counts one at a time up to $N$, shortening the last increase as necessary. Summing gives an error at most $C'_\delta m^{-2+\delta}$. With all counts $N$, (12) also compares $V$ with $\epsilon_\mu f(S/2)$ to within $C_\delta N^{-2+\delta}$. For fixed $m$ let $k\to\infty$. By the positive-energy bound and the rotations at zero energy, the connected two-point value at displacement $y$ is $\epsilon_\mu a_B+O_B(|y|^{-2})$ at large distance. Indeed rotate $y$ to the time direction, reflect the first test and use $D_{RB}=D_B$ and $\theta_\mu B=\epsilon_\mu B$. Thus the limiting $V$ for this fixed rectangle differs from $\epsilon_\mu a_B$ by $O(m^{-2})$ by summing in four dimensions. Letting $m\to\infty$ proves the first part of (11). The second follows directly from the slope bound with $M=N^3$.

### A bound by the partition function with two copies

Exchanging two independent copies across one time cut joins their time circles. The difference of their insertions is odd under exchange, as in the symmetry condition of [Kanazawa, Theorem 5](https://arxiv.org/pdf/0808.3442v3#page=17). For the trace identity, contracting the ends in exchanged order gives $\operatorname{Tr}((T^{S/h})^2)$, whereas separate contractions give $(\operatorname{Tr}T^{S/h})^2$. Keep the three spatial periods equal to $S$ and write $Z(t)=\operatorname{Tr}T^{t/h}$. Put
$$
 \rho=T^{S/h}/Z(S),\qquad
 \mathcal P=\operatorname{Tr}\rho^2=\frac{Z(2S)}{Z(S)^2}.
$$
For some $C_B$ independent of $k$ we obtain
$$
 a_B\le C_B\liminf_k\liminf_j(1-\mathcal P).
\tag{13}
$$

In the eigenbasis of $\rho$ write $p_i$ for the eigenvalues in decreasing order. Put
$$
 Y=Z(S)^{-1/2}T^{(S/4-w)/h}J T^{(S/4-w)/h}.
$$
Then $\operatorname{Tr}(\rho^{1/2}Y)=0$ by centring, $\|Y\|_2^2=f(S/2)$ in Hilbert--Schmidt norm and
$$
 f(3w)-f(S/2)=\sum_{i,j}|Y_{ij}|^2
 \left[\cosh\left(\left(\tfrac12-\tfrac{3w}{S}\right)
                  \log(p_i/p_j)\right)-1\right].
\tag{14}
$$
Zero eigenvalues can be omitted by the free margins. In particular the total squared norm on $|\log(p_i/p_j)|\ge S^{-1+\delta}$ tends to zero in the ordered limits, by (11) and $\cosh x-1\ge x^2/2$. In energy units the threshold is $S^{-2+\delta}$.

For a spectral projection $E$, trace Hölder gives
$$
 \|EYE\|_2\le C(\operatorname{Tr}E\rho)^{1/2-d/S},
 \qquad d=Lw .
$$
Indeed enclose the insertion in the interval $[-w,d-w]$. Its kernel divided by $Z(S)^{d/S}$ has Schatten $S/d$ norm bounded by the [interval estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1177) and the triangle inequality for the transverse average. The remaining powers of $\rho$ have exponents $1/4-w/S$ and $1/4-(d-w)/S$. Their sum gives the claimed exponent. The bound on the interval kernel is uniform for all sufficiently late cutoffs at each large $S$.

If $p_0\le 3/4$ then $\mathcal P\le p_0$ and the bound with $E=1$ suffices. Otherwise let $E$ omit the leading eigenvector. Centring gives $p_0|Y_{00}|^2\le(1-p_0)\|EYE\|_2^2$. The two off-diagonal blocks cost at most $C(f(3w)-f(S/2))$ in squared norm by (14), since $p_0/p_i\ge3$ there. As $1-p_0\le1-\mathcal P$, we conclude
$$
 f(S/2)\le C(1-\mathcal P)^{1-2d/S}
             +C(f(3w)-f(S/2)).
$$
The powers converge uniformly to the identity on $[0,1]$, proving (13).

The [pressure bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3914) gives $0\le-\log\mathcal P\le C S^3$. It does not exclude a fixed loss in $\mathcal P$.

### Removing the spatial average

For a transverse lattice displacement $x$ and $2w<t\le S/2$ put
$$
 c_t(x)=\epsilon_\mu\mathbb E(B\,\tau_{te_\mu+x}B).
$$
Here the centred insertion is at a single point. Uniformly as $t\to\infty$ in the ordered limits,
$$
 \sup_x |c_t(x)-a_B|\longrightarrow0.
\tag{15}
$$
More precisely, take the supremum also over $r\le t\le S/2$, then the cutoff and period upper limits and finally $r\to\infty$.

Indeed $c_t$ is of positive type by the trace formula for $f$ applied to translates. Its Fourier coefficients are nonnegative and decreasing in $t$ up to the midpoint. For the latter assertion take the real sine and cosine averages at a frequency and add their correlations. Each kernel still satisfies $J^*=\epsilon_\mu J$. The grid average $f(t)$ is the sum of the coefficients at frequencies trivial on the grid. Thus for any grid displacement $z$ and fixed $r>2w$ on the dense mesh,
$$
 0\le c_t(0)-c_t(z)\le 2(c_t(0)-f(t))
 \le 2(c_r(0)-f(S/2)).
$$
Also $f(S/2)\le c_t(0)\le c_r(0)$. The two extremes tend to $a_B$ by (11) and the positive-energy estimate, taking $r\to\infty$ last.

Write $x=z+y$ with $|y|_\infty\le D$. Then
$$
 |c_t(x)-c_t(z)|^2\le 2c_t(0)(c_t(0)-c_t(y))
                \le 2 c_r(0)(c_r(0)-c_r(y))
$$
by Cauchy–Schwarz in the Fourier sum. At fixed sufficiently large $r$, the pairs for $|y|_\infty\le D$ form a compact set of separated placements. The [fixed-period extraction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L773) and then [the fixed-cell estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L787) give uniform convergence there, including translations by lattice vectors varying with the cutoff. The zero-energy parts agree by spatial translation invariance on $\ker H$, and each remainder is $O(r^{-2})$ by the two half-time bounds since spatial translations are unitary. This proves (15).

In (14) choose a joint eigenbasis for $T$ and spatial translations. For the single insertion the sum of $|Y_{ij}|^2$ with unequal spatial momenta tends to zero. Indeed it is $c_{S/2}(0)$ minus the mean of $c_{S/2}(x)$ over **all** transverse lattice translations. Entries of equal momentum agree with those of the grid average. Consequently only pairs of exactly equal spatial momentum and energy difference below $S^{-2+\delta}$ can contribute.

### Predictions on perpendicular cuts

Here we also use (3)–(4). Write $B_z$ for the centred lattice insertion at $z$ and $\Sigma_\mu$ for the faces at coordinates $0,S/2$ in direction $\mu$. For $z$ tending away from both faces put
$$
 M_\mu(z)=\mathbb E(B_z\mid\Sigma_\mu).
$$
Then $\|M_\mu(z)\|_2^2\to a_B$ by site reflection and (15). If $z,z'$ are in the same half and both distances from the faces tend to infinity, then
$$
 \mathbb E(M_\mu(z)M_\mu(z'))=\epsilon_\mu\mathbb E(B_{\theta_\mu z}B_{z'})\longrightarrow a_B .
$$
The reflected separation in direction $\mu$ tends to infinity even after taking the shorter distance. Thus positions in one half are interchangeable in $L^2$.

Place an $m^4$ array of the centred local approximations $H_r$ of (1) near $(S/4,\ldots,S/4)$, with the prescribed cell offsets. Use the same sign projection and real linear combination as for $B$ and denote its average by $F_{r,m}$. For fixed $m,r$ the whole array is in the positive halves at large $S$. In the ordered limits, for any axis $\mu$,
$$
 \|F_{r,m}\|_2^2
    =\epsilon_\mu a_B+O(\eta^r+m^{-2}+C_r m^{-4})+o(1).
$$
Indeed (3)–(4) replace the factors in distinct cells with the actual insertions. Their fixed differences give the sum estimated for $V$ above. The repeated cells cost at most $C_r m^{-4}$.

For positive parities take $z$ at one array centre. Conditional independence of the two halves gives
$$
 \mathbb E(M_\mu(z)F_{r,m})
   =\mathbb E(B_{\theta_\mu z}F_{r,m})
   =a_B+O(\eta^r)+o(1)
$$
by (3)–(4) on distinct cells and (15). The same average works for each axis. Subtracting twice this pairing from the two squared norms and taking the same limits proves
$$
 \lim_k\limsup_j\|M_\mu(z)-M_\nu(z)\|_2=0.
\tag{16}
$$
By the position comparison and reflection, the centres may be chosen separately anywhere at diverging distances from their respective faces.

### Information carried by links on the faces

In the ordered limits, for any two other distinct axes $\nu,\lambda$ we have
$$
 \left\|\mathbb E(M_\mu(z)\mid\Sigma_\mu\cap\Sigma_\nu\cap\Sigma_\lambda)\right\|_2
 \longrightarrow 0.
\tag{17}
$$
The intersection means the common links. In fact (17) holds with the common links replaced by all links of any one tangential direction on the two $\mu$ faces. It also holds for the links along every edge of a cubical grid on each face, of spacing $m$ lattice units dividing the half-period in lattice units, provided $m\ge C_*\beta^2$ for a sufficiently large fixed $C_*$. Here $\beta=g_0^{-2}$. Taking the next power of $L$ above this threshold gives physical spacing tending to zero.

Write $E$ for either set of face links. Regard it as a graph of $n$ segments with disjoint interiors. For one direction use entire coordinate circles with one base point each. Denote the transports by $U_1,\ldots,U_n$. For any test on $E$ we can average over gauge transformations at the interior sites of the segments when pairing with $M_\mu(z)$. This preserves the integral and contracts the $L^1$ norm under the torus law. The averaged test is a function of the $U_i$, since one can set all but the last link of each segment to the identity by these transformations.

Condition on all links outside a single segment. The links on it are independent since no plaquette contains two of them. Their densities relative to Haar probability have the form $p=\exp(\beta f)/\int\exp(\beta f)$ with uniformly bounded first two derivatives of $f$, by the Wilson action. Put $d=\dim G$ and use a bi-invariant metric. A ball of radius $\beta^{-1/2}$ about a maximum gives $\|p\|_\infty\le C\beta^{d/2}$. Integration by parts gives
$$
 \int |\nabla\log p|^2p=-\beta\int(\Delta f)p\le C\beta.
$$
Thus $\int|p(u)-p(uv)|\,du\le C\sqrt\beta\,d_G(v,1)$ by integrating along a geodesic. In particular $p(u)$ and $p(uv)$ have common mass at least $1/2$ for $d_G(v,1)\le c/\sqrt\beta$.

For $R_u F(x)=F(xu)$ on Haar $L^2$ put $PF=\int R_u F\,p(u)\,du$. Then
$$
 \|R_v F-F\|_2^2\le 8(\|F\|_2^2-\|PF\|_2^2)
$$
for these $v$. Indeed compare $R_{uv}F$ and $R_u F$ through $PF$ and integrate against $\min(p(u),p(uv))$. Each deviation from $PF$ costs at most $\int\|R_u F-PF\|_2^2p(u)\,du$. By compactness and connectedness every element is a product of at most $C\sqrt\beta$ such $v$. Telescoping and then averaging the squared difference over the group shows that $P$ has norm at most $1-c'/\beta$ on mean-zero functions. Use the $L^2$ bounds on the first and last densities and this contraction on the intervening links. Thus the conditional density of each $U_i$ differs from one in supremum norm by at most
$$
 \eta=C\beta^{d/2}e^{-c m/\beta},
$$
using the full circle length for $m$ in the first case. The estimate survives conditioning on fewer outside variables. By the chain rule the joint density given all links off $E$ is between $(1-\eta)^n$ and $(1+\eta)^n$ relative to product Haar probability. At fixed period $n\le6(S/h)^3$ and $K\le C\beta$ by the [coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1142). Thus $\log(n\eta)\le(C'-cC_*)\beta+O_S(1+\log\beta)$, which tends to $-\infty$ for the stated choice.

For a centred bounded gauge-invariant $F$ supported off $E$, these relative density bounds give
$$
 \|\mathbb E(F\mid E)\|_\infty\le C n\eta\,\mathbb E|F|.
$$
Indeed test against a function of the segment transports. The integral against product Haar cancels by centring, and the $L^1$ norm under product Haar is at most $(1-\eta)^{-n}$ times that under the torus law. Gauge averaging gives the same estimate for every test of $E$.

Take $z$ at the array centre used for (16) and $F$ the centred approximation to $B_z$ at fixed depth $r$. Its bound is independent of the cutoff. The $L^2$ norm of $\mathbb E(B_z-F\mid E)$ is at most that of $\mathbb E(B_z-F\mid\Sigma_\mu)$. The square of the latter is the reflected pairing by site reflection, bounded by $C\eta_0^{2r}$ in the ordered upper limit by (3)–(4) with contraction $\eta_0<1$, since the two cells are distinct. Let $r\to\infty$ and use the position comparison of (16). This proves (17), since $E$ is contained in $\Sigma_\mu$ and the three faces meet along coordinate circles.

### Polynomials on both full faces

We now allow all three tangential directions together. Let $\Pi_q$ be orthogonal projection in the torus $L^2$ onto polynomials of total degree at most $q$ in the real matrix coordinates of **all** links on $\Sigma_\mu$. With a sufficiently small constant $c_0>0$ and $q=\lfloor c_0\beta/\log\beta\rfloor$ we have
$$
 \lim_k\limsup_j\|\Pi_q M_\mu(z)\|_2=0.
\tag{18}
$$
The estimate allows the coefficients to depend on the period and cutoff.

First take any set of links and observe $Y=t\mathfrak X+\sqrt t\,G$ as in (7), with $0<t\le1$. For each polynomial $P$ of degree at most $q\ge1$ on these links there is a polynomial $Q$ such that
$$
 \mathbb E(Q(Y)\mid U)=P(U),\qquad
 \|Q(Y)\|_2\le (C q\beta/t)^{Cq}\|P(U)\|_2 .
\tag{19}
$$
Here $U$ is the full Wilson field. The constants are independent of the number of links.

For one link conditioned on the others let $p$ be its density as in (17). For a polynomial $f$ of degree at most $l\ge1$ we first show
$$
 \|f\|_\infty\le(C l\beta)^{Cl}\|f\|_{L^2(p)}.
$$
Choose a Lie algebra basis of generators of period $2\pi$. Indeed take a nonzero integral generator of a maximal torus. Its adjoint orbit spans an ideal, hence the whole Lie algebra. Products of exponentials of the basis in a fixed order cover a neighbourhood of the identity. A fixed number of repetitions covers the connected compact group. Start at a maximum of $p$ and write $f$ in these parameters. It is trigonometric of degree at most $Cl$ in each parameter, by the integer weights in the defining matrix representation. On a box of radius $c/\sqrt\beta$ the density is bounded below by a positive constant by the uniform Hessian bound on $\log p$ divided by $\beta$. Normalised Lebesgue measure on the box pushes forward to a density bounded by $C\beta^{d/2}$ there, by using the first basis coordinates with the others fixed.

In one parameter a trigonometric polynomial of degree $a$ on the circle has supremum at most $(Ca/r)^{Ca}$ times its normalised $L^2$ norm on $[-r,r]$, $0<r<1$, $a\ge1$. Multiply by $e^{iax}$ and interpolate in $e^{ix}$ at $2a+1$ points chosen in alternate equal subintervals of a partition into $4a+1$ parts. Choose each value at most the root mean square on its part. The chords between nodes are at least $cr/a$. The Lagrange formula gives the bound. Applying it in the fixed number of parameters proves the claim.

Fix a linear extension $f\mapsto\widetilde f$ to real matrix coordinates preserving each degree bound. To construct it, decompose the tensor powers of $1\oplus U\oplus\bar U$ into irreducibles. For each irreducible choose one isometric copy at the first degree where it occurs and extend its matrix entries by the same compression of the tensor polynomial. These entries span the restrictions, since tensor entries include all monomials. Schur orthogonality makes the choice consistent and gives, on complexifying the real coordinates,
$$
 |\widetilde f(v)|\le C^l(1+|v|)^l\|f\|_{L^2(\mathrm{Haar})}.
$$
Indeed the dimensions of the chosen copies through degree $l$ sum to at most $C^l$, and the norm of each tensor polynomial is at most $C^l(1+|v|)^l$.

Use $Q_f(y)=\mathbb E_{G'}\widetilde f(y/t+iG'/\sqrt t)$ with $G'$ an independent standard Gaussian in the real coordinates. The positive-degree holomorphic moments of $G+iG'$ vanish by circular symmetry. This proves unbiasedness. The two one-link bounds and the Gaussian moment of order $2l$ give
$$
 \|Q_f(Y)\|_{L^2(p,G)}\le (Cl\beta/t)^{Cl}\|f\|_{L^2(p)}.
$$
Constants are preserved exactly. This map is independent of the conditioning.

Colour the observed links with a fixed number of colours so that no two of one colour share a plaquette. Process one colour at a time by the tensor product of these maps. Given all other links and the noises already used, the current links have independent conditional laws. On each link decompose by successive orthogonal differences of the polynomial spaces of degrees $0,\ldots,q$ in its conditional law. The tensor expansion uses only degree assignments of sum at most $q$. Parts with different sets of active links remain orthogonal after applying the maps, since centred functions remain centred by unbiasedness. Here a link is active if its degree is positive. For a fixed set of active links there are at most $2^q$ assignments of positive degrees on it. On each assignment the one-link operator norms multiply to at most $(Cq\beta/t)^{Cq}$. Cauchy–Schwarz within each set and orthogonality between sets give the same bound with a larger constant. Integrate the conditioning and repeat for the remaining colours. The degree in the unprocessed variables never increases. This proves (19).

For (18) take the observed links to be $\Sigma_\mu$ and $t=\beta^{-2}$. Let $W$ be a gauge-invariant test of the retained field at a fixed sufficiently fine mesh $h_r$, with $|W|\le1$. Use independent noises for the observations and the projections. At each fixed period the [scalar perturbation estimate](#perturbations-supported-near-a-wall) gives
$$
 \|\mathbb E(W\mid Y)-\mathbb EW\|_2\le C_{S,r}e^{-c\beta}.
$$
Indeed the roots on the two faces obey the same $Cl^3$ count in each cube of radius $l$. On $\max_e |Y_e|\le\beta^{-3/8}$ the initial perturbation is small. The residual norm at the fixed stop is at most $C_M 2^{-n}$ after $n$ steps by the difference estimate. The finite-grid mass comparison after removal of the constant is Lipschitz there, since the number of factors and labels is fixed and the reduced mass is bounded below. The depth $n$ is $K/\log_L M+O_r(1)$ and $\beta\asymp K$ by the [coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L1142). Thus $c>0$ is independent of $S,r$. The exceptional probability is at most $C_S\exp(C\beta-c'\beta^{5/4})$.

For any polynomial $P$ in (18) of norm one, (19) now gives
$$
 |\mathbb E((W-\mathbb EW)P)|
 \le C_{S,r} e^{-c\beta}(Cq\beta^3)^{Cq}.
$$
This tends to zero for small enough $c_0$. Apply this at each fixed depth $r$ to the bare word of (1), multiplying by the bounded factor $s_{r,K}$ afterwards. By the coupling of (2) the conditional mean of this scaled word given $U$ differs from $H_r$ by at most $C_b e^{-cb/h_r}$ pointwise. Its error against $P$ costs at most the same. Finally the reflected estimate at the end of (17) costs $C\eta_0^r$ since $P$ is measurable on the faces. Let $r\to\infty$ to prove (18).

For the unconditioned limit the open question is whether the measure in (B) is a point mass. The polynomial estimate does not decide it. The same argument applies with a list at fixed positive distance in a cell adjoining the cut. For a sufficiently small square the reflected variance at any fixed positive time is strictly positive by [Theorem 1.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L148) and the spectral theorem.
