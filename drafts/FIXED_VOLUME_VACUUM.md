# Vacuum uniqueness at fixed volume

[Plan](FIXED_VOLUME_VACUUM_PLAN.md) · [Fixed-volume spectrum](FIXED_VOLUME_GAP.md)

**Result.** The vacuum is simple on each component of the positive transfer that carries a ground state. For the full periodic transfer I cannot exclude two such components. Section 3 gives the exact cutoff obstruction (V3). Section 4 treats bounded insertions and the small spatial squares. The last section tests whether the spectral estimates alone could exclude (V3).

Fix a compact connected simple gauge group of the Paper and a four-torus of side $R$. Work in any of the transfer limits of the gap note. The argument below does not require independence of the cutoff subsequence. Write $T(s)=e^{-sH}$, $P=1_{\{0\}}(H)$, $F=\operatorname{Tr}T(R)$ and $B=T(R/2)/\sqrt F$. The question is whether $g=\operatorname{rank}P=1$.

## 1. A positive representation without a choice of ground state

Use real eigenfunctions $\phi_{i,K}$ orthonormal in the spatial Haar measure $dU$, on the nonzero transfer space. Let $p_{i,K}=b_{i,K}^2$ for the [half-period singular values](FIXED_VOLUME_GAP.md#2-reading-the-gap-from-the-two-faces). The single-face marginal of the periodic law is $\mu_K=w_K\,dU$, where

$$
 w_K=\sum_i p_{i,K}\phi_{i,K}^2,\qquad
 v_{i,K}=\sqrt{p_{i,K}}\phi_{i,K}/\sqrt{w_K}.
$$

Use zero at null points. Following [the complete-face construction](CONTINUUM_BUBBLE.md#L6042), extract a weak limit $\mu$ of the laws of these coordinates in $[-1,1]^{\mathbb N}$. Put $p_i=\lim p_{i,K}$. The trace tail bound gives $\sum_i p_i=1$. By finite-coordinate convergence,

$$
 \int v_i v_j\,d\mu=\delta_{ij}p_i,\qquad
 \sum_i v_i^2=1\quad\mu\text{-almost everywhere}.
$$

The latter sum is at most one by finite partial sums and has integral one. For $p_i>0$ set $e_i=v_i/\sqrt{p_i}$. The energy space is isometric to their closed real span $V$.

Here is why $V=L^2(\mu)$ and the limit preserves positivity. For a finite combination $f$ of the $e_i$, take the corresponding combination $f_K$ of the $\phi_{i,K}$. The normalised cutoff heat $T_K^0(s_K)$ at positive lattice times $s_K\to s>0$ has nonnegative kernel. Hence

$$
 \langle |f_K|,T_K^0(s_K)|f_K|\rangle
       \ge \langle f_K,T_K^0(s_K)f_K\rangle .
$$

The coefficients of $|f_K|$ at each retained index converge to those of $|f|$ by the coordinate law. The discarded part of either pairing costs at most the next heat eigenvalue times $\|f\|^2$, uniformly small by [the counting bound](FIXED_VOLUME_GAP.md#1-only-a-pressure-difference-is-needed). Passing to the limit and then taking $s\downarrow0$ gives $\|\operatorname{proj}_V |f|\|\ge\|f\|$. Thus $V$ is closed under absolute value. It contains the constant one by approximating finite Euclidean norms of the coordinates by maxima of linear functions, then increasing the number of coordinates. The vector lattice separates points on the support of $\mu$ and is dense by the lattice form of Stone–Weierstrass. Finally the same pairing limit between $|f_K|$ and $|h_K|$ gives positivity of $T(s)$ on $L^2(\mu)$.

The Hilbert–Schmidt kernel $B(x,y)$ is nonnegative almost everywhere, by testing rectangles. The joint law of the two opposite faces is

$$
             dJ=B(x,y)^2\,d\mu(x)d\mu(y).
 \tag{V1}
$$

Its marginals are $\mu$, by $\int B(x,y)^2\,d\mu(y)=\sum_i p_i e_i(x)^2=1$. To pass (V1) from the cutoff, take continuous cylinder functions on the two faces. Truncating $B_K$ to finitely many energy indices costs at most twice its Hilbert–Schmidt tail in the $L^1$ norm of the squared kernel. The finite sums converge by the coordinate law. Thus no pointwise convergence of microscopic kernels is assumed.

## 2. What degeneracy would force

The top eigenvalue of $B$ is $b_0=1/\sqrt F$. For real $f\in PL^2$,

$$
  b_0\|f\|^2=\langle f,Bf\rangle
    \le\langle |f|,B|f|\rangle\le b_0\|f\|^2.
$$

Equality gives $|f|\in PL^2$. A finite-dimensional vector lattice in $L^2$ has an orthonormal basis $u_1,\ldots,u_g$ of nonnegative functions with disjoint supports. To see this, choose a maximal collection of nonzero disjoint positive vectors. For any two positive vectors, the parts of one on and off the support of the other are in the lattice, by taking the $L^2$ limit of $f\wedge n h$ and subtracting. On each chosen support every positive vector must be proportional to the chosen one, since otherwise thresholding their ratio would split the support into two nonempty pieces. There can be no remaining positive part off the union.

Write $A_j=\{u_j>0\}$. Since $Bu_j=b_0u_j$ and the kernel is nonnegative, it vanishes between $A_j$ and its complement. Thus $1_{A_j}$ commutes with $B$ and by functional calculus with every $T(s)$. Each component $L^2(A_j)$ has a **simple vacuum** $u_j$. There may also be a complement with strictly positive lowest energy. This argument uses the order on the full face space. Choosing a minimal projection in an arbitrary compressed operator algebra would not suffice.

Each $A_j$ has mass at least $1/F$, since

$$
 \mu(A_j)=\operatorname{Tr}(1_{A_j}B^2)\ge b_0^2.
$$

Consequently $g\ge2$ forces a measurable set $A$ with

$$
        F^{-1}\le\mu(A)\le1-F^{-1},\qquad J(A,A^c)=0 .
 \tag{V2}
$$

Each of the two restricted kernels must also have norm $b_0$. That last requirement is essential for a converse. A disconnected component with strictly positive lowest energy cannot produce a second vacuum.

## 3. A test on the actual cutoff faces

Let $J_K$ be the joint law of the two microscopic faces on the original cube. Take $c>0$ with $c<1/(2C_R(R))$ using the bound on $F_K(R)$ in the gap note. If two limiting vacua exist there are gauge-invariant events $A_K$ with

$$
 c\le\mu_K(A_K)\le1-c,\qquad J_K(A_K,A_K^c)\to0,\qquad
 \min_{D=A_K,A_K^c}\|1_D B_K1_D\|/b_{0,K}\to1.
 \tag{V3}
$$

Indeed approximate $1_A$ in $L^1(\mu)$ by continuous functions $f$ of finitely many coordinates with $0\le f\le1$. Use the cutoff events $\{f(v_K)>t\}$ at thresholds $1/3<t<2/3$ with null level sets in the limit. Their limiting indicators differ from $1_A$ on a set of measure at most $3\|f-1_A\|_1$. The two marginals control the error for the crossing probability. For the norm test use the fixed finite linear combinations of cutoff eigenfunctions representing $u_1,u_2$ on opposite sides. Their squared masses on the wrong side converge for each fixed approximation by the coordinate law. Those limits tend to zero by absolute continuity of $u_j^2\,d\mu$ with respect to $\mu$. Restricting and renormalising the two vectors therefore loses $o(1)$ in the Rayleigh quotients. Diagonalise in the approximation accuracy. The events are gauge invariant since all eigenfunctions with nonzero eigenvalues are gauge invariant.

Conversely choose nonnegative nearly maximising unit vectors on the two sides. Their supports are disjoint. On their two-dimensional span the positive operator $b_{0,K}I-B_K$ has trace $o(b_{0,K})$ by the last test in (V3). Its norm there is bounded by that trace. The min–max principle gives $b_{1,K}/b_{0,K}\to1$. In particular ruling out (V3) suffices, without any uniform mixing estimate on rare sets.

**Why the elementary lower bound fails.** For the Wilson action the unnormalised weight is between $e^{-C_G g_0(K)^{-2}(R/h_K)^4}$ and one, using compactness of $G$ and the plaquette count. Put $a_K$ equal to that lower bound. Haar integration and normalisation give joint density at least $a_K$ and each marginal density at most $a_K^{-1}$. Hence

$$
 J_K(A,A^c)\ge a_K^3\mu_K(A)\mu_K(A^c).
$$

The coefficient goes to zero. It proves strict positivity at each cutoff and supplies no contradiction to (V3).

**Persistence throughout the fixed period.** A label satisfying (V3) must be recoverable at every lattice time in the same cube. Let $M$ multiply by $1_{A_K}$ and use the positive vacuum-normalised transfer. Then

$$
 \mathbb E_K[1_{A_K}(U_0)1_{A_K}(U_s)]
  =\frac{\sum_{i,j}|M_{ij}|^2 e^{-s E_{i,K}-(R-s)E_{j,K}}}{F_K(R)}
$$

for $0<s<R$. The sum is symmetric and convex, with minimum at $R/2$. At the endpoints use $M^2=M$ directly. Thus

$$
 \max_{s\in h_K\mathbb Z\cap[0,R]}
 \Pr_K\{1_{A_K}(U_0)\ne1_{A_K}(U_s)\}=2J_K(A_K,A_K^c).
$$

This is a bound uniform in the specified pair of times. It cannot be summed over the diverging number of slices without a rate.

## 4. Which observables preserve each component?

For an insertion $H_K$ in a time interval of width $s$ with $|H_K|\le C$ uniformly in $K$, its operator in vacuum units satisfies

$$
 |\langle f_K,A_K(H_K;s)h_K\rangle|
 \le C\langle |f_K|,T_K^0(s)|h_K|\rangle .
$$

This follows by taking absolute values before integrating with the boundary fields fixed. Use finite energy combinations as in Section 1, pass to the limit, then use density. The right side becomes $C\langle |f|,T(s)|h|\rangle$, zero when the arguments are supported on opposite sides of any $A_j$. The reversed pairing vanishes too. Thus every such limiting interval operator commutes with $1_{A_j}$. This is stronger than diagonality of the ground block alone.

The same follows for insertions approximated by bounded tests in the reflected norm of [the manuscript](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539). Indeed let $d$ be the cell side, $R/d$ an even integer, and put the insertion strictly inside the cell. For its error $D_K$ the [reflected-column argument](FIXED_VOLUME_GAP.md#5-excitations-created-by-spatial-wilson-squares) gives

$$
 \|A_K(D_K;d)\|\le F_K(R)^{d/R}
    e^{d^4(p_K((2d)^4)-p_K(R^4))} Q_K(D_K).
$$

Here $Q_K$ uses sixteen reflected copies at side $2d$. For $d=R/2$ the exponential is one. In general the prefactors are bounded at fixed compatible periods. Take a bounded approximant at depth $r$ first, then the cutoff limit, then $r\to\infty$. The domination constant may depend on $r$. It multiplies a zero pairing in the inner limit. One cannot apply the first inequality directly to a sharp divided character with a cutoff-dependent bound.

Consequently, for the algebra of these insertions and heat operators, the full compression $PAP$ is diagonal in the basis $u_j$. More explicitly the ground-projected state and its residual covariance are

$$
\begin{aligned}
 \omega_0(A)&=\frac1g\sum_j a_j,\qquad a_j=\langle u_j,A u_j\rangle,\\
 \omega_0(A^*PB)-\overline{\omega_0(A)}\omega_0(B)
 &=\frac1g\sum_j
       \overline{(a_j-\omega_0(A))}\,(b_j-\omega_0(B)),
\end{aligned}
$$

where in this display alone $b_j=\langle u_j,Bu_j\rangle$ denotes a second observable's mean. In particular the reflected ground-state space generated from the mixture has a simple vacuum precisely when the component means agree on **all words** in the algebra. Indeed $P$ is obtained by spectral calculus and the projected vectors are the diagonal lists $(a_j)_j/\sqrt g$ in the Hilbert–Schmidt representation. Each individual state generated from $u_j$ has a simple vacuum and the same lower bound on the positive spectrum. This conclusion does not identify the different component means.

### Fixed cell size in the bounded approximation

The lemma at [line 1539](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539) asks for a sufficiently large cell. For a fixed native square lying in the middle third of the cell one can sharpen the estimate at [the point where largeness is used](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1561). Use the straight restart construction in that proof, with $a_i$ decreasing towards the fine mesh, and a fixed sufficiently fine compatible terminal stop. Use $D$ for the radius of the two marked changes, to distinguish it from the physical side $R$.

For the individual auxiliary factors of a restart, their log moduli tend uniformly to zero on the fine end. To check this, restrict to one bin or a neighbouring pair, as in [the divisor comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3397). At the deterministic reference the singleton values at identity are one and the connected pair is zero. The [formula for the two divisions](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327) and the bounded derivatives of the packing and the two inversions bound the log moduli by $C_M(W+\epsilon)$, with $W$ the incoming deviation norm. The estimate is per selected bin, so there is no terminal volume factor. A bare restart starts with zero deviation. Through any prefix of minimum strength $X$, [the source and contraction estimates](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3362) give

$$
 W\le\frac{\epsilon}{1-q_1},\qquad
 \epsilon=C_M(X^{-1/8}+e^{-c_M D})+C_{M,D}e^{-c_M X}.
$$

The minimum strength through a mesh tending to zero diverges by [the reached-output estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2262), including the case of bounded prefix length. At fixed $D$ take the fine-end limit, then increase $D$. This last step estimates the same factors by [independence of the marked radius](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411). Scalar folds and the physical transition are held fixed. In particular the coefficient in the exponential cost of the divisors can be made arbitrarily small on sufficiently fine meshes.

Indeed in the [notation of the approximation proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1547), $\lvert s_{N,K}d_{N,K}\rvert$ is bounded at the fixed terminal stop. For any $\delta>0$, the log moduli of the factors in $d_{i,K}$ at fine scales are bounded by $\delta$, and the finitely many coarser scales have bounded cost independent of $i,K$. Their geometric counts give

$$
             |s_{i,K}|\le C_{\delta,d}\exp(C_{\rm list}\delta/a_i).
$$

Choose $\delta$ so that $16LM C_{\rm list}\delta<c'd/2$ in the [coupling error](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555). The product of sixteen normalisations still leaves exponential decay. The common-history contraction and telescoping sum at [the end of the lemma](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1563) now apply at this fixed $d$. The constants need not be uniform as $d$ shrinks. This argument uses the marked estimates of the manuscript, beyond its unmarked pressure bound.

In particular use $d=R/2$ and the sufficiently small spatial squares of [the excitation test](FIXED_VOLUME_GAP.md#5-excitations-created-by-spatial-wilson-squares). Moving the square from a central time to any other interior time in a bounded time interval multiplies each fixed energy matrix element by a nonzero heat factor. Thus the zero matrix elements between different components persist. In this step take energy bases adapted to the reducing subspaces and use only interval operators already known to be bounded. Every selected ground component therefore still sees positive-energy excitations by (11) of the gap note.

## 5. Testing the implication from spectral estimates

Consider an auxiliary two-state transfer on counting measure with

$$
 S_K(s)=\frac12
 \begin{pmatrix}
 1+e^{-\epsilon_K s}&1-e^{-\epsilon_K s}\\
 1-e^{-\epsilon_K s}&1+e^{-\epsilon_K s}
 \end{pmatrix},\qquad \epsilon_K>0,\quad \epsilon_K\downarrow0 .
$$

It is a semigroup with strictly positive entries at positive times and eigenvalues $1,e^{-\epsilon_K s}$. The one-step transfer is $S_K(h_K)$. Its normalised half-kernel is $S_K(R/2)/\sqrt{1+e^{-R\epsilon_K}}$. Both faces have uniform marginals. For the event of being in state one,

$$
 J_K(A,A^c)=
 \frac{(1-e^{-R\epsilon_K/2})^2}{4(1+e^{-R\epsilon_K})}\longrightarrow0,
 \qquad
 \frac{\|1_A B_K1_A\|}{b_{0,K}}
   =\frac{1+e^{-R\epsilon_K/2}}{2}\longrightarrow1 .
$$

The same holds for the complement. Tensoring a transfer with this example multiplies every heat trace by $1+e^{-s\epsilon_K}$, preserves convergence and finite trace bounds with adjusted constants, and doubles the limiting ground multiplicity. All normalised periodic correlations of insertions acting as identity on the added factor are unchanged. Their ground-projected correlations are unchanged too. This is a test of the logical implication only. It is not a Wilson gauge theory or a counterexample to vacuum uniqueness in that theory.

Thus even the existence of the full limiting spectrum, finite-cutoff strict positivity and nontrivial small-square correlations do not by themselves establish $g=1$. A Wilson-specific estimate excluding (V3), or another argument using the value of the leading multiplicity, is still needed.
