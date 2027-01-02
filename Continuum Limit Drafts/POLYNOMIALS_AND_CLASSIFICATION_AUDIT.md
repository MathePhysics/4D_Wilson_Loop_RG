# Audit of quadratic matching, path occupation and curvature measurements

The proof of Theorem A.1 in *Renormalised Polynomials* selects grids that the blocking procedure can skip. In *Hyperfinite Classification* the finite occupation estimate needs a precise stopping convention, and the recovery of a scalar product requires a normalisation condition on the averaging weights. All three points admit local corrections within the two manuscripts.

The audit compares the original passages at [`274d7a97`](https://github.com/MathePhysics/4D_Wilson_Loop_RG/tree/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts) with the [revised TeX sources](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/commit/e847c3e76e2537b99a64c502afab36528582a484). It examines the steps that use these choices, taking the other estimates in the manuscripts as hypotheses. The construction cited outside this folder and the classification theorem as a whole are outside its scope.

## 1. Matching grids in Theorem A.1

### Where the comparison fails

For $M=L^n$, [Section 4](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L336-L341) takes $1\le d(K)\le n$ with $K-d(K)$ divisible by $n$. The first output index is therefore

$$
J_K=K-n-d(K)=n\left\lfloor\frac{K-1-n}{n}\right\rfloor.
$$

The subsequent indices are $J_K-n,J_K-2n,\ldots$. [Appendix A](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3549-L3568) takes both the closure index $q+c$ and the comparison index $f$ congruent to $K-1$ modulo $n$. Although $(q+c-f)/n$ is an integer, both indices lie on the retained sequence only for $K\equiv1\pmod n$, subject to the endpoint bounds.

For example, with $n=2$ and even $K$ the first output is $K-4$, whereas the last proposed closure is $K-3$. All the retained indices are even and the proposed ones are odd. Dropping a finite number of initial steps leaves the discrepancy unchanged.

The first affected step is the matching of the loop and elementary families at $f$. The [contraction estimate following Lemma 5.3](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L762-L781) compares families on the same scalar history. Without a common starting grid the argument for uniform invertibility of the mixed covariance matrix is incomplete. The mismatch alone gives no evidence that the matrix is singular.

### Correction and effect on the limit

For $q=p+\ell n$, choose $c$ once in the allowed range of $n$ consecutive integers so that $p+c$ is divisible by $n$. The former cutoff condition $q+c\le K-1-n$ is then equivalent to $q+c\le J_K$. With $h=\log p$, $R=L^r$ and $t=Rh_p$, the [revised comparison](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/e847c3e76e2537b99a64c502afab36528582a484/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3549-L3568) uses

$$
f=n\left\lceil\frac{p-r+4\log_L h}{n}\right\rceil,
\qquad h^4\le\Delta=\frac{t}{h_f}=L^{r+f-p}<Mh^4.
$$

This choice preserves the [cell size and alignment](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1314-L1333). For adjacent levels both loops close at $q+n+c$, with $L^{c+n}$ and $L^c$ bonds per unit side. Both counts can be fixed before choosing the strength threshold. The [consistency of the readings](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L835-L847) then gives the same physical insertions at the common end.

At the last level $q=J_K-c$, a unit side spans $L^{n+d(K)+c}$ microscopic bonds, uniformly bounded in $K$. Carrying the elementary family through the exceptional step brings it to $J_K$ before the ordinary contractions begin. The factor $(L^{d(K)}M)^4$ already follows from the [first-step convention](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L238-L245).

To check the [covariance comparison](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3576-L3594), write $k_q=(q+c-f)/n$. Then $k_{q+n}=k_q+1$ and, for $R\asymp h^\sigma$,

$$
k_p=\log_M(R/\Delta)+c/n=(\sigma-4)\log_M h+O(1).
$$

Dividing the covariance error by the lower bound for the reference Gram matrix gives at most

$$
C h^{2C_0}\Delta^8(a_0^2\theta)^{k_p}
\le C' h^{2C_0+32+(\sigma-4)\log_M(121/200)}.
$$

Here $a_0=11/10$ and $\theta=1/2$. Since $C_0$ is fixed before $\sigma$, the exponent is negative for sufficiently large $\sigma$. Once the error is below half the lower bound, the least singular value of the mixed matrix is at least half that bound. The geometric tail in the [estimate for products](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3655-L3664) is unchanged, and neither auxiliary grid enters the [physical renormalisation conditions](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3604-L3618). The separate [exterior calibration](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1377-L1393) already uses an end index divisible by $n$.

## 2. Occupation of two paths at finite resolution

[Section 12](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1597-L1631) contains a series defining a path and a second series measuring the length over which two paths come close. Stopping the first series alone would leave the occupation sum sensitive to arbitrarily fine scales at which the paths have no further random coefficients.

For a concrete failure, fix a mesh and round both paths on it. Two independent samples from this finite set coincide with positive probability. On that event, for an arm of length $Na_j$ and widths $w_l=a_j M^{-l}$, the contribution of level $l$ is

$$
\frac{N M^l}{(1+j+l)^{7/10}}.
$$

Consequently the infinite sum on the rounded paths would have an infinite exponential moment. The [subdivision used in the fourth moment estimate](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1750-L1762) ends while a fixed number of grids remain, so that stronger assertion is unnecessary.

Let $Z_{m,C}$ denote the occupation sum through level $m$ at distance tolerance $Cw_l$. Couple each truncated graph $f^{[m]}$ to its full graph $f$ by retaining the coefficients below $m$ and the vertex displacements. With $\gamma_0=13/25$ the velocity bounds give

$$
\|f-f^{[m]}\|_\infty
\le C_1\sum_{s\ge m}w_s(1+s)^{-\gamma_0}
\le C_2 r_m,\qquad r_m=w_m(1+m)^{-\gamma_0}.
$$

Since $r_m\le w_l$ for $l\le m$, the triangle inequality gives the [finite-mesh estimate](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/e847c3e76e2537b99a64c502afab36528582a484/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1661-L1667)

$$
Z_{m,C}(f^{[m]},g^{[m]})
\le Z_{m,C+2C_2}(f,g)
\le Z_{\infty,C+2C_2}(f,g).
$$

Rounding by at most $C_3 w_m$ per graph adds at most $2C_3$ to the tolerance constant. The uniform exponential bound for the full paths thus suffices at every finite resolution, since the through intervals on each arm have disjoint interiors and each interval contributes its length at its stopping level.

The [almost sure separation argument](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1652-L1659) uses the full continuous samples throughout refinement. A meeting on corresponding arms would, by the Lipschitz bound, contribute a length of at least $c w_l$ at every sufficiently fine level. The resulting sum diverges because $7/10<1$. This explains why the full-path bound excludes such meetings even though coincidences at fixed resolution have positive probability.

## 3. Normalisation of the curvature measurement

The [bounds on the offset weights](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1867-L1883) allow all weights to vanish. They control the variance, but the [alternating difference of the four routes](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1901-L1911) also depends on the total mass of each average.

Let $W_{ij}$ denote the sum of the weights for route $ij$, let $a$ be the common current and let $b,c$ be the changes on the two squares. Put $F(v)=|v|^2-\mathbb E|v|^2$. After removing the offsets, the expression is

$$
\frac12\left[
 W_{11}F(a+b+c)-W_{10}F(a+b)
 -W_{01}F(a+c)+W_{00}F(a)
\right].
$$

Cancellation of the terms containing $a\cdot b$ and $a\cdot c$ requires $W_{11}=W_{10}=W_{01}$, and cancellation of the term containing $|a|^2$ then requires $W_{00}=W_{11}$. The remaining centred scalar product carries this common mass. For example, if $X$ takes the values zero and one with equal probability and $(a,b,c)=(X,2X,3X)$, the target on $X=1$ is $3$. In the displayed order the masses $(1,1,1,2)$ give $13/4$, while zero masses give zero.

The revision takes uniform probability weights on the [three-dimensional offset grid](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/e847c3e76e2537b99a64c502afab36528582a484/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1867-L1879) and the [four-dimensional translation grid](https://github.com/itsalissonsilva/4D_Wilson_Loop_RG/blob/e847c3e76e2537b99a64c502afab36528582a484/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1908-L1918). Their respective numbers of points are of order $(\gamma B_*)^3$ and $(\epsilon B)^4$, so the individual weights obey the original bounds. For translation masses $u_t$ the difference of two independent draws has mass $\sum_t u_tu_{t-z}\le\max_t u_t$ at $z$. Thus the estimate for the second moment retains the same power of $\epsilon$.

Within each alternating difference, the four routes use the same translation and square positions with the same spatial averaging weights. Their offset frames may differ because the offsets have already been removed. With $\gamma=B^{-1/20}$ and $\epsilon=\gamma^{1/200}$, the squared error term $\epsilon^{-4}\gamma^{1/20}$ equals $B^{-3/2000}$ and tends to zero. This preserves the coefficient needed in the [local frame construction](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1923-L1937) and the [reflected pair](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L4126-L4145). The distinct plaquette weights used for [smearing the curvature](https://github.com/MathePhysics/4D_Wilson_Loop_RG/blob/274d7a97a582944c3c9b0d826d8cf0cf53b91650/Continuum%20Limit%20Drafts/HYPERFINITE_III1_CLASSIFICATION.tex#L1991-L2001) retain their original scaling.

## Verification and limits

For each $1\le n\le9$ the grid check used $40\le p<40+n$, the unique $c$ in $[7,7+n)$ with $p+c$ divisible by $n$, and the integer cutoffs $p+c+2n\le K<p+c+12n$. The original rule used the same allowed range for its own choice of $c$.

Each pair $(n,p)$ contributes ten cutoffs per residue. The original first proposed closure is unreachable on $n-1$ residues, giving $10\sum_{n=1}^9 n(n-1)=2{,}400$ misses in $10\sum_{n=1}^9 n^2=2{,}850$ cases. The revised rule reached every proposed closure. All 15,225 comparisons between adjacent loop levels used a common retained grid.

A separate set of 450 spacing checks used $L\in\{3,5,7,9,11\}$, $1\le n\le9$, $1000\le p<1000+2n$ and $r=\lceil30\log_L(\log p)\rceil$. These checked the bounds on $\Delta$ and the alignment of $t/L$. The choice of 30 for this arithmetic test gives no estimate of the exponent required in the covariance argument.

The added TeX passed a syntax check. Equation labels, named environments and bibliography entries were preserved. The manuscripts were not compiled, so the typeset equations and page layout remain unchecked.
