# An OPE with single Wilson loops as the output

The [main expansion](OPE_YM4.md) uses local polynomials on the right. One can try to eliminate these fields as well. Here is a proposed improvement of the inverse estimate in [P, Sections 24.1–24.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3115). It uses the separate upper bounds on the rows of the OPE matrix. A lower bound just for its smallest singular value in the original units would cost the largest weight on every response. We keep track of the determinant before changing units.

Throughout take a fixed weight bound $D$. Work with the original reference scheme of the main note and its orthonormal filtered basis $\Phi_i$, of weights $d_i$, $1\le i\le m=\dim\mathscr P_D$, including the identity. Use real coordinates, splitting complex characters. Let $L_j(s)$, $1\le j\le n_D$, consist of the unit and the finite collection of reference-divided **single** simple Wilson loops of [P, Theorem 20.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2631), with their components. The detecting representation and the shape allowance are those of that theorem. In particular use $\Lambda_*>2$ for the switched shapes. The insertion $L_j(s)$ has support of diameter at most $C_D s$ where $s=h_q$ in units $u=1$, with $q$ on P's common progression. The recorded level may be $q-c$ as there. Thus $s$ and the scale appearing in the one-scale estimate differ by at most a fixed ratio. Each coefficient refers to the full character divided by its own reference mean, with conjugation before a real component is taken.

There are also two proposed relative estimates. The [fixed-margin estimate](OPE_MARGIN_TRANSFER.md#7-fixed-margin-outputs-with-individual-wilson-loops) uses the reconstruction of Section 2 below. The [joint ultraviolet expansion](OPE_UV_SINGLE_LOOPS.md) gives a density theorem in the leading Maxwell space and transfers finite approximations by a direct measurement of Wilson differences.

## 1. The response matrix in units of each weight

Define
$$
 A(s)_{ij}= S^{(0)}((\Theta\Phi_i)(ue) L_j(s)),\qquad
 \Lambda(s)=\operatorname{diag}(s^{-d_i}),\qquad B(s)=\Lambda(s) A(s).
$$
The rows of $A$ are the actual coefficients of the single-loop OPE. The target is, for every $\epsilon>0$ at fixed $D$,
$$
 \|B(s)\|+\|B(s)^\dagger\|\leq C_{D,\epsilon}s^{-\epsilon}.
 \tag{1}
$$
Here the dagger means the least-norm right inverse $B^t(BB^t)^{-1}$ once full row rank holds. In particular the response retains all the weight directions after rescaling, up to a cost smaller than any fixed inverse power. The assertion does not imply a bounded condition number or a limiting invertible matrix in these units.

The bound on $B$ is (2) of the main note with $\sigma=0$, including the identity row. Only a fixed-margin estimate for **one** loop is needed for this part. It uses no grouping of different constituents. In particular one can obtain it by taking the given individual closure in P (24.4), tuning the stable exponent as in [the RG note, Section 5](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d) at bound $d_i-1$, and applying the $i$th witness to the error. This is independent of the inverse estimate to be proved here.

### A lower bound on the full row volume

For a real $m\times n$ matrix $T$ write $\mathcal V(T)=\sqrt{\det(TT^t)}$. Set $w_*=\sum_i d_i$. We prove
$$
 \mathcal V(A(s))\geq c_\eta s^{w_*+\eta}
 \tag{2}
$$
for every fixed $\eta>0$. Keep $q$ fixed while taking the upper or lower cutoff limits.

Let $f$ be P's comparison end for weight $D$ and $k=(q-f)/n$ with $M=L^n$. In this paragraph use the original rates $a_1=M^{-D-1/4}$ and $b_1=M^{D+1/8}$ from P. Write $P_{q,K}$ for the map from loop coefficients to the coordinates of the polynomial matched at $f$, in the $\Phi$ basis. Use the following information **inside** the proof of P's right inverse.

1. At $q'=q-nk_0$, $k_0=\lceil A_0\log q\rceil$, there is a map $J_{q,K}$ from ordinary readings to loop coefficients of norm at most $C q^{C_D}$ producing a bounded-slope section of the ordinary readings at $q'$. This is the change back from fluctuation units in [P, lines 3180–3205](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3180), before the remaining descent to $f$. It includes the inverse of the reading matrix there. [P, lines 3207–3212](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207) allow the individual reference division. The discarded interval has only $O(\log q)$ steps. The number $n_D$ of alternatives is fixed.
2. From $q'$ to $f$ the physical matrices $D_i$ on the propagated loop section have inverses bounded by $b_1$ and the section has uniformly bounded slope. Let $D_i^{\,0}$ be the analogous matrices on the microscopic polynomial section with the **same** linear map on the cover. By the contraction of sections at equal readings in [P, lines 1100–1104](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1100), the sections at $i$ steps down from $q'$ differ by at most $C(a_1b_1)^i$. The physical row of the same step is bounded, so
$$
 \|D_i-D_i^{\,0}\|\leq C(a_1 b_1)^i.
$$
   Both matrices and their inverses have fixed bounds. The norm on the label space is fixed, with a different but equivalent choice allowed in these estimates. In particular the sum of the absolute differences of the logarithms of their absolute determinants is bounded independently of $q$. To check this, use $\| (D_i^{\,0})^{-1}(D_i-D_i^{\,0})\|\le 1/2$ on the tail and bound the logarithm there by $2m$ times this norm. The omitted finite prefix has bounded cost by the inverse and direct bounds.
3. At a common fine grid of index $j$, the unscaled physical row on the polynomial section is lower triangular in ordinary degree up to an error tending to zero, with diagonal $M^{-d_i}$ when the entries are indexed by the homogeneous readings. This is [P, lines 1273–1281](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1273) before the exterior evaluation, as used explicitly in [P, line 2163](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163). In detail the deterministic degree-$r$ row sees its own physical coordinate by the diagonal law, no stable coordinate at that degree and only lower ordinary degrees besides. The section above that diagonal tends to zero by the triangular recursion. The remaining coefficients stay bounded. The determinant is thus $M^{-w_*}+o(1)$ since the purely triangular matrix has that determinant even if its lower entries vary. At each fixed $q$ take $K$ sufficiently late so that the finite segment after $q'$ is on the common part. For any desired per-step tolerance, first fix a sufficiently large grid index $j_0$, use that tolerance above $j_0$ in the successive cutoff limit and the fixed inverse bound between $j_0$ and $f$. This only uses the uniform fine-grid error in P with the vanishing initial transient at each fixed grid. The determinant uses readings in the same spaces on both sides of each step. The change to the $\Phi$ basis is only at the fixed end.

Let $U_{K,f}$ be the map from the microscopic $\Phi$ coordinates to the reading at $f$. It and its inverse have bounded norms by [P, lines 3222–3224](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3222). We have the identity
$$
 P_{q,K} J_{q,K}
    = U_{K,f}^{-1}D_{k-k_0-1}\cdots D_0.
$$
The three facts above give
$$
 \liminf_K|\det(P_{q,K}J_{q,K})|
   \ge c_\eta M^{-(k-k_0)(w_*+\eta)}
$$
for sufficiently large $q$, with any prescribed small $\eta>0$. Since $|\det(PJ)|\leq\mathcal V(P)\|J\|^m$ by the exterior power of order $m$, and $q^{C_D}$ costs an arbitrarily small power of $1/s$, we get (2) first for $P_{q,K}$ in cutoff lower limit. In the exponent one starts with a smaller tolerance than the desired final $\eta$.

### The error of the physical test

The measured matrix has a finite-cutoff version $A_K(s)$ and the polynomial Gram matrix is $H_K\to1$. [P, lines 3252–3271](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3252) give
$$
 A_K(s)=H_K P_{q,K}+E_{q,K},\qquad
 \|E_{q,K}\|\leq C a_1^k,\qquad
 \operatorname{sing}_{\min}(P_{q,K})\geq c q^{-C_D} b_1^{-k}.
$$
The smallest singular value means the least of the $m$ row singular values. The final inequality follows from P's original right inverse, which has already been proved without (1). For any row-test vector $v$,
$$
 \|E_{q,K}^t v\|\le C q^{C_D}(a_1 b_1)^k
                  \|(H_K P_{q,K})^t v\|.
$$
This is a relative error tending to zero, even in the smallest direction. Squaring the reverse triangle inequality gives a positive matrix lower bound for $A_K A_K^t$ by $(1-o(1))^2 H_K P_{q,K} P_{q,K}^t H_K^t$. Taking the determinant and then $K\to\infty$ proves (2) for the actual continuum matrix. Bounding the absolute determinant error by $O(a_1^k)$ alone would be inadequate when $w_*>D+1/4$.

Now $\mathcal V(B)=s^{-w_*}\mathcal V(A)\geq c_\eta s^\eta$. The product of the largest $m-1$ singular values is at most $C_\eta s^{-(m-1)\eta}$ by the separate row bounds. Thus the least one is at least $c_\eta' s^{m\eta}$. Take $\eta<\epsilon/m$ to obtain (1).

## 2. A contour representation of a field to higher accuracy

For a single output coordinate $i$ through weight $D$ take
$$
 \lambda_i(s)=B(s)^\dagger\Lambda(s)e_i,\qquad
 L(s)\lambda_i=\sum_j L_j(s)\lambda_{ji}.
$$
Then $A(s)\lambda_i=e_i$ exactly and
$$
 \|\lambda_i\|_1\le C_\epsilon s^{-d_i-\epsilon}.
 \tag{3}
$$
Conversely $1=|(A(s)\lambda_i)_i|\le C_\epsilon s^{d_i-\epsilon}\|\lambda_i\|_1$ for *every* exact solution. Thus the individual exponent in (3) is sharp up to arbitrarily small losses for this fixed menu.

Expand the finitely many $L_j(s)$ through weight $D$. In the sum all the polynomial terms except $\Phi_i$ cancel exactly by the matching equation. By (4) of the main note, at margin $b\ge C_D s$,
$$
 \limsup_K\mathfrak n_{K,T,b}\big(L_K(s)\lambda_i-\Phi_{i,K}\big)
 \le C_\epsilon s^{-d_i-\epsilon}(s/b)^{D+1}.
 \tag{4}
$$
Use smaller losses in (1) and in the loop remainder and sum before taking the last bound. In particular, adding more output grades to the measurement constraints improves the accuracy of reconstruction of a **fixed** low-weight field without requiring the exponent of the largest grade in its coefficient cost. This is a statement for the separate menu at each fixed $D$. Its constants and number of contours are not controlled as $D$ increases.

## 3. Replacing a cluster by a sum of single Wilson loops

Use any admissible point, loop or mixed cluster $X_\rho$ of the main note and take $s\leq\rho$ in the output progression. Define
$$
 \lambda_X(\rho,s)
   = B(s)^\dagger \Lambda(s)
        \big(S^{(0)}((\Theta\Phi_i)(ue)X_\rho)\big)_{i=1}^m .
 \tag{5}
$$
All contours on the right are centred at the expansion point. Each term uses a single contour, or the constant. In particular the output has no shared edges between different factors of a product. They are alternatives, never inserted simultaneously.

With the cluster weight $\sigma$, for every $\epsilon>0$,
$$
 \|\lambda_X(\rho,s)\|_1
 \le C_\epsilon \rho^{-\sigma-\epsilon}s^{-\epsilon}(\rho/s)^D .
$$
Indeed the row of weight $d$ costs at most $C_\epsilon \rho^{d-\sigma-\epsilon}s^{-d}$ before multiplying by the bounded-up-to-powers inverse. Since $s\leq\rho$ the largest ratio occurs at $D$. The error in the cluster expansion through $D$ and the error in the output expansion through the same $D$ add. For any $b\geq C_D'\rho$ this gives
$$
 \boxed{\displaystyle
 \limsup_K \mathfrak n_{K,T,b}
     \big(X_{\rho,K}-L_K(s)\lambda_X(\rho,s)\big)
   \leq C_\epsilon \rho^{-\sigma-\epsilon}
                           (\rho/b)^{D+1}.}
 \tag{6}
$$
For the second error, with loss $\eta$ at each use, the extra factor relative to $\rho^{-\sigma}(\rho/b)^{D+1}$ is bounded by $\rho^{-\eta}s^{-2\eta}(s/\rho)\leq \rho^{-3\eta}$ if $2\eta<1$. This proves the uniform estimate by taking $3\eta<\epsilon$. At each pair of fixed resolutions the cutoff is removed before taking either shrinking limit.

In particular the output mesh can be chosen comparable to the input scale. For a product of reference-divided loops with no point inputs the sum of the absolute coefficients then costs at most $C_\epsilon\rho^{-\epsilon}$ and the fixed-margin error costs $C_{D,\epsilon}\rho^{D+1-\epsilon}$. For example a pair of simple loops can be replaced by a linear combination of single simple loops with error of any prescribed power. The identity term and all the pair contractions are retained by the measured vector in (5). This operation uses fixed shapes at each order. It is distinct from [joining along a shared arc on the microscopic lattice](POLYNOMIAL_WILSON_JOINING.md).

### Using Wilson functions alone

Equation (5) can be implemented without specifying the numerical normalisation of the polynomial basis for a **loop input**. Choose the $m$ independent fixed Wilson witnesses of [P, Section 24.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3250), supported away from zero in the reference torus, using a constant if needed. Write $H$ for their invertible response on $\Phi$. The corresponding continuum matrices satisfy
$$
 A^{W}(s)=H A(s)+E^{W}(s),\qquad
 v^{W}(\rho)=H C_X^{\leq D}(\rho)+e^{W}(\rho)
$$
with errors $O_\eta(s^{D+1-\eta})$ and $O_\eta(\rho^{D+1-\sigma-\eta})$ respectively. This follows by the fixed-margin expansion for each alternative in the two measurements. No measurement of a product of two coincident contours occurs.

For small $s$, $\Lambda(s)H^{-1}A^W(s)$ differs from $B(s)$ by $O_\eta(s^{1-\eta})$, negligible relative to the least singular value in (1). With $s\asymp\rho$, the vector $\Lambda(s)H^{-1}v^W(\rho)$ costs $O_\eta(\rho^{-\sigma-\eta})$. Thus the system $A^W(s)\lambda=v^W(\rho)$ has a solution of norm $O_\epsilon(\rho^{-\sigma-\epsilon})$. Its minimum Euclidean norm solution has the same bound in this fixed dimension. It is computed directly as
$$
 \lambda=A^{W}(s)^t
    \big(A^{W}(s)A^{W}(s)^t\big)^{-1}v^{W}(\rho)\;.
 \tag{7}
$$
Indeed invertible row operations do not change the solution set. The output error in the polynomial coordinates is at most $\|H^{-1}\|(|e^W|+\|E^W\|\|\lambda\|)$, hence $O_\epsilon(\rho^{D+1-\sigma-\epsilon})$. A fixed-margin estimate follows immediately. At smaller margins the same bound costs $C b^{-D-\eta}$ per unit coefficient by P, Section 15.4, which fits (6) for $\eta<1$. Thus (7) gives the all-Wilson version of (6) at comparable scales. P's singular-value selection of the fixed witnesses is one way of choosing them from Wilson data.

This is still an asymptotic expansion as the entire configuration shrinks. In particular, no claim of exact generation for loops of fixed radius, no convergence of the expansion at fixed separation and no continuum value for individual colliding plaquette words is implied.
