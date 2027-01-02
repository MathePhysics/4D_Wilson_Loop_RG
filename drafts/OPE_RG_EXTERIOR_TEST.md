# The signed interacting row tested on exterior retained links

There is a way to keep the signs through the full nonlinear integration, including the failed configurations. The price is that the norm measures the **extracted numerator on exterior tests**. This is a seminorm on the indexed logarithmic coefficients. In particular it can vanish on a nonzero record. We prove that, in the prescribed limits, this seminorm recovers the entire physical squared error. We also give a one-test estimate on the difference, uniform in the signed displacement length. This identifies which stronger assertion would be needed to conclude completeness with ordinary polynomial labels.

Use the site mirror at zero on the periodic lattice, units $u=1$, a native $a>0$, and the hypotheses of [the signed pair calculation](OPE_RG_SIGNED_PAIR.md). All kernels are those of P with their original unmarked parameters. Write $s_j=L^{-j}$, and use the common retained grids. The microscopic cutoff is $K$, the period $T=2L^l$ and the gap parameter $n$ runs through powers of $L$. Use $\varphi$, the gaps $t_{n,i}$ and the coefficients $p_{n,i}$ of [the period lemma](OPE_SIGNED_PERIODS.md). Work at first with any one fixed finite ordinary trial $C$ at $a e_0$, possibly zero. Write the microscopic insertion as
$$
 X_{n,K}=\sum_i p_{n,i} A_K(ae_0)B_K((a+t_{n,i})e_0)-C_K(ae_0)\; .
 \tag{1}
$$
The coefficients of $C$ in a fixed basis can range over a fixed bounded set. Take $T$ sufficiently large and $n$ sufficiently large for all the inputs to fit in the positive half with a common positive margin. The reflection norm is denoted by $\|\cdot\|_{*,K,T}$. We use the limits $K\to\infty$ first, at each fixed geometry. No convergence of a high-order microscopic stencil in a pointwise link norm will be needed.

## 1. A quantitative estimate independent of the period

Denote the continuum vectors of the unsubtracted sum by $Z_{n,T}$ and their fixed-period limit by $Z_T$. We shall use
$$
            \sup_T\|Z_{n,T}-Z_T\|_{*,T}\leq C_{a,\varphi,A,B}/n\; .
 \tag{2}
$$
Here and below one may restrict the supremum to the chosen sequence of large periods. We give the rate since the qualitative Cauchy assertion would hide an important order of limits in the RG comparison.

In [equations (5)–(6) of the period lemma](OPE_SIGNED_PERIODS.md#2-a-uniform-multiplier-bound) put
$$
 f_n(z)=e^{-2z/n}P_n(e^{-h z})\;,\qquad
 h=1/(l_0 n^2)\;,\qquad
 h_\varphi(z)=\int\cos(t\sqrt z)\varphi(t)\,dt\; ,
$$
where $l_0$ is the mesh parameter of that lemma, independent of the period. The map from the multiplier to the reflected vector is uniformly bounded by a sum of local $C^2$ norms with polynomial weight on the positive axis and weight $e^{-r_*|E|}$ on the negative axis. In particular the negative axis cannot be dropped on a torus.

Write $x=\operatorname{Re}z$ and use $|\operatorname{Im}z|\leq2$. Take a small fixed $\eta>0$. For $h|z|\leq\eta$, use the even cosine series with phase $\theta=2\arcsin\sqrt{1-e^{-hz}}$ and $\Delta=2\sqrt h$. Then
$$
      |\theta/\Delta-\sqrt z|\leq C h |z|^{3/2}\; .
$$
Use the Fourier periodisation formula in [the signed Gaussian estimate](OPE_RG_SIGNED_GAUSSIAN.md#3-a-scalar-estimate-that-includes-singular-contractions). For $x\geq0$ the imaginary parts along the segment from $\sqrt z$ to $\theta/\Delta$ are bounded, and for $x\geq4$ the real parts are comparable to $\sqrt x$. This follows from the derivative of $\theta$ along the vertical segment and the real bound at $x$. The noncentral Fourier translates have magnitude $O_N(n^{-N})$ in sum. Integration by parts on $\varphi$ and $t\varphi(t)$ therefore bounds the difference by
$$
 C_N\big((1+x)/n+h(1+x)^{3/2}\big)(1+\sqrt x)^{-N}
                              +C_N n^{-N}\; .
$$
On $x<0$ the same derivative estimate on the Fourier transform has an extra $e^{C\sqrt{1+|x|}}$, and the outer exponential costs at most $e^{2|x|/n}$. For the noncentral translates the real parts still have lower bound $c|k| n$ for $k\ne0$ by decreasing $\eta$. Thus the negative tail with weight $e^{-r_*|x|}$ is summable with total $O(1/n)$. The factor $1/n$ from removing the outer exponential uses $|e^{-2z/n}-1|\leq(2|z|/n)e^{2x_-/n}$.

In the complementary range $|x|\geq c n^2$ the positive tail of $f_n$ has the factor $e^{-2x/n}$ times a bounded cosine sum on this strip, by the phase derivative bound of [the period lemma](OPE_SIGNED_PERIODS.md#3-passing-the-signed-sum-through-the-period-limit). The negative tail costs at most $C\exp(Cn+C|x|/n)$ by the Chebyshev recursion. Both weighted tails are smaller than every fixed power of $1/n$, as are those of $h_\varphi$. Using Cauchy on unit discs gives the same summability for the two derivatives required in that lemma. Taking $N$ sufficiently large for the fixed polynomial weight proves (2). The bound depends on the original labels and the test, independently of $C$ since that column cancels from differences.

## 2. The exterior test at a retained grid

Use the joint unmarked law of all old fields, seeds and noisy transitions. For a polynomial or bounded test $Y$ of the retained field $V_j$ in the positive half put
$$
           \widehat Y(U)=\mathbb E(Y(V_j)\mid U)\; ,
$$
where $U$ is the original microscopic field. The hat in this note denotes pullback by the actual kernels. Restrict to support such that its enlargement by
$$
             r_j=C_M s_j(1+\log(2+j))^2
$$
is strictly in that half. Use the same requirement after reflection. The enlargement can be increased by a fixed factor throughout. We allow arbitrary functions of the admitted links and fix their coefficients before sampling. The test norm is
$$
 \|Y\|_{j,*}^2=\mathbb E\big((\Theta Y)(V_j)Y(V_j)\big)
                         =\|\widehat Y\|_{*,K,T}^{\,2}\; .
 \tag{3}
$$
To check this equality use the local mean in [P, lines 345–373](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L345). Conditional on the microscopic field, the two enlarged regions use disjoint local choices and chord noises. Each shared choice **within** one region is used only once. Reflection commutes with the straight prescription, so the two conditional means multiply to $(\Theta\widehat Y)\widehat Y$. Positivity in (3) is now original Wilson reflection positivity. It has not been imposed on an arbitrary effective action.

Let $H_j^+(X)$ be the single marked logarithmic row on the actual quotient at grid $j$, after the internal labels in each selected alternative have been grouped. It includes all old failure coefficients. For separated slots one may perform the grouping at $j$ itself by taking the selected coefficient after removing the unmarked exponential. If the joining grid $q(n)$ is finer than $j$, use (7) of [the signed pair calculation](OPE_RG_SIGNED_PAIR.md#3-joining-on-the-actual-quotient) at $q(n)$ and evolve with the unadjusted single-source update thereafter. Write $\Lambda_j$ for the linear functional that multiplies a row by the scalar exponential, extracts the actual failure set, integrates and divides by the original scalar mass. For an unlabelled ordinary factor like $\Theta Y$, insert that factor before integrating. Define
$$
 \mathfrak e_{j,K,T}(H)=
  \sup_{\|Y\|_{j,*}\leq1}
                |\Lambda_j(H\,\Theta Y)|\; .
 \tag{4}
$$
We require the pulled-back supports of the reflected tests to avoid the differentiated links of all current controls. For the fixed positive observation positions and the fixed early controls in (1) this is automatic for sufficiently fine joining and testing grids, by the stated half margins. One may also omit all controls in defining (4).

For the true row, including its physical subtractions, we have
$$
 \boxed{\displaystyle
         \Lambda_j(H_j^+(X)\,\Theta Y)
            =\langle\widehat Y,X\rangle_{*,K,T}\; .}
 \tag{5}
$$
With no controls this is the coefficient extraction identity of [P, lines 611–624](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L611) and conditioning on $U$. With controls expand each selection separately. In a term containing a divergence take a latest one. Integrate the later transitions conditional on its output. The resulting exterior test avoids the differentiated links by the support condition. At the same step the other controls have disjoint output dependence on those links, by the spacing within that selection. Hence [P's exact identity](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L990) integrates the term to zero. Undo grouping and sum with the signed coefficients. The equality holds for every admissible $Y$, even for choices depending numerically on $n,K,T$. It does not involve dividing by the scalar coefficient of a failure set.

If $\mathcal E_{j,K,T}$ is the closed span of the pulled-back test vectors and $\mathsf P_j$ its orthogonal projection in the microscopic reflection space, (3)–(5) imply
$$
 \mathfrak e_{j,K,T}(H_j^+(X))=\|\mathsf P_j X\|_{*,K,T}
                             \leq\|X\|_{*,K,T}\; .
 \tag{6}
$$
In fact the admissible tests form a vector space when the allowed support is fixed to the common interior, and their pullbacks are linear. A null test has zero pairing in (5). If $j'$ is finer and the support allowances are nested under pullback, the coarser test space embeds in the finer one. The intervening conditional expectation is the new test and has the same pullback. Such allowances can be fixed by taking the radius to be the sum of the one-step dependency radii above the grid, bounded by the displayed $r_j$. For nested tests this gives an actual contraction of (4) along the marked evolution.

The essential cancellation in (6) is that $X$ is the signed sum **inside** the reflection norm. For any admissible retained grid, even one selected separately at each $n$ before the cutoff limit, (2) and (6) imply
$$
 \limsup_{K\to\infty}
 \mathfrak e_{j,K,T}\big(H_j^+(X_{n,K})-H_j^+(X_{m,K})\big)
                       \leq C(1/n+1/m)\; .
 \tag{7}
$$
Use the common test space for the two rows. The upper limit is uniform as an inequality for each allowed period. There is also a uniform bound on (4) for the individual rows. Thus there is no exponential cost in the displacement index in this norm **on the interacting trajectory**. The norm on the left of (7) measures signed, extracted coefficients against exterior observations. It does not control the absolute sum of their chart suprema.

## 3. Recovery by a single retained probe

The upper bound (6) would be insufficient if the test seminorm could lose a surviving component of a physical vector. Here we prove a converse with a controlled error.

Fix $T$ and a trial $C$. For a second integer $m$ held fixed, let $Y_{m,j,K}$ be the expression for $X_{m,K}$ with **each** point field replaced by its corresponding auxiliary polynomial at grid $j$ in [P, lines 1399–1409](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1399). Use the same signed coefficients and the same physical trial. The centres are native, so for all sufficiently large common $j$ the required sites are vertices. The enlarged stencils lie in the open half. For fixed $m$ also require the enlargements within each pair to be disjoint. The test is a sum of products on **one retained field**. Its coefficients are finite at fixed $m,j,K$.

We claim that for $0<\theta<1$ chosen for the finitely many labels,
$$
 \limsup_{K\to\infty}
       \|X_{m,K}-\widehat Y_{m,j,K}\|_{*,K,T}^2
                                 \leq C_{T,m,C}\theta^j\; .
 \tag{8}
$$
The dependence on $m$ here can be arbitrarily bad. To prove the claim expand the Gram square using (3) for the last term. The cross terms use one reflected microscopic list and one retained list, with the latter evaluated under the original kernels. For every pair of choices all slots within the resulting term are separated. Compare the three terms containing retained slots with the corresponding all-microscopic moments by telescoping just the slots replaced. The one-slot estimate is the one **before** the full product telescope in [P, lines 1411–1419](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1411). At the common grid the difference of the two isolated sections has matched readings up to $O(\theta^j)$ by the comparison of the two numerical calibrations. All earlier microscopic mixed terms are carried into the difference. Their separation in grid units grows geometrically in $j$, which pays the fixed inverse growth of the preceding estimates at this geometry. None of the other sites is differentiated by an earlier control. Taking the maximum of the finitely many geometric rates and absorbing the fixed offsets in $C_{T,m,C}$ gives (8) after cancellation of the four identical all-microscopic terms. There is no operator-norm estimate for a field at zero margin in this argument.

At every $K$ put
$$
 \begin{aligned}
 d_{n,K,T}&=\|X_{n,K}\|_{*,K,T}^2\;,\\
 b_{n,m,j,K,T}
    &=\Lambda_j\big(H_j^+(X_{n,K})\,\Theta Y_{m,j,K}\big)\;,\\
 G_{m,j,K,T}&=\mathbb E\big((\Theta Y_{m,j,K})(V_j)Y_{m,j,K}(V_j)\big)\; .
 \end{aligned}
$$
Put $|b|^2/G=0$ at $G=0$. Orthogonal projection onto the line spanned by $\widehat Y_{m,j,K}$ and then the use of coefficient one give
$$
 0\leq d_{n,K,T}-\mathfrak e_{j,K,T}(H_j^+(X_{n,K}))^2
    \leq d_{n,K,T}-\frac{|b_{n,m,j,K,T}|^2}{G_{m,j,K,T}}
    \leq\|X_{n,K}-\widehat Y_{m,j,K}\|_{*,K,T}^2\; .
 \tag{9}
$$
Equations (2) and (8), with the triangle inequality before taking the square, now give
$$
 \boxed{\displaystyle
 \limsup_{K\to\infty}
  \left(d_{n,K,T}-\frac{|b_{n,m,j,K,T}|^2}{G_{m,j,K,T}}\right)
       \leq 2 C^2(1/n+1/m)^2+2 C_{T,m,C}\theta^j\; .}
 \tag{10}
$$
In particular one may send $n\to\infty$ **before** refining the retained probe or increasing $m$. Each assertion with a fixed bounded ball of trials has the same error bound with constants for that ball. This follows by expanding (8) on a basis of the finite trial space, using a uniform bound on its coefficients. No uniformity in the number of trial labels is asserted.

## 4. What happens to the mixed logarithmic rows

Use an actual pair of source variables, one in each reflection half. At grid $j$ denote the coefficients by $H_j^-,H_j^+,J_j$ as in [the interacting recursion](OPE_RG_SIGNED_PAIR.md#4-following-the-joint-logarithm-down-to-the-last-integral). With the same choices of representatives their physical evaluation at this stop satisfies
$$
             d_{n,K,T}=\Lambda_j(H_j^- H_j^+ + J_j)\; .
 \tag{11}
$$
This is coefficient extraction, with the latest-noise integrations done in the full expectation. If the early controls have been used, $J_j$ includes all their effects. In particular it need not be a conditional covariance of the unadjusted observable.

Combining (9) and (11) puts the **sum** of the final product and every generated mixed row between two nonnegative quantities separated by the right side of (10) in cutoff upper limit. More precisely the lower quantity is $|b|^2/G$ and the upper quantity at finite cutoff is $|b|^2/G+\|X_{n,K}-\widehat Y_{m,j,K}\|_*^2$. Only a single marked half is required to evaluate $b$. The long signed sum occurs in that half. The other factor $Y_{m,j,K}$ is introduced after the integrations preceding $j$, with $m$ fixed. This change in the calculation is possible even if the separate terms of (11) have no useful bounds or no separate cutoff limits.

For fixed $T,C$, let $j(n)$ be **any** sequence of compatible grids tending to infinity with $j(n)\leq q(n)$, where $q(n)$ is the pair joining index. It can increase arbitrarily slowly. Equations (9)–(10) show that
$$
 \lim_{n\to\infty}\limsup_{K\to\infty}
 \left|d_{n,K,T}
       -\mathfrak e_{j(n),K,T}(H_{j(n)}^+(X_{n,K}))^2\right|=0\; .
 \tag{12}
$$
Indeed for fixed $m$ the upper limit is at most $2 C^2/m^2$, and $m$ can then be arbitrarily large. The physical norm $d_{n,K,T}$ has the successive limits of the period lemma. Hence upper and lower limits for the measured square give the same answer. In (12) the period is fixed. Taking it to infinity **afterwards** is justified by (2) and the fixed-geometry volume limits. No rate of approach in $T$ has been assumed.

There is no need to change $j(n)$ to get (12) for a finite family of fixed trials. On such a family let $H_\alpha$ be the single rows of the individual alternatives. The matrix of scalar products of the projected vectors $\mathsf P_j X_\alpha$ is recovered by polarisation of (4). Its difference from the physical Gram matrix is positive semidefinite by (6). The diagonal estimates in (12) bound the trace and hence the operator norm of this difference. A Schur complement may therefore be taken at the end when the Gram matrix on the chosen trial basis is invertible. No inversion of the Gram matrix on the entire retained test space is required.

## 5. The criterion for ordinary output labels

For a test directly on retained links see [the patch estimate](OPE_RG_FIXED_PATCH.md) and [the conditional reformulation](OPE_RG_CONDITIONAL_WITNESS.md). They use the norm recovery proved here.

Use a fixed basis of ordinary single fields through weight $D$ at $ae_0$ in the chosen infinite-volume representation. Include the identity. Let $C(c)$ be their linear combination and use (1). Write $W_a(\varphi)$ for the component of the limit orthogonal to the closed ordinary single-field space, as in [the support formula](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation). We have proved
$$
 \boxed{\displaystyle
 \|W_a(\varphi)\|^2
   =\lim_{D\to\infty}\inf_c\lim_{T\to\infty}\lim_{n\to\infty}
       \limsup_{K\to\infty}
       \mathfrak e_{j(n),K,T}\big(H_{j(n)}^+(X_{n,K})\big)^2\; .}
 \tag{13}
$$
The infinite-volume sequence is the one used to define $W_a$. One can replace the seminorm in (13) by the single-probe expression $|b|^2/G$ with an extra limit in $m$ **outside** the limit in $n$ but before the volume limit, using upper limits for $K,n$. This follows directly from (10). In either form only one signed physical input is propagated. The terminal period and the trial coefficients are held fixed during that propagation.

The exact point where this argument stops can be seen from the two kinds of test. The expression $Y_{m,j,K}$ in (10) uses a product of two retained polynomials in each alternative. Although it occurs as a single exterior function, it is not required to be an ordinary single polynomial label. It proves norm recovery for the signed input. It does not provide a trial $C(c)$ in (13). Also the contraction in (6) is for the measured row or its changes under the **same unmarked transitions**. It does not imply an estimate of $\mathcal B_i(U,V)$ for two independently prescribed rows in terms of (4). Equation (11) avoids using such an estimate. Proving that (13) vanishes for all basis pairs is still necessary to deduce the ordinary polynomial OPE at fixed separation.
