# The signed short-gap test on growing periodic quotients

The [RG calculation for the reflected pair](OPE_RG_SIGNED_PAIR.md) will use a terminal quotient with a slowly growing number of sites. We therefore need a joint limit in the gap and the period. Convergence at every fixed gap would be insufficient because the sum of the absolute coefficients of the test grows exponentially.

Take units $u=1$, the site reflection at zero, a fixed native $a>0$ and a sequence of periods $T=2L^s$ giving the chosen infinite-volume limit. Use the half $0<x_0<T/2$. All fields here are fixed polynomial labels of P. For $0<t<t_0$ put
$$
 v_T(t)=[A(ae_0)B((a+t)e_0)]_T\; .
$$
Choose $t_0<\min(1,a)$ and restrict throughout to $T/2>a+2t_0$. The limit $T=\infty$ is allowed. Use the [signed sum of actual pairs](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions), with fixed real even $\varphi\in C_c^\infty((-R,R))$, $l$ a power of $L$ at least $R^2/4$ and $n$ tending to infinity through powers of $L$. Thus
$$
 \begin{aligned}
 h&=1/(ln^2)\;,\qquad \Delta=2\sqrt h\;,\\
 P_n(x)&=\Delta\sum_{k\in\mathbb Z}\varphi(k\Delta)
                              \mathsf T_{|k|}(2x-1)=\sum_j p_{n,j}x^j\;,\\
 Z_{n,T}&=\sum_j p_{n,j}\,v_T(2/n+jh)\; .
 \end{aligned}
 \tag{1}
$$

**Claim.** The $Z_{n,T}$ are uniformly bounded and uniformly Cauchy in $n$ in the respective reflection norms. For any finite list of single labels $\Phi_i$ at $ae_0$, the Gram matrix of their vectors together with $Z_{n,T}$ tends, as $n,T\to\infty$ independently along the indicated sequences, to the infinite-volume Gram matrix with last vector
$$
 Z_\infty=\mathcal R_a(h_\varphi)\;,\qquad
      h_\varphi(E)=\int_{\mathbb R}\cos(s\sqrt E)\varphi(s)\,ds\; .
 \tag{2}
$$
The cutoff limit is always first for each $n,T$. The assertion concerns inner products. Vectors from different periods are never subtracted.

## 1. A vertical strip estimate from the original transfer kernels

The Hilbert vector $v_T$ has a holomorphic continuation to $0<\operatorname{Re}z<t_0$ with, for some fixed $C,p$ independent of $T$,
$$
                   \|v_T(z)\|\leq C(\operatorname{Re}z)^{-p}\; .
 \tag{3}
$$
Here the energy conjugate to $t$ on the torus can have **both signs**. We prove (3) without assuming a positive Hamiltonian for this displacement on a periodic half.

Before taking the cutoff limit write $U$ for the positive one-layer transfer of [I, line 3569](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3569), $h_K$ for the mesh and $\mathcal Z=\operatorname{Tr}U^{T/h_K}$. Put $U(q)=U^{q/h_K}$ by spectral calculus for $\operatorname{Re}q>0$, with value zero on the kernel. Use the occupied kernels $G_A,G_B$ with half the spatial action at their ends. Take two slabs of width $d=L^{-j}$, locating the insertion at the same native offset $c_d$ near the midpoint of each. For fixed $d$ and late cutoff their stencils lie strictly inside. A vector in the Hilbert space of Hilbert–Schmidt operators representing the list at a real native gap, extended to complex gaps with $\operatorname{Re}z>d$, is
$$
 F_{K,T}(z)=\mathcal Z^{-1/2}
  U(a-c_d)G_A U(z-d)G_B U(T/2-a-z-d+c_d)\; .
 \tag{4}
$$
Use only widths small enough that both exterior powers have positive real part. This is the site version of [the reflected kernel formula](OPE_FIXED_SEPARATION.md#1-the-space-in-which-the-coefficients-are-measured). Padding by empty layers and the spectral multiplication rule show that shrinking the two occupied slabs does not change (4) on overlaps, also for complex $z$. At fixed $K$ one can start with slabs comparable to the stencil diameter to get a common function on every prescribed compact strip once $K$ is large enough.

For $x=\operatorname{Re}z$, choose $d\leq x/4$ comparable to $x$ with fixed ratio bounds. In Schatten Hölder use exponents $T/d$ for each occupied slab and $T/\operatorname{Re}q$ for each empty transfer. Their reciprocal sum is $1/2$. The normalised factors for the empty transfers are at most one even in the presence of the imaginary powers. For an occupied slab with label $A$,
$$
 \mathcal Z^{-d/T}\|G_A\|_{T/d}
                      \leq\mathfrak n_{K,T,d}(A)\; .
$$
Indeed $T/d$ is even. The left side is the root for alternating reflected slabs. Reflect in the three spatial directions as in [I, lines 1154–1160](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154), using a cell enclosing the stencil at the chosen offsets. Apply [P, lines 2163–2165](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2163) to this cell and the one for $B$. This gives the bound in (3) in cutoff upper limit with $p=d_A+d_B+2\epsilon$, where $d_A,d_B$ are the two weights. For local boundedness on compact strips use a fixed smaller width there.

For precision about the varying Hilbert spaces take scalar kernels $\langle F_{K,T}(\bar w),F_{K,T}(z)\rangle$. They are locally bounded holomorphic functions of two variables. On real native gaps their limits are the reflected four-point functions of P. Normal families and uniqueness in each variable give convergence on compact subsets for fixed $T$. The limiting kernel is positive after restoring the conjugation and defines a Hilbert holomorphic vector by completion of its Gram form. Indeed its pairings with its generating vectors are holomorphic and the norm is locally bounded. The closed span of the real native vectors already contains this extension by uniqueness on testing the orthogonal complement. Thus this is the claimed extension in the physical space. Equation (3) follows on the diagonal. The same argument with $T\to\infty$ gives (3) in the limiting space.

## 2. A uniform multiplier bound

Fix $0<r_*<t_0$. Choose $\chi\in C_c^\infty((-1,1))$ with $\sum_{j\in\mathbb Z}\chi(E-j)=1$ and write $\chi_j(E)=\chi(E-j)$. Use $\widehat g(s)=\int e^{-isE}g(E)\,dE$. Put $r_j=r_*/(1+j)$ for $j\geq0$ and $r_j=r_*$ for $j<0$. Define
$$
 \mathcal L_T(f)=\frac{1}{2\pi}\sum_{j\in\mathbb Z}
    \int_{\mathbb R}\widehat{(\chi_j f e^{r_j\,\cdot})}(s)
                                          v_T(r_j-is)\,ds\; .
 \tag{5}
$$
Write $N_j(f)=\max_{k\leq2}\sup_{|E-j|\leq1}|f^{(k)}(E)|$. Two integrations by parts for large $s$ and (3) give
$$
 \|\mathcal L_T(f)\|\leq C
 \left(\sum_{j\geq0}(1+j)^p N_j(f)
                     +\sum_{j<0}e^{-r_*|j|}N_j(f)\right)\; .
 \tag{6}
$$
Each integral separately is independent of the choice of its vertical line inside the strip. In fact the scalar factor is the transform $\int \chi_j(E) f(E)e^{zE}\,dE$ at $z=r_j-is$. Move the contour in $z$ by (3) and the same integrations by parts on the intervening compact range of real parts.

For $0<t<r_*$ one has $\mathcal L_T(e^{-t\,\cdot})=v_T(t)$. To check this first multiply the exponential by $\psi(E/N)$, where $\psi$ is smooth with compact support and equal to one near zero. Only finitely many $j$ occur. Move every integral to $\operatorname{Re}z=t$ and sum the partition. The result is
$$
       \frac{1}{2\pi}\int_{\mathbb R}\widehat\psi(s)\,
                           v_T(t-is/N)\,ds\longrightarrow v_T(t)\; .
$$
Removing the cutoff on the left is justified by (6), with the strict upper bound on $t$ needed for the negative tail. Thus the same map represents all the gaps in (1) for large $n$.

## 3. Passing the signed sum through the period limit

Set $f_n(E)=e^{-2E/n}P_n(e^{-hE})$. We show that $f_n\to h_\varphi$ in the right hand side of (6). In particular this argument has no factor $\sum_j|p_{n,j}|$ multiplying an error in the torus moments.

On compact subsets of the complex plane this is ordinary Riemann sum convergence with the phase
$$
 \theta(z)=2\arcsin\sqrt{1-e^{-hz}}\;,\qquad
 \theta(z)/\Delta=\sqrt z\,\big(1+O(h|z|)\big)\; .
$$
The cosine removes the choice of sign. For uniform derivative bounds work in $|\operatorname{Im}z|\leq2$ and use Cauchy on smaller discs. Write $x=\operatorname{Re}z$. For $x\geq4$ and $hx\leq1$ the real phase obeys $\theta(x)\asymp\sqrt{hx}$ and stays bounded away from $\pi$. Along the short vertical segment from $x$ use
$$
              \theta'(z)=\frac{h e^{-hz/2}}{\sqrt{1-e^{-hz}}}
$$
to get $|\theta(z)-\theta(x)|/\Delta\leq C/\sqrt x$. For $hx\geq1$ the bound is $C\sqrt h$ and the real phase lies between a positive constant and $\pi$. The periodisation formula of [the gap note, equation (10) and its proof](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions) continues to these phases. The terms with frequencies $(\theta(z)+2\pi k)/\Delta$ decay to arbitrary inverse powers of their real parts, uniformly at bounded imaginary parts by integration by parts against $\varphi$. Thus for $hx\leq1$ one obtains arbitrary inverse powers of $1+x$. For $hx\geq1$ the bound on the polynomial is $C_m n^{-m}$ for every $m$, and the outer $e^{-2x/n}$ gives arbitrary inverse powers of $1+x$ there as well.

For $x\leq-4$ and $h|x|\leq1$ the elementary bound $|\theta(z)|\leq C\sqrt{h|z|}$ follows by continuation from the negative axis, or the formula with the inverse hyperbolic sine. Since the degree in (1) is $O(n)$, the absolute cosine sum costs at most $C\exp(C\sqrt{1+|x|})$. For $h|x|\geq1$ use the Chebyshev recursion to bound the polynomial by $C\exp(Cn(1+h|x|))$, at most $C\exp(C'|x|/n)$ in this range. Including the outer exponential, both negative ranges are bounded by $C\exp(r_*|x|/2)$ for all sufficiently large $n$. All constants may depend on the fixed test. The bounds on the slightly larger strip imply the asserted summable bounds on $N_j(f_n)$ by Cauchy. Dominated convergence proves the claim about (6).

Consequently $Z_{n,T}=\mathcal L_T(f_n)$ is uniformly Cauchy. For a fixed large $m$, first replace $Z_{n,T}$ by $Z_{m,T}$ in each Gram entry. The error is uniformly small by (6), also for the square by uniform boundedness. Next use the ordinary fixed-configuration volume limit for the finite sum at $m$. Finally send $m\to\infty$ in the infinite-volume space, where [the positive-energy formula](OPE_GAP_SUPPORT.md#4-measuring-the-distribution-with-finitely-many-short-gap-insertions) identifies (2). This proves the claim. $\square$

In particular we may choose $T=T_n\to\infty$ in the given sequence with $T_n^4=o(n)$. If the sequence of periods is sparse, use the latest available period below $n^{1/8}$ and repeat it until a later one is available. This choice will pay the last scalar mass estimate in [the marked calculation](OPE_RG_SIGNED_PAIR.md). The proof does not give uniformity in a growing list of polynomial labels. The output dimension will be kept fixed until after this joint limit.
