# How many short gaps can detect a missing pair component?

There is a sharp bound on the number of distinct gaps for a class of signed tests. It does not require a uniform mesh of gaps, or the Chebyshev coefficients. We first solve the scalar projection problem and then pass it through the actual intermediate-energy representation. The nonnegative variable $E$ is the intermediate energy. The transform variable $u$ below is auxiliary and is not a spacetime coordinate.

## 1. Statement

Fix two ordinary polynomial labels $A,B$, the position $ae_0$ in the positive half, and the common periodic infinite-volume limit of [the gap calculation](OPE_GAP_SUPPORT.md). Write
$$
 v_a(t)=[A(ae_0)B((a+t)e_0)]\;,\qquad
       Q=1-P_{\rm sing}\;,\qquad
       S=S_{AB}=\operatorname{dist}(0,\operatorname{supp} W_a)\; ,
$$
with $S=\infty$ for the zero distribution. Let $0<b_0<b_1$ be fixed and use distinct gaps $t_i\in[b_0/j,b_1/j]$. Allow complex coefficients and write
$$
             f_j(E)=\sum_{i=1}^{N_j}c_{j,i}e^{-t_i E}\;,\qquad
             V_j=\sum_{i=1}^{N_j} c_{j,i}v_a(t_i)\; .
$$
Call a sequence detecting if the vectors are bounded, $\limsup_j\|QV_j\|>0$, and
$$
                    \log(1+\|f_j\|_{L^2(0,\infty)})=o(j)\; .
 \tag{1}
$$
In particular a bounded scalar $L^2$ norm suffices. This condition on the multiplier does **not** follow from boundedness of the physical vector. Its role is to control a distribution of intermediate energies which need not be a positive measure.

**Theorem.** With the infimum of the empty set taken as infinity,
$$
       \boxed{\displaystyle
        \inf_{\rm detecting}\limsup_{j\to\infty}\frac{N_j}{j}
                             =\frac{S^2}{8 b_1}\; .}
 \tag{2}
$$
[The separate coefficient optimisation](OPE_RG_OPTIMAL_COST.md) uses a different distribution of nodes. When $S<\infty$ the same infimum is obtained if the multipliers are required to have bounded $L^2$ norms, the coefficient sums are bounded by $e^{Cj}$ for some finite $C$, and all gaps are native on a grid of index $3\log_L j+O(1)$. The value at equality is an infimum and does not imply attainment. The mesh parameter $j$ may run through the compatible retained indices. The proof also gives the individual condition on the sum of the gaps in Section 4.

## 2. A transform on the positive energy axis

Put $e_t(E)=e^{-tE}$. On $L^2(0,\infty)$ define $U e_t=t^{-1}e_{1/t}$. This is an isometric involution. Indeed the inner product $1/(s+t)$ is unchanged and the exponentials span a dense set. To see density, orthogonality even to $e_1,e_2,\ldots$ gives all polynomial moments of the finite measure obtained by pushing $e^{-E}\bar f(E)\,dE$ forward by $e^{-E}$, so that measure is zero.

For a smooth rapidly decreasing function $g$ on the closed half-line the integral formula is
$$
 Ug(E)=\int_0^\infty J_0(2\sqrt{Eu})g(u)\,du\;,\qquad
 J_0(v)=\frac{1}{2\pi}\int_0^{2\pi} e^{iv\cos\theta}\,d\theta\; .
 \tag{3}
$$
For example use the Fourier transform in $\mathbb R^2$ with factor $(2\pi)^{-1}$ on the radial function $g(|x|^2/2)$ and take $E=|\xi|^2/2$. Polar integration gives (3), and the Gaussian transform gives the above action on the exponentials. This also proves that $U$ preserves continuously the space $\mathscr S_+$ of functions smooth at zero with rapidly decreasing derivatives of all orders at infinity. The radial change of variables is a topological identification with the radial Schwartz functions. At zero the assertion follows by Taylor expansion of an even radial profile, with derivatives controlled by the integral remainder. Away from zero it follows from the chain rule.

For compactly supported smooth $g$ on the closed half-line put
$$
 \varphi_g(v)=\frac{1}{2\pi}\int_{v^2/4}^\infty
                              \frac{g(u)}{\sqrt{u-v^2/4}}\,du\; .
 \tag{4}
$$
The integral is smooth and even by substituting $u=v^2/4+y$. The angular integral in (3) is the cosine transform of the density $1/(\pi\sqrt{4u-v^2})$ on $|v|<2\sqrt u$. Consequently $Ug=h_{\varphi_g}$ in [the notation of the gap note](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation). Conversely every compact smooth even test $\varphi$ is obtained this way by taking
$$
               g(u)=-2\int_0^\infty
                     \frac{d}{du}\varphi(2\sqrt{u+y})\,
                                      \frac{dy}{\sqrt y}\; .
 \tag{5}
$$
In fact the right-sided half integral $I f(u)=\int_0^\infty f(u+y)y^{-1/2}\,dy$ satisfies $I^2 f(u)=\pi\int_u^\infty f(w)\,dw$ by the change to the sum of the two increments. It commutes with differentiation on these tests. Apply this to $f(u)=\varphi(2\sqrt u)$, smooth at zero by evenness. This gives the factor two in (5).

Equations (4)–(5) take the interval $0\leq u\leq d$ of possible support to $|v|\leq 2\sqrt d$ and back. In particular for a nonzero $\varphi$ with support radius $R$ the upper endpoint of the support of $Uh_\varphi$ is exactly $R^2/4$. Define a Hilbert-valued distribution on $\mathscr S_+$ by
$$
                       \mathcal L(g)=Q\mathcal R_a(Ug)\; .
$$
It is continuous by (3) and the polynomial band bound on $\mathcal R_a$. Since $W_a(\varphi_g)=\mathcal L(g)$, the **lower** endpoint of its support is $S^2/4$. This follows by testing intervals starting at zero in both directions with (4) and (5). Evenness of $W_a$ suffices. Both endpoints used here refer to support in the closed domains, including a possible contribution at zero.

## 3. The exact limiting scalar projection

Let $P_j$ be the orthogonal projection onto $\operatorname{span}\{e_{t_i}\}_{i=1}^{N_j}$ in $L^2(0,\infty)$. In this section we need only $\max_i t_i\to0$ and $\sum_i t_i\to A$ with $0\leq A\leq\infty$. For positive $s,t$ one has
$$
 \left\langle e_s,(1-P_j)e_t\right\rangle
 =\frac{B_j(s)B_j(t)}{s+t}\;,\qquad
                    B_j(s)=\prod_i\frac{s-t_i}{s+t_i}\; .
 \tag{6}
$$
Start with the empty span. When adding $e_v$, subtract the rank-one kernel obtained by taking the old residual kernels at $(s,v)$ and $(v,t)$ and dividing their product by the old kernel at $(v,v)$. Distinctness ensures a nonzero divisor. The scalar subtraction replaces $1/(s+t)$ by $1/(s+t)-2v/((s+v)(t+v))$, giving the new factors in (6).

For fixed $s>0$, $B_j(s)\to\exp(-2A/s)$ by summing the logarithms. For finite $A$ the error in the exponent is bounded by $C_s(\max_i t_i)^2\sum_i t_i$. For $A=\infty$ the linear term already forces the limit zero. On the other hand
$$
     \int_{2A}^\infty \frac{e^{-u/s}}s\frac{e^{-u/t}}t\,du
                  =\frac{\exp(-2A/s-2A/t)}{s+t}\; .
$$
Thus $1-P_j$ converges weakly to $U\mathbf1_{\{u\geq2A\}}U$. This limit is an orthogonal projection, so convergence is strong by expanding the squared norm of the difference on any vector. In particular the limiting best scalar error is
$$
        \boxed{\displaystyle
          \lim_j\|(1-P_j)f\|_2^2=\int_{2A}^\infty |Uf(u)|^2\,du\; .}
 \tag{7}
$$
For the target $h_\varphi$ it vanishes exactly when $A\geq R^2/8$. This is a statement about the scalar Hilbert space. Strong convergence there alone is insufficient for testing $\mathcal L$.

## 4. A uniform tail estimate below the detection threshold

Now take $t_i\in[b_0/j,b_1/j]$ and $N_j=O(j)$. Put $g_j=U f_j$ and $a_i=1/t_i$. The function $g_j$ is a sum of exponentials with rates $a_i$. We show that, under (1), all its Schwartz seminorms restricted to $u\geq d$ tend to zero exponentially for
$$
                         d>2\limsup_j\sum_i t_i\; .
$$
This estimate permits arbitrarily close distinct rates.

Let $G(z)$ be the Laplace transform of $g_j$ on the positive half-line and write $B(z)=\prod_i (z-a_i)/(z+a_i)$. Then $G(z)/B(z)$ is a proper rational function with simple poles only at $a_i$. Its values on the imaginary axis are the Fourier transform of a finite sum of negative-half-line exponentials. Indeed $1/(z-a_i)$ is the transform of $-\mathbf1_{u<0} e^{a_i u}$ there. On the line $-\theta+i\mathbb R$ the negative-half-line function is multiplied by $e^{\theta u}$, a contraction. On the imaginary axis $|B|=1$. For $0<\theta<\min_i a_i$, Plancherel and the bound on $B$ on the displaced line therefore give
$$
          \|e^{\theta u}g_j(u)\|_2
                  \leq\prod_i\frac{1+\theta t_i}{1-\theta t_i}\,
                                                        \|g_j\|_2\; .
 \tag{8}
$$
Choose $\theta=\epsilon j$ with $\epsilon>0$ small. The log of the product is at most $(2+C\epsilon^2 b_1^2)\theta\sum_i t_i$ when $\epsilon b_1<1/2$. Choose $\epsilon$ so the coefficient of $\theta$ is strictly below $d$ eventually. In view of (1) the weighted estimate gives an exponential tail beyond $d$ even after multiplying by any fixed power of $1+u$.

To check derivatives, work on the finite exponential span and use $D=-d/du$. It is upper triangular in an orthonormal basis obtained by adding the rates in the given order, with diagonal $a_i$. Integration by parts gives $D+D^*=\mathrm{ev}_0^*\mathrm{ev}_0$. Taking traces shows $\|\mathrm{ev}_0\|^2=2\sum a_i$. The sum of squared moduli of the entries of the strictly upper triangular part of $D$ is at most $(2\sum a_i)^2$, since those entries are the corresponding entries of the rank-one form. Hence $\|D\|\leq 3\sum_i a_i=O(j^2)$. Each fixed derivative thus has only a polynomial additional cost in (8). The pointwise estimate follows from right translation in this span and the evaluation bound, or by the one-dimensional Sobolev inequality on the tail. This proves the seminorm assertion.

If $2\limsup_j\sum_i t_i<S^2/4$, insert a smooth cutoff equal to zero through $d$ and one before $S^2/4$, with $d$ strictly between these endpoints. The discarded part is supported away from $\operatorname{supp}\mathcal L$. The retained part tends to zero in $\mathscr S_+$. Therefore
$$
                    Q V_j=\mathcal L(g_j)\longrightarrow0\; .
$$
For $S=\infty$ the distribution is zero and for $S=0$ the lower bound is vacuous. Thus every detecting sequence with finite upper density must satisfy
$$
               \limsup_j\sum_i t_i\geq S^2/8\;,\qquad
               \limsup_j N_j/j\geq S^2/(8 b_1)\; .
 \tag{9}
$$
No absolute coefficient sum enters (8)–(9).

## 5. Accuracy of the projection above threshold

Assume $N_j=O(j)$ and $2\sum_i t_i\geq d$ eventually, and let $g\in\mathscr S_+$ be smooth with support in $[0,d']$ for $0<d'<d$. For $f=Ug$ we claim
$$
                        \|(1-P_j)f\|_2=O_H(j^{-H})
                                      \quad\text{for every fixed }H>0\; .
 \tag{10}
$$
There is no separation hypothesis on the gaps yet. We give the proof since (7) contains no rate.

In the $u$ variable define the full-line unitary Fourier multiplier $V$ with symbol
$$
                         B_0(i\omega)=
                    \prod_i\frac{1-it_i\omega}{1+it_i\omega}\; ,
$$
using transform sign $e^{-i\omega u}$. Its factors act by $-1$ times the identity plus convolution with $2a_i\mathbf1_{u>0}e^{-a_i u}$. They preserve the positive half-line subspace of $L^2(\mathbb R)$. Each restricted factor is an isometry of codimension one. In fact the kernel of its half-line adjoint consists of solutions
$$
              y(u)=2a_i\int_u^\infty e^{-a_i(v-u)}y(v)\,dv\; .
$$
Differentiation gives $y'=-a_i y$ and the exponential indeed solves the equation. The codimensions add under composition of isometries by the orthogonal decomposition of the range complement. The resulting range is orthogonal to each $e_{a_i}$ by its vanishing Laplace value at $a_i$. Since these exponentials are independent it is exactly the complement of $UP_jU$. Consequently the error on the left of (10) is the norm on $u>0$ of the full-line adjoint $V^*$ applied to any extension of $g$ to the negative half-line. The choice of extension is immaterial by the support property of $V$.

For a required finite order take a compact extension with sufficiently many continuous derivatives, obtained on the left by a Taylor polynomial at zero times a cutoff equal to one near zero. Use $\widetilde g$ for the resulting function. The symbol of $V^*$ is
$$
 \exp\left(2i\sum_i\arctan(t_i\omega)\right)
       =e^{i A_j\omega}\exp(i R_j(\omega))\;,\qquad A_j=2\sum_i t_i\; ,
$$
where $R_j=2\sum_i(\arctan(t_i\omega)-t_i\omega)$. On $|\omega|\leq j^{1/4}$ the remainder is $O(j^{-2}|\omega|^3)$. Truncating its series through degree $2l+1$ leaves at most $C_l j^{-2l-2}|\omega|^{2l+3}$. This follows from $\sum_i t_i^{2l+3}\leq C_l j^{-2l-2}$. Raise the truncation to powers through $l$ in the exponential Taylor series. The resulting polynomial $Q_{l,j}$ has bounded coefficients and fixed degree for fixed $l$. The error on that frequency interval is at most
$$
                   C_l\big(j^{-3l/2-5/4}+j^{-5(l+1)/4}\big)\; .
$$
On the rest of the line, boundedness of the original multiplier and polynomial growth of the approximant give error $O_H(j^{-H})$ in $L^2$ after multiplication by the Fourier transform of $\widetilde g$, by choosing the number of derivatives of the extension after $l,H$. Thus by choosing $l$ sufficiently large and using Plancherel we can replace $V^*\widetilde g$ by the inverse transform of $e^{iA_j\omega}Q_{l,j}(\omega)\widehat{\widetilde g}(\omega)$ with $L^2$ error $O_H(j^{-H})$. The latter function is a finite linear combination of derivatives at $u+A_j$ of $\widetilde g$. Each vanishes on $u>0$ since $A_j\geq d>d'$. This proves (10).

## 6. Returning to the reflection space and to native vertices

For each finite $\lambda>S^2/(8 b_1)$ choose $R>S$ such that $R^2/8<b_1\lambda$. There is a smooth even test of support in $(-R,R)$ with $W_a(\varphi)\ne0$ by the support definition. If necessary take real or imaginary parts. Choose a fixed interval $[b_1-\delta,b_1-\delta/2]$ strictly in $(b_0,b_1)$ with $(b_1-\delta)\lambda>R^2/8$. Take $N_j=\lfloor\lambda j\rfloor$ equally spaced gaps in that interval divided by $j$. Round to the nearest native vertices on the compatible mesh of index $3\log_L j+O(1)$. For large $j$ these are distinct, have spacing at least $c j^{-2}$ and satisfy $2\sum_i t_i>R^2/4$ with fixed slack. Apply (10) to $g=U h_\varphi$ of Section 2.

Denote by $f_j=P_j h_\varphi$ the orthogonal approximation. We need the cost of expanding this particular projection into the exponentials. By (6) applied after omitting just gap $t_i$, the distance of $e_{t_i}$ to the span of the other columns equals
$$
         (2t_i)^{-1/2}\prod_{k\ne i}\frac{|t_i-t_k|}{t_i+t_k}\; .
$$
Isolating the coefficient by projection onto the orthogonal complement of the other columns gives
$$
 |c_{j,i}|\leq \|h_\varphi\|_2\sqrt{2t_i}
                        \frac{(Cj)^{N_j-1}}{(i-1)!(N_j-i)!}\; .
$$
Indeed order the gaps and use $|t_i-t_k|\geq c|i-k|/j^2$. Summing over $i$ and using $(N_j-1)!\geq((N_j-1)/e)^{N_j-1}$ gives $\sum_i|c_{j,i}|\leq e^{C' j}$, with constants depending on the chosen interval and $\lambda$.

The errors converge faster than any inverse power also in every [positive energy band norm](OPE_RG_PATCH_SPACES.md#4-the-upper-bound-for-the-time-class). To see this, the differentiation estimate of Section 4 applied in the **energy** variable gives $\|f_j'\|_2\leq 3(\sum t_i)\|h_\varphi\|_2$, uniformly bounded. Since $h_\varphi$ is Schwartz on the half-line, the error has uniformly bounded first derivative in $L^2$. The inequality $\|v\|_\infty^2\leq 2\|v\|_2\|v'\|_2$ and (10) give arbitrary inverse powers in supremum norm. On $0\leq E\leq j^3$ only polynomially many bands with polynomial weights occur. Beyond $j^3$ the bound $e^{C'j-b_0 E/j}$ and rapid decrease of $h_\varphi$ sum against every fixed polynomial weight. This proves the assertion.

It follows from the band estimate of [the gap note](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation) that $V_j\to \mathcal R_a(h_\varphi)$, and $QV_j\to W_a(\varphi)\ne0$. All multiplier norms in (1) are bounded by $\|h_\varphi\|_2$. This proves the upper bound in (2). For $S=\infty$ no sequence detects by definition of the distribution and the gap representation. For $S=0$ we have proved existence for every fixed positive $\lambda$, without asserting detection with $o(j)$ placements. $\square$

For these native choices the [actual retained matching estimate](OPE_RG_RETAINED_ACCURACY.md) supplies a pair of fixed stencils and a comparison error $C L^{-Pj}$ per alternative in physical upper limits. Choose $P>C'/\log L+1$. Then the weighted sum of the errors tends to zero. Thus the upper construction in (2) is available in the interacting measure at the same number of placements, with a fixed power cost on the inverse mesh. One takes the cutoff and then the volume limit at each fixed $j$ before increasing $j$. The lower assertion concerns the class (1) of scalar combinations of the given pair. It does not rule out other functions of the links at the same placements, or detection by multipliers with exponentially large $L^2$ norms.

## 7. A version of the rate formula in terms of a placement count

Write $\lambda_{AB}(b_1)$ for the infimum in (2), for any fixed $0<b_0<b_1$. It is independent of $b_0$. For the gaps in $[1/n,2/n]$ of [the retained-probe rate](OPE_RG_PROBE_RATE.md#1-the-quantity-measured-at-the-retained-mesh), (2) and [the joint law result](OPE_RG_REAL_PATCHES.md#6-polynomially-small-gaps-and-the-exact-two-probe-rate) give
$$
            -\log B_1(\eta)=
        \inf_{A,B}\big(\eta(d_A+d_B)\log L+2\lambda_{AB}(2)\big)\; .
 \tag{11}
$$
Indeed $2\lambda_{AB}(2)=S_{AB}^2/8$. This reformulation concerns the number of terms at bounded scalar multiplier norm. It gives no independent value of $S_{AB}$ in the interacting theory. Ordinary polynomial completeness would require that every such infimum of detecting densities be infinite.
