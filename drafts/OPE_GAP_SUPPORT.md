# The exponential rate of a missing pair component

The [short-interval test](OPE_PAIR_CRITERION.md) bounds how rapidly a nonzero component can vanish over a whole window of positive times. In the periodic infinite-volume representation we can identify its **exact exponential rate**, using only a fixed pair of labels. The rate is determined by the support of an even distribution in a variable conjugate to the square root of the intermediate energy. This also gives a test with signed short-gap products of bounded reflection norm.

These statements use positive energy and the fixed-label bounds of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152) and [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1102). There is no estimate on a triangular RG system of increasing degree here. No interpretation of the square root of the energy as a spacetime momentum is required.

## 1. An intermediate energy representation

Keep the conventions of [the short-gap construction](OPE_SHORT_GAPS.md#1-the-transfer-identity), with fixed labels $A,B$, earliest time $a>0$, and units $u=1$. Let $Q=1-P$ be the complementary projection to the closed span of single fields. Put
$$
 v_a(t)=[A(ae_0)B((a+t)e_0)]\;,\qquad
 f_a(t)=Qv_a(t)\;,\qquad t>0\; .
$$
All the constructions can be restricted to the polynomial cyclic space. Write $E_j=\mathbf 1_{\{j\leq H<j+1\}}$ for $j=0,1,\ldots$. For any sufficiently small $r>0$ use the bounded interval and vector from (1) of the short-gap note to define
$$
 L_j=U_r e^{rH}E_j\;,\qquad
 \xi_j=e^{rH}E_j\psi_B(r)\; .
$$
These objects do not depend on $r$. Indeed increasing the right margin from $r$ to $r'$ replaces $U_r$ by $U_r T(r'-r)$ and the vector by $T(r'-r)\psi_B(r)$. On a bounded spectral interval the inverse heat factors in this definition are bounded. Taking $r$ comparable to $(1+j)^{-1}$, with a fixed small factor depending on $a$, gives
$$
 \|L_j\|\,\|\xi_j\|\leq C(1+j)^p\;,\qquad p=d_A+d_B+\epsilon\; .
$$
Here and below the field $A$ and the earliest time are implicit in $U_r,L_j$. For a scalar function $h$ of sufficiently rapid decay on the nonnegative energy axis set
$$
 \mathcal R_a(h)=\sum_{j\geq0}L_j h(H)\xi_j\;,\qquad
 \|\mathcal R_a(h)\|\leq C\sum_{j\geq0}(1+j)^p
                           \sup_{j\leq E\leq j+1}|h(E)|\; .
 \tag{1}
$$
In particular $\mathcal R_a(e^{-tE})=v_a(t)$, by taking $2r<t$ first. The spectral multiplier acts **between** the two fields. In general $\mathcal R_a(h)$ is not obtained by applying $h(H)$ to the final output state.

For a smooth rapidly decreasing test function $\varphi$ on $\mathbb R$ let
$$
 h_\varphi(E)=\int_{\mathbb R}\cos(s\sqrt E)\varphi(s)\,ds\;,\qquad
 W_a(\varphi)=Q\mathcal R_a(h_\varphi)\; .
 \tag{2}
$$
Integration by parts any fixed large number of times in $s$ and (1) give continuity in the Schwartz topology. Thus $W_a$ is an even Hilbert-valued tempered distribution. The elementary cosine transform of a Gaussian gives
$$
 f_a(t)=\frac{1}{\sqrt{4\pi t}}\,
                    W_a\big(e^{-s^2/(4t)}\big)\; .
 \tag{3}
$$
This equality already contains all cancellations in the intermediate energy. The vector distribution is not a positive scalar spectral measure.

## 2. A support formula using only reciprocal integer gaps

Let $S_a=\inf\{|s|\,|\,s\in\operatorname{supp}W_a\}$, with $S_a=+\infty$ when $W_a=0$. Then
$$
 \boxed{\displaystyle
 \limsup_{n\to\infty}\|f_a(1/n)\|^{1/n}
   =\limsup_{t\downarrow0}\|f_a(t)\|^t
   =\exp(-S_a^2/4)\; .}
 \tag{4}
$$
In particular vanishing of the first upper limit forces exact identification for this pair at **every** gap. It suffices to test all the reciprocal integer gaps, without taking a supremum over a continuum of gaps. A subsequence of reciprocal integers alone is not part of this assertion.

**Proof.** Set $x(s)=e^{-s^2/4}$ and define a vector distribution on the real line by
$$
 \mu(g)=W_a\big(x(s)g(x(s))\big)\; .
$$
The composed function decreases rapidly with all derivatives for smooth $g$ on a neighbourhood of $[0,1]$. Continuity uses only finitely many derivatives of $g$ on that compact interval. Thus $\mu$ has finite order and support in $[0,1]$. Its moments are
$$
 m_j=\mu(x^j)
     =\sqrt{\frac{4\pi}{j+1}}\, f_a(1/(j+1))\; .
 \tag{5}
$$
We use $x$ for the polynomial variable on the support of $\mu$ in this equation.

The upper endpoint of the support of $\mu$ is $R=\exp(-S_a^2/4)$ when $W_a$ is nonzero. Indeed on either open half of the $s$ axis the map $s\mapsto x(s)$ is locally invertible with nonzero multiplier $x(s)$. Evenness prevents cancellation of the two branches. If the support approaches zero this already shows its image approaches one. If zero is an isolated point of the support with nonzero contribution there, that contribution acts on the even derivatives at zero through a finite order. To see the finite-jet assertion, cut off on a shrinking interval a test with zero jet through the distribution order there. Taylor's estimate makes the norm through that order tend to zero. The functions $x(s)(1-x(s))^k$ have first nonzero term $s^{2k}/4^k$ at zero. Multiplying by a cutoff near $x=1$ therefore tests every even jet at zero by finite triangular elimination. Thus that contribution cannot be lost. In particular $\mu=0$ implies $W_a=0$.

For any nonzero vector distribution $\mu$ of finite order supported in $[0,1]$ with upper endpoint $R$, we have
$$
                  \limsup_{j\to\infty}\|m_j\|^{1/j}=R\; .
 \tag{6}
$$
Here is the argument, including the possibility of signed moments. The upper bound follows from the derivative bound on a cutoff equal to one near the support and confined to $|x|<R+\epsilon$. For the reverse inequality consider the Cauchy transform $\mu((z-x)^{-1})$ for nonreal $z$. For $|z|>1$ its convergent expansion is $\sum_{j\geq0}m_j z^{-j-1}$. If the upper limit in (6) were $R'<R$, this same series would extend the transform on both half-planes through every real interval in $(R',\infty)$. The two boundary values must then agree there.

To see the contradiction directly, integrate the difference of the lower and upper values at heights $\mp\epsilon$, divided by $2\pi i$, against a smooth test supported in such an interval. By the kernel formula this is $\mu$ applied to the test convolved with $\epsilon/(\pi(x^2+\epsilon^2))$. These convolutions converge with all the finitely many required derivatives uniformly on compact sets by the integral-one property and decay of the tails. The analytic extension makes the difference tend to zero, so $\mu$ vanishes on $(R',\infty)$. This contradicts the definition of $R$. This proof also follows by scalar pairing with arbitrary fixed vectors.

Equations (5)–(6) prove the first upper limit in (4). For the continuous upper bound take $0<S'<S_a$ and a smooth cutoff equal to one near the support of $W_a$ and zero on $[-S',S']$. Its product with the test in (3) has each required Schwartz seminorm at most a fixed power of $1/t$ times $\exp(-S'^2/(4t))$ for small $t$. Let $S'$ tend up to $S_a$. When $S_a=0$ use the original polynomial bound. When $W_a=0$ the conclusion follows directly from (3). The integer gaps supply the reverse inequality. $\square$

For $b>a$ the same construction gives $W_b=T(b-a)W_a$, by padding the left margin and commuting $Q$ with time translation. The heat operator is injective. Therefore
$$
                 \operatorname{supp}W_b=\operatorname{supp}W_a\; .
 \tag{7}
$$
Thus the entire distributional support is independent of the positive margin. It is important that the limiting state and the two labels are unchanged.

## 3. Consequences for finite Gram errors

Let $E_D(a,t)$ be the best single-field error through weight $D$ in the given state, at the same output point as the first insertion. For any sequence of finite cutoffs $D(n)$ we have
$$
 \exp(-S_a^2/4)
      \leq \limsup_{n\to\infty} E_{D(n)}(a,1/n)^{1/n}\; .
 \tag{8}
$$
Taking the infimum over increasing $D(n)\to\infty$ gives equality. For each fixed $n$ choose $D(n)$ large enough to leave at most $e^{-n^2}$ in norm beyond the best closed projection and increase it further to make the sequence strictly increasing. This proves the converse without claiming a bound on the required cutoff.

If the upper limits on the right of (8) can be made arbitrarily small by choosing different **fixed** margins $a$ and their own sequences $D(n)$, the pair is saturated by (7). In particular a bound $C_a n^p e^{-c a n}$ with $c>0$ independent of $a$ would suffice at the reciprocal integer gaps alone. In contrast a rate $e^{-c n}$ at a single fixed margin permits a missing component with $S_a\geq2\sqrt c$. In the [four-species example](OPE_FINITE_VISIBILITY_EXAMPLE.md#3-a-missing-sector-with-an-explicit-rate) the explicit residual is a bounded nonzero norm factor times $t^{-4}e^{-t-1/t}$ as $t\downarrow0$. Its support parameter in the normalisation (2) is exactly two. The example is independent of the Yang–Mills question.

## 4. Measuring the distribution with finitely many short-gap insertions

We now give a convergent formula using only the original labels $A,B$ at gaps in $[2/n,3/n]$. It is useful because it requires only a **vanishing error** on a certain family of bounded vectors, rather than an exponentially small bound on individual shrinking products.

Choose an even $\varphi\in C_c^\infty((-R,R))$ and fix a real $l\geq R^2/4$, $l>0$. For every positive integer $n$ put
$$
 h=\frac{1}{l n^2}\;,\qquad \Delta=2\sqrt h\;,\qquad
 P_{n,\varphi}(x)=\Delta\sum_{k\in\mathbb Z}
                      \varphi(k\Delta)\mathsf T_{|k|}(2x-1)\; .
$$
Here $\mathsf T_k$ is the Chebyshev polynomial of the first kind. The sum is finite and its degree is at most $R n\sqrt l/2\leq l n$. If $p_{n,j}$ are its ordinary power coefficients, set
$$
 Z_{n,\varphi}=\sum_j p_{n,j}\,v_a(2/n+jh)
           =\mathcal R_a\!\left(e^{-2E/n}P_{n,\varphi}(e^{-hE})\right)\; .
 \tag{9}
$$
All gaps are in the asserted interval. For native gaps choose $l$ to be a fixed power of $L$ above the required bound and $n$ a positive power of $L$ tending to infinity.

**Proposition.** For each fixed smooth test as above,
$$
 \|Z_{n,\varphi}-\mathcal R_a(h_\varphi)\|=O_{\varphi,l}(1/n)\; .
 \tag{10}
$$
Thus the vectors (9) have bounded reflection norm. For any sequence $D(n)\to\infty$,
$$
 \boxed{\displaystyle
 \lim_{n\to\infty}
       \|(1-P_{D(n)}(a)) Z_{n,\varphi}\|^2
       =\|W_a(\varphi)\|^2\; .}
 \tag{11}
$$
Only finite Gram systems are used on the left. No coefficient from a high polynomial derivative of an input is needed.

**Proof.** Set $\theta(E)=2\arccos(e^{-hE/2})$ so $\cos\theta=2e^{-hE}-1$ with $0\leq\theta\leq\pi$. Write $\widehat\varphi(\omega)=\int e^{i\omega s}\varphi(s)\,ds$. The elementary periodisation identity is
$$
 P_{n,\varphi}(e^{-hE})
       =\sum_{j\in\mathbb Z}\widehat\varphi
                   \left(\frac{\theta(E)+2\pi j}{\Delta}\right)\; .
$$
Indeed the right side has Fourier coefficients $\Delta\varphi(k\Delta)$ as a $2\pi$-periodic function of $\theta$, by Fourier inversion. Evenness gives the cosine sum. The rapid decay of the Fourier transform bounds the terms with $j\ne0$ by $C_M n^{-M}$ in total for any fixed $M$, uniformly in $E$. After multiplication by $e^{-2E/n}$ these errors contribute $O(n^{p+1-M})$ to (1).

For $0\leq hE\leq1$ one has
$$
 \theta(E)/\Delta\asymp\sqrt E\;,\qquad
 |\theta(E)/\Delta-\sqrt E|\leq C h E^{3/2}\; .
$$
These follow by Taylor expansion of $2\arcsin\sqrt{1-e^{-hE}}$ at zero and boundedness on the remaining compact interval. Apply the derivative bound $|\widehat\varphi'(\omega)|\leq C_M(1+|\omega|)^{-M}$ on the interval between the two frequencies. The central term therefore differs from $h_\varphi(E)$ by at most $C_M h E^{3/2}(1+\sqrt E)^{-M}$ before the outer heat factor. Removing this factor from $h_\varphi(E)$ costs at most $C_M (2E/n)(1+\sqrt E)^{-M}$. The sum in (1) is $O(1/n)$ for sufficiently large $M$. For $hE>1$ use boundedness of the finite cosine sum by $\Delta\sum_k|\varphi(k\Delta)|$ and the outer heat factor, which now decays at least as fast as $e^{-2ln}$ at the start of this tail. The tail of $h_\varphi$ is rapidly decreasing. These estimates prove (10), and (11) follows by strong convergence of the projections and contractivity. $\square$

For the **whole polynomial problem** it suffices to prove that the left side of (11) tends to zero for every pair of basis labels and every compactly supported even test. Indeed this is equivalent to $W_a=0$ for every such pair. Equations (3) and (4) and [the four-point reduction](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) give the conclusion. Conversely exact saturation implies all these finite tests pass in the limit. The cutoff sequence in (11) may grow arbitrarily slowly. Even one fixed choice, for example $D(n)=\lfloor\log(2+n)\rfloor$, works in the equivalence. There is no need to assume a rate of convergence of the single-field series to its projected answer.

The [period lemma](OPE_SIGNED_PERIODS.md) justifies using (9) on a sequence of slowly increasing quotients. In [the direct marked estimate](OPE_RG_SIGNED_PAIR.md#3-joining-on-the-actual-quotient), the alternative index is summed only after closing each pair. This keeps the number of simultaneous marked occurrences bounded and permits an exponentially small estimate on early connections across the mirror.

## 5. One gap and derivatives of one input field

[The two orientations of this test](OPE_DERIVATIVE_ORIENTATION.md) give different bounds on the actual differentiated fields. The ordered product has an operator norm limit with fixed positive exterior margins. The adjoint of the second field alone on the shrinking symmetric interval can grow exponentially.

There is a second way to measure the very same distribution. In this version **only one positive gap** is used at each stage. Let $\varphi$ be as in Section 4, fix $\lambda>eR^2/2$ with $e$ here the base of the natural logarithm, and use integers $m_n=\lceil\lambda n\rceil$. Define the physical polynomial
$$
 B_{n,\varphi}
   =\sum_{k=0}^{m_n}
        \frac{\int_{\mathbb R} s^{2k}\varphi(s)\,ds}{(2k)!}
                   (\partial_0^{\rm phys})^k B\; .
 \tag{12}
$$
Use P's [actual total derivative maps](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042), including the lower-weight mixing. In particular this is a prescribed finite polynomial through weight $d_B+m_n$ for each $n$. It uses no new prescription for a product at coincident points. Set
$$
 Y_{n,\varphi}=[A(ae_0) B_{n,\varphi}((a+1/n)e_0)]\; .
$$
Then $Y_{n,\varphi}$ has the limit in (10), with the same $O(1/n)$ rate. At the inner cut even the vectors $[B_{n,\varphi}(e_0/(2n))]$ are uniformly bounded in the norm of $(1+H)^j$ for each fixed nonnegative integer $j$.

**Proof.** For each finite $n$ differentiation at separated positions agrees with the derivative label in the reflection norm. This follows by applying P's derivative theorem on both variables of the Gram kernel. In the spectral representation (1) it inserts a factor $-E$ for each time derivative of the second leg. The exponentially damped series can be differentiated at each positive gap. Consequently
$$
 \begin{aligned}
 p_n(E)&=\sum_{k=0}^{m_n}\frac{(-E)^k}{(2k)!}
                                  \int_{\mathbb R}s^{2k}\varphi(s)\,ds\;,\\
 Y_{n,\varphi}&=\mathcal R_a(e^{-E/n}p_n(E))\; .
 \end{aligned}
$$
In particular the coefficients of the **physical derivatives** in (12) have no extra alternating sign.

Put $k=m_n+1$. Taylor's formula through order $2k-1$ on the real cosine gives
$$
 |p_n(E)-h_\varphi(E)|
       \leq \|\varphi\|_1\,\frac{R^{2k} E^k}{(2k)!}\; .
$$
Choose $0<\eta<1$ so that $eR^2/(2(1-\eta)\lambda)<1$. Keep the factor $e^{-\eta E/(2n)}$ and maximise $E^k e^{-(1-\eta)E/(2n)}$ at $E=2nk/(1-\eta)$. Using $(2k)!\geq (2k/e)^{2k}$ gives
$$
 e^{-E/(2n)}|p_n(E)-h_\varphi(E)|
   \leq \|\varphi\|_1
       \left(\frac{e R^2 n}{2(1-\eta)k}\right)^k
                      e^{-\eta E/(2n)}\; .
 \tag{13}
$$
The parenthesis is strictly below one uniformly in $n$. All fixed polynomial moment costs of the last exponential are absorbed by the exponential in $k$. The vector at the inner cut is the sum of $e^{-H/(2n)}p_n(H)\xi_j$ over the energy bands of Section 1. The separate bound $\|\xi_j\|\leq C(1+j)^{d_B+\epsilon}$ used there and rapid decay of $h_\varphi$ prove the asserted energy estimates. In fact in every such fixed norm these vectors converge to $\sum_j h_\varphi(H)\xi_j$, with error $O(1/n)$ by $1-e^{-E/(2n)}\leq E/(2n)$. Applying (1) with the full gap gives the same rate for $Y_{n,\varphi}$ relative to $\mathcal R_a(h_\varphi)$ in the ordinary reflection norm.

It follows that, for any sequence $D(n)\to\infty$,
$$
 \boxed{\displaystyle
   \lim_{n\to\infty}\|(1-P_{D(n)}(a))Y_{n,\varphi}\|^2
                        =\|W_a(\varphi)\|^2\; .}
 \tag{14}
$$
One may, for example, choose $D(n)$ to contain the derivative family in (12), or use the same slowly increasing output weights as in (11). The required derivative cutoff is linear in $n$, with a coefficient depending on the support of the test. No optimality is claimed for that coefficient. The asserted energy bounds concern creation on the vacuum at the inner cut. They do not give uniform operator bounds for these derivative combinations between arbitrary states.

For fixed $A,B$ a nonzero missing component at **any** gap therefore forces a fixed $R$, one fixed $\varphi$ and a sequence of these bounded input states for which the projected error in (14) stays bounded away from zero. Conversely showing convergence to zero in (14) for all compact smooth even tests and all basis pairs gives the full polynomial result. This reduces one possible RG approach to a specific class of derivatives rather than an arbitrary ball of high-degree functions. An estimate for every derivative order held fixed before taking $n$ large does not justify this interchange.

There is a complementary [universal sequence](OPE_UNIVERSAL_MARK.md) requiring no choice of $\varphi$ and working for all basis pairs. Its derivative cutoff divided by $n$ may diverge arbitrarily slowly. The difference in cutoff is explained by [the scalar approximation obstruction](OPE_UNIVERSAL_MARK.md#4-why-a-fixed-linear-cutoff-cannot-approximate-this-particular-filter-uniformly).

## 6. How much cancellation can reveal a missing component?

Here we allow real gaps. Let $\Gamma_a$ be the infimum of nonnegative $C$ for which there exist finite sums
$$
 Y_n=\sum_j c_{n,j}v_a(t_{n,j})\;,\qquad
   2/n\leq t_{n,j}\leq3/n\;,\qquad
 \sum_j|c_{n,j}|\leq e^{Cn}
$$
of bounded vector norm with $\limsup_n\|QY_n\|>0$. Take the infimum of the empty set to be $+\infty$. If $S_a<\infty$ then
$$
 \boxed{\displaystyle
 \frac{S_a^2}{12}\ \leq\ \Gamma_a\ \leq\
                       \frac{\log(3+\sqrt8)}{4}\,S_a^2\; .}
 \tag{15}
$$
If $S_a=\infty$ then $\Gamma_a=\infty$.

For the lower bound, (4) implies $\|f_a(t)\|\leq e^{-\gamma/t}$ at sufficiently small positive $t$ for every $0<\gamma<S_a^2/4$. Thus a family with $C<\gamma/3$ has vanishing projected complement by the triangle inequality. For $S_a=0$ the lower bound is immediate.

For the upper bound take any $R>S_a$ and an even smooth test supported in $(-R,R)$ with $W_a(\varphi)\ne0$. Use (9) with $l=R^2/4$. The absolute sum of coefficients of $\mathsf T_k(2x-1)$ is at most $(3+\sqrt8)^k$ by [the coefficient estimate](OPE_SHORT_GAPS.md#4-cost-of-expansion-into-ordinary-products). Therefore the coefficient sum in (9) is at most $C_{\varphi,l}(3+\sqrt8)^{nR^2/4}$. Equation (10) gives bounded vector norms and a nonzero limiting complement. Absorb the constant into an arbitrarily small increase of the exponent for large $n$, and take $R$ down to $S_a$. This proves (15).

The [unequal-gap coefficient calculation](OPE_RG_OPTIMAL_COST.md#1-the-two-infima) improves the upper constant in (15) to $\mathsf K(2/3)/12$, with $\mathsf K$ the complete elliptic integral in the modulus convention. It gives the matching lower constant if the scalar heat multipliers have subexponential $L^2$ norm. Under that additional condition the [placement-count theorem](OPE_RG_NUMBER_OF_GAPS.md#1-statement) also identifies the least upper density of distinct gaps.

The distinction from [the uniform heat reconstruction](OPE_SHORT_GAPS.md) is that detecting a nonzero component needs only one suitable compact frequency test. Approximating the full heat multiplier at a fixed positive gap to polynomial accuracy over **all** energies requires a larger absolute coefficient cost. In particular a positive missing component, if present, can always be witnessed by bounded-norm signed sums of shrinking pairs using only $O(n)$ point placements at stage $n$. A bound over isolated shrinking pairs with arbitrary fixed powers does not exclude such sums.
