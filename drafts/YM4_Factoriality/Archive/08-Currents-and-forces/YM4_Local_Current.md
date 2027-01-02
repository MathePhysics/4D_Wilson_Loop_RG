# Products and adjacent time differences on the selected Wilson law

Use the [selected upper integral](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state) with the translation averages and the [near-face representatives (18)](../10-Time-faces/YM4_Remote_Labels.md#consequence-before-choosing-a-remote-vector), under the hypotheses there. The time mesh is $\epsilon$, the period is $S$, and $Y$ is the upper integral with the positive selector divided by its Hilbert–Schmidt norm. It is a matrix from the remote to the near face. Write $j$ for the physical isometry, $K$ for the one-step Wilson transfer, $K[t]=K^{t/\epsilon}$ and $T_t$ for the selected heat. A near operation $A_n$ acts by left multiplication. We require uniform boundedness and both actions
$$
            A_n jv=jAv,\qquad A_n^*jv=jA^*v
$$
in the ordered Hilbert limit. The two actions refer to the physical vectors only. Each of finitely many operations used below may use a different allowed exterior set and different interior labels.

## The time order including collapsing gaps

On Hilbert–Schmidt space set $\mathcal T_t Z=K[t]ZK[-t]$ and write $\mathcal T_t=e^{-tL_n}$, using the positive spectral supports. We use gauge-invariant operations and kernels. On the invariant subspace the Wilson transfer is injective. Indeed in temporal gauge the one-link convolution has strictly positive scalar on every irreducible representation. The exponential of the real trace has positive coefficients on all tensor powers of the defining representation plus its conjugate. These contain every irreducible by faithfulness, density of their matrix coefficients and orthogonality. The spatial half weights are invertible at fixed cutoff. The site projection is the identity on the invariant subspace.

Two facts about these **relative** powers will be used.

* For $f$ continuous with compact support on the real line, $f(L_n)jv=j f(H)v$ in the limit. Also $\mathcal T_uY\to j1$ in norm for bounded real displacements, including varying displacements.
* If $v_n\to jv$ in this sense and $\|\mathcal T_b v_n\|_2$ stays bounded for one $b>0$, then for $0\le t_n\to t<b$,
$$
                       \mathcal T_{t_n}v_n\to j T_t v .          \tag{1}
$$

For the first fact use the two-face version of [the shift (V)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#keeping-the-time-generator-in-the-single-face-construction). On bounded upper packets with positive end margins $\mathcal T_u$ shifts the entire upper packet including the selectors. The two powers with a minus sign in the two shift directions simply shorten existing empty intervals. At fixed compatible displacements remove the change of selectors in norm by the [translation averages](../07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space). This gives convergence of Laplace transforms around zero by taking the squared norms at half the displacement, with uniform two-sided exponential tails on a smaller interval. The transforms determine the spectral measures. Polarisation and the norms for $|f|^2$ give the vector assertion on the bounded packet space and then on its physical reducing sector by the bounded RG restarts. For $Y$ the limit measure is concentrated at zero and one may take the two fixed displacements arbitrarily large. This also gives the asserted uniformity. For (1) truncate the $L_n$ spectrum to a compact interval. High positive energies cost just the norm tail, which is tight by the first fact and convergence of the full norm. Below $-D$ the error is at most $e^{-(b-t_n)D}\|\mathcal T_b v_n\|_2$. This proves (1), including $t=0$.

For a fixed finite word with $0\le t_1\le\cdots\le t_m$ in a bounded interval let
$$
   Z_n=K[t_1] A_{1,n} K[t_2-t_1]A_{2,n}\cdots
                       K[t_m-t_{m-1}] A_{m,n} K[-t_m]Y .
$$
Then, allowing each time to tend to the corresponding displayed limiting time,
$$
      Z_n\to j\,T_{t_1} A_1 T_{t_2-t_1}A_2\cdots
                  T_{t_m-t_{m-1}} A_m 1 .                        \tag{2}
$$
In particular the limiting product at coincident times is in the indicated order.

Here is the bound permitting the induction. Remove the first heat by using the relative powers, so that the input to $\mathcal T_{t_1}$ is
$$
      A_{1,n}\mathcal T_{t_2-t_1} A_{2,n}
        \cdots\mathcal T_{t_m-t_{m-1}} A_{m,n}\mathcal T_{-t_m}Y.
$$
With an arbitrary $b>0$ in place of the first heat, the empty powers to the left of the selector matrix have total length $a=b+t_m-t_1$. The selector matrix is now $K[-t_m]Y K[t_1-b]$ of effective length $S/2-a$. Hölder in the trace ideals uses exponent $S/u$ for each empty length $u$ and $S/(S/2-a)$ for this last factor. Empty lengths give exactly their powers of the partition function. The remaining normalised factor has ordered upper limit at most one. To see this, vary the two signed end changes along a common ray from zero to a large fixed multiple of their prescribed values. The near margin tends to infinity and the remote one has order $S$ at fixed selector placement. At the extended endpoint the [selector interpolation](../10-Time-faces/YM4_Remote_Labels.md#one-bounded-remote-factor) bounds the normalised factor by the selector supremum divided by its original reflection norm, bounded at fixed selector parameters. At zero the factor is one. The reciprocal exponent is affine in the changes and imaginary powers are contractions. Take the multiple to infinity through the selector separation limit before removing the fixed selector bounds. This works uniformly for the end changes in bounded ranges. Thus the bound needed in (1) is at most the product of the uniform operation bounds in ordered upper limit. It applies to every suffix, replacing $t_1$ by the first time of that suffix and retaining the final $\mathcal T_{-t_m}Y$. Starting with this last vector, alternate the given limiting actions and (1). This proves (2). No inverse power is applied to an approximation error.

## A current on the original plaquettes

Use a Hermitian lift and write the one-step kernel before site averaging as
$$
       k(U,V)=c\,L(U)\prod_e k_e(V_eU_e^{-1}) L(V).
$$
Here $L$ is the spatial half weight and $k_e$ the [temporal plaquette factor](YM4_Haar_current.md#the-exact-derivative-on-a-link). Define
$$
      D_{A,n}(U,V)=\frac{[A_n,k](U,V)}{k(U,V)},\qquad
      D_{A,n}(i)=D_{A,n}(X_i,\gamma_i X_{i+1}),                 \tag{3}
$$
where $\gamma_i$ transports the next row along the original temporal links. Use a gauge-equivariant lift on the full Haar space, obtained if necessary by averaging conjugations by the site gauges. It keeps the excluded tensor factors and the invariant label projections. The kernel commutator is Hilbert–Schmidt at fixed cutoff, and the denominator is strictly positive there. The ratio is invariant under simultaneous site gauges, so transport makes the reading gauge invariant. Reversal gives minus its complex conjugate. Integrating the temporal links restores $[A_n,K]$, since the lift commutes with the site projection.

The spatial support in (3) is explicit. If $A_n$ is the identity on link factors $E_n$, all temporal factors on $E_n$ and all spatial plaquettes involving only $E_n$ factor out on both sides of the commutator and cancel. The remaining variables are on the complementary links, their incident spatial plaquettes and the temporal transports of these data. This follows also for a general bounded lift by the kernel actions on the two sections of $k$. Commutation with an interior partition constrains the sections to the corresponding blocks. It does not delete the links inside those blocks.

Write $a=A1$, $b=B1$, using centred Hermitian operations if desired. For two lifts as above let
$$
      C_n(u,w)=\operatorname{Tr}
         \big(Y^* K[u] A_n K[w-u] B_n K[-w]Y\big).
$$
For $0\le u\le w$ this converges to $K_{w-u}(a,b)$ by (2). It also converges for either signed time with $u\le w$. For a fixed bound $c$ on the absolute times the exact relative-power pairing is
$$
   \left\langle \mathcal T_{-c}Y,\,
     \mathcal T_{u+c} A_n\mathcal T_{w-u} B_n
                  \mathcal T_{-w-c}(\mathcal T_cY)\right\rangle_2 .
$$
The extra powers cancel by self-adjointness of the relative powers. The proof of (2) uses the same shifted selector bounds and $\mathcal T_{\pm c}Y\to j1$. Equivalently move the origin into the preceding empty interval.

On compact subsets of $\operatorname{Re}w>\operatorname{Re}u$ the convergence holds with all derivatives. The end changes on the two sides of the trace are $\operatorname{Re}u$ and $-\operatorname{Re}w$, and their sum is minus the real intervening length. Use the same Hölder proof, now for trace norm, with the two selector factors and the intervening empty power. This gives local boundedness of the holomorphic functions. The empty end margins justify holomorphy by the spectral theorem. Normal families and uniqueness from the real pairs give the claim, also along the ordered filter.

At lattice times $u=i\epsilon,w=k\epsilon$ with $i<k$, actual Wilson integration gives
$$
 \mathbb E_{\nu_n} D_{A,n}(i)D_{B,n}(k)
   = C_n(u,w)-C_n(u+\epsilon,w)-C_n(u,w+\epsilon)
                                  + C_n(u+\epsilon,w+\epsilon).
$$
There is no conjugation in this formula. Even when $k=i+1$ the two transfers are distinct and their shared row gives the ordered product. These integrations follow first for finite rank kernels, then by Hilbert–Schmidt approximation of the two commutators at fixed cutoff. Thus for $(k-i)\epsilon\to t>0$ in a fixed bounded time window,
$$
     -\epsilon^{-2}\mathbb E_{\nu_n} D_{A,n}(i)D_{B,n}(k)
           \longrightarrow \langle a,H^2 T_t b\rangle .         \tag{4}
$$
In particular there is no microscopic time derivative on an error in (18).

## The integrated quantity without a gap cutoff

For an interval of steps $[u,v)$ use $J_A[u,v)=\sum_{u\le i\epsilon<v}D_{A,n}(i)$ with compatible endpoints or consistent rounding. For $r,s>0$ and $g\ge0$ telescope the four terms **before** passing to the limit. The convergence including coincident times in (2) gives
$$
 \boxed{\displaystyle
 -\lim_n\mathbb E_{\nu_n} J_A[-r,0) J_B[g,g+s)
        =\langle a,(1-T_r)T_g(1-T_s)b\rangle .}                 \tag{5}
$$
This includes adjacent intervals at $g=0$. Reflection gives the positive Gram matrix when the intervals are mirror images and the same family is used on both sides. There is no same-step square or assumption on its size. The large-$s$ limit of (5) is the pairing with $(1-T_r)T_g$, since $1-T_r$ kills the stationary space. The error is at most $r\|a\|\|b\|/(\mathrm e s)$.

Consequently [the signed two-time comparison](../09-Boundary-inequalities/YM4_Spherical_Means.md#two-fixed-proportions-at-each-scale) is given by (5) with $r=g=\ell$, $b=U_y a$ and then $s\to\infty$, taking the real part. Its initial quantity uses $r=d$, $g=0$, $b=a$. One may lift the translated operation independently. The law is the original selected Wilson probability throughout. These identities use the exterior geometry and interior labels of (18). They do not assert that (3) is supported in the spherical layer, or bound the first of these limits by the second.

## Eliminating the long interval on both sides

In fact **two equal finite intervals** suffice on each side. Centre the Hermitian input and take one coordinate unit vector $n$. Write
$$
   \mathcal I(r,g,y)=-\lim_n\operatorname{Re}\mathbb E_{\nu_n}
             J_A[-r,0)\,J_{A_y}[g,g+r),
       \qquad
   \gamma=\mathcal I(d,0,0)=\|(1-T_d)a\|^2 ,
$$
where the limit index is independent of the direction and $A_y$ is the spatial translate. For a compatible displacement the same cutoff representative may be spatially translated, by near-face covariance and the selector averages. For general displacements one may use the lift for the translated operation, or take compatible displacements tending to the prescribed one after (5).

The original (AL) is equivalent, up to constants, to
$$
       \boxed{\displaystyle
          \mathcal I(\ell,2\ell,\ell n)\le C_R\,\gamma,
          \qquad \ell=2^{-j}R\ge 2d,\quad j\ge0 .}              \tag{A}
$$
One direction at each scale suffices. There is no positivity requirement on the translated pairing. Both currents are computed with the original one-step kernels, including when the initial two intervals share an endpoint.

To prove this put
$$
     C_r=\|T_r(1-T_r)a\|^2,\qquad
     J=\max\{\gamma,\max_{d\le r=2^{-j}R\le R} C_r\}.
$$
By (5), with $x=\ell E$ and $|y|\le\ell$, the forward cone gives
$$
 0\le C_\ell-\mathcal I(\ell,2\ell,y)
          \le \theta C_{\ell/2},\qquad
        \theta=\frac{77}{18\mathrm e^2}<1 .
$$
Indeed the multiplier ratio is bounded by $\tfrac12 x^2 e^{-x}(1+e^{-x/2})^2$. Bound the three terms separately using $\sup x^2 e^{-a x}=4/(a^2\mathrm e^2)$. At $d\le r<2d$ use $C_r\le4\gamma$. Thus (A) gives $J\le C(1+C_R)\gamma$.

Here is the required very-low-energy estimate, since the multiplier for $C_R$ has a double zero. For $0<\lambda\le1/d$,
$$
     \int_{0<E\le\lambda} E\,d\mu_a(E)
         \le C\lambda\min(1,(R\lambda)^2)\,J.                    \tag{B}
$$
Each band $[1/r,2/r]$ of the displayed dyadic list has mass at most $C J$ by $C_r$, and the tail above $1/d$ has mass at most $C\gamma$. Write $W=\int_{0<E\le1/R} RE\,d\mu_a$. For a smooth real even probability density $k$ supported in $(-1/4,1/4)$ use $z=\sqrt{RH}\,\widehat k(RH)a$. Then $\|z\|^2\le W+C J$ by summing the preceding bands with rapid decay. The real spatial autocorrelation of $z$ vanishes beyond $3R$. Indeed the time average is supported in a ball of radius at most $R+d+R/4$, so the imaginary part of its correlation with a sufficiently far translate vanishes on an interval of time shifts. Differentiate at zero. Fourier inversion gives a density bounded by $C R^3\|z\|^2$ for the symmetrised spatial momentum measure. The forward cone and $|\widehat k(x)|\ge \cos(1/4)$ for $|x|\le1$ now give
$$
       \int_{0<E\le\epsilon/R} RE\,d\mu_a
                        \le C\epsilon^3(W+C J),\qquad 0<\epsilon\le1 .
$$
Fix a small numerical $\epsilon$ to absorb the first term. The rest of $W$ costs $C_\epsilon J$ by the largest-scale $C_r$ at $r=R$. Thus $W\le C J$. Return to the last estimate for all smaller energies, and sum the dyadic bands for larger ones. This proves (B).

It follows by spectral integration that $D_A(s,d)\le C(d/s)J$ for $d\le s\le R$. Below $1/d$ integrate $d e^{-sE}$ against (B), and on the complementary tail use $C e^{-s/d}\gamma$. In particular (A) implies (AL), since $\gamma\le\delta=D_A(0,d)$. Conversely if (AL) holds with constant $L$, then $C_r\le (r/d) D_A(r,d)$ for $r\ge d$, hence $J\le(1+L)\delta$. Splitting at $\epsilon/d$ and using (B) below that energy gives
$$
                \delta\le C\epsilon J+C\epsilon^{-1}\gamma
                           \le C'\sqrt{J\gamma}
$$
in the last bound choosing $\epsilon=\sqrt{\gamma/J}$. Zero cases follow directly. Thus $J\le C(1+L)^2\gamma$, proving (A). This equivalence does not use a first energy moment of the input.

## Recording all the outcomes of successive measurements

One can retain a square sum over arbitrarily many paths in the relative-power estimate. This includes the original selectors. At each time let $C_{j,\alpha}$ be near operators satisfying
$$
   \sum_\alpha C_{j,\alpha}^* C_{j,\alpha}\le1,\qquad
   \sum_\alpha C_{j,\alpha} C_{j,\alpha}^*\le1 .                  \tag{6}
$$
For example all the projections of any one measurement can be used. At different times the measurements may be incompatible. Let $u_j\ge0$, $\sum u_j=h$ bounded, and take the word
$$
   W_{\boldsymbol\alpha}=
            \prod_{j=1}^m(\mathcal T_{u_j} C_{j,\alpha_j})Y .
$$
The product denotes composition, with the last operation acting first. The length and outcome counts may depend on the cutoff. The following holds for **all** near operators satisfying (6), without a hypothesis on their compressed actions. In the ordered limit
$$
 \sum_{\boldsymbol\alpha}\left\|
    W_{\boldsymbol\alpha}-
       \prod_{j=1}^m(e^{-u_j|L_n|} C_{j,\alpha_j})Y
                    \right\|_2^2\longrightarrow0 .              \tag{7}
$$
The same assertion holds with $\mathcal T_{-h}Y$ in both words, so the first product in that case uses the original placements in (2).

For a suffix $v=C_j\mathcal T_{u_{j+1}} C_{j+1}\cdots Y$, keeping its outcome indices, the ordered upper limit of $\sum\|\mathcal T_b v\|_2^2$ is at most one for each fixed $b>0$, uniformly in the suffix. To prove it put the right power into the selector matrix as in (2), reserving the total positive length $a=b+\sum_{k>j}u_k$. Start with that matrix times its adjoint in the Schatten class of reciprocal exponent $1-2a/S$. At each operation the map $D\mapsto\sum_\alpha C_{j,\alpha} D C_{j,\alpha}^*$ contracts every Schatten norm. This follows at the endpoints by (6) and trace duality, then by interpolation. An empty power $K[t]$ on both sides increases the reciprocal exponent by $2t/S$, with exactly the partition function cost from Hölder. The final exponent is one. This gives the squared bound with the same selector interpolation as in (2), independent of the number of intermediate factors. In particular the negative spectral mass below $-\lambda$ summed over the whole suffix is at most $e^{-2b\lambda}$ in ordered upper limit, so is zero for every fixed $\lambda>0$.

Telescope with absolute-value powers on the outside. These and the columns in (6) are contractions in the direct sum of the outcome spaces. For $b>2h$ and $x\ge0$,
$$
               (e^{u_jx}-e^{-u_jx}) e^{-bx}\le C u_j/b .
$$
Hence the upper limit of the square root in (7) is at most $Ch/b$. Send $b$ to infinity last. With the shifted selector the change in the two end lengths has the same sum, so the argument applies there too. The second word may then use $Y$ by contractivity and the first spectral fact above.

For each fixed finite physical family with lifts satisfying (6), the absolute-value word on the physical sector has a useful direct estimate. Put $U(t)=e^{itH}$, $\alpha_t=\operatorname{Ad}U(t)$, and now use the physical operators in (6). Let
$$
      W_{\boldsymbol\alpha}=C_{1,\alpha_1} T_{u_1} C_{2,\alpha_2}
                           \cdots T_{u_{m-1}} C_{m,\alpha_m},
         \qquad h=\sum_{j<m}u_j .
$$
If $X=X^*$ commutes with every $\alpha_t C_{j,\alpha}$ for $|t|<g$, set $x=(X-\omega(X))1$. Then
$$
 \left(\sum_{\boldsymbol\alpha}
       |\omega([X,W_{\boldsymbol\alpha}])|^2\right)^{1/2}
   \le \{2\langle x,(1-T_h)x\rangle\}^{1/2}
             + C\min(1,h/g)\|x\| .                              \tag{8}
$$
Indeed replace the heats by the real unitary averages with independent symmetric Cauchy times of scales $u_j$. Let $s_j$ be the partial sums, $s_0=0$, and $B=\prod_j\alpha_{s_{j-1}}C_{j,\alpha_j}$. The word at those times is $B U(s_{m-1})$. The columns of $B$ and of $B^*$ both contract in the square sum, by (6) in the two orders. On $\max |s_j|<g$ the vacuum difference for the word is $\langle1,B(1-U(s_{m-1}))x\rangle$. Its averaged square-sum norm is bounded by the first term of (8), using Jensen and the Cauchy sum law. On the complementary event both terms together cost at most $2\|x\|$. At the first exit the remaining independent symmetric sum has probability at least one half of pointing in the exit direction, so the exit probability is at most twice the tail of the final sum. This gives (8). In particular different interior and exterior measurements may be interleaved, using the two memberships for their common commutation interval. Equation (8) does not estimate an arbitrary coherent sum with coefficients of modulus one.

## Analyticity across a whole Euclidean word

There is a stronger estimate at the two specified heat times. It allows coherent matrix products. Use $a=X1$ for a centred Hermitian input and set
$$
  M=\max\left(q_d(a),\max_{d\le r=2^{-j}R\le R}
                         \langle a,(T_r-T_{2r})a\rangle\right),
  \qquad q_d(a)=\left\langle a,\frac{dH}{1+d^2H^2}a\right\rangle .
$$
Let $d\le g\le R$. Take rectangular matrices of bounded physical kernels $C_0,\ldots,C_m$ of compatible sizes, with the outside sizes one. Every entry commutes with $\alpha_t X$ for $|t|<g$. In particular one may use the two sides in [the frequency estimate](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#exact-cancellation) jointly. Use $u_i\ge0$, $h=\sum_{i=1}^m u_i$ and
$$
  W(z)=C_0 U(zu_1) C_1\cdots U(zu_m) C_m,\qquad W=W(i).
$$
The unitaries or heats act diagonally on the auxiliary indices. Let $W^{\rm rev}$ reverse the order, taking adjoints of all the matrices and reversing the gaps. Then $W^{\rm rev}(-\bar z)=W(z)^*$. Put
$$
     N=\sup_{r\in\mathbb R}\max\{\|W(r)1\|,\|W(r)^*1\|\}.
$$
In particular $N\le1$ for matrices of norm at most one, without rank or duration-count factors. For any fixed finite matrices the Euclidean values are selected Gram products. For entries with the lifts above they are also actual ordered insertions by (2), taking finite sums before using the estimates. The estimates are on these limits, so one need not lift a matrix contraction with a prescribed bound on its matrix norm.

There are numerical $c,C>0$ such that if $h\le c g$, then
$$
   f(s)=\langle a,T_s W1\rangle
$$
continues holomorphically through zero, with
$$
        |f^{(k)}(s)|\le C^{k+1} k!\,g^{-k} N\sqrt M
             \quad (k\ge1,\ |s|\le c g).                       \tag{9}
$$
On this neighbourhood, decreasing $c$ to keep the two arguments inside the continuation,
$$
              f(s)=\overline{f^{\rm rev}(-\bar s-h)}.             \tag{10}
$$
Consequently for $W=W^*$ and $0<\ell\le c g$,
$$
 \boxed{\displaystyle
  \left|\operatorname{Re}\langle a,(T_\ell-T_{2\ell})W1\rangle\right|
               \le C\,\frac{\ell(\ell+h)}{g^2}N\sqrt M .}        \tag{11}
$$
One can take the Hermitian part of $W$ throughout. There is no requirement of a smallest gap in the word. For arbitrary bounded scalar tables the real-time norm $N$ need not be bounded by their supremum norm.

In the estimates (9), (11), (16), (19), (20) one can everywhere replace $M$ by the **one** weight $q_g(a)$, without the dyadic maximum. In that version the restrictions $d\le g\le R$ are unnecessary for the spectral argument. Indeed for $0<s\le g$ and $k\ge1$,
$$
     \|H^k T_s a\|\le C^{k+1}k!\,s^{-k}\sqrt{g/s}\,\sqrt{q_g(a)}.
$$
After squaring, put $x=sE$ and bound $x^{2k}e^{-2x}(s/(g x)+g x/s)$ by its supremum. Since the circle and rhombus arguments below use the external heat only through that order of singularity, they apply unchanged with $g$ in place of $d$ in the factor $(1+d/s)^{1/2}$. For uniform constants in the packet estimates keep a fixed upper bound on the physical lengths.

### Proof

For $k\ge1$ and $0<s\le R$ the spectral theorem gives
$$
       \|H^k T_s a\|\le C^{k+1}k!\,s^{-k}
                           (1+d/s)^{1/2}\sqrt M .                \tag{12}
$$
Indeed the bands $[1/r,2/r]$ in the dyadic list have mass at most $C M$ each. Below $1/R$ use $B(R)$ to control the integral of $RE$. Above $1/d$ use $q_d$ and the supremum of $2d E^{2k+1}e^{-2sE}$. In the band sum one may take out $(Ck)^{2k}$ from $(sE)^{2k-2}e^{-sE}$ and sum $(sE)^2 e^{-sE}$ over dyadic intervals. These estimates imply (12).

Set $F(z,t)=\langle a,U(t)W(z)1\rangle$ in the two upper half-planes. The maximum principle applied to scalar matrix elements in $z$ gives $\|W(z)1\|\le N$ there, and likewise for the reverse word. The finite product of the matrix norms supplies boundedness before this use of the principle. For real $r$ with $|r|h<g/4$ and real $|t|<g/2$, the individual times in the ordered product are $t+r\sum_{j\le i}u_j$. Commuting $X$ through it gives
$$
           F(r,t)=\overline{F^{\rm rev}(-r,t+rh)}.               \tag{13}
$$
For fixed real $r$ this glues the upper function in $t$ to the lower function $\overline{F^{\rm rev}(-r,\bar t+rh)}$ across the indicated interval. The common boundary values are continuous. On either semicircle $|t|=g/3$ use (12) with $s=|\operatorname{Im}t|$, on the outside vector in the corresponding order. Multiply the $k$th derivative by $(1-9t^2/g^2)^{k+1}$. On the circle this contributes $(6|\operatorname{Im}t|/g)^{k+1}$, cancelling the singular bound. The maximum principle and division on $|t|\le g/6$ give the right side of (9) there for this real $r$.

For fixed $t=is$, $0<s\le g/6$, the $p$th derivative in $t$ is bounded and holomorphic in the open upper $z$ half-plane. Its bound on the whole boundary is given by (12) times $N$. On $|r|h<g/4$ use the improved bound just obtained. For $|z|h\le g/32$ in the closed upper half-plane the harmonic measure of that real interval is at least $3/4$, by the Poisson kernel. The case $h=0$ is immediate. Interpolation of the logarithms gives
$$
    |\partial_t^p F(z,is)|
      \le C^{p+1} p! \,N\sqrt M\,g^{-p}
                            (g/s)^{(p+1/2)/4} .                  \tag{14}
$$
To bound the $k$th derivative **down to zero**, use Taylor's formula about $i g/6$ with integral remainder of order $p-k$, taking $p=2k+2$. In the remainder the integral in dimensionless variables is bounded by
$$
      \int_0^{1/6} x^{p-k-1-(p+1/2)/4}\,dx\le1 .
$$
Its factorial cost is $p!/(p-k-1)!\le C^{k+1} k!$. The Taylor terms obey the same bound by (12) and the binomial formula. This proves the derivative bounds up to zero uniformly on the indicated $z$ set. The next derivative gives continuity down to the boundary, uniformly for fixed $k$. The value itself follows by integrating the first derivative. The Taylor series now gives continuation on a common disc of radius $c_0 g$, and the bounds on a smaller disc follow by summing the differentiated series. The continuations are holomorphic in the open half-disc of $z$ and continuous up to its diameter, by locally uniform convergence.

In (13) replace the right side by $\overline{F^{\rm rev}(-\bar z,\bar t+h\bar z)}$. For $|z|h$ and $|t|$ sufficiently small compared with $g$ this is defined by the continuations. The two functions agree first at real $z$ by (13) and uniqueness in $t$, then in the upper half-disc by boundary uniqueness in $z$. Set $z=i,t=is$ to get (10). If $W=W^*$, the two Euclidean functions agree, so the real derivative vanishes at $-h/2$. Integrate the second-derivative estimate (9) first from this midpoint and then over $[\ell,2\ell]$. This proves (11).

## Arbitrary functions of the observed labels

Here one can eliminate the real-time norm $N$ entirely. Use [the joint interior and exterior readings](../10-Time-faces/YM4_Endpoint_Cancellation.md#both-sides-in-the-same-prediction) with a common positive clearance $g$ in the commutation statement there, $d\le g\le R$, and a fixed compact enclosure. Write $B_{j,i}$ for the row effects at time $j$ in a finite partition, including the case of true sharp multipliers. In the previous proof use the common reducing space there, on which the vacuum column of the extension of $X$ is the same $a$. In particular (12) has exactly the original $M$.

Let $0=t_0<\cdots<t_m=h$, $u_j=t_j-t_{j-1}$, $\sigma=\min_j u_j$, and let $D$ be any bounded complex table of the labels. Write
$$
 W(z)=\sum_{\mathbf i}D_{\mathbf i}
        B_{0,i_0} U(zu_1) B_{1,i_1}\cdots U(zu_m) B_{m,i_m},
 \qquad W_+=\tfrac12(W(i)+W(i)^*).
$$
For positive numerical $c,c_1$ sufficiently small assume
$$
        h\le \min(1,c g),\qquad
     \left(1+\sum_{j=1}^m u_j^{-6}\right)e^{-c_1 g/h}\le 1 .    \tag{15}
$$
For example at fixed $g$ this permits $\sigma\ge h e^{-c_1 g/(8h)}$ for all sufficiently small $h$, since $m\le h/\sigma$. Let $b=\|D\|_{L^2(\nu)}$ on the **actual joint law**, $K=\|D\|_\infty$. For some $0<\theta\le C e^{-c_1 g/h}<1/2$ and $0<\ell\le c g$,
$$
 \boxed{\displaystyle
 \left|\operatorname{Re}\langle a,(T_\ell-T_{2\ell})W_+1\rangle\right|
      \le C\frac{\ell(\ell+h)}{g^2}\sqrt M\, b^{1-\theta} K^\theta .} \tag{16}
$$
For the unsymmetrised $W(i)$ the absolute complex pairing costs $C(\ell/g)\sqrt M\, b^{1-\theta} K^\theta$. Constants may depend on the compact enclosure and $R$. There is no term with $\|X\|$. In particular $b^{1-\theta}K^\theta\le C(b+\exp(-e^{c_1 g/(2h)})K)$ after decreasing $c$. The following argument explains why the real-time norm of a table, which may depend on its number of labels, does not enter (16).

For finite label counts the table has a finite rectangular matrix presentation, for example by retaining the complete history of indices. Apply the continuation (9)–(10) with its finite but uncontrolled $N$. It supplies existence on discs of numerical radii, uniform in the presentation. At $z=i$ the two vacuum norms are bounded by $b$ by conditional expectation. For $0<\operatorname{Im}z\le 3$ the [sum of damped row norms (10)](../10-Time-faces/YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors) gives
$$
      \|W(z)1\|+\|W^{\rm rev}(z)1\|
        \le 2 K \exp(C L (\operatorname{Im}z)^{-6}),
              \qquad L=1+\sum_j u_j^{-6}.                       \tag{17}
$$
Indeed first sum the leftmost label with the others fixed, at cost $K$. Apply the second bound of (10) to the next label, working inwards, with the real translation next to each heat unitary. At widths larger than one retain one unit of heat. Reverse the argument for the second norm.

Take $k=1,2$. We first bound $\partial_t^k F(i,r-i\alpha h)$ for $-1\le\alpha\le2$, $|r|\le c_2 g$, with $c_2$ sufficiently small. Use the rhombus $|\operatorname{Im}w|<\eta(1-|\operatorname{Re}w|)$ with $\eta>0$ a small fixed number. In its closure put
$$
           z=i(1-w^2),\qquad t=r+\lambda g w-\alpha h z ,
$$
with $\lambda>0$ fixed sufficiently small for the common continuation and $h/g$ sufficiently small compared with $\lambda\eta$. The entire image is in that continuation. On the upper edges $\operatorname{Im}t\ge c_3 g(1-|\operatorname{Re}w|)$, and on the lower edges $-\operatorname{Im}(t+h z)$ has the same lower bound. Indeed $1-|\operatorname{Re}w|\le\operatorname{Im}z\le 3(1-|\operatorname{Re}w|)$. On the upper edges use the original order and on the lower ones the reversed order from (13) continued in $z$. By (12) and (17) the modulus of the derivative is at most
$$
        C K\sqrt M\, g^{-k}\exp(C L (1-|\operatorname{Re}w|)^{-6}).
$$
Multiply by $\exp(-C' L(1-w^2)^{-6})$. For small $\eta$ the real part of $(1-w^2)^{-6}$ dominates a positive multiple of the singular factor on the whole rhombus. The product extends by zero at the tips since for fixed finite tables the continuation is bounded there. The maximum principle at zero gives the bound $C K\sqrt M\,g^{-k}e^{C'L}$ throughout the indicated rectangle. This step has used the Wilson estimate on complex internal gaps, with the external derivatives on $a$.

On the horizontal edges of that rectangle in $t$, the original and reversed orders with positive outer heat $h$ instead give $C b\sqrt M\, h^{-k}(1+d/h)^{1/2}$. At $|\operatorname{Re}t|\le c_2g/2$ the harmonic measure of the vertical edges is at most $C e^{-2c_1 g/h}$. For example use the harmonic majorant proportional to
$$
     \frac{\cosh(\operatorname{Re}t/(2h))
                  \cos((\operatorname{Im}t+h/2)/(2h))}
                 {\cosh(c_2g/(2h))}
$$
with a numerical prefactor. Interpolate the logarithms and apply (15). The derivative in this narrower rectangle is bounded by
$$
            C b^{1-\theta}K^\theta \sqrt M\,
                                  h^{-k}(1+d/h)^{1/2} .           \tag{18}
$$
Zero norms are handled by decreasing positive majorants. To replace the length in the bound by $g$, use a circle in $t$ of radius $c_2g/4$ about zero. Above the rectangle use (12) with heat $\operatorname{Im}t$ and below it with heat $-\operatorname{Im}t-h$, using $b$ in both. Inside use (18). Multiply the derivative by $(1-(4t/(c_2g))^2)^{k+1}$. Its modulus on the circle supplies a factor $C(|\operatorname{Im}t|/g)^{k+1}$, absorbing all three losses since $d\le g$. The maximum principle gives $C b^{1-\theta}K^\theta\sqrt M\,g^{-k}$ on the concentric half disc. Use (10) and integrate as for (11). This proves (16).

The estimates extend by bounded conditional approximation to the joint sigma field. For cutoff-dependent exterior labels one uses the [rectangular projection for growing tables](../10-Time-faces/YM4_Endpoint_Cancellation.md#tables-growing-with-the-cutoff) at fixed times, for both endpoint means. It preserves the two vacuum pairings and increases neither $b$ nor $K$. For the sharp variables use continuity partitions first. Only after this limit may the time mesh in (15) vary.

## Prediction of the original, unsmoothed row column

Use the common row process $V_t$ of [the selected law (26)–(27)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). Denote the joint field in (15) by $\mathcal B$. There is an exponent $p=p(h/g)$ with
$$
           1<p<2,\qquad 2-p\le C e^{-c_4g/h}
$$
for which, without a preliminary time average of the spherical observation,
$$
 \left\|\mathbb E_\nu[\overline{V_0 a}-V_h a\mid\mathcal B]\right\|_p
                           \le C(h/g)\sqrt M .                  \tag{19}
$$
Thus the real part is an increment and the imaginary part a sum. For $L>0$ let
$$
    D_L=\overline{V_{-L}a}-\overline{V_{-2L}a}
                                 +V_{h+L}a-V_{h+2L}a .
$$
At $L\le c g$,
$$
            \|\mathbb E_\nu[D_L\mid\mathcal B]\|_p
                        \le C L(L+h)g^{-2}\sqrt M .             \tag{20}
$$
The four rows use the same history. In (20) no adjoint invariance of the table against which one pairs the prediction is required.

Indeed $f(s)=\mathbb E_\nu[\overline{V_{-s}a}\,D]$ and $\overline{f^{\rm rev}(s)}=\mathbb E_\nu[D\, V_{h+s}a]$ for $s\ge0$, by conditioning and reversal. By (10) the second is $f(-s-h)$ near zero. The derivative estimate with $b^{1-\theta}K^\theta$ proved after (18) bounds $f(0)-f(-h)$ and the symmetric difference of the two pairs in (20). This uses no energy domain of $a$.

To pass to norms, decrease $c$ so that $\theta$ is sufficiently small and use $q=2+\sqrt\theta$, $p=q/(q-1)$. For $D$ of $q$-norm one the part with $|D|\le e^{1/\theta}$ has $b^{1-\theta}K^\theta\le e$. On $e^j<|D|\le e^{j+1}$ with $j\ge\lfloor1/\theta\rfloor$ the bound is at most $e^{\theta(j+1)-(1-\theta)(q-2)j/2}$. These bounds sum to a numerical constant, since the first term decays exponentially in $1/\sqrt\theta$. Apply this to a disjoint truncation, then dualise. All estimates used here concern correlations of the selected measures.

In fact the continued insertion on the measured history is a random variable with values analytic in its position in $L^p(\mathcal B)$. The position measured from the left endpoint is $-s$. At zero the variable is $\mathbb E[\overline{V_0a}\mid\mathcal B]$. Each derivative near zero is obtained by the same duality from the corresponding derivative of $f$. Cauchy's formula on the common smaller disc for the first derivative gives the factorial bounds for the higher ones, so the Taylor expansion converges in $L^p$. For finite tables the continuation at an interior position agrees with inserting $X$ between the two surrounding heat factors. Indeed moving the insertion inside a gap gives that holomorphic function on the corresponding open strip, and commutation on the horizontal boundaries identifies the successive orders by gluing. For general tables the continuation is uniquely determined by the exterior row correlations. A general interior insertion need not equal the conditional expectation of the ordinary row variable at that position.

## Exact second moment across one spatial plane

For all histories on the opposite side of a single spatial plane one can take $p=2$ without (15), even for readings of every microscopic time between the endpoints. The norm on the right can be taken at one frequency. Assume $X=X^*$ and $\alpha_r X$ belongs to the left physical wedge for every $|r|<g$, with [the single-cut lifts](../../../FACTORIALITY_4D.md#L1798) on that wedge. Use arbitrary bounded compact readings strictly on the right and take their closure. Use the positive selectors symmetric about the two planes. No common half-space lift for two different cuts is needed.

Let $P$ generate the tangential Euclidean time translations $V^x_u=e^{iuP}$ on the surviving spatial reflection space of the ordinary readings. Use the [two-cut functional with both external packets empty](../10-Time-faces/YM4_Exterior_Histories.md#a-common-operator-on-the-full-space-of-compact-readings) for $X$, written $L_X(F)=\langle \xi_X,[F]_x\rangle$. Then
$$
        \|\xi_X\|\le\|a\|,\qquad
        \xi_{\alpha_r X}=e^{-rP}\xi_X\quad (|r|<g),              \tag{21}
$$
where $a=X1$. For the first inequality retain the [squared kernel identity](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1371) before the operator norm bound. Its right side at the cutoff is
$$
           \left\langle Y,(B_n\otimes\overline{B_n})Y\right\rangle
                    \le \|B_n^*Y\|\,\|B_nY\|.
$$
Here the tensor product is over the common plane variables as in the two-cut identity, $Y$ is the normalised time-boundary vector and $B_n$ is a reducing left lift. Reflection in the spatial plane and the reality of the empty selected integral give equality of the reflected factor norm with $\|B_nY\|$. The two actions give $\|a\|^2$ in the limit. This proof keeps both time faces. It does not shift a microscopic lift through the remote time face.

For the second claim the vector in (21) depends real linearly on the Hermitian column. Indeed its values on upper right packets are $\langle a,[F]\rangle$, and time translation of any right packet into the upper half followed by tangential analyticity determines all values. Thus $r\mapsto \xi_{\alpha_r X}$ is norm continuous by the first bound. With $q=[F]_x$ write
$$
           f(r,u)=\langle \xi_{\alpha_r X},V^x_u q\rangle .
$$
At all sufficiently large positive $u$ this is $\langle e^{irH}a,[\tau_u F]\rangle$, so $\partial_r f=i\partial_u f$. The identity holds for every real $u$ by integrating in $r$ against a smooth compactly supported test function first, then using the tangential analytic strip of $q$. A strict spatial clearance suffices. Hence weakly $\partial_r\xi_{\alpha_r X}=-P\xi_{\alpha_r X}$. To justify spectral truncation, the span of these $q$ is a core for $P$. It is dense and invariant under $V^x_u$. For example convolve translated vectors with a smooth compactly supported time density, approximate the integral in graph norm by sums and then use density before convolving and an approximate identity. On each bounded spectral interval the weak equation has the bounded-generator exponential solution. Exhaust these intervals to prove (21).

Take a fixed smooth even probability density $k$ in $(-1/2,1/2)$ and $k_g(r)=g^{-1}k(r/g)$. For $j\ge1$, apply (21) to the real average with weight $k_g^{(j)}$. Its spatial multiplier is
$$
          P^j\int k_g(r)e^{-rP}\,dr .
$$
The integral multiplier is at least one, by evenness and positivity. The time-column norm squared of the same average is $\int E^{2j}|\widehat k(gE)|^2\,d\mu_a(E)$. In particular
$$
    \|P^j\xi_X\|^2
          \le C_j g^{-2j} q_g(a),
     \qquad q_g(a)=\langle a,gH(1+g^2H^2)^{-1}a\rangle .         \tag{22}
$$
The scalar estimate follows from rapid decay and $j\ge1$. All the averages can first be taken as finite real sums, using weak operator integration and convergence on the vacuum. The exponential multiplier is evaluated first on compact spectral intervals.

For a bounded joint reading $D$ on the right between $0$ and $h$, $\|[D]_x\|\le\|D\|_2$ by reflection. Pair $V^x_u[D]_x$ with $\xi_X$ at $u=0,-h$ for the two orders, taking the one-sided limits at the endpoints as in the exterior note. Apply (22) with $j=1,2$. In (19) and (20) with the complete right-hand history as conditioning field this gives respectively
$$
             C(h/g)\sqrt{q_g(a)},\qquad
             C L(L+h)g^{-2}\sqrt{q_g(a)}                         \tag{23}
$$
as **second-norm** bounds, for every $h,L>0$. In the second case use the scalar difference $f(0,L)-f(0,2L)+f(0,-h-L)-f(0,-h-2L)$, integrating the second derivative. No number of temporal levels occurs. This one-plane assertion uses the outer membership alone.

## Allowing times to coalesce in the two-sided estimate

Equations (16), (19) and (20) also hold with (15) replaced by
$$
        h\le1,\qquad
        \left(\sum_{j=1}^m\sqrt{u_j}\right)^2\le c g,\qquad
                        (1+h^{-6})e^{-c_1g/h}\le1 .             \tag{24}
$$
The minimum gap has disappeared. For example $mh\le c g$ suffices for the middle condition irrespective of the relative sizes of the gaps. There is no bound on the number of labels at the individual times. The last condition holds for all sufficiently small $h$ at fixed clearance.

### Varying just one gap

Use independent complex **lengths** $z_j$ in the upper half-plane, with $U(z_j)$ between the corresponding rows. Denote the word by $W(\mathbf z)$. For all purely imaginary lengths of bounded total magnitude its norm is at most $K$ by the selected probability representation. If only the $j$th length has a real part and $s=\operatorname{Im}z_j>0$, then
$$
              \|W(\mathbf z)1\|\le K\exp(C(1+s^{-6})).           \tag{25}
$$
Indeed fix the entire tuple $\beta$ of labels strictly after this gap. The prefix summed with that column of the table has norm at most $K$. The suffix vector $R_\beta1$ is the column of the corresponding history event. Sum $\|T_s R_\beta1\|$ using the [spacetime partition estimate (8)](../10-Time-faces/YM4_Separated_Rows.md#partitions-of-entire-spacetime-packets) for this whole packet. Its logarithmic cost is at most $C(1+s^{-6})$. To check the dependence, enclose the two reflected histories in one large cell of fixed size. In the final temporal cut in that proof keep normal gaps at least $c s$ and round the occupied widths outwards on a compatible grid of step $\delta$ comparable to a sufficiently small fraction of $s$ for $s\le1$. There are only four temporal groups. The doubled time widths in the matrix-entry proof are multiples of $\delta$. The [short-period pressure bound there](../10-Time-faces/YM4_Separated_Rows.md#retaining-the-time-direction) costs $C\delta^{-4}(1+|\log\delta|)$ in the logarithm on each of the boundedly many auxiliary quotients. The same estimate applies to the positive spare traces at the final spatial cut. Shorten $s>1$ to one by contraction. No subdivision at intermediate label times occurs. This proves (25) on the mesh, then for real positive heat lengths by strong continuity at fixed label counts. The reverse word has the same estimate.

Write $s_j=\operatorname{Im}z_j>0$ and $\omega_j=\operatorname{arsinh}(2\operatorname{Re}z_j/s_j)$. If $\sum|\omega_j|\le1/2$, then
$$
    \|W(\mathbf z)1\|
        \le K\exp\left(C\sum_j|\omega_j|(1+s_j^{-6})\right).      \tag{26}
$$
Substitute $i s_j(1+\frac12\cos w_j)$ for the lengths. For $|\operatorname{Im}w_j|\le1/2$ all imaginary lengths remain comparable with $s_j$. The logarithm of the supremum of the vector norm over the real parts is convex in the vector of imaginary parts by the three-lines theorem on each segment. At zero the bound is $\log K$, at each signed coordinate vertex of length $1/2$ use (25). At $w_j=\pi/2+i\omega_j$ the substitution gives exactly $z_j$. Convexity proves (26).

### A deformation adapted to all the gaps

For finite tables the common continuation used in (13) holds for independent lengths with $\sum |z_j|\le c_0 g$ and $\operatorname{Im}z_j\ge0$, on a disc $|t|<c_0g$ with $c_0$ sufficiently small. In (13) the total shift is now $\sum z_j$, with reversed, negative conjugate lengths in the reverse word. Indeed for any such tuple write $z_j=x_j+i y_j$ and apply the proof of (14) on the line $x_j+\zeta y_j$. On the required real interval the cumulative displacements are bounded by $\sum |x_j|+|\operatorname{Re}\zeta|\sum y_j$. The finite sum of presentation bounds suffices for existence, uniformly in the tuples. The external Taylor coefficients at $t=0$ are locally uniform limits from positive imaginary $t$ by the derivative estimates. This gives joint holomorphy in the open upper variables, with continuity on the real faces. The reverse identity follows on the same lines by boundary uniqueness. Here only the existence of the continuation is used.

Put $D_0=\sum\sqrt{u_j}$, $a_j=\sqrt{u_j}/D_0$, $\delta_j=u_j/h$. Use the rhombus of (17)–(18) and set, with a fixed integer $b_0=10$,
$$
  v_j(w)=1-\left(\frac{\delta_j}{\delta_j+1-w^2}\right)^{b_0},
  \qquad z_j(w)= i u_j \left(\frac{v_j(w)}{v_j(0)}\right)^{a_j}.
$$
Use principal powers. For $\rho=1-|\operatorname{Re}w|$ on the closed rhombus off the two tips, the number $1-w^2$ has modulus comparable to $\rho$ and argument at most $C\eta$ in modulus. Thus
$$
  |v_j(w)|\asymp\min(1,\rho/\delta_j),\qquad
  |\arg v_j(w)|\le C\eta\min(1,(\delta_j/\rho)^{b_0}).
$$
For instance expand $1-(1+z)^{-b_0}$ at zero for $z=(1-w^2)/\delta_j$ small and use the displayed power for large $z$. On the remaining compact interval about the positive ray the function is positive on the ray and has bounded logarithmic derivative. In particular every $s_j(w)=\operatorname{Im}z_j(w)$ is positive and comparable to $u_j\min(1,\rho/\delta_j)^{a_j}$. Choose $\eta$ small. Then $\sum|\omega_j|\le C\eta\sum a_j\le1/2$. For $\delta_j\ge\rho$ one has $s_j\ge c h\rho$, whereas for $\delta_j<\rho$ one has $s_j\ge c h\delta_j$ and $|\omega_j|\le C a_j(\delta_j/\rho)^{b_0}$. By (26) the logarithmic cost over $K$ is at most $C(h\rho)^{-6}$, irrespective of the smallest gap.

Use the external variable
$$
    t=r+\lambda g\sum_j a_j\big((1+w)^{a_j}-(1-w)^{a_j}\big)
                              -\alpha\sum_j z_j(w)
$$
with the same small $\lambda$, $|r|\le c_2g$ and $-1\le\alpha\le2$. At zero the original lengths and external position are recovered. On an upper edge the imaginary part of the middle term is at least
$$
                  c\lambda\eta g \sum_j a_j^2 \rho^{a_j}.
$$
Indeed the two imaginary parts have opposite signs before subtraction and the argument at the nearer tip has modulus $\arctan\eta$. On a lower edge the sign reverses. On the other hand
$$
        \sum_j s_j(w)\le C D_0^2 \sum_j a_j^2\rho^{a_j},
$$
since $\delta_j\ge a_j^2$ and $a_j^{-2a_j}$ is uniformly bounded. Thus (24) leaves at least $c' h\rho$ of external heat on the upper edges and in the reverse order on the lower edges. The sum of the moduli of the internal lengths stays at most $C h$, and the whole deformation stays within the common continuation. Endpoint values at the tips are obtained with all lengths zero.

Use (12) on the external derivative and (26) on the word. The rhombus argument now uses the factor $\exp(-C'h^{-6}(1-w^2)^{-6})$ and bounds the derivative at the centre by $C K\sqrt M\,g^{-k}\exp(C'h^{-6})$ for $k=1,2$. Polynomial losses from the external heat are absorbed using $g\le R$ and the tip factor. The horizontal estimates in (18) are unchanged. The last condition in (24) therefore suffices for exactly the same interpolation and the same conclusions. All finite label and time configurations precede the ordered limits and subsequent refinements, just as for (16).

## A whole interval of measurements between two heat factors

There is a stronger form of (25) permitting many complex gaps at once. We first prove a summability statement for **operator norms**. On $\mathcal H_c$ take a finite partition by compact history events $E_i$ in a fixed box over $[0,b]$, $0\le b\le b_*$. Write $Y_i$ for the interval operators, including all the ordinary propagation in $[0,b]$. It suffices to use partitions of finite strings of compact row readings as above. For $0<s\le1$,
$$
                   \sum_i\|T_s Y_i T_s\|\le \exp(C s^{-5}).        \tag{27}
$$
The constant is uniform in the internal time positions, their number, the label counts, and $b$. The operators $Y_i$ need not be self-adjoint. Use the compact-reading space before any restriction to a reducing subspace.

For $D$ a scalar function of the labels put $Y_D=\sum_iD(i)Y_i$. Its norm is bounded by $\|D\|_\infty$, by conditioning the two end vectors in the selected probability. First work with compatible placements and actual partitions on the lattice. We apply the [comparison array estimate (3)–(6)](../10-Time-faces/YM4_Face_Operators.md#a-displaced-array) with a **fixed large** time cell $w$, the same for all $s$, and place the whole interval at its centre. Choose $w$ so that the eight distinct offsets in the array have pairwise differences larger than $4b_*+4$. Take the spatial cell side much larger than $w$ with the usual compatible period ratio. The result for a fixed $s_*\ge w$ is
$$
 \|T_{s_*}Y_D T_{s_*}\|
      \le C\|D\|_\infty^{1-\alpha}
           \|\widehat T(c)\widehat Y_D\widehat T(c)\|_2^\alpha
                  \quad(c,\alpha>0).                            \tag{28}
$$
Here the hat denotes the full fixed-period transfer on the comparison cube, in excitation units. In that space $\|\widehat Y_D\|\le\|D\|_\infty$ by pointwise domination of the interval kernel by the unmarked one. The same fixed cube, extraction, and $c$ can be used for all the labels of a partition.

To check (28), the first interval-power bound treats the packet as a single interval with the two end heats. One can use the Hermitian parts of the sandwich, reflecting and conjugating the entire packet in the same time cell for the adjoint. Each occupied interval in a spatial transfer is bounded by the product of the supremum norms by positivity, even before the temporal offsets are distinct. The two empty spatial gaps give analytic discs for each offset as in (4) of the array estimate. Their radii can be made sufficiently large compared with $w$ by choice of the spatial cell. Once displaced, **each entire history** has a positive spare time on the two sides. Reserve $c$ on each side and apply trace Hölder, with the Hilbert–Schmidt bound on every such factor. The reflected and adjoint factors have the same bound by the lattice symmetries. At fixed period the shorter heat traces permit energy truncation before passing the products to the limit. The three polynomial extrapolations followed by the array root give (28) just as in [the compact-face estimate (9)](../10-Time-faces/YM4_Remote_Labels.md#summable-approximation-on-the-compact-face). In particular the proof has not placed eight overlapping histories at disjoint times in a cell of width comparable to $s$.

At this fixed comparison period the number of energies, counting multiplicity, through $E\ge1$ is at most $\exp(C E^{5/6})$. Indeed use the [short-period bound](../10-Time-faces/YM4_Separated_Rows.md#retaining-the-time-direction) for the logarithm of the excitation heat trace, at most $C t^{-5}$ on $0<t\le1$, and $t\asymp E^{-1/6}$. For the excitation normalisation one may use the pressure subtraction between the traces at $t$ and $2t$, as in [the fixed-period calculation (20)](../../../FACTORIALITY_4D.md#L386).

Choose a linear map $P_E$ on scalar tables retaining the matrix of $\widehat Y_D$ on both energy spaces through $E$. Its rank and norm are at most $\exp(C E^{5/6})$ by lifting a unit basis of the finite-dimensional quotient with dual norms one, as in (8) of the compact-face approximation. The residual has a vanishing square block. Its comparison sandwich therefore has Hilbert–Schmidt norm at most $C e^{-c E/2}\|(1-P_E)D\|_\infty$, by removing half the heat from the high end. By (28) the residual at $s_*$ is bounded by $\exp(C E^{5/6}-c' E)\|D\|_\infty$. At zero heat it costs at most $\exp(C E^{5/6})\|D\|_\infty$. Interpolate **these errors** in both outside heats, by the three-lines theorem with unitary imaginary powers. This gives
$$
       \|T_s Y_{(1-P_E)D} T_s\|
              \le \exp(C E^{5/6}-c''s E)\|D\|_\infty .           \tag{29}
$$

For a linear map $A$ of rank $q$ on the tables with values in bounded operators, $\sum_i\|A1_i\|\le q\|A\|$. Expand in a unit basis of the range with norm-one coordinate functionals. Each scalar row has sum of absolute entries at most $\|A\|$. Apply this to the first approximation and the differences between $P_E$ and $P_{2E}$, at dyadic $E$. Their norm bounds are given by (29), with the rank absorbed in $C E^{5/6}$. The resulting series is bounded by $\exp(C' s^{-5})$, since $C E^{5/6}\le c''s E/2+C' s^{-5}$. This proves (27). At fixed finite label sets other positive gaps follow by approximation with compatible gaps and lower semicontinuity of operator norm. One may pass to the genuine sharp labels by the same bounded approximation as in (16). All constants precede refinement.

## A bound using the entropy of the time intervals

In (24) one can replace the middle condition by the weaker
$$
          \sum_{j=1}^m u_j\log(3h/u_j)\le c g .                 \tag{30}
$$
In particular $h\log(3m)\le c g$ suffices, with **no** lower bound on any gap. This also permits infinitely many accumulating observation times when (30) holds on every finite submesh, by conditional approximation of functions of the observations. For a refinement the left side can only increase.

Use the independent lengths above. Suppose first that only a specified set of $j$ lengths has nonzero real part, and all imaginary lengths are positive with bounded sum. Group all measurements between these designated gaps into their whole history labels. The leftmost group summed with the remaining labels fixed costs $K$ in norm. At each other group reserve half of each neighbouring designated heat and apply (27), using $T_s1=1$ at the last end. The intervening real-time unitaries are contractions. Thus if the smallest designated imaginary length is at least $r\le1$, the norm of $W(\mathbf z)1$ and of the reversed vector is at most
$$
                           K\exp(C j r^{-5}).                    \tag{31}
$$
Use the reversed tuple with the corresponding order of lengths. The unperturbed gaps have no minimum in this bound.

Now order the gaps by decreasing $u_j$, writing the indices in that order for estimates only, and set $\delta_j=u_j/h$. On the same rhombus use $v_j(w)$ as before but put $z_j=i u_j v_j(w)/v_j(0)$, without the fractional power. Thus $s_j\asymp h\min(\rho,\delta_j)$ and $|\omega_j|\le C\eta \min(1,(\delta_j/\rho)^{10})$. Make the changes in the cosine variables of (26) one coordinate at a time in the indicated order. At the real diameter of the new variable the previous bound holds uniformly in the remaining real cosines. On the edges of the strip of half-width $1/2$ use (31) with $r$ comparable to $h\min(\rho,\delta_j)$. The logarithmic cost over $K$ is therefore at most
$$
         C h^{-5}\sum_j j\min(1,(\delta_j/\rho)^{10})
                                   \min(\rho,\delta_j)^{-5}
                     \le C h^{-5}\rho^{-7}.                      \tag{32}
$$
Indeed $j\le1/\delta_j$. There are at most $1/\rho$ terms with $\delta_j\ge\rho$. For the others use $\sum_{\delta_j<\rho}\delta_j^4\le\rho^3$. The one-coordinate interpolations take suprema over all real parts of the cosine parameters, so no simultaneous bound on $\sum|\omega_j|$ is needed.

For the external displacement use
$$
       t=r_0+A\sum_j u_j
                       \log\frac{1+\delta_j+w}{1+\delta_j-w}
                                  -\alpha\sum_j z_j(w),
$$
where $A$ is a sufficiently large numerical constant and the logarithm is the difference of the principal logarithms. Each logarithm has modulus at most $C\log(3/\delta_j)$, so (30) keeps this inside the common continuation. On the upper edges its imaginary part is at least $c'\eta\min(1,\rho/\delta_j)$, by the argument of the end nearest the tip. On the lower edges the sign reverses. Thus $A$ can be chosen so that the original and reversed external heats on the respective edges are at least $c'' h\rho$. Take $c$ smaller after this choice. At zero the logarithms vanish. Use (32) in the rhombus argument with $\exp(-C h^{-6}(1-w^2)^{-7})$, decreasing $\eta$ for the seventh power. This gives exactly the rectangle bound after (26), and hence (16), (19) and (20) under (30) and the two remaining conditions of (24). This proof gives no uniform assertion for all temporal meshes at a fixed $h/g>0$.
