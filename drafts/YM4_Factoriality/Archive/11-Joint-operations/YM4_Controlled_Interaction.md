# Independent displacements with one unrestricted polar algebra

Use the prescribed radius and the two separated polar regions of [the controlled-operation calculation](YM4_Polar_Operations.md). The first region contains the genuine sharp Wilson measurements. In the second region allow **the whole polar algebra**. Let $A$ be Hermitian in their join. Put $K=\inf_c\|A-c1\|$, $L=1+\log(R/d)$ and use $J,\gamma,C_\ell$ of [the adjacent-interval comparison](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides). For every fixed $C_0$ the following holds with a constant independent of the measurements, dimensions, and choice of operation:
$$
      K^2\le C_0 L^2 J\qquad\Longrightarrow\qquad
            D_A(s,d)\le C(d/s)D_A(0,d),\quad d\le s\le R .       \tag{1}
$$
We use the same common compact link enclosure of the sharp measurements and fixed positive intergroup gap as in that calculation. The second region has no hypothesis on its link representatives. In particular its operations need not be jointly measurable under a Euclidean probability. We work in units $R=1$ below.

It suffices to work with $A=\sum_i P_i B_i$, where $(P_i)$ is a sharp partition in $X$ and the $B_i$ are Hermitian in $Y$. All constants must precede its refinement. Set $p_i=\omega(P_i)$, $b_i=B_i1$, $\delta_i=\langle b_i,(1-T_d)b_i\rangle$ and $p_{ij}=\omega(P_i T_d P_j)$. Denote the product drop by
$$
        \delta_*=\sum_i p_i\delta_i+
                \tfrac12\sum_{ij} p_{ij}\|T_{d/2}(b_i-b_j)\|^2 .
$$
In particular $\sum_{ij}p_{ij}\|b_i-b_j\|^2\le C\delta_*$. This follows by adding the two losses with $1-T_d$ in the squared norm.

## The part with both marginal operators zero

For now assume
$$
       \omega(B_i)=0,\qquad \sum_i p_i B_i=0,\qquad
       \sup_i\|B_i\|\le C L,\qquad \delta_*\le C .                \tag{2}
$$
Write $A(u,v)$ for the displacement of $X$ by $u e_X$ and $Y$ by $v e_Y$. The parameters stay in a short interval $[-b,b]$ with all the margins fixed. Uniformly there,
$$
         \delta_d(A(u,v))\le C,\qquad
                   \sum_i p_i\|b_i\|^2\le C L .                 \tag{3}
$$
The first follows from the initial-change comparison in [the proof of (22)](YM4_Polar_Operations.md#an-estimate-for-the-initial-changes-with-incompatible-operations) at those placements. The second follows from (AM) and the band sum on each centred $B_i$. For the real time translates $\alpha_t=\operatorname{Ad} e^{itH}$ we use
$$
   \|(\alpha_t B_i-B_i)1\|^2\le C T(t)\delta_i,\qquad
                         T(t)=1+\log(1+|t|/d),\quad |t|\le1 .    \tag{4}
$$
Indeed below $1/d$ each band above one has mass $O(\delta_i)$ by (AM), and the whole bottom below one has the same bound by (B). The tail above $1/d$ costs $O(\delta_i)$. Sum with the weight $\min(4,t^2 E^2)$. All fixed powers of $T(t)$ have bounded integrals against $d\,dt/(\pi(d^2+t^2))$.

Let $n$ be the ceiling of a sufficiently large fixed multiple of $1+\log L$. Use the [same reproducing kernel and shifted grid as in (5)](YM4_Polar_Interaction.md#the-average-in-just-one-argument) with
$$
       \theta=1/16,\qquad \nu=1/64,\qquad \eta=1/2048,\qquad
       N=\lceil L^\theta\rceil,\qquad h=2b/N .
$$
The grid weights $a_k$ satisfy $\sum |a_k|\le C$, $\max |a_k|\le C n/N$. We prove for the average in **either** argument, holding the other fixed, that
$$
            n\,\delta_d\left(\sum_k a_k A_k\right)\to0 .         \tag{5}
$$
Here $A_k$ denotes $A$ with that one argument at the $k$th grid point. All convergence is uniform in the common grid offset. The two arguments have different proofs.

We use a consequence of [the grid-band calculation (4)](YM4_Polar_Concentration.md#energy-bands-for-a-subset-of-the-grid). For disjoint subsets of at most four grid positions in total, the absolute covariance of two Hermitian observations is bounded by the product of their vacuum norms times
$$
                            \rho=C(1+\log N)/L .                 \tag{6}
$$
Use the version for at most four offsets and the circle of radius $c h$ in that proof. The estimate remains valid if the assignments have time shifts of modulus at most $\sqrt d$, by using thickness $C\sqrt d$ and logarithm comparable to $L$. For sharp label functions this gives the same bound for a pairing of two Hilbert-valued functions after subtracting their means. Expand in an orthonormal basis and use Cauchy–Schwarz over the components. It also bounds the norm of the expectation of the tensor product of two centred Hilbert-valued functions by the same product of second norms. Indeed pair with any unit tensor, viewed as a Hilbert–Schmidt contraction. Fixed complex or adjoint conventions cost at most a numerical factor.

## Moving the unrestricted region on its own

Write $D_i=\sum_k a_k B_i^k$, where the superscript denotes the $k$th spatial translate. First the product drop for the $D_i$ is $O(n/N+\rho)$. For the individual drops use the multiplier $m_d$ of (AM). Its real Gram terms vanish at distinct grid positions. For the other term apply (6) to the centred differences $B_i-B_j$ to bound $\|\sum a_k(b_i-b_j)^k\|^2$ by $C(n/N+\rho)\|b_i-b_j\|^2$.

Use the word in [the proof of (23) of the controlled-operation calculation](YM4_Polar_Operations.md#an-estimate-for-the-initial-changes-with-incompatible-operations),
$$
          W_{ij}(z)=\tfrac12 D_i^2 U(dz)+\tfrac12 U(dz)D_j^2
                                            -D_i U(dz)D_j .
$$
The two vacuum norms at $i$ obey
$$
       \sum_{ij}p_{ij}
             \big(\|W_{ij}(i)1\|^2+\|W_{ij}(i)^*1\|^2\big)
             \le C L^2\big((n/N)^2+\rho\sqrt L\big).           \tag{7}
$$
Here and below $U(t)=e^{itH}$, with the argument $i$ of a word denoting the imaginary unit.

To prove (7) consider two centred Hermitian operations $B,G$ of norms at most $C L$ in the same enlarged single polar group. Put $\bar B=\sum a_k B^k$, $\bar G=\sum a_k G^k$. In the expansion of $\|\bar B\bar G1\|^2$ the words have order $G^k B^l B^m G^j$. Terms without singletons cost $C L^2(n/N)^2\|G1\|^2$. For a singleton $G$ commute it past the other sites if needed and apply (6). The opposite product has vacuum norm at most $C L^2\|G1\|$ since the other $G$ is at an end, using the adjoint order if necessary. If only a $B$ is a singleton the opposite product again has $G$ at an end. Products in (6) can be treated by Hermitian parts, using both orders. This gives
$$
   \|\bar B\bar G1\|^2\le C L^2
       \left\{((n/N)^2+\rho)\|G1\|^2+\rho\|B1\|\|G1\|\right\}.   \tag{8}
$$
To exchange the order of the two averages only the same-position terms matter. For $B$ a translate in real time by $0$ or $t$ of $B_i$, and $G$ any of the differences used next, choose a further spatial translate $\widetilde B$ of $B$ along the polar axis by $C_*(d+|t|)$ commuting with $G$. Then
$$
        \|[\bar B,\bar G]1\|\le
          C(n/N)L\big(\|G1\|+\sqrt{T(t)\delta_i}\big).           \tag{9}
$$
Indeed $\|G B1\|\le\|B\|\|G1\|+\|G\|\|(B-\widetilde B)1\|$. The last difference obeys (4) with a spatial translation by the cone bound and the same band sum.

In $W_{ij}(i)1$ replace $T_d$ by the identity for a first term. That term is a half square of $D_i-D_j$ plus a half commutator up to sign. Apply (8) and (9) with $G=B_i-B_j$. The remaining terms are $D_i(1-T_d)D_j1$ and $\tfrac12(T_d-1)D_j^21$. Write the heat as the symmetric Cauchy average of real time translations. On $|t|\le\sqrt d$ use (8) and (9) with $G=\alpha_t B_j-B_j$. For the square use the two product differences, placing $G$ on the right by (9) when needed. Use (4), average in $p_{ij}$ and apply Cauchy–Schwarz, using (3) for the factor $\|B1\|$. Jensen in the Cauchy integral costs only bounded moments of $T(t)$. The omitted real-time tail costs at most $C\sqrt d L^4$ in the square. Interchange $i,j$ for the adjoint. This proves (7).

In the initial-change comparison, on the sharp end use the Hilbert–Schmidt decomposition of [the two-time estimate (19)](YM4_Polar_Operations.md#two-sharp-times-with-the-full-hilbert-schmidt-gain). On the other end use the proof of (2) in the sharp interaction calculation for the $N$-position grid with the two norms in (7). The proof applies also to these words because for upper internal parameters their norm is at most $C L^2$ and their entries have the same cross commutation margins. Thus the difference from the product drop costs at most
$$
             C\sqrt N\,\big(n/N+\sqrt{\rho\sqrt L}\big)+O(L^{-4}).
$$
Use the two opposite orders on the outer edges as in that comparison. The fixed gap to $X$ absorbs all small external heat costs, and the short tip error is bounded using the polynomial bound on the word. This proves (5) for the $Y$ average.

## Moving the sharp labels on their own

### Removing large individual changes

For this direction omit the indices with $\delta_i>L^{2-2\nu}$. Their total probability $p$ is at most $C L^{-2+2\nu}$ by (2). At each grid point the omitted operator is controlled by that event in its own sharp labels and has norm at most $C L$. In the joint sharp partition all $B_i$ commute with all the labels. Thus the squared norm of the omitted averaged column is at most
$$
      C L^2\,\mathbb E\left(\sum_k |a_k|\,1_{\rm omitted}(X_k)\right)^2
                    \le C L^2\big((n/N)p+p^2+\rho p\big).        \tag{10}
$$
Use (6) at the distinct positions. Even multiplied by $n$ the right side tends to zero. Restore the zero operator mean by subtracting the same constant operator at every label, of norm at most $C Lp$. Its averaged column is negligible by the same bound. The centred vacuum means remain zero. The argument below estimates the actual single-position drop after deletion only with the diagonal coefficient $O(n/N)$.

Specifically, denote the adjusted coefficients again by $B_i$. They satisfy
$$
 \sum p_i B_i=0,\quad \sum p_i\delta_i\le C,\quad
       \max_i\delta_i\le C L^{2-2\nu},\qquad \max_i\|B_i\|\le C L. \tag{11}
$$
The actual single-position drop is at most $C(1+L^2p)$, by (3) for the original reading and the omitted second norm at that position, exactly bounded in square by $C L^2 p$. This suffices since $n^2(1+L^2p)/N\to0$. We will not use a bounded product drop for the adjusted coefficients.

### Holding the sharp labels fixed during a short time shift

Set $G_i(t)=B_i-\alpha_t B_i$ and
$$
              D_k(t)=\sum_i P_{k,i} G_i(t),
$$
where only the sharp projections have moved to the $k$th position. We claim that for distinct $k,l$ and $|t|\le\sqrt d$,
$$
 \left|\omega\big((A_k-\alpha_t A_k)(A_l-\alpha_t A_l)\big)
                         -\omega(D_k(t)D_l(t))\right|
                     \le C L^2 |t| e^{C h^{-5}}.                 \tag{12}
$$
Here $A_k$ uses the adjusted coefficients. It is essential that the indices be distinct.

Expand the two differences and commute the two sharp entries to the left. The two $Y$ entries retain their original order and may be treated as a single bounded coefficient $B_{ij}'$ of norm at most $C L^2$. The relevant sums are values of
$$
                \sum_{ij}\omega(\alpha_u(P_{k,i})
                                     \alpha_v(P_{l,j})B_{ij}') .
$$
They are analytic with bound $C L^2 e^{C h^{-5}}$ on a bidisc of radius $c h$. To see this, for the two sharp times use the independent directions $(1,2),(2,1)$, keeping the $Y$ time fixed. With one parameter real, continue the other by the two orders of increasing imaginary times. At real parameters all distinct groups commute on this box. On the rhombus edges there is heat at least $c h\rho'$ in each gap, where $\rho'$ is the distance parameter from the tips. Sum the sharp norms with reserved heats by (27) of the local current calculation. The $Y$ coefficient costs just its norm. The fifth-power suppressor as in (12) of the sharp slice calculation and the two-variable Chebyshev argument give the asserted bidisc, first for the two directional variables and then for the original ones. Cauchy's estimate for their derivatives proves (12) with the extra $h^{-1}$ absorbed in the exponential. In particular this step uses no summation of a uniform scalar error over labels.

The actual drop of the average equals half the integral of the squared real-time difference against the Cauchy law of scale $d$. Its tail $|t|>\sqrt d$ costs $O(\sqrt d L^2)$. The diagonal terms $k=l$ of that square cost at most $C(n/N)(1+L^2p)$ after integration. The total error in (12) is negligible since $5\theta<1$ and $d=\exp(1-L)$. We may therefore estimate just
$$
                  \sum_{k\ne l} a_k a_l\,\omega(D_k(t)D_l(t)).
                                                                    \tag{13}
$$

### A finite-dimensional estimate on the sharp side

Use the joint partition $P_\alpha$ of all grid labels with probabilities $p_\alpha$. Write $i_k(\alpha)$ for its label at position $k$. Put
$$
             S_\alpha=\sum_{k\ne l} a_k a_l
                              G_{i_k(\alpha)}(t)G_{i_l(\alpha)}(t).
$$
This is Hermitian because both orders are present. It belongs to the enlarged $Y$ group and has norm at most $C L^2$. The product-state part of (13), $\sum_\alpha p_\alpha\omega(S_\alpha)$, costs $C \rho T(t)$ by (4), (6) and (11), since the vector-valued functions $G_i(t)1$ have zero mean. We estimate the remaining part by continuing the external separation between the sharp group and $Y$.

For $0<s\le1$ let $Z$ take sharp grid functions $f$ to $T_s(f-\mathbb E f)1$. We need the following version of the approximation on this group. Up to variation $e^{C s^{-5}} L^{-10}$ it is a sum of at most $e^{C_\eta s^{-5}}L^\eta$ terms
$$
             f\longmapsto (g,f)_{L^2(p)}\,
                                      T_s(g-\mathbb E g)1,       \tag{14}
$$
where $\|g\|_2=1$, $\|g\|_\infty\le e^{C_\eta s^{-5}} L^{C_\eta}$. Use linear conventions in the input. To check this, the Hilbert–Schmidt square of $Z$ is at most $e^{C s^{-5}}$ by the compact measured row estimate (10), regardless of grid size. Discard very small atoms by the threshold on $\|Z1_\alpha\|/p_\alpha$ in [the proof of (9)](YM4_Polar_Concentration.md#smaller-displacement-error-for-two-sharp-groups), increasing its exponent to $20$. Use a range approximation in variation with rank $q\le e^{C_\eta s^{-5}}L^\eta$ and error $e^{C_\eta s^{-5}}L^{-20}$, obtained from the interval estimate (29) with $E=C'(s^{-6}+s^{-1}\log L)$ and Young's inequality. Keep the first $q$ right singular functions of the restricted map, dropping singular values smaller than $e^{-C_2 s^{-5}}L^{-C_2}$ for large $C_2$. The retained functions have the claimed suprema. For the variation of the rest, the $(q+1)$st singular value in the probability norm need not be small just from the variation approximation. Accordingly one can instead project the restricted map onto the approximating range first, and take its nonnegligible right singular functions. The projection error in variation is then at most the stated approximation error. To use the *actual* columns in (14) one needs the same estimate after right projection. The following choice gives this directly.

Take the first range projection $P$ with rank $q$ as above, and use right singular functions of $PZ$ on the retained atoms with cutoff $L^{-14}e^{-C_2s^{-5}}$. The omitted part of $PZ$ costs at most $q$ times this cutoff in variation. For each retained function $g$ the error in replacing $PZg$ by $Zg$ can be large if the exponent $20$ is kept throughout. Choose the range approximation instead with error $e^{C_\eta s^{-5}}L^{-100}$, keeping the same rank exponent $\eta$ by increasing $C_\eta$. The bound on the supremum can use atom threshold $e^{C_1s^{-5}}L^{20}$ and the displayed singular cutoff, so is at most $e^{C_3s^{-5}}L^{34}$. Thus the change costs at most $e^{C_4s^{-5}}L^{-66}$ per term since the first norm of $g$ is at most one. The atom exclusion only occurs at the input, and $g$ vanishes on those atoms. This proves (14).

### The scalar fourth moment on the sharp grid

On either order at an external complex time with heat $s>0$, the contribution of a term of (14) reduces by Cauchy–Schwarz to
$$
     \left(\sum_\alpha p_\alpha
                  |\langle \xi,S_\alpha1\rangle|^2\right)^{1/2},
          \qquad \xi=U(q+i s) (g-\mathbb E g)1 ,                 \tag{15}
$$
with $q$ small and real, using half the heat first in (14) if needed. The reversed order uses conjugation. Here $g$ denotes the sharp multiplication as well as the function. The mean term of $S_\alpha$ drops out against the centred vector. We take $s,|q|$ within a fixed small fraction of the clearance. The rank and variation constants above may all use $s/2$.

Put $\sigma=C(1+s^{-1})\sqrt{N/L}$ with $C$ large enough to bound $\|T_{s/2}(g-\mathbb E g)1\|$ by (4) of the grid-band calculation. Define the centred Hilbert-valued functions of a single label
$$
             x_i=\sigma^{-1} G_i(t)\xi,\qquad y_i=G_i(t)1 .
$$
With probabilities $p_i$ their moment bounds are
$$
 \begin{split}
       \mathbb E\|y_i\|^2&\le C T(t),&
       (\mathbb E\|y_i\|^4)^{1/2}&\le C L^{1-\nu}T(t),\\
       (\mathbb E\|x_i\|^4)^{1/2}
               &\le C_\eta e^{C_\eta s^{-5}} L^{1+\eta}T(t).
 \end{split}                                                     \tag{16}
$$
The first line follows from (4), (11). For the second apply [the translated-projection estimate (6)](YM4_Polar_Concentration.md#a-conditional-bound-seen-from-a-separated-group) to the spectral projections of $G_i(t)^2$, with the sharp grid column as input. The enlarged polar width is at most $C\sqrt d$, so its logarithm is comparable to $L$. Every short translate of the polar region in that proof is still separated from the entire sharp grid. Integrate up to $\|G_i(t)\|^2\le C L^2$. The error with the supremum of $g$ is absorbed in $e^{C_\eta s^{-5}}L^{-1}$ by choosing the power there sufficiently large. We get
$$
   \|x_i\|^2\le C_\eta e^{C_\eta s^{-5}}
                   \big(L^\eta\|y_i\|^2+ L^{1+\eta}\big).
$$
Here powers smaller than $\eta$ may be taken when absorbing $(1+\log L)e^{C\sqrt{1+\log L}}$. This proves (16). Notice that (15) is a **scalar** norm before summation. Taking the norm of $S_\alpha1$ in its place would lose the estimate on a repeated index.

Use the true joint sharp law and abbreviate $x_{i_k(\alpha)},y_{i_k(\alpha)}$ by $x_k,y_k$. The square in (15) is
$$
              \sigma^2\,\mathbb E\left|\sum_{k\ne l}
                              a_k a_l\langle x_k,y_l\rangle\right|^2 .
$$
For the next estimates suppress a common factor $C_\eta e^{C_\eta s^{-5}}T(t)^2$ in the scalar fourth moment. For distinct positions $k,l$, (6) and (16) give
$$
    \mathbb E\,\|x_k\|^2\|y_l\|^2\le C L^{1+2\eta},\qquad
    |\mathbb E\langle x_k,y_l\rangle|
                        \le C\rho L^{(1+\eta)/2}.
$$
In fact the mixed second moments for two $x$'s and two $y$'s at distinct positions are at most $C L^{2+2\eta}$ and $C L^{1+\eta}$ respectively, by (16) and (6).

* For four distinct positions use (6) between the two scalar inner products and add their mean product. This costs at most $C L^{4\eta}$.
* For three positions group the repeated index on one side of the tensor pairing and the other two indices on the other side. Complex conjugations can be placed on the corresponding Hilbert spaces. For a repeated $x$ the two second norms cost at most $C L^{1+\eta}$ and $C L^{(1+\eta)/2}$. For a repeated $y$ they cost at most $C L^{1-\nu}$ and $C L^{1+\eta}$. For an index repeated in both roles use $C L^{1+ \eta}$ by fourth-norm Cauchy–Schwarz and $C L^{(1+2\eta)/2}$ on the other side. Multiply these bounds by $\rho$. For the product of means the mean tensor of the two distinct remaining indices costs at most $\rho$ times the product of their individual second norms, since they are centred. Estimate the mean on the repeated index by ordinary Cauchy–Schwarz. Thus the entire contribution per tuple is at most $C L^{1-\nu+4\eta}$.
* For two positions the two factors of every scalar product have different indices. Use Cauchy–Schwarz and the mixed second moment to get $C L^{1+2\eta}$.

The sums of absolute coefficients in the three cases are bounded respectively by $C,Cn/N,C(n/N)^2$. This proves the following bound for the square of (15), restoring the common factor and $\sigma^2$:
$$
         C_\eta e^{C_\eta s^{-5}} T(t)^2
           \left\{ N L^{-1+4\eta}
                   + n L^{-\nu+4\eta}
                   + n^2 L^{4\eta}/N\right\}.                   \tag{17}
$$
The estimate is uniform in the retained mode, including when the table uses an arbitrary number of sharp labels. After taking square roots one can afford the full rank $e^{C_\eta s^{-5}} L^\eta$ in (14). Indeed $\nu>6\eta$, $\theta>6\eta$, and $\theta+6\eta<1$. The variation error in (14) costs at most $C e^{C_\eta s^{-5}} L^{-8}$.

The scalar continuation used in (15) is the one for the two orders of
$\sum_\alpha\omega(P_\alpha^0 U(z)S_\alpha)$, with $P_\alpha^0=P_\alpha-p_\alpha1$. There is a common real interval of commutation by the fixed gap. On a thin fixed rhombus use (17) on the two pairs of edges. The factor $\exp(-C'(1-w^2)^{-6})$ in the rescaled variable absorbs all $e^{C_\eta s^{-5}}$ losses, including the rank. Thus the absolute value at zero is bounded by $C L^{-c}T(t)$ for a fixed $c>0$. Add the product-state part of (13) and integrate in the Cauchy law. Together with (10)–(12) and the diagonal estimate this proves (5) for the sharp average.

## The comparison on the whole join

Both averages in (5) use the same positive initial multiplier up to fixed constants. Apply the [two-variable identity (6)–(9)](YM4_Polar_Interaction.md#the-two-displacements-together). Its real Gram vanishing only requires the pairwise commutation margins when both coordinates are far. Its intersection bound uses (3). The analytic vector reproduction follows from [the single-row argument (8)](YM4_Polar_Operations.md#displacements-of-joint-kernels), allowing zero spatial velocity in one group at a time. Consequently under (2)
$$
        d^{-1}\|1_{[0,1+\log L]}(H)m_d(H)^{1/2} A1\|^2\to0 .     \tag{18}
$$
Indeed (5) makes both singly constrained terms $o(d)$, the double constraint costs $O((dn)^2)$ and the Taylor error is $o(d)$ for the chosen sufficiently large multiple in $n$.

Now suppose (1) fails. Normalise by $\sqrt J$ as in the sharp interaction proof. Then $\delta\to0$, $K=O(L)$ and $C_\ell=1$ for a dyadic length with $\ell(1+\log L)\to\infty$ by (22) of the controlled-operation calculation. Its initial-change bound gives $\delta_*=O(1)$. By [the spatial differences (16)–(18)](YM4_Polar_Operations.md#removing-the-size-bound-from-fixed-correlations-with-one-unrestricted-group) both one-group marginals have true drops tending to zero, now using the given $O(L)$ bound without clipping. Subtract the two centred marginals and the scalar. The remaining table satisfies (2): the product drop splits orthogonally as in the product probability proof, here using the tensor product vacuum and heat. Its true $J$ stays bounded by (AM) for the two marginal columns and the triangle inequality. Equation (18) and the dyadic tail bound from (B) give $C_\ell\to0$ for this interaction. The two marginals already obey the same conclusion by (AM), a contradiction.

For the general join use the normal product isomorphism and bounded approximation on the vacuum as in (15) of the controlled-operation calculation. All constants precede the finite sharp approximation. This proves (1). No continuum Wilson variable was evaluated by bare link holonomy at time zero.

## A uniform additive error smaller than the inverse square logarithm

One can go further than (1). For $\beta=1/1024$ one has, on the **whole join** under consideration,
$$
       J\le C\big(\gamma+K^2 L^{-2-2\beta}\big),\qquad
       D_A(s,d)\le C (d/s)\big(\gamma+K^2 L^{-2-2\beta}\big).     \tag{19}
$$
Consequently (AL) holds also for $K^2\le C_0 L^{2+\beta}J$, by absorption for large $L$. Here $K$ is the original scalar-subtracted operator norm. There is no initial-drop restriction in (19). We keep $R=1$ in the proof.

### Estimating both marginal columns without spectral clipping

The following bound on controlled **differences** avoids a loss at rare labels. Let $R_i$ be any sharp partition in a polar group at width $O(d)$, with probabilities $q_i$, and let $D_i$ be Hermitian in the separated unrestricted group of width $O(d)$. Assume
$$
         \|D_i\|\le C L,\qquad \sum_i q_i\|D_i1\|^2\le C.
$$
Write $F=\sum_i R_i D_i$. Its two marginal operators satisfy
$$
  \left\|\sum_i q_i D_i1\right\|^2+
      \left\|\sum_i\omega(D_i)R_i1\right\|^2
                           \le C'\big(\|F1\|^2+L^{-2\beta}\big).    \tag{20}
$$
No bound on $\delta_d(F)$ or on the changes of the individual $D_i$ is needed.

For the proof use $w=L^{-1/256}$, $N=\lceil L^\theta\rceil$, and a regular grid in $[0,w]$ with step $h=w/N$. Move either the sharp group or the unrestricted group on its own along its own axis. With either motion
$$
                       \|F(u)1\|^2\le\|F1\|^2+C w .              \tag{21}
$$
Indeed the quantity on the left is the sum of the probabilities paired with $D_i^2$. Its difference from the constant product mean has holomorphic extension on a fixed disc with norm bounded by
$$
                       \frac C L
                        \left(\sum_i q_i\|D_i^21\|^2\right)^{1/2}
                                  \le C .
$$
To check the extension take the two future timelike directions $(2,e)$ and $(2,-e)$ for the moved group separately, with the other parameter real, and use the two vacuum orders. The imaginary translation on either ordered edge supplies ordinary heat proportional to the edge distance parameter. Use the sharp Hilbert–Schmidt sum (9) of the controlled-operation calculation and its single-group band estimate on each centred $D_i^2$. The same suppressor and Chebyshev argument as for (8) there give the displayed bound on the spatial disc. Differentiate on a smaller disc. This proves (21).

For the sharp marginal, move the unrestricted group and average uniformly over the grid. Subtract $\omega(D_i)1$ from each $D_i$ and denote the resulting centred grid averages by $B_i$. The squared distance from the averaged column to the sharp marginal is $\sum_i\omega(R_i B_i^2)$. In the product state this is $O(N^{-1}+\rho)$ by (6), still with $\rho\le C(1+\log L)/L$. By (8) with identical factors,
$$
                   \sum_i q_i\|B_i^21\|^2
                          \le C L^2(N^{-2}+\rho).
$$
Use the same two-order argument as in (21), now with the grid norm (4) of the concentration calculation on the unrestricted end. The difference from the product state is at most $C h^{-1/2}(N^{-1}+\sqrt\rho)$. This is $O(L^{-2\beta})$ by the chosen exponents. Jensen and (21) give the second term of (20).

For the other marginal move the sharp group. First omit the labels with $\|D_i1\|> L^{1-\nu}$. Their probability is $O(L^{-2+2\nu})$. The squared norm of the omitted average costs $C L^2(p/N+p^2+\rho p)$ by (10). The omitted mean column costs at most $C Lp$ in norm. Both squared errors are $O(L^{-2\beta})$. Centre the remaining operator-valued function by its own mean, writing $G_i$ for the resulting coefficients, including the subtracted mean at omitted labels. They obey
$$
 \sum_i q_i G_i=0,\quad \|G_i\|\le C L,\quad
 \sum_i q_i\|G_i1\|^2\le C,\quad \sup_i\|G_i1\|\le C L^{1-\nu}.
$$
We bound the squared norm of the average of $\sum R_i G_i$. The diagonal grid terms cost $O(1/N)$ by the estimate for the constant product mean and its error in (21). For all off-diagonal terms apply exactly (13)–(17) with these $G_i$, constant time weight one and weights $a_k=1/N$. Those steps use only the four displayed bounds, the sharp compactness and the polar assignment for the spectral measurements of $G_i^2$. There is no freezing of a time shift in this application. In (15) the bound on the normalising factor $\sigma$ now contains $h^{-1/2}$ in place of a constant times $\sqrt N$. The entire right side of (17) therefore acquires the factor $L^{1/256}$ with $n$ there set to one. The pair and triple moment estimates use (6) with $1+|\log h|\le C(1+\log L)$. Including the rank, the three resulting exponents in the bound on the **squared** error of the scalar pairing are at most
$$
   \theta-1+6\eta+1/256,\qquad
            -\nu+6\eta+1/256,\qquad -\theta+6\eta+1/256 .
$$
Each is strictly less than $-4\beta$. Thus the sum of off-diagonal pairings costs $O(L^{-2\beta})$, as does the full squared distance to the other marginal. This proves (20).

Apply (20) at the two spatial shifts of [the controlled differences (16)](YM4_Polar_Operations.md#removing-the-size-bound-from-fixed-correlations-with-one-unrestricted-group). Take the label $(i,j)$ with sharp projection $P_i(P_j)_x$ and the coefficient $Z_{ij}=B_i-(B_j)_x$. The two original $B$ operations at these positions commute. Let $r^2=\sum q_{ij}\|Z_{ij}1\|^2$. The actual squared difference costs $C\gamma$. Apply (13) of the controlled-operation calculation to the spectral square of $Z_{ij}$, obtaining
$$
                   r^2\le C\gamma+C(K/L)r .
$$
In fact its product second norm is at most $2 K r$. Divide the differences by $D=(\gamma+K^2/L^2)^{1/2}$, omitting the trivial zero case. Then (20) applies, with actual squared norm at most $C\gamma/D^2$. Multiplication back, subtraction of the two shifts on the sharp marginal and (AM) on the two separate axes show that the marginal operators of the **unclipped** table satisfy
$$
                  \delta_d(A_X)+\delta_d(A_Y)
                         \le C\big(\gamma+K^2 L^{-2-2\beta}\big). \tag{22}
$$
This argument uses the small averaged changes of the sharp controls as well as those of the controlled operations. In particular it does not estimate one marginal by the maximum norm of the other.

### Increasing the reproduced energy

In (2)–(18) one may use $n=\lceil C' L^\beta\rceil$ and $\lambda_0=C'' L^\beta$ instead, with $C''$ arbitrarily large and $C'$ sufficiently large in terms of it. Here are the powers for the change. In the $Y$ direction the right side of (5) before taking the limit is bounded by
$$
                C n\left(n/N+\rho+n/\sqrt N
                                    +\sqrt{N\rho\sqrt L}+L^{-4}\right).
$$
In the $X$ direction include $C n^2 L^{2\nu}/N+C n L^2(p^2+\rho p)$ for the deletion and diagonals, $C n\rho$ for the product part, the negligible real-time error and
$$
       C n L^\eta\big(N L^{-1+4\eta}
                   +n L^{-\nu+4\eta}+n^2 L^{4\eta}/N\big)^{1/2}.
$$
Both displayed bounds and the extra terms are $O(L^{-2\beta})$ with the stated $\theta,\nu,\eta$. For example the middle summand in the last square root gives exponent $(3\beta-\nu+6\eta)/2<-2\beta$. The two-close-pairs and Taylor remainders are smaller than any inverse power after division by $d$. Consequently under (2)
$$
     d^{-1}\|1_{[0,C'' L^\beta]}(H)m_d(H)^{1/2} A1\|^2
                                       \le C_{C''} L^{-2\beta} . \tag{23}
$$

For a general $A$ take out the two marginals as before. Its interaction satisfies (2) after division by $(\delta+K^2/L^2)^{1/2}$ up to fixed constants, by the product-drop bound. At lengths $\ell\ge L^{-\beta}$ the contribution to $C_\ell$ from energies below $C''L^\beta$ is therefore at most $C_{C''}(\delta+K^2 L^{-2-2\beta})$, using (22) for the marginal columns. The part of the **original** $C_\ell$ above this cutoff is at most $C e^{-c C''}J$ by the band sum, since $\ell C''L^\beta\ge C''$. For $\ell<L^{-\beta}$ apply (22) of the controlled-operation calculation directly to $A$, multiply by $\ell/d$, and use
$$
          \ell (K/L)\sqrt\delta\le \tfrac12\delta+
                                           \tfrac12 K^2L^{-2-2\beta}.
$$
The coefficient $\ell\log(2L)$ is bounded. Take the maximum after choosing $C''$ large enough for absorption. This gives $J\le C(\delta+K^2 L^{-2-2\beta})$. Use $\delta\le C\sqrt{\gamma J}$ from the finite-interval comparison, absorb once more and use (B). This proves (19).
