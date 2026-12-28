# A common time for separated Wilson loops

The [vacuum net](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1317) is defined by smearing the individual loop insertions. The following argument allows one common time smearing of a product with disjoint spatial images. The assigned double cones may overlap. No operator for an individual sharp loop on the vacuum is required.

## Assertion

Use the notation of [the reconstructed common domain](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1292) in one ergodic vacuum. Let $C_1,\ldots,C_n$ be a fixed list of spatial loops with pairwise disjoint images. Let $M$ contain the graph entries of their individual time smearings and of their conjugates in the prescribed time intervals. For example take all the assigned supports strictly inside one double cone or use a join of several such local algebras. Use a real compact Gevrey test $f$ with a positive margin in the common allowed interval. We can take its Fourier decay exponent $\beta$ strictly between $9/10$ and one, increased further if required by the original choice of test class. Put
$$
          K(M)=\overline{\{A\Omega\mid A=A^*\in M\}}^{\,\mathbb R}.
$$
Write $v(C)$ for the time-zero column of the list between energy blocks, so $e^{-tH}v(C)=[\tau_t C]$ at positive time. A bar on a list conjugates its characters.

**Proposition 1.** The two vectors
$$
       \widehat f(H)\frac{v(C)+v(\bar C)}{2},
              \qquad \widehat f(H)\frac{v(C)-v(\bar C)}{2i}
                                                                    \tag{1}
$$
belong to $K(M)$. The Fourier convention is $\widehat f(E)=\int f(t)e^{itE}\,dt$. Scalar multiples and finite linear combinations use the corresponding conjugation on the adjoint side.

### Uniform blocks at positive relative times

We give a slightly wasteful common exponent $\alpha=5/6$. For every consecutive sublist in either order, let $L$ denote its product with arbitrary intervening empty heat times $0\le s_i\le s_*$, with $s_*$ small. At zero gaps use the joint Euclidean list. With $P_j=1_{[j,j+1)}(H)$ one has
$$
                    \|P_j L P_k\|
                      \le C e^{C(1+j+k)^\alpha} .                \tag{2}
$$

Indeed use $a$ a small fixed multiple of $(2+j+k)^{-1/5}$ and a fixed $B>4L(n+3)$. Among the $n$ disjoint open ranges $(B^h a,B^{h+1}a)$, $0\le h<n$, at least one contains no intervening gap. Write $a'=B^h a$. Group the gaps at most $a'$ and use the remaining gaps of at least $B a'$ to separate the groups. Each group can be put inside a compatible time interval of width between $(n+2)a'$ and $L(n+2)a'$ with margins at least $a'$. The fixed multiple in $a$ is taken small. The [interval estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141) and its [width calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1276) give log norm at most $Ca^{-4}(1+|\log a|)$ for a group. To see uniformity use a stop comparable to a sufficiently small multiple of $a$ on the fixed comparison cube. Different loops of a group already have positive spatial separation, and different time repetitions have the margins $a'$. Thus the straight packing is uniform, the site count is $O(a^{-4})$, and the total slot count of the repeated groups is $O(a^{-2})$. Bound the exponential of the absolute marked sums before taking the reflected root, use the small-ball mass bound on the denominator and restore the fixed divisors as in the width calculation. The reflected root can only improve the positive log bound. The estimate passes to each ergodic state by [the interval compression](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). The unused heats are contractions. Removing just the two outer heats on the fixed blocks costs $e^{C a(2+j+k)}$. This proves (2). In addition, on the vacuum column $P_jL\Omega$ converges in norm to the joint column as all gaps tend to zero. First keep a positive heat on that column and use continuity of disjoint placements in the reflected squared difference. Then remove it on $P_j$.

### An approximate identity in relative times

Choose a real even compact Gevrey cutoff $\chi$ equal to one near zero with the same exponent $\beta$ and support small enough for the $n-1$ successive time increments to fit the prescribed margins. For $0<\epsilon<1$ put
$$
       h_\epsilon(s)=\chi(s)\frac{\epsilon}{\pi(\epsilon^2+s^2)},
                        \qquad g_\epsilon(u)=\widehat h_\epsilon(u).
$$
For each fixed $\epsilon$ this is an allowed test in the time variable. For $u\ge0$ and $l=0,1,2$,
$$
          |\partial_u^l(g_\epsilon(u)-e^{-\epsilon u})|
                               \le C\epsilon e^{-c u^\beta}.     \tag{3}
$$
For $u\le1$ this follows from the tail mass, evenness, and $\int s^2 |h_\epsilon(s)|\,ds=O(\epsilon)$. For larger $u$ take the Fourier transform of $(1-\chi(s))s^l\epsilon/(\pi(\epsilon^2+s^2))$ and integrate by parts $m\ge3$ times. The $L^1$ norm of its $m$-th derivative is bounded by $C\epsilon D^m(m!)^{1/\beta}$, by the distance to zero on the support and the integrable derivatives of the rational factor on the tails. This argument is distributional at frequency zero when $l=1,2$ and is an ordinary derivative estimate away from zero. Optimise in $m$.

Use the real test in the absolute times $t_1,\ldots,t_n$ given by
$$
                  f(t_1)\prod_{k=1}^{n-1}h_\epsilon(t_{k+1}-t_k).
$$
Denote the ordered product on the vacuum by $v_\epsilon$ and the reverse conjugate product with this **same** test by $w_\epsilon$. Their symmetric and skew combinations as in (1) lie in $K(M)$. Here is a justification for the tensor test issue. Enclose the joint support in a rectangle of allowed individual times, take a smooth periodic extension by zero with spare margins, and multiply each factor of the Fourier series by an individual compact Gevrey cutoff equal to one on the respective support projection. The coefficients decay as $C_\epsilon e^{-c_\epsilon |m|^\beta}$. The [modulated block bound](FACTORIALITY_4D.md#L1403) for a fixed finite number of factors gives vacuum norm at most $C e^{C(1+|m|)^\alpha}$ for each resulting product and its adjoint. Thus both series converge in norm. For a finite tensor sum, the natural product of graph closures and the reversed adjoint product are defined on the common domain. The closure of the sum is affiliated with $M$, since the commutant unitaries intertwine the natural products and the adjoint has dense domain. Bounded polar truncations converge together with their adjoints on the vacuum. This proves the real-space assertion.

On $v_\epsilon$ the multiplier is $\widehat f(E)$ at the output energy $E$ and $g_\epsilon(E_k)$ in each intervening spectral gap, with $E_k$ the energy in that gap. Replace $g_\epsilon$ by $e^{-\epsilon E_k}$ plus the remainder in (3). For each choice of remainders, combine the consecutive heat factors and their insertions into sublists as in (2). Cut only at the remainders. Their exponential decay and that of $\widehat f$ sum all remaining block indices since $\beta>\alpha$. Terms with at least one remainder have norm $O(\epsilon)$. The remaining term converges by (2) and fixed-output continuity to $\widehat f(H)v(C)$.

### Reverse order

On the adjoint side the multipliers in the gaps are $g_\epsilon(E_k-E)$, by evenness, since the common time is now the time of the last letter. In particular they are not the forward heat factors. Use blocks $E\in[j,j+1]$ and $E_k\in[l,l+1]$. The following estimates with a scalar parameter $E$ pass to the output spectral measure without a dimension factor. Use a fixed smooth cutoff on $E-j$, one on $[0,1]$ with a margin, and Fourier-expand on a fixed longer interval. The sum of the suprema of the coefficients in the other spectral argument is bounded by a constant times the supremum of the function and its first two $E$ derivatives on that larger interval. Insert the Fourier factors of $E$ on the left and the coefficient multipliers in their own gaps. This works separately at each of the finitely many gaps. We can therefore estimate using just those scalar bounds, with $O(1)$ enlargements of the output block. For $\widehat f(E)$ itself the spectral norm bound suffices.

First take $j\le\epsilon^{-6}$. Split the multiplier as
$$
                   g_\epsilon(E_k-E)
                     =e^{\epsilon E}e^{-\epsilon E_k}
                                      +r_\epsilon(E,E_k).
$$
By (3), evenness and the elementary exponential difference, the above norm of the remainder on a pair of blocks is at most
$$
       C\epsilon(1+j)e^{\epsilon(j+C)}
                  \exp(-c(l-j-C)_+^\beta).
$$
In particular this estimate applies across the diagonal, using the smoothness of $g_\epsilon$. The first term puts the growing factor entirely on the external block. Sum as on the forward side using (2) at the sublists. On the remaining cut indices use $l^\alpha\le C(1+j)^\alpha+C(l-j-C)_+^\alpha$. Each sum costs at most a polynomial in $1+j$ times $e^{C(1+j)^\alpha}$. Terms with a remainder are therefore bounded on block $j$ by
$$
       C\epsilon(1+j)^C
                e^{-c j^\beta+C(1+j)^\alpha+C n\epsilon(j+C)} .
$$
The bound is summable with total $O(\epsilon)$ because $\epsilon j^{1-\beta}\le\epsilon^{1-6(1-\beta)}$ on these blocks. The main term has the same bound without the small factor and converges blockwise by continuity to the reverse conjugate joint column with the original time test.

For $j>\epsilon^{-6}$ keep the original multipliers. Their two-derivative bounds are constant for $l\le 2j+C$, and bounded by $C(e^{-\epsilon l/3}+e^{-c l^\beta})$ above that range. Use single-letter blocks (2) and sum all the intermediate indices. The inequality $C l^\alpha\le \epsilon l/6+C'\epsilon^{-5}$ yields on the output block the bound
$$
       C(1+j+\epsilon^{-1})^C
                e^{-c j^\beta+C'(1+j)^\alpha+C'\epsilon^{-5}} .
$$
Its tail tends to zero since $6\beta>5$. The manipulations of energy integrals can first be made with all energies truncated. At fixed $\epsilon$ the displayed summable bounds remove these truncations. Equivalently use the absolutely convergent Fourier tensor expansion and spectral truncation on the common domain. This proves $w_\epsilon\to\widehat f(H)v(\bar C)$, since reordering the disjoint Euclidean list at equal time leaves its vector unchanged. Taking the two real-space combinations proves (1). $\square$

In particular a finite sum of character products on disjoint spatial images, with any coefficients paired with their adjoints, permits common-time testing in the indicated real space. The proof does not cover a self-contact or a shared arc. Uniform estimates are needed separately if the spatial separation is later decreased.
