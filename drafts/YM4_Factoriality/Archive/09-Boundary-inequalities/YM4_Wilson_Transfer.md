# Transfer through a separated Wilson word with a singular insertion

We work with the selected divided correlations and the [two orders in (3)](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). A positive heat shift on the output suffices to treat one sharp insertion even when the other argument is a two-sided kernel with no operator norm bound. The estimate is in terms of the heat spectrum on the **vacuum column** of that kernel.

## The estimate

Take $B=B^*$ assigned in $O_R$, $w=B1$, and a fixed ordered Wilson word $Y$ with compact Gevrey time smearings as in [the reconstruction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1293). Write $Y^\dagger$ for the reversed word with formal adjoints. We allow one chosen smearing to be a Gevrey approximate identity about a prescribed time. Use $Y_\epsilon$ to keep track of this letter. Other factors and their smearings are fixed. Assume every letter commutes in the graph sense with $B(t)$, the real time translates of $B$, for $|t|\le a$ with $a>0$, uniformly for small $\epsilon$. All assignments are enclosed in one fixed bounded cone. In particular we may use $B=a_{\rm in}-\omega(a_{\rm in})1$ for an admissible input and letters from **both** allowed regions with this positive extra time margin. In that case the assumption follows from the two orders. There is no requirement that the letters commute with each other.

Choose $3/4<\alpha<1$ below all the fixed Gevrey decay exponents of the smearings, including that of the function defining the approximate identity. Put $P_j=\mathbf1_{[j,j+1)}(H)$. For any $0<\nu<1$, $C_0>0$ and $\tau=\max(\alpha,\nu)$ we obtain
$$
   \boxed{\displaystyle
   \|P_j B Y_\epsilon 1\|+\|P_j B Y_\epsilon^\dagger 1\|
           \le C e^{C(1+j)^\tau}
                    \|e^{-C_0(1+H)^\nu} w\| .}                    \tag{1}
$$
The constants can depend on the word, separation, enclosing cone and exponents. They are independent of $B$ and $\epsilon$. Both blocked columns have limits as the chosen time smearing shrinks to its prescribed time. In particular for every $s>0$,
$$
  \boxed{\displaystyle
     \lim_{\epsilon\downarrow0} K_s(BY_\epsilon 1,BY_\epsilon 1)
                     \le C_s\langle w,e^{-2 C_0(1+H)^\nu}w\rangle .}       \tag{2}
$$
The convergence here is in the norm of the columns with heat $s/2$. The limit depends continuously on the input in the indicated weighted norm. The right hand side is an ordinary positive spectral integral from $K_t(w,w)$. The constants are not uniform as the clearance decreases.

For precision, $Y_\epsilon$ uses the [normalisation product](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129). For each fixed smearing and geometry first take the ordered Wilson limits, including selection. The input to the proof is the resulting [energy-block estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1304). No bare or divided character on a single limiting spatial row is used. The [common-time extension](#a-whole-disjoint-spatial-list-at-one-time) below permits the singular letter to be an entire disjoint spatial list.

## The block bounds on the original word

With $D=1+H$, the estimates of the reconstruction give
$$
       \|P_j Y_\epsilon P_k\|+
         \|P_j Y_\epsilon^\dagger P_k\|
                   \le C\exp\big(C[(1+j)^\alpha+(1+k)^\alpha]\big).
                                                                    \tag{3}
$$
Here is why the estimate allows the singular letter in any position. The unsmeared blocks of that letter have precisely this bound in the rest frame, and the same holds for the averages by their bounded first norms. After a bounded change of frame, a fixed unit energy interval is carried to energies below a constant times its upper endpoint by the spectral cone. Summing the intervening blocks costs only polynomial factors. The singular letter is therefore a uniformly continuous sesquilinear form on two copies of $\mathscr E_\alpha=\bigcap_{c>0}\operatorname{Dom}\exp(cD^\alpha)$, bounded by one fixed exponential norm on each side. The other smeared letters are continuous maps on this space, as are their formal adjoints. Apply the left subword by its formal adjoint to the first argument and the right subword to the second. This proves (3) including the reversed word.

On fixed blocks both operators in (3) converge in norm. The sharp letter alone converges there because the time phases have bounded generators on bounded energy intervals. In the form calculation just given, truncate the two arguments of that letter in energy first. The tails are uniformly small in the needed norms using the continuity of the two fixed subwords into a strictly stronger exponential norm. This proves convergence independent of the approximate identity, provided it has the stated support, normalisation and first norm bounds.

## A real-time filter and its two different vacuum sizes

Choose $\max(\alpha,\nu)<\sigma<1$. Start with an even nonnegative probability density $k$, the normalised squared Fourier transform of a real smooth function of nonzero integral of Gevrey order $1/\sigma$ supported in $(-a/8,a/8)$. Its decay is at most $C e^{-c|t|^\sigma}$ by repeated integration by parts. For $L\ge1$ use
$$
   m_L=\lfloor aL/8\rfloor,\quad
   k_L(t)=c_L k(t)\operatorname{sinc}(t/L)^{2m_L},\qquad
   p_L(u)=\int_{-\infty}^{u-2L} k_L(t)\,dt,\quad q_L=p_L-p_{2L}.
$$
Here $\operatorname{sinc}(x)=\sin(x)/x$ continuously at zero, and $c_L$ normalises the density. The constants $c_L$ are uniformly bounded by integration near zero. The inverse transforms of $k_L$ are supported in $[-a/2,a/2]$ by the interval formula for the sine ratio. The difference $q_L$ is integrable, and its derivative has inverse transform supported there. Its own inverse transform is therefore continuous of compact support and integrable. For $u\ge0$,
$$
 \begin{split}
      |q_L(u)|&\le C e^{-c\operatorname{dist}(u,[2L,4L])^\sigma},\\
      |q_L(-u)|&\le C e^{-c L-c u^\sigma}.
 \end{split}                                                       \tag{4}
$$
For the first line use the common tail from $k$. For the second, both defining integrals use $|t|/L\ge2$ or $|t|/(2L)\ge2$ in the respective sine ratios. They give the exponential in $L$ in addition to the decay from $k$. This extra factor is what permits the same power of energy on input and output when $\nu\ge\alpha$.
Let $B_L$ be the bounded integral of $B(t)$ against that inverse transform. Its two columns are $q_L(H)w$ and $q_L(-H)w$, both in $\mathscr E_\alpha$. It and its adjoint commute with the graph entries of every smeared letter by the real support of the filter. Consequently
$$
 \begin{split}
        \xi_L&=B_L Y_\epsilon 1=Y_\epsilon q_L(H)w ,\\
        \eta_L&=B_L^* Y_\epsilon^\dagger 1
                              =Y_\epsilon^\dagger q_L(-H)w .
 \end{split}                                                       \tag{5}
$$
All equalities follow on the original domains, moving one bounded map through the closed graphs at a time. On the right the regularity in (4) permits application of the ordered word.

Write $W=\|e^{-C_0D^\nu}w\|$, $p=\max(\alpha,\nu)$. Equations (3)–(5) show
$$
 \begin{split}
      \|P_j\xi_L\|&\le C e^{C(1+j)^\alpha+C L^p} W,\\
      \|P_j\eta_L\|&\le C e^{C(1+j)^\alpha-c L}W .           \tag{6}
 \end{split}
$$
Indeed sum over input blocks $k$, paying $e^{C_0(2+k)^\nu}$ on each, and use (4). For the first sum separate $k\le8L$ and the summable tail. For the second use $p<\sigma$ throughout. The same summability proves convergence in every fixed output block at fixed $L$.

## Using both orderings for the same heat block

Apply a further common time average to the entire product. Fix a real even Gevrey function $g$ with compact support, decay exponent strictly above $\alpha$, and $|\widehat g|\ge1/2$ on $[-1,1]$. For a given output block $j$ modulate this function by $e^{-ijt}$. The two vacuum columns are
$$
       \xi_{L,j}=\widehat g(H-j)\xi_L,\qquad
       \eta_{L,j}=\widehat g(H+j)\eta_L .
$$
They satisfy the two wedge reflection identities for a common enclosing cone, with $\eta_{L,j}$ in the adjoint slot. We justify this without assigning a bounded operator to an unbounded product. For a bounded kernel $C$ in a wedge spacelike to the whole assignment,
$$
                      \langle\eta_L,C1\rangle=\langle C^*1,\xi_L\rangle .
$$
Indeed $C$ commutes with the letters and $B_L$, so that the word can act on $C1$ at each successive domain and formal adjunction gives the equality. Apply the same argument to the shifted words, then integrate with the conjugate weight in the adjoint slot. On the opposite wedge the Hermitian columns generate its full real fixed space by [the two-reflection proof](../../../FACTORIALITY_4D.md#L1656). The complex span of that fixed space is the domain of the wedge involution. Thus the displayed identity gives the required adjoint domain and vector of the other wedge by real duality. Equivalently apply it to the two Hermitian combinations of $\xi_{L,j}$ and $\eta_{L,j}$ separately. The radius of the enclosing cone is fixed independently of $j,L,\epsilon$.

Summing (6) with the two additional weights gives
$$
 \begin{split}
   \|\xi_{L,j}\|&\le C e^{C(1+j)^\alpha+C L^p}W,\\
   \|\eta_{L,j}\|&\le C e^{C(1+j)^\alpha-c L}W .
 \end{split}
$$
Now the [two-wedge interpolation (3)](../10-Time-faces/YM4_Joint_Energy_Transfer.md#a-bound-for-reversing-the-order-on-a-positive-energy-interval) applies, since its proof uses precisely those two reflection identities. Use energy cutoff $j+1$ and the lower bound on $\widehat g$ on the desired block. Absorb the $L^p$ cost by the strict gap of exponents. We get the second bound
$$
             \|P_j\xi_L\|\le C e^{C(1+j)-c' L}W .         \tag{7}
$$
This is the step controlling large input energies even when there is no norm bound on the original two-sided kernel.

## Summation and removal of the regulator

Use $1=(1-p_1)+\sum_{L=1,2,4,\ldots}q_L$ by telescoping. At fixed $\epsilon$ the input decomposition converges in ordinary norm and the word acts on $w$ since $B$ commutes with all its letters. To avoid applying an unbounded word to an ordinary norm limit, use the remainder $p_{2L}(H)w$ as follows. The remainder is $w$ minus a vector in $\mathscr E_\alpha$. After the fixed smeared word, each fixed output block converges to zero. In detail the fixed word and its formal adjoint map every unit ball in a fixed energy block boundedly into $\mathscr E_\alpha$. Pairing with the adjoint word therefore bounds the output block by $C_{j,\epsilon}\|p_{2L}(H)w\|$, which tends to zero. This step precedes the limit in $\epsilon$.

The first term $1-p_1$ has the requisite high-energy decay for direct summation by (3). For $L\le C_1(1+j)$ use the first line of (6), costing in total at most $C e^{C(1+j)^\tau}W$ since $p=\tau>0$, increasing the exponential constant for the number of terms. Above that threshold use (7) with $C_1$ sufficiently large. The resulting tail is summable uniformly in $\epsilon$ at fixed $j$. This proves (1) and allows removal of the chosen time smearing in each block. Use the same proof with the reversed word. Finally the squares in (1) are summable after a factor $e^{-sj}$ at every fixed $s>0$. This proves (2). If a sequence of inputs is Cauchy in the weighted norm with the same geometry and crossing margins, apply (1) to the differences before passing to the completion. No assertion of an ordinary zero-heat column for the sharp word is involved.

## A whole disjoint spatial list at one time

Replace the single sharp letter by a finite list of spatial Wilson loops with pairwise disjoint images in one frame, at one prescribed time. The individual assignment cones may overlap, and different letters may be in different allowed regions. Require the same positive margins for the individual graph commutations. In this case take $\alpha\ge5/6$ and the time probes with decay exponent $\beta>\max(\alpha,9/10)$. Under the uniform divided-list bound [(2) of the common-time calculation](../../../WILSON_COMMON_TIME.md#uniform-blocks-at-positive-relative-times), estimates (1)–(2) still hold. We give the two-external-block argument because vacuum convergence by itself would not suffice.

Use the [compact Poisson kernels of that calculation](../../../WILSON_COMMON_TIME.md#an-approximate-identity-in-relative-times) in the successive time differences, writing $g_\epsilon$ for their Fourier transforms. Independently put a real normalised compact Gevrey approximate identity $f_\epsilon$ in the first absolute time. Initially set the prescribed time to zero. The supports of the time differences are fixed small enough for the commutations, and the first time support shrinks. Reverse the conjugate word with the **same** joint function of the original times. For each fixed $\epsilon$ this is a sum of products of allowed individual smearings. To justify the sum, use a periodic Fourier expansion inside a rectangle of allowed times with compact individual Gevrey cutoffs. Its coefficients have decay $C_\epsilon e^{-c_\epsilon |m|^\beta}$. For a product of the resulting modulated factors the original block estimate bounds the norm from a sufficiently strong exponential weight to any fixed weaker one by $C e^{C(1+|m|)^\alpha}$. Indeed at each letter either the block difference is at most twice its modulation plus a constant, or integration by parts gives decay in the difference with exponent $\beta$. Sum the differences using subadditivity at exponent $\alpha$. The constants can depend on the fixed word and on the target exponential weight. This proves convergence on $\mathscr E_\alpha$ for both orders, and justifies the commutations and wedge identities in (5)–(7) by taking finite sums first. In particular $B$ need only act on the outputs in ordinary norm at fixed $\epsilon$.

On output energy $E_o\in[j,j+1]$ and input energy $E_i\in[k,k+1]$, the first-time smearing is a common translation average bounded in norm by its first norm. Before this average, each internal gap at energy $E_l$ has factor
$$
              g_\epsilon(E_l-E_i)
       \quad\hbox{in the original order},\qquad
              g_\epsilon(E_l-E_o)
       \quad\hbox{in the reverse order}.
$$
For the reverse order the original first time is the last time, and evenness removes the sign. Write $J=2+j+k$ and $E_b$ for the relevant external energy. In each gap use
$$
       g_\epsilon(E_l-E_b)=e^{\epsilon E_b}e^{-\epsilon E_l}
                                  +r_\epsilon(E_b,E_l).
$$
For $J\le\epsilon^{-6}$ the remainder and its first two derivatives in $E_b$, on an internal unit block of index $l$ and a fixed enlargement of the external block, are bounded by
$$
          C\epsilon J e^{\epsilon(J+C)}
                 \exp[-c(l-J-C)_+^\beta].
$$
This is (3) of the common-time calculation above the external energy. Below it use the first two derivative bounds on the compact Poisson transform minus one, or its evenness and (3) at the positive difference. To pass the bounds through spectral integration, multiply by a smooth cutoff on the external unit interval with a fixed margin, and expand in Fourier series on a fixed larger interval. Two derivatives bound the sum of the coefficient suprema in the internal argument. Each separated factor then acts on the external side and at the designated gap, with no dimension factor. The external factors are applied on the **input** side in the original order and the output side in the reverse order.

Group consecutive heat gaps with their adjacent insertions and use the uniform positive-gap bound on each sublist. The remainder gaps are summable by $l^\alpha\le C J^\alpha+C(l-J-C)_+^\alpha$. This costs at most $C J^C e^{C J^\alpha+C\epsilon J}$ on the two external blocks, with an extra $\epsilon$ on terms with a remainder. Here $\epsilon J\le J^{5/6}$. For $J>\epsilon^{-6}$ keep the original gap multipliers. Their two-derivative bounds are $O(1)$ up to $l=2J+C$ and $O(e^{-\epsilon l/3}+e^{-c l^\beta})$ thereafter. Use the single-loop blocks with exponent $5/6$ on this sublist. Summing the internal indices costs at most a polynomial in $J+\epsilon^{-1}$ times $\exp(C J^{5/6}+C\epsilon^{-5})$, since $C l^{5/6}\le \epsilon l/6+C'\epsilon^{-5}$. Now $\epsilon^{-5}\le J^{5/6}$. This proves (3) uniformly for the common-time sublist in both orders.

For fixed $j,k$, every remainder contribution goes to zero and the all-heat term converges **strongly** on the input block to the block of the joint Euclidean list. Indeed put a fixed positive heat of length $b$ on both external sides. By [interval concatenation](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141) its action on a positive-time list is a list with displaced insertions and translated spectator. The reflected squared difference tends to zero by continuity of disjoint placements. The uniform block bound with the two external heats gives a common norm bound, so density extends convergence to the whole space. Remove the external heats on $P_j,P_k$ where their inverses are bounded. The external growing exponentials tend to one on the fixed block, as does the remaining first-time average. This argument uses the disjoint spatial images at zero gaps. It allows a common fixed frame change by bounded energy enlargement and a common time shift by covariance.

For insertion in a larger word, the fixed subwords on the right and the adjoints of those on the left are continuous on $\mathscr E_\alpha$. A fixed-block strong limit with (3) therefore passes on each fixed input vector to the larger blocked word. Explicitly first truncate the arguments adjacent to the common-time insertion, using one stronger exponential norm for the tails as above. On bounded intermediate energies use strong convergence against the fixed right input and the bounded left map. The proof of (6) and the final summation require only this strong convergence. This proves the common-time assertion, including independence of the regulator within this construction. It gives no rule for coincident spatial arcs or intersections.

## A positive heat margin and analytic dependence on the common displacement

Assume the strict margins persist on an open box of common real four-translations $x$ of the word. Use $U(x)$ for their Gram action. On a smaller box around zero, for every $s>0$, the functions
$$
               F_\epsilon(x)=T(s) B U(x)Y_\epsilon 1
$$
have holomorphic continuations to a common complex neighbourhood, where they have norm at most $C_s W$. They converge locally uniformly there as $\epsilon\downarrow0$. In particular at $x=(it,0)$ for sufficiently small positive $t$ the continuation of the common-time list alone is the actual Euclidean column
$$
                         T(s)B[\tau_t C].
$$
The uniform norm bound on this column depends on the weighted vacuum column of $B$, even as $t\downarrow0$.

Here are the details about high frequencies. Use all the preceding estimates uniformly on the real box, in (7) choosing the radius of the interpolation circle so small that the growing exponential in $j$ is at most $e^{s j/2}$ after absorbing the sublinear terms. The positive decay rate in $L$ can depend on $s$. Thus the sum of the contributions of filters at levels at least $L$ after $T(s)$ costs at most $C_s e^{-c_s L}W$ on the real box. For dyadic $L$ the remaining contribution is
$$
         T(s)U(x) Y_\epsilon U(-x)(1-p_L(H))w .
$$
This uses the commutation on the **real** box and the finite sum of filtered terms, with the initial $1-p_1$ term obtained by subtraction. In particular $1-p_L(H)$ supplies a vector in $\mathscr E_\alpha$. In this formula we can further restrict the input to $H\le 8L$ at the same exponential accuracy. Indeed above $8L$ the sine factor in $1-p_L$ costs $e^{-cL}$, and the fixed Gevrey factor gives $e^{-c H^\sigma}$, which controls all block growth and the input weight.

Denote the resulting expression by $F_{\epsilon,L}(x)$. It is holomorphic for complex arguments with the sum of the time and spatial imaginary lengths below $s/2$, with bound
$$
       C_s \exp(C L^p+8L|\operatorname{Im}x|_1)\,W
$$
by (3), the spectral cone and the input cutoff. The notation $|\cdot|_1$ denotes absolute time plus Euclidean spatial length. For the difference of levels $2L,L$ one therefore has exponentially small real values and the displayed growth with changed constants at complex arguments. Restrict to a complex line through any point of a smaller real box in an arbitrary real unit direction. On the diameter of a fixed small upper half-disc use the real estimate. On the arc use the complex estimate. The harmonic measure of the diameter tends uniformly to one at its middle, so the two constants theorem gives $C_s e^{-c_s' L}W$ at sufficiently small imaginary displacements in every direction. Apply it first to scalar pairings with unit vectors. All radii and rates are independent of $\epsilon$ and the norm of $B$. Hence the dyadic differences sum locally uniformly on a complex neighbourhood. At fixed $L$ the strong block limits in (3) give convergence there, using bounded input energies and the heat on the output. For the input with complex translation one can use finite nets on compact parameter sets. This proves the asserted convergence after summation.

To identify the Euclidean value first take a fixed $\epsilon$. At small positive imaginary time, the original upper half-plane continuation is $T(s)B T(t)Y_\epsilon1$ by equality on the real interval and uniqueness. At fixed $t>0$ take the common-time limit on the input using (3) and its block convergence with the heat $T(t)$. The bounded kernel $B$ is fixed in this identification, and the block of the limiting list is the one from the interval construction. The preceding uniform continuation bound then applies to that same vector. This argument does not reverse a heat shift on a singular column.

## Independent displacements of separated groups

The same estimates extend to **several** of the preceding sharp groups with independent small complex displacements, provided the groups have mutually spacelike separated assignments with a positive margin. Each group can itself be an ordered word with the one singular letter or disjoint spatial list permitted above. The group hypothesis concerns all the assignments used for small regulator widths. It suffices to have a product of small real displacement boxes on which the distinct groups commute in the graph sense and retain the common crossing margin for $B$. In particular one may take loops at different spatial locations on the two allowed sides, with the declared cones of different groups strictly spacelike separated.

To prove this, first omit $B$ and prove (3) and fixed-block strong convergence inductively for the joint product $Y_{\boldsymbol\epsilon}$. At fixed regulators the groups commute on $\mathscr E_\alpha$ in all the indicated real positions. For individual closed smeared letters this follows from commutation of the graph entries and their bounded polar truncations on the domains of the products. In detail, first keep one bounded truncation, commute it through the other graph, and pass to the limit by closedness, using that the image under the other letter belongs to the domain of the truncated one. Apply this one pair at a time on the common domain. For the joint Gevrey integrals use the Fourier tensor approximation above at fixed regulators.

Choose one group $Y_1$ and call the product of the others $Y_2$. Move the first in any one of four fixed independent future timelike directions, with corresponding generator $D_e$ satisfying $cH\le D_e\le C H$. Write $U_e(z)=\exp(izD_e)$. With real placements absorbed in the letters, consider the two blocks
$$
   P_j Y_2 U_e(z)Y_1 U_e(-z)P_k,\quad \operatorname{Im}z>0,
       \qquad
   P_j U_e(z)Y_1 U_e(-z)Y_2 P_k,\quad \operatorname{Im}z<0 .
$$
Their real values agree on an interval by commutation. At fixed regulators continuity there follows by the continuity on $\mathscr E_\alpha$ of the factors and their adjoints, or by spectral truncation on the inner gap. The two branches glue. By the induction hypothesis the common bound away from the real axis, writing $J=2+j+k$ and $u=|\operatorname{Im}z|$, is
$$
              C\exp(C J^\alpha+C u J+C u^{-\alpha/(1-\alpha)})
                       \qquad (0<u\le1).
$$
The inner summation uses $\sum_l e^{C(1+l)^\alpha-cu l}$, and growth from the outer phase occurs only on a bounded energy block.

To include the real axis take a thin rhombus of horizontal half-width $r$ inside the permitted interval, centred at the real point of interest. With $z$ measured from that centre and $p=\alpha/(1-\alpha)$, multiply by
$$
         \exp[-D r^{-p}\{(1-z/r)^{-m}+(1+z/r)^{-m}\}]
$$
with integer $m>p$. Choose the tip angles small enough that the real parts of the powers are positive and comparable to the inverse distance powers. On the boundary, $u$ is comparable to the distance to the nearer real tip. For large fixed $D$ this gives an interior bound $C\exp(C J^\alpha+C r J+C r^{-p})$ on a disc of radius $c' r$ by the maximum principle. At the tips use continuity at fixed regulator before taking the uniform bound. Choosing $r$ a small multiple of $J^{\alpha-1}$ proves (3) on the real box. For any fixed $\eta>0$ taking $r$ sufficiently small and fixed instead gives $C_\eta\exp(C J^\alpha+\eta J)$ on a fixed complex neighbourhood in this variable.

This last estimate is joint in all the variables after shrinking the box. Indeed on a slightly smaller real rectangle expand in tensor Chebyshev polynomials, using the separate complex estimate in a coordinate with largest degree. The coefficient bound decays geometrically in that largest degree with the common norm bound as prefactor. Summation on smaller ellipses gives the asserted joint estimate. The directions span real four-space, so this proves complex continuation in the original coordinates too. For strong convergence on a fixed input block, first use the upper expression at a strictly positive imaginary displacement. Cut the exponentially summable inner gap and use fixed-block strong convergence of the two factors there. This gives convergence down to the real interval by the uniform holomorphic bound. For example apply the two constants theorem to differences from a compact subinterval in the upper domain, or continue convergent vector Taylor series along discs. Thus all real placements have the same limits independently of regulator sequence. The joint analytic bounds then give locally uniform convergence on smaller complex boxes by the same Chebyshev expansion and dominated convergence on its real coefficient integrals. This completes the induction, including the reversed order.

Apply (4)–(7) to the resulting real products, uniformly on a smaller real box. The previous cutoffs at $8L$ give the same approximation there. For the independent complex translations of the groups, use the joint block bound just proved with $\eta<s/4$ to control the cutoff expression after $T(s)$ by $C_s e^{C_s L}W$. This is sufficient in the two constants argument because the decay of the differences on the real box is exponential in $L$. Thus the uniform holomorphic conclusion holds in all the variables independently.

In particular for unboosted disjoint spatial lists $C_i$ at the groups, at sufficiently small positive times $0<t_1<\cdots<t_m$ we obtain **the original divided Euclidean list**
$$
      T(s)B\left[\bigcup_i\tau_{t_i}C_i\right].
$$
At fixed regulator the continuation into the ordered time tube is the product with the corresponding positive heat gaps, by the spectral formula and uniqueness at the common real boundary. For uniqueness one can restrict first to lines leaving the real box with strictly ordered time velocities, then use uniqueness on the resulting open set. Remove the regulators at fixed gaps by the summable block bounds, now with positive heat between consecutive lists and before the first. The identification follows by interval concatenation. The opposite time order gives the same continuation with the appropriately ordered insertions. These are disjoint evaluations throughout. The conclusion does not depend on identifying functions of a continuum row.
