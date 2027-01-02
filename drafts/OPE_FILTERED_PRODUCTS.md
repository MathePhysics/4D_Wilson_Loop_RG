# A convergent expansion of ordered products by fields at a common time

Here is a fixed-separation result with an enlarged set of output fields. We keep the input fields of P and the spatial Wilson loop insertions of I. The new outputs are prescribed by entire functions of **relative time derivatives** followed by a common-time limit. One universal function and finite polynomials in its argument suffice. The [localisation argument](OPE_FILTERED_LOCALITY.md) constructs the time-smeared fields inside the existing graph algebra of the inputs.

We obtain convergence in operator norm with fixed positive exterior Euclidean time margins. For polynomial insertions on the same time axis every output is supported at the same spatial point before common time smearing. Spatial Wilson loop insertions retain their spatial supports. [The Wilson translation argument](OPE_FILTERED_WILSON.md) also lets the output contours be centred at a common spatial origin. This does not express a loop of fixed size as a field supported at a point. Nor does it show that the new coincident composites are individual renormalised jet polynomials in the filtration of P. That last distinction is precisely the unresolved single-field question.

[Explicit coefficients with a degree estimate](OPE_FILTERED_RATE.md) are available using prescribed rescalings of the filter. [The position argument](OPE_FILTERED_SPATIAL.md) gives a single spacetime output point in operator norm for any separated polynomial list, including distinct positions at equal time.

## 1. Input and statement

Use units $u=1$ in a common periodic infinite-volume reflection representation. Let $T(t)=e^{-tH}$ with $H\geq0$. Take a finite ordered list $A_1,\ldots,A_m$, $m\geq2$. Each entry is either a polynomial field at a fixed spatial position or a spatial Wilson loop insertion at time zero with the actual division of the manuscript. Take the joint representation with the detecting contours when point fields and Wilson loops are used together. The times between successive insertions are $t_i>0$ for $1\leq i<m$. The outer margins are $a,b>0$. Put $T_*=\sum_{i=1}^{m-1}t_i$.

By $A_i$ in the next formula we mean the time-zero form and its positive-margin realisation. Denote the bounded interval operator by
$$
 X=T(a) A_1 T(t_1) A_2\cdots T(t_{m-1}) A_m T(b)\; .
 \tag{1}
$$
For example one may take $2\rho<\min(a,b,t_1,\ldots,t_{m-1})$, replace every $A_i$ by its interval operator $B_\rho(A_i)$ of width $2\rho$ and decrease each adjoining margin by $\rho$. The resulting product is independent of $\rho$ by [I, lines 1175–1188](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1175) and [P, lines 3417–3421](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417). We do not multiply undefined operators at time zero.

For each $i<m$ let $f_i$ be a polynomial times the same entire function $h$ in [the filter note](OPE_ENERGY_FILTER.md#1-construction-and-bounds). Define a common-time form $D_{\mathbf f}(A_1,\ldots,A_m)$ by weighting the chain of energy blocks of the $A_i$ by
$$
                  \prod_{i=1}^{m-1} f_i(E_i-E_m)\; .
 \tag{2}
$$
Here $E_0$ is the outgoing energy, $E_m$ the incoming energy, and $E_i$ for $0<i<m$ is the energy between $A_i$ and $A_{i+1}$. Sections 2–3 make (2) precise for continuous spectra. The weight for place $i$ measures the energy change of the **entire tail** $A_{i+1},\ldots,A_m$. This common reference gives a summable bound even if a high intermediate energy is followed by a large decrease.

**Proposition.** Let $P_{t,n}$ be the polynomials of [the scalar approximation, equation (8)](OPE_ENERGY_FILTER.md#3-a-sequence-independent-of-the-exterior-observation). Use $f_{i,n}=hP_{t_i,n}$, and write $D_n=D_{\mathbf f_n}(A_1,\ldots,A_m)$. Then for sufficiently large $n$,
$$
 \boxed{\displaystyle
 \|X-T(a)D_n T(b+T_*)\|\leq C_{a,b,\mathbf t,\mathbf A}\,2^{-n}\; .}
 \tag{3}
$$
The expansion about the first time is
$$
 X=T(a)D_1 T(b+T_*)+
          \sum_{n=1}^{\infty} T(a)(D_{n+1}-D_n)T(b+T_*)\; .
 \tag{4}
$$
The displayed **blocks** are absolutely summable in operator norm after the first term. This gives the same expansion between any two vectors of the representation. Multiplication by further bounded interval operators with positive margins is permitted on both sides. The coefficient choice depends on the intervening gaps, with no dependence on those spectators. The estimate is in the approximation index, with no relation asserted between $n$ and the largest derivative order or the engineering weight.

The analytic inputs are [the spatial Wilson growth estimate of I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1276) and the polynomial interval estimates in [the polynomial operator argument](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#point-fields-on-the-wilson-reflection-space). For pure point inputs on the polynomial cyclic space, [the power argument](OPE_PAIR_CRITERION.md#2-holomorphy-in-the-whole-right-half-plane) suffices. The proof uses no large-weight marked estimates or increasing-period Gaussian comparison.

## 2. Meaning of a multiplier on an energy chain

Let $P_j$ be the spectral projection for $j\leq H<j+1$, $j\in\mathbb N_0$, and define
$$
 C^i_{jk}=(e^{\rho H}P_j)B_\rho(A_i)(e^{\rho H}P_k)\; .
$$
By heat padding the blocks are independent of $\rho>0$. Choose $3/4<\delta<\gamma<1$. There are fixed finite constants such that
$$
 \|C^i_{jk}\|\leq C \exp(C(1+j+k)^\delta)\; .
 \tag{5}
$$
For a point field one has the stronger polynomial bound $C_\epsilon(2+j+k)^{d_i+\epsilon}$ by taking $\rho=(2+j+k)^{-1}$ with a fixed small multiplier. For a spatial loop take $\rho=(2+j+k)^{-1/4}/4$ in [I, lines 1276–1285](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1276) and absorb the logarithm in $\delta-3/4$. These estimates apply to adjoint blocks as well.

Fix a tuple of band indices $\mathbf j=(j_0,\ldots,j_m)$. On the $i$th band put $K_i=(H-j_i)P_{j_i}$ so $\|K_i\|\leq1$. For a function $F$ of the $m+1$ energies holomorphic near the closed polydisc of radius two about $\mathbf j$, use its Taylor expansion
$$
 F(\mathbf j+\mathbf z)=\sum_{\mathbf l\geq0} c_{\mathbf l}
                                  \prod_{i=0}^m z_i^{l_i}\; .
$$
Define its contribution on this chain by the norm-convergent expression
$$
 \mathscr C_{\mathbf j}(F)=
   \sum_{\mathbf l\geq0}c_{\mathbf l}
      K_0^{l_0}C^1_{j_0j_1}K_1^{l_1}\cdots
                C^m_{j_{m-1}j_m}K_m^{l_m}\; ,
$$
where a zeroth power is the identity on that band. Cauchy's estimate gives
$$
 \|\mathscr C_{\mathbf j}(F)\|
   \leq 2^{m+1}\sup_{|z_i|\leq2}|F(\mathbf j+\mathbf z)|
                       \prod_i\|C^i_{j_{i-1}j_i}\|\; .
 \tag{6}
$$
Here the Taylor series is used within bounded energy bands, not for the growth of a local insertion in the microscopic fields. For products of functions in separate energy variables this prescription is exactly the intervening spectral calculus. It commutes with multiplication by external scalar functions at either end in the corresponding spectral calculus. Both statements follow by absolutely convergent series on each band. For exponentials one may alternatively use their entire power series. The bound (6) avoids treating an arbitrary bounded scalar function of two spectral variables as a bounded multiplier on all operators.

For (2) take the product of the indicated functions on the chain. Define the $(j_0,j_m)$ block of $D_{\mathbf f}$ by summing $\mathscr C_{\mathbf j}$ over all intermediate indices. Here the entries $\mathbf j+\mathbf z$ in (6) have differences within the strip $|\operatorname{Im} z|\leq4$. For entire functions this causes no boundary issue.

## 3. The common-time form

Let $\delta<\gamma<1$ be as above. Equations (2)–(3) of [the filter note](OPE_ENERGY_FILTER.md#1-construction-and-bounds) give for a fixed polynomial factor, uniformly on the strip in (6),
$$
 |f_i(z)|\leq C\exp\big(-c(\operatorname{Re} z)_+^\gamma
                             +C(\operatorname{Re}z)_-^\gamma\big)\; .
 \tag{7}
$$
For $E_i$ in the disc about $j_i$, write $k=j_m$. Bounded displacements cost only a constant in (7). The negative parts of the differences are at most $k+4$, and the positive parts control $(j_i-k)_+$. For the latter variables (5) costs at worst $C\exp(C(j_i-k)_+^\delta)$ per intermediate place, apart from a fixed exponential in $(1+j_0+k)^\delta$. Therefore all intermediate sums converge absolutely in operator norm with
$$
 \|(D_{\mathbf f})_{j_0 k}\|
       \leq C\exp\big(C(1+j_0+k)^\gamma\big)\; .
 \tag{8}
$$
Indeed the $j_i\leq k$ choices cost at most $(1+k)^{m-1}$, and $\sum_{l\geq1}\exp(C l^\delta-c l^\gamma)$ is finite. Thus the form has bounded two-sided heat realisations for arbitrary positive margins. The [common-time construction](OPE_FILTERED_LOCALITY.md) gives the time-smeared operators, with the same spatial supports as the input fields. In particular the form is specified without reference to the target gaps.

The one-sided growth in (7) is intentional. For many factors a very high energy $j_i$ followed by a large decrease is still suppressed relative to the **final input energy** $k$. Growth charged only to $k$ is harmless with positive right margin. For a matrix element on the vacuum this input energy is zero.

## 4. Transport of the scalar approximation

For this step use arbitrary entire factors $f_i$ with the strip bounds $\|f_i\|_{A,B_i}<\infty$ of [the scalar approximation theorem](OPE_ENERGY_FILTER.md#2-the-approximation-theorem), where $A$ is sufficiently large for the fixed list. Let $a,c>0$ and assume
$$
                         c>\sum_{i=1}^{m-1}B_i\; .
$$
Then the full series of chains with the two heat factors $e^{-aE_0}$ and $e^{-cE_m}$ has norm at most
$$
 C_{a,c,\mathbf B,\mathbf A}\prod_{i=1}^{m-1}\|f_i\|_{A,B_i}\; .
 \tag{9}
$$
To check this, again use (5)–(6). Each negative difference costs at most $\exp(B_i k+4B_i)$. For $j_i>k$ the factor $\exp(-A(j_i-k)_+^\delta)$ absorbs the growth in (5) and leaves a summable tail for $A$ large, using subadditivity of the power $\delta$. The polynomial count for lower energies and all remaining growth are bounded by $C\exp(C(1+j_0+k)^\delta)$. The sum over $j_0,k$ converges since $a$ and $c-\sum_i B_i$ are strictly positive. This proves continuity as a multilinear map of the factors. In particular the sharp input exponent is accounted for at the **same** index $k$ in all factors.

Set $c=b+T_*$ and $B_i=t_i+b/(2(m-1))$. For $f_i(z)=e^{-t_i z}$ the full scalar exponential on a chain becomes
$$
 e^{-aE_0-(b+T_*)E_m}\prod_{i=1}^{m-1} e^{-t_i(E_i-E_m)}
      =e^{-aE_0-bE_m-\sum_{i=1}^{m-1} t_i E_i}\; .
 \tag{10}
$$
This is why the right margin in (3) is $b+T_*$ when the expansion is made at the first time. The block prescription and heat padding identify (10) with (1), first on finite sums of bands and then by absolute convergence. The scalar approximation (8) of the filter note holds for these fixed norms for all sufficiently large $n$. The norms of the approximating factors are bounded by those of the targets plus one. Telescoping in the $m-1$ entries of (9) proves (3). The triangle inequality for two successive approximants proves the absolute block convergence in (4). $\square$

**Two factors.** At $m=2$ there is just one relative variable. Write $P_{t,n}(z)=\sum_{j=0}^{d_n} p_{t,n,j} z^j$ and let $D_j$ be the common-time form for $z^j h(z)$ in this paragraph. The $n$th approximation is exactly
$$
 T(a)\left(\sum_{j=0}^{d_n}p_{t,n,j}D_j\right)T(b+t)\; .
$$
For its vacuum vector the middle energy is the only active energy in the filter. With the notation of [the gap note](OPE_GAP_SUPPORT.md#1-an-intermediate-energy-representation) the $D_j$ contribute $\mathcal R_a(E^j h(E))$. Thus (4) gives an explicit series of grouped finite sums of actual single common-time forms. It does not require independent bounds on the separate coefficients $p_{t,n,j}$.

**Intervals containing general Wilson contours.** Equations (2)–(4) also give a norm expansion of the vacant gaps between already bounded interval operators. For example take each $A_i$ to be the fixed interval operator of a Wilson list strictly inside its own interval, including contours with temporal extent. Use $C^i_{jk}=P_j A_iP_k$, bounded by $\|A_i\|$. The proof above then applies without changing the widths internal to those operators. This treats ordered groups of contours with positive gaps. The common-time form here still contains the fixed interval operators. The graph localisation proof for spatial insertions does not give a point assignment to these intervals.

## 5. Single-point vectors for pure polynomial products

Fix one spatial point and a time $a>0$ in the half. Take all ordered polynomial lists of arbitrary finite length at this spatial point. Include the one-field and vacuum cases. Use only the countable set of common-time outputs with
$$
 f_i(z)=z^{k_i}h(z)\;,\qquad k_i\in\mathbb N_0\; ,
$$
and a countable basis of labels for each factor. The heat-regularised vectors $T(a)D_{\mathbf f}\Omega$ are well defined by (8). Their closed span inside the reflection space is exactly the polynomial cyclic space $\mathcal H_{\rm poly}$.

First, these vectors are in $\mathcal H_{\rm poly}$. That space reduces the single polynomial intervals, their adjoints and the time semigroup by their action on polynomial lists. It therefore reduces their bounded spectral blocks, and the norm limits in the construction preserve this subspace. Conversely (3) gives all strictly time-ordered polynomial products on the chosen time axis with earliest time $a$. To see that fixing $a$ is sufficient, one must still account for translations of that earliest slot. We give the argument below.

Let $\xi$ be orthogonal to all the displayed vectors. Then for every fixed choice of the polynomial labels its scalar pairing with a strictly time-ordered product on the axis, earliest time $a$, vanishes for arbitrary positive gaps. At any one such configuration all independent position derivatives vanish as well, including derivatives of the earliest position. In fact the derivative at each position replaces the corresponding label by a finite combination of physical polynomial labels by [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042), and those labels are among the tests. This identification holds in the Hilbert norm by the reflected kernel argument. The list vector is Hilbert analytic on the connected configuration space of all distinct positive-time positions by [P, Section 14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2059) and [the several-point argument](OPE_SEVERAL_POINTS.md#1-fixed-output-positions). Analytic uniqueness now gives zero pairing everywhere in that space. This includes equal-time configurations with distinct points. Hence $\xi$ is orthogonal to $\mathcal H_{\rm poly}$.

Orthogonalisation of this countable list of outputs in any exhaustion, omitting nulls, gives a basis $v_i$ of $\mathcal H_{\rm poly}$. Consequently for any finite separated polynomial product $X$ in the half and any admissible opposite vector $w$,
$$
 \langle w,[X]\rangle=\sum_i\langle w,v_i\rangle\langle v_i,[X]\rangle\;,\qquad
 \sum_i|\langle w,v_i\rangle\langle v_i,[X]\rangle|
           \leq \|w\|\|[X]\|\; .
 \tag{11}
$$
Here the convergence for products off the chosen axis follows from density. The geometric estimate in (3) concerns the specified approximating blocks for ordered gaps, not the error after an arbitrary Gram ordering in (11).

## 6. Relation to the original completeness problem

For pure point inputs at one spatial point it suffices to keep just the single function $h$ at every gap, allowing arbitrary physical derivative labels. Write $D_{\mathbf h}$ for this choice. On a tensor of input labels let $\partial_{0,j}^{\rm phys}$ act on slot $j$, extending the ordered form by multilinearity. We have the identity
$$
 D_{(z^{k_i}h)_i}(A_1,\ldots,A_m)
  =D_{\mathbf h}\left(
        \prod_{i=1}^{m-1}
         \left(-\sum_{j=i+1}^m\partial_{0,j}^{\rm phys}\right)^{k_i}
                        (A_1\otimes\cdots\otimes A_m)\right)\; .
 \tag{12}
$$
Indeed [the time derivative on a band](OPE_FILTERED_SPATIAL.md#3-the-cost-of-differentiating-a-block) multiplies by $-(E_{j-1}-E_j)$ at slot $j$. The sum telescopes to $-(E_i-E_m)$ and the outer minus sign cancels it. The band calculation is an identity of absolutely convergent Taylor series on each tuple. The polynomial factors are absorbed in (7) before summation. For the vacuum criterion alone the derivative identity follows already by testing the interval against polynomial lists, applying [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) and removing the heat factors on bounded bands in the polynomial cyclic space.

The original projection $P$ is onto the closed span $\mathcal V$ of the ordinary single labels of P, including the vacuum, at one fixed point $(a,\mathbf y)$ in the half. For pure polynomial inputs we obtain the equivalence
$$
 \boxed{\displaystyle
 \mathcal V=\mathcal H_{\rm poly}\quad\Longleftrightarrow\quad
 (1-P)\,T(a)D_h(A,B)\Omega=0
             \quad\text{for every pair of basis labels } A,B\; .}
 \tag{13}
$$
Both arguments of $D_h$ are at $\mathbf y$. Necessity follows from membership in the polynomial cyclic space. Conversely the right hand side extends by bilinearity to all finite labels. For two fields (12) reads $D_{z^k h}(A,B)=(-1)^k D_h(A,(\partial_0^{\rm phys})^k B)$. Hence (3) on the vacuum places every ordered pair on the axis with earliest time $a$ in $\mathcal V$. The [one-pair reduction](OPE_PAIR_CRITERION.md#1-a-single-pair-of-positions-suffices) proves the claim. The filter, the position and the time are fixed in (13). The [ordinary polynomial approximation to this test](OPE_UNIVERSAL_MARK.md) uses one sequence of second labels at gap $1/n$ with derivative order at most $n$ times an arbitrarily slowly diverging factor.

In fact for each $m$ the analogous vectors of lengths at most $m$ with only $h$ at every gap span exactly $\mathcal H_m$ after closure. For the inclusion in $\mathcal H_m$, use spectral projections of $H$ on the spaces $\mathcal H_j$ of [the several-point note](OPE_SEVERAL_POINTS.md#1-fixed-output-positions). They preserve each $\mathcal H_j$ since each such space is invariant for the self-adjoint $T(t)$. A single polynomial interval maps $\mathcal H_j$ into $\mathcal H_{j+1}$. Thus every chain on the vacuum lies in $\mathcal H_m$ and one can take the norm limits. The reverse inclusion follows by the argument of Section 5 restricted to those lengths, using (12). The [explicit single-point expansion](OPE_FILTERED_SPATIAL.md#4-the-output-formula) gives an alternative proof of that inclusion.

Although the output fields are built locally from the input family after time smearing, membership of their sharp-time heat vectors in the ordinary single-field span is stronger than affiliation of their smeared graphs. Nor does (4) identify contact terms of the original distributional prescription. The proof uses a specified order of the inputs, with positive gaps in (1). A permutation of coincident factors was never made.
