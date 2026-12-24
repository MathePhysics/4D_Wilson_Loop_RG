# A gap above the ground space at fixed spatial volume

23 December 2026 · [Plan](FIXED_VOLUME_GAP_PLAN.md) · [Cutoff independence](FIXED_VOLUME_CUTOFF_INDEPENDENCE.md) · [Rectangular comparison](FIXED_VOLUME_RECTANGLES.md)

## Result and scope

Let $G$ be any compact connected simple gauge group covered by the [finite torus paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L80). Fix $R=2uL^{m_T}$ and the tuned coupling. Cut the original four-torus at time $0$ and time $R/2$. The gap below is a property of the operator between these two faces. The two halves together give the periodic trace. No period larger than $R$ is needed.

Taking the manuscript estimates cited below as inputs, **every sequence of cutoffs has a further subsequence with a continuum transfer Hamiltonian $H_R$ such that**

$$
  1\le g_R=\dim\ker H_R<\infty,\qquad
  \varnothing\ne \operatorname{spec}(H_R)\setminus\{0\}
       \subset [m_R,\infty),\qquad m_R>0 .
  \tag{1}
$$

The positive spectrum is discrete. Section 5 shows that spatial Wilson squares reach arbitrarily high energies from every ground vector. With the [rectangular comparison](FIXED_VOLUME_RECTANGLES.md), Section 6 gives the same ordered spectrum, $g_R$ and $m_R$ for all cutoff limits. Ordinary ground-state connected correlations of interval observables decay exponentially if $g_R=1$. In general one must subtract the ground projection, or specify a sector with a simple ground state.

The spectral isolation argument uses only ordinary unmarked pressure estimates. Identifying a nonzero excitation uses the manuscript's local small-square estimate for a nontrivial irreducible representation of $G$. The additional cutoff comparison concerns the spectrum. Simplicity of the vacuum remains open.

## 1. Only a pressure difference is needed

Let $h_K=uL^{-K}$, let $T_K$ be the ordinary one-step transfer, and let $\lambda_{0,K}=\|T_K\|$. Use the [positive transfer construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1074) on the gauge-invariant space. The two spatial half weights flank the positive time kernel. Discard zero eigenvalues and order the remaining ones decreasingly, with repetitions. Set

$$
 E_{i,K}=-h_K^{-1}\log(\lambda_{i,K}/\lambda_{0,K}),\qquad
 F_K(t)=\sum_{i\ge0}e^{-tE_{i,K}},\qquad E_{0,K}=0.
$$

At lattice times $t$, $F_K(t)=Z_K(t,R,R,R)\lambda_{0,K}^{-t/h_K}$. For $s=R L^{-b}$ with any fixed integer $b\ge1$ both $s$ and $2s$ are lattice times eventually and $2s\le R$. Write $p_K$ for log mass per physical four-volume, with a single common convention for the mass. The [pressure loss argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2378) gives

$$
\begin{aligned}
0\le \log F_K(s)
&\le 2\log F_K(s)-\log F_K(2s)\\
&=2s R^3\{p_K(s,R,R,R)-p_K(2s,R,R,R)\}\\
&\le 2sR^3\{p_K(s,s,s,s)-p_K(R,R,R,R)\}.
\end{aligned}
\tag{2}
$$

Indeed $\log F_K(t)$ is nonnegative and decreasing, so $\log F_K(t)/t$ is decreasing. Applying this in each direction gives the last line. The vacuum energy cancels exactly.

Here is why the right side stays bounded even for small fixed $s$. In each cutoff residue choose a fixed sufficiently fine straight stop $j$ with $K-1-j$ divisible by $n$, where $M=L^n$. Both cubes then have sufficiently large integral periods in the terminal mesh. The [straight stop](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2262) has strength bounded above at fixed $j$, and the [exact density](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2209) has the same extensive constant per site on both cubes. After removing it, the all-passing ball at identity gives a lower bound $e^{-C_j V}$ and summing absolute coefficients gives an upper bound $e^{C_j V}$, as in [the pressure proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2384). Here $V$ counts terminal sites. There are finitely many residues. Equivalently one can telescope fixed cube comparisons at ratios $L$ using [the fixed-scale part of the cube estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1066). No estimate on the approach to infinite spatial volume enters.

For every $t>0$ take $s<t$ in (2). By monotonicity,

$$
     F_K(t)\le C_R(t)<\infty,\qquad
     \#\{i:E_{i,K}\le A\}\le C_R(t)e^{tA}
     \tag{3}
$$

for all sufficiently late cutoffs. Real times in this inequality can be defined by spectral powers. Only the bounding times in (2) need to be lattice times.

## 2. Reading the gap from the two faces

In the unmarked transfer representation the normalised kernel of a half-torus is

$$
 B_K=\frac{T_K^{R/(2h_K)}}{\sqrt{Z_K(R,R,R,R)}},
 \quad \operatorname{Tr}B_K^*B_K=1,\quad
 b_{i,K}=\frac{e^{-RE_{i,K}/2}}{\sqrt{F_K(R)}} .
$$

Here $b_{i,K}$ are its singular values. This is exactly the half-integral normalisation used in [the manuscript's reflection construction](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1352). In particular $b_{0,K}\ge C_R(R)^{-1/2}$. More strongly,

$$
  \sum_i b_{i,K}=\frac{F_K(R/2)}{\sqrt{F_K(R)}}\le C_R(R/2),
  \qquad
  \sum_{i\ge N} b_{i,K}^2 \le \frac{C_R(R/2)^2}{N+1}.
$$

The tail bound follows by taking out $b_{N,K}$ and using the sum bound twice. Thus every coordinatewise limit of the ordered half-kernel spectra retains unit squared norm. Identify the varying Hilbert spaces in their ordered eigenbases, adjoining zero modes as needed. The half-kernels then converge in Hilbert–Schmidt norm along this subsequence. This identifies singular values and multiplicities without identifying the cutoff boundary fields pointwise.

Write $b_0=\cdots=b_{g_R-1}>b_{g_R}$ for the limiting singular values at the top. The largest is positive, and its multiplicity is finite because their squares sum to one. On the positive support of the limiting kernel $B$, define

$$
 H_R=-\frac{2}{R}\log(B/b_0),\qquad
 m_R=\frac{2}{R}\log\frac{b_0}{b_{g_R}} .
$$

Section 5 proves $b_{g_R}>0$. This is the fixed-torus gap formula. The ground projection is the spectral projection of $B$ at $b_0$. The ordinary periodic expectation uses $B^2$ as its density matrix and need not be a ground-state expectation.

### Keeping the multiplicities in heat traces

On this same subsequence $E_{i,K}\to E_i\in[0,\infty]$ for each $i$ by the ratio $b_{i,K}/b_{0,K}$, with infinity corresponding to zero. Keep one basis vector per finite $E_i$. Write $T(t)=e^{-tH_R}$ and $P=1_{\{0\}}(H_R)$. Then $E_0=0$ and for every $t>0$

$$
  \operatorname{Tr}T(t)=\lim_K F_K(t)\le C_R(t).
  \tag{4}
$$

For example $(i+1)e^{-(t/2)E_{i,K}}\le C_R(t/2)$, so the summands at $t$ are dominated by $C_R(t/2)^2/(i+1)^2$. This proves trace-norm convergence in the ordered bases, also for lattice times tending to $t$ by using a smaller fixed time. Thus no continuously distributed mass or fractional multiplicities enter (4). A bound on the trace of a single power with no smaller time bound would require care at its endpoint.

In particular $P$ has finite rank $g_R$. Every bounded energy interval contains finitely many levels. If any positive energy exists, the first one $m_R=E_{g_R}$ is strictly positive and

$$
 \|T(t)-P\|=e^{-m_Rt},\qquad
 \|v\|^2-\|T(t)v\|^2\ge(1-e^{-2m_Rt})\|(1-P)v\|^2 .
 \tag{5}
$$

Even before extracting a subsequence, at most $\lfloor 2C_R(s)\rfloor$ levels can have energy at most $(\log 2)/s$. This finite count does not exclude a level at $1/K$. For instance the spectra $0,1/K,1,2,\ldots$ satisfy (3) and have simple cutoff vacua. Their limiting zero eigenspace has dimension two.

## 3. Relation to the Wilson functions

Here is a class of interval insertions for which the identification uses only the original cube. Use widths $w=uL^l$ with $R/w$ even integral. Put a native list $B$ strictly inside the interval, with the level and divisors of the [renormalised expectation](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L130). Require the array of alternating reflected copies on the cube to be admissible at that level. This includes spatial squares at any interior level-grid time. Use finite linear combinations by linearity. Integrate the marked time interval with fixed boundary fields and half boundary weights, dividing by $\lambda_{0,K}^{w/h_K}$, to obtain $A_K(B;w)$. Empty time intervals give the normalised transfer.

For $r=R/w$, gluing at the faces gives exactly

$$
 \|A_K(B;w)\|^r
 \le \operatorname{Tr}(A_K^*A_K)^{r/2}
 = F_K(R)\,\mathbb E_{K,R^4}\prod_{j=1}^r B_j .
 \tag{6}
$$

Here $B_j$ denotes the divided insertion, alternating with its reflected conjugate. The right side is bounded by (3), [reflection of the factors](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4359) and [the finite torus bound](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L161). In particular no absolute bound on a sharp renormalised loop is required.

Choose orthonormal energy bases and take a common further subsequence of matrix elements for this countable collection of lists. The uniform bounds give bounded operators $A(B;w)$ on the space of finite limiting energies. Adjoints pass to the limit. For a cyclic word of such operators with strictly positive empty gaps $s_j$ one obtains

$$
 \frac{\operatorname{Tr}\big(A_1 T(s_1)\cdots A_k T(s_k)\big)}
      {\operatorname{Tr} T(\beta)},\qquad
       \beta=\sum_j(w_j+s_j).
 \tag{7}
$$

Indeed truncate each free transfer to its first $N$ modes. The trace error is bounded by the sum of their trace-norm tails times the product of the operator bounds. These tails vanish uniformly by (4). On the finite blocks take matrix element limits, with any indices escaping to infinity suppressed by their adjacent free times. The same proof gives matrix elements of open words. Padding an insertion on both sides by positive empty times therefore agrees with multiplication by the corresponding heat operators. We never infer convergence of products from weak convergence alone.

At $\beta=R$ and for an admissible common-level union with its original factors, (7) is the original continuum Wilson expectation by [full-sequence convergence on the cube](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4225). A loop winding in time need not be an interval observable.

**Arbitrary strictly separated spatial lists.** For a finite list in one spatial slice retain its original level $q$ and choose $q'>q$. Use $w=uL^{1-q'}$ and place the list at distance $uL^{-q'}$ from the left boundary. The reflected array is now on the $q'$ grid. Apply (6) with level $q'$ and then restore the original divisors. Their ratios and inverses are bounded uniformly in $K$ at these two fixed levels by [the step-factor bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L550). The change can be made separately for each such time interval. Taking $q'$ large enough after fixing the separations leaves positive free gaps, however small the specified separations are. This proves (7) for all finite words of these spatial lists. At a native placement the underlying cutoff multiplications have exactly their original factors. Different choices of the auxiliary widths give the same answer by gluing before the limit.

## 4. Vacuum correlations

Project the two faces onto the top eigenspace of $B$. The resulting ground-state functional on interval words is $\omega_0(A)=g_R^{-1}\operatorname{Tr}(P A P)$. For two such words,

$$
\left|\omega_0(A^*T(t)B)-g_R^{-1}\operatorname{Tr}(P A^*P B P)\right|
 \le e^{-m_Rt}
 \frac{\|(1-P)A P\|_{\rm HS}\|(1-P)B P\|_{\rm HS}}{g_R}.
\tag{8}
$$

The reflection map sends a positive-time word to $A P/\sqrt{g_R}$ in the Hilbert space of Hilbert–Schmidt maps out of $P\mathcal H$. Its inner product is the glued expectation, with an arbitrarily small empty margin if needed. Time shifts act by left multiplication by $T(t)$. Their closed invariant span reduces these self-adjoint operators, so the same gap holds on the reconstructed space. For rank one, the subtracted term is $\overline{\omega_0(A)}\omega_0(B)$. For higher rank it can retain a constant covariance.

One can also ask for an individual ground state. Let $\mathcal M$ be the von Neumann algebra generated by the limiting interval operators, their adjoints and the heat operators. Then $P\in\mathcal M$. If $e$ is a minimal projection of $P\mathcal M P$ and $v\in e\mathcal H$ is a unit vector, the ground space of $\overline{\mathcal Mv}$ is $(P\mathcal M P)v$. It is one-dimensional **only when the corresponding matrix block is scalar**. Indeed for a full matrix block of size $d$ acting with multiplicity, a minimal projection still allows the other $d-1$ matrix units to move $v$. Sector selection alone does not prove simplicity.

## 5. Excitations created by spatial Wilson squares

Use [the manuscript's two-square test](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L999) for a fixed nontrivial irreducible character. Set $a=uL^{-q}$, $c_q=m_\pi/(\nu q)^2>0$ with [the square constant](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L911), and use the manuscript's cell side $d=Ba$, small test period $P_q$ and $J$ centres $z$. Here $B$ is a power of $L$ and $P_q/d$ is twice a power of $L$. For large $q$, $P_q\le R$ and $R/d$ is even. Write $W_i(z)$ for the divided spatial square at $z_0+ia$ and spatial position $\mathbf z$. Set

$$
 G_2=1-\frac1{J c_q}\sum_z
 \overline{(W_{-1}(z)-W_{-2}(z))}(W_1(z)-W_2(z)).
$$

The needed input is the **reflected product estimate** [before the infinite-volume limit](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061). With $n_q=(P_q/d)^4$, it says the $n_q$-th root of the fully reflected product on $P_q^4$ tends to zero in the ordered limits, while $d^4(p_K(P_q^4)-p_K(R^4))$ is bounded above in those limits. The latter follows by the sum over ratios $L$ there, stopping at $R$.

Apply (6) to $G_2$ and reflect the time column in the three spatial directions by the [chessboard inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L295). [Shortening all four counts](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L740) gives

$$
 \|A_K(G_2;d)\|\le F_K(R)^{d/R}
 e^{d^4(p_K(P_q^4)-p_K(R^4))}
 \left(\mathbb E_{K,P_q^4}\prod_{\alpha=1}^{n_q}(G_2)_\alpha\right)^{1/n_q}.
 \tag{9}
$$

The extra factor tends to one by (3) and $d\to0$. Hence $\limsup_K\|A_K(G_2;d)\|\le\epsilon_q\to0$. This step uses fixed spatial volume and requires no boost or clustering estimate.

To see exactly which vectors are tested, let $w=La$ and let $D_{\mathbf z,K}$ be the difference of the two operators for intervals of width $w$ with a single square at times $a$ and $2a$ from the left face. Both have a positive right margin and obey (6). With $M_{\mathbf z,K}$ the cutoff multiplication and $T_K^0(t)$ the vacuum-normalised transfer, their difference is

$$
 D_{\mathbf z,K}=T_K^0(a)M_{\mathbf z,K}T_K^0(w-a)
        -T_K^0(2a)M_{\mathbf z,K}T_K^0(w-2a).
$$

For finite limiting energies each matrix element of the second term is the corresponding one of the first multiplied by $\exp[-a(E_{i,K}-E_{j,K})]$. Both operators are bounded by (6). Thus $P D_{\mathbf z}P=0$. The following estimate justifies passing the squared norm to the limit.

For a spatial square and any native separation $b$ the trace
$$
 C_K(b)=\operatorname{Tr}\big(M_{\mathbf z,K}^*T_K^0(b)M_{\mathbf z,K}T_K^0(R-b)\big)
$$
is bounded at $b=a$ by (3) and the admissible disjoint pair on the cube. For $j$ with $E_{j,K}\le A$ this gives
$$
 \sum_{E_{i,K}>N} e^{-2a E_{i,K}} |(M_{\mathbf z,K})_{ij}|^2
 \le e^{-aN+(R-a)A} C_K(a).
 \tag{10}
$$
The same estimate covers $2a$. Consequently each column of $D_{\mathbf z,K}$ on a fixed finite limiting energy converges in norm, including at a collapsing level. This also justifies using the two one-square terms with arbitrary positive outer padding on such columns.

Pad the cell in (9) with empty time $w$ on each end. For the term centred at $z$ split at $z_0$ and use $D_{\mathbf z,K}^*D_{\mathbf z,K}$, with exterior transfers of lengths $z_0$ and $d-z_0$. This is an exact cutoff identity. On any unit $v\in P\mathcal H$ the exterior transfers tend to the identity on its approximating finite linear combination. Equations (9) and (10) therefore give

$$
 (1-\epsilon_q)c_q\le
   \frac1J\sum_z\|(1-P)D_{\mathbf z}v\|^2
 \le (1+\epsilon_q)c_q .
 \tag{11}
$$

For large fixed $q$ the lower bound is positive. This proves the remaining assertion of (1), also in the cyclic space of every ground vector. Some square difference has a nonzero decaying two-point function with no constant term. Its lowest visible energy may exceed $m_R$.

**A connected correlation without a choice of vacuum.** Write $f_q(b)$ for the ground-projected two-square expectation at separation $b>0$ with the first square conjugated. Use positive margins inside the separation as in Section 3. Spatial lattice translations preserve this trace state. Indeed they commute with the cutoff transfer, hence preserve its cluster of $g_R$ leading eigenvectors for all sufficiently late cutoffs. Tracing over that cluster and passing to the limit gives the assertion. For $t\ge0$, gluing the reflected difference gives

$$
\begin{aligned}
 h_q(t)&=f_q(t+2a)-2f_q(t+3a)+f_q(t+4a)\\
 &=g_R^{-1}\operatorname{Tr}\big(PD_{\mathbf z}^*T(t)D_{\mathbf z}P\big),\\
 0<h_q(t)&\le e^{-m_Rt}h_q(0),\qquad
 (1-\epsilon_q)c_q\le h_q(0)\le(1+\epsilon_q)c_q .
\end{aligned}
$$

The norm convergence in (10) justifies the zero-gap join at $t=0$. Equivalently, shrink the auxiliary one-square widths as in Section 3 so that all free gaps are positive. The disconnected term cancels because the two translates have the same expectation. The constant contribution of any additional ground states also cancels by $P D_{\mathbf z}P=0$. The raw connected correlation of a single square need not enjoy that second cancellation.

### How far up the spectrum the square reaches

The companion test $G_1=1-W_1(z_*)$ gives a stronger conclusion. Apply (9) to this test, using [the same reflected product estimate for both tests](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1061). Write $s=z_{*,0}+a\in(0,d)$ and $A_s$ for the operator for the interval of width $d$ with the single square at $s$. By translation of the entire cell the bound

$$
                  \|A_s-T(d)\|\le\delta_q,\qquad \delta_q\longrightarrow0
$$

holds at every spatial position $\mathbf z$ in (11). For $\Lambda>0$ put $Q=1_{(0,\Lambda]}(H_R)$. On these finite blocks the time factors in the two operators can be divided out exactly. Since the input is in $P$,

$$
 QD_{\mathbf z}P
 =Q(1-T(a))e^{(s-a)H_R}(A_s-T(d))P,\qquad
 \|QD_{\mathbf z}P\|\le a\Lambda e^{d\Lambda}\delta_q .
$$

The exponential on the right is used only after projection to the finite output block. This identity follows first entry by entry at the cutoff, retaining the right heat factors until their input energies tend to zero. Take $\Lambda_q=C/(qa)$ with **any fixed** $C>0$. The manuscript chooses $B\asymp(\log q)^{80}$, hence $d\Lambda_q=CB/q\to0$. The last bound is $o(1/q)$. Subtracting the squared norm from (11) gives

$$
 \frac1J\sum_z\|1_{(\Lambda_q,\infty)}(H_R)D_{\mathbf z}v\|^2
       =(1+o(1))\,\frac{m_\pi}{(\nu q)^2}
       \qquad (\|v\|=1,\ Pv=v).
 \tag{12}
$$

In particular these excitations cannot all lie in a finite set of levels. The argument varies the square with $q$. It gives no numerical lower bound on the first excitation energy.

## 6. Cutoff independence and vacuum uniqueness

### A common spectrum

The [full-sequence argument](FIXED_VOLUME_CUTOFF_INDEPENDENCE.md) compares the normalised half-period singular values through the quantities

$$
 A_K(p)=\operatorname{Tr}(B_K^*B_K)^p
       =\frac{Z_K(pR,R,R,R)}{Z_K(R,R,R,R)^p},
 \qquad p=1-2/L^b,\qquad b=1,2,\ldots .
$$

The [unmarked comparison on rectangular covers](FIXED_VOLUME_RECTANGLES.md) concerns masses after division by the trivial-label factors. The [restoration of these factors](FIXED_VOLUME_CUTOFF_INDEPENDENCE.md#3-restoring-the-trivial-label-constants) uses exact cancellation of short terms at identity and an exponentially small tail as the auxiliary stopping mesh decreases. It yields convergence of $A_K(p)$ at each of these fractions. The accumulation point $1$ is interior to $\Re p>1/2$. Analyticity and Fourier uniqueness determine the singular values with multiplicities. Consequently

$$
  E_{g_R-1,K}\to0,\qquad E_{g_R,K}\to m_R>0.
$$

This step depends on the extension from cubes detailed in the companion note. The existence of a gap in each extracted limit in Sections 1–5 does not require that extension.

### Vacuum uniqueness

The [review](FIXED_VOLUME_WILSON_REVIEW.md) checks the two integration arguments in the Wilson draft. The [comparison in a fixed magnetic class](FIXED_VOLUME_MAGNETIC_COMPARISON.md) extends the proposed bound to the gap above the lowest level in each class. The energy origin in that bound depends on the class.

The [summability check](FIXED_VOLUME_GAP_STABILITY.md#counterexample-in-four-dimensions) shows that even summable errors for the full projected probability law are compatible with a second state collapsing to zero. It does not disprove uniqueness for the Wilson action.

**[Wilson first-gap draft](FIXED_VOLUME_WILSON_GAP.md).** The new proof uses the [exact lift of the weak equation](FIXED_VOLUME_WILSON_LIFT.md) and [summation over the final steps](FIXED_VOLUME_WILSON_LAST_STEPS.md) to address the two issues from the [earlier recheck](FIXED_VOLUME_RECHECK.md). It gives the proposed physical bound $\log(81/19)/(l_0R)$ in the trivial magnetic sector. These extensions require scrutiny. Here $g_0$ counts only that sector and $g_R$ counts the entire ground space.

The [vacuum analysis](FIXED_VOLUME_VACUUM.md) proves simplicity on each component carrying a ground state and gives a necessary and sufficient obstruction in the microscopic face law. It leaves simplicity in the full periodic transfer open.

The [magnetic sector comparison](FIXED_VOLUME_FLUX_PLAN.md) puts a vacuum in the trivial magnetic sector. Strict energy separation from every other surviving sector is open.

The [comparison by local state](FIXED_VOLUME_FLUX_TIES.md) shows that, for the algebra specified there, every state of a positive ground component occurs already at trivial flux. Simplicity in that sector would therefore suffice for a simple vacuum in the locally generated reflection space. Simplicity in the complete transfer space still requires excluding flux ties.

The [covering comparison](FIXED_VOLUME_COVER_COMPARISON.md) contains the two-copy estimate used after the new final-step argument. The [length argument](FIXED_VOLUME_FLUX_LENGTHS.md) shows that equality of ground multiplicities would persist under small changes of a transverse side on the chosen grid. It leaves open ties on a whole interval. Both arguments use cyclic powers of the fixed-period kernel, equivalently repeated temporal periods.

The top singular value of the half-kernel is simple exactly when $b_1<b_0$. A common bound $b_{1,K}/b_{0,K}\le 1-\eta$ for some $\eta>0$ at all late cutoffs is equivalent to simplicity in every subsequential limit. The reverse implication follows by extracting a convergent subsequence of the ordered singular values if the bound fails. A sufficient scalar test is

$$
 \limsup_K\left(\sum_i b_{i,K}\right)^2
 =\limsup_K\frac{Z_K(R/2,R,R,R)^2}{Z_K(R,R,R,R)}<2.
$$

Indeed $\sum b_i^2=1$ implies $1\le b_0\sum b_i$ and multiplicity at least two would give $b_0^2\le1/2$. The pressure argument bounds the sum but does not give this numerical threshold. The threshold is only sufficient.

