# Local Wilson averages in shrinking neighbourhoods

This working note sharpens the [local averaging lemma](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1539) for the straight comparison in four dimensions. We keep the Wilson measure, the scalar history, the rounded paths, the open index conventions and every physical divisor of that construction. We keep the quotient in the reflected norm fixed. The support of the bounded readings can shrink to the loops even for a fixed long list in that quotient.

The [earlier fixed-cell argument](FIXED_VOLUME_VACUUM.md#L144) already shows that the cost per segment tends to zero for a native square. Here we obtain a rate per segment, apply it to lists and decrease the support width as the depth increases. The proof uses the [marked integration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2086) and [iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3220) in the working manuscript. Its first application is to the factor $\exp(16LM C_X/a_r)$ in the [comparison of sixteen cells](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555). A bound by a fixed constant per segment there is too expensive for an arbitrarily thin buffer. We first bound the actual logarithm per segment, including the contributions from earlier steps.

## Statement

Use the compact connected simple matrix group of the Wilson construction. Normalise Haar measure to have mass one. Fix a cell of side $b$ and the reflected cube of side $2b$ as in the local averaging lemma. Fix a finite list $X$ of disjoint loop placements strictly inside the cell, with the reflected lists admissible in the common straight comparison. The constants below can depend on the list, the fixed cell, the chosen stop and the comparison geometry. In particular we require the numerator bound on $s_{N,K}d_{N,K}$ of [the original comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1551). One can use its original large cell. The neighbourhoods in this note can be arbitrarily small **inside that cell**.

Write $I_K(X)=s_{N,K}W_N$ for the original insertion at microscopic mesh $a_N=uL^{-K}$. The $W_i$ are products of normalised characters of the rounded words. Number the meshes from a sufficiently fine fixed stop $a_0=h_f$ towards the microscopic mesh. Then $a_i=a_0M^{-i}$ for $i<N$ and $a_{N-1}/a_N=LM$, where $M$ is the fixed power of $L$ used for ordinary blocks. Take the prescribed compatible subsequence. For a cell function $F$ write $Q_K(F)$ for the sixteenth root of the expectation of its sixteen reflected copies, including the conjugations prescribed by reflection. Use the normalised Wilson expectation on the cube of side $2b$. The [reflection inequality](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532) gives the triangle inequality for $Q_K$.

**Theorem 1.** There are $A<\infty$, $C<\infty$, $0<\eta<1$ and gauge-invariant functions $H_{r,K}$ such that, writing
$$
                   \theta_r=\frac{[\log(2+r)]^A}{1+r},
$$
the following hold for all sufficiently large $r<N$ and all sufficiently late compatible cutoffs. The functions read only links in the Euclidean $C\theta_r$-neighbourhood of $X$ and satisfy
$$
       \log(1+\|H_{r,K}\|_\infty)\leq C+C\theta_r/a_r,
        \qquad Q_K(I_K(X)-H_{r,K})\leq C\eta^r .                \tag{1}
$$
In particular, as a function of a prescribed positive tube width, one can take a sufficiently deep fixed $r$ and then remove the ultraviolet cutoff. The functions at that depth remain uniformly bounded in the cutoff. The theorem does not give a constant uniform in $r$ for their pointwise norms.

We prove the estimate in three steps. The first is a gain in the marked part of the integrated logarithm. The second compares inverse couplings through the original partition functions. The third returns to the probability coupling of the separate histories.

## The marked contribution of one step

Use $x=g^{-2}$ for the current strength. Keep the incidence norm, enlarged input balls, output charts, old slots $\sigma_D$ and failure labels $u_I$ of [(A1)–(A2)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2093). In particular the supremum of each record is taken before summing and a repeated slot is zero. Let $L^{(m)}$ be the integrated logarithm there after the deterministic readings, determinant, classical part and field-independent constants have been removed. The superscript counts marked occurrences, not the number of slots in one occurrence. Write $\|\cdot\|'$ for the norm in (A2). Fixed spare support and failure weights may be spent inside the reserves of that proof.

**Lemma 2.** At physical slot weight the part of the logarithm with old slots satisfies
$$
               \left\|\sum_{m\geq1}|L^{(m)}|\right\|'
                                  \leq C_M g^2 .                 \tag{2}
$$
Here the terms are taken after Gaussian integration of each free record list, as in (A2). The estimate extends to the first two derivatives in the incoming lists on smaller balls. It does not replace the scalar degree-zero bound in (A2).

**Proof.** Degrees $m\geq2$ cost at most $(g/\alpha)^2$ times the amplified sum of (A2), for $g\leq\alpha$. It remains to treat precisely one marked occurrence.

### Flags and contacts

Use the [common choice of old auxiliary links and contact expansion](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2984). A list containing any declared component has a small factor even with the original amplification $\alpha/g$ on the mark. In fact the [real integral bound and the assignment of contacts](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3033) give, after the reserved output price, an exponential of $-c x$ per output failure and $-c x^{1/4}$ per displacement flag. At fixed $M$ the extra log cost per flag is $O_M((1+\log x)^9)$, including the slots assigned to that component. Keep half of the remaining flag exponent at one flagged component. Equivalently insert a counting variable of modulus $e^{c' x^{1/4}}$ per component with sufficiently small $c'$. All three rooted sums still converge with their original slack. Removing the variable on lists with a component gains $e^{-c' x^{1/4}}$. This covers old mandatory terms, the change to unexpanded displacement readings on contacts, and the varying rows of the taper determinant. No independent choice of a gauge or of an auxiliary variable for the two readings at a contact is made.

### Free lists

On a list with no component the only displacement of a free marked reading is the difference from its value at zero. The zero-displacement exponential has already factored out in the commutative algebra of slots, including the open ends. All masks and anchor choices for a free term are fixed at the prescribed real background. In the Taylor indices of [the one-step proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2998) separate degree one in the clipped displacement from degree at least two. Endpoint, saddle and anchor expansions retain their entire original index sums.

The following estimates use a bounded number of distinguished powers in the **whole list**. For one marked occurrence of displacement degree at least two keep two factors $g|z_{e_1}|,g|z_{e_2}|$ before taking absolute bounds. All other displacement factors retain the cutoff $h_{\rm cut}=g^{3/4}$. The twice differentiated product majorant costs at most a fixed additional polynomial in the old support size $l$ and a fixed power of $(1-u)^{-1}$, with $u=(C\Delta+C_{M,D_0}h_{\rm cut})/r$ as in the source. For example the second derivative of $(1-u)^{-q}$ is $q(q+1)(1-u)^{-q-2}$ with $q\leq CMl$. The support slack after the [common Taylor estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3004) absorbs this polynomial. This gives $C_Mg^2$ in incidence before the remaining bounded connected sums.

For degree one, first consider lists with no scalar interaction vertex and no optional Haar factor. The normalised Gaussian marginal is centred, also for the complex covariance expansion. Every precision correction in the walk expansion is a constant or quadratic in the Gaussian variables, and the log determinant corrections are independent of these variables. Global reversal of the integration variables kills the single linear insertion. This cancellation occurs within the integral of the record, before the norm of that record is taken. An odd radial clip can be used in the exact extension off the restricted set. Alternatively replace the single clipped linear term by its ordinary linear term. The error is supported on $|z_e|\geq h_{\rm cut}/g$ and has cost $C_M e^{-c x^{1/4}}$ by the spare Gaussian exponent. The compulsory and optional choices are still summed with their original weights.

If at least one scalar interaction is present, distinguish one, retaining the original bounds on all the others. The following list accounts for the extra gain.

* An ordinary scalar difference gives one factor $g|z_e|$ by the same once differentiated majorant in place of $h_{\rm cut}$.
* A short classical remainder starts at cubic order. Keep three displacement factors, giving $xg^3=g$. The [three-derivative majorant](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3007) was already used there, with the three factors bounded by $h_{\rm cut}$. For constants, relocated linear sums, the long action and the returned quadratic use $C_M x e^{-c_M N_c}$ instead. Choose the logarithmic range constant $A_*$ large enough for $c_M A_*/200>3/2$ for the reduced tail rate. This is compatible with every logarithmic support loss in the flag sums. It is a choice in the expansion, leaving the physical kernel unchanged.
* The [optional Haar factor](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2963) costs $C_tg^2 e^{t|z_e|^2}$. Gaussian normalisation and its matrix walks have already been included in the parity argument.

Thus in the second case the mark costs $g$ and its distinguished partner costs at most $C_M g$. In either case at most four factors $|z_e|$ need to be retained. They may all be at the same physical site. Their product is at most $C_t\exp(t\|z_S\|^2)$ for every fixed $t>0$, with $S$ the actual set of integrated coordinates in that group system. Use a small fraction of the spare Gaussian exponent. Integration still costs a fixed constant per retained coordinate, covered by the same choice of site charge after increasing it by a fixed amount.

For precision on the distinguished vertex count, majorise the three successive rooted tree sums by their nonnegative power series in the free vertex weights. After removing the indicated powers of $g$, the special vertex lists have bounded incidence at the same enlarged exponent. Insert them as additional species multiplied by small fixed variables. The strict rooted inequalities in [the three connected sums](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3048) still hold on a fixed bidisk about zero. The coefficients linear in each of the two variables count a marked vertex and a distinguished partner at arbitrary positions with the required list factorials. They are bounded by the majorant on this bidisk divided by the product of its radii. A single variable suffices for the two-displacement case. Counting all possible partners is an upper bound. This is also valid for a product in the final logarithm, where the Gaussian integrations on its separate factors are separate. The comparison is on the enlarged input balls, so the usual directional Cauchy estimates give the two variation bounds. This proves (2). $\square$

### From the logarithm to each actual divisor

For a prefix of the straight history with minimum strength $X_*$ sufficiently large, allow a bare restart at any grid of the prefix. For every single bin and every adjacent pair let $d_Y$ denote the corresponding positive division factor **of one step**, with $Y$ the chosen slot set. These are $f_b$ and $f_{bc}/(f_b f_c)$ in [the packing calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327), or their reciprocals according to the division convention.

**Lemma 3.** Uniformly in the prefix length, the allowed placements and the restart,
$$
                           |\log d_Y|\leq C_M/X_* .              \tag{3}
$$

**Proof.** The coefficient with no slots and no failure label is an ordinary scalar and its exponential cancels from every ratio to the empty density. The terms with no slots but with failure labels cannot be cancelled this way. Keep their complete mandatory compensation. They have the spare failure exponent of (A2). In the [two changes of representative](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3341) choose the marked fold radius $R_*=D\log(2+X_*)$ rounded up. The ordinary tails cost $C_M e^{-c_M R_*}\leq C_M/X_*$ for fixed sufficiently large $D$. The extra log cost per failure, including the assignment box, all powers of $G_p$ and rerooting, is at most $C_M(1+R_*)^4$ plus a logarithmic term. Indeed there are at most $C_M(1+R_*)^4$ possible marked roots for one failure, the incident sum per root is bounded, and the assignment box is paid once for all powers. On a smaller quotient use the identity fold on the whole quotient as in the source. These costs are $o(X_*)$ and fit the reserved price, uniformly in all steps of the prefix. The scalar fold choices stay fixed. This accounts directly for the dependence on the marked fold radius in [the source estimate](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3362).

Consequently (2) gives a marked error at most $C_M/X_*$ at the bottom of the finite ladder, including differences on the smaller balls. Let $s$ be the deterministic singleton reference and $W=\sum_i\gamma_iN_i(w_i)$ the error distance of [the iteration](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3375). A bare restart has zero error since it can start with the bare singleton reference. The exceptional initial step applied to bare words also has only the stated source error, the deterministic filling including its prescribed connectors. The recurrence
$$
                    W'\leq q_1 W+C_M/X_*,\qquad q_1<1
$$
therefore gives $W\leq C_M/((1-q_1)X_*)$. All weights are fixed independently of $X_*$. For the deterministic reference the identity lift is one on every complete bin, and there is no connected pair perturbation. Hence both factors at that reference equal one. The bounded first derivatives of packing, including the two scalar inversions on their fixed neighbourhoods, bound the difference from one by $C_M(W+1/X_*)$ at the step in question. Positivity and the fixed lower modulus give (3). The [independence of actual division factors from the marked folds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411) allows a different $R_*$ for different prefixes. This choice changes neither the scalar history nor the actual factors. $\square$

## A rate for the strength on the straight grids

The proof of localisation in an arbitrary **fixed** tube needs only $X_*\to\infty$ on fine prefixes. The rate below provides the explicit shrinking tubes in (1). We use the four return variables retained in the pressure computation. Write $D=\dim G$ here.

**Lemma 4.** For four independent Haar returns $B_i$ and $0<\delta<1/2$,
$$
    \Pr\left(\max_{i<j}\|B_iB_jB_i^{-1}B_j^{-1}-1\|\leq\delta\right)
              \leq C\delta^{2D}(1+|\log\delta|)^m               \tag{4}
$$
for some finite $m$ depending on the group.

**Proof.** We first prove the same estimate in a fixed ball of the Lie algebra of any compact semisimple group, using Lebesgue measure, the Lie bracket and the dimension of that algebra. Use an invariant Euclidean norm. Induct on the dimension, starting with zero.

On the annulus where the norm of the four-tuple lies between $1/2$ and one, cover the commuting set by finitely many small coordinate patches. At a commuting tuple $b$ let $\mathfrak h$ be its joint centraliser, of dimension $h$, let $z$ be the dimension of the centre of $\mathfrak h$ and put $\mathfrak m=\mathfrak h^\perp$. The linearisation of the brackets on $\mathfrak m^4$ has kernel precisely the simultaneous conjugation directions. Indeed the commuting skew-adjoint maps $\operatorname{ad}b_i$ are simultaneously diagonal over the complex numbers. On each joint eigenspace at least one eigenvalue is nonzero, and the equations $\lambda_i v_j-\lambda_j v_i=0$ force a multiple of the joint eigenvalue list. The rank on $\mathfrak m^4$ is $3(D-h)$, with $D$ now the dimension in the induction.

Use local coordinates given by simultaneous conjugation by $\exp k$, $k\in\mathfrak m$, of the tuple $b_i+u_i+v_i$, with $u_i\in\mathfrak h$ and $v$ in a fixed complement of that kernel in $\mathfrak m^4$. The differential is invertible at the origin and the volume densities are bounded in a smaller patch. At $v=0$ the $\mathfrak m$ components of the brackets vanish identically. Their differential in $v$ is injective at zero. The integral of that differential along the segment from $0$ to $v$ stays within half the least singular value of the original map in norm, by shrinking the patch. Thus $|v|\leq C\delta$ and $\max|[u_i,u_j]|\leq C\delta$. The latter follows by returning to $v=0$.

The semisimple part of $\mathfrak h$ has dimension $h-z<D$ on this annulus. The centre of $\mathfrak h$ acts faithfully by skew-adjoint maps on $\mathfrak m$, since any kernel element would commute with the whole ambient algebra. Simultaneous two-plane rotation blocks give $D-h\geq 2z$. The volume estimate from $v$ and then induction on $u$ has power
$$
                 3(D-h)+2(h-z)\geq 2D .
$$
The central coordinates of $u$ range over a bounded set. Away from the patches compactness gives a positive lower bound on the maximum bracket. At radius $r$ in a dyadic annulus the volume scales by $r^{4D}$ and the threshold by $\delta/r^2$. The powers of $r$ cancel in the bound with exponent $2D$, so summation down to $\sqrt\delta$ costs at most one further logarithm. The inner ball has volume $O(\delta^{2D})$. A fixed change of ball size only changes constants.

For the group, repeat the patch construction at a commuting tuple $b_i$, with $B_i=\exp(u_i+v_i)b_i$ before simultaneous conjugation. Use the logarithms of the group commutators near identity. The joint maps are now $1-\operatorname{Ad}b_i$ and the kernel calculation is unchanged. At $v=0$ the $b_i$ commute with all $\exp u_j$, so the commutators are in the connected subgroup with Lie algebra $\mathfrak h$ and equal the commutators of $\exp u_i$ and $\exp u_j$. For small $u$ their size controls $|[u_i,u_j]|$. Indeed take local logarithms of $\exp u_i\exp u_j\exp(-u_i)$ and $\exp u_j$, then invert the analytic factor $(e^w-1)/w$ at $w=\operatorname{ad}u_i$ near zero. Use the Lie algebra estimate just proved, including the case of four central group elements where $h=D$. The finite covering argument proves (4). The calculation uses commuting adjoint actions and requires no assumption that the four returns lie in a common maximal torus. $\square$

**Lemma 5.** At a reached straight output of spacing $h_j=uL^{-j}$ denote the strength by $X(j,K)$. On the histories used here, for sufficiently large $j$ and compatible $K$,
$$
           c\,\frac{1+j}{[\log(2+j)]^A}\leq X(j,K)\leq C(1+j).
                                                                    \tag{5}
$$

**Proof.** The upper bound follows from the [bounded increments](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2239) and the fixed stop upper bound. For the lower bound take $P=2L^p h_j$ with $p$ fixed sufficiently large and compare the **same** microscopic quantity
$$
             D_K(P,L^2P)=\log Z_K(P)-L^{-8}\log Z_K(L^2P)
$$
in two calculations. All extensive constants of the scalar construction cancel with their given normalisations.

In [the native pressure proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3478) use first a sequence with $j,K-j\to\infty$. Its terminal side count $N$ and strength $x$ satisfy $x\asymp j+1$, $h=\log x$, $N=O(h^2)$. On the retained set $xH_N\leq h^{10}$, [the tree fillings](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3521) imply a return commutator bound $C N^2 x^{-1/2}h^5$. At fixed returns the upper Gaussian integration in [the determinant calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3555) is uniform. Instead of integrating this upper bound over all returns with cost one, use (4). Since $N=O(h^2)$ the extra factor is at most $x^{-D}h^{C}$. This applies also to the larger grid with $L^2N$ in place of $N$. The existing lower bound already includes $x^{-D}$ up to powers of $N$. Hence with the original $E_N,B_\ell(x)$,
$$
       \log Z_K(P)+E_N-N^4B_\ell(x)
                        =\frac{D}{2}\log x+O(\log h) .
$$
Here and below $D/2$ refers to half the group dimension. The same formula holds for the larger grid with its corresponding vacuum constant. The [vacuum error](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3488) tends to zero. Thus
$$
     D_K(P,L^2P)=
          \frac{D}{2}(1-L^{-8})\log(1+j)+O(\log\log(3+j)).
                                                                    \tag{6}
$$

At the straight output on the same two periods the terminal site counts are fixed, $V$ and $L^8V$. Refine the upper estimate for the [reduced mass](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2249) as follows. Write $X=X(j,K)$. On passing fields each of the $3(V-1)$ contractible generators in the tree calculation and the six commutators of the four returns has a fixed filling. Thus the classical action is bounded below by a positive constant times the sum of their squared defects, by the [regular comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2193). The constant can depend on $V$. Tree Haar measure is product measure, including after the integral changes of generators, which can be implemented by interchanges, inversions and multiplication of one generator by another. The contractible coordinates cost $C_V X^{-3D(V-1)/2}$. For the remaining integral (4), summed on dyadic shells of the maximum commutator starting at $X^{-1/2}$ with the Gaussian weight, gives $C_V X^{-D}[\log(2+X)]^m$. Fields with failures still cost $O_V(e^{-cX})$. Use the existing lower bound with the returns within $X^{-1/4}$ of the identity to obtain
$$
       \log Z^\circ=-\frac{3DV-D}{2}\log X
                          +O_V(1+\log\log(3+X)).
$$
The [cover constant](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2210) and the strength used on these two compatible quotients are common. Consequently $D_K(P,L^2P)$ also equals $\frac{D}{2}(1-L^{-8})\log X+O_V(1+\log\log(3+X))$. The straight construction reaches these outputs and $X\to\infty$ by [the exit argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3603). Comparing with (6) and the upper bound proves (5) on the indicated sequences. If $K-j$ stays bounded use the original bare strength comparable to $K$ and the bounded increments. This gives uniform constants by the subsequence test, using the uniform error constants in the growing native calculation. $\square$

The proof of (5) is only needed on the straight grids. In particular the coarse monotonicity comparison for a tilted quotient with a different integer side multiplier would not give the matching coefficient in (6).

## The original divisors and the physical buffer

Use precisely [the restarted divisor](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1547) $d_{i,K}$ on the cube of side $2b$, calculated from the scalar history of the actual cutoff. Thus $s_{i,K}=s_{N,K}d_{N,K}/d_{i,K}$. We claim
$$
                   |\log d_{i,K}|\leq C+C\theta_i/a_i .          \tag{7}
$$
For a step with output mesh $a_k$, $k<i$, take the prefix through that output. The minimum strength on it is at least $c/\theta_k$ for large $k$ by (5), since $j=f+nk$ at the ordinary grids and $M=L^n$. The first, exceptional block has the same estimate using its bare strength. Lemma 3 bounds each log factor by $C\theta_k$. There are at most $C_X/a_k$ single bins and adjacent pairs at that output. This counts the actual path intervals with the original connector convention. For bounded $k$ use the fixed bounds on the positive factors of [the open comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2417). Hence it suffices to sum $\theta_k/a_k$. For $i/2\leq k<i$ use $\theta_k\leq C\theta_i$ and the geometric sum. For $k<i/2$ the earlier terms cost $O(M^{-i/2}/a_i)$, up to a fixed constant for the exceptional block. This proves (7), including the restarted calculation where the first available word is bare. The original bound on the numerator gives
$$
                    |s_{i,K}|\leq C e^{C\theta_i/a_i}.            \tag{8}
$$
No independently chosen renormalisation of a shortened word has entered the calculation.

### Coupling in a tube

Take $\rho_r=B\theta_r$ with $B$ fixed large. Retain the microscopic links within distance $\rho_r$ of the given list. Complete the others with independent Haar links on the same quotient. Average $s_{r,K}W_r$ over this completion and over the actual normalised transitions from the microscopic input down to $a_r$. The result is $H_{r,K}$. It is gauge invariant by equivariance and invariance of the Haar completion, and (8) gives (1) for the norm. For large $r$ the tube is inside the cell. Use the actual insertion at $r=N$.

Consider a reflected array with depths $r$ or $r+1$, using independent completions and transition randomness in the separate copies conditional on the microscopic field. Couple them to a single common history as in [the source proof](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555). This time erode each **tube** by widths
$$
             w_i=c_0\rho_r M^{-(i-r)/2},\qquad r\leq i<N,
$$
where $c_0$ is small enough that their sum is less than $\rho_r/8$. We can start with a fixed fraction of $\rho_r$ common to the two depths since $\theta_{r+1}/\theta_r\to1$. The words at either depth, including the rounding error, are retained. The coupling uses only the distance from a retained root to the discarded data. Equivalently cover the retained roots by balls of radius $w_i/2$ inside the preceding tube. All finite path choices, masks and tests there use the same input, including at ties. The exponentially weighted row bound on the remaining forcing and the contraction of the implicit and integrated drifts give $C e^{-c w_i/a_i}$ for the difference of centres. The one-link chord densities then cost $C x_i e^{-c w_i/a_i}$ in total variation. This is [the weighted drift comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1557) with distance to the tube complement. No derivative of a mask and no smoothness of the tube boundary is used.

The interiors of the sixteen copies are disjoint. Conditionally on all previous levels, use independent common-part couplings of the final link noises in those interiors. Complete each run elsewhere with its prescribed conditional law, keeping the separate copies independent in their marginal. Counting even the whole cube at each level and using $x_i\leq C(1+i)$ bounds the probability of any mismatch by
$$
 C\sum_{i=r}^{N-1}(b/a_i)^4(1+i)
       \exp[-c(\rho_r/a_r)M^{(i-r)/2}]
                   \leq C' e^{-c'\rho_r/a_r}.                   \tag{9}
$$
For the last inequality $\theta_r/a_r$ grows faster than $r$, absorbing the prefactor at $i=r$, and the remaining exponential beats every fixed geometric growth in $i-r$. The constants $c,c'$ are independent of $B$ for large $r$.

On a mismatch the cost of the two products is bounded by $C\exp(C_1\theta_r/a_r)$ by (8) and the bounded ratio of consecutive mesh sizes, including $LM$. Choose $B$ so $c' B>2C_1$. After multiplication the error still decays as $\exp(-c''\theta_r/a_r)$. This is where the original fixed price per slot would have prevented any shrinking buffer.

### Returning to the marked calculation

In the common history carry the deeper words through one step and add the remaining bare words at depth $r$. The slots of the latter are new. Their exponential of bare singletons commutes with coefficient extraction in the failure labels. The [mixed-depth comparison](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1563) now applies without a change in its geometry or in its input balls. In particular restriction to whole bins gives each copy exactly its own $d_{i,K}$. After division its prefactor is $s_{N,K}d_{N,K}$ or the reflected conjugate. The two-input contraction on the **same** scalar history and the fixed-stop Lipschitz bound give error at most $Cq^r$, $q<1$, relative to the common all-$r$ value.

Expand the sixteen differences defining $Q_K(H_{r+1,K}-H_{r,K})^{16}$. The all-$r$ value cancels. The remaining bound is $C(q^r+e^{-c''\theta_r/a_r})$. Take the sixteenth root and sum the geometric tail up to $N$, using $H_{N,K}=I_K$. This proves Theorem 1. $\square$

### A version independent of the pressure rate

For a fixed positive tube width one can omit Lemmas 4 and 5. For every $\epsilon>0$, the original [divergence of strength on fine prefixes](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3603) and Lemma 3 give log factors bounded by $\epsilon$ on all sufficiently fine outputs. The geometric count in (7) then gives $\lim_{i\to\infty}\sup_{K:N\geq i}a_i|\log d_{i,K}|=0$ along the compatible histories. This already pays for (9) at any fixed positive tube width. The rate in (5) is used to specify the decreasing widths before taking the limit.

### What the estimate gives for a cut

The construction allows the neighbourhoods of two separated loops to be disjoint at any prescribed positive distance. At fixed geometry the support can first be restricted strictly to its own side, with the physical divisor and the reflected error estimate (1). For a loop crossing a cut the tube is still connected across it. Restriction to the slots of an open piece in the iteration preserves its two gauge indices. Integrating the two pieces against independent endpoint gauges would erase a nontrivial open coefficient. The proof of (1) keeps the trace contractions, including the ones at these endpoints. It does not identify the reading of a crossing loop with a product of invariant readings confined to the individual sides.
