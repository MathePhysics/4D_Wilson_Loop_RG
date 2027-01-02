# Local nuclearity for the four-dimensional Wilson net

*Research note. A proposed proof using three spatial strips and Gevrey time tests.*

## 1. Statement and inputs

**Take the ultraviolet limit first**, at fixed physical periods. Use the same cutoff extraction for all the auxiliary sections. Then let the cubes of side $S=2uL^s$ tend to infinity along the prescribed volume subsequence. Use the loop classes, normalisation, real-time fields and graph algebras of [IV, §§1 and 9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L159). Measure lengths in units of $u$ below. We work first with the periodic limit and then with its ergodic decomposition.

**Conditional claim.** On the globally cyclic sector, for every bounded double cone $O$ and every $\beta>0$, the map
$$
          \Theta_{\beta,O}\colon M(O)\longrightarrow\mathcal H,
                   \qquad A\longmapsto e^{-\beta H}A\Omega
$$
is nuclear of all orders. This concerns the full algebra, including products of independently boosted Wilson fields. Write $\nu_p$ for the infimum of $(\sum_j(\|\ell_j\|\|v_j\|)^p)^{1/p}$ over decompositions $\sum_j\ell_j(\cdot)v_j$ for $0<p\le1$. With $\Lambda(d)=1+\log(2+|\log d|)$ the bound obtained here for $0<\beta\le1$ is
$$
          \log \nu_p(\Theta_{\beta,O})
                    \le C_{O,p}\big(1+\beta^{-3}\Lambda(\beta)\big). \tag{1}
$$
The same argument gives the estimate in almost every component of IV, Theorem 1.2(iv), allowing component-dependent constants. Nuclearity of all orders means summability of the costs to every fixed positive power. For powers above one use a nuclear decomposition.

The following hypotheses refer to working manuscripts. The joint use of the first two is important. For each finite list of turns we need auxiliary periods on which the marked comparisons and the unmarked shifted trace construction are both valid.

* **Marked integrals.** Use the local uniform bounds and continuity for disjoint placements on fixed compatible quotients, the comparison under $Q$, and the finite factors of [IV, §§7.1–7.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L604). Use the repeated-insertion estimates in the proofs of [Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141) and [Lemma 9.6](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1271), including their marked packing bounds. The precise uniformity in the narrow time interval is discussed in §3.
* **Empty integrals.** Use the rectangular pressure and the compatible shifted trace construction of [the lattice gap notes, (68an.270)–(68an.278)](LATTICE_MASS_GAP.md#L8898), as used in [the finite spatial torus calculation](CONTINUUM_BUBBLE.md#L4341). In particular we use that construction on the *same* compatible length approximations as the marked comparison in §4. Only the finite-section momentum bound is used here. The argument is independent of a mass gap.
* **Reconstruction.** Use the two-cut Gram identities, boost continuation on heat vectors, Gevrey domains and local graph construction of [IV, §§9.1–9.9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1104). Write $3/4<\alpha<\sigma<1$ for the energy growth and test decay exponents, reserving $\beta$ for the heat time. The smooth domain is $\mathcal E_\alpha=\bigcap_{s>0}\operatorname{Dom} e^{s(1+H)^\alpha}$.

The proof follows the period changes of the 3D Wilson argument, §5 (Wilson_Local_Algebras_3D.pdf page=63). The shorter ordinary-field argument (Ordinary_Nuclearity_3D.pdf) supplies the order of the cuts and the finite-dimensional translation argument. A rotation of a Wilson loop changes its spacetime support. Consequently we retain angular derivatives on the finite sections and sum the rapidity series only after taking the volume limit.

There are two separate boundary issues. The growth in IV, Lemma 9.6, makes direct integration of the logarithmic majorant around a crossing circle divergent. Section 2 gives an interior estimate that works at both crossings. The boundary of a two-insertion norm requires a different estimate, supplied by the Gevrey test in §8.

## 2. Two analytic estimates

### A bound across a diameter

Let $F$ be holomorphic throughout a disc and $d(z)$ the distance to a line. Suppose off that line
$$
             \log^+|F(z)|\le A+B d(z)^{-p},\qquad p>0 ,
$$
with $A\ge0$, $B>0$. On the concentric disc with a spare distance $r>0$ to the boundary one has
$$
             \log^+|F(z)|\le A+C_p B r^{-p}.                       \tag{2}
$$
The constant is independent of any prior bound on the line.

**Proof.** Put $v=(\log^+|F|-A)_+$, a nonnegative subharmonic function. If $v(z_0)>M$, take the disc about $z_0$ of radius $D(B/M)^{1/p}$. Outside the band of width $(2B/M)^{1/p}$ on either side of the line one has $v\le M/2$. Choose $D$ depending only on $p$ so the band occupies less than a quarter of the disc. If $v\le2M$ throughout, the area mean is less than $M$, a contradiction. Hence a point with $v>2M$ lies within that distance. Iterate with $2^j M$. The sum of the distances is at most $D(B/M)^{1/p}/(1-2^{-1/p})$. If this is less than $r/2$ we get unbounded values on a compact subset of the original disc, which is impossible. This proves (2).

We will apply (2) to functions already joined through the line at a fixed regulator. It supplies a uniform bound for removing that regulator. It also applies to $\log^+|F|/(k+1)$, with the same proof. In particular a factor $d(z)^{-k}$ in a bound for the $k$th Taylor coefficient only costs an exponential in $k$ on interior discs.

### Gevrey boundary values with a uniform error

Write $P(h)=h^{-3}(1+|\log h|)$ for $0<h\le1$. Suppose a holomorphic family on one side of an interval has norm at most $C\exp(CP(h))$ at height $h$, locally uniformly in the real coordinate. Pair with a compactly supported test $f$ satisfying $\|f^{(j)}\|_\infty\le C A^j(j!)^{1/\sigma}$. Put $\kappa=\sigma/(1-\sigma)>3$. In the upper half-plane choose
$$
 f_h(x)=\sum_{j\ge0}\frac{(ih)^j}{j!} f^{(j)}(x)
             \chi(D h j^{1/\sigma-1}),
$$
where $\chi$ is one up to one and zero from two onwards and $D$ is sufficiently large. The series is finite at $h>0$. The support in $x$ stays fixed. The terms are bounded by a geometric sequence by the derivative estimate. In $(\partial_h-i\partial_x)f_h$ consecutive terms cancel except at the cutoff, where $j$ is comparable to $h^{-\kappa}$. Polynomial losses are absorbed in the geometric bound, giving
$$
 \|(\partial_h-i\partial_x)f_h\|_\infty\le C'e^{-c h^{-\kappa}}.
$$
Changing the sign gives the lower half-plane version. After integration by parts, taking the smeared boundary from height $h$ costs at most
$$
       C'\int_0^h \exp(CP(u)-c u^{-\kappa})\,du .                  \tag{3}
$$
Here the comparison value at height $h$ uses $f_h$. This tends to zero uniformly in the family. On fixed sections the boundary is the usual smeared band sum whenever the undamped terms grow like $\exp(C(1+j)^\alpha)$ in a single free band $j$. Indeed the same Taylor estimate after $l$ real derivatives, using $(j+l)!\le 2^{j+l}j!l!$ and increasing $D$, gives uniform Fourier decay $\exp(-c|\omega|^\sigma)$ and pointwise convergence of the test transforms. For the two-letter application one may apply (3) to one time variable while keeping the other real. Compare [the trace norm calculation at the real boundary](YM4_Factoriality/Archive/09-Boundary-inequalities/YM4_Boundary_Correlation.md#trace-norm-in-the-tube-and-at-the-real-boundary).

## 3. Finite-volume kernels and the heat cost

Divide all unmarked integrals by the exponential of a common bulk pressure times the volume. Denote the resulting limiting pressure by $\pi$, using zero infinite-volume pressure. For a spatial three-torus $\Sigma$ write $H_\Sigma$ for the excitation Hamiltonian,
$$
 T_\Sigma(t)=e^{-tH_\Sigma},\quad z_\Sigma(t)=\operatorname{Tr}T_\Sigma(t),
 \quad Z(t,\Sigma)=e^{t\lambda_\Sigma}z_\Sigma(t).
$$
Use the full finite-energy space $\mathcal K_\Sigma$ in the raw row ultraproduct, obtained by closing the span of the bounded energy bands with the top-normalised transfer. The scalar $\lambda_\Sigma$ is the limiting logarithm of the subtracted top eigenvalue per unit time. At fixed positive lengths the ordered eigenvalues and all positive heat traces pass to a common extraction. For example weight each subtracted unit-time eigenvalue by itself and use the integer-time traces as moments of a finite measure of bounded support. Divide by the coordinate away from zero. The trace above energy $E$ at $t$ is bounded by $e^{-tE/2}z_\Sigma(t/2)$ with the analogous bound before the limit. Consequently traces of bounded factors between positive gaps pass to finite-energy compressions, also on a cycle through different fixed sections. The proof uses truncations at continuity levels and the same raw row at each occurrence of a section.

**Small sides.** For $s$ no larger than any transverse length and $s$ small, the estimates needed below are
$$
  0\le\pi(s,\Sigma)\le C s^{-4}\Lambda(s),\qquad
  \log z_\Sigma(s)\le C\,|\Sigma|\,s^{-3}\Lambda(s).                \tag{4}
$$
Indeed [the one-ratio bound of IV](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1067) on a cube of side $a=2L^{p-j}$ bounds $a^4(\pi(a,a,a,a)-\pi(La,La,La,La))$ by $C(1+\log(2+j))$. Sum to a fixed large side with the weights $L^{-4i}$. Separate monotonicity bounds the rectangle by a cube on a smaller comparable compatible side. The vacuum slope in bulk units is nonnegative by taking the long-time limit of the pressure. Equivalently bound $\log z_\Sigma(s)$ by $2\log Z(s,\Sigma)-\log Z(2s,\Sigma)$ using monotonicity of the relative trace. These limits concern fixed positive $s$ before decreasing $s$. The factor $\Lambda$ in (1) comes from this calculation.

### Marked normalisation on finite quotients

Use the placement $c(C)G_K(C)$ of [IV, §7.4](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L839) also on the auxiliary sections. In a coordinate plane take $Q=\tfrac15\left(\begin{smallmatrix}3&4\\4&-3\end{smallmatrix}\right)$, $d=\operatorname{diag}(-1,1)$ and $E=Q^{-1}dQ$, acting trivially on the spectators. A single $Q$ comparison carries the orientation-dependent multiplier $a_Q(C)$. Apply it to $\Gamma$ and $E\Gamma$. Since $QE=dQ$, signed symmetry of the intermediate quotient gives for the uncorrected limits
$$
 U^{E\Gamma}(EX)=\prod_{C\in X}\frac{a_Q(C)}{a_Q(EC)}\, U^\Gamma(X).
$$
Here products and rotations carry the whole list and all reference choices. On a class occurring in some nonzero periodic list the correction satisfies $c(EC)/c(C)=a_Q(EC)/a_Q(C)$, by the bounded cocycle calculation in IV. Thus the corrected **finite-quotient** identity has factor one. The same holds for the bulk-subtracted unnormalised integrals since the mass comparison has zero limiting logarithmic error. We may iterate on any finite chain of compatible quotient pairs. Signed permutations have factor one.

A class occurring only in zero lists of the periodic functional can be discarded in constructing its reflection space and graph net. Each upper list containing it is null by the reflected square. Each corresponding interval operator is zero on the dense lists. The same holds almost everywhere in the component law by integrating the nonnegative reflected squares, using countable dense placements and continuity. Thus this argument needs the cocycle cancellation only on the active classes. No scalar is divided out of a possibly zero joint correlation.

### Real angles at small widths

For a spatial loop $C$ of radius $r$ let $K_{\Sigma,h}(\theta)$ be the top-normalised interval kernel of its Euclidean tilt through $\theta$ centred between faces at $\pm h$. Take the bare limit on energy bands with spare margins. On the cube $\Sigma=(S,S,S)$ write
$$
     \mathcal N_{h,S}(K)= z_\Sigma(S)^{-2h/S}\|K\|_{S/(2h)} .
$$
This uses the Schatten norm. An empty interval of length $2h$ has normalised norm one. Adjoining heats decreases this norm by Hölder. Constants for a single loop may depend on its shape, level and character.

For $|\theta|(1+r)<c_0h$ with $c_0$ sufficiently small and $h$ small, the real-angle estimate used here is
$$
 \log(1+\mathcal N_{h,S}(K_{\Sigma,h}(\theta)))\le C(1+P(h)).
                                                                    \tag{5}
$$
On a fixed sufficiently large rectangular section of compatible sides the same bound holds in operator norm with a section-dependent constant. Here and below all small-width estimates are taken at each fixed width after the bare limit.

The extension of the width calculation to these tilts uses the following details. Choose $b=L^{-j}$ between $h/(2L)$ and $h/2$ and take $c_0<1/(32L)$. The tilted loop fits in the middle half of a time cell of width $b$. At the cutoff centre it to within one mesh step, reflect the actual word and its divisor and restore the end margins at the end. On $S=2L^s$ the power $S/b$ is even. Its normalised Schatten power is the alternating time column. Disseminate in the three spatial directions and shorten to the fixed cube of [IV, Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1155). The copies in this cube have separation at least a fixed fraction of $b$ in time or a fixed spatial margin. The stopping calculation of Lemma 9.6 uses $O(b^{-4})$ sites, $O(b^{-1})$ copies and $O(b^{-2})$ marked intervals. A stop a fixed number of compatible steps below $b$ suffices. A rigid tilt preserves every within-loop distance and the buffer between copies preserves the packing bound. The angle varies in a compact orbit of a fixed class. The comparison of the divisor at a fixed stop uses the uniform short-polygon bounds of IV, §7.1 and the bounded $c$. The further steps cost $O(b^{-1})$ in the logarithm per copy by the count of intervals and adjacent joins. The absolute stopped integral and the small-ball denominator thus give $C b^{-3}(1+|\log b|)$ in the logarithm after taking the root. This uses the packing and divisor estimates *before* taking the root, not a fixed-list constant raised to a vanishing power.

For the fixed-section version, repeat the time column to a fixed large ordinary period $T_0=2L^a$ and cut out a spatial strip of width $T_0/2$ in each spatial direction in turn. Take $T_0$ large for the loop diameter and smaller than the section sides. Each cut bounds the integral by the square roots of the occupied double and the empty complement double. The last cube has eight spatially reflected copies of the column. Their fixed spatial separation gives the same stop counts with changed constants. The empty masses and top normalisations are bounded at these fixed periods. Taking the $T_0/b$ root bounds the operator norm. The same spatial cutting argument at **fixed positive margins** gives bounded interval kernels for disjoint lists on large rectangles. Positive end heats allow energy truncation at each end. The periods required for the geometry depend on the diameter bound, while the stop and the constants can be chosen separately for each fixed list.

## 4. Angular regularity at a fixed section

We need all angular orders with a common region of localisation. The constants may depend arbitrarily on the order. This section and §5 supply the finite-section counterpart of the derivatives of the imaginary boost. Compare the two-direction argument in three dimensions (Wilson_Local_Algebras_3D.tex L5475).

### Turning a pair on the torus

Let $V_h(g)$ be the interval kernel of $gC$ for $g\in SO(4)$ at a large half-width $h>2r$, allowing any initial orientation. For each coordinate $x$ of spatial length $X$ consider a rectangle with time length $T$ near $X$ and the other two lengths fixed. Put two loops at zero and $(T/2,0,0,0)$, with independent initial orientations. Rotate both about their respective centres through angle $\gamma$ in the $t,x$ plane. Use the bulk-subtracted unnormalised correlation. We claim local analyticity of this correlation in the common angle at $T=X$, uniformly over the two orientations at these fixed lengths.

First vary the ordinary lengths with the real shapes fixed. In time vary the two empty intervals equally. In each spatial direction vary the empty complement of a central strip enclosing both projections. Positive empty powers interpolate holomorphically. On compact length boxes with strict margins the occupied norms are uniformly bounded. To see this for one packet on an auxiliary rectangle, isolate it successively in each direction in a strip of half a fixed large cube side and double that strip. At the last stage the fixed cube carries separated reflected copies. The other factors are empty, bounded by the rectangular pressure. For two centres first cut between them with spare end lengths. These bounds are independent of divisibilities of nearby lengths. On the dense compatible length grids the one-variable Cauchy bounds therefore give joint continuity and a separate analytic extension in each length. For joint extension expand in tensor Chebyshev polynomials on a smaller real box. The coefficients are bounded by $C\exp(-c\max_i n_i)$ by using the ellipse in the largest index. This also gives joint continuity in the real orientations by approximation at a single compatible length tuple and the equicontinuity in IV, §7.1. The same loop normalisation is used when changing an empty length.

Write $T=v\sin\phi$, $X=v\cos\phi$ near $\phi=\pi/4$. The correlation is analytic in $\phi$ at fixed $\gamma$. Hold $\gamma+\phi$ fixed instead and turn the whole rectangle through $\phi$ by the matrix with first row $(\cos\phi,-\sin\phi)$. Writing $a=\sin\phi$, $b=\cos\phi$, the first period and the sum of the two periods become
$$
                   (vab,va^2),\qquad (0,v).
$$
The second centre is half the first period, so each of two transfers has closing shift fraction $a^2/2$. Both turned packet shapes are fixed along this line.

Here is the precise use of the shifted trace input. Let $G$ be the dense group of angles generated by $dE$ in IV, §7.4 and quarter turns. These angles have rational sine and cosine. First take finitely many angles of $G$ near $\pi/4$. Approximate $v$ and the two spectator lengths by lengths in $\mathbb Z[1/L]$ with a common grid divisor clearing the denominators of all intermediate turns, periods, half-periods and the desired rational shift fractions. This is possible by choosing a large fixed common integer multiplier on a sufficiently fine grid, then rounding the lengths to its multiples. At each stage choose a common finer compatible stop, keeping the lengths fixed through the bare limit. The aspect and common-divisor constants may depend on the finite list. This is the ordering in [the compatible rational approximation following (68an.270)](LATTICE_MASS_GAP.md#L8903). Exhaust the angles and rational shifts diagonally, including the unmarked approximations for the momentum estimate. The marked equalities use only words in $E$ and signed permutations.

For precision, take the rational plane data of the shifted trace argument in units of $v$. At a finite stage replace this common unit by $v_j$ close to $v$ with the required divisibilities, using the same $v_j$ for every one of the first $j$ angles. In those units all the plane periods above have rational coordinates, including at intermediate steps in each word of turns. Thus the extra marked requirements only enlarge the finite common denominator. The spectator periods can be approximated separately, identically for all these turns. Each fixed approximate rectangle is treated through the bare limit before increasing $j$. The ordinary marked side has a unique limit along these length approximations by the empty-interval continuation. On the shifted side one must extract the unmarked translation phases and the marked matrix entries together. An unmarked trace obtained on unrelated approximations would not identify those phases.

Use a simultaneous energy and translation basis on the turned spatial section. Extract the ordered levels, the rational phases and the entries of the two fixed packets with positive end heats. The same two limiting matrices $M_1,M_2$ work on the entire countable family at fixed $\gamma+\phi$. By (68an.273)–(68an.278) the phases are $e^{2\pi i k_i\theta}$ with $k_i\in\mathbb Z$, and $|2\pi k_i/v|\le C E_i+C_\Sigma$ on this limiting section. To pass from the trace to the individual characters, isolate each distinct energy by large time powers. The resulting sum of characters on the finite eigenspace agrees at all rational fractions with the Fourier sum of the momentum multiplicities. Distinct characters of a group are linearly independent, so the multisets coincide. The period-independent extensive subtraction only shifts the energy origin at this fixed section.

If $h_1,h_2$ are the packet half-widths, put $s=vab/2-h_1-h_2$, strictly positive with a fixed margin. The turned expression is, up to the sign convention for translation,
$$
 e^{vab\lambda_\Sigma}\operatorname{Tr}
 \big(M_1 T_\Sigma(s)U(a^2/2)M_2 T_\Sigma(s)U(a^2/2)\big).
$$
Positive gaps justify the limit by spectral truncation. The momentum estimate gives holomorphy on a fixed complex neighbourhood of the real angle interval by reserving half of each gap for trace class. The unturned expression agrees there on the dense real angles by §3 and length continuity. This proves analyticity along the second family of lines with uniform bounds. Use the two-variable Chebyshev argument in the independent coordinates $\gamma,\gamma+\phi$ and restrict to $\phi=\pi/4$.

### A single loop and arbitrary axes

At half-width $X/4$ the Hilbert–Schmidt Gram function of the kernels on the $x$ rotation circle is just the preceding pair integral up to a fixed scalar. Since time reflection reverses this rotation, common turning continues
$$
                   (V(u-s),V(v+s))_2
$$
in $s$ on a uniform disc, where $V(t)=V_{X/4}(R_{0x}(t)g)$. Integrate over $u,v$ with the Fourier weight $e^{in(u-v)}$. The result for real $s$ is $e^{2ins}\|\widehat V(n)\|_2^2$. Use either sign of imaginary $s$ to get exponential decay for each of the three time-space circles. Add empty heat to reach the same half-width $h_*=\max_i X_i/4$.

The next calculation covers circles that cease to be time-space circles after a change of cut. Let $X_i$ now denote the three time-space infinitesimal rotations on $SO(4)$ and $Y_{ij}=[X_i,X_j]$ the other three up to signs. In Haar second norm with Hilbert–Schmidt values,
$$
                  \|X_i^k V_{h_*}\|_2\le C^{k+1}k!.
$$
On a spectral space of the nonnegative rotation Casimir $-\sum X_i^2-\sum Y_{ij}^2$ with eigenvalue $\lambda$, each generator has norm at most $\sqrt\lambda$. For a vector $v$ there,
$$
 \begin{aligned}
 \|Y_{ij}v\|^2
 &\le\|X_jv\|\,\|X_iY_{ij}v\|+\|X_iv\|\,\|X_jY_{ij}v\|\\
 &\le C(1+\sqrt\lambda)(\|X_iv\|^2+\|X_jv\|^2).
 \end{aligned}
$$
Commute $Y_{ij}$ past $X_i,X_j$ to obtain the second line. Thus on a band $D^2\le\lambda<4D^2$, $D\ge1$, one has $\sum_i\|X_i v\|^2\ge cD\|v\|^2$. Convexity of the spectral moments gives $(cD/3)^k\|v\|^2\le\sum_i\|X_i^k v\|^2$. Choosing $k$ a small multiple of $\sqrt D$ bounds the band of $V_{h_*}$ by $C e^{-c\sqrt D}$. Sobolev embedding on the compact six-dimensional group costs only a polynomial in $D$ for the supremum. Every unit plane rotation has generator norm at most $2D$ on the band by conjugacy. Summing the dyadic bands gives
$$
                \|\widehat V_h(n)\|_2\le C_h e^{-c_h\sqrt{|n|}}
                         \qquad(h>2r).                              \tag{6}
$$
For $h<h_*$ first use the uniformly bounded Hilbert–Schmidt norms at a fixed $h'\in(r,h)$, from doubled disjoint packets with spare margins. If the doubled time is too short for the fixed-quotient calculation, use a higher even power for operator norm and add heat on both sides. Interpolate each Fourier coefficient between $h'$ and $h_*$ by adjoining heat. This gives (6) at $h$ with section-dependent constants. No uniformity over sections has been used.

## 5. Uniform angular derivatives on the large cube

We now transfer (6) to the normalised Schatten norm. The last cut in this step must have a rectangular transverse lattice, so we give the positions explicitly.

Choose $q=2L^k$ large compared with the packet and the fixed-section bounds, $e=20q$, $c=5e$, $a=5c$, $P=5a$. Choose a cell side $B=L^b$ much larger than $8P$. For $S\ge 2B$ and a linear combination $D$ of orientations of one loop, the alternating column and spatial reflection bound give
$$
 \mathcal N_{B/2,S}(K_{B/2}(D))
 \le e^{B^4(\pi(2B,2B,2B,2B)-\pi(S,S,S,S))}
          |\mathcal T_{16}(D)|^{1/16},                               \tag{7}
$$
where $\mathcal T_{16}$ is the normalised array of reflected copies on the cube of side $2B$. This is the trace calculation of IV, Proposition 9.2, with the full linear combination retained until the final cube. Centre the loop in its cell to within one mesh. For $D$ a discrete circle Fourier coefficient, $|n|<m/2$ on $m$ angles, expand the other fifteen slots with total absolute coefficient cost one. Keep the sum in the chosen slot.

**Isolating one occurrence.** Use the axial and diagonal transfer rules of [IV, Appendix T](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3677). In coordinates $(x,y,z,v)$ retain axial strips of widths $P/2,P/2,P,2P$ about the chosen slot. Put its centre at distances
$$
                     (P/10,\ P/5,\ c,\ e)
$$
from the four lower cuts. All other cell centres on the initial cube have the same projection as the chosen one or are a distance $B$ away in each coordinate. Successive Hilbert–Schmidt bounds therefore separate off all the other slots. The occupied double has periods $P,P,2P,4P$ and the sixteen centres at independent signs of the displayed positions. At each step a slab containing a moving copy is doubled and the exponent is halved.

1. In $x+y$ the four projections $\pm P/10,\pm3P/10$ are distinct modulo $P$ and congruent modulo $a$. Split into five strips of width $a$ with occupied offset $c$. In each occupied double the two $x$ positions differ by $c$, with both signs of $z,v$ retained. The new period lattice has generators $(a,a,0,0)$ and the three pure tangential periods $2P,2P,4P$ in $y,z,v$. Indeed the first diagonal reflection retains $(P,-P,0,0)$, which yields the pure $y$ period by subtraction.
2. In $x+z$ the period is $a$. The four projections are consecutive multiples of $c$ up to translation. Use five strips of width $c$ with offset $e$. Now the two $x$ positions differ by $e$ and both signs of $v$ remain. The generators are $(c,0,c,0)$ and the pure tangential periods $2P,4P,4P$. In fact the old lattice tangent to $x+z$ contains $(-2P,0,2P,0)$ by cancelling the $y$ component with its period. Adding a multiple of the new generator gives the pure $z$ period $4P$.
3. In $x+v$ the period is $c$ and the four projections are consecutive multiples of $e$ up to translation. Use five strips of width $e$ with offset $4q$. The new generator is $(e,0,0,e)$. The old tangent lattice contains $(-4P,0,0,4P)$ after cancelling the $z$ component. The pure transverse periods are now $2P,4P,8P$. The two centres differ in $x$ by $4q$.

In each description the displayed generators exhaust the lattice by solving the single tangency equation in the preceding basis. The axial $x$ period is now $e=20q$. Cut into ten strips of width $2q$ with occupied centres at midpoints. The last occupied kernel contains one Fourier sum at half-width $q$ on the rectangular section $(2P,4P,8P)$. This is the purpose of doubling the last two initial periods. All the diagonal widths are even in lattice steps. A common mesh rounding of the initial centre can be absorbed into the strict margins.

All unused real factors cost fixed constants. For the occupied complements this follows by doubling and the real auxiliary-quotient estimate of IV, Appendix T. In that estimate take grid $L^{k-2}$, and enlarge $k$ so the loop fits inside its allowed neighbourhood. All period entries and nominal distances in these cuts have the required divisibility. One can first translate the initial cell system to place the selected centre at zero. Empty closing shifts cost one. Each last reflection changes the axis by a signed permutation and may conjugate the Fourier weight. Apply (6), summing aliases $n+m\mathbb Z$ with $|n|<m/2$. The weighted count of occurrences descended from the one retained slot is one, so the bound before the sixteenth root is $C e^{-c'\sqrt{|n|}}$. Taking the root only changes the constants. Letting $m$ grow in (7) gives the bound in $\mathcal N_{B/2,S}$ uniformly in $S$. Continuity and the passage from discrete coefficients hold at each fixed section by (6) and heat truncation.

**Narrow intervals.** Insert a rescaled compact Gevrey cutoff $\chi_h$ on the rotation circle, one near zero on a window of size $c_0h/(4(1+r))$, supported in the window for (5) at half-width $h/2$. It can be chosen with Fourier coefficients bounded by $C e^{-c\sqrt{h|n|}}$ using derivatives bounded by $C^{j+1}(j!)^2 h^{-j}$. Convolution gives this decay at $B/2$ by (7). At $h/2$ use (5). The two coefficients are related by heat factors because the cutoff is the same at both widths. Interpolate to $h$ with weight $h/(B-h)$ on the large width. The reciprocal Schatten exponent and the exponent of $z_\Sigma(S)$ are affine in the width. Thus
$$
 \mathcal N_{h,S}(\widehat{\chi_h K_h}(n))
       \le C\exp\{C P(h)-c_B h^{3/2}\sqrt{|n|}\}.
$$
For any fixed $j$ summation with $|n|^j$ loses a polynomial in $1/h$. In particular throughout the smaller window
$$
 \log(1+\mathcal N_{h,S}(\partial_\theta^j K_h(\theta)))
                       \le C_j(1+P(h)).                               \tag{8}
$$
At any fixed rectangular section (6), (5) and operator-norm interpolation give the corresponding operator bound. All orders have the same spatial and time margins.

## 6. A common strip representative on unequal sections

Fix $O\subset O_R$ with $R\ge1$. Use a strip $I=(-w/2,w/2)$ with $w=4L^a$ sufficiently large compared with $1+R$. Two spatial sections $\Sigma_i=(X_i,Y,Z)$ have the same transverse sides and possibly different normal sides, all at least $8w$. The sections eventually used are ordinary boxes with sides $2L^b$. Write $H_i,T_i$ for the section Hamiltonians and heat operators.

For a spatial loop and any time-space rotation, differentiate the tilted kernel $k$ times at zero and remove the end heats on each finite pair of levels. Denote this form by $C_i^{(k)}$. The definition is consistent by heat composition at strictly positive margins. The adjoint uses the conjugate loop and the sign $(-1)^k$ from time reflection. Smear in real time against Gevrey tests as in §1 to obtain $\Psi_{i,k}(f)$. For unit energy bands $P_j,P_l$,
$$
 \|P_j C_i^{(k)}P_l\|\le C_k e^{C_k(1+j+l)^\alpha},\qquad
 \|P_j\Psi_{i,k}(f)P_l\|
   \le C_{k,f}e^{C_k(1+j+l)^\alpha-c_f|j-l|^\sigma}.               \tag{9}
$$
Indeed in (8) take $h$ comparable to $(2+j+l)^{-1/4}$ and then integrate by parts after removing the central phase. Constants here may depend on the fixed section. The fields and formal adjoints act on the common domain $\mathcal E_\alpha$ of that section. Take closures from that domain.

**Strip assertion.** Generate the simultaneous algebra on $\mathcal K_{\Sigma_1}\oplus\mathcal K_{\Sigma_2}$ by the four graph entries of the same fields, all $k\ge0$, including order zero, with loops inside the spatial ball of radius $2R$ and tests in $(-4R,4R)$. Every contraction has a common microscopic representative on $I\times\mathbb T_Y\times\mathbb T_Z$ in the row ultraproduct, reducing to the given operator on the two finite-energy spaces.

We give the proof since equality of individual strip compressions on one section would not suffice to change periods.

### Through the time cut

Keep tangential wall links $b$ as parameters. The two bare row spaces are $\int^\oplus(\mathcal I\otimes\mathcal E_i)\,db$ with the same interior factor. An exterior contraction $B_K$ from row 2 to row 1 acts by $1\otimes B_K(b)$. Let $B$ denote its finite-energy compression. Equal sections and reverse blocks are included.

At time zero put $B_K$, with a return from row 1 to row 2 far around the circle. In the return use $B_K^*$ and a single adjoint letter translated strictly outside the strip, in either order with positive gaps. Small fixed real Euclidean tilts are allowed. Use multiples of a large $L_0$ divisible by $2w$ for all the return gaps. Denote this compressed return including its end heats by $D$. Reserve additional lengths $mL_0,nL_0$ on either side of the central insertion, $m,n\ge1$. At small fixed central angle $\theta$ and on $R<\pm y<2R$ the bare limit of the ordered traces is
$$
 \begin{aligned}
    &\operatorname{Tr}\big(T_1(mL_0)F_\pm(y,\theta)T_2(nL_0)D\big),\\
    &F_+(y,\theta)=B e^{-yH_2}C_2(\theta)e^{yH_2},\qquad
      F_-(y,\theta)=e^{-yH_1}C_1(\theta)e^{yH_1} B .
 \end{aligned}                                                       \tag{10}
$$
The tilted forms are read only between adequate heat factors. Moving the central insertion changes their lengths. Truncation at the spare heat gaps identifies the displayed traces. Positive Euclidean time runs into row 2.

Cut the whole time circle of length $T$ on the two walls. The interior has constant width even through the two changes of section. The exterior gives one vector independent of the central displacement $y$. To justify the cuts for arbitrary exterior contractions, approximate on the bare fibres by rectangular finite-rank contractions with bounded basis functions and simple measurable matrix coefficients. Compression on finite bases followed by a finite net in the matrix unit ball gives strong convergence with adjoints. The doubled exterior maps at each section change are $B_K(b)\otimes\overline{B_K(b)}$ or the reverse. Their norms are at most one. Squared differences of the wall kernels are doubled traces, which converge by truncating the positive gaps and using strong convergence of the approximants. This approximation is at fixed cutoff.

The exterior norm costs at most $C e^{C T}$ after bulk subtraction. Indeed double the two exterior widths to $2(X_i-w)$. Put positive time margins around the two reflected copies of the outside letter and bound that kernel by doubling into a fixed large time interval. The other factors are contractions in top units with one positive gap left for trace class. Conversion between bulk and row top units costs $e^{CT}$ at fixed sections. The constants can depend on both transverse periods.

For the inside use the Gram function of its moving wall vector, on periods $2w,T,Y,Z$. The two reflected centres are opposite in the $x$ and $x+t$ projections modulo $2w$, up to the $O(R)$ displacement from the centre. Vary one by $u e_x+v(e_x+e_t)$ on a small fixed fraction of $w$. In the two respective layer times the half-period separation leaves fixed empty margins around it. A shift changes two real transfer powers by opposite amounts. Interpolate them, using the positive two-layer step in the diagonal direction. Imaginary powers have norm one on positive spectrum. Log convexity of the squared Hilbert–Schmidt norm in a spectral basis bounds each strip by its real endpoint norms. These are the [axial and diagonal slab rules of IV](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3677).

For the diagonal half of width $w$ the doubled periods in the plane are $(w,w),(T,-T)$. Axial $x$ transfer gives lengths $w,2T$ with a unitary closing shift. Cut at two opposite $x$ planes avoiding the two small projections with a uniform margin, then use Hilbert–Schmidt Cauchy–Schwarz to drop the closing shift. The remaining doubled rectangles with a bounded number of separated packets cost at most $C e^{CT}$. For this dependence on $T$ isolate the occupied time intervals of fixed large width, leaving the empty factors to the pressure bound. Concretely choose fixed compatible widths much larger than the packet diameters and small compared with $w$. Offset the time grid to avoid the finitely many occupied projections, placing any residual interval in a long empty gap. Double each occupied slab and bound on the fixed rectangles. The sum of empty lengths is $O(T)$. The same argument works on the axial doubles. This keeps the constants uniform for small real tilts of the central packet.

Separate interpolation on the dense grid and the Chebyshev argument of §4 give joint analyticity on smaller discs. Set $u=-v$ to move in time alone. Mixed differences of the Gram kernel give norm derivatives of the interior vector bounded by $C e^{CT}\sqrt{(2j)!}(c w)^{-j}$. Indeed the pairings of two difference quotients of order $j$ tend to the same mixed derivative as both steps decrease. The vector Taylor series then reproduces the grid vectors by expanding the squared remainder. Pair with the fixed exterior vector. For $w/R$ sufficiently large the result is one continuation of (10) on $|y|\le16R$ with bound
$$
                         C \exp(C_*(m+n)).                           \tag{11}
$$
All orders below use this same $w$. The fixed-packet constants may depend on shape and on the return. The geometric margins depend only on $R$ and the outer box.

### Differentiation and spectral selection

Take the $k$th divided angular difference at zero with step $\eta$. The crude bound (11) acquires $2^k|\eta|^{-k}$. For $|\operatorname{Re}y|>C k(1+r)|\eta|$ use the appropriate ordered branch and the integral formula for a divided difference, reserving a small multiple of $\min(1,|\operatorname{Re}y|)$ of heat around the insertion. By (8) its logarithmic bound is
$$
 C_*(m+n)+ C_k\big(1+P(\min(1,|\operatorname{Re}y|))\big).
$$
In the omitted band off the line the crude bound gives the same estimate by $|\eta|^{-1}\le C k(1+r)/|\operatorname{Re}y|$ for $k>0$. Each difference is already holomorphic across the line. Apply (2) after removing the exponential in $m+n$, using $P(h)\le C h^{-4}$. The resulting bound on $|y|\le 10R$ is uniform in $\eta$. Convergence on the ordering intervals and normal families now give the joined expression for $C_i^{(k)}$. This is the first use of (2).

Choose levels $\lambda,\mu$ with projections $P,Q'$ on sections 1 and 2. For $N>\lambda+\mu$ take a polynomial equal to one at $e^{-L_0\lambda}$ and zero at every other distinct level value through $N$ in section 1, and the analogous polynomial for section 2. Use the coefficients with $m=j+a,n=j+b$ for polynomial indices $a,b$ and multiply by $e^{jL_0(\lambda+\mu)}$. On the disc the result costs $C_N e^{b_* j}$ with $b_*$ independent of $N$. On both real ordering intervals it differs from $\operatorname{Tr}(P F_\pm^{(k)}(y) Q'D)$ by at most $C_N e^{-b_N j}$, with $b_N=L_0(N-\lambda-\mu)/2$ for large $j$. Each error has one energy above $N$ and fixed heat lengths suffice to sum (9). In a disc slit along a compact nondegenerate subinterval of $(R,2R)$ the slit has harmonic measure bounded below by $\omega>0$ throughout $|y|\le8R$ off the slit. Choose $N$ with $\omega b_N>(1-\omega)b_*$. The two-constants bound on successive differences gives uniform geometric convergence on that smaller disc. This selects the two levels while preserving the joining.

### From a return to an operator identity

At $y=-it$ smear with $f$ supported in $(-4R,4R)$. With one external energy fixed on each side, the Abel factors can be removed by (9) and the Gevrey decay. The joined traces give
$$
  \operatorname{Tr}(Z D)=0,\qquad
    Z=P\big(B\Psi_{2,k}(f)-\Psi_{1,k}(f)B\big)Q'.                    \tag{12}
$$
Read the second term by its formal adjoint on $P$. Variation of the middle return gap over positive integer multiples of $L_0$ isolates each intermediate energy by uniqueness of a convergent exponential series. The end gaps give nonzero scalars on the fixed external levels. Thus the closed span of $Q'DP$ contains
$$
 Q' C_2(\theta,x)^* P_\nu^{(2)}B^*P,\qquad
 Q' B^*P_\nu^{(1)} C_1(\theta,x)^*P ,
$$
where $x$ is an allowed exterior translation. For any fixed small real $\theta$ the matrix of a translate between two levels is continuous by the doubled disjoint kernel convergence with spare heat. Its translates on the dense grid act by unitaries on the finite-dimensional span of the matrices, with Hilbert–Schmidt norm. Continuity on a spanning family extends this action to the circle. Thus it is a finite trigonometric sum. An annihilating functional vanishing on the exterior arc vanishes at zero. This argument needs continuity only on the translated span. Take differences in $\theta$ there and use (8) on the fixed levels. Summing the adjoint time-smearing coefficients in unit bands is norm convergent by (9). This puts $Z^*$ in the closed span. Equation (12) implies $Z=0$.

By band truncation the weak identities hold on the two $\mathcal E_\alpha$ spaces, for adjoints and small time translates as well. Average $e^{itH_1}Be^{-itH_2}$ against a compact Gevrey approximate identity in the spare interval. The averages and their adjoints preserve the domains by the band argument with bounded input operator and test decay exponent above $\alpha$. The weak identities then give intertwining on the cores. Close the graphs and take strong limits to obtain intertwining of the graph entries.

Finally write $j$ for the finite-energy embeddings and $\mathcal B$ for the strong closure of the exterior matrices. The common strip families generate $\mathcal B'$ by the standard-form ultraproduct commutant theorem used in [IV, §9.9](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1452). The interior and the sum of the two exterior fibres are separable infinite-dimensional Hilbert spaces over the same walls, giving standard form by an antiunitary identification. For a simultaneous contraction $A$ the map
$$
            \sum_i B_i j v_i\longmapsto\sum_i B_i j A v_i
                       \qquad(B_i\in\mathcal B)
$$
is contractive since $[j^*B_i^*B_l j]$ commutes with the diagonal actions of $A,A^*$. Extend by zero on the reducing complement. The resulting lift belongs to $\mathcal B'$ and implements both actions on the embedded subspace. Approximate strongly with adjoints by common strip contractions on increasing finite lists. Taking successive finite intersections of the corresponding ultrafilter sets and diagonalising on a countable total family produces a single representing family. This proves the strip assertion.

## 7. Three changes of spatial period

Fix $\ell=L^b\ge 16w$ and take $S=2L^s$ large. Generate the algebra of the simultaneous fields of §6 on
$$
 (S,S,S),\qquad (2\ell,S,S),\qquad
 (2\ell,2\ell,S),\qquad (2\ell,2\ell,2\ell).
$$
Let $\mathcal M_S$ denote the image on the first section. The kernel of this normal quotient is a central summand. Hence each contraction in $\mathcal M_S$ lifts to a simultaneous contraction $A=(A_1,A_2,A_3,A_4)$. The three consecutive pairs admit common strip lifts in the three respective directions. Write $H_S,T_S,z_S$ for the first Hamiltonian, its heat and the relative trace at $S$. Choose $d=L^{-j}$ with $\beta/L<d\le\beta$ and put
$$
 \xi_S=z_S^{-1/2}T_S(S/2),\qquad
 Y_S(A_1)=z_S^{-1/2}T_S(d/2)A_1T_S((S-d)/2).
$$
Every cell count along $d,\ell,\ell,\ell$ is even. The insertion planes in time are separated by precisely $d$ at each sufficiently fine cutoff. The half powers used in the time trace are defined spectrally.

The squared Hilbert–Schmidt norm of $Y_S$ is the normalised periodic trace with two adjacent time slots occupied. Fill the $m=(S/d)(S/\ell)^3$ cells by trace Hölder, first in time, then in the three spatial directions. With $I$ the bulk-subtracted integral of the pair and $I_{\rm full}$ the alternating full array we obtain
$$
                   I/Z(S,S,S,S)\le
                    (I_{\rm full}/Z(S,S,S,S))^{2/m}.
$$
In each direction $|\operatorname{Tr}\prod_{i=1}^r G_i|\le\prod_i(\operatorname{Tr}|G_i|^r)^{1/r}$. Occupied layers repeat by reflection, while empty layers give the empty integral. For an odd cell width in sites one can choose alternating offsets at the two reflected placements. The changes are at most one mesh step. To avoid requiring continuity of a bare lift under shifts, **fix the reflected spatial placements by exact reflections in walls at integer sites**, with one fixed integer approximation to the centre offset within a cell. The two alternating offsets are then prescribed on all sections at that cutoff. Spatial cell widths $\ell$ are integral in sites. In time use the exact equal separation $d$ between consecutive insertion planes, factoring $T_S(d)$ as two half powers directly in the transfer trace. Only the full gaps occur in the subsequent spatial cuts.

Shorten each full repetition count to two by $\operatorname{Tr}|G|^r\le(\operatorname{Tr}|G|^2)^{r/2}$. In time this leaves two rows. Each spatial shortening uses the common microscopic strip on that pair of sections. At the intermediate sections change to the strip for the next direction. The scalar at each switch is the trace on the **whole** finite-energy section with positive time gaps. It is unchanged by the switch by §3. Different spatial cells on a time row commute on that space by choosing disjoint strips in a separating coordinate. Within a layer multiply the strip lifts in a fixed order. They implement the product on the reducing subspace. The number of entries is fixed before the bare limit. These observations apply also when filling the array.

Writing $\mathcal T$ for the normalised sixteen-slot tensor at periods $(2d,2\ell,2\ell,2\ell)$ gives
$$
 \begin{aligned}
 \|Y_S(A_1)\|_2^2
 &\le \exp\{2d\ell^3[\pi(2d,2\ell,2\ell,2\ell)-\pi(S,S,S,S)]\}\\
 &\hspace{12mm}\cdot
       |\mathcal T(A_4,A_4^{(2)},\ldots,A_4^{(16)})|^{1/8}.
 \end{aligned}                                                       \tag{13}
$$
Indeed $I_{\rm full}$ is bounded by the small array integral to power $m/16$. The exponent in (13) costs at most $C_\ell(1+d^{-3}\Lambda(d))$ by (4).

### Controlling one of sixteen variables

Let the entries vary independently on the last section, with conjugate spaces for reflected slots as necessary. For each partition into two layers project onto the first $k$ transfer modes at both walls, with margins $\delta\ge d/10$ in time or $\delta\ge\ell/10$ in space. Across each partition the retained rank is at most $k^2$. In space, double each stripped layer. Its two time rows carry products of contractions on disjoint strips with two positive gaps of length $d$. Hilbert–Schmidt Cauchy–Schwarz bounds the trace by the empty one. Dividing steps in the cut direction by their top eigenvalue thus bounds the squared kernel norm by the relative trace at twice the retained width. In the time cut use the contraction bound directly. The normalised denominator in that direction is at least one.

Take $s=c_M d$ for every direction with $c_M$ small enough that $\delta/s\ge M$ after rounding. The discarded operator norm is at most
$$
 \min\{1,(z_{\rm cut}(s)/(k+1))^{\delta/s}\}
               \le z_{\rm cut}(s)^M(k+1)^{-M}.
$$
In time the transverse volume is $(2\ell)^3$, in space it is $2d(2\ell)^2$. All transverse lengths are at least $s$. Equation (4) gives log costs $C_{M,\ell}d^{-3}\Lambda(d)$ and $C_{M,\ell}d^{-2}\Lambda(d)$ respectively. It also bounds the longer retained-width traces by monotonicity. Telescoping at the two walls gives error
$$
        C_{M,\ell}\exp(C_{M,\ell}\beta^{-3}\Lambda(\beta)) k^{-M}
$$
on the entire product of balls. One may work first on finite subsets with a chosen lift per entry and pass by compactness of bounded scalar tables. Rank is preserved by vanishing minors. Linearity is needed only for the original tensor.

For a rank-$b$ approximation to a table of error $\epsilon$, choose at most $b$ columns with determinant in a basis of the column span at least half the supremum. Each further column is a combination with coefficients at most two in modulus. Thus in each row the supremum of the original table is at most $2b$ times the maximum at these chosen columns plus $(1+2b)\epsilon$. At rank zero use only the error. Apply this to the eight opposite slots, then to the opposite four of the remaining slots, then to two and then one. With $b=k^2$ there are at most $k^8$ actual first-slot functionals to set to zero, pulled back by the fourth component of the simultaneous algebra. On their common kernel (13) gives every inverse power of $k$ after increasing $M$ to absorb polynomial losses and the sixteenth root in norm.

Lift an Auerbach basis of the quotient with norms at most two. After subtracting the resulting linear lift the cost on the unit ball is at most $1+2k^8$. Its lifted images span the approximating space. Taking $k=\lfloor j^{1/8}\rfloor$ gives for every $N>0$ spaces of dimension at most $j$ with
$$
 \sup_{\|A_1\|\le1,\ A_1\in\mathcal M_S}
       \operatorname{dist}(Y_S(A_1),W_{S,j})
        \le C_{O,N}\exp(C_{O,N}\beta^{-3}\Lambda(\beta))j^{-N}.
                                                                    \tag{14}
$$

## 8. The physical graph vectors

Write $\mathcal L_S$ for the operator $X\mapsto H_S X-XH_S$ on the Hilbert–Schmidt space, and $D_{\beta,S}=\exp(-\beta\max(0,\mathcal L_S))$. Work first on the full reflection space. Embed it by the periodic upper lists in the volume ultraproduct of the Hilbert–Schmidt spaces. A fixed upper list has a positive end margin at both ends of the half integral. Truncate in energy at each end at fixed period to identify its matrix in the bare limit. For the volume estimate enclose the list in an interval of length $b=L^j$ with spare margins. The normalised Schatten bound for that whole list is uniform by the interval argument of IV, Proposition 9.2. The inner products with factor $z_S^{-1/2}$ on each vector are the reflected periodic expectations. Their limit gives the isometry $J$ and $J\Omega=(\xi_S)_\omega$.

Translating a fixed upper list by a small signed Euclidean time $s$ multiplies its matrix entries by $e^{-s(E_i-E_j)}$. The two translated squared norms give a uniform exponential moment for the spectral measures of $\mathcal L_S$ in the list near zero. Their Laplace transforms converge near zero to the physical ones, so the measures converge to the energy measure supported on $[0,\infty)$. Thus changing to the clipped multiplier on these vectors costs a vanishing norm at small positive times. Iterate using the increasing front margin, then use continuity at positive times and density. We obtain
$$
                     (D_{\beta,S})_\omega J=J e^{-\beta H}.          \tag{15}
$$

For a fixed rotation direction and order $k$ the physical derivative form is the derivative at zero of the tilted insertion between heat factors. The complex boost formula of [IV, §9.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1391) identifies angle with imaginary rapidity. On a rapidity disc of radius $c h$ about zero, a real boost of the two arguments preserves a fixed fraction of the heat margins by the spectrum condition. The interval-power proof using (5) bounds the logarithm of the form norm by $C(1+P(h))$ there. Indeed use a smaller compatible interval about the tilted loop with room on both sides, bound the alternating column as in (5), and apply the repeated-power argument of IV, Proposition 9.2, to fixed outer lists. Cauchy at zero gives just an additional $k!(c h)^{-k}$ outside the exponential. Hence the physical derivatives also satisfy (9).

### No loss in the two-letter limit

For upper lists $v,w$ with periodic vectors $v_S,w_S$ take one or two differentiated letters with fixed orders. Denote the action on the left by $C_{i,S}$, allowing the formal adjoints, and put
$$
 G_S(z)=
 (w_S,e^{-z_0\mathcal L_S}C_{1,S}e^{-z_1\mathcal L_S}
                 \cdots C_{r,S}e^{-z_r\mathcal L_S}v_S),
                      \qquad r=1,2 .
$$
Use the ordered kernel product. The two end gaps can have real parts greater than $-\epsilon_0$ for small fixed $\epsilon_0$ by the upper list margins. For two letters take $\delta=\operatorname{Re}z_1>0$. Work on compact ranges of the other variables with $S$ sufficiently large.

In the trace the far gap is shortened by the sum of the real displacements because of the right action in $\mathcal L_S$. The real lengths still add to $S$. Reserve positive heats of width a small constant for one letter, and of width comparable to $\min(1,\delta)$ on each side for two. Equation (8), the fixed-list estimate and trace Hölder with exponents reciprocal to the fractions of $S$ give
$$
 |G_S(z)|\le C\quad(r=1),\qquad
 |G_S(z)|\le C\exp(CP(\min(1,\delta)))\quad(r=2).                    \tag{16}
$$
The factors of $z_S$ cancel. At fixed section all identities follow by truncation with spare margins. For real positive gaps before differentiating, convergence is the given convergence of separated placed lists. Use angular differences at small fixed steps. The integral remainder formula with (8) at the next orders on the same positive gaps gives a uniform error tending to zero. Hence the differentiated expressions converge as well. Normal families and uniqueness from open real boxes give convergence on compact subsets of the gap domains.

For $u_S=\Psi_{S,k}(f)v_S$ this gives the correct weak pairings against the embedded lists by the one-letter limit. For the norm take $w_S=v_S$ and the first letter the adjoint of the second. The required boundary expression is
$$
       \int\overline{f(s)} f(t) G_S(-is,i(s-t),it)\,ds\,dt .          \tag{17}
$$
Continue $s$ to $s-iy$. The first end gap loses $y$ and the middle gap gains $y$. Replace $\overline f$ by its lower half-plane extension of §2. At fixed positive $y<\epsilon_0$ the integral converges by the preceding argument. The error in taking the boundary is bounded uniformly by (3) using (16), since $\sigma/(1-\sigma)>3$. At fixed section the boundary is $\|u_S\|^2$ by (9). More explicitly first truncate the two outside energies, whose tails are absorbed by their fixed exponential margins. For the intermediate energy the transform of the extended test has uniform decay $e^{-c|\omega|^\sigma}$, which dominates (9) on both letters after reserving a fraction of the outer heats. The opposite-face energy is also damped by the long gap. These bounds permit removal of all three truncations at fixed $S$. The physical boundary is the squared norm of the physical vector by the same argument. This proves
$$
                 (\Psi_{S,k}(f)v_S)_\omega=J\Psi_k(f)v ,
$$
since projection and norm agree. The argument includes formal adjoints. It avoids applying a fixed number of real derivatives to the exponential singularity in (16).

### The compressed commutant

Let $\mathcal N$ be the strong closure of bounded families from $\mathcal M_S$ acting on the left. The graph entries on the Hilbert–Schmidt space are the left graph entries tensored with identity on the second factor. Upper lists with positive margins are dense in the topology of $\mathcal E_\alpha$ by approximation before applying a small heat, then letting that heat time decrease. Thus the limiting graph contains $(Jv,J\Psi_k(f)v)$ and is orthogonal to $(-J\Psi_k(f)^\dagger v,Jv)$ for all $v$ in that domain. For $B\in\mathcal N'$ and $b=J^*BJ$ this gives
$$
           (\Psi_k(f)^\dagger v,bw)=(v,b\Psi_k(f)w) .              \tag{18}
$$
This remains valid for $b^*$ and for every order with the same support margins. So far the identities concern angular derivatives at the rest position.

## 9. Recovering independent boosts

Fix two vectors $v,w$ of large heat margin, a spatial centre $d$ inside the allowed box and a loop of rest radius $r$. Use the boost direction of the desired field, $V$ for translations and $A(\lambda)$ for the rotated form of IV, §9.8. Form the two branches
$$
 \begin{aligned}
 F_+(z,\lambda)&=A(\lambda)(V(-\bar z,-d)b^*v,V(-z,-d)w),\\
 F_-(z,\lambda)&=A(\lambda)(V(-\bar z,-d)v,V(-z,-d)bw).
 \end{aligned}
$$
They are jointly holomorphic for $r e^{|\operatorname{Re}\lambda|}|\operatorname{Im}\lambda|<\pm\operatorname{Im}z$ within the outer heat margins. The Taylor coefficient $a_k^\pm(z)$ in $\lambda$ is the corresponding Euclidean angular derivative with factor $i^{-k}/k!$. At $0<|\operatorname{Im}z|=h< h_0$, Cauchy on a disc of radius $c h$ and the physical estimate preceding (16) give
$$
                  |a_k^\pm(z)|\le C e^{C P(h)}(c h)^{-k}.          \tag{19}
$$
For larger heights inside any fixed smaller outer margins use a fixed positive radius. All constants are uniform in $d$ in the specified compact range.

**Joining and summing.** Convolve each branch in $\operatorname{Re}z$ with the same nonnegative compact Gevrey approximate identity, supported in $(-\epsilon,\epsilon)$ with decay exponent above $\alpha$. For each fixed $k,\epsilon$ the convolutions are continuous to their edges inside $(-4R+\epsilon,4R-\epsilon)$. Indeed the smearing damps the free energy difference in (9), and the other vector has spare heat. The two boundary values agree there by (18) for translates of that test. Glue by Morera. The convolution preserves (19) off the real axis, independently of $\epsilon$. On discs crossing a compact subinterval of $(-4R,4R)$ apply (2) to
$$
                \frac{1}{k+1}\log^+|a_k^\pm*\chi_\epsilon|.
$$
Its majorant is at most $C(1+h^{-4})$, independent of both $k$ and $\epsilon$. This gives bounds $e^{C'(k+1)}$ on smaller crossing discs. Normal families remove $\epsilon$ since the branch limits are fixed off the axis. Now the joined Taylor series has a common positive radius. It agrees with the original branches on their overlaps by uniqueness. This is the second use of (2). In particular the constants $C_k$ of the finite-section derivatives have disappeared before the series is summed.

Apply the analytic discs of [IV, §9.8](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1423) to propagate the joining to real rapidity $\eta$. For a step of size $b'$ from real rapidity $s$ use
$$
       z=t+a\frac{(1-k)\xi}{1-k\xi^2},\qquad
       \lambda=s+b'\frac{1-\xi^2}{1-k\xi^2},\qquad 0<k<1 .
$$
On the boundary the ratio of the two imaginary displacements is at most $2|b'|/(a(1+k))$, with endpoints in the joined domain. Choosing $k$ close to one and subdividing gives total time loss arbitrarily close from above to $r(e^{|\eta|}-1)$. The Cauchy integral on the boundary agrees with both branches at displaced centres by continuation in $b'$, as in IV. Uniformity in the compact spatial centres follows from (19) and the same fixed discs.

For each field assigned in $O_R$ by IV, project the opposite tips of its moving doubled cone on the two null coordinates of its boost. Then $2r e^{|\eta|}\le R$ and the moving centre lies in $|t|+|\mathbf x|<R$. The joining therefore covers each required centre with spare time. Integrate along the moving centre with the original Gevrey smearing. At offsets $\pm i\delta$ the two expressions are
$$
 (T(\delta)b^*v,\Phi e^{\delta H}w),\qquad
       (\Phi^\dagger e^{\delta H}v,T(\delta)bw).
$$
This follows from (9) in the rest frame and the loss of heat margin by at most $e^{|\eta|}$ under that boost. Passage to zero gives weak commutation. Use the same argument for adjoints and small time shifts, then [IV's graph argument](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1331) by Gevrey convolution of $b$. We conclude
$$
                        J^*\mathcal N'J\subset M(O)' .
$$
The same $B$ was tested on each generator with its own boost, so this includes arbitrary products.

The reducing-span construction of §6 with $\mathcal N'$ lifts every local contraction to a contraction in $\mathcal N$. In the first-section energy basis, $D_{\beta,S}(A_1\xi_S)$ is obtained from $Y_S(A_1)$ by the multiplier
$$
            e^{-\beta\max(0,E_i-E_j)+d(E_i-E_j)/2}
$$
of modulus at most one. Apply it to (14). The ultraproduct of the approximating spaces has dimension at most $j$, by taking coordinates in orthonormal bases. Strong approximation on the vacuum, (15) and projection by $J^*$ give
$$
 \sup_{\|A\|\le1,\ A\in M(O)}
 \operatorname{dist}(e^{-\beta H}A\Omega,W_j)
    \le C_{O,N}\exp(C_{O,N}\beta^{-3}\Lambda(\beta))j^{-N},
                      \qquad \dim W_j\le j .                         \tag{20}
$$
Restriction to the globally cyclic sector preserves this bound by reduction of the heat and the normal quotient on the algebra. Telescope the projections onto these spaces at dimensions $2^m$. Each difference has rank at most $3\cdot2^m$ and norm at most $C_{O,N}\exp(C_{O,N}\beta^{-3}\Lambda(\beta))2^{-mN}$. Expansion in an orthonormal basis of its range and $N>\max(1,1/p)$ give (1). Larger times follow by heat contraction.

## 10. Ergodic components and the scope of the conclusion

The disintegration in IV is of Euclidean functionals. We justify the passage to graph algebras. The map $J_0[F]=([F]_\xi)_\xi$ into the direct integral of the component reflection spaces is isometric by IV, Theorem 1.2(iv), using countably many dense lists for measurability. It intertwines heat, spatial translations and interval insertions with positive margins by adjoining the same list. For the interval bounds one can test on the zero-energy subspace of the periodic representation. More explicitly the component values on a fixed finite list are the characters of its zero-energy compression as in IV, §10. Thus for alternating powers between the two outside lists the same operator norm bound on the periodic space gives the component bound by positivity of the characters.

For a fixed upper list $F$ let $A_F$ be its insertion in an interval starting at zero and ending beyond its support. Let $P_0$ project on periodic zero energy. The component squared norm is the character value of $P_0 A_F^*A_F P_0$, with the time ordering chosen to place $F$ on the positive side. For a middle interval operator $A$ of norm $C$, the inequality
$$
        P_0 A_F^* A^* A A_F P_0\ \le\ C^2 P_0 A_F^* A_F P_0
$$
passes to characters, since both sides are compressions of separated lists in the abelian algebra of IV, §10. Finite linear combinations are allowed. This gives uniform interval bounds including the spatial width estimate. The angular and spatial motions on lists are measurable in the components by the common test continuation. For boosts, the local flow on smooth integrals of lists on a strict rotation arc is the same on each side. Test on compact boost-spectrum vectors in the direct integral and use uniqueness on that arc to intertwine the real boosts. In detail the norms at two slightly extended imaginary endpoints are integrable in square by the Gram identity. Spectral interpolation gives the direct-integral holomorphic vector on the interior strip. It agrees on the imaginary arc with the image of the rotated list and hence on the real line with the image of its boosted orbit.

Consequently $J_0$ intertwines the energy blocks and, by the summable Gevrey estimates, all smeared fields and formal adjoints on the common domains. Its range projection preserves that domain by the heat intertwining. The two field identities give reduction on the domain and hence on closing the graph. The closed decomposable graph is obtained by taking integer energy truncations of countably many total list sections and then bounded measurable combinations. These spans are fibre cores by (9), and testing graph orthogonality against the combinations gives the direct-integral core. This proves intertwining of the graph entries and their vacuum products.

Choose a countable cofinal set of cones. Use countably many dense placements, boosts and time tests with spare margins, adjoining small rational translates. For the tests use compact supports, rational decay exponents between $\alpha$ and the given exponent and integer derivative constants. A bounded set at fixed constants is separable in the weaker Gevrey norm by smooth compactness and the factorial surplus. For placements one has weak continuity on heat vectors and the common band estimate. Thus the commutant identities on the common domain pass to all generators, by the time smoothing argument of §9. Rational star polynomials in the countable graph entries clipped by $P\mapsto P\max(1,|P|)^{-1}$ give a common countable family strongly dense in every relevant unit ball by Kaplansky density.

Set $\beta_n=2^{-n}$ and $D_n=\beta_n^{-3}\Lambda(\beta_n)$. At stage $m$ of the telescope for (20) write the sum as $\sum_i\ell_{nmi}(\cdot)v_{nmi}$ with unit vectors. For each fixed $N>2$,
$$
 b_{nm}(\xi)=\sum_i\|\ell_{nmi}\|\,\|(J_0v_{nmi})_\xi\|,\qquad
 \|b_{nm}\|_{L^2}\le C e^{C D_n}2^{-m(N-1)} .
$$
Thus $\sum_{n,m}2^{-n} e^{-C'D_n}2^{m(N-2)}b_{nm}(\xi)$ is finite almost surely for $C'$ large. On the countable ball the fibre series represents the heat vectors by the preceding intertwining. The spans through stage $m$ therefore have dimension $O(2^m)$ and distance at most $C_\xi 2^n e^{C'D_n}2^{-m(N-2)}$ uniformly there. Pass this distance estimate to the full ball on the cyclic sector by strong density. The individual functionals need not descend. Use countably many cones and integer orders, enlarge the prescribed cone slightly and apply the remaining heat from a dyadic time between $\beta/2$ and $\beta$. Telescoping again gives (1) almost everywhere.

**Status.** This is a conditional working argument for the reconstruction with the fixed-period and marked inputs of §1. Its sensitive steps are the use of the same marked and shifted approximations in §4, the narrow tilted arrays in (5), and the changes of strip in (13). The proof supplies a mechanism for summing the boost coefficients despite the growth in Lemma 9.6. The conclusion for the ergodic decomposition is an almost-everywhere statement.
