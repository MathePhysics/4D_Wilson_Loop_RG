# Magnetic projections from periodic Wilson links

[Plan](FIXED_VOLUME_FLUX_PLAN.md) · [Energy comparison](FIXED_VOLUME_FLUX_ENERGIES.md) · [Vacuum test](FIXED_VOLUME_VACUUM.md)

Fix the [Paper's measure](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L84), a spatial and temporal period $R$, and any compact connected simple group $G$. Put $\Gamma=\ker(\widetilde G\to G)$ for its finite central covering kernel, written additively. The following construction uses only links of the given measure. It does not introduce twisted boundary conditions or reweight different bundles.

## 1. Lifting the plaquettes

Choose measurable lifts of the oriented links, with inverse lifts on the reverse links. On each positively oriented plaquette $p$ choose the nearest element $z_p$ of $\Gamma$ to its lifted product in a bi-invariant metric. Reverse the sign for opposite orientation. Use a metric induced by the invariant Riemannian metric. Equidistance between distinct centres has Haar measure zero, by the first variation of the two distance functions off their cut loci. All the finitely many choices are therefore unambiguous almost surely. Equivalently one can use a generic measurable conjugation-invariant fundamental region for the covering, with ties confined to a null set.

Changing lifts adds a coboundary to $z$. Gauge changes conjugate plaquette products after lifting the gauge at the vertices. Consequently $j=dz$ is gauge invariant and independent of the lift choices. In general $j$ need not vanish.

Choose a fixed small $\delta>0$. Mark a plaquette when $1-\operatorname{Re}\operatorname{tr}U_p\ge\delta$. By compactness and faithfulness of the realisation, on unmarked plaquettes the lifted product differs from its chosen centre by less than one seventh the minimum separation between distinct centres. The ordered boundary product of a cube, transported to one vertex with the usual lattice Bianchi paths, is one in $\widetilde G$. Central factors commute through the transports. Thus $j$ vanishes on every three-cell with all six faces unmarked. For trivial $\Gamma$ take all cochains zero.

## 2. Uniform sparsity at the microscopic scale

Write $n=R/h_K$ and $\beta=g_0(K)^{-2}$. Then $\log n=K\log L+O(1)$ and $\beta\ge c K$ at late cutoffs by [the bare-coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L94). Distances in this section are lattice distances.

There are fixed $c_1>0$ and $K_0$ such that for any specified set of $k$ distinct plaquettes,

$$
       \Pr\{\text{all }k\text{ marked}\}\le e^{-c_1\beta k}
       \qquad (K\ge K_0).
       \tag{M1}
$$

Here is the counting detail. Tile with cells of constant side $L$ in microscopic units. The count per direction is even. Classify the plaquettes by orientation, lower-corner residue modulo $L$ and, after shifting the grid so the plaquettes are strictly interior, parity of the four cell indices. A single class contains at least $k/(6L^4\,2^4)$ chosen faces in distinct cells with identical reflected placement. Apply the [mixed chessboard bound](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1532) with that indicator on those cells and one elsewhere. If $V=(n/L)^4$, the fully reflected event forces $V$ distinct marked plaquettes. Its unnormalised mass is at most $\exp(-\delta\beta V)$. The partition function is at least $\exp[-C n^4(1+\log\beta)]$ by restricting every link to a ball of radius $\beta^{-1/2}$ about identity. For large $\beta$ the normalised probability is at most $\exp(-\delta\beta V/2)$. Taking the appropriate chessboard root proves (M1).

Choose an integer $k_*$ large enough that $c_1\beta k_*-4\log n\to+\infty$. For **each fixed** radius $D$, a union bound over centres and subsets gives

$$
 \Pr\{\text{some box of radius }D\text{ contains }k_*
              \text{ or more marked faces}\}
     \le C_{D,k_*} n^4 e^{-c_1\beta k_*}=o(1).
 \tag{M2}
$$

Importantly $k_*$ is chosen before $D$. The estimate allows arbitrarily many marked plaquettes on the whole torus.

## 3. Repair and restriction to a face

Use cellular cochains and their dual chains with coefficients in $\Gamma$. A closed two-cochain supported in a union of mutually separated, contractible microscopic boxes represents zero in the full torus if its dual cycles can be separated within those boxes. In particular this holds when each connected component of its dual support, joining incident cells, lies in a box of bounded diameter. Each such dual cycle then bounds there, since a cubical box is contractible. We use this fact for both dimensions three and four.

For explicit size choices put $k=k_*+1$, $r_0=100k$, $r_1=100k r_0$ and take $D=10^4 k r_1$ in (M2). Use maximum distance and enlarge distances by two for incident cells. The only counting observation needed is the following. If each $D$-box contains at most $a$ marked centres, a graph on the centres with edge lengths at most $s$ has components of at most $a$ vertices whenever $(a+1)s<D$. Otherwise the first $a+1$ vertices of a connected exploration already violate that bound. The same argument applies to the union of three sparse sets with $a=3k$.

On the good event of (M2), in four dimensions $j$ is dual to a cycle of edges since $dj=0$. Group marked faces by distance at most ten. Each connected dual edge component belongs to one group and lies in a box of radius at most $20k$ about one of its marked faces. Fill each cycle by dual plaquettes inside such a box. This produces a two-cochain $c$ with

$$
                     dc=j,\qquad z-c\text{ closed}.
$$

The support of $c$ lies within $r_0$ of the marked faces. Any two such fillings give the same cohomology class. Indeed group the marked centres by steps of length $2r_0+10$. Each dual component of their closed difference then lies in a bounded box by the preceding observation. All boxes lift injectively for sufficiently large $K$.

On a single spatial face $S$ use **only the spatial links**. Seek a two-cochain $c_S$ solving

$$
         dc_S=d(z|_S),\qquad
         \operatorname{supp}c_S\subset
                 N_{r_1}(\text{marked spatial plaquettes of } S).
         \tag{M3}
$$

This is a finite linear problem over a finite abelian group. Use the first solution in a fixed enumeration. If there is no solution or the spatial sparseness test fails, assign a default zero label. Otherwise take the three periods of $z|_S-c_S$ as $m(S)\in\Gamma^3$. Differences of solutions are closed near the spatial marks and have zero periods by grouping at distance $2r_1+10$. The rule is gauge invariant and independent of link lifts.

To prove existence on all faces at once, restrict $c$ to $S$. In the three-dimensional dual grid this is a chain of edges. Its connected components have diameter less than $r_1/2$ by grouping the original four-dimensional marks at distance $2r_0+10$. Delete the components with zero boundary. They are null homologous and their deletion changes no period of the corrected cocycle. Every remaining component has a boundary point at a three-cell with $d(z|_S)\ne0$, within two units of a marked spatial plaquette. This gives (M3). It also proves that $m(S)$ is the restriction of the common four-dimensional class. Parallel spatial two-tori are homologous, so

$$
       \Pr_K\{m(S_t)=m(S_0)\text{ for every lattice }t\}
                     \longrightarrow1.
       \tag{M4}
$$

For a flat field this reduces to the commutators of lifted holonomies in [the expectations note](FIXED_VOLUME_VACUUM_EXPECTATIONS.md). At arbitrary fields this proof makes no assumption that flat configurations dominate.

**Choice of repair parameters.** Changing the nearest-centre rule away from a fixed neighbourhood of the centres, or decreasing the fixed threshold, does not change the limiting answer. Use the smaller threshold so that both rules agree on all unmarked plaquettes. Choose the sparseness count large enough for this threshold and a fixed checking radius large enough to separate components for both original repair radii. On the common good event the two corrected cocycles differ by a closed cochain supported near that union of marks. The bounded-box argument gives zero difference of periods. Here the rules being compared must both be equivariant under change of lift. This observation also removes dependence on the ordering of solutions of (M3).

One may obtain agreement in (M4) with error smaller than any inverse power of $n$ for a single choice of cutoff-dependent parameters. Take $k_*=\lceil\log n\rceil$ and the indicated polynomial $D=D(k)$ in Section 3. The union bound in (M2) then costs at most

$$
    \exp\{4\log n+O(k_*\log D)-c_1\beta k_*\}
                   \le e^{-c_2(\log n)^2}.
$$

Indeed a checking box contains at most $C D^4$ choices for each marked face. All required radii are $o(n)$. This rule yields the same limiting labels as a sufficiently large fixed count, by the same comparison on their common good event. The improved rate is a bound on changes of flux, not on mixing within a flux.

## 4. The limiting projections

Let $P_{m,K}$ multiply by the spatial label indicator. In the [normalised half-kernel notation](FIXED_VOLUME_GAP.md#2-reading-the-gap-from-the-two-faces), (M4) implies

$$
 \|[P_{m,K},B_K]\|_{\rm HS}^2
  =\mathbb E_K|1_{\{m(S_0)=m\}}-1_{\{m(S_{R/2})=m\}}|^2=o(1).
 \tag{M5}
$$

Use the ordered energy bases along any converging subsequence and extract convergence of the finitely many label matrices on all finite blocks. At each positive limiting singular value take the whole cluster with projection $Q_K$. Its distance from the remaining singular values is bounded below by some $\Delta>0$ for late cutoffs, by compact convergence. Thus

$$
       \|(1-Q_K)P_{m,K}Q_K\|_{\rm HS}
         \le\Delta^{-1}\|[P_{m,K},B_K]\|_{\rm HS}.
$$

This proves that the diagonal blocks converge to genuine orthogonal projections summing to the identity on that cluster, because the errors in multiplying compressed projections go to zero. Taking the direct sum gives $P_m$ commuting with the full heat semigroup. This needs no assumption of strong convergence of arbitrary multiplication operators. A sector survives exactly when

$$
             \lim_K\mu_K\{m(S_0)=m\}
              =\operatorname{Tr}(P_m B^2)>0
$$

along the extraction, by the uniform trace tail and positivity on the retained space. This does not assert survival for every $m$ or independence of the assignment of a label to a given energy across extractions.

## 5. Restriction before removing the cutoff

In fact one may require the same flux at **every** intermediate slice. Write $S_K=T_K/\|T_K\|$ for one step, $N=n/2$, $Q_K=S_K^N$ and $D_{m,K}=P_{m,K}S_KP_{m,K}$. Use the original common normalisation in every sector. Positivity of the integration kernel gives pointwise

$$
  0\le D_{m,K}^N(U,V)\le(P_{m,K} Q_K P_{m,K})(U,V).
$$

The difference counts paths with both endpoints in the sector that leave it before returning. Multiply by $Q_K(U,V)$ and integrate. Closing with the other half gives at most $\operatorname{Tr}(Q_K^2)$ times the probability in (M4) of any label change. Since the difference is itself bounded by $Q_K$,

$$
 \|D_{m,K}^N-P_{m,K} Q_K P_{m,K}\|_{\rm HS}^2
 \le C_R(R)\Pr_K\{\text{some label changes}\}=o(1).
 \tag{M6}
$$

This estimate already follows with the fixed parameters. The growing choice gives the faster error above. On the retained energy blocks the second operator converges to $P_m T(R/2)P_m$ by Section 4. For the Hilbert–Schmidt tails insert a finite spectral truncation of $Q_K$ between the two projections, which are contractions. The truncated products converge in Hilbert–Schmidt norm because (M5) bounds leakage from each retained block, and the untruncated tail is uniformly small. Hence (M6) gives convergence of all ordered eigenvalues of the restricted half-period operators.

If $\lambda_{m,j,K}$ are the ordered nonzero eigenvalues of $D_{m,K}$, the restricted energies $-h_K^{-1}\log\lambda_{m,j,K}$ converge on the extraction to the sector energies, padding missing entries by infinity. This follows from $\lambda_{m,j,K}^N$ and $Nh_K=R/2$. No division of the probability error by $h_K$ occurs. For a nonempty sector of positive Haar measure the restricted kernel is strictly positive on that set at each cutoff. Its top eigenvalue is simple there. The convergence just proved leaves open whether the first two eigenvalues of its **physical half-period power** approach one another.
