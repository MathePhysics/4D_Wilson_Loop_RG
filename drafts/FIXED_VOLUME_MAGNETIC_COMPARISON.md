# Transfer within each magnetic sector

**Status.** The proposed in-sector result is (B3). It relies on the two Wilson integration arguments reviewed in [the review note](FIXED_VOLUME_WILSON_REVIEW.md), and their extension here to central transition functions. The relative identity for the time interval and [the spectral formula (B13)](FIXED_VOLUME_MAGNETIC_COMPARISON.md#10-part-independent-of-the-covering-group-integration) are independent of those arguments. The comparison of different sector minima remains non-strict.

Use the [Wilson proof draft](FIXED_VOLUME_WILSON_GAP.md) with the qualifications of the [review](FIXED_VOLUME_WILSON_REVIEW.md). The group downstairs is $G$, the simply connected cover is $K$, and $\Gamma=\ker(K\to G)$. The spatial flux $m\in\Gamma^3$ is arbitrary, including fluxes with no prescribed commuting lifts. We compare two histories of the **same** flux. No change of flux at a time cut will be made.

## 1. Reduction to one temporal twist at fixed spatial flux

For $X_l=(lR,R,R,R)$ let $p_{m,\tau}$ be the original probability of the retained class $(m,\tau)$ in (L1). Use the time reflection in [the six-period calculation](FIXED_VOLUME_SECTOR_LIFT.md#6-elimination-of-the-twisted-integrations). It leaves $m$ tangential and gives

$$
              p_{m,\tau}\le p_{m,0}+o(1)
$$

for every fixed $l$. This does not require that $m=0$. Put $J_m(l)=|\Gamma|^{3V_l}I_{(m,0)}(X_l)$ with $V_l$ the microscopic site count. Let $Z_m(l)$ be the original Wilson integral with spatial flux tested on one slice. By the lift count,

$$
      |\Gamma|^{-3} J_m(l)-o(Z_G(X_l))
           \le Z_m(l)\le J_m(l)+o(Z_G(X_l)).
 \tag{B1}
$$

At this stage the errors are absolute in units of the full Wilson mass. It would be circular to divide by the probability of sector $m$ to prove its survival.

## 2. A central field on the cover

Choose a spatial two-cocycle $B$ representing $m$ and constant in time, with trivial temporal components. For example in each spatial coordinate plane place the desired central element on the plaquettes crossing both coordinate seams, independently of the other coordinates. Use multiplicative notation on $\Gamma$. On the infinite lattice take a time-independent central one-cochain $\alpha$ with $d\alpha=B$ and temporal links one. Such a choice exists by contractibility of the spatial cover. For the seam representative one may use the following explicit choice, with $S_i$ the three side counts:

$$
   \alpha_j(x)=\prod_{i<j}
     m_{ij}^{\lfloor x_i/S_i\rfloor\,
              1_{\{x_j=S_j-1\bmod S_j\}}}.
$$

The forward difference of the floor is one on the seam and zero elsewhere. Consequently the ordinary plaquette of $U=\alpha^{-1}V$ is exactly $B_p^{-1}V(\partial p)$. Here $V$ is a periodic $K$ field. Product Haar on a fundamental set of edges is unchanged.

For a period vector $a$, $(\tau_a\alpha)\alpha^{-1}$ is closed on the spatial cover and equals a site coboundary. Thus $U$ at a translated edge is its value at the representative times fixed central endpoint factors. The site functions for two translations can differ in the order of composition by a constant in $\Gamma$, which cancels on every edge. At the next mesh use their restrictions to the coarse vertices. In periodic coordinates this amounts to multiplying $\alpha$ down each straight coarse bond. Its curvature is the product over the tiles of the coarse plaquette. In particular subdivision preserves $m$ with no factor of the blocking ratio.

The field becomes genuinely periodic on taking a multiple of all three spatial periods by the exponent of $\Gamma$. That larger array is used to evaluate local formulas and to check coercivity, never as a replacement integral. One integrates just one set of variables for the smaller quotient. Each auxiliary seed and gauge is transported with its edge or site, without an independent copy at a translated point.

## 3. What changes in the integration

Here are the checks for using the unmarked construction with this boundary condition.

1. The straight pivot, lifted mean, real choices of the trees and noise are site covariant. Central endpoint factors transport each path between the same two vertices by the same factor. Residual distances, plaquette tests, the corrected microscopic selection of Section 1 of [the lift](FIXED_VOLUME_SECTOR_LIFT.md) and the noise weight are unchanged. A forest crossing a seam has the same triangular Haar change with fixed central multipliers. Thus the counts of free variables in [the density calculation](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2216) are unchanged.
2. On the larger periodic array translations by the small periods followed by the prescribed central corrections fix the input. The scalar readings descend by [joint covariance of each contracted term](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3080). Forest representatives descend by using translated paths in the determining-root gauge. In left Lie coordinates a central multiplication has identity tangent transport. In particular Hessian blocks and all Gaussian coordinates have ordinary periodic identifications. To check the quadratic estimate on the smaller grid, extend a variation by these identities, use the estimate on the larger periodic array and divide both quadratic forms by the repetition count. For an isolated set of flags repeat the entire set before using the isolated-union estimate. The collars and the error count repeat with the same multiplicity.
3. The actual restricted Gaussian inverse and its logarithm are formed on the small grid. One cannot divide the larger log determinant by the repetition count. In the matrix-power expansion each path is evaluated with the indicated identifications. The same spectral bounds and absolute row estimates apply by the preceding coercivity check and the rooted incidence bounds. Short determining records agree with those on the cover by using a local section; large ones remain part of the finite correction. The latter estimate uses the same absolute majorants because the frame changes are isometries and no additional independent variables are introduced. For the mixed chart the prescribed central factor is applied to both the real anchor and the active link. The domain of that link thus maps into the same chart at the translate. Repeated labels still annihilate the monomial. These rules concern the connected lists before exponentiation.
4. Compute vacuum constants, strength and compensation on the common infinite cover. Varying the imposed spatial cocycle does not change that calculation. On the finite quotient the difference of a short raw record and its projected counterpart is zero on an injective patch, since $B$ is a coboundary there. In the proof of the finite correction bound the only unmatched terms again require a determining length comparable to the shortest period. This gives the same recurrence and access to the already calibrated stop. The [final-step comparison](FIXED_VOLUME_WILSON_LAST_STEPS.md) is between two geometries with the same spatial factors, so a winding path in space receives the same factor in both. The argument uses no permutation of a twisted spatial direction with time.

These checks use the expansion and the first-step estimates of the Wilson draft. The twisted density has its own finite correction. In particular it has not been identified with the untwisted density at arbitrary fields.

## 4. Survival and a background for the cut

Take terminal spatial counts $S$ in all three directions. Choose commuting Lie algebra elements $H_{ij}$ in one maximal torus with $\exp(-H_{ij})=m_{ij}$. Such choices exist since the centre belongs to every maximal torus, and their norms can be bounded uniformly for the finitely many possible classes. Put $F_{ij}=H_{ij}/S^2$. In periodic link coordinates, for each $i<j$ use the following factors with $0\le x_i,x_j<S$:

$$
       V_j(x)=\exp(F_{ij}x_i),\qquad
       V_i(x)=\exp(-S F_{ij}x_j\,1_{\{x_i=S-1\}}).
$$

Multiply the factors for all pairs and set time links to one. Denote the resulting field by $V^m$. A forward $ij$ plaquette has value $\exp(F_{ij})$ except at the double seam, where it equals $\exp(F_{ij}-S^2F_{ij})$. Each other pair contributes one to that plaquette. Thus every **corrected** plaquette is within $C/S^2$ of identity, and all temporal plaquettes are identity. This requires no existence theorem for exactly flat triples.

Choose the stop fine enough that the corrected plaquettes pass with a strict margin. At $l=1$ the terminal grid has bounded counts and the strength is bounded above over the finitely many cutoff residues. On a sufficiently small product ball about $V^m$ the mandatory coefficient is one. The ordinary action after removing the common scalar is bounded above by $C(1+X)S^4$. This gives a lower bound $c_R>0$ on the reduced mass, after accounting for the Haar volume of this fixed ball. The upper bound on the reduced zero-class mass is $C_R$ by summing the absolute majorants. Therefore

$$
     I_{(m,0)}(X_1)/I_{(0,0)}(X_1)\ge c'_R>0 .
$$

Combined with (L5), (L1) and (M4), this supplies a positive lower bound on the one-face probability of **every** magnetic class at fixed volume. Hence no class disappears in the transfer extraction. All lowest energies are finite. The bound may be extremely small as a function of $R$.

## 5. The two-copy comparison within the sector

Repeat [the coefficient deletion and cut comparison](FIXED_VOLUME_COVER_COMPARISON.md#3-deleting-labels-in-the-terminal-integral), restricting the two time bands to product balls of radius $\rho$ about the **same** time-independent field $V^m$. The modifications are as follows.

* Perform the box replacement in a section of the cover over the lifted box. All comparison boxes have uniformly bounded radii chosen before $S$ and the strength threshold. Take $S$ much larger than the largest such box. The body sees an ordinary connection and (F1) applies. Undo the section without changing the exterior links. For half boxes the extra fixed base energy is at most $C r^3(\rho^2+S^{-4})$ and the extra contribution of the band to the checking collar is bounded by $C r^4(\rho^2+S^{-4})$ apart from the tail. First increase $S$ for the finite list of radii, then decrease $\rho$. These costs fit the fixed shell tolerance since the defect to be removed has a fixed positive size. No change of the twist on the torus occurs.
* The phase factors are independent of time. A tail exchange therefore preserves the measure of the link balls and every test of a qualifying cut. For the short ordinary readings meeting a cut use the reference average of independent Haar links restricted to smaller balls about $V^m$. The corresponding joint laws agree with multiplicities on both grids, including the spatial seams. There are no failures on these completions. The log comparison again costs $C X S^3 d\rho$ by the final noise. This bound compares two near-background completions and does not compare $V^m$ with the identity.
* The probability of success at a cut has the same lower bound for a ball about any prescribed field. Use the same choice of $d,\rho$ and the maximum of the required initial copy counts, increasing to a common multiple of the spacing. There are finitely many fluxes and residues.

Thus the same argument gives

$$
   \limsup_{K_{\rm cut}\to\infty}
       \frac{J_m(l)^2}{J_m(2l)}\le a=\frac{100}{81}
       \qquad(l=2^j l_0).
 \tag{B2}
$$

## 6. First excitation above each sector minimum

Write $E_m=\min\operatorname{spec}(H_R|_{\mathcal H_m})$ in **common** vacuum units. This may be positive. Define

$$
 F_m(l)=\operatorname{Tr}_{\mathcal H_m}e^{-lR(H_R-E_m)},\qquad
 d_m(l)=\limsup_{K_{\rm cut}\to\infty}
       \frac{e^{lR E_m} J_m(l)}{\lambda_{\max,K_{\rm cut}}^{\,lR/h_{K_{\rm cut}}}}
$$

on the extraction. In (B1) first take the cutoff limit with $l$ fixed. Only then use

$$
         1\le F_m(l)\le d_m(l)
              \le|\Gamma|^3 F_m(l)\le|\Gamma|^3 F_m(1)<\infty .
$$

The error in (B1) vanishes at each such fixed $l$ even after multiplication by $e^{lR E_m}$. Taking a growing $l$ before this step would be invalid. The exponential factors cancel in (B2), giving $d_m(l)^2\le a\,d_m(2l)$. For each $j$,

$$
          F_m(l_0)\le a^{1-2^{-j}}\big(|\Gamma|^3 F_m(1)\big)^{2^{-j}} .
$$

Letting $j$ increase shows that the multiplicity **at $E_m$** is one. For the next energy in this sector,

$$
               E_{m,1}-E_m\ge
                     \frac{\log(81/19)}{l_0R}.
 \tag{B3}
$$

This strengthens the result of the original order argument when $E_m>0$. There the upper bound $100/81$ concerned an unshifted trace, which allowed two states close to a positive minimum. Here the entire comparison is normalised relative to that minimum. It does not imply $E_m>0$.

**Cutoff consequence.** With $D_{m,K_{\rm cut}}$ the restricted one-step operator of (M6), let $\lambda_{m,0,K_{\rm cut}}$ and $\lambda_{m,1,K_{\rm cut}}$ be its first two eigenvalues. Then the same argument gives

$$
 \liminf_{K_{\rm cut}\to\infty}
    -h_{K_{\rm cut}}^{-1}\log
             \frac{\lambda_{m,1,K_{\rm cut}}}{\lambda_{m,0,K_{\rm cut}}}
      \ge\frac{\log(81/19)}{l_0R}.
$$

Indeed any violating sequence has a common further extraction. Section 4 bounds the limiting first weight away from zero at these fixed periods. On that extraction (M6) takes the ratio of the half-period powers to $\exp[-(R/2)(E_{m,1}-E_m)]$, including the possible zero ratio if only one level survives. The finite set of fluxes and cutoff residues uses a common $l_0$. This gives a uniform bound on the difference of the two energies even without an assertion of subsequence independence of the individual magnetic minima.

## 7. The individual temporal twists

There is no need for an exact subdivision of a circle into equal cut intervals. Take $\lfloor n/(6d)\rfloor$ centres separated by at least $6d$, leaving the surplus in the last gap. An exchange of the two sheets past a given centre carries all the other qualification events into themselves. For any $\epsilon>0$ choose fixed $d$, then fixed $\rho$, then $l_*(\epsilon)$ so the ratio in (B2) is at most $1+\epsilon$ for **all** integers $l\ge l_*(\epsilon)$ in the cutoff upper limit. The same choices work at $2l,4l,\ldots$. By the iteration in Section 6, $1\le F_m(l)\le d_m(l)\le1+\epsilon$ for all these $l$.

Write $d_{m,\tau}(l)$ for the corresponding individual limits of $|\Gamma|^{3V_l}I_{(m,\tau)}e^{lR E_m}/\lambda_{\max,K_{\rm cut}}^{lR/h_{K_{\rm cut}}}$ on a common further extraction. Then

$$
 \frac{1}{|\Gamma|^3}\sum_\tau d_{m,\tau}(l)=F_m(l),\qquad
 0\le d_{m,\tau}(l)\le d_{m,0}(l)\le 1+\epsilon .
$$

In particular $d_{m,\tau}(l)\ge 1-(|\Gamma|^3-1)\epsilon$. This holds on every such extraction. The temporal twists within **each** spatial class become uniformly distributed, in the order cutoff first, then increasing replica count. Consequently

$$
 \lim_{l\to\infty}\lim_{K_{\rm cut}\to\infty}
       \frac{I_{(m,\tau)}(X_l)}{I_{(0,0)}(X_l)}
       =1_{\{E_m=0\}} .
 \tag{B4}
$$

One can equivalently use inner upper and lower limits on the original spectral extraction. A tied spatial class would have to agree asymptotically with the trivial integral at **every** temporal twist. A positive energy would suppress all of them at the rate $E_m$ in physical time. The temporal comparison by itself leaves both possibilities.

## 8. An exponential estimate for the temporal characters

The convergence in Section 7 can be strengthened using a half-period kernel in the **original** variables. This does not require reflection positivity of the constrained lifted action.

### A relative correction on a time interval

Use a time interval of width $R/2$. Use the same measurable lift of every underlying link, inverted for negative orientations. Let $z$ be the raw central plaquette cochain. At the two end faces choose the spatial corrections $c_S$ of (M3) by the same rule. In the whole time interval choose a two-cochain $c$ with

$$
 dc=dz,\qquad c|_{\rm ends}=c_S,\qquad
 \operatorname{supp}c\subset N_b(\text{marks inside the closed time interval}).
 \tag{B5}
$$

Here $b$ is a sufficiently large **fixed** microscopic radius. If either endpoint test fails or no such correction exists assign value zero to the interval observable below. Use the first solution on a fixed ordering when one exists.

To see existence with probability tending to one in a fixed cyclic product, start from the restriction of the four-dimensional correction. Separate its support into components by joining plaquettes incident to a common three-cell, also on the boundary. Each component has bounded diameter by the grouping proof of (M3). Remove any component with zero coboundary in the time interval. Each remaining component is within bounded distance of an internal three-cell with nonzero $dz$, hence of a marked plaquette of the time interval. On each end the remaining correction differs from $c_S$ by a closed spatial two-cochain supported near the union of the marks. Each connected component of its dual is a cycle of bounded diameter and bounds in a spatial box. Hence the difference is $d\alpha$ on that end, with $\alpha$ a one-cochain supported in bounded enlargements of those same clusters. Extend $\alpha$ by zero on the other edges of the time interval and add its coboundary with the sign needed to match the end. This gives (B5).

The successive bounded enlargements cause no growth with the cutoff. In (M2) first choose the count, next the radii for the original four-dimensional and spatial corrections, then a bound on the diameters after the relative fillings, then $b$, then a checking box large enough to handle the final union of $b$-neighbourhoods. At each grouping a chain of at most the prescribed count times the joining distance bounds the diameter. The same larger checking radius works at every fixed replica count.

For any assignment of successful interval corrections around the circle, the corrected cochains agree on shared faces, so the glued two-cochain is closed. On the global good event its difference from the global repaired cochain is closed near bounded clusters and hence has zero periods. These statements also hold for independently reversed interval conventions: pull the reversed cochain back, since the spatial face convention does not change under time reflection.

### The transfer calculation

For each spatial direction choose the same based spatial coordinate circle at both ends of the time interval. Integrate $z-c$ over its product with the time interval. Call the vector of three integrals $b_{\rm int}$. For a character $\chi$ of $\Gamma^3$ insert

$$
    \mathbf 1_{\{\text{successful correction and both ends of class }m\}}\,\chi(b_{\rm int})
$$

in the ordinary half-period integration in vacuum units. Denote this operator on the full spatial Haar space by $A_{\chi,K_{\rm cut}}$. A single open ribbon need not be gauge invariant. Changing lifts modifies the ribbon by the boundary circulation, which cancels on gluing. We only use a closed product. The pointwise absolute kernel is bounded by $Q_{K_{\rm cut}}$, so $\|A_{\chi,K_{\rm cut}}\|_{\rm HS}^2\le F_{K_{\rm cut}}(R)$. No gauge projection is inserted between these open kernels.

Use $A=A_{\chi,K_{\rm cut}}$ and alternate $A$ and $A^*$. The adjoint reverses the time interval and conjugates its character, giving the original sign of the time-oriented ribbon. For every fixed positive integer $l$, the character factors telescope to $\chi(\tau)$ except on an event of probability $o(1)$ under the unmarked periodic Wilson measure. The absolute error is at most twice that probability times the bounded unmarked trace. Therefore along the extraction

$$
 \lim_{K_{\rm cut}\to\infty} e^{lR E_m}\operatorname{Tr}\big[(A^* A)^l\big]
        =\frac1{|\Gamma|^3}\sum_\tau \chi(\tau)d_{m,\tau}(l)
        =:C_\chi(l)\ge0 .
 \tag{B6}
$$

For the trivial character this is $F_m(l)$. In fact the one copy count $l_0$ from Section 6 suffices to get a common exponent. By Fourier inversion at zero,

$$
        \sum_{\chi\ne1} C_\chi(l_0)
     = d_{m,0}(l_0)-F_m(l_0)\le 19/81.
$$

The inequality $\|e^{RE_m}A^*A\|^{l_0}\le e^{l_0 RE_m}\operatorname{Tr}(A^*A)^{l_0}$ gives a cutoff upper limit of the norm at most $(19/81)^{1/l_0}$ for every nontrivial character. Therefore for $l\ge l_0$,

$$
     0\le\sum_{\chi\ne1} C_\chi(l)\le (19/81)^{l/l_0}.
 \tag{B7}
$$

In fact the omitted positive-energy weights of $F_m$ and the nontrivial Fourier components together cost at most $19/81$ at $l_0$, since their sum is $d_{m,0}(l_0)-1$. The same power argument and (B3) give

$$
                |d_{m,\tau}(l)-1|\le (19/81)^{l/l_0}.
 \tag{B8}
$$

This establishes suppression of nontrivial **temporal Fourier components** relative to the sector ground energy. It does not show that a nonzero **spatial flux** costs positive ground energy.

## 9. Exchange of directions and a test for strict ordering

Use directions $0,1,2,3$, with $0$ the original time of length $lR$. Let $1$ serve instead as time, of length $R$. Its spatial directions are $2,3,0$ with lengths $R,R,lR$. Select zero spatial flux in the new ordering. Only the old classes

$$
           m=(a,b,0),\qquad \tau=(-c,0,0),
               \qquad a,b,c\in\Gamma
$$

contribute. The three new temporal fluxes are $(a,b,c)$. The sign on $c$ is due to the order of the oriented plane. Work with a common extraction and define

$$
 W_l(a,b,c)= e^{-lR E_{(a,b,0)}} d_{(a,b,0),(-c,0,0)}(l).
$$

These are proportional to the limiting six-flux probabilities with a single common multiplier. For a character $e=(e_2,e_3,e_0)$ of $\Gamma^3$, set

$$
    P_l(e)=\frac{\sum_{a,b,c} e_2(a)e_3(b)e_0(c)\,W_l(a,b,c)}
                     {|\Gamma|^3 W_l(0,0,0)} .
 \tag{B9}
$$

These are nonnegative by the four-dimensional conditional square in (L5), or the product of interval kernels (B6) in direction one at fixed $l$. They sum to one by character orthogonality. The denominator is the value of the **zero-twist integral** times the group order. The sum over all twists would instead pick out the trivial character.

By (E5) write the set of spatial ground fluxes on the original cube as $H^3$. Put $H^\perp=\{\chi\in\widehat\Gamma:\chi|_H=1\}$. Then (B8) gives

$$
 P_l(e)=\frac{|H|^2}{|\Gamma|^2}
        1_{\{e_2,e_3\in H^\perp,\ e_0=1\}}
              +O(e^{-\gamma l}).
 \tag{B10}
$$

Indeed on the leading set the sum over $c$ is $|\Gamma|$ for $e_0=1$ and zero otherwise. Each of the other two sums is $|H|$ or zero. The remaining spatial energies are strictly positive by definition of $H$ and there are finitely many of them. One may take $\gamma$ to be the smaller of $\log(81/19)/l_0$ and $R$ times the least strictly positive sector minimum in this sum, omitting the latter if the set is empty.

**A bound independent of the unknown sector minima.** Put $\epsilon_l=(19/81)^{l/l_0}$ and $Z_l(u)=\operatorname{Tr}(P_{(u,0)}Q^{2l})$ for $u=(a,b)$. Since $Z_l(h)\ge1$ on $H^2$ and $Z_l(0)\le1+\epsilon_l$, averaging (E4) over $h\in H^2$ gives

$$
 0\le\frac1{|\Gamma|^2}
      \sum_{\chi\notin (H^\perp)^2}\widehat Z_l(\chi)
       =Z_l(0)-\frac{1}{|H|^2}\sum_{h\in H^2} Z_l(h)
       \le\epsilon_l .
 \tag{B11}
$$

Every summand is nonnegative. By (B7) the replacement of $W_l(a,b,c)$ by $Z_l(a,b)$ costs at most $\epsilon_l$ per entry. Hence for $l\ge l_0$

$$
          P_l(e)\le\frac{2\epsilon_l}{1-\epsilon_l}
   \quad\text{if } e_0\ne1\ \text{or }(e_2,e_3)\notin(H^\perp)^2 .
 \tag{B12}
$$

In addition $|Z_l(u+h)-Z_l(u)|\le2\epsilon_l$ for every $h\in H^2$ by inversion. If one of the two sector minima is strictly below $\log(81/19)/(l_0R)$, the two minima agree. Otherwise the smaller of the two would leave a nonzero coefficient in this difference at a slower exponential rate. Thus a tie at zero also enforces repetitions among sufficiently low **positive** sector minima.

**What the exchange does not give.** For $H=0$, (B10) gives uniform weight on all short-direction characters with $e_0=1$. For nontrivial $H$ some of these weights must instead satisfy (B12). Positivity alone permits zero in this limit. In the new quantisation the spatial factor $S$ in the terminal estimates is replaced in one direction by $lS$. The cost of requiring a whole near-background band in that geometry grows with $l$. The finite-grid lower bound in the copy argument is therefore not uniform in this exchange. I have not obtained a lower estimate excluding (B12) for nontrivial short-direction characters. Strict ordering of the spatial sector minima remains open.

## 10. Part independent of the covering-group integration

The relative correction (B5) and the alternating-kernel identity use only the unmodified Wilson measure. There is an integer spectral interpretation of the six-flux probabilities that does not need (B2) or a priori survival of sector $m$.

For this statement choose a **fixed odd** $b=L^j\ge3$ and use time intervals of width $R/(2b)$ instead of $R/2$. These endpoints are on the lattice at all late cutoffs. Let $A_{m,\chi,K_{\rm cut}}$ denote the corresponding kernel in common vacuum units. Its squared Hilbert–Schmidt norm is at most $F_{K_{\rm cut}}(R/b)$ by domination by the unmarked heat at $R/(2b)$. This is bounded at fixed $b$. For the ordered eigenvalues $s_{i,K_{\rm cut}}$ of $A^* A$ we have

$$
        0\le s_{i,K_{\rm cut}}\le1,\qquad
        s_{i,K_{\rm cut}}\le C_{R,b}/(1+i).
$$

The first bound follows by pointwise domination applied to the absolute value of a vector and the norm-one heat. Extract $s_{i,K_{\rm cut}}\to s_i$ for all $i$. For time $lR$ the power of $A^*A$ is $bl$, so even $l=1$ has a uniformly summable tail. With $\mathcal P_l(m,\tau)$ the limiting probabilities of the original repaired classes, (B6) before the shift gives

$$
  F(lR)\sum_{\tau\in\Gamma^3}\chi(\tau)\mathcal P_l(m,\tau)
     =\sum_i s_i^{bl}
     =\sum_{i:s_i>0} e^{-lR\,\mathcal E_i(m,\chi)},\qquad
 \mathcal E_i(m,\chi)=-\frac bR\log s_i .
 \tag{B13}
$$

The moments in $l$ determine the positive weights $s_i^b$ with their multiplicities by polynomial approximation applied to the finite measure $\sum_i s_i^b\delta_{s_i^b}$. Thus they are independent of the auxiliary subdivision for the same limiting probabilities. No independence of all labelled probabilities across cutoff subsequences is presumed. Multiple copies here serve solely to identify the spectrum of one time interval contraction.

For $\chi=1$ this recovers precisely the magnetic heat trace, so an empty magnetic sector has zero weight for every character. In a surviving sector the triangle inequality on the left of (B13) shows that $\mathcal E_i(m,\chi)\ge E_m$ and that the number $h_m(\chi)$ of entries at $E_m$ is at most the multiplicity $r_m$ at that sector minimum. In fact

$$
       h_m(\chi)=\lim_{l\to\infty}
          e^{lR E_m}F(lR)\sum_\tau\chi(\tau)\mathcal P_l(m,\tau)
                          \in\{0,1,\ldots,r_m\}.
$$

Its inverse Fourier transform is nonnegative. If $r_m=1$, then $h_m$ is the indicator of a subgroup of the character group. Indeed it is a characteristic function of a probability distribution taking values only zero and one, so its ones are precisely the characters trivial on the support of that law. This yields a discrete alternative directly from positivity and the trace bound. The two-copy argument is needed above to show the subgroup is trivial and to obtain a common numerical exponent.

## Checks and limitations

The [reproducible Python checks](check_fixed_volume_flux.py) cover the seam backgrounds, cochain additions, Fourier signs and subgroup normalisation. They use specified corrections and exact cochains. They do not prove the probability of successful repair, convergence in the cutoff, or the uniformity of integration estimates. The proof of (B3) in particular needs the estimates for the actual finite **twisted** quotient. Its finite log determinant and its periodic correction cannot be replaced by their values on a larger untwisted torus divided by the degree.
