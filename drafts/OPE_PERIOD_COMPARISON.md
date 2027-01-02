# Period comparison for an entire mixed insertion

We address (6) of [the regrouping note](OPE_REGROUPING.md#4-the-bound-for-a-whole-pattern-on-a-period). A comparison of the individual loop divisors would leave an error in every logarithmic coefficient joining a point to a path. Such a coefficient can matter at the joining grid, even when the final period is very large in that grid.

The comparison can be made one-sided. We use **the same changes of representatives and the same numerical divisors on both sides**. Only the difference of the raw integrated logarithms and the response of the bin operation to a small extra list need to be estimated. The quotient has a weak correction even on pure path entries. We never use a top-level contraction on this correction.

The inputs are the unmarked and open bounds of [I](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex), and the rooted and joint bounds in [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex). All measurements below are in the numerator of the original Wilson expectation with its original denominator. We keep the microscopic cutoff fixed in the comparison and use the same strength trajectory on every allowed period. We do not vary the scalar coupling by a point source.

## 1. The comparison to prove

Consider a bounded collection of point marks, with the normalised units and isolated histories in [the RG note](OPE_RG_FUSION.md#2-cost-of-each-incoming-point), and any of its local Wilson cycles. For the period comparison restrict first to the constituents of one final group. This restriction sets the other point parameters and the slots of the other cycles to zero, deleting whole preimages at earlier grids. It retains **all** the terms connecting constituents of the selected group. A separate estimate for links between different groups is given in Section 6.

At the last grouping the diagram has diameter at most $A$ cells and a bounded number of slots. Take the shorter period there to be $N$ cells with $N\geq C(A+1)$, increasing this lower bound for the fixed fold radii in the proof. At $i$ steps earlier the period $N_i$ is comparable to $M^i N$ and the diameter is bounded by $C M^i(A+1)$ including rounding. Use a single lift of the diagram on the cover and its image on the quotient. A shorter period means the minimum number of bonds in a nonzero period vector up to the fixed norm equivalence. The cubes used for the reflected estimates suffice here.

Let $\Pi$ restrict a marked record to repeated fields and project its support, decisions and failure labels. The point and interval indices remain those of the chosen diagram. The pure scalar lists use the translation convention of [I, lines 3084–3088](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3084). Write the full logarithm on the quotient as
$$
 A_\Lambda+\Pi H+v_\Lambda .
 \tag{1}
$$
Here $A_\Lambda$ contains every term free of all insertion variables, including the scalar finite correction. $H$ is the cover logarithm with at least one point or interval index, with its full failure algebra. The additional $v_\Lambda$ also has at least one insertion index. It is a family of local records. It is **not** the logarithm of the ratio of two extracted densities. Classical energies and the extensive scalar normalisers stay in the unmarked induction. In particular no estimate below contains the derivative of an extensive partition function.

Write $\xi_D$ for a monomial of selected path slots, $z_J$ for one of selected point labels and $u_F$ for one of failure labels. Here $\sigma_D$ in the bin operation below denotes the same path monomial as $\xi_D$. The three sets are disjoint within their respective kinds in each nonzero multiplication. For a record $p$ let $A_p$ be its connected determining set, containing the charged owners, paths and all decisions. The size $b_p$ is the local chart supremum with fixed real decisions, using the projective norm on runs of the open algebra. Endpoint frame changes cancel at joins and preserve that norm. The full cycle selections are scalar gauge invariants. At a given grid use a weak exponent $k_w$, a weak chart radius $r_w$ and the stored price $\lambda x$ per failure, with $x$ the strength. Use the point units $s_i$ of that grid. The norm in (1) for the discrepancy is
$$
 \|v\|_w=\sup_y\sum_{p:A_p\ni y}
    e^{k_w|A_p|+\lambda x |F_p|}
          b_p \prod_{i\in J_p}s_i^{-1}.
 \tag{2}
$$
Keep the full old determination sets when estimating a tail before projection. A projected record uses the image or a larger recorded connected support. When a point or slot is fixed the sum through its owner bounds the corresponding rooted sum. Conversely a small decrease in the support exponent pays for summing possible owners as in [P, lines 626 and 648](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L626). The norm (2) is for additional weak entries. It does not include the top-level jet conditions or the long-set factor of I (U.6). A fixed factor $M^2$ covers a conversion to that slot weight when needed.

**One-step claim.** Suppose the output period is $\ell$, the incoming scalar correction has its bound in I, the cover inputs are on the interior balls of the joint induction and $E=\|v_\Lambda\|_w$ is sufficiently small. After one step one can represent the physical output with
$$
 \|v'_\Lambda\|_w\leq C E+C e^{-c\ell}.
 \tag{3}
$$
Constants allow the fixed bound on the ratio of point units at one step. They are independent of depth, period and the number of intervals along a path. In this statement we compare the same geometry and labelling on the two grids. We do not compare arbitrary paths by their lengths. The conclusion after grouping will be $C e^{-c'N}$ in the units of the entire group.

**Choices of rates.** Use the weak input exponent and radius inside the common bottom bounds. Reserve larger weak output exponents for the raw step, the two changes and the bin operation, with strict inequalities after the fixed joining costs. Denote the spare slot exponent of (A2) by $\mu>0$. Keep a positive fraction before filling bins. These are fixed ratios. In [I, lines 3104–3114](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3104) the coefficient of the old support size divided by the input exponent tends to zero for every such fixed enlargement, first at large $M$ and then large minimum strength. The small chart displacement relative to the radius is controlled at the same choices. For clarity, if $k_{\rm in}$ is used for the raw (A1) bound, take $k_{\rm in}<k_w$ with a fixed ratio. The extra weight from a specified old occurrence in a differentiated raw expansion is paid from this difference. This does not require a decrease from $k_w$ to $k_{\rm in}$ in the **stored** difference at every step. The output is returned at $k_w$. For mixed entries and pure scalar marks use the respective rates in [the regrouping note, Section 3](OPE_REGROUPING.md#3-which-rates-are-used-after-a-change). With a finite number of changes, choose $k_w$ at each stage no larger than the rates of any discrepancy which can enter it. One can use a common smaller comparison rate throughout. The full cover entries stay in their original norms.

## 2. Freezing a change of representatives

Here and below we take the sign in the **positive logarithm** of the density. Let $B$ be the actual set of output failures at a given field. Write the exponent at that field as
$$
 L=L_\varnothing+\sum_{F\ne\varnothing}u_F L_F.
$$
Each coefficient includes its possible point and path labels. For fixed local assignments $G_p$ independent of the formal failure variables and an ordinary difference $D$ obeying
$$
 D=\sum_{p\in B}G_p
 \tag{4}
$$
as a slot polynomial on the real field, set
$$
 {\cal T}L=L_\varnothing+D+
     \sum_{F\ne\varnothing}u_F L_F
                   \exp\!\left(-\sum_{p\in F}G_p\right).
 \tag{5}
$$
Then $[u_B]\exp({\cal T}L)=[u_B]\exp L$ **for every** $L$. In a partition contributing to the extracted coefficient each failure of $B$ occurs once. The attached exponentials multiply to $e^{-D}$, which cancels the ordinary change. The same holds at $B=\varnothing$ by (4). All coefficients of the insertion variables agree, including selections with missing bins or missing point labels. Point and slot nilpotence is compatible with the exponential identity. No division at a failure and no positivity of a marked coefficient is involved.

We take $D,G_p$ from the **cover calculation with its corrections already chosen**. The cover includes the current isolated scalar controls and the two path preparations. Use the net ordinary change after the cancelled tails have been returned. For a gate deletion the difference at a missing patch is assigned to a failed test on that patch. For a short null sum the remaining change is the folded sum. On a passing fold the sum vanishes by the full weak identity, and otherwise it is distributed over the failures in that box. Long patches on which the entire change was returned to the error have zero net change. These are precisely the constructions of [P, lines 743–751](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L743), [I, lines 3137–3146](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3137) and [3342–3352](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3342). Apply the ordinary physical identity on the **full** cover lists evaluated on repeated real data. A marked assignment at a lift of a failure is summed at its quotient representative. An unmarked translation-covariant assignment uses one representative with all incident displacements, as in [I, lines 3182–3189](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3182). Summation over the actual failed sites gives (4) on the quotient. The statement on the cover for an anchored sum can equivalently be proved on larger and larger repetitions by the absolute tails. All original decisions are retained in folded terms. Fixed assigned boxes fit by the period assumption.

This is the useful feature of (5). We may use these projected $D,G_p$ also on a different incoming logarithm. We need the weak identity only to construct (4) for the cover. It need not hold for any interpolated list, or for the difference on the quotient. For a fixed assignment the ordinary discrepancy is unchanged and the nonempty one is multiplied by the fixed factors in (5). A control of [P, (7.1)](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L988) is handled separately as a prescribed insertion at the noise integration. It is not an ordinary change satisfying (4).

### Absolute estimate and comparison of the assignments

For the ordinary assignments in either change let $U$ bound the charged sum at a given failed plaquette and let $W$ bound the corresponding sum over assignments incident at one site, including their supports. At a fixed output exponent and slot allowance before the next operation, the estimate is
$$
 \left\|\left(B_F e^{-\sum_{p\in F}G_p}\right)_{F\ne\varnothing}
             \right\|_{\nu_0}
 \leq (1+W)\,\|B\|_{\nu_0+U}.
 \tag{6}
$$
Here $\nu_0$ denotes the log price per failure. For a root in $B_F$ use $e^{U|F|}$. For a root in the attachments distinguish one term through the root, sum the others by the same exponential, and read $B_F$ at the distinguished failure. The factorials give exactly the derivative of the exponential majorant. This argument from [I, lines 3354–3360](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3354) applies with the scalar labels as well, using the point units on both factors. An attachment bearing a point uses its normalised size. Ordinary marked assignments have finite costs at the fixed radii of preparation. Use one fixed radius in this comparison, without the growing radius for the quadratic asymptotic in P. Keep a switch multiplier as one function on its assigned box. The additional log loss for the switch is at most $\lambda x$ per failure by [I, lines 3197–3201](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3197). Starting at the raw price $4\lambda x$, there is room for that loss, the stored price $\lambda x'$ with $x'=x+O_M(1)$, the fixed losses of **both** changes and a further positive price for the tails. There is only one switch charge. No cost proportional to the total number of sites is paid.

We also need to compare (5) on the quotient to the projection of the changed cover logarithm. Projection of the ordinary marked difference commutes with addition. For the labelled product, distinguish a marked owner in its connected support. Each attachment meets a failure of the parent. On total size below $c_0\ell$ the parent and every attached choice lift uniquely from that owner. This includes a parent without marks acquiring a mark on an attachment. In that case start at that attachment and lift the parent through the incident plaquette. The rule for unmarked translated assignments gives exactly one choice per displacement. An inconsistent second lift requires a connected path spanning a nonzero period or reaching a different translate of a prescribed label. With the pattern in its chosen box this costs at least $c_0\ell$ in the total sizes. Keep a spare support exponent in (6) and estimate the remaining terms at cost $C e^{-c\ell}$. Repeated nilpotent labels after projection give zero, and again only a long identification could change a nonzero short product. Thus the commutator of the two operations costs $C e^{-c\ell}$ on the marked rows. One cannot simply assume multiplicativity for a sum per volume multiplied by a single anchored record.

## 3. Raw integration with a weak error

Denote the raw integrated logarithm **before** the two changes and bin selection by $\mathcal R$. For the classical and pure scalar history use the same choices on the two sides as in [I, lines 3148–3155](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3148) and [P, Section 4.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L334). All older controls, real masks and expansion indices are kept fixed. Let $P_+$ denote projection on entries with at least one insertion label of either kind. The raw comparison we need is
$$
 \left\|P_+\big(\mathcal R_\Lambda(A_\Lambda,\Pi H+v_\Lambda)
       -\Pi\mathcal R_\infty(A,H)\big)\right\|_{\rm raw}
       \le C E+C e^{-c\ell}.
 \tag{7}
$$
Here the pure scalar cover data are denoted by $A$. The raw output norm has the enlarged weak exponent and chart, the failure price before (6) and a positive weight $e^{\mu |D|}$ for the old path slots. As in I one may decrease $\mu$ by a fixed fraction. The scalar changes at the switch are made only after the raw comparison. No upper-level derivative seminorm is requested in (7).

**Variation at fixed quotient.** Subtract first the raw output with the same projected incoming records and zero additional marked discrepancy. The term from the ordinary deterministic reading is linear in the marked coefficients. On a weak record of size $l$ the cost of the leading chart neighbourhood and the free-block tails is at most
$$
 C_M \exp(C k_+(1+d)^4 l/M)
       (1-C u_d/r_w)^{-C l/M}
       \exp(C(t_++u_d)|D|),
$$
where $d$ is the weak truncation range of I, $u_d$ its row tail, $t_+=\delta+C r_w$ with fixed enlargement, and $k_+$ the enlarged output support rate. This is the weak substitution in [I, lines 3283–3290](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3283) and [P, lines 668–677](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L668). Equivalently for the zero-displacement term use [I, lines 3001–3004](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3001). The number of read intervals satisfies $|D|\le C l$. By the fixed choices in Section 1 the support cost per old cell is less than a fixed fraction of $k_w$. Choose $\mu$ sufficiently small for the extra slot weight, reserving room also for the sum over possible owners. No centring or jet condition on the weak input is used. Old nonempty failures have no ordinary deterministic term.

For the rest use [I, (A1)–(A2)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2089) and the scalar-label version in [P, lines 642–666](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L642). A coefficient in (2) satisfies (A1) at every slot, including a scalar root. The local multiplicity is fixed. The old variables in a marked occurrence have a common recorded support. Its presence in the absolute estimate counts **one** occurrence, regardless of how many point and path labels it carries. For clarity, the point variables have no endpoint matrices, and in the free displacement bound one chooses a single label for each marked occurrence. Those chosen in a nonzero product are distinct. The sum of the distance weights at the chosen owners is bounded by the lattice row sum times the multiplicity. The contact count uses the same owner-to-declaration distance, with only $C_M |D_P|(1+\log(1/g))^4$ nearby choices at a declaration with basic set $D_P$, $g=x^{-1/2}$. These are exactly the two counts in [P, lines 652–658](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L652). Thus no factor depending on the length of a path is needed for the extra marked direction.

The differential form of (A2) in [I, lines 2104–2106 and 3059](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2104) now gives a cost $C_M g E$ at physical slot weight and an exponentially small cost in strength on new failures. One can take the linear coefficient of an auxiliary scalar multiplying $v_\Lambda/E$ on a fixed small circle around each point of the segment, omitting the term when $E=0$. This is a variation in the crude incoming (A1) norm with the reduced raw exponent. The amplified degree bound applies with a uniform larger input ball. The one varying list is the weak error. All top corrections, numerical inversions, and choices of controls are absent from this variation. It is a bound on the series of records before extraction, so the construction on the circle need not be a physical measure. A scalar finite correction costs $C e^{-c\ell}$ by the unmarked comparison and the scalar direction estimate of [P, lines 635–640](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L635). One may equivalently leave that correction in the unperturbed input and separate it at the next comparison below.

**Common lifted data.** It remains to compare the quotient raw formula at the projected data with the projected cover formula. Put the output root at the lift of a charged label. Keep the determining sizes of the old records before projection as well as the new joining neighbourhoods, power kernels, decision collars and reflected tails. The proof of [I, lines 3062–3065](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3062) retains a positive exponential on their total sizes. A point label just requires its root and a connecting path, paid in the same count. The shorter records agree on an injective ball. Terms whose arguments meet the wrong translate, including any term in which distinct failure labels become identical, have size at least $c_0\ell$ and their absolute sums cost $C e^{-c\ell}$. For P's finite-range change of chord, an image beyond its fold uses the original path as well as the folded image by [P, lines 348–364](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L348). If the radius $R_j$ is comparable to the period, the modified terms already have a tail at that radius with a spare exponent after paying $x\exp(-c R_j)$. A fixed number of extra output terms with the coefficients of the Haar controls has the same local lift comparison by [P, lines 1004–1014](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1004). Their coefficients on the quotient are the projected ones, so their variation costs zero. This proves (7).

For this argument it is important that the raw comparison is made **before** any use of an identity involving the sum of all short and long terms. It compares the absolute series for an integrated logarithm with a unit empty term. The only input whose scalar probability needs the finite-volume comparison is the unmarked one. In particular (7) requires no lower bound on any nonempty failure coefficient.

Applying the first change of Section 2 with its fixed cover assignment gives an error $E_1\le C(E+e^{-c\ell})$ at the enlarged weak rates required for filling, retaining enough price for the second change. The bound on the part of the unmarked rows needed in (6) follows from the same unmarked comparison with the enlarged outgoing price. A pure error can acquire a mark in (5), so one must include this term before restricting to $P_+$.

## 4. The packing operation with prescribed factors

At this step omit the terms without path slots by factoring out their exponential. They are carried unchanged, including point-only terms. For each new slot $b$ let $D_b$ be its full set of children. Use the cover numbers $\alpha_b$ and $\beta_{bc}$ of [I, line 3327](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327), determined on the pure path history at the identity. On a subset $Y$ of bins put
$$
 d_Y=\prod_{b\in Y}\alpha_b
        \prod_{\substack{b,c\ {\rm adjacent}\\ b,c\in Y}}\beta_{bc},
$$
counting each adjacency once. The notation $d_Y$ is a multiplier of the selected product. For a logarithm $L$ containing only terms with path slots, the packed logarithm is
$$
 \mathcal B_d(L)=
 \log\left(\sum_Y \sigma'_Y d_Y
     [\sigma_{\cup_{b\in Y}D_b}]\exp L\right).
 \tag{8}
$$
The coefficient is contracted in run order. Scalar marks and failures are still variables. The empty term is one. The operations are exact finite operations at fixed diagram and cutoff. The actual Wilson numerator is recovered with these same numerical factors on each complete selection at all depths. The original physical normalisation is restored in Section 5.

Write $L_0$ for the cover input of this packing after its first change. On the quotient the input is $\Pi L_0+D_\Lambda$ with $\|D_\Lambda\|_{\rm fill}\le E_1$ from Section 3. Explicitly take the norm (2) on output cells, on the common enlarged weak chart after the first change, with weight
$$
 \exp(k_{\rm fill}|A_p|+\nu_{\rm fill}|F_p|+\mu_{\rm fill}|D_p|).
$$
Use the old point units until the last rescaling. Here $D_p$ indexes old intervals and $\pi D_p$ their bins. If $|\pi D_p|\leq C_b|A_p|$, take $k_{\rm fill}>(1+C C_b)k_++a_0$ with a further fixed margin for the tree sums and rerooting, and $\mu_{\rm fill}>2 C t_+$ inside the raw slot reserve. The constants $C$ are those in the filling charge below. One can take $a_0$ a sufficiently small fixed fraction of the spare support exponent. Keep $\nu_{\rm fill}$ above the stored $\lambda x'$ by the cost of the remaining assignments with slack. The price allocation of Section 2 puts the switch on only one side of this choice. These are finite relative enlargements for the support weights and the weak charts. In particular the estimate below does not require a fixed slot price to pay for the entire support of a long run.

**No error from pure projection at packing.** On the single chosen diagram the occupied indices of the old and new path polynomials are the same on the two arrays. Restriction of marked functions to repeated fields and substitution $u_p\mapsto u_{[p]}$ are multiplicative on these anchored entries. There is no sum over translated copies of a point-free scalar vacuum, which was factored out. In particular the actual slot indices are kept even when two physical links are identified. A product with an identified repeated failure is zero on both sides. Use first finite sums, then absolute convergence of each coefficient. With the cover factors,
$$
 \mathcal B_d(\Pi L_0)=\Pi\mathcal B_d(L_0)
 \tag{9}
$$
as slot polynomials, with their common connected expansion. The same projected copies of the numerical records, including their support data, are used on both sides. There is no derivative of $d_Y$ and no estimate obtained by multiplying its absolute bound over the entire path.

**The small additional list.** We prove
$$
 \|\mathcal B_d(\Pi L_0+D_\Lambda)-\mathcal B_d(\Pi L_0)\|_{+}
        \leq C E_1
 \tag{10}
$$
for $E_1$ sufficiently small. Here $+$ is the enlarged weak output norm before the last repair. Work on the radius appropriate to the weakest output and use the actual reference fills, evaluated on repeated data. Subsets of old path indices disjoint from the selected perturbations are filled on each occupied bin, with arbitrary gaps. Cutting a reference run costs a bounded endpoint contribution in the common frame. For an old entry with slot set $D$ the total filling charge is bounded by
$$
 \exp(C k_+|\pi D|+C t_+ |D|)
$$
as in [I, lines 3305–3325](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3305). The support of an enlarged prepacking record contains the owners of the touched bins, with $|\pi D|\le C|A|$ at fixed multiplicity in the output geometry. The spare support exponent and the choice $C t_+<\mu/2$ pay for this factor on the defect. Rerooting from a bin at any of its at most $C_M$ old slots costs a fixed factor. In particular the **charged** incident sum of the extra list is bounded by $C_M E_1$. This estimate uses no vanishing derivative at identity on a short set in the extra list.

Here is a convenient way of obtaining the uniform linear bound rather than a bound for each finite degree of (8) separately. Give every point variable an auxiliary weight $0<\tau<1$, so extraction costs at most $\tau^{-m}$ for $m$ scalar marks. Use the same pure reference for the entire packing. The pure cover perturbations have strict slack in the two component sums of I. The point-bearing perturbations on the cover, charged as above, cost $O(\tau)$ by [P, lines 2593–2597](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2593). Indeed each such term has at least one point label, so its weighted absolute value gains a factor at most $\tau$ relative to the normalised bound before the auxiliary weighting. Projection onto a periodic configuration cannot increase the per-slot sum, and the incident-at-cell bound follows by the given owner counts with a spare exponent. For a single lifted diagram there are no unboundedly many copies of the same old labelled slot. Even at a cell reached by paths from different roots, summing over owners costs at most a constant times $\sum_{n\ge0}(1+n)^4 e^{-c n}$ by the uniform local multiplicity of the projected diagram.

Choose $\tau$ so there is still strict slack in both sums. On a scalar circle $|z|=r_*$ replace the extra list by $zD_\Lambda/E_1$ with $r_*$ a fixed small constant, and omit it if $E_1=0$. The charged extra incidence is at most $C_M r_*$. For the first tree sum use the bound at fixed occupied bin of [I, line 3325](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3325). In detail, for entries meeting $p$ bins with $p\le C|G|$ on their connected support $G$, if the incident sum with an extra $e^{a_0|G|}$ is $\eta$, the height bound $L_{n+1}\leq 2\eta$ follows from $L_n\leq 2\eta$ and $2C\eta<a_0$ by paying $\exp(p L_n)$ for all children. This remains strict by the choices just made. In the second sum expand the fixed corrections to one of the adjacency factors. They have their cover bounds, with at most two otherwise empty reference endpoints per used adjacency. The first component series varies by $O(\tau+r_*)$ in an intermediate incident norm by the first tree bound with slack (distinguish an added factor or integrate the series on a slightly larger circle). There is thus still room for the second tree sum after decreasing the two fixed constants. The per-bin estimates apply also at a distinguished point by rooting at the component through that point and summing its possible attachments. Both sums keep the absolute support costs with an output margin. These operations are those of [I, lines 3323–3329](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3323).

The part independent of the extra list cancels exactly in (10). The bound on the remaining Taylor orders on substituting $z=E_1\le r_*/2$ costs at most
$$
 C \tau^{-m}\sum_{j\ge1}(E_1/r_*)^j
       \le 2 C \tau^{-m} E_1/r_* .
$$
At each root take the circle integral outside the sum of local suprema. The same result follows by a scalar majorant which gives positive degree to every use of the extra list. The empty perturbation case is exact. A factor $M^2$ for a resulting nonshort set, if wanted, is fixed and is absorbed in $C$. The constants in (10) are independent of the number of spectator bins. The point-free scalar and point-only logarithms which were factored out add back unchanged.

Use now the **second** change of Section 2, computed on the cover packed reference. Ordinary terms are translated by the same projected change. The additional ordinary discrepancy is left at the weak level. On mandatory terms (6) gives the remaining bound with the stored failure price. In particular the extra list in (10) is not sent through the strong preparation or the jet extraction of the top reference. Equations (6)–(10) prove (3), including the change of units for the bounded number of scalar labels.

## 5. Iteration and physical normalisation

Let $E_i$ denote the bound (2) on the grid $i$ steps above the final joining grid, in its own point units. The bound for the step into grid $i$ is
$$
 E_i\le C_0 E_{i+1}+C_0 e^{-c N_i}.
$$
The microscopic difference starts at zero. Put $\delta_*$ below each of the fixed input radii, including the allowance $E_1\le r_*/2$ used at (10) (here $E_1$ names the prepacking error only). In a finite backward induction use
$$
 E_i\le C_1\sum_{s\ge0} C_1^s e^{-c_1 M^s N_i}
      \le C_2 e^{-c_2 N_i}.
 \tag{11}
$$
The bounded exceptional ratio is absorbed into the constants. For the last bound take half the exponent on $N_i$ and sum the rest at $N_i\ge1$. Choose the minimum final period large enough to make the resulting bound and the intermediate linear estimates smaller than their radii. This proves that every use of (3) is inside the chosen ball for arbitrary earlier depth. It would be circular to assume the smallness of the input discrepancy at all steps before this induction.

At a scalar grouping, the normalised coefficient operation is a polynomial of bounded degree in rooted factors by [the finite partition identity and bounds (1)–(5)](OPE_REGROUPING.md#1-one-change-of-variables). It is Lipschitz with a fixed constant by replacing one factor at a time. The operations use only marked entries after factoring out the unaffected logarithm. They respect projection by the same argument as (9). The resulting error is at most a fixed constant times the incoming one, with an additional $C e^{-c N_i}$ allowed for associations of supports on different lifts. The new isolated control is computed from the cover result and copied to the quotient. A bounded number of such changes increases the constants in (11) by a fixed factor. The terminal closure contracts only a bounded total number of local intervals. When it turns a mixed coefficient into a scalar one, use the weaker scalar rate reserved for this change. Between changes the same weak norm is returned by (3). The full bound on the cover at each ordinary grid is independent of (11). It uses the isolated scalar estimate and the joint mixed bound in P.

**Which divisor has been used?** At every step the numerical factors applied to a selected bin and its selected adjacencies are those of the cover. Iterating (8) on a complete cycle therefore includes precisely the full product of those cover multipliers. This follows by induction on the preimage of the complete selection. No factor of an unselected bin is retained. Denote the reciprocal product by $D_{K,q}^{\rm cov}(C)$ and the bare reference mean by $m^0_K(C)$. On the full cycle one has
$$
 \frac{\chi_\pi(U(C))}{m^0_K(C)}
  =\frac{D_{K,q}^{\rm cov}(C)}{m^0_K(C)}
           \frac{\chi_\pi(U(C))}{D_{K,q}^{\rm cov}(C)} .
$$
The first factor is a common numerical scalar bounded for sufficiently large $q$ and sufficiently late $K$ at that $q$, by [P, lines 3207–3214](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3207). Take it separately on each complete selection. No ratio of physical partition functions and no estimate on the reciprocal bare mean alone is used. If one instead performed the pure path computation with the quotient factors, its selected physical insertion must first be converted to the same cover divisor as in [P, line 825](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L825). Never apply both conversions. The two procedures agree on the actual selected integrals. Equality of the two prepared logarithm representations is unnecessary.

At the join, (11) and the finite polynomial estimate prove the single-pattern bound, in the notation of [the RG argument, (8)](OPE_RG_FUSION.md#4-comparison-with-the-cover-before-and-after-the-join),
$$
 \|H_{X,\Lambda}-\Pi H_X\|_{\rm weak}
           \le C U e^{-cN}.
 \tag{12}
$$
The cover quantity here is the **entire** grouped coefficient and $U$ is the product of the input units including the fixed closure cost. In particular for an inner group containing a point and a loop we compare their connected entry and the product of the two singles in the same norm. Estimating only the latter would miss a term which can be of the order of the coefficient being sought.

## 6. Adding other cells and a long spectator

One must not assume that a macroscopic spectator fits inside the lifting box used in (7). Separate the restrictions of the logarithm by setting source variables to zero. For each local pattern alone use (1). On the complement, with all local insertions omitted, use the actual quotient construction of P and I with its usual factors. In particular the original convergence hypotheses for a fixed spectator are unchanged. An exterior Wilson word, even one with winding, is kept as a whole cycle of this complement. Use the same unmarked law and apply its adjustments only once. For a new bin take the numerical factors of the family to which its whole cycle belongs. There is no adjacency between cycles.

To verify that this gives a simultaneous construction, consider the common finite quotient and the union of these markings. Initially the logarithm is the sum of the unmarked and the separate marked inputs. At later steps keep also the entries touching at least two different families. The unmarked change and each pure change (4) are exact on the full real array. The compensation (5) is applied to the whole labelled coefficient, including the entries from other families. With the other labels deleted all operations reduce to the stated individual operations. Thus these individual restrictions give the isolated singles just estimated. This argument works for mutually separated reflected copies using the same translated or reflected choices and does not require independence of the random fields in different cells.

We give the estimate on the remaining entries. Write $H_*$ for a lower bound on the distance in output cells between two different groups of owners, allowing a fixed loss for rounding. Use the weaker rates for these cross terms. At the raw step a term already containing the two groups has such a path in its determining data, retained under the projection of owners. A new cross term in the logarithm is connected by the absolute expansion of [I, lines 3048–3059](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3048) with the additional point labels of P. In (5) an attachment and its parent meet at a failure. In (8) different components on disjoint bins factor. A path through one projected bin or an adjacency costs a fixed enlargement, already charged in the two component sums. Thus every remaining cross record contains a connection between the groups. Use the extra output exponent on this connection before going to the stored rate.

For the packing estimate, the reference fills may differ on the local and exterior bins. The estimate of an individual fill is uniform over both families, with the projected local fills evaluated on repeated data. A bin belongs to only one reference family. A perturbation touching several families is inserted in the weak norm as in (10). The sum of all incident pure perturbations at a bin only uses its own family, and the mixed terms have the strict margin obtained by the separation bound. The common estimate of the weak output before using the distance is therefore fixed. The spare exponential gives, in stored units, at most
$$
 C R_0^m e^{-c H_*},
 \tag{13}
$$
where $R_0$ bounds changes of point units per step. Choose $H_*$ sufficiently large for the next strict ball. The estimate is renewed at each step. One can see the induction by assuming the preceding cross data inside the weak ball, performing the two sums with their fixed slack, and extracting the distance only on output. At a regrouping use (1) of the regrouping note with one factor distinguished which reaches the other group. Its presence follows by connectedness of the partition. The fixed path costs and sums of the other factors fit the chosen grouping units. If the two local groups merge, one stops demanding a small factor between them at precisely this step. Their full joint input is then represented by one source.

In this use of (13) one takes incidence at an assigned point or interval of the shrinking pattern. If a spectator winds through many bins, the absolute incident sum already includes the choice of which of those bins it reaches. There is no projection of a winding path to a finite lifted patch and no sum of reciprocal divisors over an unbounded number of its partial selections. Restore its own physical normalisation only on complete selection, by [P, Section 19.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2543). An infinite-volume statement still requires the permitted fixed physical placements and the corresponding volume limits.

For the reflected-array application the inter-copy separation at the join is $H_*\gtrsim b/h_q$. Equations (12)–(13) supply both hypotheses of [the signed-difference argument](OPE_REGROUPING.md#5-distinct-groups-period-copies-and-spectator-paths). Taking a signed selection at each of finitely many cells commutes with the argument, since each label occurs once in the partition formula. In particular, if $l$ steps remain to the cell stop and its unit is $U a_1^l$, the join unit $R^l U a_1^l$ dominates $U$ for $R\ge a_1^{-1}$. The initial estimate in these units is still $C e^{-c B_1 M^l}$. Summation down to the cell stop gives the exponentially small bound in $B_1$ of (9) in the regrouping note. At $l=0$ there is just the bounded closure with its periodic error. All powers of the physical denominator are those of the original probability before shortening.

## 7. What the proof uses

The additional assertion is (3) for the representation (1), **not** a derivative estimate for an arbitrary extension of the strong prepared map of I. On the weak error the only analytic bounds needed are the raw first-variation bound and the bin tree sums with one additional weak list. The point controls are numerical cover choices, the two changes use the exact identity (5), and the divisions are fixed at (8). The old weak identities are used on the cover at the construction of those choices. This avoids assuming that a difference of physical lists, or a list with its long records removed, satisfies the same identities on its own.

The estimates rely on the simultaneous local bounds and chart conventions of P and I, including the positive reserve on marked failure coefficients. The step requiring the most care in a further review is the passage from (7) to (10) at the common weak rates with both changes present. A replacement of these inputs by convergence of fixed physical moments would not justify that step. No uniformity in the number of distinct closure stages or convergence at infinite truncation order is inferred.
