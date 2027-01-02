# Axis permutations and the Wilson loop normalisation

With the component average below, for every signed permutation $s$ and for
$F=W_\chi(C)$ or $F=1$ we have

$$
    N_j[F\circ s](1;\ell_0)=N_j[F](1;\ell_0)\;.
$$

Here $(s_*U)(sb)=U(b)$ on oriented bonds and $F\circ s$ means $F(s_*U)$.
This is the [unmarked criterion in Part T of PR 21](https://github.com/peterpaulovics/4D_Wilson_Loop_RG/blob/6a26a76cd087c1e91b40649e130bd8bbb5178478/drafts/rotation/wilson_rotation.tex#L11926-L12021).
We use one box orientation for the input and output so that the same tree occurs
in the comparison of the backgrounds. A component can disappear from the label
while its weight still enters the density at $\ell_0$.

## The two uses of the box orientation

Write $H$ for the group of signed permutations. Core uses coordinates $rx$ in a box $X$,
with $r\in H$. After applying $s$ the same coordinates are given by $r'=rs^{-1}$,
since $r'sx=rx$. Thus the two trees satisfy

$$
    sG_r(X)=G_{r'}(sX),\qquad sT^r_0(X)=T^{r'}_0(sX)\;.
$$

Indeed the corner, the coordinate order, the first point on each layer and the joining bonds
have identical coordinates in the two descriptions
([Core, 15723–15724](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15723), [15811–15814](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15811)).

The replacement measure $\nu_X$ is the mean of the $\nu_X^r$ over $H$
([Core, 16002–16008](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16002)). The input test $\chi'$ is imposed in the
gauge $V'=1$ on $T^r_0$. It enters $\phi_\Lambda$ and hence both $\Pi_X^\Theta$ and $P_X$
before the replacement measure is applied
([Core, 16197–16209](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16197)). The factor $\chi'(B')$ survives in the integral
over the old field [at 22861](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22861).

The earlier covariance argument in `R_OPERATION.md` (line 1401) includes $\chi'$ in $\nu_X^r$.
In [Core, 15997–16003](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15997) the cut-off in $\nu_X^r$ tests the **new**
field at scale $M_0\varepsilon_n$. The test $\chi'$ reads the **old** field at scale
$\delta'_n$. Averaging the former leaves the orientation of the latter unspecified.
This also affects the reflection argument in [Supplement, 5681](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5681).

## Averaging the whole operation in each component

Use one $r$ for the old field and its replacement, as in the comparison of the backgrounds
([Core, 17388–17402](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17388)). Choose it before the cascade.
Assign a plaquette to the cube containing its least corner in the coordinates $rx$
[at Core, 15165](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15165). A reflection can change the least corner
in fixed coordinates. The threshold still takes the maximum over all corners.
This just partitions the same plaquettes into tests in reflected cubes. The pass
and failure estimates use a bound on every tested plaquette and the existence of
one offending plaquette on failure. Both are unchanged. For the comparison at
a face [in the Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4879), use $rx$ on both meshes.

Write $\mathbf R_X^r$ for the sum of the two terms of
[Core, 16207](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16207) formed with $\bar\nu_X^r$ and $\nu_X^r$.
For a term $\tau$ apply the tests before projecting onto the retained fields. Set

$$
    K_X\tau=\frac{1}{|H|}\sum_{r\in H}
    \left((1-P_X^r)\tau+\mathbf R_X^r\bigl(\Pi_X^{\Theta,r}\tau\bigr)\right)\;.
$$

Keep the three alternatives separate when forming the new labels. Use independent choices
in different components and the same operation on the numerator and denominator. This changes
the prescription in Core.

For fixed $r$, averaging the stage gauge fixings replaces $\Pi_X^{\Theta,r}$ by $P_X^r$
under the integral [as in Core, 16222–16228](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16222). The replacement preserves
mass since $\chi_n(X^{\sim-6})$ is gauge invariant and the two parts integrate it and
its complement against the same probability measure $\nu_X^r$. The argument applies with the dressed insertion by
[Supplement, 1241](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1241). Summing over $r$ thus preserves the original
integrals.

**The exterior test in the first class.** Here $\chi_{n,\Lambda}=1$ wherever the
new small-field tests are nonzero. Indeed [Core, 16341](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16341)
gives every cube test in $X$. For each coarse plaquette choose a cube containing a
corner. Its enlargement contains all four corner blocks. Averaging the tested
minimiser [as at 16335](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16335) bounds the coarse plaquette by
$2(1+\kappa_s)\varepsilon_n$. Thus the new field itself gives an extension and
$\hat U=U_{n,X}(V_n)$ has scaled plaquettes bounded by
$\alpha=2B_3(1+\kappa_s)\varepsilon_n$.

For a fine plaquette in $X\setminus\Omega_n$ take a cube $\square$ of $\mathsf s_n$
containing a corner. This region lies two $\mathsf r_n$ layers inside $X$
[by Core, 15079–15081](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15079). Since
$(L+8)M_2\leq M$, $\square^{\sim4}$ lies in the top layer of the minimal sequence
of $X$ [by 7375](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7375). Apply [Core, 15231–15255](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15231)
with $\nu=0$ and the above $\alpha$. All the smallness conditions hold as
$\varepsilon_n\to0$. In [Core, 15856–15858](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15856) take the cube
minimiser first and $\hat U$ restricted to $\square^{\sim4}$ second. The straight
data is regular with constant $2(1+\kappa_s)\varepsilon_n\leq\varepsilon_\star$,
the top discrepancy is zero and the lower discrepancy is at most $2C_{\rm s}\alpha$
at weighted distance at least $2M_2R_n$. Hence the scaled plaquette of $\hat U$ is
at most $(1+\kappa_s)\varepsilon_n+C\alpha e^{-\delta_2M_2R_n}<2\varepsilon_n$
since $\kappa_s\leq1/4$. Taking the [infimum](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15722) proves the claim.

**The box density enters once.** Write $dH_r$ for product Haar measure off $G_r$
on the slice, $d=\dim\mathfrak g$, $\mathsf B$ for those independent bonds and
$c_X=\#\mathsf B\,(\tfrac d2\log g_n^{-2}-\log\sigma_0)$.
By [Core, 16307–16311](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16307) the replacement density is
$$
    k_X^r\exp\bigl(W_{\rm box}^r+c_X+I_X^r\bigr),\qquad
    W_{\rm box}^r=g_n^{-2}
    \bigl(A(\zeta_X,U_0^r)-A(\zeta_X,U_{n,X}(V_n))\bigr)\;.
$$
The last two terms of [Core, 22612](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22612) already give
$W_{\rm box}^r$ in (K4). In the first class $k_X^r=1$ by
[Core, 16320](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16320). Add $c_X+I_X^r$ to the lumped exponent and
use Haar measure on all the new bonds after the gauge integral. In the second class
the subtraction from the new term's number [at 22756](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22756)
already supplies $+c_X$ in the exponent. Add only $I_X^r$ to the relic term and
leave $k_X^r\,dH_r$ in the measure. Retaining the full $\nu_X^r$ here as suggested by
[Core, 23316](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23316) would repeat the box exponential.
In the notation of [Core, 22771–22775](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22771) the share
$\beta(n,\square)$ is $-c_X$ divided by the number of $\mathsf s_n$ cubes in $X$.

In either class $|I_X^r|\leq C_{14}M^5$ on the complex domain of
[Core, 16028–16034](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16028). For integrable $f_r$ on the disjoint
union of the first-class integration spaces,

$$
    \left|\frac{1}{|H|}\sum_{r\in H}\int f_r\,d\mu_X^r\right|
    \leq \max_{r\in H}\int |f_r|\,d\mu_X^r\;.
$$

For an untreated component the same averaging applies to the integral of $1-P_X^r$
in [Core, 17155–17161](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17155). For the second class the remaining
measure at fixed exterior field is
$$
    \frac{1}{|H|}(1-\chi_n(X^{\sim-6}))\chi_{n,\Lambda}\,
    \Pi_X^{\flat,r}(f)\, k_X^r\,dH_r\,d\mu_X^r(f)\;,
$$
where $\Pi_X^{\flat,r}$ contains only the tests of the old variables left outside
$\mu_X^r$ [at 23237–23239](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23237). The proof at
[Core, 23303–23316](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23303) bounds the old integral uniformly on the support
of the box measure. The support is the same and $\int k_X^r\,dH_r\leq1$.
Applying that bound before summing gives
the same estimate at fixed $r$, with the extra factor $1/|H|$ in its measure.
In particular the mass identity uses the normalised kernel before extracting the
exponential. The bound for the new term uses the measure left afterwards.

Record $r$ on the second-class mark [at Core, 22736](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22736), identically
on all the cubes of that component. Choose its [marked cube](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12667)
first in the coordinates $rx$ of the lifted product of intervals. Changing the lift
translates all coordinates by the same vector. The marked cube is now carried by signed
permutations, including reflections. The estimates using the mark need only one cube
in the region. Its three layers and the additional $\lfloor R_m/8\rfloor+4$ layers
lie in $X^+$, and distinct regions have distinct marks
([Core, 12679](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12679), [16287](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16287)).
The collar in [Core, 22744](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22744) separates whole components, so
gluing preserves the common mark. Agreement on the same neighbourhood determines
the same marked measures. First-class orientations are integrated at birth.

In [Core, 17375–17379](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17375) the untreated contribution is at most
half the incoming bound. Each second-class mark contributes at most $1/(2|H|)$ times
that bound, since the component factor integrates the positive measure once.
Their sum therefore satisfies the original inequality. The same calculation applies
with the history weight [in the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3757), which
is independent of the mark. At a later step the orientation is already in the old
sum. The number of choices at the ordinary step [at 17365](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17365)
is unchanged.

## Change of variables at real fields

We compare the integrals before expanding the exponent or localising the Wilson insertion.
Use the mean transports of [Core, 7547](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L7547). A signed permutation carries
the whole family of paths to the corresponding family. Thus it carries the averages, the axial
representatives of the minimisers and the straight extensions
([Core, 12439–12445](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12439)). It also carries the sets of central bonds,
the cubes, their enlargements and the smallest products of intervals used in the filling
[at 12858](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12858).

In the [step integral](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13117) use $A$ before the boundary change of variables.
On a reversed bond with reference field $V$, inversion of $e^{ig_n A}V$ sends $A$ to
$-\operatorname{Ad}_{V^{-1}}A$. This preserves Lebesgue measure and the norm. The central
bonds are then fixed by the same averaging constraint, by uniqueness of the fluctuation
coordinates. The absolute Jacobian is unchanged since the coordinate maps are conjugated
by these orthogonal maps and the bond permutations and inversions preserve Haar measure.
The gauge fixing uses all points of each block. The plaquette and deviation tests are
unchanged since reversal replaces a relative matrix by a conjugate of its inverse.

One later test [uses the norm of $A'$](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15183). On a bond of the boundary
change put $V=V^{(n)}(b)$, $H_b=\mathbf H^{(n)}(b)$ and $t=\omega_b(A')$. By
[Core, 13180–13195](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13180),

$$
    e^{ig_n A}=e^{ig_n A'}e^{-itH_b}\;.
$$

On reversal $H_b$ becomes $-\operatorname{Ad}_{V^{-1}}H_b$. Inverting the product gives

$$
    A'_{\rm rev}=-\operatorname{Ad}_{V^{-1}e^{itH_b}}A'\;.
$$

Indeed $\rho$ is even and invariant under conjugation, so $t$ is unchanged, and the inverse
coordinate is unique [on this domain](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13224). This proves equality of
the norms. The Jacobian of the boundary change is already included when returning to $A$
[at 13230–13231](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13230).

For the operation, the reduced regions are obtained by enlarging and shrinking unions of
cubes. The successive fields are obtained by restriction and averaging. Hence the regularity,
plaquette and deviation tests in [Core, 15135–15195](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15135) have the same
values on the image fields. The block gauge groups correspond by permutation of sites, so
the Haar averages defining $\bar\theta_j$ agree as well.

Extensions of the exterior field correspond bijectively. This preserves the infimum in
$\chi_{n,\Lambda}$ and carries the unique critical orbit [of Core, 15488](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15488)
to the image orbit. The condition on $G_r$ fixes its representative. The local minimiser,
its Landau representative and the site factors determining $V_0$ are carried by uniqueness
and the block recursion [at 18475–18483](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L18475). Fixing $V'=1$ along
$T_0^r$ now gives the same field in the image coordinates, by recursion from the exterior root.
Thus $\chi'$ agrees, and so does $\chi_{h,1/2}$ since restriction and extension by the identity
commute with $s$. Finally $\zeta_X$ depends only on distance to $X^c$. The change of variables
on the bonds off $G_r$ therefore preserves the box integral, including its normalising
denominator. The same holds after integration over gauge transformations. Consequently

$$
    P_{sX}^{r'}(s_*V)=P_X^r(V),\qquad
    \Pi_{sX}^{\Theta,r'}(s_*V)=\Pi_X^{\Theta,r}(V),\qquad
    s_*\mathbf R_X^r=\mathbf R_{sX}^{r'}s_*\;.
$$

Since $r\mapsto rs^{-1}$ is bijective, $s_*K_X=K_{sX}s_*$ in each of the three alternatives.
At fixed output expand the real integrals backwards, retaining the fields of the preceding
label until all tests on them have been evaluated. In a step, choose the free bonds after
fixing the block field. In a replacement, evaluate the new box density at the prescribed
field and integrate the old variables. The substitutions above identify these integrals
with those at the image output, also on the sets where a test vanishes. At the initial
scale the action and Haar measure are invariant. Thus the histories ending at $(1,\ell_0)$
are permuted, including those in which old components disappeared. This proves the
identity at the start pointwise for the prescription $K_X$.

For the effective action, the additional variables respect the transport in
[Core, 23374](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23374). On the real pairs $I_X^r$ is carried to
$I_{sX}^{r'}$ by the same substitution in the denominator, $c_X$ is unchanged,
and $k_X^r\,dH_r$ is carried to the corresponding slice measure. On the images of
the older terms use [Core, 12449](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12449) for the ordinary step
and [22711](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22711) for the assigned terms. The new summands
belong entirely to the component. Each product of seed measures is therefore
reindexed by the independent bijections $r\mapsto r'$ before forming the cluster
sum. For translations and lifts the coordinates agree up to a translation,
so $r$ stays fixed. The finite sums preserve holomorphy on the separate domains
and continuity in the coupling on the fixed physical supports.

## The two runs

Pair the same $r$ in both runs. For a matched seed take the common measure on the disjoint
union with weight $1/|H|$ and form $\min(p_A^r,p_B^r)$ on each part
([Supplement, 4804–4811](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4804)). This pairs the same trees even
where a test fails. The common and excess integrals are then the means of their counterparts
at fixed $r$. For the integrated functions $f_r$ the [comparison norm](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5191)
satisfies

$$
    D_\theta\left(\frac{1}{|H|}\sum_r f_r\right)
    \leq \frac{1}{|H|}\sum_r D_\theta(f_r)
$$

by taking the mean of the approximants in the infimum. For a pending component pair
equal marks and retain $1/|H|$ in the common measure. For an untreated component
expand the mean of $1-P_X^r$ before taking the minimum, integrating the uniform
choice as an auxiliary variable. In both cases the estimate for a changed child
[at 5358](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5358) has the same probability weight as the
individual estimate.

### The centred action in the box

Put $u_i=g_{n,i}^{-2}$, $D_n=\hat g_n^2|u_A-u_B|$ and $\ell_n=\log\hat g_n^{-2}$.
On the retained comparisons of [Supplement, 4797](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4797), uniformly
in $r$, we claim
$$
    D_\theta(I_X^r)\leq C\ell_n^p D_n+C e^{-c\theta K}
$$
for some fixed $p,c>0$. The pair on the left consists of the two readings of $I_X^r$.
The thresholds and trees agree by [Paper, 3873](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3873).
In particular the independent box logarithms $B$ have common support
$\|B\|_\infty\leq (1+\kappa_s)M_0\varepsilon_n$.

Write $F_i(B)$ for the weighted action of the minimiser at $e^{iB}V_{\Lambda,i}^r$
less its value at $V_{\Lambda,i}^r$, as in [Core, 16047](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16047).
On the real paired readings we first show
$$
    \sup_B|F_A(B)-F_B(B)|\leq C e^{-cK}\;.
$$
Align the exterior fields as in [Supplement, 5115](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5115).
The tree gauge extends the change of frame by its value at the exterior root, so conjugating
$B$ preserves the measure. The exterior discrepancy is $O(e^{-cK})$ by
[Supplement, 5154–5160](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5154). The real top fields have plaquettes
bounded by $2\rho_{0,n}$ by [Core, 23201](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23201). At common exterior data
use the whole A field as extension. The straight data has the same plaquette bound, and
$M^{16}\rho_{0,n}$ and $M^5R_n\rho_{0,n}$ tend to zero. Put the common extension in
the tree gauge [of Core, 15687](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15687). The two critical logarithms
$b_A,b_B$ vanishing on $\mathsf g_\Lambda$ lie in the common ball of strict convexity
[at 15703–15711](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15703). On their segment the plaquette bound is
$O(M^6\rho_{0,n})$ by the bound on the logarithms. Thus the increment estimate
[of Supplement, 4834–4841](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4834) applies to the unweighted
actions $\Phi_i$ on $X$. For $\kappa=\beta_0-\beta\in(0,1)$ it gives
$$
    c\|b_A-b_B\|_2^2
    \leq (\Phi_A-\Phi_B)(b_B)-(\Phi_A-\Phi_B)(b_A)
    \leq C R_n^4 L^{-\kappa n/2}\;.
$$
The first inequality adds strong convexity at the two minima. For the second, the
only varying bonds are the bounded set of free bonds on the top layer, so the
increment bound by [Core, 6947–6950](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6947) and the count of blocks
in that estimate are unchanged. Passing to $G_r$ costs
only the length of a tree in a box of side at most $100M$. For the change of exterior data
on one mesh use [Core, 15490](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15490) on the ball of radius
$\hat g_n^{1/2}$, admissible by Core, 23201. The supremum bound is $C M^6$ times the radius,
so Cauchy's estimate on the half ball gives a uniform Lipschitz bound. Thus the top fields
agree to $O(e^{-cK})$ both at $B$ and at zero.

For either endpoint, its plaquettes are bounded by $C(\rho_{0,n}+\varepsilon_n)$ by
[Core, 15489](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15489) and the bound on $B$. This tends to zero and
satisfies (H2) with $M_{\rm c}$. The change of data on one mesh costs $O(e^{-cK})$ in
the scaled field and first difference on the top layer by
[Core, 6931–6946](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L6931). Indeed straight continuation copies the link
errors, the relative logarithms lie inside the fixed move radius, and the bound at
6938 is linear in their supremum. Pairing opposite sides of a plaquette gives the same
bound for scaled curvature.

It remains to change mesh at equal data. Apply [Supplement, 1749](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1749)
on $X$. It is a product of intervals of grid cubes, so the grid and straight continuation
arguments at [1784–1786](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1784) give the shared layers and the
extra bottom datum with the prescribed average. The period bound is [Paper, 3900](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3900).
Group fine plaquettes of each orientation by the block of their first corner on mesh $a_0$.
Where either weight is nonzero the distance to $X^c$ is at least
$3MR_na_n/2-4a_0$ by [Core, 15992](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L15992). This puts the entire group
in the top layer since its boundary strip has width at most $2(27+L)M_{\rm c}a_{n-1}$.
By [Supplement, 1690–1695](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1690) and the local Hölder and logarithm
estimates [at 1792](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1792), the quantities
$(a_n/a)^2|U(\partial p)-1|$ for $a=a_0,a_0/L$ differ by at most $CL^{-\kappa n}$
within a group. The weights differ by $Ca_0/(MR_na_n)$. The action is half the square
of the unscaled norm. The $L^4$ fine plaquettes cancel the fourth power of the mesh ratio,
so summing over $O(R_n^4L^{4n})$ groups costs $CR_n^4L^{-\kappa n}$. Since $n\geq c_0K$
on the retained intervals and $R_n$ grows at most polynomially in $\log K$, this proves
the claimed real estimate, with a smaller $c$.

Now vary the inverse squared coupling $u$ between $u_A$ and $u_B$ on **one** mesh.
Keep the reference coupling, exterior argument and physical cut-off fixed. Let $m$ be
the number of real coordinates off $G_r$. By [Core, 16041–16063](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16041)
with $d\lambda(B)=\prod_b\bar\chi(\|B(b)\|/(M_0\varepsilon_n))\sigma(B(b))\,dB$,
$$
    I_i(u)=-\log\left(\sigma_0^{-\#\mathsf B}u^{m/2}
                  \int e^{-uF_i(B)}\,d\lambda(B)\right)\;.
$$
Here $\mathsf B$ is the set of independent bonds. On the separate complex domains
the real centre and the displacement of the top data are $O(\rho_{0,n}+\rho_{1,n})$
in plaquette and link norms respectively
([Core, 23190–23194](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23190)). Use
$\varepsilon'=C(\rho_{0,n}+\rho_{1,n}+\varepsilon_n)$ for the base in the proof of
[Core, 16049–16073](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16049). The free extension hypotheses hold since
$R_n\varepsilon'=o(1)$. The linear coefficient is $O(\varepsilon'e^{-3\delta_2MR_n})$
by stationarity of the unweighted action. The Hessian has bounded norm and real part
bounded below by a positive constant, and the cubic remainder is $O(\|B\|_\infty^3)$.
Thus $\sup |F_i|\leq C\hat g_n^2\ell_n^p$. Uniformly in $u\asymp\hat g_n^{-2}$,
the integral and its absolute majorant satisfy
$$
    c u^{-m/2}\leq\left|\int e^{-uF_i}\,d\lambda\right|
    \leq\int |e^{-uF_i}|\,d\lambda\leq C u^{-m/2}\;.
$$
Indeed in $B=u^{-1/2}Y$ the cut-off radius tends to infinity, and on its support the
linear and cubic terms in the exponent are bounded by
$C\ell_n^p(e^{-3\delta_2MR_n}+\hat g_n)=o(1)$. The imaginary part of the Hessian is
$o(1)$ by Core, 16069. The Gaussian tails are uniform since $m$ is bounded in terms of
$M,G$. The logarithm continued from real arguments is therefore bounded. Differentiating
at fixed $B$ gives
$$
    |\partial_u I_i(u)|\leq \frac{m}{2u}+C\sup |F_i|
    \leq C\hat g_n^2\ell_n^p\;.
$$

Split the pair into $(I_A(u_A),I_B(u_A))$ and $(0,I_B(u_B)-I_B(u_A))$.
The first has bounded separate norm and real difference at most
$u_A\sup|F_A-F_B|$ by positivity. The second has separate norm at most
$C\ell_n^p D_n$. Apply $D_\theta\leq M^{1-\theta}R^\theta$ to the first and
$D_\theta\leq 2^\theta M$ to the second [as in the Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5200).
This proves the claim. The first error belongs to the geometric remainder
[at 5282](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5282). Indeed $\theta=\log^{-2}(K+2)$ eventually and
$K^{19/20}(1+\log\log K)\log K=o(\theta K)$, so the error after the history sum is
$O(K^{-p'})$ for every fixed $p'$. The coupling term fits in $\sigma_n$
[at 5251](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5251) by the choice of its logarithmic power.
The box constant $c_X$ changes by at most $CD_n$ since $\#\mathsf B$ is bounded
and $|\log(u_A/u_B)|\leq C D_n$.

In the second class compare the remaining $k_X^r$ at the same physical field $V_n$
on the slice $V_n|_{G_r}=1$.
Where side A contributes to an excess, its exterior admits the extension of
[Core, 23267](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23267) with plaquette bound $5\varepsilon_n$.
If the other exterior test fails, take that difference first
[as at 4832](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L4832). Otherwise apply the free slice comparison
above at the common exterior. On the support of $k_{X,A}^r$ both relative fields
lie on the fixed logarithm chart, since the A logarithms have size at most
$(1+\kappa_s)M_0\varepsilon_n$ and the two representatives differ by $Ce^{-cK}$.
The logarithm is Lipschitz there. Telescoping the cut-offs bounds the change by
$C\#\mathsf B\,e^{-cK}/(\kappa_s M_0\varepsilon_n)$, still exponentially small
since $\hat g_n^{-1}=O(\sqrt{K+1})$. Retain the indicator of the A support.
It has slice mass at most one and implies exactly the same plaquette bound as
$k_{X,A}^r>0$. Thus the second-class estimate above applies to the excess with
this extra small factor [as in the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4140).
Interchange A and B for the other excess.

### The Wilson insertion

Induct on the history, keeping one orientation with each pending component. Initially
there are none. A gauge transformation leaves the orientation fixed. At an ordinary
step the pending variables are real parameters. The gauge at the anchors is fixed
[as in the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L2923), and the exterior endpoint of
every possible root bond belongs to this same set of anchors by
[Core, 12667](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12667). Thus the prescription is unchanged at the step.

In a treatment assign $r$ to the integration variable of the seed, keeping the body,
history and admissibility relation of [Core, 23332](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23332).
The space of each seed is the disjoint union above. The weight on the part $r$ is
$\Pi_X^{\flat,r}\exp\mathsf F_X^r$, including $I_X^r$ for the first class.
Its absolute integral has the same majorant $\tau_\sigma$ by
[Core, 23346](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23346), since the cost uses $|I_X^r|\leq C_{14}M^5$
and the variation uses $2C_{14}M^5$. Separated families still have product measures.
Deleting a separated family leaves all orientations in the retained family fixed.
Thus the locality identity [in the Supplement](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1250) holds on
each part. Applying the quotient identity on the disjoint union uses one denominator
$\Xi$ after summation over the orientations.

For a second-class component the mark is fixed on the label. The whole component
is in the domain of each use. The joining rule [at 1323](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1323)
assigns all such uses to one class. On later treatment the pending fields occur once
in $\lambda_h$ ([Core, 22859](../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22859)), with their old mark fixed
by the history. Only the new treatment chooses a fresh orientation.
All paths to the root stay in the component and have the uniform length bound
[at 1369](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1369). Thus the coefficient estimate
[at 1186](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1186) applies on every marked label.
For each fixed polymer summand the majorant is
$\prod_\sigma\tau_\sigma\prod_Y 3\alpha e^{-\kappa'd_k(Y)}$
[at 1360](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1360), independent of the exterior orientations.
Use the induction bound on the single compatible list [at 1415](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L1415).
The sums over positions and histories therefore use the original majorants.
No supremum is interchanged with a sum.

For paired readings include the common pending orientations in the supremum defining
$M$ and $R$. A restriction keeps the same coordinates. The real substitution
[at 5582](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5582) acts on each part separately and preserves
its counting weight. It uses the same transformation at every occurrence, including
several readings at one pending anchor. Take one approximant on the whole family
[as at 5196](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5196). On an unchanged list its restriction has
both costs bounded by the original costs. Taking the infimum gives coefficient one.
On integration, the two estimates in [the proof at 5218](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5218)
hold with the same $u,v$ on every part since they use the joint suprema.
Summing with the probability weights before taking the infimum preserves both estimates.
Thus the recurrence [at 5567–5575](../Continuum%20Limit%20Manuscripts/BALABAN_SUPPLEMENT.tex#L5567) is unchanged.

## Recovery of the normalisation

For a fixed character and step $1\leq j\leq K-j_q$ let $a_v$ denote the total line
coefficient per traversal and $B(C)$ the corner sum [in the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3386).
On the trivial label every nonempty family of deviations vanishes at the identity.
Thus [the flat value](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4387) is the accumulated
factor times the exponential of the accumulated remainder, and equals
$N_j[W_\chi(C)](1;\ell_0)/N_j[1](1;\ell_0)$ by the common numerator and denominator
construction. The denominator is positive [at 4393](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4393).
On every cover the ratio of consecutive flat values is therefore
$$
    D(C,T)=\exp\bigl(A(C)+B(C)+E(C,T)\bigr),\qquad
    A(C)=\sum_v N_v^{(j-1)}(C)a_v\;.
$$
It is unchanged by signed permutations. The two bounds on $E$
([Paper, 3402](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3402), [3440](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3440))
apply with the same constants on the covers since the component measures lift with the same
orientation on each lifted box. The powers of $L$ defining the covers preserve all grids.

Let $d=L^{K-j+1-q}$ be the length of a level-$q$ bond in traversals and set
$S_v=a_v+a_{-v}$. Take squares of sides $(m+1)d$ and $md$ in a coordinate plane
on a common cover of period greater than $4(m+1)d$. Their corner sums cancel in
the quotient of their ratios, and the remainders tend to zero. Hence
$\exp(d(S_v+S_w))$ is independent of the perpendicular pair $v,w$.
Using an axis perpendicular to two given axes as the common $w$ shows that
$\exp(dS_v)$ is independent of $v$. This uses only the original level and no logarithm.

For a winding loop we also need $\exp(pa_v)$, with $p$ the period in traversals.
On the straight line of length $L^m p$ around the corresponding cover write
$D_m=\exp(L^m p a_v+E_m)$. Both the line and the squares have chord–arc constant two
[by the Paper](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L119). Since the line has isolation
one eighth of its length and the torus margin is one quarter of the period, maximising
$x e^{-cx}$ gives
$$
    |E_m|\leq C\bigl(\mathfrak a_j+(MR_j)^2\bar{\mathfrak e}(g_j)\bigr)<\pi/(L+1)
$$
under the smallness condition [at 3472](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3472).
It is uniform in $m,j$ by [3148](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3148) and
[3515](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3515). Thus the principal logarithm of
$D_{m+1}/D_m^L$ equals $E_{m+1}-LE_m$. Since the ratios are independent of $v$,
the difference of the remainders for any two directions grows by $L$ at every step.
Boundedness forces it to vanish. Hence $\exp(pa_v)$ is independent of $v$.

Pair opposite traversals on each axis. The number of pairs is a multiple of $d$,
and the number left over is a multiple of $p$ by winding. Hence $\exp A(sC)=\exp A(C)$.
For zero winding this already follows from the squares alone. Dilating the loop
and torus together by $L^m$ multiplies $A$ by $L^m$, keeps $B$ fixed, and sends
both remainders to zero. Equality of the flat ratios therefore gives
$\exp B(sC)=\exp B(C)$. Multiplying the step factors and using
[lattice invariance](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4305) gives covariance of the
divided correlations at each cutoff and in the limit, including when the numerator vanishes.

The conclusion concerns the prescription $K_X$. The applications in
[Part M, 6686](https://github.com/peterpaulovics/4D_Wilson_Loop_RG/blob/6a26a76cd087c1e91b40649e130bd8bbb5178478/drafts/rotation/wilson_rotation.tex#L6686)
and [6760](https://github.com/peterpaulovics/4D_Wilson_Loop_RG/blob/6a26a76cd087c1e91b40649e130bd8bbb5178478/drafts/rotation/wilson_rotation.tex#L6760)
use precisely the equality of the full factors for coordinate polygons. The argument leaves
open equality with factors obtained using a fixed input tree and the separate identities
for the logarithmic coefficients in the stronger statement of Part M.
