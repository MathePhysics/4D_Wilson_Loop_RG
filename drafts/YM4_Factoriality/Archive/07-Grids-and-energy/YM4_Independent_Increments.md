# The energy at first order under separate time displacements

Use the actual selected probability on any fixed, finite collection of spatial subcubes with the positive gaps of [the independent reversals](YM4_Separate_Times.md#what-this-proves). An observation $w$ can be an arbitrary bounded joint reading of their zero rows, including cutoff-dependent tables with unbounded rank. Assume finite temporal energy $e(w)$. For a time profile $u$ let $W(hu)$ denote the same joint reading with the links in each cell $i$ taken at time $h u_i$. Work first with integer and dyadic profiles along the compatible subdivisions, taking the Wilson limits at each fixed displacement first. The proof also works on the bounded germs described below.

There is a strengthening of the [energy splitting (13)](YM4_Euclidean_Planes.md#splitting-the-energy-without-differentiating-the-individual-readings). Along any common extraction of the increment Gram entries there are numbers $e_i(w)\ge0$ with $\sum_i e_i(w)=e(w)$ such that
$$
   \lim_{h\downarrow0}\frac1{2h}\,
          \mathbb E_\nu |W(hu)-W(hv)|^2
                       =\sum_i |u_i-v_i|\,e_i(w).                 \tag{1}
$$
In particular the first-order increment at one cell is unchanged by shifting the time arguments at any other cells by bounded multiples of $h$. For $i\ne j$,
$$
  \mathbb E_\nu|W(h e_i+h e_j)-W(h e_i)-W(h e_j)+W(0)|^2=o(h),  \tag{2}
$$
where the $e_i$ within time profiles denote coordinate unit vectors. Equation (2) holds along the whole compatible sequence. The individual limits in (1) are not needed without extraction. The rigidity in (1) comes from the positive time reflection of the entire configuration in addition to its separate infinitesimal reversals.

## The limiting increments

For a common shift at zero profile the squared difference is $O(h)$, and for a shift by $t h$ divided by $2h$ it tends to $|t|e(w)$. The [two reversal estimates (8)–(9)](../10-Time-faces/YM4_Joint_Observations.md#from-oa-to-oa-on-increments), with the extension to the indicated subcubes, give the same statements with any signs on the common shift. They give translation invariance of squared differences under a common addition to both profiles, independently at the different cells. Here are details for the order of this use. Apply the $O(h)$ bound on a change of expectation first to the squared difference, bounded by $4\|w\|_\infty^2$. Independent sign changes and common translations generate independent translations, by composing a common half displacement with its conjugate under reversal of a subset. The times remain in a window of size $O(h)$ for any fixed list of moves. Thus the $O(h)$ bound persists. Coordinate displacements are sums of two signed diagonal displacements, so their squared differences and then all the required squared differences are $O(h)$ by the triangle inequality. The sharper $o(h)$ change now applies at every move. Products of two differences have the same property by Cauchy–Schwarz. This proof takes no derivative of a separate factor in the reading.

On the real Hilbert space of the limiting Gram matrices write
$$
  v(u)=\lim \frac{W(hu)-W(0)}{\sqrt{2h}},\qquad D(u)=\|v(u)\|^2 ,
$$
using Gram notation for the limit. We have commuting orthogonal shifts $S_u$ and a simultaneous time reflection $J$ with
$$
   v(u+w)=v(u)+S_u v(w),\qquad Jv(u)=v(-u),\qquad JS_u=S_{-u}J .
$$
Indeed $S_u$ translates both endpoints of every difference, preserving the Gram entries. The function $D$ is invariant under all coordinate sign changes. Also $D(t\mathbf1)=|t|e(w)$ and $D(nu)\le C_u n e(w)$ at positive integers $n$ by the same fixed sum of signed diagonal displacements. The bound for the latter uses the limiting diagonal formula separately at each $n$.

## Reflection eliminates mixed increments

Let $\mathcal V_+$ be the span of $v(u)$ for $u_i\ge0$ for all $i$. On this space $(\zeta,J\zeta)\ge0$ by the original Wilson time reflection. For complex readings use the real scalar product and $J$ acting by reversal of the arguments, with the conjugation supplied by the scalar product. All the positive profiles in a finite Gram sum lie in the upper time half, including the shared zero row. Equivalently one may move them slightly into that half and then take the limiting displacement back to zero using the diagonal norm formula.

In the reflection quotient denote the positive shifts by $T_u$ and the class of a vector by brackets. They are symmetric contractions. Indeed they preserve $\mathcal V_+$, and
$$
              \|[S_u\zeta]\|^2
                   \le \|[\zeta]\|\,\|[S_{2u}\zeta]\| .
$$
Iteration uses $\|[S_{2^j u}\zeta]\|\le\|\zeta\|$, including the case of null vectors. Positivity follows by halving $u$.

The reflected square of $v(t\mathbf1)$ for $t\ge0$ is
$$
         D(t\mathbf1)-\tfrac12 D(2t\mathbf1)=0 .
$$
For any positive profile $u$ choose $t$ with $w'=t\mathbf1-u\ge0$. The two orders of the cocycle in the quotient give
$$
    [v(u)]=-T_u[v(w')],\qquad [v(w')]=-T_{w'}[v(u)] .
$$
Hence $T_u T_{w'}[v(u)]=[v(u)]$. Since both operators are commuting positive contractions, each fixes that vector. The cocycle gives $[v(nu)]=n[v(u)]$. Its norm squared is at most $D(nu)\le C_u n e(w)$. Sending $n$ to infinity shows $[v(u)]=0$ for every positive profile.

For two such profiles we obtain
$$
       0=(v(u),Jv(w'))=\tfrac12\{D(u)+D(w')-D(u+w')\}.
$$
Additivity on the positive orthant, sign invariance and the diagonal formula prove (1). For (2) use (1) on the six pair distances of the four corners. The result is zero in every Gram extraction. More generally an increment shifting $i$ alone has the same limit after any change of the other coordinates of the profile. The squared norm of the difference is the same four-corner expression.

For a family of readings on the same collection, including ones using only some sites, use the common Gram limit and apply (1) to their finite real linear combinations. For the increment $v(e_i)$ of any one reading, $S_{e_j}$ fixes it for $j\ne i$. Its projection onto the $S_{e_i}$-fixed space is zero by the estimate $\|v(n e_i)\|^2=n e_i(w)$. Thus increments at different cells are orthogonal **even for different joint readings**. Their diagonal increments are the sums of their respective single-cell increments. The construction permits a further finite subdivision with positive gaps for all readings, adding the smaller contributions within each original group.

For a bounded element of the [measured germ](YM4_Separate_Times.md#recovering-separate-symmetries-and-using-the-increments) use the separately symmetric bounded representatives in windows of width $O(h^2)$ there, with ordinary second-norm error $o(\sqrt h)$. The argument on squared differences uses the same controls. For reflection positivity put all profiles first at an additional displacement $\epsilon h\mathbf1$ with $\epsilon>0$ dyadic. This clears those windows. The error in the limiting vectors is at most $2\sqrt{\epsilon e(w)}$ by the diagonal formula and translation invariance of differences. Send $\epsilon$ to zero. This avoids requiring a literal zero-row reading of the germ.

The result identifies the cell in which the time argument is differentiated. Its increment may still have coefficients depending on the other cells. In particular (2) concerns shifts of order $h$, and does not justify freezing the other arguments for a fixed macroscopic time or imposing a spatial support property on the row value of an arbitrary Hermitian kernel.

## An orthogonal decomposition for arbitrary separated spatial sets

There is a different construction of single-site contributions which uses [the RG comparison of entire histories and continuous germs (12)–(15)](../../Working/YM4_History_RG.md#separated-sets-of-arbitrary-shape). It permits any finite collection of disjoint compact spatial sets $E_1,\ldots,E_m$ at positive mutual distances. In particular a site may surround another one. For each subset $I$ use all finite-energy readings in the continuous germ of the union of its sites. On any finite family of such readings the real energy Gram matrix splits as
$$
                e(f,g)=\sum_{j=1}^m e_j(f,g),\qquad e_j\ge0 ,
      \qquad e_j(f,f)=0\quad\text{if }j\notin I(f).              \tag{3}
$$
The last condition uses the sites of any available presentation of $f$, with the conditions imposed simultaneously. The positive forms need not be chosen afresh for each pair. This statement allows arbitrary unbounded readings of finite energy. The proof will give orthogonal projections acting on the actual vectors of temporal increments.

### Revealing the sites in one time interval

By (14) of the RG calculation, each bounded $f$ in the assertion is an ordinary measurable function of the separate continuous site variables. Use a countable list at each site sufficient for all the presentations under consideration. Include their translates on the common countable time mesh of $[0,b]$. Denote the joint trajectory law by $\nu$ and the product of the individual site trajectory laws by $\mu$. Then
$$
                         \nu\ll\mu .                            \tag{4}
$$
Indeed the uniform absolute continuity after (12) of that calculation applies on fixed separated spatial enlargements over this whole time interval. It passes first to finite cylinder events by bounded approximation in the separate marginals, then to the generated sigma field. The modulus is independent of the number of observed times, since the entire interval was used in (12). One may work on countable products of standard Borel spaces. The choices of versions of $f$ on product-null sets will be immaterial. Extend a bounded $f$ by a bounded Borel function of its own sites also outside the support of its true marginal. Under $\mu$ the translated function is still continuous in second norm. This follows by product approximation and stationarity from the continuity of the individual site readings.

Let $h=b/n$ and $Z_k=f_{(k+1)h}-f_{kh}$ for $0\le k<n$. On the actual probability space let $\mathcal D_{k,0}$ read all the sites through $kh$. For $j=1,\ldots,m$ enlarge by revealing the data of the $j$th site through $(k+1)h$, in a fixed order, obtaining $\mathcal D_{k,j}$. Thus $\mathcal D_{k,m}=\mathcal D_{k+1,0}$. One may use all mesh times up to the indicated instants. Define the orthogonal difference
$$
       Z_{k,j}=\mathbb E_\nu[Z_k\mid\mathcal D_{k,j}]
                       -\mathbb E_\nu[Z_k\mid\mathcal D_{k,j-1}] .
$$
The initial predictions have total squared norm at most $n\|(1-T_h)f\|^2=o(1)$ by the Markov identity for the full row past and the spectral theorem. Here the continuous terms of the germs are row functions. The final prediction is $Z_k$. Moreover $\sum_k|Z_k|^2$ is uniformly integrable by [the temporal calculation](YM4_Increment_Matrix.md#the-temporal-calculation) and its form approximation. We prove
$$
             j\notin I(f)\quad\Longrightarrow\quad
                          \sum_k\|Z_{k,j}\|_2^2\longrightarrow0 . \tag{5}
$$
Although the site does not occur in $f$, its new observations can predict changes at the other sites in the correlated law. Thus (5) needs an estimate.

### Changing the probability law

Write $L=d\nu/d\mu$ and $L_{\mathcal A}=\mathbb E_\mu[L\mid\mathcal A]$. In one time interval denote by $A$ the information just before site $j$ is revealed, by $B$ the new information at that site, and by $C$ the remaining information to be revealed. Concatenation denotes joining. Under $\mu$, $B$ and $C$ are independent conditional on $A$, and $Z_k$ is measurable on $AC$. In particular, computing the two conditional means by their densities gives
$$
  \mathbb E_\nu|Z_{k,j}|^2\le
  8\,\mathbb E_\mu |Z_k|^2
       \left\{(\sqrt{L_{ABC}}-\sqrt{L_{AC}})^2
             +\frac{L_{AC}}{L_A}(\sqrt{L_{AB}}-\sqrt{L_A})^2
       \right\}.                                               \tag{6}
$$
Use zero on null denominators. To check this, the two densities in the conditional $C$ integral are $L_{ABC}/L_{AB}$ and $L_{AC}/L_A$. Write their difference as the product of the difference and sum of their square roots. The integrated square of the sum is at most four. Multiply the estimate by $L_{AB}$ and use the triangle inequality through $\sqrt{L_{AC}}$ before squaring.

One may restrict (6) to $\delta\le L_A,L_{AC}\le M$ at arbitrarily small total error, for $\delta$ small and $M$ large. Indeed conditional integration in $B$ bounds each brace term in expectation given $AC$ by $2 L_{AC}$. For either $A$ or $AC$ the corresponding sigma fields are nested over the successive $k$. The probability under $\nu$ that the density ever goes below $\delta$ is at most $\delta$, by integrating the stopped density. The probability under $\mu$ of exceeding $M$ is at most $1/M$ by the same argument, hence small under $\nu$ by (4). Use uniform integrability of $\sum|Z_k|^2$ for the removed parts.

On the retained sets the ratio in the second term is bounded by $M/\delta$. It suffices to consider each of the two martingale steps $(D,D')=(AC,ABC)$ and $(A,AB)$ separately. In each family $D\subset D'$ and these pairs are disjointly ordered in the filtration over $k$. Put $L^{(N)}=\min(L,N)$ and $R=L-L^{(N)}$. Where $L_D\ge\delta$,
$$
   (\sqrt{L_{D'}}-\sqrt{L_D})^2
      \le 2\delta^{-1}|L^{(N)}_{D'}-L^{(N)}_D|^2+
                         2(\sqrt{R_{D'}}-\sqrt{R_D})^2 .
$$
This follows by dividing the two parts of the density difference by $\sqrt{L_{D'}}+\sqrt{L_D}$. For the second term use
$$
 \sum_k \mathbb E_\mu
    1_{\{L_D\le M\}}(\sqrt{R_{D'}}-\sqrt{R_D})^2
       \le 2\sqrt M\sum_k
              \mathbb E_\mu(\sqrt{R_D}-\sqrt{R_{D'}})
       \le 2\sqrt{M\,\mathbb E_\mu R}.
$$
Indeed condition on $D$ and use concavity of the square root. This pays for the unbounded density using only the fixed bound on $Z_k$ and first integrability of $L$.

Finally approximate $L^{(N)}$ in product second norm by a finite sum of products of bounded functions of individual site trajectories. The sum of the squared martingale difference errors over $k$ is bounded by the squared approximation error by orthogonality. For a single product, $L^{(N)}_{D'}-L^{(N)}_D$ in this calculation is replaced by the martingale difference in site $j$ alone times bounded quantities on other sites. The difference in site $j$ is independent under $\mu$ of **the whole** $Z_k$ and its squared norms sum to a bounded number. Its weighted squared sum is therefore at most a constant times $\sup_k\mathbb E_\mu|Z_k|^2=o(1)$, using the product continuity established above. This proves (5), taking the mesh limit with the finite approximation fixed, then removing the approximation, $N$ and the density restrictions. No entropy bound on $L$ and no lower bound on the likelihood have been used.

Take one common Hilbert limit of the vectors $(Z_{k,j})_{k<n}/\sqrt{2b}$. Orthogonality, the negligible initial prediction and (5) give (3). Real and imaginary parts or complex polarisation give the corresponding complex assertion. Radial clipping and the form-norm convergence of the discarded part give the result for unbounded finite-energy functions by using the same site filtration for the clips. One may include countably many columns before choosing the site variables. This is a statement about observations in continuous germs.

### A site missing from the support, even without a joint presentation

In (5) it is enough that $f$ be a finite-energy continuous germ reading on **any** compact spatial set a positive distance from the $j$th site. It need not be measured by the other sites of the filtration. It can use all the links between them. In fact the other observations through their assigned times can be replaced by any growing family of data on a fixed separated space-time region.

Use just two trajectory groups for the reference law in (4). The first contains all the data of the $j$th site. The second contains all the other data, including the trajectory of $f$. No independence within this second group is needed. In (6) take $C$ to add the **entire second trajectory**, including all its future values. The field $A$ uses the past of the first group and the specified portion of the second, and $B$ advances the first group. Thus $Z_k$ is measurable on $AC$, the required independence holds under $\mu$, and the two families of martingale steps are still ordered. For $(AC,ABC)$ this is because the entire second trajectory is retained at every step. For $(A,AB)$ it is the original filtration. Products approximating $L^{(N)}$ now have just two factors. The first factor contributes the martingale difference and the second factor stays bounded. Moreover the second marginal is the actual law of $f$, giving $\mathbb E_\mu|Z_k|^2=O(h)$ directly. This proves the assertion.

Consequently, for an arbitrary finite or countable family of finite-energy compact germ readings one can use **one** collection of orthogonal innovation projections for a fixed finite set of separated observation sites. Each projection kills all the columns whose supports miss its site with positive clearance. If a column is not determined by the collection, its residual after these projections is retained. The proof allows earlier disclosed sites to meet its support.

## The missing-site estimate without first moments of energy

In the last version of (5) the following stronger assertion holds. In the two trajectory groups let $Z_k$ be **any** variables of the second group, allowed to change with the subdivision and $k$, with
$$
              |Z_k|\le1,\qquad \sup_k\mathbb E_\nu|Z_k|^2\to0 .
$$
Then
$$
       \boxed{\displaystyle
         \sum_k\|\mathbb E_\nu[Z_k\mid AB]
                       -\mathbb E_\nu[Z_k\mid A]\|_2^2\to0 .}   \tag{7}
$$
Here $A$ consists of the first group through the start of the step and the earlier disclosed second-group data. The first group through the end of the step is revealed in $B$. The earlier second-group fields grow with $k$, and can otherwise be arbitrary. In particular (7) applies to the increments of **every bounded temporally continuous** reading on the separated second group. Their summed squared norms are allowed to diverge. One can use a common sequence of increasing finite observation families by including their countably many variables at the outset.

Use (6) with $AC$ containing the full second group as above. We give the extra argument because first-norm convergence of the individual increments does not justify deleting a bad event from their summed squares. The input in addition to (4) is [the entropy estimate (17)](../../Working/YM4_History_RG.md#entropy-of-separated-histories) for the two trajectories.

For either ordered family of filtration steps $D\subset D'$ let $x=L_{D'}$, $y=L_D$. For $\epsilon>0$ put
$$
    \Phi_\epsilon(u)=u\log u-(u+\epsilon)\log(u+\epsilon),
                    \qquad 0\log0=0 .
$$
This function is convex, with $\Phi_\epsilon''(u)=\epsilon/(u(u+\epsilon))$. For $0<y\le\epsilon$,
$$
  (\sqrt x-\sqrt y)^2\le
    C\big(\Phi_\epsilon(x)-\Phi_\epsilon(y)
                       -\Phi_\epsilon'(y)(x-y)\big).             \tag{8}
$$
For $x\le4y$ use $\Phi_\epsilon''(u)\ge1/(5u)$ between the two values and the inequality $x\log(x/y)-x+y\ge(\sqrt x-\sqrt y)^2$. For $x>4y$ integrate $(x-u)\Phi_\epsilon''(u)$ over $[y,2y]$, giving a numerical multiple of $x$. For $y=0$ one has $x=0$ conditionally almost surely. Summing the conditional Bregman differences over $k$ gives at most $\mathbb E_\mu\Phi_\epsilon(L)-\Phi_\epsilon(1)$, tending to zero by integrability. The conditional linear term vanishes, first on $y$ bounded away from zero and then by monotonicity of the nonnegative conditional differences. Thus the total cost on $y\le\epsilon$ goes to zero uniformly in the mesh. For the second term of (6) the weight after conditioning in $B$ and $C$ is $\mathbb E_\nu[|Z_k|^2\mid A]\le1$ in the $AB$ step.

On $y>\epsilon$ use the truncation inequality before (7) with $\delta=\epsilon$. For $R=(L-N)_+$ the unweighted sum of the squared differences of $\sqrt{R_D}$ now costs at most
$$
             \mathbb E_\mu R\log R-(\mathbb E_\mu R)
                                             \log(\mathbb E_\mu R)
                           \longrightarrow0 .
$$
Indeed apply the preceding square-root inequality with the convex function $u\log u$ and telescope. Convergence follows from finite entropy. In the second term of (6) use the same bounded conditional weight, so no upper cutoff on $L_D$ is needed.

For the remaining bounded density approximate in product second norm by finite sums of bounded products as before. For the first term of (6) the product estimate is unchanged, because the whole second marginal is the same under $\nu$ and $\mu$. For the second term of (6) it remains to treat a product with first-group factor $\alpha$. Write $q_k$ for the first-group conditional variance of its martingale increment on that step, given its own past. It is a function only of the first trajectory. The remaining sum is bounded, up to the fixed second factor and truncation constants, by
$$
    \sum_k \mathbb E_\mu
       \left[1_{\{L_A>\epsilon\}} q_k
                           \mathbb E_\nu[|Z_k|^2\mid A]\right]
         \le \epsilon^{-1}\sum_k \mathbb E_\nu[q_k |Z_k|^2].
$$
The sums $\sum q_k$ have bounded second moments under their first marginal, uniformly in the subdivision. Indeed the conditional expectation of every remaining sum is bounded by $4\|\alpha\|_\infty^2$ by martingale orthogonality, and each individual summand has that bound. Expand the square and condition the later terms. Discarding $\{L>M\}$ on the right therefore costs $o_M(1)$ uniformly by Cauchy–Schwarz in $\nu$. On its complement the sum is bounded by $M\sup_k\mathbb E_\mu|Z_k|^2\sum_k\mathbb E_\mu q_k$ using independence. This tends to zero at fixed $M$. Removing the finite approximations in order proves (7).

For a fixed finite set of observed sites the consequence for a bounded continuous joint $w$ is particularly simple. Even without finite energy, over a fixed time length $b$ the total squared projection onto the omitted sites tends to zero. For the remaining initial prediction the bound is still $n\|(1-T_h)w\|^2$. By the spectral theorem this is exactly $n$ times the initial quantity $\gamma_h$ in [the finite-interval comparison](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides), with $h$ in place of $d$. This last term cannot be set to zero for a general continuous input.

## Both finite-interval correlations on the active sites

For the signed pairing one can remove that initial prediction without a first moment. Suppose $w=V_0(a)$ is a bounded continuous reading on a subcollection $I$ of the separated sites, with all its determining variables in the observed trajectories. For any $G\in\operatorname{Dom}H$ write $Z_k(G)=V_{(k+1)h}G-V_{kh}G$ with the usual row embedding understood. Denote by $\Pi_{k,j}$ the difference of the two conditional projections used to define $Z_{k,j}$. Then
$$
     \langle a,H G\rangle=
              \lim_{h\downarrow0}\frac1{2b}
                \sum_{k<n}\sum_{j\in I}
                 \langle \Pi_{k,j} Z_k,\Pi_{k,j} Z_k(G)\rangle . \tag{9}
$$
There is no requirement that $G$ be measured by the sites. Use the full sum of increment pairings first, giving $h^{-1}\langle a,(1-T_h)G\rangle$. The projection beyond the last observation kills $Z_k$. The initial projected part in the pairing costs at most
$$
            (2h)^{-1}\|(1-T_h)a\|\,\|(1-T_h)G\|
                       \le \tfrac12\|(1-T_h)a\|\|HG\|\to0 .
$$
This uses the Markov conditioning on the full past before restricting to any observed past. On omitted sites use (7) and the bounded squared sum of the increments of $G$, at most $2b\|H^{1/2}G\|^2$. The number of sites is fixed through this vanishing limit. This proves (9), without interchanging a limit with any individual signed site term.

In particular the two sides of [the original selected current comparison (A)](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides) have exactly (9) as their real parts, on the **same** projections, for the choices
$$
          G_{\ell,y}=\frac{T_{2\ell}(1-T_\ell)^2}{H}\,U_y a ,
           \qquad G_d=\frac{(1-T_d)^2}{H}\,a .                   \tag{10}
$$
Assign value zero at zero energy. Both functions of $H$ and their products by $H$ are bounded. In particular $\|H^{1/2}G_d\|^2\le d\,\gamma_d$ and $\|H G_d\|^2\le\gamma_d$. The same energy bound with $\ell C_\ell$ holds for $G_{\ell,y}$ in the notation of (A). Thus the possibly divergent first energy moment of $a$ itself has disappeared from the identity. Each total in (9) has a finite limit, but positivity of each individual pairing with the two different columns in (10) has not been used or established.

## A finite time inequality with just the information shared across the partition

Here the time step need not tend to zero. Take $N$ spatial translates $w_x$ of a bounded continuous row reading $w$, measured on subsets $I_x$ of one common family of separated sites. Use the same ordered disclosures for every translate. Put $\bar w=N^{-1}\sum_x w_x$,
$$
       \theta=\frac{1}{N}\max_j\#\{x:j\in I_x\},\qquad
             \delta_t(f)=\langle f,(1-T_t)f\rangle .
$$
Let $I_x^{\rm traj}$ denote the mutual information of the site trajectories on $I_x$ and on its complement in $[0,b]$. The sites may be measured only at the specified mesh times. With $h=b/n$ define
$$
       R_h=\frac1N\sum_x\sum_{k<n}\sum_{j\notin I_x}
                                  \|\Pi_{k,j} Z_k(w_x)\|_2^2.
$$
Then
$$
   \boxed{\displaystyle
       \sqrt{\delta_{2h}(\bar w)}
              \le \sqrt{2\theta\,\delta_h(w)}
                               +\sqrt{(h/b)R_h},\qquad
       R_h\le 8\|w\|_\infty^2\,\frac1N\sum_x I_x^{\rm traj}.}     \tag{11}
$$
For fixed sites and translations $R_h\to0$ without a first energy moment, by (7).

For the first bound the squared length of the vector of all new disclosures for $\bar w$ is at least
$$
        n\big(2\delta_h(\bar w)-\|(1-T_h)\bar w\|^2\big)
                                   = n\delta_{2h}(\bar w).
$$
Here the past prediction is bounded by conditioning on the entire row past. This retains the initial term that could not be discarded at infinite first moment. At each site apply Cauchy–Schwarz over the active translates and sum their squared norms, using orthogonality of the disclosure differences. After averaging, their norm costs at most $\sqrt{2n\theta\,\delta_h(w)}$. The omitted terms have norm at most $\sqrt{R_h}$ by convexity. This proves the first inequality.

For a fixed $x$ let $Y$ be its entire active trajectory. Each $Z_k(w_x)$ is a bounded function of $Y$. For an inactive disclosure $B$ with previous data $A$, the conditional probability bound $\|\pi-\rho\|_1^2\le2D_{\rm KL}(\pi\Vert\rho)$ applied to the two conditional laws of $Y$ gives
$$
       \|\Pi_{k,j}Z_k(w_x)\|_2^2
                         \le 8\|w\|_\infty^2 I(B;Y\mid A).
$$
Writing $A$ as the earlier inactive data $A_0$ and the already revealed part $A_1$ of $Y$, the information chain rule gives
$$
      I(B;Y\mid A)= I(B;Y\mid A_0)-I(B;A_1\mid A_0).
$$
Enlarging a disclosure by any simultaneously recorded inactive variables is harmless when the whole growing inactive history is used in this chain rule. Sum only over the inactive disclosures in chronological order. Their total costs at most the single mutual information $I_x^{\rm traj}$. This avoids a sum of separate information bounds for every unused cell.

For a spherical grid with spacing comparable to $d$ and $N$ grid translations in a cube of small fixed side proportional to $s$, $d\le s\le R$, the geometric count gives $\theta\le C d/s$ when the sites used by each translate meet its layer of width $O(d)$. The group of translations can be chosen with the Fourier multiplier of its average at least $1/2$ in modulus for $E\le1/s$, by the forward cone. Thus at $h=d$ the mass of $(1-e^{-dE})\,d\mu_w$ on this energy range is at most
$$
               C(d/s)\delta_d(w)+C(d/b)R_d .                    \tag{12}
$$
The first term has the desired finite drop. The argument has removed the possible infinite first moment from both terms. It has not bounded $R_d$ by $C(b/s)\delta_d(w)$ when the spatial grid changes with $d$. The convergence in (7) fixes the separated sets first.

## Increments of an arbitrary joint reading on separated sets

There is a decomposition in the actual increment space, even with the unrestricted scalar coefficients of [the grid projections (11)](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted). Take any finite collection of compact spatial sets at positive mutual distances. At site $i$ retain the trajectory of its continuous germ, on a fixed time interval a little longer on both ends than $[0,b]$. Write $\mathcal K_i$ for the closed span in the increment Hilbert limit of vectors $c B$, with $B$ a vector of uniformly bounded pointwise Euclidean norm measurable on site $i$ alone and $c$ an arbitrary uniformly bounded function of the whole field. The two factors may vary with the time subdivision.

If $v$ is any finite-energy reading of the continuous germ of the union, then
$$
       (v_{(k+1)h}-v_{kh})_{0\le k<b/h}
                        \ \in\ \overline{\sum_i\mathcal K_i}.     \tag{13}
$$
This uses the actual increment vectors, without projecting onto a smaller time filtration. In particular if the sites are strictly inside distinct cells of the grid, every component requiring two or more cells in (11) vanishes. The empty component also vanishes under the spatial continuity hypothesis there. The individual readings making up the germ need not have finite energy, and there is no product-norm hypothesis on $v$.

### A change of path measure for a symmetric Markov process

We give the details of the localisation in energy needed here. Work first with any stationary reversible Markov process $X$ with positive transition operators $Q_s=e^{-sH}$. We use the Hilbert space of continuous rows and the sigma field generated by their time translates. Equivalently work on compatible meshes, with time translations continuous in second norm on this path space by bounded cylinder approximation. Use a bounded row function $f$, and a path weight $0\le C\le1$ with positive integral. Suppose that on every sequence of disjoint consecutive intervals of length $h$ in $[-2b,3b]$,
$$
             \mathbb E[C\textstyle\sum_j|\Delta_j f|^2]\le M .    \tag{14}
$$
Here and below one may enlarge the reference time interval, or shrink the extra margins by fixed factors. There exists a bounded row function $g\ge0$ for which $g,gf$ have finite energy and
$$
       \lim_{\delta\downarrow0}\ \sup_{n}
           \mathbb E[C\,1_{\{\min_{0\le j\le n}g(X_{jb/n})\le\delta\}}]
                         =0 .                                   \tag{15}
$$
Only compatible subdivisions are needed. Controlling a single deterministic time in (15) would not justify restricting the increment vectors.

Set $u_t(x)=\mathbb E[C\mid X_t=x]$ in the stationary row coordinates and
$$
                   g^2=(3b)^{-1}\int_{-b}^{2b} u_t\,dt .
$$
The integrand is continuous in second norm by translating the weight before conditioning. Write $p_j$ for the expectation of $C$ conditioned on the two ends of an interval beginning at $t_j$. The two forward and backward entropy bounds in [the proof of (27)](../../Working/YM4_Two_Row_Currents.md#the-time-reversal-estimate-for-a-tilted-trajectory) bound the sums of the squared distances from $\sqrt{p_j}$ to $\sqrt{u_{t_j}(X_{t_j})}$ and to $\sqrt{u_{t_j+h}(X_{t_j+h})}$ by $C_0\operatorname{Ent}(C)$. The proof there uses only finite-dimensional distributions, by conditioning the tilted measure first on those times. Positivity of $Q_h$ as in that proof gives
$$
 \sum_j\mathbb E|\sqrt{u_{t_j}(X_{t_j+h})}
                      -\sqrt{u_{t_j}(X_{t_j})}|^2
                \le C_1\operatorname{Ent}(C).
$$
Also
$$
 \sum_j\mathbb E[u_{t_j}(X_{t_j})|\Delta_j f|^2]
          \le 2M+8\|f\|_\infty^2\operatorname{Ent}(C)
$$
by comparison with $\sqrt{p_j}$. Integrate the starting grid offset over $[0,h)$ using starts in $[-b,2b]$. This is equivalently a limit of compatible offset averages. The reverse triangle inequality in the time variable for the square root of the average gives
$$
    \mathbb E|\Delta_h g|^2+\mathbb E[g(X_0)^2|\Delta_h f|^2]\le C_2 h .
$$
The bounded product inequality and the spectral theorem give the two form memberships.

### A uniform bound along the path

First use as probability density $D$ a short time average of $C$ divided by $\mathbb E C$, over shifts in $[-r,r]$, $0<r<b$. Then $\mathbb E[D\mid X_t=x]\le K_r g(x)^2$ for $0\le t\le b$ by the definition of $g$. Write $\mathbb E_D$ for expectation under this law. We prove (15) for $D$ at fixed $r$, then let $r\downarrow0$ by first-norm convergence. No uniformity of $K_r$ is needed.

On a subdivision put $g_j=g(X_{jh})$ and for $0<\kappa<1$ set
$$
             L_j=\log\frac{g_{j+1}+\kappa}{g_j+\kappa},
        \qquad B_j=\max(-1,\min(1,L_j)).
$$
Under the reference law write $r_0(X_{jh})$ for the forward conditional mean of $B_j$ and $-r_0(X_{(j+1)h})$ for the backward one. These use the same function by reversibility. For a nonnegative function $Y$ of one step, conditional entropy gives
$$
 \mathbb E_D Y\le d_j^+
      +\mathbb E_D\!\int(e^{Y(X_{jh},y)}-1)\,Q_h(X_{jh},dy) ,
$$
where $d_j^+$ is the expected relative entropy of the next state given the grid past under $D$, relative to the original transition. Use Jensen on the density ratio and $\log s\le s-1$. The sum of the $d_j^+$ is at most $\operatorname{Ent}(D)$. The backward statement holds as well. Conditional integrals can be read as Markov operators throughout.

Apply this inequality to $L_j1_{\{L_j>1\}}$ forwards and to $-L_j1_{\{L_j<-1\}}$ backwards. With $x,y$ denoting the values of $g$ at the two ends, $x^2(e^{L_j}-1)\le C_3(y-x)^2$ on the first set, and the reversed inequality holds on the second. Also $x^2 B_j^2\le C_3(y-x)^2$ and likewise at the other end. Use the entropy bound with $Y=B_j^2$ and the marginal domination by $K_r g^2$. The energy of $g$ now gives a bound independent of $n,\kappa$ on
$$
      \mathbb E_D\sum_j\big(|L_j|1_{\{|L_j|>1\}}+B_j^2\big)
$$
and on the sum of the original conditional second moments of $B_j$ integrated at the starting and ending marginals under $D$.

The sum of the expected absolute errors between the forward conditional means of $B_j$ under $D$ and $r_0(X_{jh})$ is bounded as well. Factor the difference of the two conditional laws through the square roots of their densities. Cauchy–Schwarz in the conditional integral and then in the time index bounds the sum by the square root of the total entropy times the square root of twice the sum of both second moments just bounded. Use the same argument backwards. Subtracting the new conditional means gives forward and backward martingale differences with bounded total second moment. Their maximal partial sums are bounded in first norm by the martingale maximal inequality, also for the backward differences by subtracting tails from the full sum. Adding the two decompositions of $B_j$, the original conditional means telescope to $r_0(X_0)-r_0(X_{kh})$ up to index $k-1$. Each is bounded by one. This proves
$$
       \mathbb E_D\max_{k\le n}|\log(g_k+\kappa)|\le C_r .
$$
The initial value uses the marginal domination and boundedness of $x^2|\log(x+\kappa)|$ on $[0,1]$. Take $\kappa=\delta$ and use the level $|\log(2\delta)|$ to obtain (15). This argument permits jumps and singular energy measures.

### Returning from independent copies

By [the continuous-germ identity (14)](../../Working/YM4_History_RG.md#the-continuous-part-of-a-joint-germ), use a countable list of bounded continuous row coordinates at each site and write the bounded joint reading as $v=f(x_1,\ldots,x_m)$, keeping its bound in the extension to product-null ambiguities. Keep their trajectories on the enlarged fixed interval. The actual law on these trajectories has density $L$ against the product of the marginal trajectory laws by (4). This product is realised by taking independent copies of the **full** selected stationary row process, one per site, then observing the specified coordinates in each copy. The continuous rows are a Markov system by the [stationary transition construction](YM4_Increment_Matrix.md#the-temporal-calculation). Conditional on the initial row all positive translates use its continuous part. The product process has generator the sum of the separate generators. All uses of stationarity and entropy here take place after the ordered limits at fixed finite sets of times.

Apply (14) on the product process with $C=\min(1,L)$. Its left side is bounded by the actual expected sum, at most $10b\,e(v)$ by stationarity and $1-e^{-hE}\le hE$. One may take the trajectory interval of length $5b$ with these margins. The argument works inside any fixed larger interval by reducing the averaging margins in (15). For each $\delta>0$ take a bounded Lipschitz function $\beta_\delta$ vanishing through $\delta/2$ and equal to one from $\delta$ on. The row function $f\beta_\delta(g)$ belongs to the product form domain since it is the product of $gf$ and the bounded Lipschitz function $\beta_\delta(g)/g$ with value zero at zero. Its entire increment vector agrees with the desired one except on the event in (15). That event has arbitrarily small probability also under $L$, because $L\,d\mathbb P\ll C\,d\mathbb P$ for the product probability $\mathbb P$.

In the independent full copies, the increments of $f\beta_\delta(g)$ lie in the closed sum of the individual full-copy spaces. Indeed finite sums of products of bounded form functions are a form core for the tensor sum. Truncate the energies on each factor, approximate by finite tensors there, and approximate each factor in form norm by bounded form functions using short heat averages of bounded functions. The increment error is controlled in vector second norm at every subdivision by the form error. For a product telescope the difference. The one differentiated factor gives an increment vector of bounded expected squared norm with uniformly integrable square by [the temporal estimate](YM4_Increment_Matrix.md#the-temporal-calculation). Clip its vector norm. On a fixed finite time partition replace the undifferentiated factors by their values at the start of each piece. The cost tends to zero as the partition is refined by independence from the differentiated factor and ordinary time continuity. Thus the coefficients are finite sums of single scalar random variables times deterministic interval projections.

We specify how to remove the hidden full-copy variables. First clip the desired vector radially to length $B$. On $L\ge\epsilon$ the exceptional probability in (15) tends to zero also in the independent product for each $\epsilon>0$. Approximate the clipped vector there by the clipped product-form increments and the preceding closed sums. Radial clipping preserves the single-copy sum since its scalar factor can depend on all copies. Project to the joint observed trajectories in the product probability. This contracts second-norm errors also on $L\ge\epsilon$ since $L$ is observed. For an elementary vector $cD$ of norm bounds one with $D$ on one full copy, the projection belongs to the corresponding observed single-site space. Indeed, given all observations, the conditional matrix of $DD^*$ depends only on that site's observations by independence. Retain its first $k$ eigendirections as in the proof of (11) of the grid estimate. Its trace is at most one, so the conditional mean vector of $cD$ perpendicular to these directions has norm at most $1/\sqrt{k+1}$ by conditional Cauchy–Schwarz. The retained unit directions are vectors on the observed site, with bounded coefficients on the whole observation. This proves the assertion, also on the closed sum.

All approximants may again be clipped to length $B$. First restrict to $\epsilon\le L\le K$ for the second-norm transfer, then let $\epsilon$ decrease and $K$ increase. The discarded actual probabilities tend to zero independently of the subdivision. Hence the clipped actual vector belongs to the closed sum in (13). Remove the clip by uniform integrability of the squared norm of the actual increment vector. For unbounded $v$ first use ordinary form truncations. For instance on real values the disjoint derivatives of the clip and residual have nonnegative cross energy by the increment formula, and the clipped energies have lower limit at least $e(v)$ by lower semicontinuity. Thus the residual energy tends to zero. This proves (13).

## Actual joint predictions for a column depending on the whole row

We can remove the final block projections on the approximants in [the response formula (30)–(33)](../../Working/YM4_Two_Row_Currents.md#the-response-to-every-joint-reading-of-separated-regions). In particular the following conclusion needs **no spatial measurability of the input**.

Take a finite collection of pairwise positively separated compact spatial sets, and let $\mathcal D_{s,t}$ contain all joint readings of the link histories on these sets over $[s,t]$. The spaces $\mathcal K_i$ in (13) may now use all of site $i$'s own trajectory, with the same extra time margins. For any finite-energy physical $v$ put
$$
     Y_{s,t}=\mathbb E_\nu[v_t-v_s\mid\mathcal D_{s,t}].
$$
Then in the actual increment Hilbert limit,
$$
              (Y_{kh,(k+1)h})_{k<b/h}
                           \ \in\ \overline{\sum_i\mathcal K_i}.   \tag{16}
$$
The result holds for the indicated entire raw records. It also holds for the joins of separate smaller site records compatible under restriction, translation and reversal, for instance all the admitted sharp observations at all compatible times on the respective sites. The Wilson limits always precede temporal refinement.

### Recovering an additive process from the predictions

Let $q_h=h^{-1}\mathbb E|Y_{0,h}|^2$. Then $q_h$ has a limit $q$ at zero. There is a unique stationary system of additive increments $S_{s,t}$ in the observation fields, odd under interval reversal, with
$$
      \mathbb E|S_{0,t}|^2\le qt,\qquad
           \mathbb E|S_{0,t}-Y_{0,t}|^2=o(t).                    \tag{17}
$$
Throughout, stationarity means the increments are translates on the same trajectory probability. Use real parts separately. The argument applies to the completed record fields before using separation.

Indeed group $m$ blocks of length $h$ up to $T=mh$. By the [negative correlations (18)](../../Working/YM4_Two_Row_Currents.md#from-a-single-step-to-a-physical-interval) the squared norm of the sum of their predictions is at most $Tq_h$. Its pairing with $v_T-v_0$, divided by $T$, differs from $q_h$ by at most
$$
                  \sqrt{2q_h}\|(1-T_T)H^{1/2}v\|.
$$
Here $T_T=e^{-TH}$, and the comparison is the same two-end conditioning with the average of the $m$ heat powers. In that pairing one may replace the endpoint difference by its prediction on the whole interval. For fixed $T$ and $m=\lfloor T/h\rfloor$ the unused length costs $o(1)$ as $h\to0$ by the increment bound. Hence
$$
        \limsup_{h\downarrow0}\sqrt{q_h}
                \le \sqrt{q_T}+\sqrt2\|(1-T_T)H^{1/2}v\| .
$$
Take the lower limit in $T$ to prove convergence. Use refining meshes eventually containing each prescribed endpoint in the countable compatible group. Take simultaneous weak limits of the sums on each interval. They are additive, stationary, measurable and odd. The same pairing estimate and $q_T\to q$ give (17) by expanding the square. Two candidates differ by an additive odd process with squared norm $o(t)$, which vanishes on every interval by subdivision and the negative correlations. This proves existence and uniqueness.

For the unrestricted joint readings the $Y_{s,t}$ belong to the completed join of the separate trajectory fields over $[s,t]$. Indeed use a bounded restart spectator beyond the time ends. The joint density $L$ and the weighted density $L_F$ preceding (32) lie in the separate product sigma field, including when paired with arbitrary tables. Thus $L_F/L$ is the conditional prediction. Approximate the endpoints in second norm. The same assertion for $S_{s,t}$ follows by weak closure. In particular each such interval variable has an ordinary measurable extension to the independent copies of the separate trajectories, with no second-norm assertion there.

### A martingale up to an error of zero energy

Here is a useful property of any stationary odd additive $S$ with the bound in (17) in the full reversible process. The process may include intermediate links, and we use the full history up to each time. There is a square-integrable martingale $M$ starting at zero such that
$$
                  \mathbb E|S_{0,t}-M_t|^2=o(t)                  \tag{18}
$$
with stationary error increments, and the squared vector norms of the increments of $S$ on $[0,b]$ are uniformly integrable. The values of $S_{0,t}$ on the compatible times of a bounded interval are almost surely bounded.

To prove this let $r_t$ be the starting-row conditional mean of $S_{0,t}$ on the full row process. Write $Q_s$ for its transition. Then $r_{s+t}=r_s+Q_s r_t$ by the Markov identity. The discontinuous row part is killed by every $Q_s$, $s>0$, and $\|r_s\|\to0$, so $r_t$ is continuous in the row sense. Against any row $f$, reversal gives
$$
       2|\langle r_t,f\rangle|
              \le \sqrt{qt}\sqrt{2\langle f,(1-Q_t)f\rangle}.
$$
Thus $r_t$ vanishes at zero energy. On the continuous rows write $Q_t=e^{-tH_0}$. Interchanging $s,t$ in the identity shows on each spectral interval separated from zero that $r_t=(1-Q_t)u$ for a common $u$. The last bound gives $\|(1-Q_t)^{1/2}u\|^2\le qt/2$ on each such interval. Hence $H_0^{1/2}u$ is a single square-integrable vector even if $u$ has no ordinary norm at zero energy.

On truncated spectral intervals define $B_t=\int_0^t(H_0 u)(X_s)\,ds$. Remove the truncation in second norm. Indeed for each truncated part the squared norm is
$$
        2\int \left(t-\frac{1-e^{-tE}}{E}\right)
                       d\mu_{H_0^{1/2}u}(E).
$$
This also proves $o(t)$ for the limit. There is convergence in second norm of the supremum on the compatible times of a bounded interval. For a spectral piece $u$, $u(X_t)-u(X_0)+B_t$ is a forward martingale and $u(X_0)-u(X_t)+B_t$ is the corresponding increment of the backward martingale. Use the martingale maximal inequality in both directions, subtracting a terminal value in the second one. Their second moments are bounded by a constant times $b\,e(u)$ on an interval of length $b$. Their half sum is $B_t$. The conditional expectation of $B_t$ at the starting row is $r_t$. Hence $M_t=S_{0,t}-B_t$ is a martingale by additivity and the full Markov identity. This proves (18) and the path bound. For a martingale the squared vector norms are uniformly integrable by approximation of its terminal value in second norm by bounded variables and orthogonality of martingale differences. For bounded terminal values use the bounded second moment of the sum of the squared differences, by conditioning the later squared difference in the expansion. The error increments in (18) tend to zero in vector second norm. This proves the stated uniform integrability.

### Localising the additive process on the product of full copies

Take independent full Markov copies as in (13), retaining also all the auxiliary history variables. Use the density $L$ of the observed trajectory law on $[-2b,3b]$ relative to the product and $C=\min(1,L)$. Work first at this fixed geometry. For each $h$ choose an extension of $S_{0,h}$ on the observed blocks of the independent copies, clipped at height $B$ and made odd by antisymmetrisation. Call it $R_h$. On the actual observation law this agrees with the clipped increment. For every compatible shift in the time window it still does, by stationarity.

The argument of (14)–(15) gives a **single** bounded $g$ on the continuous full product row such that (15) holds under $C$ and
$$
          \mathbb E_{\rm prod}\big[g(X_0)^2 |R_h|^2\big]\le C_B h .
                                                                    \tag{19}
$$
Here are the details of the two changes. In (14) use the translates of $R_h$ in place of $\Delta f$, whose total expected squares under $C$ are bounded by $5bq$ by (17). For this use of (14) condition $C$ on the whole full-copy block when defining $p_j$, retaining its raw observations. Only boundedness by $B$ and block measurability are used in comparison with the initial density $u_{t_j}$. These entropy comparisons are valid at the cutoff and then for the full block fields at fixed subdivision, as in (27) of the two-row calculation.

When taking the offset average one may replace the raw-row conditional mean $u_t$ by its projection to the continuous row. To check this, the omitted components at distinct times are orthogonal since every positive transition kills the discontinuous part. The sum of their squared norms over any set of distinct times is at most $\|C\|^2$. At fixed subdivision take more and more distinct compatible offsets with no shared row positions. In the average the first norms of the errors therefore tend to zero, also for the squared differences of square roots by $\|\sqrt{u}-\sqrt{v}\|^2\le\|u-v\|_1$. The retained row means are continuous in second norm as functions of the offset, by projection of $C$ onto the trajectory field of the continuous rows. This justifies the offset integral defining $g^2$ and gives (19). For (15) apply the maximal calculation to the projection of $C$ onto that continuous trajectory field. It has the same continuous row means, and the event there is measured in that field. All uses of offset averages here are at fixed $h$, with no required rate of convergence.

With $\beta_\delta$ as in (13), the odd readings
$$
                  \beta_\delta(g(X_0))\beta_\delta(g(X_h)) R_h
$$
now have expected squares $O_{\delta,B}(h)$ in the independent product. Group them on successively finer compatible meshes as in (17). Their sums are bounded in second norm by the negative correlations. A simultaneous weak limit is a stationary odd additive process $S^*$ of finite energy on the independent full copies. On the event where $L>0$, all the grid values of $g$ on $[0,b]$ exceed $\delta$ and the absolute increments of $S$ there are at most $B$, the sums agree exactly with $S$ by addition. Hence $S^*=S$ on this event throughout the compatible interval. For this assertion one can first restrict to $L\ge\epsilon$ and use a nested grid exhausting the countable group, so all the equalities hold on one common full-measure set. For the values of $g$ use (15) on this nested exhaustion. For $S$ use the path bound after (18). Thus the agreement event has arbitrarily large actual probability by first decreasing $\delta$ and then increasing $B$. This extension argument does not require positivity of $L$ on the whole independent product.

### Splitting and removing the auxiliary copies

In the independent full copies the increment vector of $S^*$ belongs to the closed sum of the individual full-copy spaces. By (18) it suffices to treat a martingale. Approximate its terminal value in second norm by finite sums of products of bounded functions of the separate histories. Martingale differences have vector second norm bounded by the terminal norm. By independence each product gives a product of bounded martingales. Telescope its increments, using some factors at the start and the others at the end.

For the term with one differentiated factor, freeze the other factors on finitely many consecutive pieces. One can make the error uniformly small regardless of the mesh. Indeed for each bounded martingale the squared distance between its values at two times is the increase of its nondecreasing second moment. Partition the index set for the undifferentiated factors by intervals of width $\epsilon$ in the sum of their second moments at the indicated ends. There are boundedly many pieces and on each the squared error is at most $C\epsilon$. The differentiated factor is independent, and the sum of its expected squared changes is bounded. Clip its vector norm using the martingale estimate following (18). Each piece now gives one bounded site vector times a bounded scalar. This proves the claim.

Restrict to $\epsilon\le L\le K$ and clip the vector norms first, exactly as in the last paragraph of (13). Conditional projection to the **whole observed trajectories** in the independent product preserves the sum of the site spaces by the conditional matrix argument there. The clipped $S^*$ differs from the clipped $S$ only on the small exceptional set on this restriction. Transfer to the actual law, then remove the density restrictions and clips by absolute continuity and (18). We have proved the claim for $S$, so (17) proves (16). In particular a component of the actual predicted increments requiring two of the separated groups at once, in the sense of the weighted grid spaces, has zero norm. Coefficients in those spaces can still use all the observations.

## Only one trajectory is needed for detection, with instantaneous coefficients

For the same $Y$ suppose $q>0$ in (17). Given **any** $r>0$ there is a finite list of choices $(i,g)$ with $g$ a product of fixed bounded continuous-germ functions, one from each site other than $i$, such that
$$
       \liminf_{h\downarrow0}\max_{(i,g)}
             h^{-1/2}
             \left\|\mathbb E_\nu\!\left[
                 g_0\,Y_{0,h}\mid\mathcal D^i_{-r,r}\right]\right\|_2>0 .
                                                                    \tag{20}
$$
Here $\mathcal D^i$ denotes the observations of the $i$th site alone. The selected finite list can depend on $r$. For smaller observation systems use their own time germs. There is no assertion that these germs are generated by the labels at one time. In (20) it is the **prediction** which is paired with the longer record. The input may only be substituted when the conditioning fields permit that substitution.

### Approximation on the other sites

For a single site write $\mathcal B_J$ for its observations on the interval $J$, and $P(t)$ for projection onto its continuous time germ at $t$. Use fixed slightly enlarged trajectory windows. If $u$ is a fixed bounded trajectory function, the projections of $u$ to blocks $J_j=[jh,(j+1)h]$ differ from $P(t_j)u$ in second norm by arbitrarily little outside a bounded number of blocks for sufficiently small $h$, where $t_j$ is a compatible interior point in the middle third. The bound on the number can depend on the error. The same assertion holds at any fixed finite list of functions.

Indeed a germ at a time $t$ is the intersection of the observation fields in open neighbourhoods of that time. Its continuous projection belongs to the germ by averaging distinct translates tending to zero as in [the proof of (14) in the history calculation](../../Working/YM4_History_RG.md#the-continuous-part-of-a-joint-germ). The remaining germ space is orthogonal to all readings strictly earlier, and separately to all readings strictly later. To check this, represent a germ in arbitrarily small windows. A prediction from a fixed earlier time across a positive gap belongs to the continuous row part at that earlier end after conditioning. Conversely when pairing with a reading lying strictly to one side of the germ one may predict that reading up to a row near the germ with a fixed spare gap. The predicted row vectors there are translates of heat images with a fixed positive heat and converge in the continuous space. The pairing therefore only uses the continuous part of the germ. Equivalently apply [the two-end calculation (7)](YM4_Separate_Times.md#the-continuous-part-of-a-germ) with the separated reading on one end. The same argument works at an off-grid limit time by using shrinking compatible enclosures. For clarity, for two germ functions translate one by distinct compatible times tending to zero. Their correlations off zero are those of the continuous row projections by conditioning at the ends of the two disjoint windows, and letting the widths decrease. Thus the average of the translated remainder vanishes in second norm. The translated continuous spaces at arbitrary real times are identified by continuity and inclusion in every open neighbourhood, in both directions.

The remaining germ spaces at distinct times are consequently orthogonal. Only finitely many can have projection of $u$ of norm above a fixed threshold. Omit blocks containing those times. If the assertion still failed choose a subsequence of shrinking blocks tending to some $t$. The upper limit of their projection norms is at most the projection norm onto the germ at $t$, by first using any fixed enclosing window. If $t$ is one of the exceptional points the blocks miss it, so subtract its whole discontinuous projection from $u$ before this comparison. The continuous projection at $t_j$ is included in the block and tends strongly to the one at $t$ since it acts on the translation-continuous space by conjugation. These norm comparisons prove the assertion. By compactness of the times, the vectors $P(t_j)u$ translated back to zero can in turn be approximated to fixed accuracy by a finite list of bounded continuous germ functions. Those functions can be used at $jh$ in place of $t_j$ by time continuity.

Now write $X$ for the whole trajectory of one site and $Y'$ for the collection of the others in a fixed window. For any fixed bounded scalar $c(X,Y')$ in the separate join, and vectors $B_j(X)$ with $\sum_j |B_j|^2\le1$ pointwise, one can replace $c$ in
$$
                          \mathbb E\sum_j I_j B_j(X)c
$$
by finite sums of $b_j(X) g_{jh}(Y')$ up to arbitrarily small error if the $I_j$ are joint block readings of bounded total second moment with $\max_j\|I_j\|_2\to0$. The $b_j$ are uniformly bounded at the chosen accuracy and the $g$ are as in (20), from a fixed finite list.

To see this, first replace $c$ by its conditional mean given $X$ and the other block records. Work against the product of all trajectory marginals with the actual density $L$. Both $L$ and $Lc$ are ordinary product-measurable. Approximate them in first norm by their averages on the same finite rectangular partition, keeping the domination by $\|c\|_\infty$ times the first density. Outside an $X$ event of small marginal probability both errors in first norm in $Y'$ can be made uniformly small. Omit this $X$ event by setting the coefficients there to zero, at cost bounded by a constant times the square root of its probability using the pointwise vector bound. On the remaining set project the two approximating densities in the product measure to the other block records. This gives finite sums of products of the individual projections just treated. They approximate the exact conditional numerator and denominator in first norm uniformly in $X$ there. These statements also give the conditional mean against arbitrary joint block tables, by the same independent-product calculation as in (28) of the two-row argument.

For the ratio, if $D,N$ are the exact projected denominator and numerator, $|N|\le K D$, and $D',N'$ are the bounded approximations with the same domination, the integral of $D|N/D-N'/D'|$ is at most the sum of the first-norm errors in $N$ and $K$ times that in $D$. Use zero for zero denominators. Regularising $N'/D'$ to $N'/(D'+\epsilon)$ costs at most $K\epsilon$ in the measure with density $D'$, and changing back costs at most the density error times $K$. Now the ratio is a bounded Lipschitz function of finitely many projected factors, on a fixed bounded range with a positive regularising constant. Use the single-site approximations above and uniform approximation by finite tensor tables of their bounded ranges. One may first keep $t_j$ inside the block, then change to $jh$. For the latter change under the full conditional law, the full densities in $Y'$ are uniformly close in first norm to a fixed bounded family on the retained $X$ set, so ordinary second-norm continuity suffices. All concentration errors used here may be chosen before conditioning, with the final functions clipped at the original bound. The error thus tends to zero in conditional second norm uniformly on the retained set apart from boundedly many indices. Apply Cauchy–Schwarz with the pointwise bound on $B$. The exceptional indices cost $o(1)$ by the hypothesis on $I$.

### Applying the approximation

In (30)–(34) of the two-row calculation use $T<r/2$ sufficiently small for the first spectral error to be less than $\sqrt q/8$. Keep all approximations precise enough that the total vector error after the block projections is less than $\sqrt q/2$ for all sufficiently fine meshes. The representation after clipping from the proof of (33) consists of finitely many **fixed bounded trajectory coefficients** times pointwise bounded single-site vectors. Indeed the clipped vector is projected from the independent copy to that site's whole observed trajectory, leaving the fixed rectangle coefficient unchanged. Use $I_j=Y_{jh,(j+1)h}/\sqrt{2T}$. Its squared vector norm in expectation tends to $q/2$, and each individual norm is $O(\sqrt h)$. Thus the pairing with the representing array is bounded away from zero. Remove the projections in this pairing by oddness and use the preceding approximation of the coefficients.

For each resulting term condition on the whole active trajectory, bound by Cauchy–Schwarz in the vector norm and translate each block back to zero. The active trajectory then fits within $[-r,r]$. The bound is a fixed constant times the corresponding quantity in (20). For arbitrary compatible $h$ use the first $\lfloor T/h\rfloor$ blocks, keeping the original fixed trajectory window. The spectral estimate changes by $o(1)$ from the missing end interval, by the Bessel bound and continuity of $v_T$. All the other approximations use the same window and the same fixed list. This proves (20).

## Disjoint open cells with common faces

There is a way of removing the positive lower bound on intersite clearances in (16). Work in the real Hilbert space $\mathcal A$ of stationary additive odd interval variables of the full selected process with norm
$$
                \|S\|_{\mathcal A}^2
                   =\sup_{t>0}t^{-1}\mathbb E|S_{0,t}|^2
                   =\lim_{t\downarrow0}t^{-1}\mathbb E|S_{0,t}|^2 .
                                                                    \tag{21}
$$
The intervals can be taken in the common countable compatible group. For the second equality divide any fixed interval into pieces of length $t$ and a remainder. The negative correlations on the equal pieces and the bound on the remainder prove the equality. Polarisation gives the scalar product. A Cauchy sequence has an ordinary second-norm limit on each interval, retaining the defining identities, and then converges also in (21) by the supremum formula. Zero norm forces all the variables to vanish.

Write $\partial v$ for the system $v_t-v_s$, so $\|\partial v\|_{\mathcal A}^2=2e(v)$. For compact spatial $K$ take the closed subspace of $\mathcal A$ measurable on its interval histories, with projection $\Pi_K$. For open $O$ use the closed span from all compact subsets and call that projection $\Pi_O^{\rm in}$. These are projections on additive intervals. In particular (17) gives
$$
                             S=\Pi_K\partial v.                 \tag{22}
$$
Indeed pair on an interval of size $h$ with any additive system on $K$. The error between the ordinary conditional prediction and $S$ is $o(\sqrt h)$, so vanishes in the scalar product (21). This identifies the projection for arbitrary joint compact sets, including those comprising many separated pieces.

Let a finite spatial grid inside a fixed box have open cells $O_i$, and allow the open exterior as one more cell. Put $O=\bigcup_i O_i$, omitting the grid walls. For a finite-energy physical column $v$, set $B=\Pi_O^{\rm in}\partial v$. Then
$$
      b^{-1/2}(B_{kh,(k+1)h})_{k<b/h}
          \ \in\
         \bigoplus_i(\mathcal K_{\{i\}}\ominus\mathcal K_\varnothing)
                                                                  \tag{23}
$$
for the [grid spaces (11)](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted) with the full walls, including end faces beyond the interval being used. Here the empty-cell space is removed in each summand. These are the ordinary selected probability spaces of the original Wilson links. For an exterior cell take the [common periodic exterior construction](YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). In particular this assertion has no dependence on a chosen positive width of missing regions in the grid.

To see the inclusion before removing the empty component, each compact subset of $O$ splits into finitely many compact sets with positive mutual distances. Equations (16)–(17) put the corresponding projection in the sum of the single-site spaces. The observed trajectories can use end margins strictly inside the two retained time faces. Apply this to compact exhaustions. Their projections converge strongly in (21) by monotonicity and cofinality. The normalised increment map from (21) to the Hilbert limit is isometric. The sum of the grid spaces is closed by the intersection identity there. This proves the first inclusion.

The projection $B$ is continuous under spatial translation in (21). In fact for a spatial translation $U_x$ with $x\to0$,
$$
       \|(1-\Pi_O^{\rm in})U_x B\|_{\mathcal A}\to0 .
$$
First approximate $B$ by a system supported on a compact subset of $O$. Its translates still belong to the subspace for all small $x$, whether or not this approximant is translation continuous. Thus
$$
   (U_xB,B)_{\mathcal A}=(U_xB,\partial v)_{\mathcal A}+o(1)
                           \longrightarrow\|B\|_{\mathcal A}^2
$$
by continuity of the input. This proves the assertion by isometry.

The [wall matrix estimate (1a)](YM4_Grid_Energy.md#the-matrix-and-weighted-products) holds for every spatially continuous member $B$ of (21). Use (18) above for uniform integrability of the squared vector norm, and the odd-reading Bessel bound for the temporal covariance matrix, of operator norm at most $2h\|B\|_{\mathcal A}^2$. The small translation estimate (3) there follows from (21) for spatial translations and the same permutation of the indices in time. In the conditional matrix proof take as probe the conditional matrix divided by its Hilbert–Schmidt norm, zero when that norm vanishes. All averaged probes have pointwise Hilbert–Schmidt norm at most one. Thus one can use first-norm continuity of the increment outer product from second-norm continuity of the vector, clipping its trace in the error against the reverse sampling approximation (6). Uniform integrability removes this clip. Against a deterministic matrix $D$ of Hilbert–Schmidt norm one the first absolute moment of $(Z,DZ)$ is at most $\|Z\|_2\sqrt{2h}\|B\|_{\mathcal A}$ by the covariance estimate, where $Z$ is the increment vector. This replaces (7) and needs no fourth moments. The conditional matrix conclusion and the argument at (11) now give orthogonality to the empty-cell space. For the projected currents in (22) and their approximations, only compact trajectory observations are needed when applying the comparison to the original periodic law. Spatially and temporally translated pairings can therefore be made on that law by the same bounded approximations as for (27) of the meeting-regions calculation. This proves (23).

Thus after projection on the open cells there are no components requiring two distinct grid cells, even at the level of the actual energy vector with unrestricted coefficients. The order of the argument is important. It takes the norm limit of projections in (21). It has not identified that projection with the one obtained by observing the entire closed box, including its interfaces, before taking the short-time limit.

## The frequency of a general additive reading

Use the complexification of (21) and the full continuous row generator $H_0$ from (18). Off its kernel define the isometry
$$
    Jf=2^{-1/2}\partial H_0^{-1/2}f,\qquad
    K=JH_0J^*\ \text{ on the range of }J,\qquad
    K=0\ \text{ on its orthogonal complement}.
$$
Start on positive bounded spectral intervals and close. For a step function $g$ of time write $S(g)$ for the corresponding linear combination of the interval readings, using the indicated constants on the intervals. This extends by continuity to ordinary time $L^2$. The exact formula, with unnormalised Fourier transform, is
$$
  \langle S(g),B(f)\rangle
     =\frac1{2\pi}\int_{\mathbb R}\overline{\widehat g(u)}\widehat f(u)
           \langle S,N_u B\rangle_{\mathcal A}\,du,\qquad
                N_u=\frac{u^2}{K^2+u^2}\quad(u\ne0).             \tag{24}
$$
In particular the squared second norm is at most $\|g\|_2^2\|S\|_{\mathcal A}^2$.

For the proof a system orthogonal to the range of $J$ has zero starting-row conditional mean on every interval. Indeed the pairing of $S_{0,t}$ with a row difference of $v$ is $-2\langle r_t,v\rangle$ in the notation of (18). Divide by $t$ and use the description of $r_t$ there on bounded positive spectral intervals. Thus all disjoint-interval correlations involving the orthogonal part are zero by conditioning and reversal. The covariance on a common interval is then additive in its length and bounded by a constant times the length, hence linear with coefficient given by (21). It vanishes for a mixed pair from the two orthogonal spaces. On the range of $J$ the row covariance at energy $E>0$ is $e^{-|t|E}$. Its Fourier density is $2E/(E^2+u^2)$. The two differences give the factor $u^2$ when written using Fourier transforms of interval indicators, and the two normalisations give $1/(2E)$. This proves (24) first on truncated spectral ranges, then by completion.

Suppose the two systems are observed on opposite sides of a coordinate gap of width $d>0$. At every $u\ne0$,
$$
 |\langle S,N_u B\rangle|
  \le e^{-c d |u|}
       \langle S,N_u S\rangle^{1/2}\langle B,N_u B\rangle^{1/2}.
                                                                    \tag{25}
$$
For compact supports use [the spatial transmission estimate (6)](YM4_Euclidean_Planes.md#transmission-between-two-parallel-observation-regions) on $S(g)$ and $B(f)$. Their time translations act on the scalar functions, so they are continuous and the support of their time spectrum lies in the corresponding Fourier support. Take both scalar Fourier transforms equal, supported on a small interval about $u$, with unitary second-norm normalisation. Shrink the interval using the norm continuity of $N_u$ away from zero. The result extends to the inner closed spans by (24). The two nonlinear records need no expansion in functions of the instantaneous row.

In particular, in the additive space,
$$
                      \langle S,\cos(tK)B\rangle=0
                                   \qquad (|t|<cd).              \tag{26}
$$
Indeed for $u>0$ the Laplace transform on $t\ge0$ of this continuous function is $\langle S,N_u B\rangle/u$. For integers $u=n+1$ these are the moments of the bounded function $\langle S,\cos((\log x)K)B\rangle$ on $0<x<1$. By (25) the Cauchy transform expanded from infinity continues to $|z|>e^{-cd}$. Its jump across the real interval $(e^{-cd},1)$ is therefore zero. This follows directly by subtracting the values at $x+i\epsilon$ and $x-i\epsilon$ and using the Poisson approximate identity. Continuity proves (26). The term at $K=0$ in (24) is essential here.

### The full time line for the exterior

Let $a=A1$ be real on the selected row with $A$ bounded Hermitian and subject to the outer membership and single-cut hypotheses of [the exterior calculation](../10-Time-faces/YM4_Exterior_Histories.md). Take any of the admitted exterior sets with spare clearance for $|\tau|<g$, and let $\mathcal B$ be its space of additive readings. Denote by $\mathcal L$ the closed span in ordinary probability of $B(f)$ over all $B\in\mathcal B$ and all time functions, without a bound on the time window. There is a bound for the projection onto this **entire time line**,
$$
 \big\|P_{\mathcal L}(a_h-a_0)\big\|_2^2
  \le \frac4\pi\int_0^\infty
      \frac{1-\cos(hu)}{\cosh^2(gu)}
                \left\langle a,\frac H{H^2+u^2}a\right\rangle\,du
  \le C(h/g)^2\left\langle a,\frac{gH}{1+g^2H^2}a\right\rangle .
                                                                    \tag{27}
$$
Here $H$ in the final scalar acts in the physical sector. This covers arbitrary finite-energy odd additive readings in the indicated regions, with nonlinear dependence on their raw histories.

First assume $a$ has finite energy. For real $|\tau|<g$ take the Hermitian half sum of the two opposite real-time translates of $A$. Its vacuum column is real and equals $\cos(\tau H)a$. The vanishing of the short-interval exterior prediction, or its pairing with $B_{0,h}$ followed by division by $h$, gives
$$
                  \langle\cos(\tau K)\partial a,B\rangle=0
                                     \qquad (B\in\mathcal B).
$$
This uses $\cos(\tau K)\partial a=\partial\cos(\tau H)a$. For fixed $u\ne0$ insert $N_u$ on the first vector. The resulting function of $\tau$ satisfies $f''=u^2 f$ on this interval by the preceding zero and the boundedness of $K^2N_u$. It is even and bounded everywhere by the product of the two $N_u$ norms. Consequently
$$
    |\langle\partial a,N_u B\rangle|
       \le \frac{\|\sqrt{N_u}\partial a\|\|\sqrt{N_u}B\|}
                     {\cosh(gu)} .
$$
Use (24) and this bound at each frequency on any sum of the observations. Cauchy–Schwarz with their true summed norm and the transform of $1_{[0,h]}$ gives the integral in (27). The last inequality is the scalar integration in [the frequency calculation (2a)](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#all-euclidean-times-in-one-projection). For general $a$ use even smooth time averages in any smaller clearance, then remove the average by ordinary second-norm continuity and let the clearance increase to $g$. This argument gives a projection on the span of additive readings. It does not declare arbitrary bounded functions of a trajectory additive.

## Changing some sites at the finite initial width

The following finite-width result uses all the outcomes of a joint sharp measurement at once. Work on the selected Wilson probability. Put finitely many site records in fixed compact regions with positive mutual distances. At each site the readings are row functions with their actual time translates. For the finite-dimensional matrix argument one may start with a finite partition at each site. Write $W_\emptyset=w(X_1(0),\ldots,X_m(0))$ and let $W_I$ change just the times indexed by $I$ to $h$. For two sets $I,J$ and $h\le T/2$ one has
$$
  \boxed{\displaystyle
     \|W_I-W_J\|_2\le\|W_{\rm all}-W_\emptyset\|_2
              + C \sqrt{h\,\mathcal I/T}\ \operatorname{osc}(w).} \tag{28}
$$
Here $\operatorname{osc}(w)=\sup_{x,y}|w(x)-w(y)|$ is on the whole table. The constant is numerical. The information $\mathcal I$ is the sum of the mutual informations of the separate trajectories over $[0,T]$ with fixed surrounding walls. Thus the geometry is held fixed but all the observed variables can vary with $h$. One may use the whole compact enclosures for the information. It is finite by [the reverse Wilson bound (17)](../../Working/YM4_History_RG.md#entropy-of-separated-histories). There is no first energy moment assumption on the reading. Individual endpoint configurations in (28) may use entirely different subsets.

For the proof choose mutually disjoint boxes or unions of boxes about the full observation sites, with positive collars and end margins. Take their boundary data $W$ together, so the true paths are independent given $W$ by the plaquette law. The selectors are outside at late separation. Write $\alpha_{i,W}$ for the conditional trajectory densities relative to the respective stationary marginals, as in [the wall disintegration (28)](../../Working/YM4_Two_Row_Currents.md#keeping-the-separating-data). The integrated sum of their entropies is $\mathcal I$. Lift each density to its own full stationary copy. All these arguments are at a fixed physical time subdivision after passage through the ordered Wilson limits. Use the full continuous rows for continuous variables, or the full blocks with the original endpoint records for a compatible fixed mesh. Conditional independence of the observed paths passes by bounded wall representatives.

We need the following positive **two-end** comparison. For a trajectory density $\alpha$ of mass one, at block $k$ put
$$
   p_k=\mathbb E[\alpha\mid\text{full block } k],
     \qquad u_k=\mathbb E[\alpha\mid X_{kh}]
$$
using common row coordinates. Replace the conditional block law by the subprobability with density
$$
          q_k=\sqrt{u_k(X_{kh})u_k(X_{(k+1)h})}
$$
against the stationary block law. Its mass is at most one by Cauchy–Schwarz. Its two-end form is positive semidefinite because it places the **same** multiplier $\sqrt{u_k}$ on each side of the positive transfer. In particular it is symmetric. The following bound holds:
$$
              \sum_k\int(\sqrt{p_k}-\sqrt{q_k})^2
                                      \le C\operatorname{Ent}(\alpha).
                                                                    \tag{29}
$$
In fact the forward and backward entropy bounds before [the reversal estimate (27)](../../Working/YM4_Two_Row_Currents.md#the-time-reversal-estimate-for-a-tilted-trajectory) compare $\sqrt{p_k}$ to the two successive endpoint density square roots in this summed norm. Positivity of the transfer compares the first of the two endpoint functions at the opposite end to the same function at the initial end, at squared cost at most twice the corresponding cost with the second function at the opposite end. The geometric mean lies between the two values of the first function. This proves (29). For limiting blocks the estimates follow by bounded density approximation at fixed subdivision and entropy truncation, or directly by the Markov entropy chain rule on the full row filtration. For full rows including a discontinuous part, the positive transfer is the corresponding positive heat on the surviving rows and zero on the discarded part.

Take $n=\lfloor T/h\rfloor$ blocks, averaging the index uniformly. In the product over sites, conditional on $W$, use these subprobabilities. We control the squared Hellinger distance to the original product, including the effect of the lost masses. Let $e_i$ be the squared norms of the subprobability square roots and $a_i$ their overlaps with the probability square roots. Then
$$
  1+\prod_i e_i-2\prod_i a_i
    = (1-\prod_i\sqrt{e_i})^2
       + 2(\prod_i\sqrt{e_i}-\prod_i a_i).
$$
The last term is at most $2\sum_i(\sqrt{e_i}-a_i)$. For the first term we use the special form of $q_k$, which gives
$$
     1-e_i=\tfrac12\mathbb E
       |\sqrt{u_k(X_{kh})}-\sqrt{u_k(X_{(k+1)h})}|^2 .
$$
Thus $(1-\prod\sqrt{e_i})^2\le\sum_i(1-e_i)$, with this last sum bounded after block and wall averaging by $C\mathcal I/n$ as in (29). The last term above has the same integrated bound by (29). This proves the required averaged Hellinger estimate, without a factor counting the sites.

For any difference of table values the change of its second norm is at most its supremum bound times this root distance on the space including the block index, walls and copies. In the new law normalize each nonzero subprobability separately. Given the index and walls, each site's two-end kernel on labels is a reversible Markov probability with positive contraction $Q_i$ in its own stationary label measure. This follows by compression of the preceding two-end form onto the partition. In the product, changing the argument from $I$ to $J$ has squared norm
$$
       2\left\langle w,\left(1-\prod_{i\in I\triangle J}Q_i\right) w
                                                     \right\rangle .
$$
The commuting positive contractions make this at most the same expression for all the sites. Restore the masses and average before taking square roots. Comparing the two differences back to the true law and using stationarity gives (28). The proof needs no change to the Wilson action at the walls. For bounded functions of limiting labels, approximate by finite rectangular functions in the finitely many endpoint laws simultaneously, keeping the oscillation bound.

In particular for a real joint measurement with physical vacuum column $a$, put $\delta_h=\langle a,(1-T_h)a\rangle$. The squared cost of each separate change is controlled by
$$
             \left(\sqrt{2\delta_h}
                      +C\sqrt{h\,\mathcal I/T}\,
                                      \operatorname{osc}(w)\right)^2.
                                                                    \tag{30}
$$
These estimates concern the original positive time difference, even when the successive differences divided by time have unbounded second moments.
