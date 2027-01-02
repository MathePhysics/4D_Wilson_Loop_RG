# Two-scale factorisation with the output weight

The estimate in [the main note, (10)](OPE_YM4.md#5-successive-expansions-and-their-limits) loses all dependence on the output weight of the coefficient being expanded. Here we derive a stronger form. A second application of the polynomial projection at the **outer** scale gives the missing power. We also give a separate argument for point fields which checks the exponents without carrying a signed source through a second join.

Use [the coefficient convention](OPE_YM4.md#3-one-coefficient-system-for-every-truncation), [the RG estimates](OPE_RG_FUSION.md) and [the regrouping argument](OPE_REGROUPING.md). All assertions here use the same inputs as those notes. In particular we retain the dependence on the simultaneous mixed estimates in the proof of period comparison.

## 1. The estimate

Take the expansion centre to be zero in the units $u=1$. Let $X_\rho$ be a one-scale pattern of point fields and reference-divided simple loops of diameter at most $A\rho$. Let $Z_R$ consist of such a pattern away from zero at scale $R$. More precisely the constituent sets of $Z_R$ are at distances in $[cR,A'R]$ from zero, of diameters at most $A'R$, and at mutual distances at least $cR$. Use the one-scale assumptions separately in each pattern and $0<\rho/R\leq c_0$ with $c_0$ sufficiently small, so the support of $X_\rho$ stays at least $cR/2$ from every outer constituent. As in the main note the distance to a loop means distance to its curve. The **same** centre is used for both projections. With loops take the corresponding native scales and use a common origin for the two grids. The point positions can vary continuously with the stated margins.

Write $\sigma_X,\sigma_Z$ for the two sums of input weights, $d_i$ for the weight of $\Phi_i$, and $a$ for the weight of a fixed output label $b$. For each fixed $D$ define
$$
 \mathcal A_{D}^{b}(\rho,R)
  = C_{X_\rho Z_R}^{b}
    -\sum_{d_i\le D} C_X^i(\rho)\,
                    C_{\Phi_i(0) Z_R}^{b}.
 \tag{1}
$$
The first coefficient is the measurement of the entire product by the single test $(\Theta\Phi_b)(ue)$ on $T_0$, with no comparability assumption on the two scales. For every fixed $\epsilon>0$ the proposed estimate is
$$
 \boxed{\displaystyle
 |\mathcal A_{D}^{b}(\rho,R)|
 \leq C_{D,b,\epsilon}\,
      \rho^{-\sigma_X-\epsilon}
      R^{a-\sigma_Z-\epsilon}(\rho/R)^{D+1}.}
 \tag{2}
$$
As throughout, shrink only after removing the cutoff. The constants may depend on the fixed geometries, the representation list, the margins and the two projection orders. One can replace $D+1$ by the first omitted occupied weight by increasing $D$ through empty grades.

There is no cell-separation assumption on the inner and outer supports in the direct proof below. For instance the larger loop can go around the point at distance comparable to $R$ without lying on one side of a hyperplane separating it from the point. No point may lie on a Wilson curve.

For $a=0$ this gives a version of the earlier fixed-witness estimate. For $a>0$ its improvement is a factor $R^a$ up to arbitrarily small losses. This factor is needed to compare the error with the natural size of a nonconstant output channel. It is an absolute bound. There is no claim of a relative error where a selection rule makes the leading term vanish.

## 2. Direct proof. The inner error as an insertion at scale R

We first match the inner cluster **on the cover**, keeping its own matching end fixed. The exact measured coefficients of (1) will be restored in Section 4. Fix a small $\eta>0$, smaller than $1/8$, and distribute smaller allowances among the finitely many input points. Let $q$ and $p$ be compatible joining grids for the inner and outer patterns, respectively, with
$$
 h_q\asymp\rho,\qquad h_p\asymp R,\qquad q-p=nl,\qquad
 M^{-l}\asymp \rho/R .
$$
The comparisons here include large fixed geometry factors as in (1) of the RG note. In particular $R/h_p$ is sufficiently large for the distance between the two sets of roots, and for closing all the outer paths. Choose $c_0$ to guarantee $q\ge p$ and the gap to the outer constituents including rounding. Both joins precede the respective fixed comparison ends once $R$ is sufficiently small. We can use the same scalar law for both. When two distinct closures are needed, reserve the finite chain of weak rates in [the regrouping note, Section 3](OPE_REGROUPING.md#3-which-rates-are-used-after-a-change) twice in the original parameter choices. The number of required ratios is fixed. The factor $(1+\log M)^8/M$ multiplying their fixed product still tends to zero. No rate is changed from one grid to the next during the arbitrarily long interval between the joins.

At $q$ form the signed difference of $X_{\rho,K}$ and its polynomial with matched end reading $F_K(v_{D,K})$ as in [the RG note, Sections 5–6](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d). Put
$$
 U_X=C\rho^{-\sigma_X-\eta},\qquad
 U_Z=C R^{-\sigma_Z-\eta},\qquad
 \alpha=M^{-D-1+\eta},\qquad T_X=U_X\alpha^l.
 \tag{3}
$$
The isolated signed difference at the **intermediate** grid $p$ has rooted norm at most $C T_X$. Indeed the backward solution from the zero terminal reading bounds its entire norm after $i$ steps from $q$ by $C U_X\alpha^i$ up to the matching end, so in particular at $i=l$. At $d$ steps above $p$ we can use $C L_0^d T_X$ with $L_0\geq \alpha^{-1}$ enlarged to dominate the earlier bounds. The matched polynomial itself has norm $O(U_X)$ at $q$. Hence its own history before $q$ costs only a fixed geometric factor per step in those units. For the outer points use the separate moving-root estimate down to $p$ and the same common $L_0$ if necessary. The product of the outer point units there is bounded by $U_Z$.

### Connections with the outer pattern

Before $q$ the outer paths remain open. Incidence at one such slot and at a point is controlled by the pre-closure bounds of the regrouping note. At $q$ every connected entry involving an inner constituent and an outer one pays $C\exp(-cR/h_q)$ in the incoming units. The fixed internal selection for $X_{\rho,K}$ preserves this connection. The competing polynomial selection has the same distance and bounded input units. In taking their signed sum one may bound the two connected contributions separately. A change from $U_X$ to the signed unit at $q$ costs at most $\alpha^{-l}$ even if we discard the allowance $L_0^l$. The resulting expression is bounded by
$$
 C\exp(C'l-c_1 (R/h_p)M^l).
$$
The mixed estimate in the new variables is therefore uniform from the first step, including $l=0$ by choice of $R/h_p$. The distinguished point labels here number at most the fixed number of inner constituents together with the outer points. The number of outer intervals at $q$ can be of order $M^l$. The count after factoring out the part free of the inner variables in [the regrouping note, (1)–(5)](OPE_REGROUPING.md#2-norm-of-the-regrouping) is independent of this number. The retained connections to a given inner label are summed before estimating. This is exactly where a bound by the number of partitions of *all* outer slots would lose the estimate.

Between $q$ and $p$, all active outer constituents and the signed centre stay separated in grid units. At $d$ steps above $p$ the lower bound is $c_2(R/h_p)M^d$. Thus the same one-step mixed induction continues in the units (3) with fixed per-step ratios. At $p$ close the remaining bounded cycles and regroup the signed centre with all the outer constituents, retaining every term joining them. For the isolated product at $p$ this gives a single mark of norm at most
$$
 V=C T_X U_Z
   \leq C'\rho^{-\sigma_X-\eta}
            R^{-\sigma_Z-\eta}(\rho/R)^{D+1-\eta}.
 \tag{4}
$$
No truncation of the mixed entries **within** this product has occurred. The signed centre and its derivatives have fixed support prescriptions independent of the contours in $Z_R$. All same-step correction bonds miss the other correction stencils before their respective joins.

### Comparing with the cover

Use the two separate separations in this calculation. The distance $R$ controls the first join with the outer list still present. For the second projection the relevant distances are to another copy of the **whole** pattern and to a period translate. In a cell of side $b_0$ with $b_0\ge C R$, measure those distances in $p$ units, writing $H\asymp b_0/h_p$. At $q$ the available separation to a remote copy is at least $c H M^l$. Earlier comparisons use the box enclosing the whole pattern, whose size divided by the period is $O(R/b_0)$ at every preceding step. Thus the first comparison costs at most $C\exp(C'l-c H M^l)$ even after any fixed number of signed choices. Propagating at most $l$ further steps contributes a geometric multiplier. The new period errors along the intervening grids are bounded by
$$
 C\sum_{d=0}^{l-1} C_1^d e^{-c H M^d}
       \leq C' e^{-c'H}.
$$
The same estimates hold for links between cells by (8) in the regrouping note. The second grouping is Lipschitz by its fixed terminal counts. This proves the required exponential estimates with units (4) at $p$, independently of $l$. Using just $e^{-c R/h_p}$ for *all* errors would give no gain on taking the final projection.

In these estimates the scalar $V$ bounds an adjusted mark representing the signed product against disjoint exterior selections. The calculation does not assume that multiplying an operator norm error by a neighbouring sharp field is bounded. The finite selections and cancellations are made in the common integrated logarithm.

## 3. Applying the second projection

Write $W_b=(\Theta\Phi_b)(ue)$ for the fixed witness on $T_0$. If $a>0$, project the single from $p$ onto weights through $a-1$ using [the same backward argument](OPE_RG_FUSION.md#5-approximation-by-the-polynomial-space-through-weight-d) with contraction factor $M^{-a+\eta}$. In each reflected cell use the alternatives consisting of the original two signed choices times $Z_R$, or the new matched polynomial at zero. The estimate (4) and the remote error bounds of Section 2 supply their starting units at $p$. The second matched polynomial costs $C V$ there by subtraction and the backward solution. In particular changing to units of the second difference costs at most an exponential in the number of steps **from $p$ to the cell stop**, already covered by (9) of the regrouping note. There is no inverse power of the inner ratio to restore at this step.

The fixed-margin error at $W_b$ is at most $C V R^{a-\eta}$. The second matched polynomial contributes zero in the cutoff limit against this witness. To check this carefully, its coordinates are bounded at each fixed pair of scales at late cutoff, by the finite product from $p$ to the end and its bounded inverse calibration. The finitely many lower-weight pairings with $W_b$ tend to zero by (5) of the main note. This uses the order of limits, with $\rho,R$ fixed before taking $K\to\infty$. If $a=0$, test the grouped mark directly, by shortening at a cell width comparable to $R$ as in Section 4 of the main note. The cost is at most $C_\eta V R^{-\eta}$ including pressure. Thus in both cases
$$
 \begin{aligned}
 \limsup_K\big| S^{(0)}_K\big(
 W_{b,K}(X_{\rho,K}-F_K(v_{D,K}))Z_{R,K}\big)\big|
 &\le C_\eta V R^{a-\eta}\\
 &\le C'_\eta \rho^{-\sigma_X-2\eta}
               R^{a-\sigma_Z-\eta}(\rho/R)^{D+1}.
 \end{aligned}
 \tag{5}
$$
The last line follows by moving the factor $(\rho/R)^{-\eta}$ onto the small powers. $S^{(0)}_K$ denotes expectation on the original reference torus at cutoff $K$.

## 4. Restoring the measured coefficients

Express $v_{D,K}$ in the orthogonal physical basis. At fixed $\rho$ the witness comparison in [the main note, (8)](OPE_YM4.md#4-deducing-the-ope-from-the-local-estimate) gives
$$
 \limsup_K \|v_{D,K}-C_X^{\le D}(\rho)\|
          \le C_\eta \rho^{D+1-\sigma_X-\eta}.
$$
For each $i$ the actual correlation with $W_b$, the slot $\Phi_i(0)$ and $Z_R$ tends to $C_{\Phi_i(0)Z_R}^{b}$. By the one-scale bound at $R$ its modulus is at most $C_\eta R^{a-d_i-\sigma_Z-\eta}$. These are finitely many tests at fixed $D$. Thus the error in using the measured inner coefficients is at most
$$
 \begin{aligned}
 C_\eta \rho^{D+1-\sigma_X-\eta} R^{a-D-\sigma_Z-\eta}
   &= C_\eta R \,\rho^{-\sigma_X-\eta}
                      R^{a-\sigma_Z-\eta}(\rho/R)^{D+1}.
 \end{aligned}
$$
It fits (2). Take $2\eta<\epsilon$ in (5) and in this comparison. This proves (2) without a limit of the matching matrix itself. For the witness estimate with the stated loss one starts with smaller losses in each of the one-scale estimates.

The preceding argument with no output projection also gives, against fixed additional point spectators separated from zero, the estimate (9) of the main note for the present geometry, with the same two arbitrarily small losses. This follows by using the raw cell bound at size comparable to $R$ on the final grouped mark and the mixed moment estimates for the finitely many corrections. It includes surrounding outer contours. It does not include a spectator that intersects either cluster.

## 5. A second derivation for points

For pure point inputs there is a useful alternative check using just (10) of the main note at **higher** truncations, the one-scale coefficient bounds, and [the multiscale bound (1)](OPE_MULTISCALE.md#1-estimate-to-prove). It requires no estimate on an already signed source after a new merger.

Write $\theta=\rho/R$ and $P_{\eta}=\rho^{-\sigma_X-\eta}R^{-\sigma_Z-\eta}$. For simplicity restrict to $0<\rho\le R<1$. All small losses used in the multiscale bound can be chosen so that their product is absorbed by $P_\eta$ because the input list is finite. The multiscale coefficient of the entire pattern then obeys $|C_{X_\rho Z_R}^b|\le C P_\eta R^a$. Here the nearest-neighbour scales of the inner points are bounded below by $c\rho$, and those of the outer points by $cR$. By the one-scale bounds each term in the sum in (1) is at most
$$
 C_i P_\eta R^a\theta^{d_i}.
$$
In particular $|\mathcal A_D^b|\le C P_\eta R^a$. Choose $\eta<\epsilon/2$ and then $\delta>0$ with $\delta(D+1)<\epsilon-\eta$.

* If $\theta\ge R^\delta$, then $1\leq \theta^{D+1}R^{-\delta(D+1)}$. The last bound gives (2).
* If $\theta<R^\delta$, take a fixed integer $N>D$ with $\delta(N-D)\ge a$. In $\mathcal A_D^b$ add and subtract the expansion through $N$. The finite intermediate sum costs at most $C_N P_\eta R^a\theta^{D+1}$ by the individual coefficient bounds. The residual through $N$ costs $C_N P_\eta\theta^{N+1}$ by the original estimate (10). This fits since $\theta^{N-D}\le R^a$.

If the geometric threshold in the earlier estimate depends on $N$, decrease the maximum $R$ in the second case so that $R^\delta$ is below that fixed threshold. All parameters were chosen before the scales. This proof does not assert uniformity as $N$ tends to infinity.

## 6. Meaning for associativity

For example, for two points inside $X_\rho$ and one field in $Z_R$, (2) estimates the difference between the coefficient of the three-point product and the sum over a finite set of intermediate fields. Along $\rho=R^\gamma$ with fixed $\gamma>1$, its size relative to the dimensional factor $\rho^{-\sigma_X}R^{a-\sigma_Z}$ is
$$
 O\big(R^{(\gamma-1)(D+1)-(\gamma+1)\epsilon}\big).
$$
This tends to zero for any fixed truncation with sufficiently small losses, and has arbitrarily high order by increasing the fixed truncation. For a centred inner pair whose identity coefficient is known one must still retain the higher intermediate fields if greater accuracy is wanted. For a unit input the matching gives the unit exactly. For $X_\rho=\Phi_i(0)$, the error vanishes once $D\ge d_i$ by the orthogonality prescription. Both cases are consistent with (2).

The [mixed examples](OPE_COEFFICIENTS.md#5-a-nonzero-mixed-limit-at-two-scales) use this gain to compute a nonzero output of any prescribed occupied weight and a four-loop limit at two different scales. The calculation gives an asymptotic consistency condition between the two ways of forming the coefficient. It does not justify sending $D\to\infty$ at a fixed ratio or choosing a unique extension across the diagonals.

## 7. Translating the output centre

One can let the final expansion centre $y$ differ from the inner centre $x$ by $O(R)$. We use the displacement of the **dual measurement**. All paths and fields in the original product stay fixed. This avoids differentiating the geometric comparison or assuming a moving-root norm bound for the signed error.

For any physical list $U$ in the small region write $C_{U;y}^b=S^{(0)}((\Theta\Phi_b)(y+ue)U)$, with $y$ restricted to a region where that test is separated from the list. For a single field at $x$ put
$$
 K_{bi}(z)=S^{(0)}((\Theta\Phi_b)(ue+z)\Phi_i(0)),\qquad z=y-x .
$$
This definition makes sense for ordinary displacement of the witness even for native contour inputs. In particular $K(0)$ is the identity. With $D_\mu^{\rm phys}$ the physical differentiation maps of [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042), translation invariance on the reference torus gives
$$
 \partial_z^\alpha K_{bi}(0)
   =(-1)^{|\alpha|} S^{(0)}((\Theta\Phi_b)(ue)
                              ((D^{\rm phys})^\alpha\Phi_i)(0)).
 \tag{6}
$$
For an ordered derivative take the corresponding ordered composition. The maps increase the filtration by at most the order of differentiation. By orthogonality the right side vanishes when $d_i+|\alpha|<a$. Thus for $|z|\le C R$,
$$
 |K_{bi}(z)|\le C_{b,i} R^{(a-d_i)_+}.
 \tag{7}
$$
All derivatives here are on separated ordinary fields. The distinction between a derivative on the physical fields and a bare derivative of their classical labels matters.

Here is a general application of (7). Suppose $U$ has a grouped mark at scale $R$ in units $V$ with earlier and separated-copy bounds as in Section 2. It may be a signed list with coefficients depending on $K$ bounded at each fixed geometry. First match at $x$ through output $a-1$ for $a>0$. The fixed-margin error, also tested at $y+ue$, costs $C_\eta V R^{a-\eta}$. The matched coefficients of orders $d_i<a$ are bounded in cutoff upper limit by
$$
 C_\eta V R^{d_i-\eta}.
$$
To see this apply the centred argument of Section 3 separately at each lower witness using output $d_i-1$ or the raw estimate when $d_i=0$. These bounds are for the measured rows. For the matching through $a-1$ each coordinate differs in upper limit from its corresponding measured row by at most $C_\eta V R^{a-\eta}$ by the finite Gram matrix argument. The bounds require only upper limits, even if $U$ has no limit on its own. At fixed geometry the finite-cutoff matrices for the shifted tests converge to $K_{bi}(z)$ and the matched coefficients are bounded. Hence (7) puts the contribution of each lower field at most at $C_\eta V R^{a-\eta}$. For $a=0$ use the raw bound directly.

Apply this argument to the intermediate signed product in (4), and to the one-scale products in the correction of Section 4. It yields
$$
 \left|C_{X_\rho Z_R;y}^b
     -\sum_{d_i\le D} C_{X_\rho;x}^i C_{\Phi_i(x)Z_R;y}^b\right|
 \le C\,\rho^{-\sigma_X-\epsilon}
      R^{a-\sigma_Z-\epsilon}(\rho/R)^{D+1}.
 \tag{8}
$$
The native-grid condition is imposed relative to $x$ as in Section 1. It is still $x$ which is used in the RG history. The argument for $y$ changes the final measurement, with no translation of the original loops. In particular a coefficient of weight $a$ cannot acquire a lower power of $R$ just because this measurement moves.

For a single one-scale product $X_R$ one also obtains the explicit re-expansion law, for $N\geq a$ and $|y-x|\leq C R$,
$$
 C_{X_R;y}^b=
 \sum_{d_i\le N} C_{X_R;x}^i
   \sum_{|\alpha|\le N-d_i}\frac{(-1)^{|\alpha|}(y-x)^\alpha}{\alpha!}
       S^{(0)}((\Theta\Phi_b)(ue)((D^{\rm phys})^\alpha\Phi_i)(0))
       +O_\epsilon(R^{N+1-\sigma_X-\epsilon}).
 \tag{9}
$$
Indeed test the original projection through $N$ against the shifted witness and Taylor expand the finitely many $K_{bi}$. The remainder for term $i$ costs $O(R^{N-d_i+1})$ times $|C_{X_R;x}^i|$. This formula uses no analyticity at a collapsed product and no normalisation of an energy–momentum tensor.

## 8. Iterated remainders along a finite chain

The proof by signed insertions has a further use. In (2) we estimated the coefficient after **one** inner truncation. For repeated truncations at a common centre it gives a product of the small scale ratios.

Fix a finite list of scales $0<r_1<\cdots<r_h\ll1$ with sufficiently small successive ratios, and patterns $X_j$ at scale $r_j$. The first pattern can meet the origin. Each later one has distance at least $c r_j$ from zero and from the union of the earlier ones. Assume the one-scale geometry at each $j$ and the common native centre for loop patterns as above. Write $\sigma_j$ for the sum of the point weights in $X_j$. Take fixed truncations $D_1,\ldots,D_{h-1}$ and put
$$
 U_1=X_1,\qquad U_{j+1}=\big((1-\Pi_{D_j})U_j\big)X_{j+1}.
$$
Every $\Pi_D$ uses the **measured** coefficients at zero. Each $U_j$ denotes a linear combination of disjoint alternatives, expanded formally at finite cutoff using the continuum numerical coefficients. No two alternatives at the centre are multiplied. Each term of this finite linear combination has a continuum moment at fixed geometry by P.

With the finite scale and margin choices below, the bound for $|y|\le C r_h$ is
$$
 \boxed{\displaystyle
 |C_{U_h;y}^{b}|
 \le C_\epsilon\, r_h^a
    \prod_{j=1}^h r_j^{-\sigma_j-\epsilon}
    \prod_{j=1}^{h-1}
         (r_j/r_{j+1})^{D_j+1}.}
 \tag{10}
$$
Here $a=d_b$. The finite number of scalar and loop steps in this statement is the number of **pattern changes**, not the number of lattice integrations, which can tend to infinity. If local loops close at several distinct stages, make the fixed-multiplier choices of the regrouping argument for this finite number of closures before choosing the auxiliary block. The claim uses a common admissible construction for the prescribed list. No uniform estimate over arbitrarily long chains at a fixed set of weak rates is asserted.

### Why the measured subtraction retains its smallness on earlier grids

Let $q_j$ be the joining grid for $r_j$ and $V_j$ the units of $U_j$ there, with the earlier-history bounds of Sections 2–3. At the first join we have $V_1=C r_1^{-\sigma_1-\eta}$ for arbitrary small $\eta>0$. Suppose the claim on the units holds at the $j$th join. Put $\alpha_j=M^{-D_j-1+\eta}$, $\beta_j=M^{D_j+1/8}$ and $k_j=(q_j-f_j)/n$ for the fixed matching end $f_j$. Choose $0<\eta<1/8$ so $\alpha_j\beta_j<1$. At this step the cover comparison has error at most $C V_j\alpha_j^i$ at every $0\le i\le k_j$ steps after $q_j$.

The finite cutoff coordinates of the end match differ from the measured ones by at most $C V_j\alpha_j^{k_j}$ at sufficiently late cutoffs for each fixed geometry. To see this, use the fixed test cell placed at positive distance, so no growing pressure cost or intermediate exponent loss is needed. Its terminal index can be a fixed number of steps finer than $f_j$. Take the upper limit against the fixed tests as in (8) of the main note and then increase the constant once to cover late cutoffs. The actual moments converge at fixed scales, and the matrix of the tests on the physical column tends to one. All coefficient errors in this assertion are in a fixed finite basis.

The earlier cost of the polynomial correction at step $i$ is therefore at most
$$
 C V_j\alpha_j^{k_j}\beta_j^{k_j-i}
   = C V_j\alpha_j^i(\alpha_j\beta_j)^{k_j-i}
   \le C V_j\alpha_j^i .
 \tag{11}
$$
This is the backward estimate on the polynomial section, including the bounded end coordinate map. In particular the polynomial with the actual measured coefficients costs $C V_j$ at $q_j$, and costs at most a fixed geometric factor per preceding step. The same cover controls must be used for the matched polynomial and its correction at this comparison. Merely estimating the measured coefficients separately and multiplying by the individual field norms would lose (11).

It follows that the actual signed remainder has admissible units $C V_j\alpha_j^i$ all the way to $q_{j+1}$. At the join use one new source variable for the difference as in the regrouping note. Its connections to the still external pattern at the next scale have the separation $r_{j+1}$, not $r_j$. They are controlled as in Section 2. When tracking period errors on a fixed array of copies of the entire chain, use the separation of those copies, which is larger still. For precision, along a segment of length $l$ with starting units $V$ and terminal units $V\alpha^l$, normalise at $d$ steps above its end by $V\alpha^l L_0^d$, $L_0\ge\alpha^{-1}$. At the upper endpoint this dominates $V$. At the lower endpoint one takes the product with the new constituents and pays only the fixed cost (5) of the regrouping note. One can also use the actual units $V\alpha^i$ at each step of this segment since the one-step ratio is then the fixed $\alpha^{-1}$. The earlier normalisation before the segment can be enlarged geometrically starting at $V$. Consequently there is no jump by an inverse small scale ratio in an inter-pattern estimate. More explicitly a contribution created $d$ elementary grids above a test with final separation $H$ has at most $C_0^d$ propagation cost in these units and gains $e^{-cM^dH}$. Each of the at most $h$ groupings contributes a fixed multiplier. The sum is bounded uniformly as in (7) of the regrouping note. The same estimate to the next merger uses that merger's terminal separation in place of $H$.

Induction gives
$$
 V_{j+1}=C_j V_j (r_j/r_{j+1})^{D_j+1-\eta}
                  r_{j+1}^{-\sigma_{j+1}-\eta}
$$
as sufficient units. At the last scale use Section 7 on $U_h$ to bound the measurement by $C V_h r_h^{a-\eta}$. The losses on the ratios telescope to $(r_h/r_1)^\eta$. Taking $2\eta<\epsilon$ proves (10). All uses of the cutoff upper limit occur at fixed positive scales. One may enlarge the observation threshold for the finitely many comparisons before taking the limit. Such thresholds are not part of the constants in (10).

For example with three groups at $r<s<t$ and output at zero the expression bounded by (10) is
$$
 \begin{aligned}
 C_{X_1 X_2 X_3}^b
 &-\sum_{d_i\le D_1} C_{X_1}^i C_{\Phi_i X_2 X_3}^b
  -\sum_{d_j\le D_2} C_{X_1 X_2}^j C_{\Phi_j X_3}^b\\
 &+\sum_{\substack{d_i\le D_1\\d_j\le D_2}}
       C_{X_1}^i C_{\Phi_i X_2}^j C_{\Phi_j X_3}^b .
 \end{aligned}
$$
Its two gains are $(r/s)^{D_1+1}$ and $(s/t)^{D_2+1}$ simultaneously. The fourth term is required. A triangle inequality on three separate two-scale comparisons would in general give a sum of errors instead.

The result is for a fixed nested chain. It does not allow arbitrary changes of the centre between signed propagation steps, although the last witness can move by Section 7. Nor does it provide bounds for an infinite sequence of mergers. The checks most relevant to (10) are (11) and the simultaneous mixed comparison of the regrouping note after each new subtraction.
