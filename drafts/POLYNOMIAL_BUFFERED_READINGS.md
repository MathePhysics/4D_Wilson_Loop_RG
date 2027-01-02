# Polynomial Estimates for F's Readings with a Time Gap

This note applies [the marked expansion](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L193) to the linear inputs of [F, Sections 12–13](YM4_Factoriality/YM4_Factoriality.tex#L1822). We keep the estimate in reflected norm. The [raw row calculation](POLYNOMIAL_RAW_ROW_SUMS.md#7-a-lower-bound-for-replacing-fs-actual-inputs) gives a quantitative reason to distinguish it from the first norm on the calibration probability.

## 1. The estimate

Let $Y$ be one unscaled real or imaginary path average from F. Write $\rho$ for its template diameter and $J$ for the index with $a_J\asymp\rho$. Its starting width is allowed to be finer by a fixed power of $J$. Require the uniform finite template geometry of F and keep the actual numerical division. At the output index $i$ all the observing indices satisfy $J=i+O(\log i)$. This includes the tensor tests with $\rho\asymp r a_l$ by taking $J$ at the template size, before multiplying by the external strength factors. Allow fixed margins in the geometric comparisons, as in F. Denote by $e_N$ the projection onto the global polynomial sector in the selected representation, and by $T_s$ its ambient heat semigroup.

For every $s_0>0$ and $A>0$, at $s=\rho i^{s_0}$ the result is
$$
      \|(1-e_N) T_s Y T_s\|_{\mathcal H_N\to\mathcal H}
        +\|e_N T_s Y T_s\|_{\mathcal H_N^\perp\to\mathcal H}
                           \le C_{A,s_0}i^{-A}.                     \tag{1}
$$
Here $Y$ acting on the Hilbert space means the multiplication operator constructed in F. The assertion is a bound on the off-diagonal blocks. Each whole sandwich has an approximation in operator norm by a finite linear combination of **heat-sandwiched polynomial point forms**, including the identity with heat. The degree needed is fixed after $A,s_0$. The estimate applies uniformly to families of translations and the finitely many shape types with the same margins.

## 2. The one-mark calculation

We give the details needed because the small loss $\rho^{-\epsilon}$ in the stated OPE theorem would be exponential in $J$. Also F uses perturbed paths in the microscopic observable. Use the proof **prior** to that loss, on a single slot, and the auxiliary division in place of the physical Wilson division.

**Initial mark.** Choose the joining grid $q=J+O(1)$ compatible with the straight construction, resolving all turns and nonincident clearances with slack. On a sampled path keep its own scalar through this stop. There are a bounded number of slots there. In taking the open estimates, [F, lines 1561–1569](YM4_Factoriality/YM4_Factoriality.tex#L1561) give the incidence bounds for the rounded graphs. Above the starting width use the common arm grouping of [F, line 1748](YM4_Factoriality/YM4_Factoriality.tex#L1748). Constants are uniform in the positions within the permitted translation boxes. A shift of the terminal stop by boundedly many levels costs a bounded factor. If the division for a tensor probe ends earlier on the fine side with $O(r)$ slots, moving it to the bounded count costs $O(r P_i/i)$ in the logarithm by F's marked rate, using the geometric sum of counts and the small power choice of $r$. A calibration-period divisor can be used in place of the cover divisor by the summable period comparison of [I, Proposition M.6(ii)](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2421). Retain its numerical ratio, including its dependence on the sampled path.

For a spatial centre choose a retained site within $O(a_q)$, using a translated history for that placement. The time coordinate is the time of the entire spatial curve. On the cover close the slots and select the one scalar mark as in [the selection estimate](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L308). The open coefficients are bounded through each slot, independently of all earlier lengths. Closing a bounded slot set and connecting it to the chosen site by boundedly many bonds costs a constant. Hence the isolated initial norm is $U\le C$, with no power of $\rho^{-1}$. This is the case with **no incoming point fields** in the calculation of $U$ in [the marked expansion](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L250). No differentiability of the sampled paths in the choice of position is needed.

**Isolated evolution.** Take an arbitrary fixed output weight $D$ and use the matching lemma of [the marked expansion](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L466). The weaker fixed exponents of [P's matching argument](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3235) suffice. We can take $a_1=M^{-D-1/4}$ and $b_1=M^{D+1/8}$. Match at the usual fixed end by the physical column $\Phi_K(v)$. At step $n$ from the joining grid towards that end the off-graph error is $O(a_1^n)$. The backward sum for the physical coordinates is bounded by
$$
                 C b_1 a_1^n\sum_{h\ge0}(a_1b_1)^h .
$$
Thus the difference costs $C a_1^n$ at every intermediate stop, with constants independent of the distance still to go. At the join the matched polynomial has bounded norm and its earlier history costs $C b_1^h$ at depth $h$. These estimates are precisely why one uses the isolated numerical matching before doing the reflected integral. For fixed $i$ the matching coefficients are bounded in late cutoff by the finite-dimensional end comparison. No uniform bound on those coefficients as $i$ grows is needed.

**Reflected array.** Choose a time and space subcell of compatible width $w\asymp s$ with a positive fraction of spare space. Take a finer end $j$ with $w/a_j$ large and bounded at fixed $D$. Then $n=(q-j)/\log_L M$ and $M^{-n}\asymp\rho/w$. For simplicity use the normalised fully reflected root $\mathfrak n$ of [the cell estimate](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L193). At fixed $D$ and any $\delta>0$,
$$
 \limsup_K \mathfrak n(Y_K-\Phi_K(v))
            \le C_{D,\delta}(1+J)^\delta(\rho/w)^{D+1/4}.           \tag{2}
$$
Here the polynomial and reading refer to one path first. The cell is chosen for a whole family with common placement margins. To check (2), apply [the reflected-integral argument](../Continuum%20Limit%20Drafts/OPE_YM4.tex#L514) in terminal units $a_1^n$. A discrepancy at the join costs $C e^{-c w/a_q}$ before rescaling. At the later steps use the weak discrepancy sum with renewed exponential in the period, and the same bound for connections to other cells. Above the join the scaled polynomial and path costs are covered by the geometric history bounds just given. At no point does the growing number of slots at the microscopic width occur as an unweighted prefactor. This use of the open estimates only requires the incidence, spacing and grouping verified for the graph arms.

For the small pressure exponent shorten to a cube of side $2L^t w$ with a fixed $m_0=(2L^t)^4$ cells as in [the variable-margin proof](POLYNOMIAL_INFINITE_VOLUME_ALGEBRAS.md#6-a-growing-energy-window). Fix $t$ first for $\delta$, then enlarge $w/a_j$ for that many marks. The passing contribution in terminal units is uniformly bounded relative to the passing mass since there are only a fixed number of terminal sites and labels. The failure term has a price $e^{-c X_j}$ against a fixed power of $1+X_j$ from the mass lower bound. Thus there is no growing power of $J$ from the terminal integral. The pressure comparison leaves $C(1+\log(2+J))/m_0$ in the logarithm per cell, up to a fixed constant. This proves (2) in the ordered limits. In the application $w/\rho\to\infty$, so there is room for every fixed choice of these constants. The proof works with a fixed larger physical observation period or on the calibration cube when it contains the shortened cube and the pressure comparison is used up to that period.

Integrate the estimates in the path law using the triangle inequality for the root, with the flat coefficients matched separately before integration. All paths for a given reading can use the same centre. The integrated mark is a single finite column. In particular the factor $i^{-A}$ never has to pay for the continuum of paths. The integral of the coefficients can be defined at finite cutoff where only finitely many rounded words occur with the chosen subdivisions, or by integration of the bounded fixed-index coefficients.

## 3. Interpreting the signed estimate

At fixed $i$, take a cluster value of the numerical column as $K$ increases in the prescribed histories. The reflected root controls the interval norm by [P, lines 3417–3421](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417). For the selected law use the preparation in the two end intervals as in [F, line 1794](YM4_Factoriality/YM4_Factoriality.tex#L1794). The sharp row interpretation of $Y$ follows from F and the fixed-width multiplier identity in [the local generation note](POLYNOMIAL_FACTORIALITY_LOCAL.md#3-one-occurrence-per-reflected-cell). The point column is identified by separated approximation at fixed $i$ on the same space. Here are details on using interval powers for the **difference**.

At each fixed power, each cell selects either the reading or a polynomial. First approximate each polynomial in its own subcell by its Wilson representatives from P. The cost in the trace inequality tends to zero by that cell estimate with all other factors at fixed $i$ and fixed margins. For the remaining mixed product, the reading factors can be clipped by the square estimate in F with strictly positive gaps, keeping the other Wilson columns between their own separated heat margins. Equivalently use the interval forms separately on the consecutive cuts and the product identity for bounded clips. In estimating a clipping error with other unbounded Wilson factors, the time Hölder bound needs the root of the clipped-off part in the reading cell. For a **single** occurrence this follows by Cauchy–Schwarz inside the whole reflected array. For a clip at $L$ the root is bounded by
$$
       \mathfrak n(|Y_K|^2)^{1/2}\,
                         \mathfrak n(1_{\{|Y_K|>L\}})^{1/2}.
$$
After shortening to a fixed cube the latter root tends to zero at fixed $i,w$ by the ordinary second moment, with a fixed root exponent. The former is finite by F's square estimate. One can take the fixed working cube large compared with the reading before using the square estimate. Thus the cutoff expectations of the powers really are those of the limiting interval difference, with the auxiliary approximation parameters removed at each fixed power. Apply (2) to the original unexpanded difference at the cutoff, then pass to the limits and take the power root. The end constants disappear. Padding gives the symmetric sandwich bound at $s$.

Every polynomial sandwich commutes with $e_N$. Indeed $e_N$ commutes with time translations and with the graph entries. On a fixed pair of energy bands smear by an approximate identity and pass to the sharp block. Reinsert the heats and sum. The argument applies with complex coefficients as well. Thus taking $\delta=1$ for example and choosing $s_0(D+1/4)>A+1$ proves (1).

For a fixed retained family the same proof bounds the **full** error by a signed polynomial column in the physical Hilbert space with the same rate. By the spectral theorem one also obtains, for $\Lambda\le c/s$,
$$
    \|1_{[0,\Lambda]}(H)[e_N,Y]1_{[0,\Lambda]}(H)\|
                      \le C_{A,c,s_0}i^{-A}.                       \tag{3}
$$
Undoing the two heat factors costs at most $e^{2c}$.

## 4. What the estimate gives on the row probability

On the selected space write $y=Y\Omega$. By F's identification of the heat with a compressed translation, for each $s>0$
$$
               T_s y=\mathbb E[\tau_s y\mid\mathcal F_0^c].
$$
The polynomial representative produced in Section 3 has vacuum column $z_s=T_s b_\Phi\Omega$ in the sense of energy bands. It belongs to $\mathcal H_N$ and the *full* interval estimate gives
$$
 \|\mathbb E[\tau_s y\mid\mathcal F_0^c]-z_s\|_{L^2}
                                     \le C_{A,s_0}i^{-A}.           \tag{4}
$$
Reflection gives the same prediction for a reading a time $s$ in the past. With a finite list in the same row one can thus compare the **conditional means** using any Lipschitz decision with a polynomial Lipschitz constant and polynomially many arguments. Use the first norm bounded by (4) and sum over the arguments, choosing $A$ afterwards. This use of a nonlinear function is an estimate in the row probability. It does not put the result in the polynomial sector.

For a shifted probability law the expression to be predicted is instead $\mathbb E[k(x-Y)\mid\mathcal F_0^c]$ for the reading at the other time. Inserting the prediction in $k(x-\mathbb E[Y\mid\mathcal F_0^c])$ changes this expression. Even their conditional second moments as laws in $x$ differ by $\operatorname{Var}(Y\mid\mathcal F_0^c)$ for a density $k$ with finite second moment. More directly, [the exterior comparison on the calibration cube](POLYNOMIAL_RAW_ROW_SUMS.md#8-adding-data-beyond-a-growing-multiple-of-the-template-size) excludes a scalar replacement computed from a distant row alone with the required accuracy. The two arguments use their own probability spaces and do not transfer a calibration bound by formal identification of the states.

## 5. Linear combinations and the obstruction to taking decisions

A linear combination of the readings in one cluster, with total absolute coefficient at most $C i^P$, has the same conclusion at a margin exceeding the extent of its times by at least $\rho i^{s_0}$ on each side. Use $A+P+1$ for the individual approximations and keep the actual times of the matched columns. This covers the two-square statistic and the alternating tensor statistics of F. A product of a fixed number of these **at separated times** can be treated by telescoping with positive gaps allocated to both sides of each factor. For the remaining factors a polynomial bound at such margins follows by the same one-mark cell estimate before taking the difference, stopping at the joining scale and padding. All required orders are fixed before the cutoff limit.

There is no uniform estimate here for two successive factors with zero intervening gap. Even for just two multipliers, writing $e=e_N$ and $Q=1-e$, the expression $QY_1Y_2e$ contains $QY_1QY_2e$ as well as $QY_1eY_2e$. A bound between low-energy bands on $QY_2e$ leaves its high-energy output unconstrained. Nor is a bound on $T_s(Y-Z)T_s$ a first-norm estimate of the raw sample difference. The scalar perturbations in [the coupling argument](POLYNOMIAL_FACTORIALITY_REPLACEMENT.md#2-a-replacement-lemma-for-f) are genuine positive probabilities. Replacing the shifted density there by a function of a signed marked column requires an additional argument. The estimate obtained here identifies the information already available from the marked calculation and the place where its application stops.
