# The conditional action of the reached Wilson arrays

Use exactly the joint probability in [the reached prediction error (7)](YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid) on the selected sequence, with its hypotheses. Write $F$ for the observed links and $Z$ for the two arrays of target links, both at index $r=i-O(\log i)$. Here $Y=y(Z)$ denotes the difference of the two bounded target predictors, $|y|\le M$ with the factor two included in $M$. Keep their common microscopic configuration and their orientation conventions. The bounds below have no supremum over the values of the observation. They refer to the entire array at once.

Take product Haar probability for reference in both coordinates, and denote the density by $p(f,z)$ and its first marginal by $p_F$. At the measured grid the action on $z$ is precisely
$$
                     A(z;f)=-\log p(f,z)+\log p_F(f).
$$
If more reached links are included in the density, first restrict the $F$ coordinates to $f$ and integrate the other unwanted links. There is no separate smooth likelihood of a projection onto some of the very same coordinates. Such a projection has a delta kernel. In particular the likelihood below belongs to the integration to a strictly coarser scale.

## Integrating to coarser Wilson grids with the observation fixed

Write $J$ for the union of the determining regions of the four arrays in the microscopic variables, using the truncated rules in the delayed calculation. The independent random numbers in their construction are integrated in the kernels below. All sizes of regions and all choices of mesh in what follows are fixed before the microscopic limit. Let $N$ be the total number of links in $(F,Z)$, so $N\le e^{C i}$. The final normalised chord at $r$ in each region gives, for the joint kernel $k(f,z\mid U_J)$,
$$
 e^{-C iN}\le k\le e^{C iN},\qquad
 |D_1\cdots D_m k|\le C_m(1+i)^m k .                             \tag{1}
$$
Use unit left-invariant coordinate derivatives in any order, including repetitions. Before averaging over the preparations the kernel is a product over links of the chord densities, of strength at most $C i$. Its logarithm is a sum of single-link terms with bounded derivatives times this strength. Take the derivatives there, before the average. This proves (1) for the forward kernel and every mixture of it with mixing weights independent of $f,z$. It does not differentiate a choice of gauge, a threshold, a target predictor or the preparations.

For each compatible $j$ with $i^{3/4}\le j<r$ use the straight Wilson grid at spacing $a_j$ as the integration variable $v$. Denote its law on the needed neighbourhood of $J$ by $\lambda_j$. To cover also different grid phases or reflected conventions at the four patches, the forward uniforms for this integration grid may be taken independently of those for $F,Z$, **given the same microscopic field**. This gives an exact disintegration of the same $p$ at every $j$. The $j$ grids may be drawn in one continuing chain. No independence of the observed arrays in their joint law is made. In particular the only variable conditioned on for the final prediction problem is $F$.

Let $K_j(v,du)$ be the product-seed reverse construction of [the selected local comparison (1)](YM4_Delayed_RG.md#local-reverse-sampling-on-the-selected-sequence) with reach $\rho_j=C j^{62}a_j$. Set
$$
 \begin{split}
 L_j(f,z\mid v)&=\mathbb E[k(f,z\mid U_J)\mid v],\\
 \widehat L_j(f,z\mid v)&=\int k(f,z\mid u)\,K_j(v,du),\\
 q_j(f,z)&=\int\widehat L_j(f,z\mid v)\,\lambda_j(dv).
 \end{split}                                                       \tag{2}
$$
Thus the approximate action at the integration grid, relative to $\lambda_j$, is $-\log\widehat L_{j,F}(f\mid v)$ up to the constant $\log q_{j,F}(f)$, using a subscript $F$ for integration in $z$. More explicitly, given $v$ it is minus the log of an integral over independent reverse and forward seeds of a product of the final single-link densities on the observed links. Each factor before this integral uses only seeds and reached arguments within its prescribed enlarged support. A shared seed is integrated once. The posterior on $v$ is integrated out in $q_j(z\mid f)$.

In ordered upper limit, with $\epsilon_i=C\exp(-c i^{9/8})$ and constants allowed to change, one has
$$
  \sum_j\int \|L_j(\cdot\mid v)-\widehat L_j(\cdot\mid v)\|_1\,
                     \lambda_j(dv) \ \le\ \epsilon_i .             \tag{3}
$$
Indeed in the selected comparison retain the position count at level $l\ge j$ as $e^{C i+C'l}$, using the actual enclosure of $J$. The signed estimate per draw is $Ce^{-c l^{3/2}}$ from the fixed-size comparison around that draw. The inner transfer radius may be taken of order $\rho_j$ as there. Its ratio to the reverse margins is at least of order $j^2$ and no outside data are even needed here. In particular the fixed comparison constants do not use the diameter of $J$. Summing $e^{C i+C'l-c l^{3/2}}$ over $l\ge j$ and then the prescribed $j$ gives (3), since $j^{3/2}\ge i^{9/8}$. Apply the forward kernel $k$ to the two joint laws with $v$ held, by variation contraction. All kernels are finite-cutoff kernels first. If necessary average the reverse comparison under the joint site gauge action on its arguments and its output, using covariance of the true joint law. Haar site variables can be taken independently at sites, with the same restrictions to shared vertices. This preserves locality and the bound.

There is **no requirement that $\rho_j$ be below the temporal separation** in (3). When the dependency sets are disjoint the conditional kernel in (2) factors on those sets. When the sets meet this proof uses the full product-seed integral and makes no factorisation of the integrated likelihood.

## Error for the logarithm and the derivatives in the observed and free links

For any two positive normalised densities $P,Q$ obeying (1), with $\eta=\int|P-Q|$, one has
$$
             \int P|\log(P/Q)|\le (1+2C iN)\eta .                \tag{4}
$$
Indeed $P\log(P/Q)$ on $P\ge Q$ is at most $(P-Q)|\log(P/Q)|+(P-Q)$; on the other set $P\log(Q/P)\le Q-P$. The loss is logarithmic in the reciprocal lower density. Thus (3) implies the same summed error $\epsilon_i$, with a reduced exponent constant, in all of the following first norms under the true joint laws:
* the log likelihood error on the integration grid, both with and without $Z$,
* the log posterior density error for $v$ given $F$, by subtracting the marginal log error,
* the conditional action error $\widehat A_j-A$, where $\widehat A_j=-\log q_j+\log q_{j,F}$ on $(f,z)$.

Here the normaliser error uses (4) on the marginal densities after variation contraction. This is valid even with the full observation in the denominators.

For the derivatives in the $F,Z$ variables let $B=D\log(P/Q)$. The invariant-coordinate Haar integration by parts identity
$$
 \int P B^2=-\int(P-Q)\big(D B+B D\log Q\big)
$$
follows from $PB=D(P-Q)-(P-Q)D\log Q$. Its right side is bounded by $C(1+i)^2\eta$. For another invariant coordinate $E$ use
$$
 \int P(EB)^2=-\int P B\big(E^2 B+(EB)E\log P\big)
                 \le C(1+i)^4\sqrt\eta .
$$
No derivatives have been interchanged. In particular ordered products on a single group cause no commutator remainder. Apply these identities first conditional on $v$ for the likelihood, then to $p,q_j$ and their $F$ marginals for the conditional action. There are at most $C N^2$ derivative pairs. By Cauchy–Schwarz in the mixing law and the exponential reserve in (3),
$$
 \sum_j\mathbb E_p\left[
    |\widehat A_j-A|+
    |\nabla_{f,z}(\widehat A_j-A)|^2+
    \sum_{D,E}|ED(\widehat A_j-A)|^2\right]\le C e^{-c i^{9/8}}. \tag{5}
$$
The corresponding derivative estimates for $\log(\widehat L_{j,F}/L_{j,F})$ apply in $f$. These estimates do not differentiate the reverse sampler in $v$. In particular (5) compares two Hessians. It gives no sign for either one.

## Effect on the prescribed conditional variance

Let $d_{i,j}^2$ be the minimum integrated squared error for the **same** function $y(z)$ given $f$ under $q_j$. The predictor can be clipped to $[-M,M]$. Comparing each bounded loss before taking the infimum in both directions gives
$$
                  \sum_j |d_i^2-d_{i,j}^2|
                         \le 4M^2\epsilon_i=o(bh).                \tag{6}
$$
This applies to the schedules of (7) in the delayed RG calculation, including either polynomial choice of the time separations. One can also keep the true conditional means as competitors. The squared distance in $L^2(p_F)$ between true and approximate predictors is bounded by $8M^2\|p-q_j\|_1$ by the conditional mean square identity. Hence the log approximation does not entail an uncontrolled change in the optimal predictor. The estimates are uniform in the bounded target at fixed cutoff and pass to the ordered limits of the risks as in the definition of $d_i^2$.

What remains in the integral can be written without any posterior differentiation. Put
$$
 W_f(v)=\widehat L_{j,F}(f\mid v),\qquad
 M_k(v,f)=\int y(z)^k\widehat L_j(f,z\mid v)\,dz\quad(k=1,2).
$$
Then
$$
 d_{i,j}^2=
 \int df\,\left\{\int M_2\,d\lambda_j-
       \frac{(\int M_1\,d\lambda_j)^2}{\int W_f\,d\lambda_j}\right\}.
$$
When the time regions overlap in the reverse computation, the same reverse seeds can enter $W_f$ and the target in $M_k$. Their law under the observation is weighted by the product of chord factors. The independent law before this weighting does not give an independent law afterwards. Equations (3)–(6) control the errors of this joint action at the indicated scales. They do not prove that its variance is small.

## Controlling the effect of the likelihood on the risk by nested observed regions

There is a separate comparison for the size of the likelihood correction itself. In this argument continue the forward grids **from the observed arrays**, with their same phase and orientation in their respective endpoint regions. This is possible by extending those forward computations before restricting to the observed links. In an enlargement of either endpoint region the original forward rules use only the original microscopic variables and the local forward uniforms. Complete the forward draws there with fresh uniforms where needed, retaining those already used. In particular this comparison uses the reached grid with its own conditional distribution. There is no identification with a labelled state.

Write $D$ for the two observed regions defining $F$ at index $r$, $D^{+u}$ for their $u$ enlargement and $D^{-u}$ for their erosion. Use link centres and leave a few mesh units of rounding in every margin. For any list $C$ of links set
$$
             \mathcal R(C)=\|Y-P_C Y\|_2^2 .
$$
Here $Y$ remains the original target throughout. Choose $t_j=C j^{62}a_j$, $j<r$, such that the $10t_j$ enlargements of the endpoint regions are disjoint from the determining regions of the targets, and from the opposite endpoint. Take $j\asymp i$. Denote the continued grid by $V_j$ and put
$$
             C_j^-=V_j|_{D^{-t_j}},\qquad C_j^+=V_j|_{D^{+t_j}}.
$$
In particular for the original, prescribed $F$,
$$
 \mathcal R(C_j^+) - C M^2 e^{-c j^{3/2}}
           \ \le\ d_i^2\ \le\ \mathcal R(C_j^-) .                 \tag{7}
$$
Use the truncated forward conventions of the delayed experiment. For untruncated rules allow the corresponding total-variation error also on the right.

Indeed all forward computations of $C_j^-$ from $r$ down to $j$ fit inside $D$, since the sum of the truncated radii is $O(j^2 a_j)$. The extra forward randomness is independent of $Y$ given $F$. Therefore
$$
 \mathcal R(C_j^-)-d_i^2=
          \|P_FY-P_{C_j^-}Y\|_2^2 .                               \tag{8}
$$
For the other direction apply the selected reverse comparison (1) of the delayed calculation from $j$, **stopping at $r$**. Its proof draws the earlier grids in order, so stopping there just omits subsequent terms in the variation sum. Use the endpoint regions separately in their own orientations. Hold the microscopic arguments around the opposite endpoint and targets as exterior, so the two comparisons compose. This gives a draw of $F$ from $C_j^+$ independent of $Y$ given $C_j^+$, to joint variation error $C e^{-c j^{3/2}}$ including $Y,C_j^+$. Apply the optimum clipped $F$ predictor to the draw and average its private randomness. Jensen and bounded loss prove (7). This uses no approximation of the conditional means by smooth functions of links.

More precisely in the true law
$$
 \|P_{F,C_j^+}Y-P_{C_j^+}Y\|_2^2
                      \le C M^2 e^{-c j^{3/2}}.                   \tag{9}
$$
Compare the two optimal risks with and without $F$ to their values in the simulated joint law, where they agree. Hence the part of the posterior change affecting the conditional mean, beyond the inside pins, is at most
$$
 \mathcal R(C_j^-)-\mathcal R(C_j^+)+ C M^2 e^{-c j^{3/2}}
 =\|(P_{C_j^+}-P_{C_j^-})Y\|_2^2+C M^2e^{-c j^{3/2}} .
$$
For fixed $F$ the term on the right still measures the information in a boundary neighbourhood. Omitting it would require justification.

## A simultaneous choice when using the freedom of spatial subtraction

In the proof of the scalar pairing one may choose the far record. For this application there is a way of paying the preceding boundary cost **once for all the indicated scales**, including an arbitrary number of adjacent positions. It gives a hard restriction on the coarser grid in place of the likelihood to accuracy $o(bh)$ in risk. This conclusion uses the freedom to choose the far record and is stronger than what (7) alone gives for one prescribed region.

Use $h\asymp i^{-6}$, $G=h^{2/3}$, and allow $b\asymp a_i^{1/2}$, $\ell\asymp b i^{-8}$ with compatible rounding. These choices satisfy $b=o(h)$, $(w+\rho+\ell+b^2)/b=o(h)$ and $\rho=o(\ell)$. Thus the two-window proof, including its time reversal summation and its error bound in the scalar pairing, applies. Keep the targets and hence $Y$ fixed. Place the two far regions at times $\ell/4$ and $b-\ell/4$ with initial temporal half-width $\ell/100$. Use the spatial bases of (7) of the delayed calculation with distance $3G/2$ and the same outer enlargement. Denote these regions by $D_0$. Let $D(u)=D_0^{+u}$ for $0\le u\le \ell/100$. All these choices have ample clearance from the targets, from each other, and from the two end faces. They are available for the **upper** comparison in (8) of the delayed calculation: the physical display on the far bases, with the finer index there, can simulate the observed $r$ links jointly with the targets. Its extra margins are $o(\ell)$, and the spatial clearance stays greater than $G$. The two original measured windows defining the odd table are unchanged, and these additional far measurements can be included in the far subtraction. The table still differs from $Y$ by $o(\sqrt{bh})$ in second norm. This last use does not require that the new bases cover the two original measurement windows.

Take the coarsest compatible $j_*$ with $a_{j_*}\asymp \ell i^{-72}$ and all steps $j_*\le j<r$. This includes order $i$ successive integrations up to a fixed factor. Let $t_*=\max_j t_j=O(\ell i^{-10})$. Fit $N_i=\lfloor i^8\rfloor$ disjoint successive intervals $[u-3t_*,u+3t_*]$ in the allowed range. All observations at all radii are restrictions of the **same** two forward arrays, chosen before making the comparisons. Set
$$
                   R_r(u)=\mathcal R(V_r|_{D(u)}).
$$
This is decreasing. It is bounded by $\mathbb E|Y|^2\le C_v b$ by the row Gram and delayed prediction estimates. Hence one of the intervals satisfies
$$
             R_r(u-3t_*)-R_r(u+3t_*)\le C_v b/N_i .               \tag{10}
$$
The argument is in the limiting law, using a common extraction for the finite list at fixed $i$. There is no choice based on an individual sampled configuration.

For this $u$ and every $j$ let $C_j^\pm$ refer to $D(u)$. Generate $C_j^+$ from $V_r|_{D(u+3t_*)}$ by the local forward computation. Conversely $C_j^-$ suffices for the reverse simulation of $V_r|_{D(u-3t_*)}$. These inclusions follow from the distance margins and do not require exact equality of erosion and inverse enlargement on a lattice. Consequently
$$
 R_r(u+3t_*)\le\mathcal R(C_j^+)
       \le\mathcal R(C_j^-)\le R_r(u-3t_*)+C M^2 e^{-c j^{3/2}} .
$$
Use (8) for $F=V_r|_{D(u)}$. This proves simultaneously
$$
 \sup_{j_*\le j<r}\|P_FY-P_{C_j^-}Y\|_2^2
          \le C_v b i^{-8}+ C M^2 e^{-c' i^{3/2}}=o(bh).          \tag{11}
$$
Thus for these measured regions one can replace the action modified by the full observed likelihood, **in its effect on the prediction of $Y$**, by conditioning just on the inside coordinates of a coarser reached grid. No lower Hessian estimate for a realised likelihood is used. The prediction error for $Y$ on those inside coordinates still remains. Equation (11) bounds the difference of two predictions, not the distance of either one from $Y$.

## Integrating the target to the very same level

With this choice of regions take $T_j$ to be the reached links in the $t_j$ enlargements of the two target supports, continuing their forward computations in their respective orientations. Take $Y_j=P_{T_j}Y$ on the joint law. Applying reverse simulation stopped at $r$ this time at the targets yields
$$
                  \sup_{j_*\le j<r}\|Y-Y_j\|_2^2\le C_v\ell .      \tag{12}
$$
Indeed use as exterior an earlier bounded predictor at $b$ minus a later one at zero, with temporal supports of width $w$. Its squared error for $Y$ is $O_v(w+\ell+\rho)$ by (6) and the endpoint Gram estimate in the delayed calculation. In the simulated joint law $Y$ is drawn via the target arrays independently of that exterior predictor given $T_j$. The minimum squared risk on $T_j$ in that law is therefore bounded by this comparison error plus $O(M_v^2 e^{-c j^{3/2}})$, with $M_v$ a common bound on the two variables. Transfer the minimum risk back by the same bounded loss comparison. All separations hold uniformly in $j$. Use a conditional expectation, or equivalently the reverse average of $y$ with exponentially small additional squared error. Both admit gauge-invariant versions since $y$ is invariant, the forward laws are covariant, and the conditional prediction is unique in second norm.

Combining (11) and (12) by the triangle inequality and contraction gives
$$
 \sup_{j_*\le j<r}
 \big\|(Y-P_FY)-(Y_j-P_{C_j^-}Y_j)\big\|_2
                     \le C_v\sqrt b\,i^{-4}=o(\sqrt{bh}).         \tag{13}
$$
The second residual involves only the joint law of reached links at index $j$. In particular one can perform the comparison at $j_*$, where $b/a_{j_*}$ is of order $i^{80}$. The posterior there can be computed by restricting the joint density of $T_{j_*},C_{j_*}^-$ to the observed coordinates and normalising. One should not equate this marginal density on disjoint patches with the action on a complete torus. One can always integrate the other variables of the joint law.

The norm in (13) is the precision needed for a residual **norm** bound at the scale of the scalar pairing. For comparing **squared risks** at that precision, (11) gives $o(bh)$ directly for the unchanged $Y$. A triangle inequality using (12) alone would lose precision for a general $O(\sqrt b)$ residual. Instead use the same target simulation with $C_j^-$ retained in the exterior. It gives
$$
 \|P_{T_j,C_j^-}Y-Y_j\|^2\le C M^2 e^{-c j^{3/2}},
$$
by comparing the two minimum risks as in (9). Hence the projections on $C_j^-$ of $Y$ and $Y_j$ differ in second norm by at most $C M e^{-c' j^{3/2}}$. Moreover $\|Y\|^2-\|Y_j\|^2=\|Y-Y_j\|^2$. Subtract the squared norms of the predictions, and use (11) and (12), to obtain
$$
 \sup_{j_*\le j<r}\left|R_r(u)-
                  \mathbb E\operatorname{Var}(Y_j\mid C_j^-)\right|
                        \le C_v b i^{-8}=o(bh).                  \tag{14}
$$
This last estimate does not assume that the risks themselves are already $o(bh)$. The common interior conditional variance in (14) has not been bounded by that order.
