# Conditioning on regular patches with the normalisation kept

Use the target $Y$, observations $F$ and true selected reached law $\nu$ of [the variance (7)](YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid). All the following comparisons are of optimal prediction errors. They allow the predictor to change with the probability law. Suppression of the change in error is different from suppression of the resulting error.

## Exactly what has to be paid on the exceptional configurations

Write $m=\mathbb E_\nu[Y\mid F]$, $d^2=\mathbb E_\nu|Y-m|^2$. Let $S$ require the local small-field decisions to pass. Set $D=S^c$, $p=\mathbb P_\nu(D\mid F)$ and $\epsilon=\mathbb P_\nu(D)$. The normalised probability used here is $d\nu_S=1_S d\nu/(1-\epsilon)$, with its own observation marginal and, on each admissible observation, the density divided by the corresponding conditional partition integral. Its risk $d_S^2$ satisfies
$$
 d^2-(1-\epsilon)d_S^2
 =\mathbb E_\nu[1_D |Y-m|^2]
 +\mathbb E_\nu\frac{|\mathbb E_\nu[1_D(Y-m)\mid F]|^2}{1-p}.     \tag{1}
$$
The quotient is zero at $p=1$. This follows by centring again at $\mathbb E_\nu[Y\mid F,S]$ on $S$. At $p\le1/2$ the quotient is bounded by $\mathbb E_\nu[1_D|Y-m|^2\mid F]$ by conditional Cauchy–Schwarz. On the other fibres use the trivial upper bound for the whole loss there, $\mathbb E_\nu[|Y-m|^2\mid F]$. It follows that
$$
 |d^2-d_S^2|\le
 \frac{\epsilon d^2+2\mathbb E_\nu[1_D|Y-m|^2]
             +\mathbb E_\nu[1_{\{p>1/2\}}|Y-m|^2]}{1-\epsilon}.   \tag{2}
$$
This bound does not require any pointwise lower estimate on the conditional partition integral.

## Array estimate for local large fields

Let $a=a_i$, $h\asymp i^{-6}$, $a_r\asymp i^{179}a$. Use either the original delayed schedule or the wider scale choice of [the reached action calculation](YM4_Reached_Conditional_Action.md#A-simultaneous-choice-when-using-the-freedom-of-spatial-subtraction). We use $\|Y\|_2^2\le C_v b$, $|Y|\le M$ and $\|Y-(v_b-v_0)\|_2^2\le C_v(\ell+w+\rho)\le C_v b i^{-7}$, with notation as in those proofs.

Consider up to $i^B$ prescribed boxes, each of diameter at most $i^A$ at grid $r$, with any fixed powers $A,B$. Use fixed positive plaquette thresholds. On each relevant forward patch take a common extension of the grid over the small extra spatial distances considered below. The boxes may for instance be centred at specified positions in the unobserved band. Enlarge by any fixed polynomial decision margins first. Translate the entire list by $N=\lceil i^{B+13}\rceil$ successive spatial shifts $x_j$ of step $C i^{A+1}a_r$ rounded to compatible grid translations. Denote by $D_j$ the event of a failure on that translated list.

In the selected law
$$
 \frac1N\sum_j 1_{D_j}\le C i^{-10}
       \quad\text{except with probability } C e^{-c i^2}.           \tag{3}
$$
Indeed for each original box the copies are disjoint and lie in one larger box of fixed polynomial diameter. The [simultaneous sparsity calculation](YM4_Local_RG.md#simultaneous-sparsity-in-a-fixed-physical-cube) bounds the count of failures by $C r^3$. For the exponent use the proof there: the cell spacing $b_r\asymp r^{1/64}$ gives at least $c r^3/b_r^4$ separated failures, each paying $e^{-c b_r}$ against a polynomial position count per failure. Thus the exponent after the union bound is at least $c r^3/b_r^3$ before weakening. Transfer each larger box separately on a fixed physical patch by the selected sixteenth-root estimate, with the local truncated rules and independent seeds averaged. The truncation error $O(e^{-c r^2})$ suffices. Sum over the polynomial list. The same calculation works for a fixed number of orientations and thresholds. This concerns the original probabilities before the regular restriction and has no volume charge for the rest of the spatial array.

For the original $F$ hold it and $Y$ unchanged as $j$ varies. For $p_j=\mathbb P(D_j\mid F)$, (3) gives
$$
 \frac1N\sum_j 1_{\{p_j>1/2\}}
 \le 2 C i^{-10}+2\mathbb P(\text{exception in (3)}\mid F).
$$
Multiply both estimates by $|Y-m|^2$ before integrating. Since $|Y-m|\le2M$, the average of the two exceptional terms of (2) is $O_v(b i^{-10})+O_M(e^{-c i^2})$. The same averaging handles $\epsilon_j d^2$. Each $\epsilon_j=o(1)$ uniformly by the one-plaquette bound and the polynomial counts. Consequently
$$
              \frac1N\sum_j |d^2-d_{D_j^c}^2|
                     \le C_v b i^{-10}+C_M e^{-c i^2}.             \tag{4}
$$
This is a comparison with **normalised** regular measures for a translated list of local regions. In particular an allowed deterministic placement within a polynomial grid distance has error $o(bh)$. The displacement in physical space is exponentially small. It is not permissible to choose a different placement after looking at the defects.

## Fixed local patches for the movable far region

For the choice of far region with the margins in (10)–(11) of the reached action calculation, (4) can be strengthened to the original list without translating its locations. Use the wider schedule $b\asymp a_i^{1/2}$ there. Let $\tau_x$ denote spatial translation of all the variables, using the same grid phase and extending the forward arrays as needed. All the shifts above are $o(t_*)$ in its notation. The jointly translated $F$ is between the two bounding region observations in (10), as is $F$ itself. Therefore
$$
    \|(P_{\tau_x F}-P_F)Y\|_2^2
        \le 4\{R_r(u-3t_*)-R_r(u+3t_*)\}\le C_v b i^{-8}.
$$
Indeed compare each projection to the one on the smaller field. By translation invariance of the selected limit and the independent forward draws, $\tau_x m=P_{\tau_x F}\tau_x Y$. Here one can take the optimal predictions on the common limiting arrays of bounded families. At fixed $i$ the last chord gives uniform derivative bounds and positive lower bounds for the finite marginals, so conditional means built from bounded targets supported on the separate target grids have continuous uniformly bounded versions in $F$ with constants allowed to depend on $i$. Equivalently take the joint limits of the finite predictions. The translations are on the common compatible mesh before increasing $i$.

The positive-clearance packet column belongs to the spatial momentum domain by the spectral cone bound. Hence
$$
 \|\tau_xY-Y\|_2
 \le 2\|Y-(v_b-v_0)\|_2+2|x|\,\||\mathbf P|v\|
 \le C_v\sqrt b\,i^{-4}
$$
on this schedule. It follows that the centred residual and its translates differ by $O_v(\sqrt b\,i^{-4})$ in second norm. For $D=D_1$ (take $x_1=0$), translation of $\{p>1/2\}$ involves conditioning on $\tau_x F$, so direct replacement by $\{p_j>1/2\}$ is not justified. Instead use a common larger observation $F^+$ from the upper end of the interval (10).

For any fixed $F$-measurable $m$ as above and any event $D$, the second term in (1) on $p>1/2$ is at most
$$
         \mathbb E_\nu[1_{\{p>1/2\}} |Y-m|^2].
$$
To handle this term without moving the conditioning field, the following comparison uses smaller and larger observation lists independently. For a list $H$ define $d^2(H)$ and $d^2_S(H)$ as the two risks for that list. For every translated patch $D_j$ we have
$$
 d^2_{D_j^c}(F^+)\le d^2_{D_j^c}(\tau_{x_j}F)
                          \le d^2_{D_j^c}(F^-),
$$
where $F^\pm$ are the two fixed observations in (10). Apply (4) separately to these two lists and use $d^2(F^-)-d^2(F^+)=O_v(bi^{-8})$. To translate the target as well, use the distance-to-subspace inequality
$$
  |d_{D_j^c}(\tau_{x_j}F;\tau_{x_j}Y)
           -d_{D_j^c}(\tau_{x_j}F;Y)|
          \le (1-\epsilon_j)^{-1/2}\|\tau_{x_j}Y-Y\|_2 .
$$
It gives an $O_v(\sqrt b\,i^{-4})$ error in root risk. By translation invariance the first risk is $d_{D^c}(F;Y)$. Averaging the squared bounds for the distances of the root risks and using $|\sqrt x-\sqrt y|^2\le |x-y|$ gives
$$
                   |d_{D^c}(F;Y)-d(F;Y)|^2
                           \le C_v b i^{-8}=o(bh).                \tag{5}
$$
One can avoid any continuity issue with finite-array predictors after imposing a local pass by translation of the entire experiment in the limiting probability space. The plaquette threshold has null boundary by the final chord law, and the measured arrays on a fixed index are finite.

Only polynomial lists are used in these estimates. The whole unobserved band has exponentially many links in these units. Equation (5) transfers a root risk at the scale $o(\sqrt{bh})$ between its two normalisations. It does not show that either risk vanishes at that scale.

The difference of squared risks can also be made $o(bh)$ with a shorter lag in the wider schedule. Specifically use $\ell=b i^{-16}$, $b\asymp a_i^{1/2}$ and $h\asymp i^{-6}$ with compatible rounding. Keep $t_*\asymp \ell i^{-10}$ by the choice of coarsest index in the reached action proof. All polynomial-in-$i$ spatial shifts in units $a_r$ still fit in this margin, and $w+\rho=o(\ell)$. The $i^8$ disjoint intervals used in (10) there still fit. Hence the difference between the two bounding unconditioned risks remains $O_v(b i^{-8})$. Now $\|\tau_x Y-Y\|\le C_v\sqrt b\,i^{-8}$. Each of the two normalised root risks being compared in the translation is at most $C_v\sqrt b$, by the second moment of the target and $\epsilon_j=o(1)$. The translation therefore costs $O_v(b i^{-8})$ in squared risk. Use the same two fixed bounding lists and average the inequalities for the squared risks directly. This proves for the prescribed list of patches on this schedule
$$
             |d_{D^c}^2(F;Y)-d^2(F;Y)|\le C_v b i^{-8}=o(bh).
                                                                    \tag{6}
$$

## Large connected components on the whole array with the original $F$

The same probability argument controls an exceptional event across the **entire** growing enclosure. In each reached patch join two failing plaquettes when their lattice distance is at most $r^A$, for any fixed $A$. Put $S_{\rm loc}$ equal to the event that every box of side $r^{A+5}$ has at most $C r^3$ failures. Then every connected component has at most $C r^3$ plaquettes. Otherwise its first $\lfloor C r^3\rfloor+1$ vertices in a connected exploration would fit in a single such box. One may increase the exponent of the box by one to account for rounding. This argument concerns plaquette failures, without assigning a size bound to an arbitrary analytic interaction.

For each box the proof of (3) retains the rate $C e^{-cr^2}$. Cover the growing enclosure by at most $\exp(C'i)$ such boxes including translated offsets for the box containment, using fixed physical comparison cells around each one. The original $r=i-O(\log i)$ gives
$$
                \epsilon_{\rm loc}=\mathbb P(S_{\rm loc}^c)
                         \le C e^{-c'i^2}.
$$
Thus for the original $F$, without a change of observation margins, even keeping its original marginal and normalising separately at each $F$, we have
$$
 \mathbb E_F\Big|
      \operatorname{Var}(Y\mid F,S_{\rm loc})
                  -\operatorname{Var}(Y\mid F)\Big|
                      \le 4 M^2\epsilon_{\rm loc}=o(bh).             \tag{7}
$$
Indeed the conditional expectation of any loss $|Y-z|^2$, $|z|\le M$, changes by at most $4M^2\mathbb P(S_{\rm loc}^c\mid F)$, by the two-component mixture. Take the infimum on each fibre in both directions. Use zero variance on inadmissible fibres. If the observation marginal is also normalised on $S_{\rm loc}$ the same order follows by the bounded loss comparison on the whole probability space. The estimate permits many separated small components simultaneously. It concerns the removal of the exceptional configurations only.
