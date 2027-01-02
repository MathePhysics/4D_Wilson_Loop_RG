# The reflecting row with the other raw observations retained

Use the [measured Wilson comparison and identification (9)–(11)](../02-Reconstruction/YM4_Measured_RG.md#consequences-after-the-ordered-limits). Fix a compatible $s>0$. Use the near and opposite reflecting rows $\Gamma$ at $s$ as in [(11)–(13) of the ordered sum](YM4_Projection_Heat.md#conditioning-first-on-the-two-rows-of-reflection), with the observed window at zero. The total time separation in that sum is $2s$. The opposite reflection row can be kept in all conditional comparisons. Use the original probability on the common sequence.

Take a compact spatial $K$ strictly inside the ball, strictly outside the ball, or the union of one such compact set on each side. Require common spare clearances, and keep the exterior part in a fixed compact enclosure. Write $\mathcal G$ for the completed probability germ of this compact set at zero, and $\mathcal L$ for its temporally continuous part. Write $\mathcal A$ for the full sigma field on $\Gamma$, allowing bounded families on the whole periodic rows. Use $V_r(v)$ for the physical column on the row at time $r$, so $V_0(v)=jv$.

## Which part of the observations can predict a physical column

For a physical $v$ the following holds on the selected row probability space:
$$
 \boxed{\displaystyle
  \mathbb E[V_0(v)\mid\mathcal A\vee\mathcal G]
     =\mathbb E[V_0(v)\mid\mathcal A\vee\mathcal L].}              \tag{1}
$$
Moreover the norm on the right is an upper bound in ordered limit for the norm of the **full joint prediction at the cutoff** from $\Gamma$ and any shrinking microscopic neighbourhood of $K$ at zero. This last assertion includes arbitrary joint functions of the two sets of raw variables in those limits. The same bound holds on first using a fixed positive neighbourhood and then shrinking it. Here and below for columns the comparison first uses bounded representatives and then closure in second norm.

For $0\le D\le1$ in $\mathcal G$, multiplication by $C D$, its continuous projection, is physical by (10) of the measured comparison. For the inner and outer union use [the separated germ identity (14)](../../Working/YM4_History_RG.md#the-continuous-part-of-a-joint-germ), taking the bounded functional calculus of the two commuting sets of multipliers. On the exterior one can use the connected surrounding annulus and the same strong approximation as for (10) with all measurement positions in the spacelike complement. Denote the resulting physical effect by $B_D$. At a fixed spare margin $g$ it commutes with $\alpha_r(p)$ for $|r|<g$. The strong-limit commutator argument uses the remaining margin at each such $r$. In particular, for the projection $p$ both memberships enter when $K$ has its two parts.

We have the conditional identity in the **whole** row space
$$
     \mathbb E[D V_0(v)\mid\mathcal A]=V_s(T_s B_D v).            \tag{2}
$$
For a single raw row reading one can see this directly by representing $v$ by a bounded compact lower packet of positive clearance, multiplying on the row and using the positive displacement $s$ before projecting to the continuous part. More generally take bounded approximations $D_\eta$ of $D$ in the windows $[-\eta,\eta]$, $\eta\downarrow0$. For a bounded lower packet $L$ with its vector $v$, condition on the row below the window. In place of $V_0(v)$ use $V_{-\eta}(T_{-\eta}v)$ where $T_{-\eta}v$ means the same packet with its clearance reduced by $\eta$, possible since the original clearance was strictly positive. This replacement tends to $V_0(v)$ by row continuity. The conditional prediction of $L$ there is precisely that vector. All uses of the Markov property are before the limits with the same remote face and the nested arcs, as in [(26)](../07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). Thus $D_\eta V_{-\eta}(T_{-\eta}v)$ gives after conditioning the prediction of the compact lower packet $D_\eta L$ at $s$. Positive clearance and removal of the remote face put it in the row image of $\mathcal H_c=\mathcal H$.

Taking the strong limit by conditional contraction proves that the left side of (2) lies in this same image. Pair with $V_s(w)$ for arbitrary physical $w$. On the other side of the window use the prediction from the upper side onto the row at $\eta$, tending to $V_0(T_s w)$ by (26)–(27). The two endpoint factors consequently give the pairing
$$
                \mathbb E[D\,\overline{V_0(T_s w)} V_0(v)]
                         =\langle T_s w,B_D v\rangle
$$
by (11) of the measured comparison. This proves (2) by density. Equivalently the two endpoint reductions can be made at $-\eta$ and $\eta$ simultaneously using the two-face identities with a fixed common distant end. Putting $v=\Omega$ gives $\mathbb E[D\mid\mathcal A]=V_s(T_s B_D\Omega)$.

The same equalities hold with $D$ replaced by $C D$. For products of $D$ with any bounded $\mathcal L$ function $B$, $C(DB)=(C D)B$ by conditional expectation on the continuous subfield. This also follows by averaging time translates and using continuity of $B$. Thus $\mathbb E[D\mid\mathcal A\vee\mathcal L]=C D$. Pair first against bounded products of functions of $\Gamma$ and of $\mathcal G$, using (2). This proves (1).

### Retaining simultaneous cutoff competitors

One must also account for a sequence of joint functions of $\Gamma$ and the shrinking observation that need not be a function of their separate limiting sigma fields. Here the [mixture bound (12)–(13) on separated sets](../../Working/YM4_History_RG.md#separated-sets-of-arbitrary-shape) applies with the second group allowed to extend throughout the exterior. Fix a second-norm accuracy and take $V_{-\delta}(v)$ in place of $V_0(v)$, with $\delta>0$ small but fixed. This costs at most $\sqrt{2\langle v,(1-T_\delta)v\rangle}$. First use bounded versions of this row prediction. Both that row and $\Gamma$ are now exterior to a fixed neighbourhood of the observation. In a pairing against this displaced variable an arbitrary bounded joint competitor can be replaced by a sum
$$
                              \sum_{\lambda=1}^{M}
                           1_{D_\lambda}\, c_\lambda(\Gamma)
$$
with $M$ bounded independently of the cutoff and of the remaining small observation width, preserving its supremum bound, the pairing up to the fixed accuracy and not increasing its second norm beyond that accuracy. Indeed approximate the likelihoods of the compact marginal components of the finite mixture by nonnegative step functions after dropping small weights. On each atom take the average of the competitor in the reference compact marginal at each fixed $\Gamma$. The weights are constant there and the exterior component includes the displaced row, so Jensen and the pairing assertion follow before restoring the variation errors. No partition on the row $\Gamma$ is needed.

At fixed accuracy pass to the limits with this finite sum. For a subsequent decreasing neighbourhood limit take a common weak cluster point of each bounded factor. The observation factors lie in the germ. Products of the two factors converge weakly on the join of any fixed separated enlargement and $\mathcal A$, by the same mixture approximation and boundedness, first against products of the two groups. Pairing with the displaced row works by putting it with $\Gamma$ in the exterior group. Use weak lower semicontinuity for the norm. Alternatively for shrinking supports already at the cutoff the factors belong to the indicated completed fields directly. Taking the competitor to be the joint prediction for a bounded input, then removing the fixed accuracies, gives the norm assertion via the variational formula $2\operatorname{Re}\langle V,c\rangle-\|c\|^2$. Extend to the other columns by conditional contraction. Conversely every finite family of germ observations can be used on every fixed enlargement to arbitrarily small error, so in that decreasing-neighbourhood version equality holds in the limit.

## Subtracting the predictable part of the transition probabilities

Write $\mathcal P$ for a finite partition in $\mathcal L$, $b_i$ for its indicators and $B_i$ for multiplication on the physical space. In the following formulas identify the probability space at $\Gamma$ with the one at zero by translation on the row columns. Put
$$
 \pi_i=jT_s B_i\Omega,\quad
 m_i(v)=jT_s B_i v,\quad \bar v_s=jT_s v,\qquad
 r_i(v)= m_i(v)-\pi_i\bar v_s .
$$
By (2) these are respectively the conditional probabilities, unnormalised conditional moments, row predictions and centred moments of the observation at zero given the reflecting data. Thus in the original probability the mixed gain over $\Gamma$ from this partition is
$$
    G_s(y,v;\mathcal P)
             =\sum_i\mathbb E\frac{\overline{r_i(y)}\,r_i(v)}{\pi_i},
       \qquad
    0\le G_s(y,y;\mathcal P)\le\langle y,(1-T_{2s})y\rangle .      \tag{3}
$$
Use zero on null denominators. The net of refinements gives the gains for the whole field in (1). These formulas keep the actual denominators; positivity alone would give no useful uniform lower bound on them.

Use the time average $X$ of the [summed estimate (1)](YM4_Conditional_Rows.md#summing-the-row-errors-before-choosing-a-coefficient) with support in the spare commutation interval and put $a=X\Omega$, $f=ja$. Let $\mathcal L_+$ be any larger field of physical multipliers commuting with $X$, containing $\mathcal L$, and denote by $P_+$ the orthogonal projection onto the corresponding row functions in $\mathcal H$ (vacuum columns of that multiplication algebra). In particular the enclosure or the observed sets may be enlarged within the commutation margins of $X$.

For bounded $jy$ put $d_i=r_i(y)/\pi_i$, so $\|d_i\|_\infty\le 2\|jy\|_\infty$ even on rare observations. Define
$$
            \eta_i=Xj^* d_i-j^*(\overline f d_i).
$$
These vectors satisfy $P_+\eta_i=0$. Pair against any bounded multiplier applied to $\Omega$ and use $X=X^*$ and commutation on that multiplier. Also $\sum_i \pi_i d_i=0$ on the row. We obtain
$$
 \begin{split}
       G_s(y,a;\mathcal P)
         &=\sum_i\langle\eta_i,(1-P_+)T_s B_i\Omega\rangle
                                                        +\varepsilon_s,\\
       |\varepsilon_s|&\le s\|Ha\|\sqrt{G_s(y,y;\mathcal P)}
                                  + C_X s^2\|jy\|_\infty .       \tag{4}
 \end{split}
$$
Thus when $y$ has finite half-energy and bounded row function the error divided by $s$ vanishes uniformly over **all** partitions for fixed $X$. Every $d_i$ can use the whole reflecting row. If $d_i$ is a bounded function of $\mathcal L_+$, then $\eta_i=0$. In fact the $\eta_i$ only see the components $d_i-\mathbb E[d_i\mid\mathcal L_+]$.

To prove (4), use $\sum\pi_i d_i=0$ first to write (3) as $\sum_i\langle d_i,m_i(a)\rangle$. The summed estimate with $u=\Omega$ replaces $m_i(a)$ by
$$
                   jX T_s B_i\Omega-s\,jT_s B_i Ha
$$
up to $O_X(s^2\|jy\|_\infty)$ in the **whole pairing**. Indeed the remainder of $X_+(s)\Omega-a-sHa$ is $O_X(s^2)$ in norm by the Gevrey bound, and its pairing after $jT_s B_i$ and summation is a single expectation against the bounded coefficient $d_i$ on outcome $i$. The first-order term pairs to $sG_s(y,Ha;\mathcal P)$ in modulus, bounded as in (4) by (3). In the remaining term subtract $f\pi_i$ whose pairing sums to zero. This gives the displayed expression by orthogonality. All estimates are independent of the count of outcomes and of their probabilities. The use of the summed estimate is at just one terminal measurement.

There is a time-odd version under the same hypotheses with $f$ purely imaginary. The proof and (4) are unchanged, including the conjugation on $f$. None of the projection identities require choosing a representative of $p$ diagonal on the whole spatial row.
