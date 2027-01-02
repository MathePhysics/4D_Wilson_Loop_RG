# Wilson integration with a fixed boundary and two insertions

Use the four regions, reached mesh $r$, far links $F$, and bounded real difference $Y=y(Z)$ in [the reached variance (7)](YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid). The small-field restriction in this calculation is a fixed set $S$ of passing plaquette decisions on the reached field. All formulae apply to any prescribed list of those decisions, including the entire list on the finite regions. We normalise after restriction. In particular no estimate below uses the probability of $S$ to make an error in the desired variance small.

## Initialisation on the true measure

At finite cutoff include all required reached links in $(f,u)$, with $u$ the links other than the prescribed ones. Keep the joint law of the patches with their common microscopic input. Let $p(f,u)$ be its density. In a complete, unselected straight quotient the [cover formula](YM4_Local_RG.md#the-relative-error-for-the-mandatory-coefficient) on the passing branch has empty mandatory set, so the weight there is proportional to $\exp(-S_r(f,u))$ including the regular corrections. For the selected joint arrays take their marginal density, integrating all other links and choices first. In particular substituting a single unselected periodic action for that marginal is not part of the calculation.

For each $f$ with positive conditional partition integral define
$$
 N(f)=\int 1_S(f,u)p(f,u)\,du,\qquad
 d\mu_f(u)=N(f)^{-1}1_S(f,u)p(f,u)\,du .
$$
Haar measure is normalised throughout. The observed marginal for the normalised ensemble is $N(f)df/\int N$. The following identities work fibre by fibre, so they also apply with any other prescribed weighting of admissible $f$.

Let $w=(1,y)^t$. Start the integration with the positive two by two matrix measure
$$
               B_r^f(du)=w(f,u)w(f,u)^t\,d\mu_f(u).
$$
If there are further input variables not kept in the first transition, integrate the full matrix over them together. The three scalar entries carry the action, $Y$, and $Y^2$. For a proposed real prediction $c$ write $e_c=(-c,1)^t$. The weight $e_c^t B_r^f e_c$ is nonnegative for every $c$, including the optimal one.

## A complete Wilson transition

For an incoming field $x$ on the finer grid $l$ and outgoing field $v$ at $j$, write $\alpha$ for the independent selection uniforms in [the Wilson step](YM4_Local_RG.md#a-comparison-of-conditional-probabilities-in-one-reverse-step). With the clamped links supplied in the first input, set
$$
 k_j(x,\alpha,v)=
   \prod_e z_j^{-1}\exp\left\{-\frac{X_l}{2s}
       \|v_e-H_e(x,\alpha)\|^2\right\}.
$$
Here $H$ is the drift from the selected Wilson average, including the gated flow in [the normalised chord formula](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1965). The normaliser is independent of $H_e$. Take the appropriate product for the separate oriented histories, using a single draw whenever a history is shared. When a transition needs more links than the specified patches, include their true joint law in the initial state or run the local rules on the patches with the original margins. Do not glue independently sampled exterior fields into the initial density.

Keep $f$ as a parameter even when a coarser region meets both sides of its support. The exact recursion is
$$
       B_j^f(v)=\int k_j(x,\alpha,v)\, B_l^f(dx)\,d\alpha.       \tag{1}
$$
After the first step denote its entries by $z_j^f,n_j^f,q_j^f$ in the order $00,01,11$, and set
$$
 A_j=-\log z_j^f,\qquad m_j=n_j^f/z_j^f,\qquad
 v_j=q_j^f/z_j^f-m_j^2.
$$
Use $m_r=y$, $v_r=0$ before any initial marginalisation. On the first input take $\exp(-A_r)\,dx=d\mu_f$. With the boundary parameter suppressed the three recursions are
$$
 \begin{split}
 A_j(v)&=-\log\int e^{-A_l(x)}k_j(x,\alpha,v)\,dx\,d\alpha,\\
 m_j(v)&=\int m_l(x)\,d\pi_{j,v}(x,\alpha),\\
 v_j(v)&=\int\left[v_l(x)+(m_l(x)-m_j(v))^2\right]
                                       d\pi_{j,v}(x,\alpha),\\
 d\pi_{j,v}&=\exp(A_j(v)-A_l(x)) k_j(x,\alpha,v)\,dx\,d\alpha .
 \end{split}                                                       \tag{2}
$$
The step retains all newly generated choices. Requiring the next output to pass again without compensating the weight would change $\mu_f$. The initial restriction imposes no such additional condition. At fixed $f$, use gauge transformations preserving the pins, or transform the pins with the arguments. Covariance of the Wilson averages and bi-invariance of the chord give the corresponding covariance in (1). Forest disintegration integrates the redundant Haar coordinates on the whole matrix. This needs no derivative of an indicator or of $y$.

## Relative control through the blocking sequence

There is a way to localise the forward integrals with a relative error for the conditional variance itself. This avoids the loss from separately approximating $q$ and $n^2/z$ when their difference is small.

On the finite regions with enclosure at most $e^{C_0i}$, the count of output links at index $j$ is bounded by $C e^{C_1(i+j)}$, including the following margins. For each retained centre keep the equations within radius $R_j=D(i+j)^2$ in its grid units, using the full equations when the radius covers the domain. Use nested determining regions with these margins for the successive steps. Their total additional physical reach from a stop $j_0$ is $O(D(i+j_0)^2 a_{j_0})$. This follows by summing the geometric mesh ratios. When only a subset of outputs is requested, the others integrate to one before using a restricted transition. For a full larger quotient retain the exact centres outside the regions of interest, so the error estimate only counts centres changed. For a radius containing the relevant period there is no deletion.

Use the same local decisions and the exponential comparison of the gated drift at fixed uniforms from [the local cylinder calculation](YM4_RG_Fixed_Defects.md#local-cylinders). It bounds the centre error by $C e^{-cR_j}$ for every input. The pointwise log change of one chord is bounded by $C(1+l)e^{-cR_j}$ by the inverse strength upper bound and compactness. Thus, for the modified transition $\widehat k_j$,
$$
 e^{-\eta_j} k_j\le \widehat k_j\le e^{\eta_j} k_j,\qquad
 \eta_j\le C(1+l)e^{C_1(i+j)-cR_j},\qquad
 \sum_j\eta_j\le C e^{-c' i^2}.                                 \tag{3}
$$
This estimate is for the change in the forward equations only. The initial action and the target are kept exact. If the specified lattice uses the prescribed truncated rules already, compare only the additional distant equation deletions within their range. One can leave a transition unchanged whenever a full enlarged calculation is used. All comparisons are made with the same retained integration variables.

Induction on (1), in the positive matrix order, gives for $\eta=\sum_j\eta_j$
$$
              e^{-\eta} B_j^f\preceq \widehat B_j^f
                                  \preceq e^\eta B_j^f .           \tag{4}
$$
Indeed apply each scalar transition to the preceding ordered measures and use (3). Equivalently prove the two inequalities for every real linear combination of the two entries of $w$ squared. The lower-right and upper-left entries alone would not suffice. At every output
$$
 z_j^f(v)v_j(v)=\inf_c e_c^t B_j^f(v)e_c .
$$
In particular $|A_j-\widehat A_j|\le\eta$ and
$$
             e^{-2\eta}v_j(v)\le \widehat v_j(v)
                               \le e^{2\eta}v_j(v).               \tag{5}
$$
The same holds for zero conditional variance. Neither (4) nor (5) pays for $N(f)^{-1}$. If comparable positive bounds are used on the initial unnormalised density as well, double their log cost when normalising on each fibre. The finite sums and positive integrals justify the comparisons at fixed cutoff, and the geometric upper bounds are uniform in the finer starting cutoff. No limit of a pointwise conditional kernel is needed.

## What is left by the integration

At every transition $\int B_j^f(v)\,dv=\int B_l^f(dx)$ exactly, including with the truncated normalised chords. Consequently at any chosen stop $j_0$,
$$
 \operatorname{Var}_{\mu_f}(Y)
   = \operatorname{Var}_{z_{j_0}^f}(m_{j_0})
     +\sum_{l\to j}
        \int z_j^f(v)\int |m_l(x)-m_j(v)|^2\,d\pi_{j,v}\,dv .    \tag{6}
$$
If an initial marginalisation was used, include its conditional variance as well. The equality follows by integrating the last line of (2) and telescoping. For the terminal variance one uses that the total zeroth mass is one. The identical formula holds for any intermediate stopping grid including grids at which the support of the two windows overlaps in the transition.

The integrated cost created at one step is the squared error of predicting the incoming first insertion from the output with the boundary fixed. It is nonnegative. Even complete flattening of the outgoing first insertion leaves the incoming variance in the second insertion. Thus (5) controls the localisation of the integration but cannot imply smallness of (6). The proof of the ordinary precision bound in [IV](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2818) uses the constrained action at fixed next field. It does not give an estimate of these squared changes for the bounded table $y$ on the normalised passing law.

## The part of the variance sum estimated by the Wilson target

There is a bound on the sum in (6) for the normalised **local** restrictions considered in [the regular window comparison](YM4_Normalised_Regular_Windows.md). Use the wider time schedule and the common reached index $j_*$ of [the target integration, (12)](YM4_Reached_Conditional_Action.md#integrating-the-target-to-the-very-same-level), with $\ell=b i^{-8}$. Keep all the input links needed to generate $T_{j_*}$, including the forward margins, and use the very same forward continuation. For this estimate let $S$ require passage on at most $i^B$ designated boxes of side at most $i^A$ in the reached mesh, with $A,B$ fixed. The single-owner bound and the selected comparison on a fixed patch give $\nu(S)\ge1/2$ for all sufficiently large $i$ by a polynomial union bound. No independence is needed.

Write $\mathbb E_S$ for the normalised joint law, including the new observation marginal. Integrate (6) to $j_*$ against this marginal. The sum of the nonnegative step contributions, including any initial marginalisation, equals
$$
 \mathbb E_S|Y-\mathbb E_S[Y\mid F,V_{j_*}]|^2
 \le \mathbb E_S|Y-Y_{j_*}|^2\le 2 C_v\ell = o(bh).              \tag{7}
$$
Here $V_{j_*}$ includes $T_{j_*}$ and $Y_{j_*}$ is the **original** predictor from $T_{j_*}$, used only as a competitor. The last inequality is the unconditioned estimate (12) applied to this nonnegative loss. In particular the sum is controlled without paying for each RG step separately. It follows that
$$
 d_S^2=
 \mathbb E_S\operatorname{Var}_S(m_{j_*}(V_{j_*},F)\mid F)
                  +O_v(\ell).                                    \tag{8}
$$
In this range it is the first insertion on the coarser grid whose remaining variance must be estimated. The bound on the sum cannot bound that variance from above. For the restriction on the whole extended array one cannot use the lower bound $1/2$ on the normaliser. The uniform conditioned reverse statement in [the sparse calculation](../Archive/04-Wilson-RG/YM4_Conditioned_Reverse.md) treats the earlier variables at a fixed complete reached field. It does not estimate the joint error of the target and a predictor drawn from a further coarser field under the normalised passing measure. The step (7) for that restriction has not been proved.
