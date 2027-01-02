# A response bound on the missing links only

Use [the positioned Wilson row](../10-Time-faces/YM4_Row_Insertion_Transfer.md) and the selected joint law with its full forward chain. Work first with $|F|\le M$ a gauge-invariant upper packet of fixed clearance, and $f=P_{X_0}F$. Take the coarse index $j$ with $a=a_j$ and $w=a(1+j)^{65}$ as there. Enlarge the selector periods and separations as there, and take the cutoff first at each fixed set of outer parameters. All distributions below retain the original scalar action.

Let $S$ denote the quotient observations on the two sides in $|t|\le 2w$ outside the spatial annulus of half-width $3w$. In the coarse field retain only the time window $|t|\le w/2$. Call its links within radial distance $6w$ of the sphere $Y$, and its remaining links $O$. Include crossing bonds in $Y$ when rounding. Set $T=(S,O)$. The number $n$ of links in $Y$ satisfies
$$
                  n\le C_R a^{-2}(1+j)^{130}.
$$
Write $P_D$ for prediction given the indicated data. Then
$$
 \begin{aligned}
 \|P_Tf-P_S f\|_2&=o(1),\\
 \|f-P_{T,Y}f\|_2^2&\le C M^2 w .                                  \tag{1}
 \end{aligned}
$$
The first assertion matters because supplying even a small set of additional links without this comparison could discard the entire variance of interest.

## The extra observation on the sides

Thicken the domains underlying $O$ into the corresponding fine side observations, using full links in $|t|\le w$ up to within $5w$ of the sphere. Choose cubical inner and outer boundaries with rounding error $O(h_K)$ as in the [two-component lift calculation](YM4_Conditional_Coupling.md). Denote the resulting full-link observation by $L$. The quotient links of $L$ are in $S$. Let $b$ be a fixed exchange radius for a sparseness power of at least two in $h_K$. There is room inside $S$ for all the $b$-step enlargements of $L$ at late cutoffs. For an arbitrary bounded joint table $D(S,L)$,
$$
 \left|\mathbb E[(F-P_S F)D(S,L)]\right|
                         \le C M\|D\|_\infty h_K^2.                \tag{2}
$$
To verify this draw two copies independently given $S$. First average the table over global flat central twists and central site gauges. This preserves the pairing because these transformations fix $S$, the compact packet and the individual selectors, and preserve the Wilson law. Every flat central change on the two components of $L$ extends to such a transformation. The inner spatial domain is contractible and the exterior has just the three ambient first-homology generators. The temporal interval adds none. Use the three periods on the exterior and then extend the residual site functions independently.

Use [the centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff) on the common $S$. Select all relative defect components incident to plaquettes of $L$. The good event bounds the size of every such component by a fixed number, simultaneously on the whole period by (M2) for the two marginals. They close inside $S$ and the local fillings are contained there. The exchange preserves the conditional pair weight, leaves $F$ in the first sample unchanged, and replaces its $L$ by the second $L$ modulo a flat change. On the exceptional set the trivial bound suffices. This proves (2), including for an arbitrary sign table. The centreless case needs no exchange.

The forward coupling of [the row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md#separate-local-draws-with-an-error-small-enough-for-divided-words) with initial data $L$ and independent completion gives a draw $O'$ from $L$, coupled with $O$ with discrepancy at most $C e^{-c j^{3/2}}$. The available margin is a fixed fraction of $w$ in all transverse directions. The first term in the exponent from the drift comparison is of order $w/a$, so the volume count is absorbed. This replacement is needed only for the marginal with $F,S$. Integrate the independent seeds of $O'$ in the table of (2) and restore $O$. This gives $\|P_TF-P_SF\|_1\le C M(h_K^2+e^{-c j^{3/2}})$ and the second norm follows by boundedness. The two predictions of $F-f$ have vanishing second norm: for $S,O'$ use the short-interval estimate of the row transfer on $|t|\le 2w$, then restore $O$ by the bounded variational formula for the squared prediction norm. This proves the first line of (1). For its second line the estimator of [the shifted-row bound (11)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#repeated-sweeps) uses only the coarse links within $O(a(1+j)^{60})$ of a displacement. Take the displacement nearest $w/4$ instead of $w$ so the estimator fits in $O,Y$ and the two sets of reverse draws are still disjoint. Its squared cost is $O(M^2w)$.

## Localised direction estimate

Write $p_T(y)$ for the true conditional density of $Y$ relative to product Haar. Given the finer history and the preparations, $Y$ has the product of its own chord densities $k$. One can condition further on $S$ and on the other final outputs $O$ without changing this law. In particular $p_T$ is a positive mixture of these kernels even though $S$ can be singular as a fine-link observation.

Let $g=f-P_T f$. For any smooth field $v(Y,T)$ along **only the $Y$ coordinates** define $D_T v=-\operatorname{div}_{p_T}v$. Then
$$
 \boxed{\displaystyle
   |\mathbb E[\overline g\,D_Tv]|
       \le C M \sqrt w
           \left(\mathbb E[
               \|\nabla_Y v\|_{\rm HS}^2+(1+j)|v|^2]\right)^{1/2}.}  \tag{3}
$$
The directions allow arbitrary dependence on $S$ and all of $O$. No derivative in these data occurs. Indeed $D_T v=P_{T,Y}(-\operatorname{div}_k v)$. The negative divergence on the right has mean zero given the finer history, preparations and $O$, hence pairs to zero with $g$. The pairing in (3) is its pairing with $P_{T,Y}g-g$. Apply (1) and the [two integrations by parts for the chord kernel](../04-Wilson-RG/YM4_Fixed_Vector_RG.md#integration-by-parts-at-every-depth) on $Y$ only. This proof avoids a conditional Hessian lower bound.

In particular take any collection of directions with
$$
      \mathbb E\big[|v_e|^2+\sum_{e'\in Y}|\nabla_{e'}v_e|^2\big]
                            \le C_0 a^{1+2\epsilon},\qquad e\in Y
$$
for some fixed $\epsilon>0$. The full response goes to zero, with bound $C M\sqrt{C_0}\,a^\epsilon(1+j)^{98}$. The exponent on the logarithm comes from $w$, the count of links and the noise strength. This includes simultaneous displacements of order $a$ with that same derivative bound at every missing link.

## What the direction for the physical packet costs

Let $L=P_{T,Y}f-P_Tf$. At fixed cutoff it is smooth in $Y$ by the chord formula. A field with $D_Tv=L$ exists by solving $-\Delta_Y z=p_T L$ in mean-zero Haar space and using $p_T^{-1}\nabla_Y z$. It can be gauge averaged. For *every* such field,
$$
 \mathbb E[\overline g\,D_Tv]=\|L\|_2^2
       =\mathbb E\operatorname{Var}(f\mid S)-o(1).
$$
This follows by the two orthogonal losses in (1). The cost in (3) is thus relevant only on the missing links. The inverse-density construction has no useful uniform upper bound as $n$ grows.

One can also see exactly why (3) alone may not close the estimate. Put $\mathcal D_k v=-\operatorname{div}_k v$. For $D_Tv=L$, projection onto $(T,Y)$ gives $L$, whereas projection onto the finer data and the other outputs gives zero. Consequently
$$
 \mathbb E|\mathcal D_k v-L|^2
       \ge
       \frac{\|L\|_2^4}{\mathbb E|g-P_{T,Y}g|^2}
$$
when the denominator is positive. Indeed $\mathcal D_kv-L$ is orthogonal to $L$ and its pairing with $g-L$ equals $-\|L\|_2^2$. Thus an estimate on this cost inferred from an already small residual would be circular. The explicit upper bound for controlled displacements above was obtained without that inference.
