# The force comparison cannot be made small in all transverse directions

This concerns the actual conditional Fisher matrix $D_{R,B}$ of [the pinned calculation](YM4_Pinned_RG_Force.md). Keep the full zero row $R$ and its complement of the spherical opening $B$ as in [the trace estimate](YM4_Pinned_RG_Trace.md). Allow $1\le m\le b^{1/2}$ in input units, enlarging the gap by a fixed number of sites for rounding if needed. Write $X$ for the strength and take $b\to\infty$ as in that calculation. Use the compact connected simple group and the periodic sequence. Let $D_Y$ be the infinitesimal output gauge action, in left coordinates.

There are constants $c_*>0$ and, at the output, directions of unit norm with $D_Y^*v=0$ for which
$$
                         (v,D_{R,B}v)\ge c_* X .                   \tag{1}
$$
The directions may be chosen measurably in the data on an event of probability tending to one. One can choose them supported on a deterministic region of diameter $O(K^{1/2000})$ in input units. We also give a conclusion with deterministic site envelopes spread over many patches. The loss persists after all the intervening integrations. The condition $D_Y^*v=0$ differs from $d^* S_R v=0$ in the decreasing estimate. The lower bound concerns the supremum for the conditional force, without a prescribed distant Wilson insertion.

## Full-row constraint

In the leading minimisation (3) of the pinned calculation, use $E$ for the cost of a trial with input spatial row zero and arbitrary terminal value $v$. Put $L=1+\log b$, so the number of steps $n$ is comparable to $L$. For any spatial array $c$ on the output row,
$$
           |(c,v_{\rm spatial}(0))|
                \le C(\|c\|+\sqrt L\|d_x^* c\|)\sqrt E .          \tag{2}
$$
To see this, use temporal gauge for the input velocity anchored at row zero, acting by the restricted gradients on all subsequent grids. This does not change the spatial part of the last row. On a circle put the temporal seam opposite zero. Subtract any constant temporal mode first, on all grids with the corresponding step ratios. This costs zero and has zero spatial component in the output. The seam velocity now has zero mean and its spatial gradient is bounded in second norm by the square root of the input period in sites times $C\sqrt E$ by summing temporal curls. Thus its norm is at most a fixed power of the period times $\sqrt E$ by Poincaré.

Use $q_l=T_l q_{l-1}+z_l$ as in [the trace estimate](YM4_Pinned_RG_Trace.md#control-of-the-coarse-values-of-a-primitive), now starting with the temporally gauged input itself. The $z_l$ are the original chord residuals. The true velocities are $q_l$ plus gradients of the cumulative connector readings. By (5)–(7) of [the time estimate](../04-Wilson-RG/YM4_RG_Time_Trace.md#trace-on-all-time-windows),
$$
     \sum_l \|q_l\|_{|t|\le C_0 b_l}^2\le C E
$$
for fixed $C_0$ sufficiently large for the connectors. The spatial input velocities are partial sums of the temporal curls on the two arcs. For the seam term use the exponential version (5) there before summing, which beats every power of the period. Equivalently apply the same proof to periodic shifts of the distance weight. The time estimate at the flat derivative here holds on the whole period. The connector values restricted to output sites at time zero thus have summed squared norms at most $C E$, with bounded stencil constants. Their sum in $l$ has squared norm at most $C L E$. Pair the terminal gradient with $c$ by summation by parts to obtain (2).

## A smooth output and an input jump

Use output grid units for the next construction. The sphere has radius $r_*$, diverging exponentially; put $A=r_*^2$. Write $s(x)=|x|-r_*$ in its chart. Take a fixed smooth step function $F$ constant zero below $-1$, one above $1$, with $F'\ge0$ nonzero. Set
$$
       H=\sqrt L,\qquad D=\alpha H,\qquad
               \Theta(x)=D F(s(x)/D),
$$
with a small fixed $\alpha>0$ chosen below. Extend by the constants elsewhere. Use one fixed unit colour, suppressed in the formulas. Let $T$ be a sufficiently large fixed integer after $\alpha$ is fixed. Choose a smooth real function $\rho$ supported in $[-3,3]$ with $\rho(0)=1$, and with $\sum_{t\in\mathbb Z}\rho(t/T)=0$. Use a fixed bump at zero and subtract a disjoint bump with coefficient chosen by the sums, so all smooth bounds are uniform in $T$.

Take $v_{\rm spatial}(t)=\rho(t/T)d_x\Theta$ and take its temporal component supported in the same enlarged time interval so that $d^*v=0$. Concretely, sum the sequence $\rho(t/T)$ in time to a compact primitive $P(t)$ with the sign chosen for the temporal adjoint difference. Then $v$ is the codifferential of the mixed two-form with components $P(t)d_x\Theta$, with the appropriate common orientation. In particular
$$
     \|v_{\rm temporal}\|^2\le C A D T^3/D^2,\qquad
                  c A D T\le\|v\|^2\le C A D T                   \tag{3}
$$
at late cutoffs. This follows since $|d_x^*d_x\Theta|\le C/D$ on the support. The squared norm of the two-form is at most $C A D T^3$.

As the current $c$ in (2) take the spatial differential of $H G(s(x)/H)$, where $G'$ is a smooth nonnegative cutoff equal to one near zero and supported on $[-1,1]$. For $\alpha$ sufficiently small this differential is that of $s$ wherever the row of $v$ is nonzero. Then
$$
 \|c\|^2\le C A H,\qquad \|d_x^*c\|^2\le C A/H,\qquad
                          (c,v_{\rm spatial}(0))\ge c_1 A D.
$$
For the last inequality restrict to a smaller shell on which $F'$ is bounded below and use $\sum_\mu|d_\mu s|^2=1+O(1/r_*)$. The shell counts follow by enclosing lattice points by their unit cubes, since $D\to\infty$. Hence
$$
                         (v,S_Rv)\ge c_2\alpha A D.               \tag{4}
$$

On the fine input take $w_{\rm spatial}(t)=\rho(t/(bT))d_x\Theta(x/b)$, with the spatial difference now on the fine lattice and the same physical centre. Use $w_{\rm temporal}=0$. Here and below the coordinate $x/b$ includes the translation of the chart centres. The spatial curl is zero. The temporal differences have size $O(1/(b^2 T))$ and there are $O(b^4 A D T)$ affected links, so
$$
                              (w,H_0 w)\le C A D/T .
$$
Set the scalar $\phi$ to zero off the input zero row and on that row set
$$
                   \phi(x,0)=-\Theta(x/b)+D\,1_{s(x/b)>0}.
$$
Then $u_0=w+d\phi$ is zero on $B$ since its spatial row is the pure jump through the opening. The incoming cost has not changed. Its scalar at the final vertices, denoted by $\phi_b$, satisfies $\|\phi_b\|^2\le C A D^3$.

The exact full $P_l$ of the leading minimisation carries a gradient to the gradient of the restriction. At step $l$ prescribe a residual $z_l=-d\phi^{(l)}/n$, where $\phi^{(l)}$ equals $\phi_b$ on the final sites embedded in layer $l$ and zero on the other sites. The contribution of the input jump adjustment to the output is cancelled exactly, at cost
$$
                  \sum_l\frac{X_l}{X\sigma_l}\|z_l\|^2
                             \le C A D^3/n\le C\alpha^2 A D .      \tag{5}
$$
There is a fixed positive lower bound on the noise parameters in the repeated straight steps. The residual construction uses them throughout the sequence.

For use in adjusting the output, the full propagation of the smooth $w$ satisfies
$$
                      \|P_n\cdots P_1 w-v\|^2\le C A D/T          \tag{6}
$$
for sufficiently large $b$ at fixed $T,\alpha$. We include details because the magnitude of the errors in (4)–(6) is decisive. Absolute rows of the full product, weighted by $e^{c\,{\rm dist}/b}$ in input units, sum to at most $C b$. Indeed for $T_{j:0}$ the weighted second row norm is at most $C/b_j$ by (5) of the time calculation. Reducing the exponent and applying Cauchy–Schwarz over four-dimensional sites gives first row norm $C b_j$. In the full product the other terms are the gradient on the output grid of the sum of $c_l(T_{l-1:0}w)$ restricted to the final vertices. The sums of the absolute row costs are bounded by $C\sum_l b_l\le C b$. The endpoint shift by a final link is allowed in the weight. Each full projection reproduces constant arrays with the step ratio, also for the temporal component, by the path rule and the zero-frequency drift. Compare $w$ at each final link with the constant spatial continuum gradient at that site multiplied by $\rho(t/T)/b$. The differentiated smooth step has first differences bounded by $C b^{-2}(1/D+1/T)$ after the input scaling and its discretisation error is $O(b^{-2}/D)$. The row bound with its first moment therefore gives pointwise error $C(1/D+1/T)$, with exponential tails in output units from the support by using the spare exponent. For target links outside the support use zero as the comparison constant there. The output spatial differences in $v$ incur $O(1/D)$ as well. Summation and the bound on $v_{\rm temporal}$ in (3) prove (6), since $D\to\infty$ for fixed $T$.

Add the discrepancy of (6) to the last residual in (5). This gives a trial at the exact required output, so
$$
               (v,S_Bv)\le C(\alpha^2+1/T)A D .
$$
Choose $\alpha$ small enough first and then $T$ large enough to obtain
$$
        (v,(S_R-S_B)v)\ge \tfrac12 c_2\alpha A D
                                    \ge c_3\|v\|^2,\qquad c_3>0.  \tag{7}
$$
All constants on the right are independent of $b$. A calculation using only the difference between the two boundary graphs and discarding the intervening chord residuals would miss (5).


## Localisation and the actual force matrix

Decrease $\epsilon_0$ in (1) of the pinned calculation as necessary. Put $l=\lfloor K^{1/4000}\rfloor$ and $d_0=\lfloor K^{1/2000}\rfloor$ in input units. Thus $b^C=o(l)$ for the fixed powers in the kernel bounds from (6) there, and $bD=o(l)$. Take a smooth squared partition of unity $\eta_i$ in boxes of side comparable to $l$, with bounded overlap of fixed enlargements. In output units each difference is bounded by $C b/l$. Let $P_{\rm form}$ be the two-form in (3) and use
$$
        v_i=d^*(\eta_i P_{\rm form}),\qquad M=S_R-S_B .
$$
Each $v_i$ is divergence free by $d^{*2}=0$. The direct-sum norm of the differences from $\eta_i v$ is at most $C (b/l)\|P_{\rm form}\|=o(\|v\|)$. Also $\|M\|\le C$ and its absolute row second distance moments in input units are bounded by $C b^C$ by (6) of the pinned calculation. The error in summing the quadratic forms on $\eta_i v$ is at most $C b^C l^{-2}\|v\|^2$ by squared partition differences. Hence
$$
            \sum_i(v_i,Mv_i)\ge c_4\|v\|^2 .
$$
There are at most $C A(b/l)^2$ boxes meeting the support. In each, $\|v_i\|^2\le C D T(l/b)^2$ by the surface count and the difference estimate for the cutoff of the primitive, for late cutoffs. The constants here may include the fixed $T$. Thus at least $c A(b/l)^2$ boxes have $(v_i,Mv_i)\ge c D T(l/b)^2$ for a suitably small fixed $c$. Keep a separated subfamily of comparable cardinality with distances at least $l$ between supports, by bounded-degree colouring. Normalise these vectors individually. Their Rayleigh quotients are at least a fixed positive constant. All these choices use the deterministic flat matrix only.

Group their centres into cubes of side $d_0/20$. The number of cubes encountered is at most $C A(b/d_0)^2$. Drop singleton cubes and retain two members of each other cube. Each cube contained at most $C(d_0/l)^2$ members by surface packing. Hence at least $c A(b/d_0)^2$ larger cubes remain, of which a fixed fraction have disjoint enlargements to side $d_0$, again by colouring. In each enlargement take the linear span of the two normalised arrays with arbitrary Lie colours. Its dimension is $2\dim G$. Since the leading Hessians are colour diagonal, the supports are separated by at least $l$ and the mixed entries are exponentially small by (6) of the pinned calculation, $M$ has a uniform positive lower bound on this span for late cutoffs.

For one prescribed such larger cube use the common $Y$ frames in (4) of the pinned calculation. Except with probability smaller than every inverse power of $K$, the same lower bound, reduced by a fixed factor, holds for $X^{-1}D_{R,B}$ on the span. On this cube its operator norm is bounded by a constant as well. We now impose the true gauge restriction without using any uniform bound on the inverse of the covariant Laplacian.

Use all edges of an intermediate rectangular box enclosing the two supports with a margin in that cube. Regard $D_Y$ there as acting on all its vertices and taking values on the internal edges. In the selected frames $\|D_Y-D^0\|\le C d_0^2 P_K/\sqrt X$ on the same good event by the coarse tree estimate. On the mean-zero site functions $D^0$ has lower singular value at least $c/d_0$ by the elementary box Poincaré inequality. For a unit vector $u$ in the span, its projection onto the image under $D_Y$ of the mean-zero functions therefore costs at most $C d_0^3 P_K/\sqrt X$ in norm. Indeed it is orthogonal to the image under $D^0$, so pair with $D_Y\phi-D^0\phi$ and use the lower bound for $\|D_Y\phi\|$. The complementary part of the full image of $D_Y$ has dimension at most $\dim G$, from constant functions. Choose $u$ in the span perpendicular to that part, then subtract its projection onto the first image and renormalise. This changes $u$ by $o(1)$ and gives a unit vector perpendicular to **every** $D_Y$ gradient. Extended by zero it has this property on the whole period because all endpoints of its supported edges were included. The change of quadratic form is $o(1)$ in the scaled units by the local operator bound. This proves (1). All choices can be made by measurable orthogonal projections and basis selection on the finitely many rank strata.

For the many-patch statement let $N$ be the deterministic number of selected larger cubes. With probability tending to one at least $N/2$ of them are good by expectation of the failing fraction and Markov. Sum the good unit directions with signs and divide by the square root of the good count. Their supports are disjoint. Averaging independent signs cancels all mixed entries of the actual matrix, regardless of correlations across the cubes. Thus some choice, measurable by finite maximisation, has the same positive lower bound as in (1). On the exceptional event use zero. There are deterministic envelopes $h_e$ for these arrays with $\sum h_e^2\le C$ and $\sup h_e\le C/\sqrt N$. Indeed on each larger cube use the sum of the two deterministic normalised vector lengths times a constant, plus $C d_0^3 P_K/\sqrt X$ for the projection correction, all divided by $\sqrt N$. The correction has squared envelope cost per cube before division at most $C d_0^{10}P_K^2/X=o(1)$. Site frame rotations preserve these lengths.

Consequently even an envelope of bounded total squared size and exact orthogonality to the observed field's gauge orbit do not give vanishing of this **normalised full matrix**. This is an obstruction to bounding the whole-sphere prediction by the worst conditional score direction. It does not give a lower bound for the gain from a fixed positive-clearance packet. In (5) of the pinned calculation the latter is a covariance with one particular reading. Optimising the force separately on each fibre makes a larger problem.


## Keeping the short time interval on both sides

The lower bound also holds if $B$ includes all the raw links of both banks on $|t|\le C m$ in input units, with $R$ including that observation and at least the full zero row, for example the full band. Use the same aligned time grids. In the construction choose the bump $\rho$ identically one near zero, retaining the disjoint correction for zero sum. Put the very same scalar $\phi(x,0)$ at all the sites in this input time band and zero at other times. For late cutoffs $Cm<b$ so the restriction to final-grid vertices is unchanged. The input velocity $w+d\phi$ still vanishes on every observed edge. The temporal links in the band have zero variation, and the large temporal boundary jumps of $d\phi$ outside it have zero curl. Equations (5) and (6) still apply. The lower bound for the full constraint uses only its zero row, so (4) and the localisation argument are unchanged. The observation paths to final-grid sites needed in the simultaneous integration exist in both cases.
