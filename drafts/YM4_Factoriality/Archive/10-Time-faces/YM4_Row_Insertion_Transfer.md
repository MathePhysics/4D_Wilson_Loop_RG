# Returning the divided insertion to the measured row

Use the selected periodic law $\nu$ and the [straight forward history](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1544) on the actual period. Keep each selector at its prescribed fixed bounds during the cutoff and period limits. Use a fixed separated Wilson list $X$ translated sufficiently far into the positive half that its local averaging cell of side $b$ has a spare positive time margin. These translates have total complex span by heat analyticity. All formulas are on compatible grids in each cutoff residue. Write $P_D$ for conditional expectation under the selected joint law given data $D$.

Let $I=I_K(X)$ be the microscopic divided list, $X_0$ the spatial row and $f=P_{X_0}I$. At a reached mesh $a=a_j$ write $V_j$ for the whole field, $B_j$ for its full spatial period in $|t|\le 2w_j$ with $w_j=a(1+j)^{65}$, and $S$ for the [microscopic quotient sides](../04-Wilson-RG/YM4_Quotient_Collar.md) at that width. Here $j$ counts ordinary blocks backwards from the fixed working stop as in IV. This is a fixed linear change of mesh index compared to the powers of $L$ in the side construction. Put
$$
       G_j=P_{V_j} I,\qquad Z_j=s_{j,K}W_j(X;V_j),
       \qquad A_j=\sigma(X_0,S,B_j).
$$
Use the restart factor of the local averaging cell on the comparison cube of side $2b$, including its own auxiliary divisors. The word in $Z_j$ is evaluated on the **common** forward history. Use the same cover rule, embedding, subgrid origin, ties and straight step parameters in the cell as in this history. The finite quotient corrections to the densities are retained on their respective periods.

For a choice of meshes below, $a\to0$ and $a/h_K\to\infty$. The following are second-norm conclusions in the original joint probability:
$$
\begin{split}
 \|P_{A_j}(I-Z_j)\|_2&\longrightarrow0,\\
 \|P_{A_j}I-f\|_2&\longrightarrow0,\\
 \boxed{\quad\|P_{B_j}G_j-f\|_2+\|P_{B_j}Z_j-f\|_2
                         \longrightarrow0.\quad}                  \tag{1}
\end{split}
$$
The last line uses [local reverse sampling](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables). The first two lines need only forward locality and the reflected estimates. For any subfield $D\subset A_j$, in particular the actual sides alone,
$$
             \|P_D I-P_D Z_j\|_2\le\|P_{A_j}(I-Z_j)\|_2.
$$
For retaining the sides in (1) use $G_{j,S}=P_{V_j,S}I$ and project onto $(B_j,S)$. One cannot generally pull $S$ through the conditional expectation onto $V_j$.

## Choice of scale

Write $a_N=h_K$. First,
$$
                h_K\log(2+|s_{N,K}|)\longrightarrow0 .             \tag{2}
$$
For native factors this follows directly from the [length and corner sums](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L3538). Each fixed initial step has vanishing coupling and vanishing per-link cost. The length sum is geometrically dominated and there are $O(K)$ bounded corner terms.

Here is the argument for the auxiliary formulation in IV as well. The [restart identity](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1546) bounds $|s_{N,K}d_{N,K}|$ at a fixed stop. The log of each individual divisor and of its inverse is uniformly bounded. For a fixed number of steps from the microscopic end the individual log costs tend uniformly to zero. Indeed the deterministic reference has complete flat bin value one, and the pair value one, by [the evaluation at identity](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3327). The derivative bounds for the singleton and pair operations are uniform in the bin and period. The departure from the reference through any fixed initial number of steps is bounded by a constant times the [marked source estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3362) on this prefix. Its minimum strength tends to infinity by the bare window and bounded step increments. At fixed repair radius this leaves $C_M e^{-c_M R}$ in the upper limit. The [independence of the factors from the repair radius](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3411) allows $R\to\infty$ afterwards. Equivalently, iterate the bounded derivative estimate for the fixed number of steps from the bare input. The number of factors at step $p$ times $h_K$ is at most $C_X M^{-p}$ up to a fixed index shift. Dominated summation proves (2).

For every fixed $q\ge1$ the same argument gives $h_K\log(2+|s_{N-q,K}|)\to0$, since only the first $q$ steps have been restored. Choose $j=N-q(K)$ by a slow diagonal so that $q(K)\to\infty$, $j\ge N/2$, and
$$
       a_j \log L_K\to0,\qquad L_K=2+|s_{N,K}|+|s_{j,K}|.         \tag{3}
$$
For fixed $q$ the ratio $a_{N-q}/h_K$ is a fixed constant. Impose the limits with error $1/q$ before increasing $q$. This choice only involves the lists and normalisations. A common diagonal works for a countable list family. In particular no approximation rate on a limiting vector is used.

## Separate local draws with an error small enough for divided words

Fix a small compatible $t>0$ below the cell's time margin. Let $\mathcal F_t$ consist of all microscopic links of the short interval $[-t,t]$. It is contained in the half ending at $t$ and beginning at the opposite row $t-P/2$, where $P$ is the period. The cell and upper selectors are in the other half and the lower selectors are in the first half at the relevant stages.

Conditional on the microscopic configuration $U$, make two **independent** forward draws. For the first keep the input within a neighbourhood of zero contained in $\mathcal F_t$, for example $|u|\le t/2$, and complete the rest independently with Haar links on the same period. Retain $B_j'$ as above. For the second use the true input strictly inside the insertion cell and complete with independent Haar links on the comparison cube. Its word $Z_j'$ has conditional mean $H_{j,K}(X)$ of IV. The data $X_0,S$ are kept exactly. Call the resulting observation $A_j'$.

The joint law with $U$ of $(B_j,Z_j)$ changes in variation by at most $C_{P,t}\exp(-c_t/a_j)$. To see this use the [disjoint-interior coupling of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1555). Starting at the fine end allocate margins $c_* M^{-(i-j)/2}$ at the step producing mesh $a_i$, with their sum below the smaller spare distance of the two retained regions. Until a disagreement, decisions in the interiors coincide, and the error at an output link is bounded by $C(1+i)\exp[-c M^{(i-j)/2}/a_j]$ from the weighted drift and the chord kernel. There are at most $C_P a_i^{-4}$ output links. Summing over all stages and both regions gives the claim. The two separate histories use disjoint draws in the coupling and retain their conditional product law. This argument uses the same aligned straight cover construction on the two periods, as in the local completion proof. It is uniform in the input, so the positive selector weight is harmless.

For a response $Y$ bounded by $L_K$ and observation $A$, use
$$
 \|P_A Y\|_2^2
     =\sup_{|u|\le L_K}
        \mathbb E[2\operatorname{Re}(\bar u(A)Y)-|u(A)|^2].
$$
A variation error $\epsilon$ in the joint experiment changes this quantity by at most $C L_K^2\epsilon$. By (3) this is $o_K(1)$ for each fixed $t$. This compares prediction norms even when the relevant conditional probabilities have no uniform lower bound. In the independent experiment a response $I-Z_j'$ can be replaced inside its prediction by $I-H_{j,K}$. The observation is drawn from $\mathcal F_t$ by independent randomness. Consequently
$$
 \begin{split}
   \|P_{A_j}(I-Z_j)\|_2^2
     &\le \|P_{\mathcal F_t}(I-H_{j,K})\|_2^2+o_K(1),\\
   \|P_{A_j} I\|_2^2
     &\le \|P_{\mathcal F_t} I\|_2^2+o_K(1).                        \tag{4}
 \end{split}
$$

## The order of limits and the row

Enlarge $\mathcal F_t$ to the entire half ending at $t$ for the following upper bound only. The selected prediction there is the upper integral divided by the selector integral at the two endpoints. At fixed selector bounds its second norm for $I-H_{j,K}$ is bounded by $C Q_K(I-H_{j,K})$: the two halves factor at the endpoints, the bounded positive selector denominators cost only a fixed factor, and [trace Hölder, transverse reflection and shortening](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1154) apply to the insertion cell, with the rest of the half bounded by the selector supremum. Explicitly, the selected squared norm is the boundary integral of the squared upper kernel with the difference inserted, times the ratio of the two empty selected half kernels, divided by the selected mass. The ratio is bounded since the empty unselected halves are reflections. Empty lengths before the insertion cost only their heat factors. The [successive depth bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1565) sums from $j$ to $N-1$ and gives $Q_K(I-H_{j,K})\le C_b\eta^j$ even for this moving $j$. This proves the first assertion of (1) from (4).

Since $X_0$ is retained, $\|P_{A_j}I-f\|_2^2=\|P_{A_j}I\|_2^2-\|f\|_2^2$. By (4) it remains to show that the gain from observing $\mathcal F_t$ in addition to $X_0$ vanishes. Here is a proof already at fixed period and selector parameters.

First take a bounded packet $H$ in the cell, $|H|\le1$. Choose fixed clearance $\ell>2t$ from all readings and selector supports at both ends of the complementary arc. In normalised transfer units let $K_t^H=T(\ell-t)C_H T(\ell-t)$ be its kernel with both selectors and $H$ inserted. The middle kernel is independent of $t$ and dominated in modulus by a fixed constant times the empty middle transfer. Thus $\|C_H\|_{\rm op}\le C$. Write $D_t=K_t^1$. Given the short interval the prediction is $K_t^H(x,y)/D_t(x,y)$ at the two endpoints $x,y$. Their joint density is proportional to $T(2t)(y,x)D_t(x,y)$. At time zero the prediction function is $g(x)=K_0^H(x,x)/D_0(x,x)$.

Write $T(\ell-t)(x,\cdot)=h(x)u_x$ with $\|u_x\|=1$. Take $\ell$ small enough to leave fixed empty lengths on both sides inside $C_H$. Then $\|T(t)C_H T(t)-C_H\|_{\rm op}\le Ct$ by spectral calculus on those lengths. With $R_x=C_H-g(x)C_1$ we have $\langle u_x,T(t)R_xT(t)u_x\rangle=0$ exactly. Hence
$$
  |K_t^H(x,y)-g(x)D_t(x,y)|
        \le C h(x)h(y)(\|u_x-u_y\|+t).
$$
The first moment of the prediction error against $g(x)$ is bounded by integrating this with $T(2t)(y,x)$ and dividing by the selected mass, bounded below at this stage. The denominator $D_t(x,y)$ has cancelled. The integral of $T(2t)h(x)h(y)$ is at most $\operatorname{Tr}T(2\ell-2t)$, and
$$
 \int T(2t)(y,x)h(x)h(y)\|u_x-u_y\|^2\,dx\,dy
  =2\langle h,T(2t)h\rangle-2\operatorname{Tr}T(2\ell)
  \le C t .
$$
Use the fixed positive heat trace as in [the one-row estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law). Thus the first moment is $O(\sqrt t)$ and so is the second moment by boundedness. By that same one-row estimate the squared difference between $g$ on the endpoint and on the zero row is $O(t)$. This gives
$$
       \|P_{\mathcal F_t}H-P_{X_0}H\|_2\le C t^{1/4}.
$$
Apply this first to $H_{k,K}$ at fixed restart depth $k$, with its fixed bound. Both projections of $I-H_{k,K}$ cost at most $C\eta^k$ by the preceding half-period argument uniformly for all small $t$. Take the cutoff upper limit, then decrease $t$, then increase $k$, all before changing the period and selector parameters. This proves the second assertion of (1).

Finally $\|P_{B_j}f-f\|_2\to0$ by [whole-row recovery](../04-Wilson-RG/YM4_Quotient_Collar.md#a-common-coarse-observation-of-the-whole-row) for each fixed bounded restart, followed by the same selected reflection approximation and contraction. Its estimator only uses a time window of radius $O(a_j(1+j)^{60})$. Since $B_j\subset A_j$ and $B_j\subset\sigma(V_j)$,
$$
 \|P_{B_j}G_j-f\|_2\le
     \|P_{A_j}I-f\|_2+\|P_{B_j} f-f\|_2 .
$$
Apply the first line of (1) for $Z_j$. This proves the claimed transfer. All kernels may be averaged over the site gauges. The original conditional expectations of invariant packets already have invariant versions.

## Consequence for the conditional covariance

Set $u_j=P_{B_j}Z_j$ on the same forward draw as the sides. Then
$$
  \|\operatorname{Var}(f\mid S)-\operatorname{Var}(u_j\mid S)\|_1
     \le (\|f\|_2+\|u_j\|_2)\|f-u_j\|_2\longrightarrow0 .
$$
Use the conditional centring contraction and Cauchy–Schwarz. The squared prediction norms stay bounded by (1). The complete difference of the projected continued insertion and the projected bare restart disappears, with the respective scalar divisions included. This comparison uses all configurations. It does not sum the absolute values of individual dense corrections. It allows cancellation.

What remains in $u_j$ is the conditional integration of a single normalised coarse word in the selected blocked measure. Its conditional mean can depend jointly on the whole band even though the word has only $O_X(a_j^{-1})$ slots. In particular the estimate does not suppress every dependence arising from the scalar distribution of the missing links.
