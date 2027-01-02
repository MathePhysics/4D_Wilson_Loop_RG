# The posterior on the short Wilson columns

Take the actual coupled side measurements $T_*$ of [the orientation calculation](YM4_Frame_Synchronisation.md) and one array $U=(U_x)_{x=1}^n$ of the parallel [short products](YM4_Relative_Orientation.md). Write $T=T_*$, $I=1+i$, $m\asymp(\log i)^2$ and $b=I/m$. The columns have at least $m$ private final chord positions each after a fixed reduction of $m$. Use the inner part of each path away from the end copies. The preparation includes the microscopic field, all earlier transitions, drift centres, the other final draws, and all randomness for the side comparisons. It does not include the private final seeds. Call it $\mathcal C$. The end copies may share earlier seeds with the true history. As in the proof of the [one-column information bound](YM4_Relative_Orientation.md), none uses a private final seed. Thus $T$ and the bounded row prediction $f$ are measurable on $\mathcal C$. The remaining noises have their original independent laws given $\mathcal C$. We use the fixed-period selected law, with $|f|\le M$. The estimates work for any such bounded input prepared before those draws.

Write $u=P_{T,U} f$ and $r(T)=\mathbb E[|u-f|^2\mid T]$. Use real components and an orthonormal Lie algebra basis at each starting vertex. Let $D_a$ be the left variation, with $a$ including the column. Form the real positive matrix
$$
     G_{ac}(T)=\operatorname{Re}\mathbb E[
                     \overline{D_a u}D_c u\mid T].
$$
Then
$$
 \boxed{\displaystyle
   \|G(T)\|_{\rm HS}\le C b\, r(T)
                      \left(1+\log\frac{4M^2}{r(T)}\right).}       \tag{1}
$$
Use zero at zero risk. In particular the sum of the squared derivatives is at most $C b\sqrt n$ times the indicated risk and logarithm. For any rank $d$ projection chosen from $T$, the corresponding sum costs $\sqrt d$ in place of $\sqrt n$. The estimate is for the true marginal posterior, including all columns and the actual side data. The density need not be close to product Haar.

## Two independent groups of final noises

By the [normalised kernel of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966), move a chord noise to the left of its centre. Its law is central and the Hessian of its log density has absolute operator bound $C I$. Conjugating by deterministic preceding factors and using inversion where necessary preserves the bound. Given $\mathcal C$, write the array as $U=A B H$ with $H$ fixed and $A,B$ independent products of two groups of at least $\lfloor m/2\rfloor$ such noises in every column. This follows by commuting the deterministic factors to the right. The joint group is $G_{\rm gauge}^n$ with componentwise operations.

For a positive density $p$ let $s$ be its left log derivative. If its log Hessian is bounded below by $-C I$, Taylor expansion along left multiplication and Haar invariance give
$$
               \mathbb E_p e^{\langle t,s\rangle}
                           \le \exp(C I |t|^2/2).
$$
For the score of a product of $k$ independent factors, represent its pairing with $t$ by the conditional expectation of the score of any factor paired with $t$ transported by the inverse preceding prefix. This follows by integration by parts moving that factor. Average these representatives over the $k$ positions. The moment generating bound for each summand conditional on its predecessors and Jensen after projection give the same bound with $I/k$. Across columns use independence. Thus the two array scores $s_A,s_B$ have parameter $C b$ in this squared convention.

For smooth $P$ on the array, first integrate $D_a$ against $A$, then $D_c$ against $B$ in the frame transported by $A$. This gives
$$
   \mathbb E[D_aD_c P(U)\mid\mathcal C]
       =\mathbb E[P(U)(s_A)_a(\operatorname{Ad}_A s_B)_c\mid\mathcal C].
$$
This order needs no commutation even on one column. The two vectors on the right are independent given $\mathcal C$ by centrality of the laws of $B$. For a real matrix $R$ of Hilbert–Schmidt norm one chosen using $T$, put $L_R=s_A^{\rm t}R\operatorname{Ad}_A s_B$. For $p\ge2$,
$$
                 \|L_R\|_{L^p\mid\mathcal C}\le C b p .
$$
Indeed condition first on $A$ and use the scalar moment bound with direction $R^{\rm t}s_A$. For its length apply the triangle inequality in $L^{p/2}$ to the squared components and sum the squared column lengths of $R$. In particular the tail at $C b t$ is at most $2 e^{-t}$ for $t\ge1$. All bounds are independent of $n$.

Apply the derivative identity to $P(U)=|u(T,U)-f|^2$ at fixed preparation. On averaging given $T$, the term with $D_aD_c u$ vanishes by conditional prediction. This leaves
$$
             2\operatorname{Tr}(R^{\rm t}G)
                   =\mathbb E[|u-f|^2 L_R\mid T].
$$
At finite cutoff the chord mixture and its weighted numerator are smooth with strictly positive denominator on the compact array, even at singular microscopic side data. Thus no regularity of an exterior table is assumed here. Integrate the tail weighted by $|u-f|^2$, using the smaller of $r(T)$ and $8M^2e^{-t}$. Optimise over $R$ to obtain (1). All scalar bounds are unchanged by rotations of starting frames.

## An unconditional removal of high eigenvalues on the actual marginal

Let $p_T$ be the density of $U$ given $T$ and let $L_T=-p_T^{-1}\operatorname{div}(p_T\nabla)$ on the array. With $\mathcal P_{>\Lambda,T}$ its spectral projection, the form bound gives
$$
    \mathbb E\|\mathcal P_{>\Lambda,T} u\|_{L^2(p_T)}^2
                     \le C M^2 b\sqrt n/\Lambda .                  \tag{2}
$$
This is an optimised squared prediction bound over the entire indicated spectral subspace. In particular one may remove all eigenvalues above $b\sqrt n\,i^\epsilon$ for any fixed $\epsilon>0$. No bound on the density ratio for the joint array enters. The projection is for the measured marginal, not the joint divergence of a lift. At fixed cutoff the spectral calculus is measurable, for example by finite matrix form approximations in a countable smooth basis and bounded pointwise limits of the resolvent calculus.

## Removing columns while keeping all other data

There is also a bound in the original variables, with no differential restriction on a prediction table. For a random subset $B$ of columns chosen independently of the preparations and final draws, set $u_B=P_{T,B,U_{B^c}} f$. Let $B'$ be an independent copy. Then
$$
   \boxed{\displaystyle
   \mathbb E|u-u_B|^2
       \le 2M\,(\mathbb E|u-f|^2)^{1/2}
                \big(\mathbb E e^{C b |B\cap B'|}-1\big)^{1/2}.}    \tag{3}
$$
The bound applies with the starting observation already reduced by any deterministic subset. In particular for uniformly chosen $k$ out of $n$ columns the exponential moment minus one is at most
$$
               \exp\{(e^{Cb}-1) k^2/n\}-1 .                        \tag{4}
$$
Consequently even with the remaining columns and the coupled sides present, deleting $k=\lfloor\sqrt n\,\exp(-D I/m)\rfloor$ uniformly sampled columns has vanishing prediction cost for sufficiently large fixed $D$. This is $n^{1/2-o(1)}$ columns since $\log n\asymp i$. No sum of individual deletion costs is used.

Here is a lower density bound that works at short lengths. Conditional on $\mathcal C$ let $p_x$ be the density of $U_x$. In a product of $m$ private factors insert the left rotations $\exp(t\operatorname{Ad}_{P_r^{-1}}v/m)$ at successive factors in the original prefix frames $P_r$. The result is left rotation of the product by $\exp(tv)$. This is a triangular Haar-preserving change of variables, invertible by the opposite rotations. Indeed the prefix changes by left rotation with the same generator and the appropriate accumulated factor. The log Jacobian of the **weighted** product relative to its initial value is bounded below by its first variation minus $CI t^2 |v|^2/(2m)$ by the chord log Hessian bound. Integrate this change conditional on the product and use Jensen. The first variation averages to $D_v\log p_x$ by differentiation of the transported density. Thus
$$
                       \nabla^2\log p_x\ge -Cb\,1 .
$$
Move from a maximum along a minimising geodesic of bounded length to get $p_x\ge e^{-Cb}$, since the maximum is at least one. The same lower Hessian bound holds for $\log p_T$ in the product metric by mixing, since conditional covariance of the log gradients adds a positive form.

To remove $B$ use the estimator obtained by replacing its values by independent Haar draws and evaluating the original $u$. These random bits have no information about $f$ given the data retained. Charge the squared loss of this estimator to the new optimal prediction. In the law containing the preparations and the completed array, with the deletion set averaged out, the density ratio to the original law is
$$
                  L=\mathbb E_B\prod_{x\in B}p_x(U_x)^{-1}.
$$
The function $|u-f|^2$ on this space does not use $B$. By conditional independence, $\mathbb E[L\mid\mathcal C]=1$ and
$$
       \mathbb E[L^2\mid\mathcal C]
              =\mathbb E_{B,B'}\prod_{x\in B\cap B'}\int p_x^{-1}
              \le\mathbb E_{B,B'} e^{C b |B\cap B'|}.
$$
Subtract the original risk and apply Cauchy–Schwarz with $\mathbb E|u-f|^4\le4M^2\mathbb E|u-f|^2$. This proves (3). For (4) expand the product of $1+(e^{Cb}-1)1_{x\in B'}$ over $x\in B$. A prescribed list of $l$ distinct positions belongs to $B'$ with probability at most $(k/n)^l$.

The estimate controls every finite sequence of independent random removals when applied to the law of their union. Repeated uniform sampling without replacement gives exactly (4) with the total number removed. Restarting the bound on consecutive batches cannot by itself remove all columns. In fact write $R_j$ for the risk averaged over a uniform deletion of $j$ columns. Applying (3) to one more uniformly chosen position and using Jensen gives
$$
       0\le R_{j+1}-R_j
             \le 2M\sqrt{R_j}\sqrt{(e^{Cb}-1)/(n-j)} .
$$
Even without the growing exponential the sum of the inverse square roots grows as $\sqrt n$. The density comparison for the whole union also loses its small error at macroscopic deletion fractions.
