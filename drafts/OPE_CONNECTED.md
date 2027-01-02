# The asymptotic OPE in connected YM₄ correlations

The [moment expansion](OPE_YM4.md#2-statement-and-meaning-of-the-error) implies a connected expansion with the same power of the remainder. Two operations must be distinguished. One can form a cumulant with the product already in one slot, or one can take the joint cumulant of all the individual insertions. In the second operation several lower coefficients can contribute at the same total weight as a single higher coefficient.

## 1. Moments of sublists

Use any of the observation states of the main note and write its moments as $M$ and its joint cumulants as $\kappa$. Thus $\kappa(A)=M(A)$. Use the scale, separation and loop normalisation of [Section 1](OPE_YM4.md#1-the-question). Let $I$ be the nonempty finite set of cluster labels and $J$ the possibly empty finite set of separated spectator labels. Distinguish labels even if their field types agree. For $B\subseteq I$ put $X_B=\prod_{i\in B}X_i$ and $\sigma_B=\sum_{i\in B}d_i$, with $d_i=0$ for a reference-divided loop. Put $\sigma=\sigma_I$ and $Y_H=\prod_{j\in H}Y_j$.

Use the **same centre** $x$ and the same reference basis for every $B$. For $B\ne\varnothing$ put $C_B^a=C_{X_B}^a(\rho)$ with weight $d_a$ for the output label $a$. For the empty product put $C_\varnothing^a=\mathbf 1_{\{a=0\}}$. In general $C_B^0$ is the reference moment and can differ from $M(X_B)$. In a cumulant we write $Y_H$ after a comma to denote the list of individual slots indexed by $H$. Products such as $X_I$ in a single slot are kept intact unless we explicitly list their factors.

For every nonempty $B$, every $H\subseteq J$, every fixed $D\ge0$ and every $\eta>0$ the moment expansion gives
$$
 \begin{aligned}
 M(X_B Y_H)
   &=\sum_{d_a\le D} C_B^a M(\Phi_a(x)Y_H)
       +O_\eta(\rho^{D+1-\sigma_B-\eta})\;,\\
 |C_B^a|&\le C_{a,B,\eta}\rho^{d_a-\sigma_B-\eta}\;.
 \end{aligned}
 \tag{1}
$$
The coefficient bound is for each fixed $a$. All sublists inherit the separation conditions. There are only finitely many, so the constants can be chosen simultaneously. For fixed Wilson spectators use the geometry and periods of [the mixed estimate](OPE_RG_FUSION.md#7-fixed-wilson-spectators).

If $X_I$ is already **one slot**, multilinearity in that slot and the moment formula for cumulants give
$$
 \kappa(X_I,Y_J)
   =\sum_{d_a\le D} C_I^a \kappa(\Phi_a(x),Y_J)
        +O_\epsilon(\rho^{D+1-\sigma-\epsilon})\;.
 \tag{2}
$$
Indeed in each partition just one block contains this slot, while all other factors are fixed. For $J\ne\varnothing$ the identity drops out.

## 2. The connected expansion

Write $\mathcal P(I)$ for the partitions of the cluster labels into nonempty blocks. Each block $B$ receives one output label $a_B$ and a subset $J_B$ of the spectators. The sets $J_B$ form a disjoint decomposition of $J$ with empty parts allowed. For every fixed $D$ and $\epsilon>0$ the joint cumulant of the individual variables satisfies
$$
 \begin{aligned}
 &\kappa\big((X_i)_{i\in I},(Y_j)_{j\in J}\big)\\
 &\quad=\sum_{\pi\in\mathcal P(I)}
      (-1)^{|\pi|-1}(|\pi|-1)!
      \sum_{\bigsqcup_{B\in\pi}J_B=J}
      \ \sum_{\sum_{B\in\pi}d_{a_B}\le D}
      \prod_{B\in\pi}
        C_B^{a_B}\,\kappa(\Phi_{a_B}(x),Y_{J_B})
       +O_\epsilon(\rho^{D+1-\sigma-\epsilon})\;.
 \end{aligned}
 \tag{3}
$$
Each factor on the right is a separate number. No moment on the right multiplies two local fields at $x$.

**Proof.** Take commuting variables $z_i,w_j$ with squares zero. For a subset use the corresponding product, for example $z_B=\prod_{i\in B}z_i$. Define
$$
 P(z,w)=\sum_{B,H}z_B w_H M(X_B Y_H)\;,\qquad
 G(w)=P(0,w)\;,\qquad
 B_a(w)=\frac{\sum_H w_H M(\Phi_a(x)Y_H)}{G(w)}\;.
$$
Both $P$ and $G$ have constant term one. The desired cumulant is $[z_I w_J]\log P$. Expanding the logarithm after adjoining one further square-zero variable for $\Phi_a(x)$ proves
$$
 B_a(w)=\sum_{H\subseteq J} w_H\,\kappa(\Phi_a(x),Y_H)\;,\qquad B_0(w)=1\;.
$$
The coefficient containing $z_I$ is unchanged on replacing $\log P$ by $\log(P/G)$. Equation (1) gives
$$
 \frac{P(z,w)}{G(w)}
 =1+\sum_{B\ne\varnothing} z_B
    \left(\sum_{d_a\le D} C_B^a B_a(w)+E_B(w)\right)\;,\qquad
 [w_H] E_B=O_\eta(\rho^{D+1-\sigma_B-\eta})\;.
$$
Division by $G$ costs only fixed spectator moments. In the logarithm each product contributing to $z_I$ has disjoint nonempty $B$ covering $I$. For $k$ blocks the $k!$ orders and the logarithmic factor $(-1)^{k-1}/k$ give the prefactor in (3). Extracting $w_J$ assigns each spectator once.

Every product with an error factor gains at least $D+1$ powers over $\rho^{-\sigma}$ before losses. A product of retained coefficients with total weight greater than $D$ has the same gain by integrality. In either case the loss is at most $|I|\eta$. Choose $\eta<\epsilon/|I|$ and sum the finite list. This proves (3). In particular the coefficient of a fixed total weight is unchanged on increasing $D$. To exploit a gap in the connected expansion, check the possible **sums** of weights in (3).

## 3. The first nonconstant terms

Suppose $J\ne\varnothing$. A block with identity output cannot carry any spectator. A nonconstant label has weight at least four, so for $4\le D<8$ exactly one block in every surviving term carries a nonconstant label. Set
$$
 A_a(z)=\sum_{B\subseteq I} C_B^a z_B\;,\qquad
 \widehat C_I^a=[z_I]\frac{A_a(z)}{A_0(z)}\;.
$$
The denominator has constant term one. Expanding its reciprocal, or collecting the distinguished block in (3), gives
$$
 \kappa\big((X_i)_{i\in I},(Y_j)_{j\in J}\big)
   =\sum_{4\le d_a\le D}\widehat C_I^a\,\kappa(\Phi_a(x),Y_J)
       +O_\epsilon(\rho^{D+1-\sigma-\epsilon})\;.
 \tag{4}
$$
For two shrinking insertions labelled $1,2$ and $a\ne0$,
$$
 \widehat C_{\{1,2\}}^a
 = C_{\{1,2\}}^a-C_{\{1\}}^0 C_{\{2\}}^a-C_{\{2\}}^0 C_{\{1\}}^a\;.
$$
For two separately reference-divided loops the two scalar factors are one. Through weight four the connected coefficient therefore measures the joint response left after subtracting both individual responses. At total weight eight two outputs of weight four can occur, with their spectator sets distributed as in (3). For empty $J$ use (3) directly. For example on the reference torus the exact answer with empty $J$ is $[z_I]\log A_0(z)$ because all positive-weight fields are centred there.

## 4. Several separated centres

Let $I_1,\ldots,I_m$ be disjoint nonempty clusters at distinct centres $x_\nu$, with scales $\rho_\nu$, point weight sums $\sigma_\nu$ and fixed truncations $D_\nu$. Suppose the different clusters and the fixed spectators admit disjoint cells of fixed positive widths with interior margins as in [the reflected estimate](OPE_YM4.md#2-statement-and-meaning-of-the-error). This includes separated point spectators and permits fixed loops fitting those margins. Within a cluster the original one-scale assumptions apply. The scales may tend to zero independently along the permitted geometries.

In the full moment replace each $X_{I_\nu}$ by its own finite expansion. The error is bounded in modulus by
$$
 C_\epsilon\left(\prod_{\nu=1}^m
      \rho_\nu^{-\sigma_\nu-\epsilon}\right)
       \sum_{\nu=1}^m \rho_\nu^{D_\nu+1}\;.
 \tag{5}
$$
Indeed each finite expansion at its fixed cell has root at most $C_\eta\rho_\nu^{-\sigma_\nu-\eta}$ in cutoff upper limit by the coefficient bound and the single-field estimate. The remainder has the additional factor $\rho_\nu^{D_\nu+1}$ by (4) of the main note. Expand the product of sums and remainders at the cutoff. For any given nonempty subset of remainder cells, the mixed chessboard bound gives the **product** of their additional factors. Pass to the continuum at fixed geometry and sum these estimates to get (5). This proves the same estimate for each sublist, using only its occupied centres and its actual point weight sums.

For the joint cumulant let $\mathcal I=J\sqcup\bigsqcup_\nu I_\nu$. For each partition $\pi$ of $\mathcal I$ put $B_\nu=B\cap I_\nu$ for $B\in\pi$. In every nonempty $B_\nu$ select a label $a_{\nu B}$, using the coefficients of that sublist at $x_\nu$. An empty $B_\nu$ contributes no field, coefficient one and weight zero. Then the joint cumulant differs by at most (5) from
$$
 \sum_{\pi\in\mathcal P(\mathcal I)}
   (-1)^{|\pi|-1}(|\pi|-1)!
   \sum_{\substack{(a_{\nu B})\\
             \sum_{B\in\pi}d_{a_{\nu B}}\le D_\nu\ \forall\nu}}
    \prod_{B\in\pi}
    \left[
     \left(\prod_{\nu:B_\nu\ne\varnothing} C_{B_\nu}^{a_{\nu B}}\right)
     M\left(Y_{B\cap J}\prod_{\nu:B_\nu\ne\varnothing}
                   \Phi_{a_{\nu B}}(x_\nu)\right)
    \right]\;.
 \tag{6}
$$
Here $Y_{B\cap J}$ inside $M$ is the product. To prove (6) apply the moment expansion to each block of the defining partition formula. A remainder earns the additional factor at its centre in (5). Among the finite terms, violation of a weight cutoff earns at least the same factor at the offending centre. The sums of input weights across blocks are exactly $\sigma_\nu$. Choose the loss per occurrence smaller than $\epsilon/|\mathcal I|$ and sum. Each individual moment contains at most one field at each centre.

The estimate is relative to the displayed product of short-distance factors in (5). It need not tend to zero in absolute size for arbitrarily unequal rates. For example if $\rho_\nu\asymp t^{\alpha_\nu}$ with fixed $\alpha_\nu>0$, an absolute $o(t^N)$ error follows on choosing the finite cutoffs so that
$$
 \min_\nu \alpha_\nu(D_\nu+1)>N+\sum_\nu\alpha_\nu\sigma_\nu
$$
and then taking $\epsilon$ sufficiently small. Centres that approach one another require the [nested estimates](OPE_FACTORISATION.md) or the [multiscale point estimate](OPE_MULTISCALE.md).
