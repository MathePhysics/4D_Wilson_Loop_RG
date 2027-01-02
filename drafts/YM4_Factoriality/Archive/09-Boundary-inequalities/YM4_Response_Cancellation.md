# Cancellation by spatial translation in the normalised response

Use the notation of [the two sources](../08-Currents-and-forces/YM4_Two_Source_Action.md). Let $Q$ denote the quotient links of the fixed number of time layers about zero of [the centre comparison](../03-Conditional-prediction/YM4_Cap_Covariance.md#keeping-only-the-missing-part-of-two-time-sections). Then $P_Q F=f+o(1)$ in second norm by the band comparison and the short-interval estimate. For a scalar table $|\phi(Q)|\le M$ put
$$
            L(\phi)=2\operatorname{Re}\mathbb E[\bar F\phi]
                           -\mathbb E|\phi|^2 .
$$
Expand $\phi$ by the product-Haar projections onto nonconstant link variables. If $P_e^0$ averages just the link $e$ against Haar on the quotient, the term with support $B$ is
$$
       \prod_{e\in B}(1-P_e^0)\prod_{e\notin B}P_e^0\,\phi .
$$
All sums are finite at a given cutoff. A term may be an arbitrary function of its listed links. This is algebra on functions. All payoffs and prediction norms use the true selected law.

Take $b=1/K$ in fixed length units and $m=\lfloor b/w\rfloor$. Choose $m$ lattice translations $z_v$ of size at most $b$. Write $G_v$ for the set of input links of $Q$ unavailable in $S$ after translation by $z_v$. The translations can be chosen so every spatial ball of diameter $w$ meets at most $q=C K$ such sets, using the spatial projections of the link endpoints. Indeed take independent uniform offsets in a cube of side comparable with $b$. For each lattice site the chance of lying within $6w$ of the translated sphere is bounded by $C_R w/b$ by the volume calculation of [the displacement estimate](../07-Grids-and-energy/YM4_Grid_Translation.md). The expected count is bounded. The probability of at least $q$ is at most $(C/q)^q$ by the binomial bound, so even after summation over $O_P(h^{-3})$ sites one can fix the offsets as claimed. A further $O(h)$ allowance at link endpoints fits in the spare width.

For a set $A$ of offset indices integrate each link in $\bigcup_{v\in A}G_v$ against independent Haar in the argument of the table only, writing $\phi_A$ for the resulting table. We have $\phi_\varnothing=\phi$. For every nonempty $A$,
$$
                         L(\phi_A)\le\|P_S f\|_2^2+o_K(1)M^2.       \tag{1}
$$
Choose any $v\in A$. The translated table is a function of $S$ with the same bound. Apply the [uniform translation estimate (2)](../07-Grids-and-energy/YM4_Grid_Translation.md#a-uniform-translation-estimate-with-the-distant-selectors) to the linear and square terms and use the optimal prediction payoff on $S$. The difference between $P_S F$ and $P_S f$ vanishes by the short-interval bound. The error in (1) is uniform over the tables, $A$ and the offsets.

Let $L_k$ be the average of $L(\phi_A)$ for sets of exactly $k$ indices. Put $B_K=K^2$, $d=\lfloor\sqrt{(m-1)/B_K}\rfloor$ and $k_j=1+B_K j^2$ for $0\le j\le d$. Define
$$
 c_j=\prod_{0\le l\le d,\ l\ne j}\frac{k_l}{k_l-k_j},
 \qquad \mathcal L_K(\phi)=L_0-\sum_{j=0}^d c_j L_{k_j}.
$$
This functional on payoffs annihilates polynomials in $k$ of degree at most $d$ by interpolation at zero. Its negative interpolation weights have total modulus $O(1/B_K)$ since $c_0\le\exp(\pi^2/(6B_K))$ and for $j>0$ one has
$$
       |c_j|=\frac{2c_0}{1+B_K j^2}
             \frac{(d!)^2}{(d-j)!(d+j)!}.
$$
Since every payoff has modulus at most $3M^2$, (1) gives
$$
            L(\phi)-\|P_S f\|^2
                     \le \mathcal L_K(\phi)+o_K(1) M^2 .             \tag{2}
$$

For any term with support $B$ define $t(B)=|\{v:G_v\cap B\ne\varnothing\}|$. It survives the Haar integrations if and only if the chosen offset indices miss these $t(B)$ indices. Its averaged retention coefficient is
$$
  \frac{\binom{m-t(B)}{k}}{\binom{m}{k}}
   =\prod_{l=0}^{t(B)-1}\left(1-\frac{k}{m-l}\right).
$$
This holds also at $k$ with zero retention probability. A pair of terms in the square of the table has the same coefficient with the union of the two supports. Thus **every linear contribution with $t(B)\le d$ and every quadratic contribution with $t(B\cup B')\le d$ vanishes identically in $\mathcal L_K$**. This applies before the Wilson integration. In particular a uniformly bounded sum of any number of terms each depending on at most $d/(2q)$ spatial regions of diameter $w$ has $\mathcal L_K=0$. The number of terms and their separate suprema and signs are unrestricted. On the row-transfer diagonal $d/(2q)=h^{-1/2+o(1)}$. This counts regions in each summand, without a bound on the number of links per region.

### Application to the two derivatives

For $\phi=P_Q F$ one has $L(\phi)=\|f\|^2+o(1)$. For $\phi=P_Q m_{+,D}$ one has
$$
 L(\phi)\ge\|P_D f\|_2^2-o(1).
$$
Indeed $\mathbb E[\bar F\phi]=\langle P_Q F,m_{+,D}\rangle=\|P_D f\|_2^2+o(1)$ by [the two-source comparison (3)](../08-Currents-and-forces/YM4_Two_Source_Action.md) and its proof, and $\|\phi\|\le\|m_{+,D}\|$. Consequently
$$
 \begin{aligned}
   \mathbb E\operatorname{Var}(f\mid S)
     &\le \mathcal L_K(P_Q F)+o(1),\\
   \mathbb E\operatorname{Cov}(m_{+,D},m_{-,D}\mid T)
     &\le \mathcal L_K(P_Q m_{+,D})+o(1).
 \end{aligned}                                                       \tag{3}
$$
These are signed estimates on the actual normalised responses. There is no assertion that the right sides have a positive expansion. One may also substitute a uniformly bounded table approximating the corresponding table in the original second norm, with the cost of that approximation in the payoff. This does not require the approximation to be accurate in a different boundary law. For the physical application use fixed-depth bounded restarts and remove their error at the end by reflected approximation.

The support here is counted **after** forming the normalised table on $Q$. A small support for a marked entry before integration over the remaining coarse field does not imply a small support for that table. Products of scalar terms in the normalising integral can create dependence on many regions at once. The unestimated terms in (3) are the signed contributions whose support or paired support meets more than $d$ translated gaps. The argument does not yet bound their sum.
