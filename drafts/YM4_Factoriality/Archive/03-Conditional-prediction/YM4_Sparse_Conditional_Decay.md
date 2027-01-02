# Decay through random observations in a time window

Work in the unselected periodic Wilson law at cutoff $K$, and use [the two microscopic comparisons (2)–(3)](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#two-local-comparisons). Distances below are physical. Write $\ell=h_K^{1-o(1)}$ with $\ell\ge h_K$, and let $0<\alpha<1$ be fixed. Take a deterministic list of sets of microscopic links, each in a cube of radius $\ell$ about its assigned point. The number of assigned points in any ball of radius $s\ge\ell$, with multiplicities, is bounded by
$$
                         K^{A_0}(s/\ell)^3 .                       \tag{1}
$$
The sets may overlap. For each set independently activate it with probability at most $K^{-D}$, independently of the field. Keep the activation pattern and all the raw links in the activated sets, denoted together by $C$. Write $\beta(A,B\mid C)$ for the expected variation norm of the difference between the conditional law of $(A,B)$ and the product of its conditional marginals. This includes averaging over the pattern. We use the convention with maximum two.

For a sufficiently large **fixed** $D$, there are $A_1,C_1$ independent of the list such that
$$
     \boxed{\displaystyle
       \beta(U_\ell,U^R\mid C)\le C_1 K^{A_1}(\ell/R)^{7/2},
                          \qquad \ell\le R\le\ell^\alpha .}         \tag{2}
$$
Here $U_\ell,U^R$ denote all the microscopic links inside the smaller and outside the larger cube with common centre. Any fixed exponent strictly between three and four is possible. The proof uses the strict difference from three. A deterministic sublist is allowed and any deterministic portions of individual sets can be used. There is no uniformity in conditioning values. In particular the result does not allow all the sites to be activated.

## Local comparisons used below

For two concentric microscopic cubical surfaces of radii $s,bs$, $b=K^\delta$, use the two estimates of the shell calculation for the chosen $\alpha$ with mesh exponents at least $\alpha K/2$. We spell out the forms needed.

1. The law of the **whole** inner region and the **whole** exterior has density ratio within $1\pm C b^{-4+\rho}$ relative to the product, up to additive variation $O_q(K^{-q})$ for every fixed $q$. This means that the joint measure differs in variation by that amount from some measure between those multiples of the product. It follows from (2) there by clipping the density on the two Hahn sets. The two full regions follow from the boundary version using the Wilson Markov property at the two cuts. We also use this at ratio $b^{1-2\kappa}$ up to fixed rounding factors, for $\kappa>0$ small fixed, making $\delta$ small enough for both comparisons.
2. If an event uses all the microscopic data in the annulus from $s$ to $bs$, including both surfaces, its occurrence jointly with a bounded weight $0\le W\le1$ outside the enlarged annulus of radii $s K^{-A_2},s K^{A_2}$ is bounded by
$$
   2\mathbb P(\text{event})\,\mathbb E W+C_q K^{-q}\mathbb E W
        +e^{C_q(\log K)^2}\mathbb E[W D_s]+e^{-cK^{3/2}}.           \tag{3}
$$
This is (3) of the shell calculation. The proof there uses the whole reached annulus between half the smaller and twice the larger radius. To include the intervening raw links in the reading use exactly that region with a spare fixed margin and the union version of [the weighted reverse estimate (3)](../04-Wilson-RG/YM4_Weighted_Reverse.md). Its tree and cycle list are unchanged. No separation within the graph was required in (8)–(10) there. The charges $D_s$ from [the nested count](../04-Wilson-RG/YM4_Nested_IV_Defects.md) are supported in this enlarged annulus and have product expectations bounded by $\exp(-c m(\log K)^5)$ on $m$ annuli at sufficiently separated mesh indices. The annular enlargements and required separation exponents are fixed independently of the requested $q$.

Consequently, on a list of concentric annuli of ratio $b$, if a local event per annulus has probability at most $K^{-q_0}$, simultaneous occurrence on any $m$ specified annuli has probability at most $K^{-q m}$ for any desired fixed $q$, by first choosing $q_0$ sufficiently large. Retain a fixed fraction with disjoint sufficiently separated enlargements. The product of the other events or charges is an admissible weight for (3). Iterate (3) and use the product bound on the charges, as in (11) of the shell calculation. The absolute errors are harmless since there are $O(K/\log K)$ annuli. Independent activation variables attached to each annulus are allowed. For the separated sublist their sets of indices are disjoint and can first be averaged in each local event. This assertion will be applied to functions of one trajectory only.

## An identity for two paths with common observations

We give the probabilistic step explicitly. Use a chain of surfaces $X_0,\ldots,X_n$ at the preceding radii. For fixed activation choices assign every observed link to the interval containing it, assigning surface links to one incident interval only. Include the inner and outer observations in their end regions. Given the surfaces the intervening fields are independent, by the original plaquette action. In the unconditioned law a transition has kernel
$$
        P_i(x,dc\,dy)=\mathcal L(C_i,X_{i+1}\mid X_i=x)
$$
where $C_i$ consists of the observed raw links assigned to that interval. Use also
$$
        Q_i(x,dc\,dy)=\mathcal L(C_i\mid X_i=x)\,
                                    \mathcal L(X_{i+1}\in dy\mid C_i=c).
$$
The one-transition laws from the original marginal $\pi_i$ of $X_i$ are denoted $P_i^*,Q_i^*$. They have the same $(x,c)$ and $(c,y)$ marginals. Define $w_i=dP_i^*/dQ_i^*$. There is no division by probabilities of fixed continuum values. At fixed cutoff the Wilson density is strictly positive continuous relative to Haar. Any shared coordinates specified in $c$ are fixed in the two conditional laws, and the remaining coordinates admit positive densities. These kernels and the ratio use just the choice of observations in this interval, independently of the activation choices in all the other intervals.

Suppose $|w_i-1|>\epsilon_b$ has probability at most $K^{-q_0}$ under both one-transition laws averaged over the activations, with $\epsilon_b<1/2$. In two conditionally independent paths given the common observations, there are four possible ratios between each pair of consecutive unordered states. Let $J$ be any specified list of positions. We claim that the probability that **at least one** of the four ratios is outside the good interval at every position of $J$ is at most $K^{-q |J|}$ for any desired $q$ with sufficiently large fixed $q_0$.

For either of the two original paths, the bad-ratio event is a local event of its annulus. This also applies to the event
$$
         u_i(X_i)>K^{-q_0/2},\qquad
       u_i(x)=\int 1_{\{|w_i(x,c,y)-1|>\epsilon_b\}}\,Q_i(x,dc\,dy),
$$
which has probability at most $K^{-q_0/2}$ by the $Q_i^*$ estimate and Markov. These events satisfy the simultaneous bound following (3) since each path has its unconditioned marginal when averaged over the common observations.

It remains to handle crossed pairs. Given the pattern, take any specified subset $I$ on which the two original ratios are good, both $u_i$ are small, and a specified crossed ratio is bad (the crossing direction may vary). Make a new single-path law $Q$ by using $Q_i$ in place of $P_i$ exactly at $i\in I$, with all other kernels, including the end observations, unchanged. Write $P$ for the original path law. Then $dP/dQ=L=\prod_{i\in I}w_i$. Let $Z=\mathbb E_Q[L\mid C]$ and write $Q^{(2)}_C$ for independent copies conditional on the observations under $Q$. For the event $H$ just specified the probability under the original conditional pair, integrated over the original observations, equals
$$
 \int \frac{\mathbb E_{Q^{(2)}_C}[1_H L_1 L_2]}{Z}\,dQ_C^{\rm marg}
                    \le 2^{|I|}\sqrt{\int Q^{(2)}_C(H)\,dQ_C^{\rm marg}} . \tag{4}
$$
Here $Q_C^{\rm marg}$ is the observation marginal under $Q$. Indeed the numerator is at most $Z^2$ by independence and at most $4^{|I|}Q^{(2)}_C(H)$ by the original-edge conditions. Take the geometric mean and then Jensen. The zero case contributes zero.

At fixed observations the consecutive trajectory segments separated by the replacements are independent under $Q$, because each replacement factors at fixed $c$. Keep every other crossing in the ordered list $I$. The two adjacent segments involved in each retained crossing are disjoint from those of every other retained crossing. Exchange the required segments of the two copies to put both arguments of that bad ratio on path one. The condition on $u_i$ at the first argument is preserved since it held on both copies. Discard every other condition. Integrating over the observation marginal now gives an upper bound by the single $Q$ probability of the retained events
$$
             u_i(X_i)\le K^{-q_0/2},\qquad |w_i-1|>\epsilon_b .
$$
In the forward order each event has conditional probability at most $K^{-q_0/2}$ given everything up to its incoming state, by definition of the replacement kernel. Hence (4) costs at most $2^{|I|}K^{-q_0|I|/8}$. This bound is uniform in the activation pattern. Classify the positions in $J$ by an original bad ratio, a large $u_i$, or a bad crossing with both original ratios good and both $u_i$ small. At least a fixed fraction belong to one class. Sum the fixed exponential number of choices and apply the preceding bounds. This proves the claim.

For clarity, the reason to control all four ratios is the following exact interchange identity. At the common observations condition further on the unordered pairs of states on every cut, also including the inner and outer regions with their incident cut states at the two ends. Label the two alternatives at each position arbitrarily. The relative weights of equal and opposite labellings between consecutive positions are
$$
     A_i=w_i(x,c,y) w_i(x',c,y'),\qquad
     B_i=w_i(x,c,y') w_i(x',c,y).
$$
All single-argument factors of $Q_i$ cancel between these alternatives. This follows directly by summing over the finite swaps of the two copies, so ties can use independent fair labels. The initial sign is uniform and the consecutive relative signs are independent with means $(A_i-B_i)/(A_i+B_i)$. The conditional variation between the inner and outer data and the product of their conditional marginals is bounded, after averaging, by
$$
                2\mathbb E\prod_i\left|\frac{A_i-B_i}{A_i+B_i}\right| .  \tag{5}
$$
Indeed integrate any table of the two ends against the difference of using the same and the opposite copy at the far end. The difference is bounded by two times the product of the absolute sign means. Each good position costs $C\epsilon_b$, and every position costs at most one. Expanding the bound with the bad indicators and using the simultaneous estimate gives $2(C\epsilon_b+K^{-q})^n$.

## Closing the induction on distance

Fix $\kappa,\rho>0$ sufficiently small that $(1-2\kappa)(4-\rho)>3.8$. Choose the small fixed $\delta$ in the two comparisons. We use $\epsilon_b=b^{-3.7}$. Work with all radii beyond a starting radius $s_0=K^{A_3}\ell$ large enough for the finer margins of the comparisons and the pin radii. Use consecutive cuts starting there with radii $s_0 b^i$, rounded to integer lattice cubes at a common lattice vertex. End with the last one before $R/2$. All mesh indices have the required lower bound. Rounding permits a fixed-factor enlargement of the initial cube and a decrease of the outer radius in the applications below. If there is no complete transition use the trivial bound. The estimate from (5), whenever established at every step, is at most $C K^{A_1}(\ell/R)^{7/2}$ with a fixed exponent $A_1$ even with the initial and final rounding losses, since $C b^{-3.7}+K^{-q}\le b^{-7/2}$ for large $K$ and $q$ sufficiently large. Fix these constants, the desired $q$ and the exponent $q_0$ required in the preceding argument before choosing $D$.

Induct on $R$ in lattice units, allowing arbitrary admissible lists in (1). For a transition with radii $s$ and $b s$, first keep only the pins assigned to that interval from candidate sets with centres inside radius $b^\kappa s$ or outside radius $b^{1-\kappa}s$. The two retained groups, including the corresponding endpoints, are respectively inside radius $2 b^\kappa s$ and outside radius $b^{1-\kappa}s/2$ for large $K$. Call the joint observation of these pins $C^0$. For each fixed pattern, the first local comparison applies to these groups with error coefficient
$$
                   O(b^{-(1-2\kappa)(4-\rho)})=o(\epsilon_b)
$$
and variation remainder $O_m(K^{-m})$ for arbitrary $m$.

This implies the same type of comparison between the joint law of the two endpoints with $C^0$ and the measure given by their conditionally independent product at $C^0$, with a fixed constant loss. To check this, clip the joint density as in the first comparison and normalise, at the indicated variation cost. A density between $1-\gamma$ and $1+\gamma$ relative to a product has, after conditioning on the two separate observations, a ratio to the product of its own conditional marginals between $(1-\gamma)^2/(1+\gamma)^2$ and its reciprocal. This follows by integrating the density over either coordinate or both at the given observations. Restoring the original law changes its conditionally independent product by at most a fixed multiple of the variation error, by disintegration.

Now add the remaining candidates in deterministic order, including only their parts assigned to this interval. The step of adjoining a pin $P$ to the previous observations $C'$ changes the endpoint conditional law, in integrated variation, by
$$
                            \beta(P,(X_i,X_{i+1})\mid C').
$$
This identity follows by disintegration. If its activation is zero the change vanishes. If active, its centre has distance at least $s/2$ from both surfaces. The induction bound at radius $s/3$ about that centre therefore bounds the expected change by $C K^{A_1}(\ell/s)^{7/2}$, conditional on this activation. In this induction the earlier pins form a deterministic sublist with deterministic truncations, still with independent activations. We average those earlier choices; we need no bound at each of their values. Inactive, unused or later indices can be ignored. The radius $s/3$ is strictly smaller than $R$.

Thus the expected variation between the conditional law at all the pins in this interval and the one at $C^0$ is at most
$$
       C K^{-D+A_0+A_1} (b s/\ell)^3 (\ell/s)^{7/2}
                  \le C K^{-D+A_0+A_1+3\delta}.                   \tag{6}
$$
The same bound with factor two holds for the products of conditional marginals. For the comparison at $C^0$ lifted to the full observation use its original conditional law to append the other pin values given $C^0$, independently of the endpoint pair. This preserves the relative estimate with its additive remainder. Equation (6) then compares these two lifted measures with $P_i^*,Q_i^*$ respectively, including the pattern average.

Choose $D$ sufficiently large. The resulting two-measure comparison with relative error at most $\epsilon_b/2$ and arbitrarily prescribed fixed polynomial precision in the remainder implies the required probability bound $K^{-q_0}$ on $|w_i-1|>\epsilon_b$ under both laws, by integration on each of the two exceptional sets and division by $\epsilon_b/2$. The exponent can be fixed before $D$ since the support exponents in (3) are fixed. Applying (5) proves the induction step and (2).

The strictly smaller radius in the induction controls the observation effects even though previously observed links can be adjacent to the new ones. The gain of $(\ell/s)^{1/2}$ in (6) comes from the dimension of the time window. The small activation probability pays the fixed polynomial constants. No estimate for a completely observed annulus was assumed.

## Application to a weak heat observation of the whole reached band

Take $j=K-o(K)$, $a=a_j$, $w=a(1+j)^{65}$ and the bounded cleared packet and spherical sides $S$ of [the heat calculation](YM4_Heat_Response.md). Use fixed physical units for powers of lengths. Keep the sphere unchanged. Write $\mathcal B(d)$ for all raw microscopic links at radial distance at least $d$ from it on the two separate banks in $|t|\le w$, with the same lattice rounding margins as in [the two-component exchange](YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides). Let $Z$ be **all** reached links in $|t|\le w/2$ and $Z_s$ their conditionally independent heat observations. These use the original $V_j$ and new independent group noises, without any extra frame average.

There is a deterministic choice
$$
        a^{1/12}\le d_K\le a^{1/24},\qquad T_*=\mathcal B(d_K),
$$
at which for a fixed constant $C_*$ and $s_*=C_*\log(2+j)$,
$$
                  \|P_{T_*,Z_{s_*}} f-P_{T_*}f\|_2^2=o(1)M^2.     \tag{7}
$$
In fact the gain is $O(M^2/K)$ plus the short-interval approximation error below. Take dyadic $d$ in this interval. The sum of the nonnegative gains
$$
      \|P_{\mathcal B(d/2)} f\|_2^2-\|P_{\mathcal B(d)} f\|_2^2
$$
is at most $M^2$. There are at least $cK$ candidates, so choose one with gain at most $C M^2/K$. No observation values are used to make this choice.

At $s_*$ put $p=C e^{-\lambda_1 s_*}$, increasing $C$ to dominate the sup distance of the heat kernel from one. Each observation is exactly a mixture of Haar with probability $1-p$ and a draw of density $1+(k_{s_*}(V_e^{-1}\,\cdot)-1)/p$ with probability $p$. All indicators are independent of one another and the Wilson field. Give the estimator the indicators too. For every active position supply the raw microscopic links in a cube of radius $\ell=w/8$ about it. These data and independent seeds suffice to simulate the joint observation up to $C e^{-c j^{3/2}}$ in variation, also keeping $f,T_*$. Indeed apply the [simultaneous forward computation](../04-Wilson-RG/YM4_Quotient_Collar.md#simultaneous-local-forward-calculations) with common uniforms in all overlaps and use its joint comparison before the heat measurements. On matching centres and reached links generate the identical heat outcomes. On a mismatch charge the probability only, without dividing it by $p$. This applies also if all prospective neighbourhoods are specified before drawing the indicators. The initial combined transition is included in the forward locality estimate. The deterministic list satisfies (1) for a fixed $A_0$, since there are only polynomially many time layers and $(\ell/a)^3$ is polynomial. Choose $C_*$ once so that $p\le K^{-D}$.

First give the active cubes with centres at radial distance at least $3d_K/4$. Their union and $T_*$ are contained in $\mathcal B(d_K/2)$, so the initial gain is at most the selected $C M^2/K$. Now disclose the remaining active cubes in fixed order. At each centre apply (2) with $R=d_K/8$, which is within its range for instance with $\alpha=1/30$. All preceding cubes are measured with independent indicators and the bound averages over them. The condition that the current cube is active does not affect their distribution. The entire $T_*$, all selector arguments and the cleared packet are in the exterior at this radius.

For detail on the last application, under the unselected law, with the preceding observations held, (2) supplies the variation from the product of the inner and exterior conditional laws. Multiplying both measures by the selector, an exterior weight, and normalising costs a fixed factor. Their joint marginals on the preceding observations and exterior still agree. Further conditioning on $T_*$ and restoring the two conditional marginals costs at most twice the resulting variation, since the reference now factors at the enlarged conditioning. This controls the squared prediction gain for $F$ by $C M^2$ times (2), using the first norm bound on the changed prediction and its bound $2M$ in supremum. The total over all positions, even dropping the factor $p$, is at most
$$
            C M^2 K^{C'} a^{-3} (w/d_K)^{7/2}=o(1)M^2 ,
$$
because $(1-1/12)7/2>3$. Orthogonality justifies the sum for the single ordered disclosure. The [short-interval comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) replaces $F$ by $f$ once at the two ends of this sum. Every supplied microscopic cube is in $|t|\le w$ and the indicators are independent. Thus no number of positions multiplies the approximation error. Projection to the simulated measurement only decreases the gain, and the bounded variational formula for the squared prediction norm transfers the joint variation error. This proves (7).

Finally, the upper estimate in [the heat calculation (1)](YM4_Heat_Response.md) applies with $(T_*,Z_{s_-})$, since its estimator needed only the blurred band. By the two-component exchange with a spare margin, $\|P_{T_*} f\|_2^2\le \|P_S f\|_2^2+o(1)M^2$. Thus if $J$ denotes the original final chord score on the whole band,
$$
 \begin{split}
 \mathbb E_\nu |f-P_S f|^2
 &\le \mathbb E_\nu |f-P_{T_*}f|^2+o(1)M^2\\
 &=2\int_{j^{-1/2}L_j^{-6}}^{C_*\log(2+j)}
       \sum_{e\in Z}\mathbb E_\nu
             |\operatorname{Cov}(f,J_e\mid T_*, Z_s)|^2\,ds+o(1)M^2.
 \end{split}                                                       \tag{8}
$$
This upper bound uses a wider auxiliary spatial opening and the same time width. It is not a tail estimate with the original $T=(S,O)$ held throughout. The small-time and large-time comparisons do not establish vanishing of the remaining interval.

## What a bound uniform in the side measurements would cost

The same two endpoints give an identity without any side observations. At $s_*$ use the same independent indicators and disclose **all** active cubes in deterministic order. In (2) one may use $R=a^{1/12}/8$ at every position, since the packet and selectors have fixed positive time clearance. The same sum now bounds the gain over the constants by $o(1) M^2$. The small-time estimator also uses no sides. Consequently, at the same couplings, on precisely the same whole-band observation $Z$,
$$
  2\int_{s_-}^{s_*}\sum_{e\in Z}
       \mathbb E_\nu |\operatorname{Cov}(f,J_e\mid Z_s)|^2\,ds
                            =\operatorname{Var}_\nu(f)+o(1)M^2 .   \tag{9}
$$
For any bounded column with nonvanishing limiting variance, an upper bound on the middle integral tending to zero that was uniform under omission of the sides would contradict (9). The question in (8) is the effect of keeping the banks in the conditional covariance. Neither (9) nor the relative estimate on sparse observations gives an obstruction to vanishing with those banks fixed.
