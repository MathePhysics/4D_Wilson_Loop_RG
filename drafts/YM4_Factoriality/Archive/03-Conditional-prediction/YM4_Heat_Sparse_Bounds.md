# Squared conditional distance for observations at random positions

Use the same periodic law and hypotheses as in [the proof with conditional copies on concentric cuts](YM4_Sparse_Conditional_Decay.md). Write $L=1+\log(2+K)$, and take any $\ell\ge h_K$ with $\ell=h_K^{1-o(1)}$. In place of (1) there we allow
$$
               L^{A_0}(R/\ell)^4
$$
possible observations with centres in each ball of radius $R\ge\ell$, each using raw links within distance $\ell$ of its centre. Each is retained independently with probability at most $L^{-D}$ for a sufficiently large fixed $D$. We also allow a second independent list with radius $\ell'\ge\ell$, $\ell'/\ell\le K^{A_0}$, at most $K^{A_0}(R/\ell')^4$ possible observations with centres in a ball of radius $R\ge\ell'$, and probabilities at most $e^{-c L^2}$. The observation $C$ includes all the indicators and the raw coordinates of the retained sets. Deterministic truncations and sublists are allowed. Define
$$
  H_C(A,B)=
   \mathbb E\,d_{\rm h}^2\bigl(\mathcal L(A,B\mid C),
          \mathcal L(A\mid C)\otimes\mathcal L(B\mid C)\bigr),\qquad
      d_{\rm h}^2(P,Q)=\int(\sqrt{dP}-\sqrt{dQ})^2 .
$$
For $\ell_0=\ell$ or $\ell'$ and $\ell_0\le R\le\ell^\alpha$, $0<\alpha<1$ fixed, we have
$$
        \boxed{\displaystyle H_C(U_{\ell_0},U^R)
                       \le C_0 L^{A_1}(\ell_0/R)^7 .}             \tag{1}
$$
The two arrays are the inside and exterior of concentric cubes. In particular, the fourth dimension in the count, including the time direction, is allowed even with a fixed power of the logarithm in the probability assumption. We describe all changes to the earlier proof.

## Two elementary facts about squared distance

First, in the two-copy interchange (5) of the preceding proof, use the same unordered states at every cut as common auxiliary variables under both measures. Given those states the relative sign of the two endpoint labellings has mean
$$
                         m=\prod_i (A_i-B_i)/(A_i+B_i).
$$
The distribution using opposite copies at the two ends has the negative of this mean, with the same uniform first sign. Consequently the squared distance between the two sign laws is $2(1-\sqrt{1-m^2})\le 2m^2$. Marginalisation and averaging over the auxiliary variables give the bound
$$
        H_C(U_{\ell_0},U^R)\le 2\mathbb E
                      \prod_i |(A_i-B_i)/(A_i+B_i)|^2 .           \tag{2}
$$
This squares the contribution of each regular interval before the exceptional events are counted.

Secondly, if $P,Q$ are two sequential experiments with conditional transition distances $d_l^2$ in this convention, then
$$
                         d_{\rm h}^2(P,Q)\le C\sum_l\mathbb E_P d_l^2 .       \tag{3}
$$
We need only equivalent densities after fixing discrete choices and removing repeated coordinates. Indeed stop at the first time $Z_l=\sqrt{dQ_{\le l}/dP_{\le l}}$ leaves $[1/2,2]$, or at the end. Under $P$ the conditional drift is $-Z_{l-1}d_l^2/2$. The squared distance on stopped histories is twice the expected drop in $Z$, hence is at most twice the right-hand sum. On an exit both mass contributions are bounded by a constant times the stopped squared distance since $1+Z_l^2\le 5(1-Z_l)^2$ there. The continuation costs at most the sum of those masses. This proves (3). Equivalently one may first use positive regularisations on finite partitions. In the application below the new middle observations are raw links away from the endpoint surfaces, after omission of all already held coordinates.

In particular, when $E$ denotes the joint endpoint pair and $C^0$ the two near groups of observations, the cost in expected squared distance of changing the posterior of $E$ from $C^0$ to $(C^0,C_1,\ldots,C_m)$ is at most
$$
                  C\sum_l H_{C^0,C_{<l}}(C_l,E).                  \tag{4}
$$
Compare the true joint law, in order $(C^0,E,C_1,\ldots,C_m)$, with the experiment that draws $E$ given $C^0$ and generates subsequent observations given just $C^0$ and their past. Apply (3). The two joint laws agree on the entire observation marginal. Conditional products of the two endpoint marginals cost at most twice the joint squared distance by contraction and the product affinity identity.

## Changing the radii in the two local comparisons

Use $b=L^{B}$ with $B$ a sufficiently large constant, and compare surfaces of radii $s,bs$. Keep the ratios $b^{1-2\kappa}$ of the inner comparison as well. In this section $s$ is a spatial length, not heat time. There are fixed powers $B_1,B_2$ so the following holds at all the radii $s\ge L^{B_1}\ell$ of (1), increasing $B_1$ after the other choices. We take the endpoint exponents at least $\alpha K/2$.

* The relative error in (2) of [the shell calculation](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#two-local-comparisons) is $C b^{-4+\rho}$ plus additive $O_q(L^{-q})$ for every $q$.
* In its (3) one can allow the remote weight on the complement of the annulus of radii $s L^{-B_2},s L^{B_2}$. The estimate is
$$
   \mathbb E[W 1_E]\le (2\mathbb P(E)+C_q L^{-q})\mathbb E W
      +e^{C_q L^2}\mathbb E[W D_s]+e^{-c K^{3/2}},                 \tag{5}
$$
where the support of $D_s$ may extend to radii $s K^{\pm A_2}$ as before. Within $O(\log K)$ mesh exponents of the initial cutoff one may instead use $C_m K^{-m}$ for the last two terms for every fixed $m$. Away from that initial range one can choose the exponent $5$ in the negative log of the charge product from [the nested estimate](../04-Wilson-RG/YM4_Nested_IV_Defects.md).

Here are the parameter details.

In [the weighted reverse proof](../04-Wilson-RG/YM4_Weighted_Reverse.md) use cubical integration widths $l=L^5$ and allow a separation $a_i L^8$ for the varied slots, with $a_i L^8/4$ for the reading enlargement. The log tails and the short-period comparison give $K^C e^{-c L^5}$ in (4), (7), (8) there. The condition on the short-period cost holds because any fixed power of $L$ is $o(X_i)$ on this index range. All polynomial counts in the earlier proof remain polynomial in $K$ and the iteration of length $O(\log K)$ loses at most $e^{C L^2}$. This does not require the support of the charge to shrink.

When fewer than the required earlier grids are available, start that recursion at the microscopic field. Before the first step a remote observation kernel is a point mass independent of every varied link and the local reading is already given by its own coordinates. In that step there is no derivative of the point mass: in (6)–(8) there it factors out of the local input integral with the exterior held, including the forest gauges. The fixed combined initial step has the same regular estimates. The input and output regularity failures on all the polynomial patches in this initial range are bounded by $\exp(-c L^{10})$, increasing the allowed logarithmic powers of the plaquette and chord bounds, by the short-cube and single-site estimates in the nested calculation. They can be used **without** a weight at cost smaller than every power of $1/K$ even after the iteration. This proves the stated absolute allowance for the initial range.

For the first comparison use $s/a_i\asymp b^\nu$ as in the shell proof. Take $\nu$ sufficiently small for the fixed powers of the graph diameter in (6)–(7) there, and then $B$ sufficiently large that $b^\nu\gg L^{10}$ and the fixed logarithmic powers on the good event fit the additional $b^{\rho/16}$ allowances. All Taylor errors are smaller than every fixed power of $1/b$ needed here. In the high moment estimate for the linear remainders use the larger analysis cube $K^{1/400}$ as before. Markov's inequality with sufficiently high fixed moments now gives $O_q(L^{-q})$ for arbitrary $q$. The colour average and the independent-copy rotation are unchanged. Do the same for $b^{1-2\kappa}$.

For (5) use $s/a_i\asymp D=L^{B_3}$ with $B_3$ much larger than $B$, and $d=D^{1/20}\gg L^{10}$ in the inner cutoff of the shell argument. Take the outer variation radius $N=L^{B_4}$ with $B_4$ sufficiently large that
$$
                   C(bD)^C L^C/\sqrt N\le D^{-4}
$$
including the deterministic bound on $Z$. In the gradient subtraction at this radius one needs curvature averaging through ratio $\sqrt N$. This uses only $O(\log L)$ more levels and the same deterministic averaging inequality, with the error $N^4 L^C/\sqrt{X_i}$ smaller than every fixed negative power of $L$. For (8)–(10) of the shell calculation enlarge $B_3$ first so that $d^4 D^{-1+1/10} L^C=o(1)$ for the fixed log loss in (9). The support separation from either remote set can now be $L^8$ in mesh units by choosing $B_2$ sufficiently large. All powers in these choices are independent of the final probability exponent $q$. The power moment argument still permits arbitrary $q$ by raising the moment after the choices. This verifies (5) with the indicated separation, including events using the entire microscopic annulus.

On success all factors in the rotation error after integration by parts, other than the derivative of the remote weight, are bounded by fixed powers of $L$ in this use of the second comparison. Thus discarding a large directional reading in (10) of the shell proof with a high moment costs $O_q(L^{-q})\mathbb E W$ plus the weighted charges. The polynomial in $K$ bounds are needed on chart failure and for the integrated remote derivative, where the stronger bounds of the weighted reverse argument are available. The usual fixed enlargements not appearing in the variation support can still be polynomial in $K$.

## The simultaneous count with two different distances

Consider events on concentric annuli of ratio $b$, each with probability at most $L^{-q_0}$, using its full raw annulus and its local independent marks. For the moment use the first list of marks only. We claim a bound $L^{-q m}$ for every $m$ specified events, choosing $q_0$ sufficiently large depending on $q$. First retain a fixed fraction so that (5) applies with all other events as remote weight. Their marks are disjoint and can be integrated separately in the local functions. This separation costs a fixed number of positions in the list since $\log b=B\log L$.

Process the retained positions from larger to smaller radii. The first term of (5) removes the event at a cost of an arbitrary fixed negative power of $L$ by choosing $q_0$ large. In the term containing $D_s$ retain the charge and drop the next $C L/\log L$ positions, or all that remain if fewer. This is legitimate since the dropped factors are at most one. The constant is chosen so the remaining events have their $L^{B_2}$ enlargements separated from the charge, and subsequent charges will meet the separation assumption of the nested bound. At the end the cost of each charge in the integral is at most $\exp(-cL^5+C_q L^2)$. This pays for $L^{-q'}$ per removed or skipped position for any fixed $q'$. In applying (5) keep products of the earlier charges, each at most one, in the remote weight; the coefficients are scalar outside it. The initial microscopic range contains $O(L/\log L)$ positions and is processed last. There the $C_m K^{-m}$ absolute allowance covers all those positions at once by taking the exponent sufficiently large. Terms with previously retained charges require some care when using that absolute allowance. For such a term also bound the integral trivially by the product expectation of the retained charges alone. Taking the geometric mean preserves half the exponent of the charges and half the absolute exponent, both sufficient. The global error $e^{-cK^{3/2}}$ can be treated the same way, or summed directly with all prefactors since there are at most $O(K/\log L)$ positions. The binary choices in the iteration are absorbed by increasing $q'$.

For the large marks within $O(\log K)$ mesh indices of the initial cutoff, or at radii below $K^{A_3}\ell'$ with fixed sufficiently large $A_3$, first split into the event that a large mark touches those annuli and its complement. There are only $K^C$ possible large marks there, since the larger of the two radius thresholds is at most a fixed power of $K$ times $\ell'$. The probability cost $K^C e^{-c L^2}$ pays for the loss of all the affected positions. For clarity, in the case of occurrence one may apply Cauchy–Schwarz between this event and all remaining outer events, without assuming their independence. On the complement set those marks to zero in the local functions at the small radii. At radii larger than the thresholds the large marks in sufficiently separated annuli are disjoint and can be integrated just like the small marks. The probability bounds on an event with its local large marks set to zero in the initial range change by at most $K^C e^{-c L^2}$. The last argument requires only $O(L/\log L)$ positions to be discarded **relative to the starting radius**: if $\ell/h_K$ is larger than every power of $K$, the initial microscopic range is empty. This proves the simultaneous count for both lists. In the case of occurrence, one can discard one more fixed multiple of $L/\log L$ positions at the transition between the two ranges.

## Induction with four-dimensional counts

Use the chain and the relative-ratio proof of [the previous induction](YM4_Sparse_Conditional_Decay.md#closing-the-induction-on-distance) with $b=L^B$, initial radius $L^{B_1}\ell_0$ and the same choices $(1-2\kappa)(4-\rho)>3.8$, $\epsilon_b=b^{-3.7}$. The simultaneous count just proved and the change of probability in (4) of the previous proof give the simultaneous bad-ratio estimate for the four combinations with powers of $L$ in place of powers of $K$. The estimate (2) here therefore gives at most
$$
                   2(C\epsilon_b^2+L^{-q})^n\le 2b^{-7n}
$$
for the $n$ full transitions, choosing $q$ large. Absorb the missing end ratios and initial margin in $L^{A_1}$, fixing $A_1$ before $D$. Prove (1) by simultaneous induction on the outer radius for $\ell_0=\ell,\ell'$.

In an interval from $s$ to $b s$ the near observations are treated with the first local comparison as before. When $s<K^{A_3}\ell'$ the event of any large observation in the interval can simply be charged at probability $K^C e^{-cL^2}$. Otherwise both radii fit inside the margins of the two near groups. Apply (4) here to the middle observations. The total expected squared cost of the small observations is bounded by
$$
          C L^{-D+A_0+A_1}(bs/\ell)^4(\ell/s)^7
                         \le C L^{-D+A_0+A_1+4B}.
$$
The large observations similarly cost at most $K^C e^{-cL^2}$ using $\ell'$ in the induction when present. Turning the squared cost into variation loses at most a square root times two. As $D$ can be chosen last, this gives the required single-interval relative estimate with an arbitrarily prescribed fixed inverse power of $L$ as the additive allowance. This closes the induction.

In particular, the estimate is not restricted to a spatial section of bounded thickness in lattice sites. The use of the squared distance twice, at the interchange and in the chain (4), is important for this conclusion.

## The upper heat time can be reduced to a multiple of $\log\log K$

Use the same $Z,f,T_*=\mathcal B(d_K)$ as in [the whole-band application](YM4_Sparse_Conditional_Decay.md#application-to-a-weak-heat-observation-of-the-whole-reached-band). With fixed $C_*$ sufficiently large we can take
$$
                       s_*=C_*\log L .                            \tag{7}
$$
The point requiring a change is the radius in the simulation of a reached link. A polynomial radius for every one of the activated links would lose the logarithmic improvement in (1).

Use the [two choices of radii for the ordinary IV kernels](../04-Wilson-RG/YM4_RG_Side_Marks.md#forward-law-and-constant-probability-of-copying). First truncate all centres at radius $K^2$ in their output units. The error is $O(e^{-cK^2})$ in variation for the joint path law including the original field. At each step producing level $k\ge j$ let $b_k$ be the smaller of $K^2$ and $C L^2(a_j/a_k)^{1/2}$, rounded outward. For fixed inputs and local choice seeds let $p_1$ be the resulting large-radius chord density at one output and $p_2$ its version at $b_k$. By the uniform drift comparison the log ratio is bounded by $C K e^{-c b_k}$. For $b_k<K^2$ there is a fixed $c'>0$ such that
$$
            p_1=(1-\epsilon_k)p_2+\epsilon_k p_3,\qquad
                     \epsilon_k=e^{-c' b_k},
$$
with $p_3$ a probability density: take the difference divided by $\epsilon_k$, nonnegative by the log comparison. When both radii agree put $\epsilon_k=0$. Use independent indicators at all the outputs for the second summand, with the original choice seeds. Thus the decision to use a larger neighbourhood is independent of the field. No comparison of divided conditional probabilities on a rare branch is needed. Conditional on the indicated summand the output can be generated using the specified neighbourhood and a private uniform variable.

Start just the needed computations at the activated final links from the heat representation $k_{s_*}=1-p+p[1+(k_{s_*}-1)/p]$, $p=C e^{-\lambda_1 s_*}$. All the activation indicators here are independent of the other indicators. Where no larger neighbourhood is requested the input radius is at most
$$
                        C\sum_{k\ge j} b_k a_k\le C' L^2 a_j .
$$
Even along a sequence of large neighbourhoods the total reach is at most $C''K^2 a_j$. Therefore supply:

* the microscopic cube of radius $\ell=C_4 L^2 a_j$ about each heat-activated link;
* a microscopic cube of radius $\ell'=C_5 K^2 a_j$ at each cell of side $K^2 a_j$ where any output on any of these grids asks for the large neighbourhood.

The constants absorb fixed stencils, step ratios and the diameter of a cell. For the second list one can use all potential large draws, before determining whether they are needed. Partition their centres by disjoint cells and keep only cells within $C''K^2 a_j$ of the band. The cell indicators are independent and their probabilities are at most
$$
        \sum_{k\ge j} C K^8(a_j/a_k)^4
               \exp[-c' C L^2(a_j/a_k)^{1/2}]\le e^{-c''L^2}.
$$
Generate the individual flags in a cell conditional on this indicator with new independent seeds. This has the same distribution as generating all flags first. Any dependency path of a requested output either consists of small radii or is covered from its first large radius backwards by a supplied large cube. Shared intermediate variables are generated only once. Consequently the whole noisy band can be simulated with the two lists, including the correlations in overlapping computations. Both lists fit inside the microscopic interval $|t|\le w$, and the first count in (1) holds with a fixed $A_0$ since $(\ell/a_j)^4=O(L^8)$. The second count is immediate. Take $C_*$ in (7) to give $p\le L^{-D}$ with $D$ from (1).

The same deterministic choice of $d_K$ by dyadic summation applies. First give all activated cubes centred at radial distance at least $3d_K/4$, of either size, along with $T_*$. Their contribution to the squared gain is $O(M^2/K)$. Then give all the others in deterministic order, using (1) with $R=d_K/8$ and either inner radius. The previous estimates under an exterior tilt and additional exterior observations apply to squared distance as well: a bounded positive exterior tilt preserves conditional products of the reference, and restoring a marginal costs at most a fixed multiple in squared distance by contraction and the triangle inequality. More explicitly, at fixed earlier observations take the true joint law and the product of its two marginals. Their exterior marginals agree. After the common tilt by the selector, disintegrate over the exterior observation $T_*$, whose law still agrees. This controls the squared distance to a conditional product. Restore the inner marginal by contraction. The square of the variation is at most four times squared Hellinger distance, so a bounded packet's squared gain is bounded by $C M^2$ times (1). The number of cubes in both lists is bounded by $K^C a_j^{-4}$ even on the whole period. The sum is at most
$$
            C M^2 K^{C'} a_j^{-4}(a_j/d_K)^7=o(1)M^2 .
$$
Use the short-time comparison of $F$ with $f$ once at each endpoint of the ordered sum, and the joint simulation estimate. Thus
$$
                      \|P_{T_*,Z_{s_*}} f-P_{T_*} f\|_2^2=o(1)M^2 .
$$
The same argument without $T_*$, disclosing all activated cubes and using $R=a_j^{1/12}/8$, gives $\|P_{Z_{s_*}}f-\mathbb E f\|_2^2=o(1)M^2$.

By [the heat dissipation identity and small-time bound](YM4_Heat_Response.md) the two integrals of (8) and (9) of the preceding calculation therefore have the same conclusions with upper endpoint (7). This improves the upper endpoint in the comparison with a wider auxiliary opening. The original spherical boundary and the prescribed final observation $S$ remain unchanged. The result leaves the response between $j^{-1/2}(1+\log(2+j))^{-6}$ and $C_*\log(1+\log(2+K))$ open.
