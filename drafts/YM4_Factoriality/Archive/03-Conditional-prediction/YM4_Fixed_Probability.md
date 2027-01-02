# Conditioning on independently sampled links at fixed positive probability

Use the microscopic periodic Wilson law and the notation for squared Hellinger distance in [the squared comparison](YM4_Heat_Sparse_Bounds.md). Fix $\alpha>0$ less than one, and $\ell\ge h_K$ with $\ell=h_K^{1-o(1)}$. Suppose there are at most $C_0(R/\ell)^4$ candidate sets centred in each ball of radius $R\ge\ell$. Each candidate is a prescribed set of raw links within distance $\ell$ of its centre. Keep each independently with probability at most $p_0$, independently of the field. Let $C$ be all retained coordinates and all the indicators. For sufficiently small **constant** $p_0>0$, independent of the cutoff, we obtain
$$
       H_C(U_\ell,U^R)\le C_1(\ell/R)^7,\qquad
                  \ell\le R\le\ell^\alpha.                        \tag{1}
$$
We use cubes throughout. Constants can depend on $\alpha,C_0$, the group and the construction at the fixed period. The main extra point is the estimate on several annuli of fixed radius ratio **together**, before the summation over histories. It allows a fixed ratio even though the locality estimates for the reverse probability use distances growing with the mesh index.

## Joint measurements on a logarithmic range of scales

In this proof put $L=1+\log(2+K)$. Let $B$ be a sufficiently large fixed number. We will use families of concentric cubical annuli of radius ratio $B$, with the ratio of the largest to smallest radius at most $L^A$ for any fixed $A$. The members chosen for a comparison have gaps. All outer radii fit in the range of (1), allowing fixed factors. Here are the two conclusions required, with $K$ sufficiently large after $B$ is chosen.

* On two surfaces of ratio $B$ the joint law differs from a measure between $1\pm C B^{-4+\rho}$ times the product by at most $C_q B^{-q}$ in variation. Here $\rho>0$ is fixed small, and $q$ can be any prescribed large fixed exponent. The same holds at ratio $B^{1-2\kappa}$ for fixed small $\kappa>0$ with the corresponding power. The comparison extends to the full inside and exterior by the microscopic Markov property.
* If an event on each of $m$ specified annuli has probability at most $B^{-q_0}$, their joint probability is at most $B^{-q m}$, with $q_0$ sufficiently large depending on $q$. Here the annuli may contain all raw coordinates, with private independent marks. We can require the annuli initially chosen for the proof to have outer radius at most $1/B$ times the inner radius of the next; otherwise keep at least half the specified indices and increase the requested exponent. The assertion holds within this logarithmic range, $m\le C_A(1+\log L)$.

We prove these conclusions using the reached law itself. Let $s$ be the smallest radius. Choose a reached mesh with $s/a_i$ of order $L^{12}$ when available. If the microscopic mesh is too coarse choose the microscopic field. This includes the very first levels where there is no incoming chord. In the latter case the reading graphs below are taken directly on the microscopic configuration. If there is an intervening fixed step ratio, use the finer of the adjacent available choices, at cost only a fixed factor.

In the reached case apply the reverse comparison at separation $L^8$ from [the squared calculation](YM4_Heat_Sparse_Bounds.md#changing-the-radii-in-the-two-local-comparisons) with exterior weight one. It replaces the raw data in the chosen graphs by kernels using the reached arrays in their disjoint enlargements, with joint variation error $O_q(K^{-q})$ for each $q$. For the joint statement one first replaces the conditional law on one graph given the whole grid and all other raw graphs, then repeats on the remaining ones, with the sum of the integrated errors. The large $K$ power here follows from the $e^{-c L^5}$ local error before the moment comparisons and the unweighted bounds on the charges. Enlarge the graphs by less than a fixed small fraction of their radii. Use gauge averaging separately on their incident sites, possible because the graphs are disjoint. This leaves arbitrary raw tables after restoration of independent site frames. Independent marks can be integrated in the local functions. For the two surfaces take just the boundary neighbourhoods. All graph diameters in the selected mesh, filling areas and coordinate counts are bounded by fixed powers of $L$.

On graph $a$ choose a tree and its fundamental cycles. As in [the cycle estimate (4)](../04-Wilson-RG/YM4_RG_Local_Sums.md#the-actual-local-integration-identity) let $\ell_{aj}$ be their linear currents normalised separately on each graph with the inner product of $G=(Q+d_0d_0^*)^{-1}$ on the cover, $Q$ the unscaled regular Hessian. Let $Z_a$ be the corresponding vector of scaled loop logs in fixed common rooted frames, with equivariant clips. Include colour. The matrix $\Sigma$ of inner products of all currents has identity diagonal blocks. The ordinary estimate for one collection in [the shell proof](../04-Wilson-RG/YM4_Wilson_Shell_Decay.md#cycle-coordinates-and-an-identity-with-a-specified-error) applies on a larger analysis cube of side comparable to $K^{1/400}$. On the microscopic input use the Wilson action directly and [the curvature estimate](../04-Wilson-RG/YM4_RG_Curvature.md). The resulting identities, with the same proof using the inverse of the cycle derivative, are
$$
       W_j Z_k=\zeta\delta_{jk},\qquad
       -\operatorname{div}W_j=\zeta(\Sigma^{-1} Z)_j+E_j .         \tag{2}
$$
Indeed take the columns $G\ell$ with the large-radius cutoff and combine with $\Sigma^{-1}$. The commutator error times the bound after linear gradient subtraction, the chart errors and divergences are $K^{-c}$ times fixed powers of $L$. The bounds on $\Sigma^{-1}$ used here follow just below. Off a set of probability smaller than every inverse power of $K$, $\zeta=1$, $|Z|\le L^C$, $|E|\le K^{-c'}$. Globally all quantities have polynomial bounds in $K$, and $\zeta$ is a common smooth cutoff. The fields are varied only in these equations, never in the measurement tables. This applies on the product of $O(1+\log L)$ independent copies, using the product cutoff and the direct sum matrix.

### The sum over all cycle pairs

If all the first currents are in a ball of radius $d$ and all the second outside a concentric ball of radius $D\ge 8d$, then
$$
                       \|\Sigma_{12}\|_{\rm HS}\le C(d/D)^2.      \tag{3}
$$
For detail write $u_j=G\ell_{1j}$. At $|x|\ge 3d$, the array of its values over $j$ has second norm $\le C d^2 |x|^{-3}$, and for one difference the bound is $C d^2 |x|^{-4}$. To see it for a scalar component, subtract the constant value at the centre from the corresponding row of $G(x,\cdot)$ and multiply by a cutoff one on the first ball, zero outside radius $2d$, with derivative $C/d$. This leaves the pairing with each closed current unchanged, since the coordinate sums of a cycle are zero. Use the kernel and difference bounds of the shell calculation. The resulting full first-difference norm is bounded by $C d^2 |x|^{-3}$ by counting $O(d^4)$ sites; differentiating at $x$ gains another inverse distance. Bessel's inequality in the $G$ metric applies since the $G^{-1}$ form is bounded by a constant times the squared first-difference norm. The finitely many components cost only a constant.

Now for each $j$ multiply $u_j$ by a cutoff zero inside radius $D/2$ and one beyond $D$, with first differences $C/D$. The pairings with the second currents are unchanged. Bessel again, this time for the second family, bounds the sum of squares by the sum of the squared first-difference norms of the cutoff arrays. The preceding pointwise estimates, summed outside $D/2$, give $C d^4/D^4$ including the cutoff derivatives. This proves (3) independently of both graph sizes. Therefore the off-diagonal matrix in a list of $m$ annuli with the stated separations has operator norm at most $C B^{-2}$ and squared Hilbert–Schmidt norm at most $C m B^{-4}$ by geometric summation. The inverse is bounded by two. The off-diagonal blocks of $\Sigma^{-1}$ have the same two bounds, by subtracting identity, the inverse identity and removing diagonal blocks.

### Moments sufficient for joint events

We give the moment details to avoid a constant raised to the dimension of the graphs. Write $\mathfrak S$ for $\Sigma$ or a direct sum as in (2), and use $Z$ temporarily for the full list on that product. For a real symmetric matrix $A$ with norm bounded by a constant let
$$
              D_A=Z^{\rm t} A Z-\operatorname{tr}(A\mathfrak S).
$$
For even $p$ up to any fixed multiple of $1+\log L$ we have on the good event $\mathcal G$ of (2)
$$
   \|1_{\mathcal G}D_A\|_p
       \le C\big(\sqrt p\,\|A\|_{\rm HS}
                       +p\|A\|_{\rm op}\big)+K^{-c''/p}.          \tag{4}
$$
Indeed apply (2) multiplied by $\mathfrak S$ to $(AZ)_j D_A^{p-1}$ and sum. The derivative on $AZ$ cancels the trace. On the second factor it gives $2(p-1)(AZ)^{\rm t}\mathfrak S(AZ)D_A^{p-2}$ after summation. For these increasing degrees insert a smooth cutoff of $|Z|$ at twice its good bound, one on a neighbourhood of the good set. All polynomial multipliers and their derivatives there are at most $\exp(C(1+\log L)^2)=K^{o(1)}$. Hence the bad event and score errors cost $K^{-c'''}$ in the moment equation using the stated global polynomial bounds on (2), and we can use the indicator of $\mathcal G$ after integration. Thus
$$
    \|1_{\mathcal G}D_A\|_p
      \le C\sqrt p\,\|1_{\mathcal G}|AZ|\|_p + C K^{-c'''/p}.
$$
For $p\ge4$ apply this same inequality at the **same** $p$ to $A^2$, with fixed norm allowance enlarged, and use $|A^2 Z|\le\|A\|_{\rm op}|AZ|$. Then
$$
 \|1_{\mathcal G}|AZ|\|_p^2\le C\|A\|_{\rm HS}^2+
                C\sqrt p\,\|A\|_{\rm op}\|1_{\mathcal G}|AZ|\|_p
                      +C K^{-c'''/p}.
$$
Here we used monotonicity of norms from $p/2$ to $p$. Solving the quadratic proves (4) with a smaller $c''$. The same proof with the second moment, or the fourth moment bound, covers $p=2$. All constants before the matrix norms are numerical up to the spectral bounds already stated.

### Joint probabilities on the annuli

Take $m+1$ independent copies numbered from $0$ to $m$. Rotate each pair $(Z_a^0,Z_a^a)$ by angle $t$, leaving every other block fixed, with the sign chosen so that block $a$ in copy zero becomes $Z_a^a$ at $\pi/2$. Denote the generator by $A$ and its exponential by $U_t$. Use $H$ the product of the nonnegative readings on copy zero, each bounded by one. Put $m(t)=\mathbb E[\zeta H(U_t Z)]$ with the product cutoff. Differentiating by means of (2) in the original coordinates gives
$$
          m'(t)=\mathbb E[\zeta H(U_t Z)D]+O(K^{-c}),
       \qquad D=Z^{\rm t}\mathfrak S^{-1} A Z .                    \tag{5}
$$
The generator has trace zero. So does the contraction of the symmetrised matrix of $D$ with $\mathfrak S$. The diagonal blocks of the precision in the graph index commute with the pair rotations and make no contribution to $D$. The remaining symmetric matrix has operator norm at most $C B^{-2}$ and Hilbert–Schmidt norm at most $C\sqrt m B^{-2}$. Indeed only the columns or rows touched by $A$ occur. On copy zero use the full squared estimate $C m B^{-4}$, and each other copy contributes only a single block column or row costing $C B^{-4}$. This avoids a further factor of $m$.

By (4), for even $p$ of order $qm$ or larger in its allowed range,
$$
        |m'(t)|\le C p B^{-2} m(t)^{1-1/p} + O(K^{-c'/p}).
$$
All failures can be charged uniformly in $t$, since the tables are bounded and no derivatives of them occur on the right. For example add $K^{-c'/(2p)}$ to $m(t)$ before taking its $p$-th root, absorbing the last error, to get
$$
    m(0)^{1/p}\le m(\pi/2)^{1/p}+C B^{-2}+o_K(1)
$$
uniformly in this range of $p$ (the additional power error is at most a constant times $K^{-c'/(2p^2)}$). At $\pi/2$ the readings are independent and their probabilities are at most $B^{-q_0}$ each up to negligible errors from the reverse kernels. Take $p$ the next even integer above $(q+2)m$, then take $q_0$ large relative to $q$. For sufficiently large $B$ the right side is at most $B^{-1}$, giving the desired bound after absorbing fixed constants and the reverse comparison. All the additive errors $K^{-c}$ are negligible compared to $B^{-q m}$ for fixed $B$ and $m\le C_A(1+\log L)$.

### Relative comparison for two surfaces

For this comparison rotate just the inner graph between two copies in (5). Take $H$ to be any nonnegative joint table bounded by one on the two graphs of the first copy after gauge averaging. At each $t$ it is invariant under the same colour conjugation of the two inner lists, since that conjugation commutes with the rotation. In (5) only cross terms between the inner and outer graphs remain, with coefficients of Hilbert–Schmidt norm at most $C B^{-2}$. Let $T_a$ be simultaneous infinitesimal adjoint rotation of both inner lists by the $a$th element of an orthonormal Lie basis. Write $\mathcal D_a$ for differentiation along $T_a Z$. Each cross term is linear in the inner list and hence
$$
                       \sum_a\mathcal D_a^2 D=-c_{\rm ad}D,
                              \qquad c_{\rm ad}>0 .
$$
Here the metric is the invariant trace metric on the compact simple Lie algebra. An integration by parts by (2) with coefficient $T_a Z$ gives
$$
     \mathbb E[\zeta H(U_tZ)D]
         =-c_{\rm ad}^{-1}\sum_a \mathbb E\big[
              \zeta H(U_t Z)\,(\mathcal D_a D)
                       (Z^{\rm t}\mathfrak S^{-1}T_a Z)\big]
                             +O(K^{-c}) .                          \tag{6}
$$
There is no derivative of $H$, because $\mathcal D_a H(U_tZ)=0$. The extra quadratic factor has zero contracted trace, and only the off-diagonal precision contributes since the diagonal blocks are colour scalar. Both quadratic matrices have Hilbert–Schmidt norm at most $C B^{-2}$. For $\mathcal D_a D$ its contracted trace is at most $C B^{-4}$ by Cauchy–Schwarz with the off-diagonal blocks of $\mathfrak S$; its graph-diagonal blocks vanish. Thus each quadratic factor on the good set has $p$-norm at most $C_p B^{-2}+o_K(1)$ for every fixed $p$. In (6) discard the part where their product exceeds $B^{-4+\rho}$ at absolute cost at most $C_q B^{-q}$ for any fixed $q$ by Hölder with a sufficiently high moment. The derivative in (5) therefore has bound $C B^{-4+\rho}m(t)+C_q B^{-q}$. Integration proves the relative estimate, first on smooth nonnegative tables, then by endpoint measure approximation. The smooth approximation can be averaged under the inner adjoint action. The case of the smaller fixed ratio uses that ratio throughout. No unobserved frame is given as an extra measurement.

## Counting rare events at fixed ratios

We explain the remaining step from the logarithmic range to arbitrary lengths of the chain. Take the local likelihood-ratio or one-state exceptional events of [the conditional interchange proof](YM4_Sparse_Conditional_Decay.md#an-identity-for-two-paths-with-common-observations), with the fixed ratio $B$ and probability at most $B^{-q_0}$ per event. Their dependence on the indicators is local to the respective annuli. For any $m$ specified events, we need a probability bound $B^{-qm}$ on their joint occurrence, with $q$ fixed independently of $K$. The following counting works for arbitrary such local events.

Group consecutive annuli into intervals of
$$
                   n_L=\left\lceil A\log L/\log B\right\rceil
$$
positions with fixed $A$ sufficiently large. Use the joint estimate within each such group. In that estimate the exponent can be increased by any fixed amount before choosing $q_0,B$. If $m_i$ events are specified there, their probability is at most $B^{-q' m_i}$. Their conjunction is a function on a microscopic annulus of ratio at most $B L^A$ with its local marks. Apply [the weighted comparison (5)](YM4_Heat_Sparse_Bounds.md#changing-the-radii-in-the-two-local-comparisons) to the conjunction. More precisely its proof allows any smaller annulus within the given graph and an upper radius of any fixed power of $L$ times the inner one (choose the larger power first). The $L^{B_2}$ separation fits by retaining one of a fixed number of congruence classes of groups having the greatest total number of specified events. The retained number is at least a fixed fraction of $m$. The exponent $B_2$ depends on $A$ and the fixed analytic bounds but not on $q'$ or $B$; $B$ is constant and eventually at most $L$. Disjoint indicators in the retained groups may first be averaged.

Use the [count with the two distances](YM4_Heat_Sparse_Bounds.md#the-simultaneous-count-with-two-different-distances) processing the retained groups from larger to smaller. In a group the first term of (5) costs at most $2B^{-q'm_i}+C_b L^{-b}$; take the exponent $b$ sufficiently large to pay for the whole group even if every position is specified. Every retained charge permits dropping $O(\log K/\log B)$ individual positions while costing $\exp(-c L^5+C L^2)$ after the mixed bound. The initial absolute-error range contains at most $O(\log K/\log B)$ positions, so the allowance $C_b K^{-b}$ there suffices, using the geometric-mean bound of the cited count in the presence of previous charges. This gives $B^{-q m}$ after summing the choices. The parameters can be taken in the order $A$, separation constants, desired probability exponents, and finally $B$ and $K$. The constant $A$ need only exceed the fixed lower range of the weighted proof, since other fixed powers used for variation and margins can be chosen after $A$.

## Induction for (1)

Use fixed ratio $B$ with initial radius $C_2\ell$, taking $C_2$ large enough for the geometric margins. In the preceding count, if a group starts below the minimum weighted radius $h_K L^{B_1}$, keep that initial group or groups in the finite logarithmic comparison without the remote weight. They comprise only $O(\log L/\log B)$ positions. One may separate them from the larger groups by a fixed number of group positions as follows. Split the specified positions into those up to radius $h_K L^{B_1+2A}$ and those beyond. If the former comprise at least half the total, use the logarithmic range comparison alone with the corresponding exponent and fixed range. Otherwise discard the former and apply the preceding count. Thus there is no initial loss growing with $K$.

Use $\epsilon_B=B^{-3.7}$ and $(1-2\kappa)(4-\rho)>3.8$ as in [the induction on distance](YM4_Sparse_Conditional_Decay.md#closing-the-induction-on-distance). With the simultaneous count, the conditional interchange including crossed pairs and [the squared sign estimate (2)](YM4_Heat_Sparse_Bounds.md#two-elementary-facts-about-squared-distance) gives at most $2 B^{-7 n}$ for $n$ complete transitions after fixing exponents and $B$. Thus $C_1$ in (1) can be fixed before $p_0$.

In the induction step use the relative two-surface estimate for the near groups. The contribution of the middle observations in an interval starting at $s$ is at most
$$
                   C C_0 C_1 p_0(Bs/\ell)^4(\ell/s)^7
                                      \le C C_0 C_1 p_0 B^4
$$
in squared distance, by [the sequential inequality (4)](YM4_Heat_Sparse_Bounds.md#two-elementary-facts-about-squared-distance). This uses the induction hypothesis at $s/3$ separately for each activated candidate with all earlier candidates retained according to their original law. Taking the square root suffices for the error in variation. Choose $p_0>0$ sufficiently small after fixing $B,C_1$ so the resulting error gives the required $B^{-q_0}$ probability of an exceptional ratio under each of the two one-transition laws, with the same clipping and conditional-product argument as in the preceding induction. This proves (1).

## Consequence for the microscopic Wilson probability

Use the same bounded cleared packet $F$, sides $S$, periodic preparation and $f=P_{X_0}F$ as in [the heat estimate](YM4_Heat_Response.md). Let $h=h_K$ and keep $w=a_j(1+j)^{65}$ with $j=K-o(K)$. In particular $w=h^{1-o(1)}$ and $w\gg K^{61}h$. Let $Z$ now consist of the **microscopic links** in $|t|\le w/2$, with no coarse fields measured. Put $Z_s$ equal to these links with independent group heat noise of time $s$ in the metric of the preceding calculation. Use the raw bank observations $T_*=\mathcal B(d_K)$ in $|t|\le w$, as in [the choice by dyadic summation](YM4_Sparse_Conditional_Decay.md#application-to-a-weak-heat-observation-of-the-whole-reached-band), with $h^{1/12}\le d_K\le h^{1/24}$. The choice only requires
$$
        \|P_{\mathcal B(d_K/2)} f\|_2^2-\|P_{T_*} f\|_2^2
                                                \le C M^2/K .
$$
There exists a **fixed** $s_+<\infty$ for which
$$
     \|P_{T_*,Z_{s_+}} f-P_{T_*} f\|_2^2\le C M^2/K,\qquad
     \|P_{Z_{s_+}}f-\mathbb E f\|_2^2=o(1)M^2 .                    \tag{7}
$$

Indeed use one candidate per microscopic edge, with $\ell$ equal to a fixed multiple of $h$. The packing assumption holds by dimension four. Choose $s_+$ such that the heat density $k_{s_+}$ has $\|k_{s_+}-1\|_\infty\le p_0$. Then every noisy observation can be generated by revealing the original edge with probability $p_0$, independently, giving density $1+(k_{s_+}-1)/p_0$ translated from it when revealed and Haar otherwise. The estimator with the indicators and the revealed edges can do at least as well. No approximation of a coarse link from its neighbours enters this step.

First give the retained links at radial distance at least $3d_K/4$, then add the others in deterministic order. For each addition the previous observations are a sublist with independent activations. At radius $d_K/8$ about the new position the packet, selectors and $T_*$ are exterior data. Thus by (1) the sum of the squared prediction gains for $F$ in these additions is at most
$$
                         C M^2 h^{-4}(h/d_K)^7=o(M^2/K).
$$
Here we used the squared variation bound by four times the squared Hellinger distance. As in [the two-list argument](YM4_Heat_Sparse_Bounds.md#the-upper-heat-time-can-be-reduced-to-a-multiple-of-loglog-k), conditional on the earlier observations the comparison product and the true law have identical exterior marginal. Tilting by the bounded positive exterior selectors and disintegrating over $T_*$ therefore preserve the estimate with fixed constants, then restore the inner marginal by contraction. The first group is covered by the choice of $d_K$. Switch between $F$ and $f$ only at the two ends of the sum using the [short-interval estimate](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) of order $C M w^{1/4}$ in second norm. Without $T_*$ one can use radius $h^{1/12}/8$ at every position. This proves (7).

At the other end of the integral take $s_-=K^{-1/2}(1+\log(2+K))^{-6}$. Then
$$
               \mathbb E|f-P_{Z_{s_-}}f|^2\le C M^2 h(1+K)^{61} .  \tag{8}
$$
Apply the proof of [the small-time comparison](YM4_Heat_Response.md#recovering-the-row-with-all-reached-links-blurred) on the initial lattice itself. The input density here is the plaquette Wilson density, (5) there follows by twice differentiating the plaquette chord and bounding the term with an undifferentiated defect, and the order-one coordinate terms are handled in the same way. There are no compulsory or long-range terms. The count (4) uses the original action on the shortened microscopic cube, with the same cell size and thresholds; the reflected pressure bound follows by the same short-cube normalisation, or directly by bounding the bare partition function per site from below on small balls. The heat factor, the convex penalty and the comparison for the two copies are unchanged. There is just the one reverse integral from the heated to the original grid. The dependence radius $C h K^{60}$ and the time displacement $h(1+K)^{61}$ fit the observed window. The proof therefore gives (8) without using any boundedness hypothesis on a continuum boundary field.

For $s>0$ define
$$
       J_{s,e}=\nabla_{z_e}\log k_s(U_e^{-1}z_e)
                                  \big|_{z=Z_s},\qquad
       C_T(s)=\sum_{e\in Z}
          \mathbb E|\operatorname{Cov}(f,J_{s,e}\mid T,Z_s)|^2 .
$$
Here $U_e$ is the original microscopic link. This derivative replaces the chord score of the other calculation since there is no chord in this observation. Differentiating the two heat densities and integrating by parts for $s\in[s_-,s_+]$ at each fixed cutoff gives
$$
 \begin{split}
      \mathbb E|f-P_S f|^2
       &\le\mathbb E|f-P_{T_*}f|^2+o(1) M^2\\
       &=2\int_{s_-}^{s_+} C_{T_*}(s)\,ds+O(M^2/K),\\
      \operatorname{Var}(f)
       &=2\int_{s_-}^{s_+} C_{\varnothing}(s)\,ds+o(1)M^2 .
 \end{split}                                                       \tag{9}
$$
The first inequality uses the two-component lift exchange inside $S$ with spare clearance for $\mathcal B(d_K)$. If desired apply the exchange to the larger raw banks at distance $4w$ and then use inclusion. Only the observation was changed. The Wilson measure, prescribed sphere, selector stages and the bounded approximation are the same. In particular the upper endpoint of this interval can be chosen independently of $K$. Estimate (8) alone has no bearing on the full loss of information between the two endpoints.
