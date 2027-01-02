# Several polar algebras without measurement partitions

Use a fixed selected Wilson vacuum and a prescribed radius. Take any fixed finite number of polar groups with fixed positive mutual clearances, in the geometry of [the two-order calculation](YM4_Polar_Orders.md). In all but one group use algebras with bounded representatives on compact parts of the near face. In one group allow the full polar algebra. All the groups can be noncommutative. We use the same matrix lift convention as in [the two-slot estimate](YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations).

For any Hermitian operation $A$ in their join, $K=\inf_c\|A-c1\|$, $L=1+\log(R/d)$, and the [finite-interval quantities](../08-Currents-and-forces/YM4_Local_Current.md#eliminating-the-long-interval-on-both-sides), the result is
$$
       J\le C_\epsilon\big(\gamma+K^2 L^{-2+\epsilon}\big),
 \qquad D_A(s,d)\le C_\epsilon(d/s)
                        \big(\gamma+K^2 L^{-2+\epsilon}\big)      \tag{1}
$$
for every $\epsilon>0$ and $d\le s\le R$. This gives (AL) if $K^2\le C_0 L^{2-\epsilon}J$, by using a smaller loss in (1) and absorbing. We use $R=1$ in the proof.

The new part is a comparison on the original joint column when a history has intermediate groups. The real adjoint order of an intermediate group is not freely reversible for this purpose. We use positive external imaginary parts in **one specified order**, and let a particular group occupy the last position when its scalar coordinate needs more accuracy. We use $L_b^{o(1)}$ for a cost bounded by $C_\eta L_b^\eta$ for every $\eta>0$, with $L_b=1+\log(1/b)$. The number of groups is fixed throughout.

## The product-state comparison

Take $d\le b\ll1$ and lengths from $\{0,b/2,b\}$. For $Z=\sum_l A_l T_{t_l}B_l T_{b-t_l}$ on joint tensors let $Z_*$ use the product representation and product heat. Write $D=\sum_l\|A_l\|\|B_l\|$. We prove
$$
      |\omega(Z)-\omega_*(Z_*)|
        \le C_\eta\big(L_b^{-1+\eta}\|Z_*1\|
                                      + L_b^{-2+\eta}D\big).     \tag{2}
$$
In each group one can include a second copy displaced along the same polar axis within a fixed short interval, with the same constants. As in the two-order calculation, use compatible spatial displacements for the compact representatives first.

In group $j$ let $E_j$ be the sum over the three lengths of the two-slot spaces of [the word estimate (6)](YM4_Polar_Orders.md#the-corresponding-bound-for-an-interval-word), with sum norm. Put
$$
     R_j z=(W_z(i)-\omega(W_z(i))1)1 .
$$
Here $1$ within the parentheses means the identity. Write $W_z^0$ for the word centred by subtracting $\omega(W_z(i)) U(b\,\cdot)$, so the total length is preserved. The norm of $R_j$ is at most one. When a word occurs in a bra, use the conjugate Hilbert space so that every functional discussed below is linear on $E_j$.

At an end with a fixed positive heat the unit scalar coordinates of the centred word have representations
$$
           f=R_j^* v+e,\qquad
           \|v\|\le C L_b^{-1/2},\quad
           \|e\|_{E_j^*}\le C b^{1/32}.                          \tag{3}
$$
We identify the Hilbert dual with the appropriate conjugate space. This follows by Hahn–Banach on the graph from (6) of the two-order calculation. Crucially, **the same $R_j$ works at both ends**.

### At an intermediate group

We need one estimate for an incoming vector $u$ of norm one. Suppose it is a linear combination with total coefficient cost $\le L_b^C$ of products of words of the other groups on the vacuum, separated by fixed strictly positive heats. Allow also reversed adjoints. The sum of the heat lengths is sufficiently small compared to the fixed spacelike gap. For fixed $s>0$ within that same allowance and any unit vector $v$, consider a scalar coordinate
$$
                f(z)=\langle v,T_s W_z^0(i) T_s u\rangle .
$$
Different fixed heat lengths on the two sides are allowed, and extra contractions on the $v$ side are harmless. Then
$$
     f=R_j^* w+e,\qquad
            \|w\|\le L_b^{o(1)},\quad
                       \|e\|_{E_j^*}\le L_b^{-1/2+o(1)}.        \tag{4}
$$

First consider a local projection $P$ in this group enlarged in real time by $2\sqrt b$. We have
$$
         \|P T_s u\|^2
           \le L_b^{o(1)}(\omega(P)+L_b^{-1})+O(L_b^{-M})
                                                                    \tag{5}
$$
for every fixed $M$. Here and in the proof of (4) one can take the constants uniformly on a compact interval of allowed positive heats. To verify (5) there is a simplification for the two-slot word. On the vacuum, and in operator norm on inputs with a fixed spare heat $T_a$, its value at $i$ can be replaced, with error $C_a\sqrt b\|z\|_{E_j}$, by a local bounded operation. Indeed for each length $t_l$ integrate
$$
                      \sum_i X_i \alpha_q(Y_i)
$$
against the Cauchy probability of scale $t_l$ on $|q|\le\sqrt b$. Its norm is bounded by the row times the column norm. Use a point mass for zero length. The omitted tail costs $C\sqrt b$ times this bound. On retained times the missing rightmost $U(q)$ on an input with heat $a$ costs $C\sqrt b/a$, and the outer padding costs $C b/a$. On the vacuum these two changes cost zero. A left padding on a reversed word is simply added to the positive exterior heat. Thus the stated product vectors can be replaced by products of local operations with the indicated positive heats, changing the vector by $O(L_b^C\sqrt b)$, by telescoping with a spare heat on the input to each pair. One can also keep a left padding as an additional small change of the adjacent positive heat. The sum of the coefficient costs stays polynomial.

For each product the proof of [the occupation estimate (5)–(6)](YM4_Polar_Concentration.md#occupation-of-a-rare-outcome) applies. To check the effect of a sum, let $Q$ be the projection that the empirical frequency of $P$ on a short line grid exceeds the threshold there. On the real diameter of the continuation in the common parameter multiplying the heat lengths, $Q$ commutes with all the local translated factors. Thus the norm after $Q$ on each product is at most the product bound times $\sqrt{\omega(Q)}$. For upper parameter the product bound holds by positive energy. Harmonic measure at $i$ gives an arbitrary inverse power of $L_b$ on each product by increasing the power in the occupation estimate. This absorbs the polynomial coefficient cost before averaging the grid origin. In the main term use the norm of the **sum**, at most one before the extra $T_s$. Spatial reproduction over the fixed short interval uses this same norm with half the spare heat retained. This proves (5). For the union of two axial copies the occupancy proof uses at most four translated grids of differences in its real Gram estimate. To ensure the disjoint subsets in the occupation proof still commute, one needs a choice of grid avoiding close coincidences with the second offset. We give it next.

Take grid length between $r$ and $2r$, $r$ fixed short, with $N$ points as in that proof, and offset difference $a\ge0$. If $a$ is smaller than $r/(4N)$, all nonzero grid steps differ from $a$ by at least $3r/(4N)$. Otherwise choose the step $h\in[r/N,2r/N]$ with $\operatorname{dist}(a/h,\mathbb Z)\ge 1/32$. This is possible because the interval of possible ratios has length at least $1/8$. Thus distinct grid positions still have clearance $c/N$ between their two-copy groups. The exceptional displacement counts in the energy proof on a segment of length $r'$ are bounded by $C(1+r' N/r)$ for the union of the grids of differences, irrespective of the offset. For intervals smaller than the spacing, one can count directly the exceptional intervals meeting the segment. Both the covariance and occupation proofs therefore have the same bounds, and the integration in the grid origin can cover a short fixed interval by extending the grids within the spare margins. The enlarged thickness $O(\sqrt b)$ only replaces $L_b$ by a comparable logarithm.

For $\|z\|\le1$ use the local replacement for the centred word in $f$, and integrate (5) on the spectral projections of the positive square of that replacement. Its norm is bounded by a constant and its vacuum column differs from $R_j z$ by $O(\sqrt b)$. This gives
$$
               |f(z)|\le L_b^{o(1)}
                  \big(\|R_j z\|+ L_b^{-1/2}\|z\|_{E_j}\big)
$$
after rescaling. Graph extension proves (4). The incoming state must be generated on the other groups. No bound on an arbitrary operator sandwich in terms of just its vacuum column was used.

### Approximating in a specified order

Expand the vacuum pairing by centring in each group. Inactive slots contribute the scalar vacuum functional. Work on one subset of $k\ge2$ active groups. The actual paired lengths agree across all the groups in an elementary term, but it is useful to consider the form also on arbitrary simple inputs of the $E_j$ with **independent** internal lengths. Give all groups the same total length $b$ by the right padding. Use the continuation with internal parameter $z$ and common external gap $t$ between consecutive groups, as in (2) of the polar history proof. The opposite order uses $-t-2bz$. At $t=-bz$ and real $z$ the first times of the different groups agree. All other entries retain their assigned internal times. For any independent choices of lengths the resulting scalar does not depend on the group order, since at small real parameters every pair from distinct groups commutes. Boundary uniqueness gives a single form $\Lambda$ at $z=i,t=-ib$. For the actual matched terms this evaluates the desired centred contribution.

At fixed $z=i$ this form, moved in $t$ about $-ib$, is analytic on a fixed disc. Its norm there on a smaller disc is at most a constant on simple inputs of norm one, and at most $C D$ on the actual matched tensor list, including the inactive slices. Here are the uniform estimates. With positive external heat $s$ expand the sandwiches in all compact groups by [the nuclear estimate (2)](YM4_Polar_Operations.md#a-uniform-estimate-on-two-successive-compact-operations). Padding only adds heat on one side. The remaining group has the row-column bound. The cost is $\exp(C s^{-5})$ by the two-slot slicing identity. At external imaginary parts of size $O(b)$ use the first rhombus of the displacement proof (8) there, with a fraction of the internal heat $b\rho$ on each entry of a nontrivial compact pair, and use single-slot sandwiches for a zero gap. This gives $\exp(C b^{-6})$ in the narrow strip. A fixed second rhombus with seventh-power suppressor gives the disc bound. These arguments are needed for boundedness on the disc only.

For each prescribed order we shall approximate $\Lambda$ using just **positive** equal external heats at that order. Let its common disc in the imaginary displacement coordinate $w$ be $|w|<r$, where $t=i(w-b)$. For any requested accuracy $L_b^{-M}$ and any $\eta>0$, choose fixed $0<a<c<r/4$ such that evaluation at zero is approximated to that accuracy by a linear combination of $O_{M,\eta}(1+\log L_b)$ evaluations on $[a,c]$ with total absolute coefficients at most $C L_b^\eta$. Indeed Taylor approximation on $[0,c]$ has error at most $C(c/r')^{p+1}$ at degree $p$ for $c<r'<r$. Interpolate that polynomial at the $p+1$ Chebyshev nodes on $[a,c]$. Each coefficient in the transformed Chebyshev basis is bounded by twice the maximum nodal value by discrete cosine orthogonality. At zero the basis elements have absolute value at most
$$
         \exp\left(p\,\operatorname{arcosh}
                                    \frac{a+c}{c-a}\right).
$$
Take $p$ a sufficiently large fixed multiple of $1+\log L_b$ for the Taylor error, then $a/c$ sufficiently small for the indicated coefficient cost and error. The external heat $w-b$ is positive and bounded below by $a/2$ for small $b$. The same nodes and coefficients apply on all simple inputs and on the actual list with the extra factor $D$. In the estimates below an arbitrarily small fixed rank or coefficient exponent is used instead of a literal limit over the choices of nodes.

Put the unrestricted group first, when present, and choose any compact group for the last position. If all are compact, designate one as the first for this argument. At a retained heat decompose the scalar chain by inserting projections onto finite-dimensional **suffix** spaces, proceeding from left to right. At each cut these spaces have dimension at most $L_b^{o(1)}$ and orthonormal bases of the form required in (4). We detail the norm of the errors here because the inputs need not be products across the groups.

Reserve a fixed small fraction of each gap at both adjacent slots and use the remaining positive heat between them. At every compact slot the map $z\mapsto T_s W_z^0(i)T_s$ is approximable to nuclear error $L_b^{-M'}$ by
$$
                  z\mapsto\sum_{a\le q}\ell_a(z)
                                   T_s W_{z_a}^0(i)T_s,
       \quad q\le L_b^{o(1)},\quad \|\ell_a\|\le1,\quad \|z_a\|\le2.
                                                                    \tag{6}
$$
Use (4) of the polar operation calculation at energy $C_{M'}(1+\log L_b)$ and sum its subsequent dyadic differences in nuclear norm. The rank is at most $\exp(C_{M'}(1+\log L_b)^{5/6})$. Lift a unit basis with norm-one coordinates from the quotient by the approximant kernel as in (10) of the multiple-history argument. Composition of the nuclear residual with this lift costs at most $2q$ times its nuclear norm. Thus the vectors in the displayed approximation can be taken to be **actual** images. The same argument works on the finite length sum.

On the suffix at a cut use the expansions (6). Its vector map is approximated by a sum of $L_b^{o(1)}$ product functionals times actual product vectors with bounded costs. The sum of the products of all norms for the errors is $O(L_b^{-M'+o(1)})$. Take the left singular space of the matrix of these actual vectors above singular value $L_b^{-M'}$. The omitted columns have norm at most $L_b^{-M'}$. Retained unit directions use at most polynomial coefficient cost by the inverse singular values. The full error at this cut is still $O(L_b^{-M'+o(1)})$ in the sum of norm products. Indeed on the left of a cut use the other compact expansions in nuclear norm, allowing intervening orthogonal projections, and the first row-column bound on the remaining scalar coordinate. Inserting the projections from left to right leaves the suffix in this estimate unchanged. By the [two-slot slicing identity (7)](YM4_Polar_Operations.md#slicing-two-tensor-products-at-once) the same sum of norm products controls the error on the actual lists with factor $D$, since the matching length can be imposed in each slot before slicing. It also controls the error on simple inputs. The spare heat on the right of each slot remains outside the projection, as needed for (4).

Expanding in these bases now gives for each order a finite tensor sum $\Lambda^{(j)}$ approximating $\Lambda$ to any prescribed inverse-power error on the two classes of inputs just specified. Here $j$ may be any chosen last compact group. The number and summed coefficient cost of the terms are $L_b^{o(1)}$. Both endpoint functionals obey (3). Every middle functional obeys (4), with the graph norm taken on the **forward** column, by the choice of suffix projections. Only the first endpoint needs the option of changing the vacuum order in (3).

### Using the different orderings on one finite-dimensional space

Here is the reason one does not lose $L_b^{-1/2}$ for a single intermediate error. Split each endpoint by (3), discarding the $b^{1/32}$ remainders, and split each middle functional by (4), keeping both pieces. For each compact slot $i$ let $F_i\subset E_i^*$ span all its scalar pieces in all the finite sums for the possible orders. Its dimension is $L_b^{o(1)}$. On this space use the original functional norm $p$ and the norm
$$
          q(f)=\inf_{f=R_i^* v+e}
                              \big(\|v\|+L_b^{10}p(e)\big).
$$
There is a projection $P_i$ preserving both norms up to $L_b^{o(1)}$ with
$$
       q(P_i f)\le L_b^{1/2+o(1)}p(f),\qquad
       p((1-P_i)f)\le L_b^{-1/2+o(1)}q(f).                      \tag{7}
$$
Indeed each norm is equivalent to a Euclidean norm within factors bounded by the dimension, by a unit basis with norm-one dual coordinates. Diagonalise the second Euclidean norm relative to the first, and retain the axes with second-to-first ratio at most $\sqrt{L_b}$. This proves the estimates, including the corresponding bounds on complements.

The finite approximants for any two orders may be interchanged **after applying any product of these projections or complements**, at arbitrarily small inverse-power cost. To see this, their difference on simple unit inputs is at most twice the approximation error. In the finite tensor of the coordinate spans, including the first slot even if unrestricted, expand the difference in unit bases with norm-one duals for $p$. The dual evaluations on a finite span of $E_i^*$ can be approximated by evaluations on the unit ball of $E_i$, by finite-dimensional separation (or weak-star density in the bidual). Thus each scalar coefficient costs at most the simple-input error. Multiplying by the product of the dimensions and the projection bounds costs only $L_b^{o(1)}$. Use the slicing identity to evaluate the resulting sum on the original tensor list. This argument compares two **finite** approximants, so does not require a projective norm extension of the original vacuum form to a completed tensor of duals.

Expand the identity into $P_i$ and $1-P_i$ at all compact slots. If there is an unrestricted slot leave it alone. In each term with exactly one complement, use the order with that compact slot last. With no complement use any order. Every projected middle factor has $q$-norm $L_b^{o(1)}$ by (4), (7). Each endpoint costs $L_b^{-1/2+o(1)}$ in $q$, including the possible last complement. For an unrestricted first slot just use (3). Resolve $q$ into its two parts. The errors of order $L_b^{-10}$ are negligible by slicing. The Hilbert parts act together on the product column with the corresponding active vacuum components removed. Inactive slots are vacuum scalar evaluations, so the projected column has norm at most $\|Z_*1\|$. The total cost of these terms is $L_b^{-1+o(1)}\|Z_*1\|$.

For two or more complements, each complement gains at least $L_b^{-1/2+o(1)}$ in the original norm $p$ relative to the ordinary cost of its slot. This uses (7) on the good piece of a middle factor and the original small norm on its error. The endpoints already supply $L_b^{-1+o(1)}$ together. Thus these terms cost at most $L_b^{-2+o(1)}D$. The number of groups is fixed. Choose the exponents small enough for the stated $\eta$ and the discarded powers large enough. This proves (2).

## From the comparison to the estimate at every length

We give the modifications to the [two-group intermediate heat proof](YM4_Polar_Orders.md#the-interaction-in-the-product-space). Let $m$ be the fixed number of groups, $m\ge2$. Use first a finite Hermitian tensor after scalar subtraction, with $\delta\le1$ and $K\le L^{1-\zeta}$ for a fixed $0<\zeta<1/4$. The all-product drop $\delta_*$ is unchanged when every group moves by its own spatial displacement. The word $A^2 T_d-A T_d A$ has product column of norm at most $K\sqrt{\delta_*}$. Thus (2) with $\eta<\zeta/4$ gives
$$
       |\delta-\delta_*|\le C_\eta
             (L^{-1+\eta}K\sqrt{\delta_*}+L^{-2+\eta}K^2).
$$
In particular $\delta_*\le 2\delta+C_\eta L^{-2+2\eta}K^2$. The same formula applies to every small placement. Decompose into the constant, one-group marginals and components with at least two active groups, by integrating or subtracting the vacuum mean in each tensor factor. The product drops add by orthogonality at both times. Every component has norm at most $2^m K$.

Consider one component with $k\ge2$ active groups, denoted again by $A$. Its product column $a$ is centred in every active factor and has norm squared at most $C L$ by (AM) with the independent axes and the common-translation infrared bound. Let $a_K$ denote its average against $k$ separate polynomial reproducers of degree $n$ on the respective short axial intervals, $n\ge1$. For
$$
               c_*=\frac1{1000m},\qquad D_*=d^{-c_*},
$$
the product estimate is
$$
       \int_{0<E\le D_*} E\,d\mu^*_{a_K}
                 \le C_m\big((n/L)^k+n d^{c_*}\big)\|a\|^2 ,
                        \qquad n=O(L).                          \tag{8}
$$

For clarity, let $G_i,F_i,\Delta_i$ be as in (12) of the two-order calculation with the cutoff in $F_i$ decreased to $D_*$. To estimate the contribution of the $i$th energy bound it by $F_i\otimes\bigotimes_{j\ne i}G_j$. Cut each spectator $\Delta_j$ into the three intervals with endpoints $d^{1/(100m)}$ and $d^{-1/32}$. The joint adjoint norm is the original norm as in (11) there. If all spectators are in their middle intervals, use $G_j\le C n/L$ and $G_j\le (C n/L)\Delta_j$ separately on the two terms of $F_i\le(C n/L)(1+\Delta_i)$. If any spectator is in its bottom interval, use $G_j\le C n d^{1/(100m)}$ on that spectator, the constant norm bounds on the others, and $F_i\le C D_*$. If a top interval occurs with no bottom, the product of the spectator modular operators is at least $d^{-1/32+(k-2)/(100m)}$ there. Use $F_i\le D_* G_i$ and $G_i\le C n (d^{1/16}+L^{-1}\Delta_i)$. The restricted $\Delta_i$ form is bounded by $d^{1/32-(k-2)/(100m)}$ times the full joint form. These bounds imply (8) by summing the fixed number of pieces and energy contributions. The cuts are spectral cuts of the adjoint maps of the individual algebras. No invariance of the measured energy bands under those maps is being asserted.

Set $h=d^{c_*/2}$. Use (2) on the list for $A_u^*(T_h-T_{2h})A_v$ with right padding on the first term, at any pair of independent placements $u,v$. The enlarged group in each coordinate uses at most two axial copies. The product column has norm at most $C K$ by $\delta_*\le C$ and the product (AM) bound. Since $L_{2h}$ is comparable to $L$, the absolute error costs at most $C L^{-3\zeta/4}$. All displaced components have $J(u)\le C(1+\log L)$ by the common-parameter reproduction in the two-order proof, using the real initial bound already established and the analytic vector estimate (8) of the polar operation calculation. In particular the same far-pair frequency estimate applies. For $r=\min_i |u_i-v_i|$ the absolute kernel weights give density at most $C_m n$. Split at $r=h L^{\zeta/3}$ and integrate exactly as in (13) of that proof. If $A_K$ is the averaged operation in the actual representation, this gives
$$
        h^{-1}\langle A_K1,(T_h-T_{2h})A_K1\rangle
           \le C_m\big(n^k/L^{k-1}+ n d^{c_*} L
                             + n L^{-\zeta/4}(1+\log L)\big).
$$
Here the product tail above $D_*$ is exponentially small and is absorbed in the second term.

Take $n=\lceil C' L^\tau\rceil$ for $0<\tau<\zeta/8$. Reproduce through energy $C'' L^\tau$ separately in each coordinate with the multiplier $((T_h-T_{2h})/h)^{1/2}$. The separate analytic bounds hold by taking spatial velocity only in the variable being reproduced. The thermal order estimate on the single-row column permits one unrestricted algebra. The error of reproduction is bounded by $C_m \sqrt{C'' L^\tau} e^{C'' L^\tau}2^{-n}K$. For $C'$ large the original interaction therefore has vanishing energy integral through that cutoff. The finitely many one-group marginals obey (AM) and have initial drops at most $\delta_*$. As in the two-order proof, for $\ell\ge L^{-\tau}$ this bounds $C_\ell$ of the original input by a constant plus $C e^{-c C''}J$ using the dyadic tail of (B).

For $\ell<L^{-\tau}$ the common displacement with all the separate axial velocities gives real Gram vanishing outside length $C d$ and a uniform initial drop bound. Reproduction to energies $\lambda\ge1/\ell$ at degree $\lceil C\lambda\rceil$ therefore bounds the initial weighted mass through $\lambda$ by $C d\lambda(1+e^{-c\lambda}K^2)$. As before this gives a constant bound for $C_\ell$. Choose $C''$ large, take the maximum and absorb the tail. This proves $J\le C_\zeta$ under the chosen normalisation. Undo the scaling by $(\delta+K^2 L^{-2+2\zeta})^{1/2}$ and use $\delta\le C\sqrt{J\gamma}$ to get (1), with $2\zeta\le\epsilon$. The faithful normal product, bounded strong approximation on the vacuum and restoration of the length units give the stated assertion for the full join. For larger $d$ the elementary spectral estimate suffices.

## Vanishing angular gaps and arbitrarily many patches

The spatial clearances in (1) need not have a fixed positive lower bound. Write
$$
      L=1+\log(R/d),\qquad B=\log(e L).
$$
For any fixed $\alpha<1/5$, (1) holds with constants independent of the clearances if the groups have mutual spatial distances at least
$$
                             c R B^{-\alpha} .                   \tag{9}
$$
Here $c>0$ is fixed and the temporal assignments are still in the polar regions of thickness $O(d)$. An equivalent usable margin is a space-time separation allowing the stated independent translations on intervals of this size. We keep the number of groups and angular apertures fixed and require a uniform compact enclosure of the compact representatives. The assertion holds along arbitrary sequences of such groups inside the prescribed layer.

Here are the estimates for the dependence on clearance. Work at $R=1$. Take $g$ a sufficiently small constant times $B^{-\alpha}$, decreasing it by a fixed factor depending on the number of groups throughout the construction. The independent displacement intervals have length comparable to $g$. All real commutation margins between groups remain at least a constant times $g$. The regime of bounded $L$ can use the elementary bound $s/d$ on the comparison ratio, so it suffices to treat large $L$.

* In the product comparison at total length $b=d$ or $b=2d^{c_*/2}$ the logarithms $L_b$ and $L$ are comparable. In the initial continuation the common disc is of size at least $c'g$, by the dimensionless Taylor estimate. On the second rhombus the logarithm of the positive-heat cost is at most $C(g\rho)^{-5}$ outside the strip of width $O(b)$. The first deformation costs at most $\exp(C b^{-6})$ in that strip, since $b/g\to0$ and $g\rho$ there denotes the heat on the first deformation when bounding its exterior powers. Use a tip multiplier with exponent $-C' g^{-5}(1-w^2)^{-8}$ and sufficiently small fixed angle. On the portion of edges with $\rho\le C b/g$, the gain in its negative logarithm is at least $c''g^3/b^8$, more than sufficient. This gives a bound $\exp(C g^{-5})=L^{o(1)}$ on a smaller disc. A constant ratio of intervals in the one-order extrapolation is still available in units of $g$. Its degree is still $O_{M,\eta}(1+\log L)$ because $g^{-5}=o(\log L)$.
* Every retained heat in (6) can be taken at least $c_\eta g$. Use energy $C_{M,\eta}g^{-1}\log L$. The logarithm of the rank is $O((\log L)^{5(1+\alpha)/6})=o(\log L)$ and the nuclear residual is still as small an inverse power as desired. The same estimate applies to the nuclear cost at the end or at a middle slot. In (3) the factor $1+s^{-1}$ costs $L^{o(1)}$ and can be kept in the small rank loss. The powers of $b$ in the endpoint errors still absorb every inverse power of $L$.
* For (5) the occupation grid can have length comparable to $g$. In (1) of the concentration argument its coefficient becomes $C N/(g L_b)$, still at most $\exp(-c_2\sqrt{\log L_b})$ with the same choice of the number $N$ after a fixed increase of the constant in that choice. For the union of two copies the same grid-offset proof holds with the lower bound on the time margin $c g/N$. The hypergeometric bound is unchanged. All available time lengths on the analytic line are $O(g)$, so the harmonic measure in the product proof remains bounded below. The error of the local replacement of a two-slot word is at most $C \sqrt b/g$ and the last spatial reproduction costs $O(g^{-1}(1+\log L))$. Thus (5) and the rest of the product comparison hold with arbitrarily small fixed losses as before. This proves uniformity of (2) in the form needed for (1).
* For the vector analyticity used to reproduce a column on the displacement interval, the real-time velocities stay fixed. The edge heat is at least $c g\rho$. The single-row nuclear bound with the same suppressor gives a bound $\exp(Cg^{-5})K=L^{o(1)}K$ on the smaller separate discs of size comparable to $g$. Chebyshev summation and interior restriction use only fixed ratios.

We spell out how to avoid multiplying the leading $d/s$ term by $1/g$. In the product argument the density bound of each reproducer in physical units is $C n/g$ in place of $C n$. Thus (8) and the two-placement averaging proof use $n/g$ in place of $n$ in their estimates. For the preliminary bound on $J(u)$ by common-parameter reproduction to energies $\lambda$, the analytic inverse heat may now be taken at time $c'g$. The same vector proof works at this heat by shortening the translation arcs by a **fixed** factor so at least half that heat remains at the first operator. Its complex cost remains $\exp(Cg^{-5})K$. Therefore the degree can be taken as $C(1+g\lambda+\log L)$, giving $J(u)\le C(1+g^{-1}\log L)=L^{o(1)}$. In the far-pair frequency argument two placements whose minimum difference is $r$ still have cross time margins $c_\kappa r$ if $r\ge C d$, since their full displacement intervals are sufficiently short in units of $g$. The intermediate-heat split at $hL^{\zeta/3}$ therefore retains a strict power gain. At degree $C' L^\tau$ the terms in that argument are bounded by
$$
       L^{o(1)}\big(L^{k\tau-k+1}+d^{c_*}L^{1+\tau}
                                             +L^{\tau-\zeta/4}\big).
$$
Take $\tau<\zeta/8$ as before. The analytic error through $C'' L^\tau$ is negligible, even using the original heat one. The one-group bounds for the marginals and the product norm estimates use only the individual apertures. For $\ell<L^{-\tau}$ and $\lambda\ge1/\ell$, choose degree $C g\lambda$ rounded up. Here $g\lambda$ dominates $\log L$ and $g^{-5}$. The real kernel square norm is now $O(\lambda)$, and the Taylor error squared costs at most $C d\lambda e^{-c g\lambda}K^2$, which is negligible. Thus the short-length comparison and the final absorption use constants independent of $g$. This proves (9).

There is a useful geometric version with **no bound on the number of patches**. Take any finite family of observations in angular patches within the layer. For each assigned patch choose a coordinate $i$ for which $|x_i|\ge\kappa R$ throughout, with a fixed $\kappa>0$. This is possible on every patch of sufficiently small angular diameter by choosing the largest coordinate at one point. Use a fixed tie rule. Require (9) only between different coordinate classes. Within each class the patches can touch or overlap. Assume the operations have compact representatives in a common enclosure except in one class, in which all the operations may be unrestricted. The algebras with compact representatives in a common enclosure are closed under joins by the reducing restriction argument at the start of [the compact slice proof](YM4_Sharp_Slices.md). Consequently there are at most three groups in (1), irrespective of the number or placement of patches. The assertion passes to arbitrary joins with the same assignments by bounded strong approximation.

For example take the open classes
$$
   \left\{(t,x):\ ||x|-R|+|t|<d,\quad
        |x_i|>\max_{j\ne i}|x_j|+cR B^{-\alpha}\right\}
$$
for $0<\alpha<1/5$. Different classes have spatial distance at least $cRB^{-\alpha}$ by the Lipschitz bound for the difference of two absolute coordinates. Each lies in its corresponding polar region for small $d$. As $d\downarrow0$ the missing angular area fraction is $O_c(B^{-\alpha})$ since it is contained in finitely many bands about great circles. Formula (1) thus applies uniformly on joins covering a fraction tending to one of the sphere. This area statement alone does not identify the missing regions' contribution to a joint operator.

### All the omitted bands together

Let $n_1,\dots,n_m$ be a fixed finite set of unit normals to distinct planes through the origin. Consider the whole join of double cones in
$$
      \big||x|-R\big|+|t|<d,\qquad \min_j |n_j\cdot x|<w,
                            \qquad d\le w\le R/10.
$$
For any Hermitian operation in this join, with no compact-representation or amplitude assumption, one has
$$
     D_A(s,d)\le C\min(1,w/s)D_A(0,d),\qquad d\le s\le R.       \tag{10}
$$
Also for a centred column $a$ and $0<s\le R$,
$$
              \|T_s a\|^2\le
             C\,\frac{1+\log_+(R/s)}{1+\log(R/w)}\|a\|^2.       \tag{11}
$$
The constants can depend on the planes. Taking the normals proportional to $e_i\pm e_j$ includes the entire omitted set in the preceding example, even the crossings.

Choose a unit $e$ whose dot products with all the $n_i$ and with all unit directions $l_{ij}$ of intersections of two planes are nonzero. Such choices avoid only finitely many great circles. We claim that the spatial sets before and after displacement by $u e$ have distance at least $c|u|$ when $C_1 w\le |u|\le c_1R$, with fixed constants. Suppose $|x+ue-y|\le c|u|$ for points in bands $i,j$, respectively. For $i=j$ we would have $|e\cdot n_i|\le c+2/C_1$. For different bands we have $|x\cdot n_j|\le w+(1+c)|u|$ and $|x\cdot n_i|\le w$. Thus $x$ lies within $C_2|u|$ of the line $\mathbb R l_{ij}$ by the fixed angles. For small enough $c_1$, $|x\cdot e|\ge c_2 R$ by the choice of $e$. But
$$
       |2u x\cdot e+u^2|=\big||x+ue|^2-|x|^2\big|
                                      \le C R(d+c |u|)
$$
is then impossible for small $c,c_1$ and large $C_1$. This proves the separation.

Enlarge $C_1$ to allow the time coordinates and the two real smearings defining $m_d$. Apply the difference-kernel proof of (AM) with averaging length $c_1 s$. The exceptional interval now has length $O(w)$, proving (10) with the **original** drop on the right. The band argument (2)–(4) of [the concentration proof](YM4_Polar_Concentration.md#energy-bands-for-a-subset-of-the-grid) starting at $w$ applies since for smearing widths $t\ge w$ the exceptional interval has length $O(t)$. This gives (11). For $w/R$ bounded below both assertions follow directly by enlarging the constants. These estimates concern arbitrary operations on the union of bands. They do not split an operation coupling the union to the open classes in (9).
