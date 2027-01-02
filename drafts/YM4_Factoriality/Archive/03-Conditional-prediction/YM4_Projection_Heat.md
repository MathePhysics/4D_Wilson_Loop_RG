# Applying the two noise estimates to the difference in (12)

Fix an ergodic Wilson vacuum and a single compatible physical time $t>0$. Write $\theta$ for reflection about $t/2$, $P$ for the physical period at the finite stage, and $\nu^\circ$ for the preparation symmetric under this reflection in [the two-window identity (12)](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#a-reversible-transition-on-the-quotient-data). Use $p\in Z(M_R)$, $c=\omega(p)$. At a finite stage write $f_K(x)$ for a bounded row approximation to the column of $p\Omega$, and put
$$
                      D_K=f_K(X_0)-f_K(X_t).
$$
Use first a fixed bounded restart $f_K(x)=\mathbb E_\nu[F\mid X_0=x]$ with $|F|\le M$ and fixed positive clearance. Linear combinations are allowed. Use the same function in the two positions. The column limit below means first taking the ordered limits on such approximants and then their physical second-norm closure. Thus there is no uniform boundedness assumption on the representatives of $p\Omega$. By (1), (9)–(12) of the cited calculation one may use these raw row approximants in place of the quotient representatives in (12).

Let $Z$ consist of **both** sets of microscopic links in the time windows of half-width $w/2$ at $0,t$, where $h=h_K$ and $w=a_j(1+j)^{65}$, $j=K-o(K)$. Give each link independently the auxiliary group heat noise of time $s$ and write $Z_s$ for the joint outcome. Use the group Laplacian convention of [the microscopic comparison](YM4_Fixed_Probability.md#consequence-for-the-microscopic-wilson-probability). At $s>0$ put
$$
 J_{s,e}=\nabla_{y_e}\log k_s(U_e^{-1}y_e)\big|_{y=Z_s},\qquad
 b_{s,e}(D_K)=\operatorname{Cov}_{\nu^\circ}(D_K,J_{s,e}\mid Z_s).
$$
In particular $s$ parametrises the measurement at the cutoff. The separation $t$ of the Wilson rows stays fixed.

With $s_-=K^{-1/2}(1+\log(2+K))^{-6}$ and the $s_+$ of that comparison fixed independently of the cutoff at each outer stage,
$$
 \boxed{\displaystyle
  c-\langle p\Omega,e^{-tH}p\Omega\rangle
     =\lim \int_{s_-}^{s_+}
            \sum_{e\in Z}\mathbb E_{\nu^\circ}
                      |b_{s,e}(D_K)|^2\,ds .}                      \tag{1}
$$
The limit includes the closure specified above. In (1) one can omit all summands at spatial distance at most $r_K$ from the prescribed sphere, for any $r_K\to0$. The conditioning in the remaining summands still uses both entire windows. There is no change of opening or supply of supplementary side data in (1).

## The two endpoints

At each cutoff and for every bounded $D$ measurable in $Z$, both the ordinary and $D$-weighted densities solve the group heat equation. The derivative of their ratio is $b_{s,e}(D)$ and integration by parts gives
$$
       2\int_u^v\sum_{e\in Z}\mathbb E|b_{s,e}(D)|^2 ds
         =\|\mathbb E[D\mid Z_u]\|_2^2-\|\mathbb E[D\mid Z_v]\|_2^2 . \tag{2}
$$
In particular this linear map into the space of all square-integrable derivatives has norm at most $1/\sqrt2$ for any interval and any subset of links. The endpoint $u=0$ follows by continuity, first for continuous functions, then by contraction and density.

The small-noise estimator (8) of the microscopic comparison can be used on each window separately. On the first, bounded comparison with $\nu$ at fixed outer parameters permits $\nu^\circ$ in the expectation. Use reflection for the second window. Their difference is a joint estimator and yields
$$
       \|D_K-\mathbb E[D_K\mid Z_{s_-}]\|_2^2
                              \le C M^2 h(1+K)^{61}.             \tag{3}
$$

For the large-noise end, choose the lattice displacement $v$ nearest $4h^{1/12}$. For large $K$ the two rows at $v,t-v$ are strictly between the windows. Use
$$
                     D'_K=f_K(X_v)-f_K(X_{t-v}).
$$
The [uniform time displacement estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law) gives $\|D_K-D'_K\|_2^2\le C M^2 v$ by bounded comparison and reflection. Both differences have mean zero. The displaced function can depend on all spatial links of both rows.

By (7) of the microscopic comparison the noisy experiment at $s_+$ is obtained from independent retention of the individual links of both windows with probability $p_0$, followed by a randomisation. More precisely use the same heat density decomposition as in its proof. Order the candidates in the two windows together. At every candidate choose the inner radius $\ell$ a fixed multiple of $h$ and the outer radius $h^{1/12}/8$. Both displaced rows, and the selector arguments, lie outside that larger cube for late cutoffs at the fixed outer stages. The previously retained links are an admissible sublist in [the fixed probability estimate (1)](YM4_Fixed_Probability.md), since the packing count for even the whole four-dimensional lattice suffices. Conditional on a retention at the current position the preceding pattern has unchanged law. As in the proof of (7) there, the bounded positive tilt on the exterior costs only a fixed factor. The sum of the squared prediction gains for $D'_K$ is bounded by
$$
                   C M^2 h^{-4}(h/h^{1/12})^7=C M^2 h^{29/12}.
$$
Use orthogonality and project down to the noisy measurements. Restoring the displacement just once gives
$$
                   \|\mathbb E[D_K\mid Z_{s_+}]\|_2^2
                         \le C M^2(h^{1/12}+h^{29/12}).           \tag{4}
$$
This step requires the estimate on a list spanning both windows. Two separate estimates on their marginals would not suffice.

Equations (2)–(4) give (1) up to the error of replacing the physical column. The two time placements have the same norm by reflection. The map in (2) is uniformly bounded on their difference, so the approximation passes through the integrated derivative norm with no factor counting coordinates or inverse powers of $s_-$. Apply (12) in the indicated order of limits.

## Spatial localisation of the sum

There is a useful distinction between removing terms of the sum and removing observations from the conditioning. We prove the former for the whole spherical surface and both windows, with all other arguments left unchanged.

First we need stability for the integrated squared derivatives under a change of the law on $Z$. Write $P$ temporarily for any such law, $D$ a bounded function of $Z$, $|D|\le M_0$, and $m_P(s)=\mathbb E_P[D\mid Z_s]$. For any selection $I$ of coordinates and noise times write
$$
           B_P(D,I)=\int\mathbb E_P
                       \sum_{e:(e,s)\in I}|\partial_e m_P(s)|^2\,ds .
$$
Finite measures are allowed, with the unnormalised integral in this definition. For two probability laws $P,Q$ we have
$$
       |B_P(D,I)-B_Q(D,I)|\le C M_0^2\sqrt{\|P-Q\|_{\rm TV}} .     \tag{5}
$$
There is no dimension factor or lower bound on the heat times. In fact put $C_0=P\wedge Q$, $r=dC_0/dP$ and $\delta=1-C_0(1)$. Suppose $\delta<1/2$, since otherwise the total bound from (2) suffices. With $r_s=\mathbb E_P[r\mid Z_s]$, differentiation of $r_s m_{C_0}=\mathbb E_P[r D\mid Z_s]$ gives
$$
   r_s\nabla m_{C_0}-\nabla m_P
       =\nabla\mathbb E_P[(r-1)D\mid Z_s]-m_{C_0}\nabla r_s .
$$
The right side has norm at most $\sqrt{2}M_0\sqrt\delta$ integrated in $ds\,dP_s$ by (2), applied to $(r-1)D$ and $r-1$. Since $r_s^2\le r_s$, this gives $B_P(D,I)\le B_{C_0}(D,I)+C M_0^2\sqrt\delta$. Use the same estimate on the complement of $I$ in all coordinates and $0<s<\infty$. The totals differ by at most $C M_0^2\delta$ since they are half the respective variances times the masses, by (2). This proves the opposite inequality. Repeat with $Q$ to get (5).

Let $I_K$ select links in either window whose spatial midpoints lie within $r_K$ of the sphere and use any noise interval, in particular $[s_-,s_+]$. By the [selector translation argument](../07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space) the law on the two windows changes by vanishing variation in the ordered limits under each fixed compatible spatial shift. Indeed the claim for the entire arrays follows from the first-norm comparison of the selector weights against the common periodic law. This applies even to the spatial period outside any compact box. The two translated representatives of a physical column are the representatives of its spatial translates, by the same comparison on the bounded packet predictors, followed by contraction. Apply (5) first at fixed approximation. By the norm bound in (2) we may then pass to the physical vector in each of the finitely many terms below without any supremum bound on that vector.

Choose $n$ distinct compatible translations $x_l$ on one short spatial line so that $\|(U(0,x_l)-1)p\Omega\|<\varepsilon$ for each $l$, by strong continuity. In the ordered upper limit the square roots of $B(D_K,I_K)$ and $B(D_K,I_K+x_l)$ differ by at most $\sqrt{2}\varepsilon$: first translate the whole experiment, then use (5) and (2) on the difference of the two translated columns. For all sufficiently small $r_K$ each spatial position lies in at most two of the translated layers. Indeed three spheres of identical radius centred at distinct collinear points have empty triple intersection. The same holds in closed sufficiently thin layers by compactness for this finite list. All fit the spatial chart at large period. Thus
$$
     \limsup B(D_K,I_K)\le
                   \frac{C}{n}\|p\Omega\|^2+C\varepsilon^2 .      \tag{6}
$$
First increase $n$ and then decrease $\varepsilon$. This proves the omission assertion of (1) even over all heat times. This proof uses no uniform modulus of spatial continuity of the approximants.

The result controls a sum of terms with a specified **link index**. In each term the conditional expectation still uses every noisy link, including those at the sphere. Neither the stopping of the integral at a fixed upper time nor (6) allows one to replace such a conditional expectation by a function of the data on its own side. The argument through (6) works for every physical column, with its own squared norm in place of $c$ in (1).

## A version with independent retention and no added group noise

There is a more direct consequence of the fixed-probability estimate for (12). Let $\mathcal E$ be the set of links of $Z$, with a single orientation, and write $P_A$ for prediction on the raw links of $A\subset\mathcal E$ under $\nu^\circ$. For a given $e$ take $A$ to retain each *other* link independently with probability $u$ and write $\mathbb E_u$ for this choice. Define
$$
              a_e(u;D)=\mathbb E_u
                 \|(P_{A\cup\{e\}}-P_A)D\|_2^2 .
$$
There are constants $0<u_0<u_1<1$ independent of the cutoff such that
$$
 \boxed{\displaystyle
       c-\langle p\Omega,e^{-tH}p\Omega\rangle
             =\frac12 \lim\int_{u_0}^{u_1}
                                  \sum_{e\in\mathcal E}a_e(u;D_K)\,du .}    \tag{7}
$$
One can take $u_0$ the small fixed probability in [the four-dimensional estimate](YM4_Fixed_Probability.md) and any $u_1$ with $18(1-u_1)<1$, decreasing $u_0$ if needed. The same spatial omission as in (6) is allowed. In addition one can restrict the sum to the following events of the sampling pattern.

1. In the graph of unobserved links *including* $e$, join two links when they occur on one plaquette. The component of $e$ must meet one of the two spatial rows and leave its window.
2. In the graph of observed links on lattice vertices, either the endpoints of $e$ are in the same component, or both their components contain cycles.

The first restriction is in the limiting identity. The second holds exactly for invariant representatives at each cutoff.

### Endpoints and connected components

Writing $A_u$ for independent retention on the whole list, differentiate the finite polynomial
$$
                         B(u)=\mathbb E_u\|P_{A_u}D_K\|_2^2 .
$$
Vary the probability at each edge separately. Orthogonality of the two nested predictions gives $B'(u)=\sum_e a_e(u;D_K)$. Equivalently use one independent continuous uniform rank per link, and disclose in increasing order of rank. Given the rank $u$ of $e$ the distribution of the preceding set is exactly the one used in $a_e$. All the integrated sums are orthogonal sums for that ordering averaged over the ranks.

At $u_0$ the proof of (4) gives $B(u_0)=o(1)M^2$ for the **retained original links** before any extra randomisation. It uses the displaced rows and a sum over the two lists together. For the other endpoint compare $D_K$ with $D'_K$. A connected component of the unobserved links lying within the windows has a conditional law independent of the other components at fixed observed links. In fact no plaquette contains links in two distinct such components, and every selector lies outside the two windows at these stages. All links outside the windows count as unobserved. Thus an addition in a component internal to a window has zero gain for $D'_K$. Likewise an addition in a component disjoint from both spatial rows has zero gain for $D_K$, including when that component is exterior: the selector weights only involve exterior components, which may for this purpose be joined as one. More precisely join **all** unobserved links outside the windows to a common extra vertex before taking components. This convention includes connections through the exterior part of the torus. All assertions about reaching the exterior refer to the original plaquette adjacency up to the first exit.

Consequently, for the original $D_K$, the sum integrated over *any* portion of the ordering with the addition in a component internal to a window costs at most $\|D_K-D'_K\|_2^2$. To verify it for each ordering, the increments on this portion are those of $D_K-D'_K$, and their squared norms sum to at most its variance. This is one use of the displacement estimate for the whole sum, with no price per link. The links of a component reaching an end row and the exterior must contain a path from the row to the complement of its window. A link is in at most six plaquettes and has at most eighteen neighbours. At probability $u_1$ the chance of any such path is at most
$$
           C_P h^{-3}\sum_{m\ge c w/h}[18(1-u_1)]^m .
$$
Indeed take a simple path from a row up to its first exit. All earlier edges have to be unobserved. The sum tends to zero faster than any power of $h$. If there is no path at $u_1$ there is none later in this order, since the unobserved set only decreases. Charge the exceptional orderings by $\|D_K\|_2^2$ times their probability, using the uniform bound on the entire sum at any fixed ordering. This proves (7) and the first restriction.

For the second restriction, if one endpoint belongs to a tree component disjoint from the other endpoint's component, an arbitrary site rotation there extends along the tree to leave all its observed links fixed. No other observed link is changed. At fixed observed data this is a fixed gauge change on the integration variables. It preserves the conditional Wilson law, the selectors and the row functions, while multiplying the new link freely on that end. Thus the new link is Haar even conditional on the target in addition to the observations. Its prediction gain is zero. The order argument and both endpoint identities pass to the closure by the contraction of the orthogonal increment array.

### Translation of the orthogonal sum

For the analogue of (5) take the same common submeasure and a fixed ordering, with $P_k$ now its successive conditional expectations under $P$, $r_k=P_k r$, and $m_k$ the corresponding conditional expectations of $D$ under $C_0$. At zeros of the density use bounded versions. The finite identity
$$
              r_k\Delta m_k-\Delta P_kD
                   =\Delta P_k[(r-1)D]-m_{k-1}\Delta r_k
$$
gives squared norm at most $4 M_0^2\delta$ for the array of differences under $P$. This uses orthogonality separately on the two right-hand terms and boundedness of $m_{k-1}$. As $r_k^2\le r_k$, one obtains the same one-sided inequality for any subset of positions, and the complementary subset gives the reverse using the total variance. This is uniform in the order. Average over the ranks, which have translation-invariant product law, and apply the argument for (6). Hence no shrinking neighbourhood of the sphere contributes to the sum in (7), even when the index conditions on the patterns are imposed.

In (7) the conditional predictions may still be joint functions of a macroscopic set extending on both sides. The formula for the difference is obtained before any attempt to identify a raw prediction with a physical multiplier. Neither endpoint uses such an identification.

## One smoothed column and an infinitesimal physical time step

There is a version of (1) and (7) where the clearance from the sphere of all remaining indices is much larger than the physical time step. It is useful for stating precisely which cancellation is supplied by the two memberships in the centre.

For fixed compatible $t$ use either of two linear maps $A_{K,t}$ on row representatives, taking the difference of the two readings first. The first map is the array in (1), with $s$ restricted to $[s_-,s_+]$. The second uses the successive orthogonal differences in the random ordering of (7) divided by $\sqrt2$, restricted to ranks in $[u_0,u_1]$. Its second norm averages over the ranks. In both cases by the endpoint estimates, for physical columns $x,y$,
$$
          \lim\langle A_{K,t}x,A_{K,t}y\rangle
                         =\langle x,(1-e^{-tH})y\rangle .          \tag{8}
$$
This follows by polarisation, first on fixed bounded row approximants and then by closure. For the random ordering one may keep the restrictions on the components in (7). The restrictions are translation covariant. We use upper limits for partial norms; no limiting density of the individual contributions is needed.

Let $P_r$ restrict either array to indices within spatial distance $r$ of the sphere, and let $0<r<L/10$, $0<L\le R/10$. With $P_{\rm sp}$ denoting physical spatial momentum, the following estimate holds:
$$
   \limsup\|P_r A_{K,t}y\|
       \le C\sqrt{r/L}\left(\|(1-e^{-tH})^{1/2}y\|
          +L\|(1-e^{-tH})^{1/2}|P_{\rm sp}|y\|\right).            \tag{9}
$$
Take $y$ in the momentum domain. To prove (9) cover the sphere by six pieces where an oriented coordinate of its unit normal is at least $1/\sqrt3$. On each piece take fractions of the thickness-$r$ neighbourhood whose nearest point has this property. For the corresponding coordinate use $n$ compatible shifts $s_k$ in increasing order between zero and $L$, with adjacent separations comparable to $L/n$. At a fixed spatial point at most $C(1+nr/L)$ shifted sets meet, by the lower bound on the radial velocity on this part of the sphere. Translation of that set and of the column together preserves its restricted squared norm up to a vanishing error by (5) or its ordering version. This statement first uses finitely many shifts of bounded approximants, then the uniform contraction and closure. In one common array space set $Y_k=A_{K,t}U(0,s_k)y$. Using $Y_k=Y_0+\sum_{l=1}^k(Y_l-Y_{l-1})$ and the overlap count gives
$$
  \Big(\sum_k\|1_{\text{shifted set }k}Y_k\|^2\Big)^{1/2}
      \le C\sqrt{1+nr/L}
                     \Big(\|Y_0\|+\sum_l\|Y_l-Y_{l-1}\|\Big).
$$
By (8) and the spatial spectral theorem the sum on the right in the limit is at most $L\|(1-e^{-tH})^{1/2}|P_{\rm sp}|y\|$. Divide by $\sqrt n$, take $n$ to infinity and sum the fixed pieces. The estimate is prior to the limit $t\downarrow0$.

Put $z=(p-c)\Omega$, $d_t=\langle z,(1-e^{-tH})z\rangle$, and $y=e^{-aH}z$ with one fixed $a>0$. The spectrum condition gives
$$
       \limsup\|P_r A_{K,t}y\|\le C_{a,R}\sqrt{rt}\|z\|
$$
by (9) with fixed $L$, since $|P_{\rm sp}|\le H$. The absolute sum of the mixed terms on this region, divided by $t$, is at most $C_{a,R}\|z\|\sqrt{d_t r/t}$ in upper limit by Cauchy–Schwarz. Take, for instance,
$$
         r(t)=\min\{\sqrt{Rt},\,t/\sqrt{d_t}\}
$$
with the second entry infinite if $d_t=0$. Then $r(t)/t\to\infty$, $r(t)\to0$, and $d_t r(t)/t\to0$ by strong continuity. It follows from (8) that
$$
 \boxed{\displaystyle
 \lim_{t\downarrow0}\lim\frac1t\operatorname{Re}
       \langle (1-P_{r(t)})A_{K,t}z,\,
                    (1-P_{r(t)})A_{K,t}e^{-aH}z\rangle
                           =\|H^{1/2}e^{-aH/2}z\|^2 .}            \tag{10}
$$
If the restricted expressions do not converge at fixed $t$, the formula means equality for the iterated upper and lower limits separately. The scalar on the right is strictly positive for every nonzero $z$, by uniqueness of the vacuum. This argument does not take a derivative of $p\Omega$.

For comparison, take $y=X\Omega$ for a bounded self-adjoint observable smooth under space and time translations with strict interior clearance or in the commutant of a strictly larger cone. Norm smoothness of all orders suffices for (9) with the same $O_y(\sqrt{rt})$ bound. In both cases the left side of (10) with this replacement is zero. In fact (8) and the small-region estimate give $\operatorname{Re}\langle z,H X\Omega\rangle$. For small real $u$, $\langle z,e^{iuH}X\Omega\rangle$ is real by commutation, so this real part vanishes by differentiation. This uses $p\in M_R'$ for the first family and $p\in M_R$ for the second. The assertion extends to self-adjoint products in the join with common clearance and smooth translations. The first calculation gives a positive value for the heat-smoothed central column if it is nonzero. The second gives zero on the indicated local columns. A selected link outside the layer in (10) still has a coefficient formed using joint observations. Its location does not establish the second calculation for the heat-smoothed central column.

## Conditioning first on the two rows of reflection

There is an exact simplification by the Markov property. Let $\Gamma=(X_{t/2},X_{t/2+P/2})$ and $\mathcal E_0$ be just the links in the window at zero. Put $F_0=f_K(X_0)$, $F_t=f_K(X_t)$. Conditional on $\Gamma$ the two halves have independent reflected laws. In particular
$$
   \tfrac12\mathbb E|F_0-F_t|^2
        =\mathbb E\operatorname{Var}(F_0\mid\Gamma) .              \tag{11}
$$
The joint law here is $\nu^\circ$. The second reflecting row is retained on the finite torus. No Markov property for quotient data is required.

For subsets $A_0\subset\mathcal E_0$, $A_t\subset\theta\mathcal E_0$, write $P_{\Gamma,A}$ for conditioning on the two rows and the raw links in $A$. Then
$$
    P_{\Gamma,A_0,A_t}(F_0-F_t)
                       =P_{\Gamma,A_0}F_0-P_{\Gamma,A_t}F_t .     \tag{12}
$$
This follows by conditional independence and holds even for different subsets on the two sides. Thus a new link in the first window can be treated entirely within its own half, with those two rows held.

For the independent retention experiment there is the **one-window** identity
$$
 c-\langle p\Omega,e^{-tH}p\Omega\rangle
   =\lim\int_{u_0}^{u_1}\sum_{e\in\mathcal E_0}
         \mathbb E_u\|(P_{\Gamma,A\cup\{e\}}-P_{\Gamma,A})F_0\|_2^2\,du . \tag{13}
$$
For each $e$, $A$ is the independent subset of the other links in the window at zero. There is no factor $1/2$ in (13). Indeed differentiation as in (7) integrates from the prediction on $\Gamma$ to the exact value of $F_0$. At the low endpoint apply the fixed-probability bound to $F'_0=f_K(X_v)$, $v$ nearest $4 h^{1/12}$. The displaced row, **both** rows of $\Gamma$ and the selector arguments are outside radius $h^{1/12}/8$ at every candidate. The same product approximation conditional on the earlier observations still bounds the gain with $\Gamma$ included. To see this first use the unselected inner and exterior conditional product. Its exterior marginal agrees with the original one. Multiply both by the selector, normalise and disintegrate over $\Gamma$. The reference keeps its interior independent of the remaining exterior conditional on these data, and the squared Hellinger cost on restoring the interior marginal is at most a fixed multiple by contraction and the triangle inequality. Thus the squared gain over $\Gamma$ at $u_0$ is at most $C M^2(h^{29/12}+h^{1/12})$ after restoring $F_0$. The high endpoint proof uses the same path count as (7), now in the first window only. Any component internal to that window misses $\Gamma$ and $X_v$. Apply the orthogonal sum argument to $F_0-F'_0$ to bound its contribution. The other end of (11) need never be measured.

Both restrictions on the random pattern in (7) hold here, with the spatial row at zero alone and the observed gauge changes fixed on $\Gamma$. The spatial estimate (6) also holds by the same proof with $\Gamma$ included in the initial data of the martingale. The total of the orthogonal sum now equals (11), which is translation covariant in the ordered limit. For the change-of-measure argument with nontrivial initial data the total is the infimum of $\int|F_0-g(\Gamma)|^2$ over $|g|\le M$. This is stable to order $C M^2\delta$ on passing to the common submeasure. In particular the analogue of (10) holds using (13), including its result for the two classes of strictly localised smooth columns.

## Which unobserved component matters after the time cut

In (13) one can strengthen the spatial row and exit condition. In the half period from $t/2-P/2$ to $t/2$, fix the two rows $\Gamma$ and the retained links $A$ of the window at zero. Join unobserved links incident to the same plaquette. The unobserved regions beyond the two ends of the window are separate until joined by an unobserved path **through the window**. For clarity one can contract each such region separately to one vertex. The selector in this half is wholly in the distant region towards $t/2-P/2$ at the sufficiently late outer stages. Any dependence inside that selector is accounted for by the contraction there. No term crosses the two reflecting rows.

For a new link $e$ let $C_A(e)$ be its component in this graph before adding it to $A$. Then in (13) we can retain only terms for which
$$
                 C_A(e)\text{ reaches both ends of the window}.   \tag{14}
$$
There is at most one such component with the two exterior regions contracted. The error in the **entire sum** is $O(M^2 v)$ at the bounded approximation stage for any lattice time $w<v<t/4$ tending to zero. One can take $v$ just above $w$. This estimate of the error holds for any ordering independent of the Wilson variables.

Indeed set $F_\pm=f_K(X_{\pm v})$. We have
$$
                      \|F_0-F_\pm\|_2^2\le C M^2 v .
$$
Use the same time displacement bound as in (3), with time reflection of the unselected law for the negative time, followed by bounded comparison. At fixed $\Gamma,A$ the unfixed components integrate independently. This follows directly from product Haar measure and the plaquette factors with the observed coordinates held. In particular for the increment $\Delta_e=P_{\Gamma,A\cup\{e\}}-P_{\Gamma,A}$ one has $\Delta_e F_+=0$ if $C_A(e)$ does not reach the upper end and $\Delta_e F_-=0$ if it does not reach the lower. Partition the other positions in a fixed order according to one of the missed ends. At each such position $\Delta_e F_0=\Delta_e(F_0-F_\pm)$ with the corresponding choice. Orthogonal summation over each class gives at most $\|F_0-F_+\|_2^2+\|F_0-F_-\|_2^2$. This proves (14), also for subintervals of ranks and after averaging. At the column level take bounded approximations before the ordered limits as in (1).

There is a more explicit expression for the summands. The exact mixed sum over the entire ordering for $F_-,F_+$ differs from the sum for $F_0,F_0$ by $O(M^2\sqrt v)$ by Cauchy–Schwarz on the two arrays of increments. At a position with conditioning $\mathcal A=(\Gamma,U|_A)$ write
$$
   m_\pm(g)=\mathbb E[F_\pm\mid\mathcal A,U_e=g],\qquad
   \lambda_e=\mathcal L(U_e\mid\mathcal A).
$$
Its mixed contribution is
$$
              \mathbb E\operatorname{Cov}_{\lambda_e}(m_-,m_+) ,
                                                                    \tag{15}
$$
with conjugation in the first slot. The conditional integral for each mean can be performed on the single component $C_A(e)$ with its boundary links fixed. All external factors cancel in the normalisation, as $F_\pm$ depend only on rows of this component for (14). If (14) fails the mixed contribution vanishes exactly.

If $e$ is the last link of the ordering whose observation breaks the connection, then the conditional covariance of $F_-,F_+$ *after* observing it is zero, and the covariance immediately before is exactly the conditional version of (15), by total covariance. At other positions with (14) there can be many alternative paths. Markov independence alone does not reduce the sum to this last link. In particular (14) is a restriction on the location of nonzero terms, not an assumption that observation disconnects the component at every such position.

## How small the sum would have to be

Let $A=A^*\in M_R$, $z=(A-\omega(A))\Omega$ and $V=\|z\|^2$. Write
$$
             D(t)=\langle z,(1-e^{-tH})z\rangle .
$$
For a projection $V=c(1-c)$, and $D(t)$ is the left side of (12) of the original two-row calculation. There are useful explicit bounds
$$
 \begin{split}
 D(t)&\ge \frac{1-e^{-1}}{1+4/\pi}
                      \min(t/R,1)\,V,\\
 \lim_{t\downarrow0}\frac{D(t)}t&\ge\frac{\pi}{2R}V,\\
 0\le V-D(t)&\le \left(\frac{40}{\pi}\frac{R^2}{t^2}
                                      +e^{-t/R}\right)V .          \tag{16}
 \end{split}
$$
The middle limit may be infinite. Only local membership and self-adjointness are used. Constants are in units in which the spectral cone has speed one.

For the energy estimate first take a centred Hermitian column $v$ in a cone of radius $b$ with $y=H^{1/2}v$ defined. Its joint energy and momentum measure is denoted by $\mu_v$. The real function $F(x)=\operatorname{Re}\langle y,U(0,x)y\rangle$ vanishes for $|x|>2b$. Indeed the imaginary part of the corresponding pairing of $v$ with its space-time translate vanishes for an interval of time about zero there by locality. Its derivative at zero is $F(x)$; differentiation of the spectral integral is legitimate since $\int E\,d\mu_v<\infty$.

For a unit vector $n$ and $d>2b$, the vectors $U(0,jdn)y$ are mutually orthogonal for the real inner product. Therefore
$$
                \int_{\mathbb R} F(un)\,du\le d\|y\|^2 .
$$
To see this put $Y_N=\sum_{j=1}^N U(0,jdn)y$. Integrate the real pairing of $Y_N$ with $U(0,un)Y_N$ over $0\le u\le d$ and divide by $N$. The upper bound follows from $\|Y_N\|^2=N\|y\|^2$, and in the limit the translates of the interval tile the line with the triangular factors tending to one on the compact support. Let $d$ decrease to $2b$.

Average over directions in three dimensions, inserting $e^{-\epsilon |u|}$ before letting $\epsilon$ decrease to zero. The spatial support justifies this limit. The angular average of the phase is $\sin(|k|u)/(|k|u)$, so its damped integral on the line is $2\arctan(|k|/\epsilon)/|k|$, with value $2/\epsilon$ at zero. Monotone convergence on the spectral side and $E\ge|k|$ give
$$
             \pi\|v\|^2 \le\pi\int\frac{E}{|k|}\,d\mu_v(E,k)
                  \le 2b\|H^{1/2}v\|^2 .                          \tag{17}
$$
The vacuum atom is absent. For $z$ of finite energy apply this with $b=R$; otherwise use monotone convergence of $(1-e^{-tE})/t$ for the second line of (16).

For a general $z$ use $v=m(RH)z$ with $m(x)=\sin(x)/x$, $m(0)=1$. It is the column of the real time average over $[-R,R]$ in the cone of radius $2R$, and has finite energy because $x m(x)^2\le1$. One may integrate on slightly shorter intervals and take the strong limit. Hence
$$
 V\le\int \left(1-m(x)^2+(4/\pi)x m(x)^2\right)d\mu_z ,
                           \qquad x=RE .
$$
Both $1-m(x)^2$ and $x m(x)^2$ are bounded by $\min(1,x)$ for $x\ge0$, the former by the Taylor bound on $[0,1]$. Since $1-e^{-tE}\ge(1-e^{-1})\min(1,t/R)\min(1,RE)$ this proves the first line of (16).

For the last bound take the time average over $[-R/2,R/2]$ with multiplier $m(RE/2)$. The real spatial correlation for its energy column has support radius $3R$ and maximum at most $2V/R$, since $E m(RE/2)^2\le 2/R$. By Fourier inversion the spatially symmetrised momentum marginal of $E m(RE/2)^2d\mu_z$ has density at most $(2\pi)^{-3}\operatorname{vol}(B_{3R})\,2V/R=9R^2 V/\pi^2$. For $RE\le1$ the multiplier is at least $23/24$ by $1-(RE/2)^2/6$. Integrate $e^{-t|k|}/|k|$ against that marginal with factor $(24/23)^2$ to bound the low-energy part of $\langle z,e^{-tH}z\rangle$. The Lebesgue integral equals $4\pi/t^2$ and $36(24/23)^2<40$. Above $1/R$ use $e^{-t/R}$.

For the nonnegative sum in (13) a bound strictly below any applicable lower bound in (16) for $V>0$ forces $V=0$. In particular it is enough to obtain $\frac14\min(t/R,1)V+o(1)$ for one fixed compatible $t$, with the error tending to zero in the ordered limits. Alternatively any coefficient strictly less than $\pi/2$ multiplying $tV/R$ along a sequence $t\downarrow0$ suffices after those limits. No termwise cancellation is necessary. Increasing the physical time separation makes the required sum increase towards $V$. The same lower bounds apply to noncentral Hermitian columns; a small upper bound of this kind must distinguish the two memberships.
