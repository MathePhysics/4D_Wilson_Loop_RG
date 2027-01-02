# Intersecting Euclidean cells and the spherical energy bound

We use [the reverse integration on a comparison cube](../../Working/YM4_Local_RG.md), the selected stationary law and [the increment vector](YM4_Increment_Matrix.md). All observations of link data mean completed spaces of bounded families on the sequence. In particular joint observations allow functions whose dimensions increase without bound. The estimates in this note concern actual probability observations and finite-energy columns. We indicate where each hypothesis enters.

## Arbitrary intersections of spatial walls and time faces

Let $W$ be any finite collection of compact pieces of coordinate hyperplanes in four Euclidean dimensions. Include their intersections and allow time faces as well as spatial walls. Let $\mathcal B_\epsilon(W)$ read all links within distance $\epsilon$ of the pieces. Keep the fixed time interval $[0,b]$ of the increment vector, $h=b/n$, and write
$$
                    Z=(V_{(k+1)h}v-V_{kh}v)_{k<n}.
$$
For every finite-energy row function $v$ spatially continuous in form norm, including all $jF$ with $F$ a finite-energy Wilson column,
$$
 \lim_{\epsilon\downarrow0}\limsup_{h\downarrow0}
        \sum_{k<n}\|\mathbb E[Z_k\mid\mathcal B_\epsilon(W)]\|_2^2=0 .
                                                                  \tag{1}
$$
The order here is fixed geometry and temporal mesh, then the ordered Wilson limits, then $h\downarrow0$, and finally $\epsilon\downarrow0$. In particular the exact walls on the microscopic meshes, rounded as necessary, are allowed with **no** parts removed around their intersections.

Two properties of $Z$ will be useful. Its squared norm is uniformly integrable by [the temporal calculation](YM4_Increment_Matrix.md#the-temporal-calculation), and
$$
              \|\mathbb E ZZ^*\|_{\rm op}\le 4h\,e(v).             \tag{2}
$$
Indeed the stationary covariance is a mixture of $e^{-|t|E}$. For a fixed $E$ write $q=e^{-hE}$. The increment matrix has diagonal $2(1-q)$ and off-diagonals $-(1-q)^2 q^{l-1}$ at distance $l\ge1$. Its absolute row sums are at most $4(1-q)$. Integrate this estimate. These are statements in the limiting selected probability and use no microscopic derivative.

Let $p$ be the prediction of $Z$ from the indicated observations, clipped in the vector norm to $M$. The error in replacing the prediction by this clip in second norm tends to zero uniformly in $h,\epsilon$ as $M\to\infty$, by uniform integrability and conditional Jensen. Bounded observations approximating the clipped vector may be used with the same bound.

Choose any fixed $N$ small four-dimensional translations $u_i$ on the dense mesh, using a common subdivision of $b$ in time, so that in **each** coordinate the displaced levels in different copies of $W$ are disjoint. The translations can be arbitrarily small. Denote their actions by $L_i$ and let $\pi_i$ cyclically permute the $n$ time indices to undo the time displacement. One may round that displacement to an integral multiple of $h$ before translating. Write $p_i=\pi_i L_i p$. Uniformly for large $n$ we have
$$
                     \|\pi_i L_i Z-Z\|_2\le\eta                  \tag{3}
$$
by taking the shifts small enough. The spatial cost squared is at most $2b\,e((U_u-1)v)$. For the time cost all but the wrapped indices coincide, and at most $|\Delta t|/h+1$ terms have squared norm cost at most $8h\,e(v)$ each. Knowledge of one shared translation period for the field is unnecessary.

Let $\nu$ denote the selected law on the compact observations of the translated copies. The [sixteen-copy bound](../../Working/YM4_Sharp_Row.md#control-of-close-pairs) gives, for every nonnegative bounded function $D$ of those data,
$$
                  \mathbb E_\nu D\le C(\mathbb E_\rho D^{16})^{1/16},       \tag{4}
$$
where $\rho$ is the ordinary Wilson probability on one fixed compatible comparison cube. Use Hölder on the sixteen reflected copies. The cube and constant can be chosen for a fixed compact box containing *all* the small translations. This bound is on the original microscopic observations in the ordered limits. It includes functions changing with the cutoff, and it can be applied after averaging an extra probability kernel depending on the observed data.

At each cutoff on this cube, couple the microscopic field to the local sampling construction (10)–(11) of [the reverse steps](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables). Denote the common coarse field by $C_r$, and use $\widehat p_i$ for the readings made on the sampled microscopic configuration. Choose a fixed reached $r$ large enough that the dependence distances in (11) are less than a small fraction of the minimum separation of the distinct parallel levels. Take $\epsilon$ small enough for this too. These choices are independent of $h$ for all sufficiently small $h$. Given $C_r$, each independent random variable used in sampling influences at most **four** of the vector readings $\widehat p_i$. Indeed in each coordinate a point can lie near levels of at most one spatially or temporally translated copy. This bound includes all intersections.

Put $f_i(C_r)=\mathbb E[\widehat p_i\mid C_r]$ in the sampling law. In that law
$$
       \mathbb E\left\|\frac1N\sum_i(\widehat p_i-f_i)\right\|^2
                            \le 4 M^2/N.                          \tag{5}
$$
To see this at fixed coarse field, expand in the commuting projections integrating out individual independent random variables. Components are indexed by the sets of variables on which they are centred. The empty term of the difference vanishes. Each other term can occur in at most four readings by picking any one variable in its set. Apply Cauchy–Schwarz there and sum orthogonally. The estimate holds for vectors of every dimension. Replacing $\widehat p_i$ by the original $p_i$ costs at most $4M^2 C e^{-c r^{3/2}}$ on the right by (10) of the reverse construction.

In the *true* comparison law take the conditional distribution of $C_r$ given the microscopic readings available in the compact box. It has density at most $B_r<\infty$ relative to product Haar measure by the last chord noise, since conditioning on fewer variables preserves that upper bound. Use this kernel also in the selected law, with a version bounded everywhere. It can be defined on exceptional data by product Haar measure. Write $f=N^{-1}\sum_i f_i$ and let $\bar f$ be its average using this kernel. By (4), (5), conditional contraction and the supremum bound,
$$
         \mathbb E_\nu\left\|N^{-1}\sum_i p_i-\bar f\right\|^2
               \le C' M^2\left(N^{-1}+C e^{-c r^{3/2}}\right)^{1/16}.
                                                                  \tag{6}
$$
In applying (4) use the average of the squared error, bounded by $4M^2$, and use (5) on its first moment. Everything inside (4) is a function of the compact readings. No sampling formula for a law after selection is needed.

The term left out in (6) is small in pairing with $Z$ even when $v$ itself is not a compact reading:
$$
                   |\mathbb E_\nu\langle Z,\bar f\rangle|
                         \le B_r M\sqrt{4h\,e(v)} .               \tag{7}
$$
For fixed coarse argument the vector $f$ is deterministic. Bound the absolute pairing by averaging with the density upper bound, and apply (2) to this deterministic vector. Equivalently at fixed $n$ use the operator norm of the ordinary $n$ by $n$ covariance matrix before passing to the limit. The matrix converges entrywise and hence in norm. The compact observations and the row vector can be paired in the [simultaneous ambient space](YM4_Euclidean_Planes.md#selection-and-the-probability-space), using the kernel average as a bounded function of those observations. In this form one can first approximate the ball of deterministic vectors by a finite net at fixed $n$ to justify the same bound for arbitrary cutoff-dependent $f$.

By (3) the pairing with the average of the $p_i$ differs from that with $p$ by at most $M\eta$. Apply (6) and (7). At fixed $M,N,\eta$ one can take $r$ arbitrarily large but fixed **before** the increment limit. This removes the term with $B_r$, with no rate in $r$ needed, and then permits removal of the sampling error. Increase $N$, decrease $\eta$, and finally remove the clip. The pairing with the full conditional prediction is its squared norm. This proves (1).

### The matrix and weighted products

The argument proves the stronger conclusion
$$
 \lim_{\epsilon\downarrow0}\limsup_{h\downarrow0}
        \mathbb E\left\|\mathbb E[ZZ^*\mid\mathcal B_\epsilon(W)]
                         \right\|_{\rm HS}=0.                     \tag{1a}
$$
First use bounded $v,Hv$. For $Y=ZZ^*$ use the same averaging, permuting both indices. The uniform moments in the [temporal calculation](YM4_Increment_Matrix.md#the-temporal-calculation) and interpolation give (3) in second norm also for $Y$. For a deterministic matrix $D$ of Hilbert–Schmidt norm at most one, (2) gives
$$
 \mathbb E|\operatorname{Tr}D^*Y|^2
   \le M_0^2\,4h\,e(v)
           +\mathbb E\left[\|Z\|^4{\bf1}_{\{\|Z\|>M_0\}}\right].
$$
The supremum goes to zero, first at fixed $M_0$, then by the uniform moments as $M_0$ increases. This is all that (7) requires in place of (2). The argument now gives the matrix estimate in second norm. Form approximation and the first-norm estimate on the matrix difference give (1a) for arbitrary $v$ as in (1).

One consequence is the following cancellation for separated compact spatial sets of **any** shape, with a coefficient that can use all the other links. Take two spatially continuous finite-energy row functions $f,g$ measurable on the respective sets at time zero, allowing their arbitrarily small neighbourhoods in space-time. Use displacements in the same time mesh for both. Then
$$
   \mathbb E\left|\sum_{k<n}
       \overline{(V_{(k+1)h}-V_{kh})f}\,(V_{(k+1)h}-V_{kh})g\right|
                               \longrightarrow 0.                 \tag{1b}
$$
Indeed take a fixed fine enough spatial grid so no cell can meet both supports, including small enlargements. Include the end faces outside $[0,b]$ and the spatial boundaries of the enclosing box in $W$. Given these walls the two increment vectors are conditionally independent by the plaquette argument below. Write $P_f,P_g$ for their conditional second moment matrices. Their conditional expected squared inner product is $\operatorname{Tr}(P_fP_g)$. Take the conditional square root and apply Cauchy–Schwarz. The first norm in (1b) is at most $(\mathbb E\|P_f\|_{\rm HS}\,\mathbb E\|P_g\|_{\rm HS})^{1/2}$, which goes to zero by (1a). Conditional independence passes at every fixed $n$ by bounded approximation or one can take the two conditional calculations on the original arrays. The conditional moments are integrable, using truncations and second-norm approximation for unbounded readings. The exact rounded walls are contained in every fixed positive width eventually, and conditional Jensen permits their use in (1a).

In particular the sum may be multiplied by any single bounded random variable, even one changing with $n$. For a deterministic time subinterval one may restrict the sum to its increments by inserting a coordinate projection in the same matrix estimate. Thus bounded coefficients varying continuously in time in supremum norm can also be used by step approximation. A separate freely varying choice of coefficient at each increment is not covered.

## Energy for a connected spherical layer

Take any $0<d<R/10$ and suppose that a finite-energy row function $w$, spatially continuous in form norm, is measurable in the spatial layer
$$
                       S=\{x:\big||x|-R\big|\le d\}
$$
at time zero, or is available in every neighbourhood of $\{0\}\times S$ in ordinary probability second norm. Here measurability refers to the actual limiting observations. No presentation in products is needed. Then
$$
            \int_{0<E\le\lambda} E\,d\mu_w(E)
             \le C\min(1,d\lambda)\, e(w).                       \tag{8}
$$
This includes spatially connected readings and permits arbitrary links between cells. In particular it gives the integrated prediction bound on these columns.

It suffices to consider $s=1/\lambda\ge d$. Choose a grid spacing $l\le d$ in the dense mesh and take the $m$ spatial translations by grid vectors in a cube of radius $c_0s$. Enclose all translates in a fixed larger box partitioned into cubes of side $l$, and use a fixed Euclidean time interval strictly containing $[0,b]$. Retain **all** links on the walls between the spatial cells, on the outer boundary and on the two time faces. Use the same retained data for every increment. The positive selecting weights are outside this compact box at sufficiently late separation.

At the cutoff the remaining histories of the cells are independent given these retained links. Each plaquette not fixed by the walls uses unfixed links of just one cell, assigning a bond leaving a wall to the cell it enters. Haar integration and the product Wilson weight prove the statement also for conditional probabilities of gauge-invariant readings. Use the full links when conditioning. The commuting conditional projections that integrate out individual cells give the same orthogonal decomposition by subsets as in (5), with the empty projection now conditional expectation on the retained data. This calculation passes at fixed $h$ by ordinary second-norm approximation. For precision use the inequality between squared norms obtained by summing over nonempty subsets at the cutoff, and project on all bounded families of wall readings for the empty term. The latter captures the cutoff projections of bounded local approximations since they are themselves bounded wall readings. Conditional contraction then passes to the closure. Approximants to the germ may use a fixed extra spatial enlargement less than $l$ and a time margin inside the two chosen end faces.

For a nonempty subset choose one of its cells. The term can occur in a translated increment only if the translated support meets that cell, allowing the stated enlargement. There are at most $C d s^2/l^3$ such translations, by the spherical cap volume estimate in [the displacement count](YM4_Euclidean_Planes.md#counting-displacements). Cauchy–Schwarz in each subset and orthogonality therefore give
$$
 \left\|m^{-1}\sum_u U_u Z_h(w)\right\|_2^2
       \le C(d/s)\|Z_h(w)\|_2^2+
            m^{-1}\sum_u\big\|\mathbb E[U_u Z_h(w)\mid W]\big\|_2^2 ,
$$
since $m\ge c(s/l)^3$. In the last term $W$ denotes the entire retained observation. Each of its finitely many summands tends to zero by (1). Taking the increment limit and dividing by $2b$ proves the energy bound for the spatial average. Its multiplier is bounded below in modulus by $1/2$ on $E\le\lambda$ by the [spatial band bound](YM4_Euclidean_Planes.md#products-and-arbitrary-linear-combinations-around-a-sphere) with $c_0$ small enough. This proves (8).

By the dyadic summation following the displacement count,
$$
                  \|(T(s)-T(2s))w\|^2\le C d\, e(w)
                  \qquad (s\ge d).
$$
In contrast to the statement about the increments in (1), the step counting nonempty cell subsets in (8) uses the spatial measurability of $w$. The [admissibility conditions (3)](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) specify two-sided kernels by their reflected correlations. They were not used to infer that measurability here.

## Leaving the undifferentiated variables unrestricted

Let $f_i$ be bounded finite-energy readings in the germ of $S$ as above, and $c_i$ arbitrary bounded finite-energy row functions with **no spatial restriction**. Take a finite sum and put
$$
       D_k=\sum_i (V_{kh} c_i)\,(V_{(k+1)h}f_i-V_{kh} f_i),
       \qquad
       \|D\|_\partial^2=\lim_{h\downarrow0}
                   \frac1{2b}\mathbb E\sum_{k<n}|D_k|^2 .
$$
For the spatial translations used in (8),
$$
           \left\|m^{-1}\sum_u U_u D\right\|_\partial^2
                     \le C(d/s)\|D\|_\partial^2 .                \tag{10}
$$
The right side uses the norm of the **sum** with all its cancellations. This also proves the bound on the completion in that norm. A direct use of conditional independence on $D_k$ would fail because the coefficients can depend jointly on all the cells.

For real bounded form functions put $\mathcal E_h(f,g)=h^{-1}(f,(1-T(h))g)$ and write $\mathcal E$ for its form limit. Products belong to the form domain by the increment identity. Reversibility gives
$$
 h^{-1}\mathbb E\big[c\, (V_h f-f)(V_h g-g)\big]
          =\mathcal E_h(cf,g)+\mathcal E_h(cg,f)-\mathcal E_h(c,fg).
$$
This proves existence of the norm by expansion, including complex functions by real and imaginary parts. Moreover one may replace $V_{kh}c$ by its value at the left end of each interval of a fixed time partition, with second norm error tending to zero as the partition mesh decreases, uniformly in the increment limit. For one term, condition at $kh$. At lag $t$ from the left end the squared error divided by $h$ is
$$
   h^{-1}\mathbb E[r_t(c)|V_h f-f|^2],\qquad
   r_t(c)=T(t)|c|^2-2\operatorname{Re}(\bar c\,T(t)c)+|c|^2 .
$$
As $t\downarrow0$, $r_t(c)$ and $f r_t(c)$ tend to zero in second norm and stay bounded in form norm by the product bound. They therefore tend weakly to zero in form norm. In the preceding three-term identity the other argument in each pairing is fixed, and using $\mathcal E_h$ instead of $\mathcal E$ costs $o(1)$ uniformly on a form ball paired with that fixed argument. Indeed $(1-e^{-hE})/(hE)$ tends strongly to one on the energy space. This proves the claim for every $t,h\to0$, which suffices after summing the increments.

Take a Hilbert limit along an arbitrary ultrafilter in $h$ of the spaces $L^2(\nu;\mathbb C^n)$. Use the walls and cells of the preceding proof. For a subset $I$ of the cells let $\mathcal B_I$ consist of the walls and the cell histories in $I$. Two such sets of data are conditionally independent over their common cells and the walls by the original conditional product. In particular the conditional expectations onto the common data are represented by bounded families of readings of those data for bounded inputs. Norm closure gives the identity for completed observations.

Let $\mathcal K_I$ be the closed span in the Hilbert limit of vectors of the form $c B$, where $B$ is a $\mathcal B_I$-measurable vector of uniformly bounded pointwise Euclidean norm and $c$ is any uniformly bounded scalar random variable. Both may change with $h$. If $P_I$ is the orthogonal projection, then
$$
                         P_I P_J=P_{I\cap J}.                    \tag{11}
$$
Indeed take $B$ as above, measurable on $I$, of norm bounded by one. Resolve it in the top $k$ eigenvectors of $R=\mathbb E[BB^*\mid\mathcal B_{I\cap J}]$, chosen measurably from the common data, with ties resolved by projection of the standard basis. This part times $c$ belongs to $\mathcal K_{I\cap J}$. Its remainder $B_k$ is measurable on $I$ and has conditional second moment matrix of operator norm at most $1/(k+1)$ since $\operatorname{Tr}R\le1$. For a unit-ball vector $A$ measured on $J$,
$$
                       \mathbb E|\langle A,B_k\rangle|^2
                                      \le 1/(k+1)
$$
by conditional independence. The limit as $k\to\infty$ of the top components times $c$ exists in the Hilbert limit by orthogonality of the successive components. Its remainder is orthogonal to $\mathcal K_J$ even with the arbitrary bounded coefficients on both vectors. This gives $P_J|_{\mathcal K_I}=P_{I\cap J}|_{\mathcal K_I}$ and proves (11).

By (1a) each increment vector $Z_h(f_i)$ is orthogonal in the limit to $\mathcal K_\emptyset$. Its pairing with a unit-ball vector measured on the walls has absolute first moment at most the square root of the expected operator norm of the conditional second moment matrix. This also allows bounded scalar coefficients. Coordinate projections onto time subintervals preserve all the spaces. The time partition argument puts $D$ in $\mathcal K_{I(S)}\ominus\mathcal K_\emptyset$, where $I(S)$ includes the cells meeting the small spatial enlargement of $S$. For unbounded vector norms take radial clips of the vector, justified by uniform integrability of its squared norm. Each spatial translate has the corresponding membership for its translated set with the **same** projections.

The commuting projections (11) have an orthogonal splitting indexed by minimal required sets of cells. On their joint eigenspaces the subsets with eigenvalue one are upward closed and closed under intersection. Restrict to the space for all cells. Its component with minimal set empty is $\mathcal K_\emptyset$. Each other component is counted by one of its required cells just as in (8). Applying Cauchy–Schwarz on these components proves (10).

In particular the conclusion of (8) holds for a column whose increment belongs to the closed span of these weighted increments in the layer. The argument also proves orthogonality of disjoint spatial differentials with arbitrary bounded form coefficients. These are statements about the actual temporal energy of the row process.

## Why the weighted representation cannot include every admissible column

There is a direct obstruction in the selected Wilson correlations. Let $q$ be any centred, nonzero finite-energy column of a bounded Hermitian kernel assigned strictly inside a small double cone in the open layer. Keep an open interval $I$ of time displacements with the same strict margins. Use $q_t=e^{itH}q$ for the scalar time transform in [the prescription for (3)](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). All $q_t$ are admissible on $I$. Then
$$
  \{t\in I:\ Z_h(q_t)\text{ belongs in the increment limit to the
      weighted space above for some bounded spatial region}\}
       \quad\text{is at most countable}.                          \tag{12}
$$
Here the row isometry is implicit, and one can take the increment closure using any fixed $b$. In particular the unweighted assertion of spatial measurability for all these columns would also be false.

Such $q$ exist. Use [nontriviality in every double cone](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L174), vacuum separation and a self-adjoint part. Subtract the mean and average over small time displacements with a smooth real approximate identity. The strict margins allow this, and the resulting vectors converge in norm, so one can retain a nonzero smooth column. Alternatively, after choosing a nontrivial Hermitian kernel the argument uses only its scalar correlations.

To prove (12), first fix a ball of radius $L$ for the weighted representation. Put $u=H^{1/2}q$. For any $t,t'$ admitting the representation and any $|x|>2L$,
$$
                     \langle u,U_x e^{i(t'-t)H}u\rangle=0.       \tag{13}
$$
Indeed the temporal increment inner product, divided by $2b$, converges to this complex energy pairing. The two supports after translation are disjoint, so the inner product is zero by (11) and removal of the empty component. This is a **complex** zero.

Fix a bounded subinterval of $I$. At all sufficiently large $|x|$ the function $z\mapsto\langle u,U_x e^{izH}u\rangle$ is holomorphic across an open interval containing the difference set of this subinterval. For the same pairing with $q$ in place of $u$, the two boundary orders agree there with real value by separation of the placements, and Schwarz reflection applies. Differentiate that function and divide by $i$ to obtain the stated continuation. For at least one such $x$ the holomorphic function is not identically zero. Otherwise at $z=i$ the spatial function vanishes on an open exterior region, hence everywhere by the forward cone and the positive heat margin. Its value at $x=0$ is $\|T(1/2)u\|^2>0$ by centring, vacuum uniqueness and $q\ne0$.

The zeros of this nonzero holomorphic function cannot accumulate at zero. Thus the allowed displacements in this bounded subinterval are separated by a strictly positive distance, by (13). Exhaust the time interval and the possible balls by a countable family. This proves (12).

The obstruction applies to the proposed representation of the increments. It is not a violation of (AL). Indeed the scalar heat drops are identical along this entire time orbit. The two-sided crossing conditions give a real energy zero at separated placements, which is weaker than (13).

## Compact sets of zero volume

In (1) and (1a) one can take **any compact set of four-dimensional Lebesgue measure zero**. Fix $\eta$ in (3) and choose a small cube of allowed translations. Given $\gamma>0$, choose a neighbourhood of $W$ whose volume is less than $\gamma$ times the volume of this cube. Use the full set of locations in a sufficiently fine four-dimensional mesh in the cube. Uniformly in a point $y$, at most $C\gamma$ times the number of locations put the translated set within a sufficiently small fixed distance of $y$. Indeed surround those locations by disjoint mesh cells. They fit inside the translate by $y$ of the reflected neighbourhood, with room for the rounding in time if $h$ is small. Now take $r$ sufficiently large and $\epsilon$ sufficiently small for (11) of the reverse comparison and the observation thickness to use that distance. In (5) the factor $4/N$ is replaced by $C\gamma$, by the identical argument for the independent variables. In (6) use $C\gamma$ in place of $1/N$. The coarsest density bound in (7) is still a fixed constant when $h$ decreases. Sending $\gamma,\eta$ to zero proves the assertion. For example, a spatially continuous finite-energy row function readable in every neighbourhood of a compact spatial null set has zero energy. Apply (1) to the product of that set with the entire time interval of the increments.
