# Single-field tests at fixed distinct positions

This note applies [the simultaneous probe construction](OPE_POLYNOMIAL_PROBES.md) to polynomial products and Wilson spectators. The conclusions about detection use the RG comparisons specified in [its Section 1](OPE_POLYNOMIAL_PROBES.md#1-statement-and-inputs). A [shorter argument for generic separations](OPE_UV_FINITE_FAMILIES.md#4-generic-detection-at-positive-physical-separation) only uses the fixed-window scaling limit. In particular the larger-period Gaussian estimate and the scale-index loss in the fusion estimate are proposed arguments. The implications below use the probe conclusion (1), positive-time composition and the polynomial analyticity and covariance of P. They do not assume saturation of an OPE.

Use the periodic infinite-volume reflection representation. Write $\Omega$ for the vacuum and $\mathcal V$ for the closed span of single fields through all weights, including the identity, at any one point in the positive half. Write $P$ for its projection. By [the translation lemma](OPE_FIXED_SEPARATION.md#3-translates-of-a-single-field-and-a-geometric-tail) the span is independent of the point, and $P$ commutes with $T(h)=e^{-hH}$. For a linear combination of alternatives a missing slot can always be filled by the identity.

## 1. A statement for an entire interval operator

Fix $0<x<s$ in the time coordinate. Let $F_1,\ldots,F_I$ be independent ordinary labels modulo the equation convention of P. For a spatial position $\mathbf x$ denote by $B_i$ the operator of the single insertion $F_i(x,\mathbf x)$ in the interval of width $s$. Use the bounded interval construction of [P, Section 25.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L3417) and [I, Proposition 9.2](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1141). In particular the same convention gives $B_i=T(s)$ for the identity. For arbitrary vectors $\xi_i$ of the full reflection space we have the implication
$$
 \boxed{\displaystyle
 P\sum_{i=1}^I B_i\xi_i=0
       \quad\Longrightarrow\quad P\xi_i=0
                          \quad(1\leq i\leq I)\; .}
 \tag{1}
$$
There is no restriction here to input vectors of low energy. There is also no converse asserted for vectors outside $\mathcal V$.

**Proof.** A common spatial translation reduces the assertion to $\mathbf x=0$. Pair the left side against any positive-time single vector $[C(te_0)]$. By the adjoint and interval rules this gives, for all $t>0$,
$$
 \sum_i\left\langle
      [F_i^\sharp((s-x)e_0)\,C((s+t)e_0)],\xi_i\right\rangle=0\; .
 \tag{2}
$$
Here $\sharp$ includes conjugation and time reflection of the tensor components. It preserves independence. For a fixed $C$ the vector in each pairing is Hilbert analytic when the later point ranges over the open ray of times larger than $s-x$. This follows from the reflected polynomial four-point kernel of [P, Section 14.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2059). The test vector $\xi_i$ is fixed. In particular it may be a Wilson state without any differentiability of a contour.

By analytic uniqueness the second point in (2) may be at $(s-x+r)e_0$ for every $r>0$. The identity holds separately for every label and hence for the varying finite linear combinations in [the probe construction](OPE_POLYNOMIAL_PROBES.md#6-returning-to-the-original-fields). Apply that result at $b=s-x$. For any tuple of single-field vectors $w_i$ at $be_0$ the first arguments in (2) then tend simultaneously to $w_i$ along $r=L^{-q}$. The sum of pairings against the $\xi_i$ vanishes in the limit. Take only one $w_i$ nonzero and use density in $\mathcal V$. This proves (1). $\square$

There is a useful dual formulation. The closure in $\mathcal H^I$ of
$$
 \big\{(B_1^*v,\ldots,B_I^*v)\,|\,v\in\mathcal V\big\}
$$
contains $\mathcal V^I$. It follows by taking orthogonal complements in (1). No uniform bound on the approximating $v$ is implied. One cannot deduce that $B_i\mathcal V\subseteq\mathcal V$ from this inclusion.

## 2. Detection of a polynomial product by one insertion

Fix distinct Euclidean points $x_1,\ldots,x_m$ and at each point a finite independent polynomial family $F_{i,1},\ldots,F_{i,l_i}$. The families can include the identity. For a coefficient tensor $c$, put
$$
 X(c)=\sum_{\mathbf j} c_{\mathbf j}\prod_{i=1}^m F_{i,j_i}(x_i)\; .
$$
Consider the full separated moments in one chosen periodic infinite-volume limit. For any fixed $y$ distinct from all the $x_i$ we claim
$$
 \boxed{\displaystyle
 S_*(C(y)X(c))=0\ \text{for every polynomial label }C
                     \quad\Longrightarrow\quad c=0\; .}
 \tag{3}
$$
The weight of the detecting label is allowed to depend on the finite system and the geometry. One never inserts two probe alternatives together.

**Proof.** For each $C$, all derivatives in $y$ of the left side vanish at the specified point by [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042), since these derivatives are again single labels. Analytic continuation on the complement of the finite set gives vanishing for every such $y$. Use the pure polynomial covariance in [P, Section 17](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2426) to choose a time axis on which all the $x_i$ have distinct time coordinates. It suffices to avoid the finite union of hyperplanes perpendicular to the nonzero position differences. Rotate the labels with the prescription of P, an invertible map on the finite filtration. Translate the configuration into the positive half. Vanishing against all opposite singles is exactly $P[X(c)]=0$.

Order the times increasingly and choose $s$ strictly between the first two. Write $[X(c)]=\sum_j B_j \xi_j$ using the first slot in the initial interval and translating every other point back by $s$ in the remaining vectors. By (1), $P\xi_j=0$ for every $j$. Repeat on the remaining time-ordered lists. At the last slot the single-field Gram matrix is positive definite by P and the midpoint argument, so all remaining coefficients vanish. For $m=1$ use this last argument immediately. This proves (3). $\square$

For two point positions one can also construct [an exactly dual family of probes](OPE_POLYNOMIAL_PROBES.md#an-explicit-finite-dual-for-two-fixed-point-positions) just beyond the first insertion. For bounded input weights $a,d$ the weight needed for such probes is bounded by (18) there, independently of their distance to the first point once that distance is small enough.

The proof uses Euclidean rotations on the scalar identity for **all** probe positions. No claim is made that rotating through the original reflection plane is a unitary operation on arbitrary Euclidean vector representatives.

For any fixed finite union of polynomial alternatives in the positive half, take the union of their point positions and independent local bases containing the identity. Reduce each alternative to that tensor product before using (3). It follows that the linear map
$$
  X\longmapsto P[X]
$$
is injective on the algebraic span of the separated products modulo their local label relations. In particular the vector map itself is injective there. Since the coefficient space for fixed positions and finite families is finite dimensional, **a finite list of labels at the one prescribed probe position suffices**. Indeed the kernels on that coefficient space decrease with the probe weight and have zero intersection.

The same finite bound on the detecting weight can be used on compact sets of such positions with all required separations. At every geometry a finite minor is nonzero. It remains nonzero on a neighbourhood by continuity. Use a finite cover and the largest of the selected weight bounds. At a point lying in the opposite half the resulting Gram lower bound is uniform on compact sets staying away from the plane and all diagonals, for a fixed collection of independent labels. No uniformity as the maximum input weight grows is claimed.

## 3. Wilson spectators

The proof of (1) moves a **polynomial** in a vector consisting entirely of polynomial insertions, with the remaining data held in the spectator vector. Consequently it gives an implication for time-ordered products with arbitrary Wilson spectators. For $0<x_1^0<\cdots<x_m^0<s$ and independent families as in Section 2 let $B_{\mathbf j}$ be the common interval operator of the selected polynomial product, with empty padding up to width $s$. Then
$$
 P\sum_{\mathbf j}B_{\mathbf j}\xi_{\mathbf j}=0
      \quad\Longrightarrow\quad
 P\xi_{\mathbf j}=0\quad\text{for every }\mathbf j\; .
 \tag{4}
$$
Slice between successive points and apply (1) repeatedly, including the last interval. The identity-only case also follows from injectivity of $T(s)$ on $\mathcal V$. The $\xi_{\mathbf j}$ may in particular be finite combinations of later Wilson lists.

Thus any one later list $L$ with $P[L]\ne0$ remains detectable after multiplication on its earlier side by any nonzero finite polynomial tensor as in (4). A nonzero mean suffices for this premise. A centred list can be tested separately by a nonzero single-field coefficient. Equation (4) says nothing about a list with vanishing projection or about arbitrary contours interlaced in time with the polynomial positions. In particular it does not prove that a Wilson vector belongs to the single-field space.

## 4. The exact exponential spectral threshold

Consider a nonzero finite polynomial tensor of Section 2 in the positive half with strictly ordered times. Omit any initial slot which contributes only the identity after collecting the tensor. Suppose the first remaining time is $t_1>0$. At this time use a basis consisting of $1$ and independent nonconstant labels modulo $1$. By the choice of $t_1$ at least one of the coefficients of the nonconstant labels is a nonzero tensor of later insertions.

Let $v=[X(c)]$. For either $u=v$ or $u=Pv$ one has
$$
 \boxed{\displaystyle
 \sup\{h\geq0\,|\,u\in\operatorname{Dom}(e^{hH})\}=t_1\; .}
 \tag{5}
$$
For $h<t_1$ translate the whole list back by $h$. It is still in the positive half, and $P$ commutes with $T(h)$. Thus both vectors are in the range of $T(h)$, which equals the domain of $e^{hH}$ by the spectral theorem.

Suppose $Pv=T(h)\eta$ for some $h>t_1$. We may take $\eta\in\mathcal V$. Choose $s$ strictly between $t_1$ and the smaller of $h$ and the next time, omitting the latter constraint for one slot. Write
$$
 v=T(s)\xi_0+\sum_{j\geq1}B_j\xi_j\; .
$$
The $\xi_j$ are the later tensors translated back by $s$. Thus
$$
 P\left(T(s)\big(\xi_0-T(h-s)\eta\big)
                       +\sum_{j\geq1}B_j\xi_j\right)=0\; .
$$
Apply (1) with the identity included. It gives $P\xi_j=0$ for every $j\geq1$, contradicting (3) for the nonzero later tensor, or nonvanishing of the vacuum in the one-slot case. This proves (5) for $Pv$. Membership of $v$ in the same domain would imply membership of $Pv$ since $P$ reduces $H$. This proves both cases. No assertion at the endpoint $h=t_1$ is needed.

Equivalently, using $\log0=-\infty$, both nonzero vectors satisfy
$$
 \limsup_{\Lambda\to\infty}
 \frac{1}{\Lambda}\log
       \|\mathbf 1_{\{H\geq\Lambda\}}u\|^2=-2t_1\; .
 \tag{6}
$$
The upper bound follows by applying the exponential moment at each $h<t_1$. A strictly smaller upper limit would bound the spectral tail by $e^{-2h'\Lambda}$ for some $h'>t_1$ at large $\Lambda$. Summing over unit energy intervals would give a finite exponential moment for $t_1<h<h'$, contradicting (5). Thus the closed single-field projection retains the same exponential threshold. There is no claim of equality of the two spectral measures.

The same argument permits later Wilson spectators if a nonconstant row at the earliest time has a remaining vector with nonzero projection. Equation (4) supplies this condition in the ordered case with a common detectable later list.

## 5. Why this is still a finite-family statement

Let $\mathcal H_2$ be the closed span of products of at most two polynomial fields in the half, including the vacuum. For a fixed pair of distinct interior positions $x_1,x_2$ put
$$
 W_m=\operatorname{span}\big\{[A(x_1)B(x_2)]
                      \,|\, A,B\in\mathscr P_m\big\}\; .
$$
The spaces increase and their union is dense in $\mathcal H_2$ by [the several-point derivative argument](OPE_SEVERAL_POINTS.md#1-fixed-output-positions). Since one may take a factor to be $1$, $\mathcal V\subseteq\mathcal H_2$. Define the least visible proportion of squared norm by
$$
 \alpha_m=\inf_{0\ne w\in W_m}
                       \frac{\|Pw\|^2}{\|w\|^2}\; .
 \tag{7}
$$
Under (3) we have $\alpha_m>0$ at every finite $m$. The exact alternatives are
$$
 \begin{aligned}
 \mathcal V=\mathcal H_2&\quad\Longrightarrow\quad
                         \alpha_m=1\ \text{at every }m\;,\\
 \mathcal V\ne\mathcal H_2&\quad\Longrightarrow\quad
                         \alpha_m\downarrow0\; .
 \end{aligned}
 \tag{8}
$$
For the second line approximate any unit vector in $\mathcal H_2\ominus\mathcal V$ by unit vectors from the increasing union. Their projections tend to zero. Thus **any strictly positive lower bound independent of $m$** suffices for the full polynomial four-point identity. The equivalence in (8) is a Hilbert-space fact and does not depend on the proof of (3).

There is an entirely finite-matrix version of the remaining bound. Choose one output point $y$ in the half, let $G_D$ be the Gram matrix of single-field vectors through $D$ there, $H_m$ the Gram matrix of the product basis defining $W_m$, and $B_{D,m}$ their rectangular matrix of scalar products with the singles in the first argument. Then exact polynomial saturation is equivalent to the existence of $\epsilon>0$ such that for every $m$ there is a finite $D=D(m)$ with
$$
 B_{D,m}^*G_D^{-1} B_{D,m}\ \geq\ \epsilon H_m
 \tag{9}
$$
as Hermitian forms. The left side is exactly the Gram matrix after finite projection. Strong convergence is uniform on the unit sphere of the fixed finite space $W_m$. Hence if $\mathcal V=\mathcal H_2$ one can use, for example, $\epsilon=1/2$ for all $m$ by choosing $D(m)$ separately. Conversely (9) implies $\alpha_m\geq\epsilon$ and (8) gives equality. The [interval reduction](OPE_FIXED_SEPARATION.md#6-reduction-of-the-polynomial-problem-to-a-four-point-identity) then gives all polynomial products.

The probe argument gives (9) with a positive **$m$-dependent** constant. It does not justify taking its infimum positive. Passing from finite detection to a uniform lower bound is exactly where an infinite linear combination could be missed. A product with a nonzero residual can itself have a large visible part. Subtracting more and more single labels from it can create the sequence of poorly detected vectors in (8).

The [boundary Gram estimate](OPE_EDGE_GRAM.md#5-the-spectrum-of-the-finite-gram-comparison) computes the powers in the finite-matrix version as the first point approaches the reflection plane at fixed gap. These estimates distinguish deterioration with the geometry from deterioration with the input cutoff at fixed geometry.

## 6. Successive recoveries can be small

One can weaken the sufficient growth requirement in (9). Fix the output point to be the first point $x_1$ of the pair and write $P_m=P_m(x_1)$ for the corresponding single-field projection. Then $\operatorname{ran}P_m\subset W_m$. For $D>m$ put
$$
 \beta(m,D)=
 \inf_{\substack{0\ne w\in W_m\\ P_m w=0}}
              \frac{\|(P_D-P_m)w\|^2}{\|w\|^2}\; ,
 \tag{10}
$$
with value one for an empty test space. This is measured by the two nested Gram projections, restricting the input Gram form to the kernel of the first rectangular test. In particular it requires only finitely many separated two-, three- and four-point functions. Empty slots count as the identity.

**Criterion.** Exact identification on the polynomial space is equivalent to the existence of a strictly increasing unbounded sequence of finite weights $m_j$ for which
$$
 \sum_{j\geq0}\beta(m_j,m_{j+1})=\infty\; .
 \tag{11}
$$
This equivalence uses the fixed-position density argument of Section 5, independently of the proposed probe construction.

For the sufficient direction, take $w$ in any one of the finite spaces. For all sufficiently large $j$ the residual $u_j=(1-P_{m_j})w$ lies in $W_{m_j}$, since the first point can carry the entire subtraction and the second can carry the identity. Nested orthogonal projections give
$$
 \|u_{j+1}\|^2=\|u_j\|^2-\|(P_{m_{j+1}}-P_{m_j})u_j\|^2
           \leq (1-\beta(m_j,m_{j+1}))\|u_j\|^2\; .
$$
The product of these factors tends to zero if (11) holds. Density then gives $\mathcal H_2=\mathcal V$. Conversely, if equality holds, strong convergence to the identity on $\mathcal H_2$ is uniform on the unit sphere of each $W_m$. Inductively take $m_{j+1}$ large enough to give a fraction of at least $1/2$ in (10).

If a nonzero missing component exists, choose one $w$ from the increasing union with $(1-P)w\ne0$. Start after $w\in W_{m_{j_0}}$. The same estimate gives the quantitative restriction
$$
 \sum_{j\geq j_0}\beta(m_j,m_{j+1})
    \leq \log\frac{\|(1-P_{m_{j_0}})w\|^2}{\|(1-P)w\|^2}<\infty
$$
along **every** such increasing sequence. Thus recovery of even a harmonic sequence of fractions along one choice of successive cutoffs would suffice. Detection at every finite level yields some positive fraction after a sufficiently large enlargement of that level. It gives no divergence statement. The [four-species calculation](OPE_FINITE_VISIBILITY_EXAMPLE.md) exhibits this distinction in a positive model.
