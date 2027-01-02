# The inverse with the two sides fixed

Use a periodic cube of fixed physical side $P$ and a prescribed sphere of radius $R$ in the row at zero. Write $a$ for a reached mesh, $w=ma\to0$, and assume $m\ge1$ with $m$ at most a fixed power of $1+|\log a|$. The time window has half-width comparable with $w$ and includes whole rows. Use a fixed positive multiple of $w$ for the spatial half-width of the missing region. In the window keep all links with both endpoints in the same one of the two banks, the inner and outer spatial regions outside this width. Include incident crossing links in the missing set $Y$. Rounding by a bounded number of sites only changes constants if the gap contains at least one full layer. This is the geometry of [the retained observation](../03-Conditional-prediction/YM4_Missing_Link_Response.md). Denote the fixed links by $O$.

Here the inverse is the inverse of the **flat quadratic form**, with all exterior variables allowed to relax. This computation does not replace the probability by another law. It determines whether the leading form used in a perturbation argument has a proposed coercivity.

Use tangent link angles $u$ in the Lie algebra, oriented by sign, and unscaled lattice differences $d$. All sums are counting sums. Set $E(u)=\sum_p |du(p)|^2$ on the **whole periodic cube**. Write
$$
  N_Y(u)=\inf_{\phi:\, d\phi|_O=0}
               \sum_{e\in Y}|u_e-d\phi_e|^2.
$$
Here $d\phi_e$ means $(d\phi)_e$. In particular $\phi$ may take different constants in the two banks. The infinitesimal flat gauge modes are removed in this definition.

Let $Q$ be the microscopic flat Wilson Hessian or the flat Hessian of the straight lifted classical action with strength $X$. By the [plaquette comparison and flat symbol bounds of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) in the [straight geometry](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2186),
$$
                         c X E\le Q\le C X E.
$$
The zero-period modes cost zero for the cover curl form. For the lifted form use here the translation-invariant leading cover action evaluated on periodic lifts. The scalar lower order and finite-volume terms are not included. For a fixed small physical $r_0$ put $L_w=\log(r_0/w)$. Then
$$
 \boxed{\displaystyle
    c X a^2 L_w
       \ \le\
       \inf_{\substack{u|_O=0\\ N_Y(u)>0}}
                  \frac{Q(u,u)}{N_Y(u)}
       \ \le\ C X a^2 L_w .}                                       \tag{1}
$$
Taking the infimum over the exterior first gives exactly the same bounds for the quadratic Schur complement on the window. In particular the inverse in angle norm is exponentially large in the mesh index, even after identifying constant relative rotations.

## A fluctuation bound in terms of the crossing transports

Take a fixed finite cover of the sphere by overlapping coordinate graphs in transverse signed coordinate directions. Take rectangular parameter squares with spare margins and a connected overlap graph, with each chosen overlap of positive area. All slopes are bounded. Use $y$ for the two parameters in each chart and $p(y)$ for the rounded height of its graph, in sites. In this proof constants in front of $m$ can be increased depending only on the charts and the geometry. Define $b_j(y,s)$ as the sum of $u$ on the transverse column at time index $s$ from $p(y)-M$ to $p(y)+M$, where $M=\lceil C_0 m\rceil$ and $j$ labels the chart. Both ends are well inside their respective fixed banks. Increasing $C_0$ further has no effect on the sum, since the added links are fixed. The column is the derivative of transverse transport at identity. Write $b_j(y)=b_j(y,0)$.

For any one Lie algebra element $c_0$ the following holds:
$$
     N_Y(u)\le C m^2 E(u)+C\sum_{j,y}|b_j(y)-c_0|^2 .                 \tag{2}
$$
Here the $E$ term uses only the window, with a fixed spatial enlargement inside the banks. To prove it, take the primitive $p_j(z,s)$ of the transverse component starting at the inner end, with $z$ a spatial site. It is zero in the inner bank and $b_j(y,s)$ in the outer bank. Use it in an enlarged neighbourhood of the gap, continuing by these values along the column. For spatial transverse edges $d p_j=u$. For each other direction $u-dp_j$ is the signed sum of plaquette curls down the column. The starting heights for adjacent columns differ by a bounded number of sites and can be aligned in the fixed bank. Cauchy–Schwarz on each sum and counting the endpoints on a column give
$$
 \|u-dp_j\|^2\le C m^2 E(u),\quad
 \sum_{y,s}|d_{y,s} b_j(y,s)|^2\le C m E(u).
$$
In the second estimate only the full column is used. All these formulas include the time links. In particular
$$
    \sum_{y,s}|b_j(y,s)-c_0|^2
       \le C m\sum_y |b_j(y)-c_0|^2+C m^3 E(u)
$$
by the one-dimensional difference bound in time.

To assemble the primitive, choose a smooth spatial partition on the charts and extend it normally, so its lattice differences are $O(a)$. On overlaps the squared norm of $p_j-p_k$ in the thickened window is at most $C m^4 E(u)$. Indeed both primitives start at zero on the inner bank. Integrate their gradient difference to the point along the $j$ columns, using the spare chart margins. The one-dimensional summation costs $C m^2$ in squared norm. This proof works on any fixed enlargement in units of $w$ by starting the primitives farther inside the bank. Weighted gluing therefore adds at most $C a^2m^4 E(u)\le C m^2 E(u)$ to the squared gradient error. Before gluing, subtract from each primitive $\psi(z)(b_j(y,s)-c_0)$, with $\psi=0$ on the inner bank, one on the outer bank and $|d\psi|\le C/m$. The squared derivative cost is bounded by
$$
       C m\sum_{y,s}|d_{y,s} b_j|^2+
       C m^{-1}\sum_{y,s}|b_j(y,s)-c_0|^2 .
$$
This includes derivatives of the partition functions. The resulting function equals the same constants $0,c_0$ in the two banks and can be extended arbitrarily outside the time window. This proves (2). In particular, when the zero-row crossing variations are fixed modulo one constant, the window estimate costs only $C m^2/X$ for the inverse. No time ends were pinned.

## The exterior and the angular bound

For each chart extend the transverse path out to a family of rectangular detours on the positive time side. At integer radius $l\ge M$ start at height $p(y)-l$ at zero time, go to time $l$, cross to $p(y)+l$ and return to zero time. Denote the resulting sum by $b_{j,l}(y)$. Take $l\le r_0/a$ with $r_0$ small enough for all enlarged charts. The closing parts along the row are in the banks. Stokes summation on the filling rectangle gives
$$
              a^2\sum_y |b_{j,l}(y)-b_j(y)|^2
                         \le C (la)^2 E(u).                       \tag{3}
$$
A filling uses $O(l^2)$ plaquettes, disjoint for different $y$ in the same chart. A difference of two adjacent detours is a ribbon of $O(l)$ plaquettes, including the small side steps due to the height difference. The two connectors at time zero have zero sum since they are inside the fixed banks. Each ribbon lies within bounded lattice distance of the square shell of radius $l$ in the normal coordinates $(z_{\rm transverse}-p(y),s)$. For fixed $l$ the ribbons have bounded overlap, and the enlarged shells have bounded overlap as $l$ varies. Thus
$$
      \sum_{l=M}^{\lfloor r_0/a\rfloor}
            l^{-1}\sum_y |d_y b_{j,l}(y)|^2\le C E(u).             \tag{4}
$$
The discrete Poincaré inequality on each fixed parameter square bounds $a^2\sum_y|b_{j,l}-\overline b_{j,l}|^2$ by a constant times the corresponding gradient sum. By (3), (4), and $\sum l^{-1}(la)^2=O(r_0^2)$, this gives
$$
          a^2\sum_y |b_j(y)-\overline b_j|^2
                         \le C E(u)/L_w .                         \tag{5}
$$
All bars are spatial averages on that chart.

For clarity, the means also agree to this precision on the selected overlaps. Compare the two primitives on an outer subregion of the overlap of normal thickness comparable to $w$, in the zero row only. They equal $b_j$ and $b_k$ there, read in their own parameter projections. The estimate of the primitive difference in (2) gives a contribution at most $C a^2 m^3 E(u)$ to the mean squared difference there: the subregion has at least $c m a^{-2}$ sites. Each parameter point occurs at most $C m$ times. By (5) the two means differ in squared norm by at most $C(a^2m^3+1/L_w)E(u)$. Use the connected finite cover and $a^2m^3 L_w\to0$. Taking a common $c_0$ in (2) proves the lower bound of (1).

## A variation attaining the scale

Put $D(z)=|z|-R$ near the sphere, positive towards the exterior, in physical units. Let $\varphi$ be a smooth nonconstant scalar on the sphere, extended normally on a fixed collar, and multiply by a fixed unit Lie algebra direction. Let $\psi(z,t)$ be a smooth step in $D(z)/s(t)$, constant zero on the inner side and one on the outer side of its transition. Here $s(t)$ is a small fixed multiple of $w$ throughout the window, grows at bounded speed comparably to $w+|t|$ beyond the window up to time $r_0$, and stays constant outside. Choose its maximum so the transition never leaves the fixed collar, and the step so the varying links in the window are inside the missing region. Extend by constants in the remaining spatial regions. On lattice links take
$$
                       u_e=\varphi(z_e)\,d\psi(e)
$$
with $z_e$ the initial site; use the same expression on positive orientations and the antisymmetric extension. All differences are in lattice units. In a plaquette curl the constant part of $\varphi$ cancels exactly since $d^2\psi=0$. The remaining size is at most $C a^2/s(t)$. The volume of the transition at each time is $O(s(t))$. Thus $E(u)\le C(1+L_w)$, including the full period. The construction can be chosen constant in time near the temporal seam.

In a chart where $\varphi$ varies, each column sum in the window equals its value at the surface up to $O(w+a)$. For any $d\phi$ allowed in $N_Y$ the sum of $d\phi$ down every one of these columns is the same constant, independent of angle and time. By Cauchy–Schwarz the squared distance on each column is at least the squared difference of the sums divided by $C m$. There are $\asymp m$ rows and $\asymp a^{-2}$ columns in this chart, with bounded overlap and zero difference on the banks. Thus $N_Y(u)\ge c a^{-2}$, uniformly in the subtracted constant. This proves the upper bound in (1).

The power of $a$ in (1) comes from the counting metric on link angles. An elliptic estimate in a different metric cannot be combined with an angle-gradient estimate without converting the dual norm as well. In particular the principal inverse estimate of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2821) is for the precision after imposing a blocking constraint. It does not bound (1) uniformly when the coarser field is integrated. The calculation concerns the leading quadratic form. It does not prove a lower bound on the Poincaré constant of the nonlinear conditional measure, whose symmetry and angular stiffness may differ from the flat reference.

## Counting the directions that can cost this much

Fix $C_1 w\le d\le r_0$ with $C_1$ large. Partition each parameter square into rectangles of physical widths between $d/2$ and $2d$, up to lattice rounding. Require all rectangle means of $b_j(y)$ to be equal to one common Lie algebra element. This is a linear condition on the quotient defining $N_Y$ of codimension at most $C d^{-2}$. On these variations
$$
  N_Y(u)\le \frac C X\left(m^2+
         \frac{d^2}{a^2\log(d/w)}\right)Q(u,u).                     \tag{6}
$$
Indeed subtract the rectangle means in (3) and (4), using the orthogonal projection off constants on each rectangle. The Poincaré factor in physical units is now $C d^2$ on each rectangle. Sum over the rectangles before estimating the ribbon energies and stop the harmonic sum at $\lfloor d/a\rfloor$. The error from (3) is at most $C d^2 E$. This gives (5) with the new factor $d^2/\log(d/w)$ and the common mean. Apply (2). By min–max the inverse of the relaxed form has at most $C d^{-2}$ eigenvalues above the coefficient in (6).

For example, take the full window of [the retained current](YM4_Retained_Current.md#a-single-link-version-for-approximating-physical-columns), $a=a_i$, $m\asymp(1+i)^{65}$ and $X\ge c i^{1/4}$. Let $J$ be the orthogonal projection of its angle gradient $\nabla_Y\bar u_i$ onto the flat quotient in any fixed choice of link frames. By (8) there and the count of missing links,
$$
  \mathbb E_\nu\|J\|^2\le C M^2 (1+i)^{320}a^2 .
$$
With $d=r_0(1+i)^{-162}$, (6) makes the expected squared dual norm on the constrained subspace $O(M^2 i^{-21/4})$, since $\log(d/w)\asymp i$. Equivalently this estimate holds on the spectral complement of at most $C(1+i)^{324}$ eigenvectors of the flat inverse. Even the crude current bound therefore isolates a polynomial number of exceptional directions among exponentially many angle coordinates. The projection and inverse in this conclusion are for the reference form only. No conditional probability comparison is involved.

## A bound on the actual retained connections

Here is a different result, under the actual law, for the differential of plaquette **matrices**. It uses the last independent noises in [IV, normalised noise kernel](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) and [the strength bound](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1557). It applies to any compact connected group with semisimple Lie algebra. Write $I=1+i$.

In each coordinate chart choose the outer endpoints at heights $p(y)+M$ at each time. For neighbouring parameters join these endpoints by stepping in the transverse coordinate to their common higher height, crossing in the parameter direction, then descending as needed. These paths lie wholly on the fixed outer side, for $C_0$ large. Denote their transports by $A_{yz}$. Write $D_A v(y,z)=v_y-\operatorname{Ad}_{A_{yz}}v_z$. With probability at least $1-C_D e^{-D i}$ for any prescribed $D>0$, at all late reached levels $i$ individually,
$$
       \sum_y |v_y|^2\le C_D I\sum_{y\sim z}|D_A v(y,z)|^2           \tag{7}
$$
simultaneously in the finite charts, on every row of the window, for **every** Lie algebra field $v$. All constants are uniform in the finer input. The same bound holds on the inner side. No condition on the intervening links is required. The exponential rate is obtained by choosing the constant in the estimate. Summation over $i\ge j$ also gives the simultaneous statement with exceptional probability $O_D(e^{-Dj})$ for one history.

First, a loop holonomy $h$ containing one private chord draw exactly once, with all its other factors fixed, obeys
$$
       \mathbb P\{|(1-\operatorname{Ad}_h)v|\le c/\sqrt I\}
                   \le 1-p_* \qquad (|v|=1) .                     \tag{8}
$$
Here $p_*,c>0$ are independent of the centre and of all fixed factors. Indeed for strength $\lambda\le C I$ the translated chord density dominates a constant times uniform probability on a ball of radius $\sigma=c_1/\sqrt{1+\lambda}$ at its centre. This follows by bounding the normalising integral above by $C(1+\lambda)^{-\dim G/2}$ using the faithful chord distance. Inversion and multiplication preserve the ball bound. The Lie algebra has zero centre, so $\max_{|b|=1}|[b,v]|$ is bounded below uniformly on the unit sphere. The images of the centre $h_0$ and $h_0\exp(\sigma b/2)$ acting on $v$ are separated by at least $c_2\sigma$ for sufficiently small fixed $c_1$. One of two small balls of radii $c_3\sigma$ about them in the group therefore moves $v$ by at least $c_2\sigma/4$. This proves (8).

Choose a fixed large integer $k$. In a square of fixed side depending on $k$ take $k$ elementary parameter loops with stems to a common root. They can be placed along a line, using that line for the stems and the opposite edge of each square for the private link. The tangential crossing of each private edge is a distinct actual link occurring in no other loop or stem. Conditional on preparations and the remaining draws, their based holonomies $h_l$ are independent and (8) applies.

To obtain uniformity in $v$, stack the rows of the matrices $1-\operatorname{Ad}_{h_l}$ in an orthonormal basis of dimension $q$. If the rank is $r$, take $r$ rows of maximum $r$-volume. Every row is a linear combination of these with coefficients of modulus at most one by row replacement. If some unit vector has all the block norms at most $\epsilon$, choose a unit minimiser of the squared norm for the selected rows alone, with a fixed measurable tie rule. All selected entries on this minimiser have size at most $\sqrt q\,\epsilon$. Thus every block on it has norm at most $q^2\epsilon$. This includes rank zero with a fixed unit vector. For each possible subset of rows the minimiser uses at most $q$ loops. Drop the condition that the subset maximises volume and apply (8) to the remaining independent loops. With $\epsilon=c/(q^2\sqrt I)$ the failure probability is at most
$$
              \sum_{r=0}^q {kq\choose r}(1-p_*)^{k-q}<1/2
$$
for a fixed sufficiently large $k$. On success, transporting differences round the loops and along the stems controls the squared root value by $C I\sum|D_Av|^2$ in this small square. Propagation along bounded paths gives the same estimate for the sum of squared values on the square.

Partition into larger rectangles of widths comparable with $K\sqrt I$ in sites. Each contains at least $c K^2 I$ disjoint small squares with private links, with stems confined to their own squares. Condition on all but the private links. Except at cost $\exp(-c' K^2 I)$ a fixed positive fraction succeed by the independent Bernoulli bound. On the large rectangle apply ordinary Poincaré to $|v|$ whose edge differences are bounded by $|D_Av|$. The squared norm is bounded by a constant times its squared norm on the successful fraction plus $C K^2 I\sum |D_Av|^2$, by subtracting the rectangle mean. Sum and take a union bound over at most $C_P e^{C i}$ rectangles and rows, choosing $K$ large enough for $D$. This proves (7), also with selection on the microscopic input. The argument never conditions on the realised values of the private links in applying (8).
## From (7) to all missing links, including the transverse transports

In each enlarged chart and each row take the radial prefix $P_x$ from the inner endpoint to $x$, continuing into the outer bank. For each radial plaquette based at $x$ with second direction tangential or temporal use the matrix
$$
                C_{x,b}=P_x\,U(\partial p_{x,rb})\,P_x^{-1}.
$$
Use a fixed enlargement in units of $w$ with both ends well in the banks and bounded transverse slope as before. Include the bounded extra heights for comparisons of adjacent columns. Set $\mathcal B=\sum_{j,x,b}\|\dot C_{x,b}\|^2$. In particular the prefix is differentiated too. This makes $\mathcal B$ unchanged by infinitesimal gauges zero in the banks. Ordinary changes of frame act by conjugation at the inner endpoint. For a variation vanishing on the fixed links let
$$
  N_U=\inf_{\xi=0\ {\rm on\ banks}}
                   \sum_{e\in Y}|u_e-(d_U\xi)_e|^2,\qquad
  (d_U\xi)_{xy}=\xi_x-\operatorname{Ad}_{U_{xy}}\xi_y,\quad
  u_e=\dot U_e U_e^{-1}.
$$
On the event of (7) one has
$$
             \boxed{N_U\le C_D (m^2+m I)\mathcal B .}              \tag{9}
$$
The statement concerns the full space-time window, with no prescribed transports and no prescribed data at either time end.

To see the estimate first work in one chart. Write $q_x=P_x^{-1}\dot P_x$. For any tangential or temporal edge $xy$ write $V_{xy}=P_x U_{xy}P_y^{-1}$. Its right or left velocity has norm $|u_{xy}-(d_U q)_{xy}|$. On radial edges the latter difference vanishes. For a fixed pair of columns the matrices at successive transverse heights obey $V_{l+1}=C_{l,b}V_l$. They start with zero velocity at a common height inside the inner bank, since all prefix adjustments there are on fixed links. Consequently
$$
  \sum_{\rm chart}|u-d_U q|^2\le C m^2\mathcal B_j,\qquad
  \sum_{y\sim z,s} |D_A \eta(y,z,s)|^2\le C m\mathcal B_j ,
$$
where $\eta(y,s)=H_{y,s}^{-1}\dot H_{y,s}$ for the full transport $H_{y,s}$. For the second estimate use only the common upper height of the two outer endpoints. There $V=H_{y,s} A_{yz,s} H_{z,s}^{-1}$, with $A$ held fixed. Each path in the recurrence has length $O(m)$ and is used only once for this estimate. Thus $\sum_{y,s}|\eta(y,s)|^2\le C_D m I\mathcal B_j$ by (7).

For the global choice, glue the $q_j$ by a fixed spatial partition of unity in the interior. On an overlap the difference $q_j-q_k$ starts at zero in the inner bank. Its covariant differences are bounded by the sum of the two residuals just estimated. Summation along the first chart's radial paths costs $C m^2$ in squared norm since all transports are isometries. The paths stay in the enlarged charts by the spare margins and bounded slopes, choosing the comparison collar first and the enlargements second. Hence the partition error costs at most $C a^2m^4\mathcal B$ as in (2). The glued field is already zero on the inner bank. Reset it to zero on the outer bank. Only edges meeting that bank from the missing region need an estimate, since on fixed edges the final residual is zero. There are boundedly many incident boundary sites per column per row. At each such outer site $|q_j|=|\eta_j|$ since the remaining radial links between it and the endpoint are fixed. This costs at most $C_D m I\mathcal B$, proving (9).

For the current of (8) in the retained current calculation, gauge invariance at the internal sites makes its pairing with $d_U\xi$ zero. On the event of (7), (9) therefore bounds the expectation of the squared dual norm for $X\mathcal B$ restricted to that event by
$$
      C_D M^2 (m^2+mI) I^{320}a_i^2/X .
$$
The estimate tends to zero at the prescribed width. It uses the actual retained currents and connections, with the metric on variations specified above.

### Integrability of the inverse and the limitation of the matrix estimate

There is no exceptional contribution to retain in the dual bound in the limit. In a fixed small square of the proof of (7) let $\gamma$ be the minimum over unit vectors of the maximum block norm. For $0<t<1$ its lower tail is at most
$$
      C_k\min(1,C I^{q/2} t)^{k-q}.
$$
Indeed the probability in (8) with radius $t$ is at most $C I^{q/2}t$. The density is bounded by $C I^{q/2}$ by integrating near the centre. Haar volume of the event is $O(t)$ uniformly in $v$, by covering the compact product of the group and unit sphere by finitely many charts where one component of $\operatorname{Ad}_h v$ has a directional derivative in $h$ bounded away from zero. Use the same row selection. Tile with fixed bounded rectangles containing these squares, and use the worst $\gamma^{-2}$ over the rectangles instead of $C_D I$ in (7), by bounded path lengths. Increasing the fixed $k$ makes the second moment of this worst inverse at most $C I^{2q}e^{C_P i}$ by summation. The current is deterministically bounded by $CM I$ per link by the chord formula. Cauchy–Schwarz on the exception, with $D$ large enough, now gives a vanishing contribution even after counting all links.

The matrix form in (9) is not the Wilson Hessian. For example in a rectangular patch let the transport across one layer be a common $g(t)=\exp(tb)$, and write $A_e,V_e$ for the tangential and temporal links on its two faces. The plaquette trace is
$$
       \operatorname{ReTr}(g(t) A_e g(t)^{-1} V_e^{-1}).
$$
If at each edge one of $A_e,V_e$ is identity this trace is constant. Both faces can still have an angular bound of the order in (7). On each face separately put small rotations $\exp(I^{-1/2}b_l)$ on private edges of a fixed family of loops in every fixed tile, leaving the stems trivial. Use disjoint subtiles for the two faces and a basis $b_l$ of the Lie algebra. Since $\sum_l |[b_l,v]|^2\ge c |v|^2$, each face has the asserted bound by propagation on a tile. The cancellation concerns the plaquettes crossing the layer. It shows why even two separate face bounds cannot justify replacing the second derivative of the trace by the squared derivative of its matrix.
