# Conditional suppression for a thin spherical layer on the Wilson sequence

Use the selected periodic Wilson law, $h=h_K$, $\beta\asymp K$, in the order of [the row construction](../06-Spatial-reconstruction/YM4_Centre_Exchange.md). The compact connected simple group, the metric of the faithful trace, and the hypotheses on the microscopic and reached fields are those of [the actual curvature moments](../04-Wilson-RG/YM4_RG_Curvature.md) and [the flat calculation](../08-Currents-and-forces/YM4_Thin_Strip.md). Fix a prescribed sphere of radius $R$ in the spatial chart. Take the spatial period sufficiently large compared with $R$. Let $m\ge1$ be an integer with $\log(2+m)=o(\log K)$.

Observe the quotient by the group centre of every link with both ends in the time range $|t|\le K^{26} h$ and in the same one of the two banks
$$
              |x|\le R-mh,\qquad |x|\ge R+mh .
$$
Write $S$ for this observation. For a bounded gauge-invariant upper packet $F$ at fixed positive clearance, with the flat central invariance of the row construction, put $f_K=\mathbb E_\nu[F\mid X_0]$. Then
$$
       \boxed{\displaystyle
          \lim_{\rm ord}\mathbb E_\nu\operatorname{Var}_\nu(f_K\mid S)=0 .}
                                                                    \tag{1}
$$
Consequently (1) holds on the ordinary row representatives of all fixed physical vectors, by bounded restart approximation followed by second-norm closure. This concerns the full array on the two banks. It permits arbitrary dependence on the two sides jointly. The temporal depth of the observation is important here. It exceeds the spatial thickness, and the data are microscopic.

The proof uses a finite-box identity for the mixed boundary derivatives on nonparallel faces. We give the details since direct insertion of the parallel-face multiplier would give an incorrect longitudinal projection.

## The local geometry and coordinates

Use lattice units for the local argument. Along one coordinate $r$ the two bank boundaries have heights $l_y,u_y$ at base site $y$ in three dimensions. One base direction is Euclidean time. Assume
$$
 c m\le u_y-l_y\le C m,\qquad
         |l_y-l_z|+|u_y-u_z|\le C\quad(y\sim z),
                                                                    \tag{2}
$$
with the heights independent of time. We can enlarge $m$ by a fixed constant for all applications, so the minimal separation exceeds ten times the bound on neighbouring differences plus ten. Work on a chart with a margin for all shells below. Write $P_K$ for factors bounded by fixed powers of $1+m+\log K$, hence $K^{o(1)}$. Use
$$
               s=\lfloor K^{1/2000}\rfloor .
$$

Transport each column to its level $l_y$. Keep its product $U_y$ from $l_y$ to $u_y$. On the oriented base edge $e=yz$ the intermediate tangential variables $V_r(e)$ have
$$
                    l_e=\min(l_y,l_z)<r<\max(u_y,u_z)=u_e .
$$
For $r\le l_e$ the frame uses only fixed lower links. For $r\ge u_e$ the field is $U_y V_r^+(e)U_z^{-1}$ with $V_r^+$ made from fixed upper links. In between use the two column transports at the specified level. This is triangular in product Haar measure with independent intermediate site frames. In particular the chord action between consecutive tangential levels and the tangential plaquette actions at common height are exact even at a step in the boundary. One must include boundary links at every height incident to an interior plaquette. There are boundedly many such heights per base edge on each bank, by (2). Entirely fixed plaquettes give constant contributions. The formulas can be used on an interior rectangle of a chart, holding its collar fixed.

## A finite box for the leading coefficient

Take a base cube $B$ of $s$ sites in each direction. Use the full four-dimensional rectangular complex above it between two constant normal ends chosen a distance between $s$ and $C s$ beyond the two extremal graph heights. Use free boundaries, retaining the edges and plaquettes in the complex. For the unit quadratic form $\|d_4 A\|^2$ on one-forms, first put the normal components to zero by a linear site gradient. In the remaining tangential components the form is
$$
   \sum_{e,r}|A_{r+1}(e)-A_r(e)|^2+
                         \sum_{r}\|d_{\rm base} A_r\|^2 .
$$
Each sum is over available cells. Minimise over the intermediate variables at $l_e<r<u_e$. The matrix there is denoted by $D$. It is bounded below by $c m^{-2}$ by the one-dimensional Dirichlet inequality on each column of edges. Its entries have bounded range and bounded absolute row sums. Consequently its inverse entries are bounded by $C m^2 e^{-c\,{\rm dist}/m^2}$, by the geometric inverse series with a constant upper spectral bound.

Write the resulting boundary matrix as
$$
                   S_B=\begin{pmatrix}S_-&-T\\-T^*&S_+\end{pmatrix}.
$$
Here the boundary coordinates include the two whole banks in the rectangle. In $T$ only the bounded number of incident levels just described are active. The absolute row and column sums of $T$, with any fixed distance moment, are bounded by $P_K$, including with any principal restriction of the intermediate variables. This follows by the Schur formula and inverse decay. Also $\|S_B\|\le C$ since minimisation decreases the energy of the zero intermediate extension.

Let $d_\pm$ send a base vertex array to the initial minus terminal differences on the two boundary lists, copied at each available height. Joint gradients are null vectors, so
$$
       S_- d_-=T d_+,\qquad S_+d_+=T^* d_-,\qquad
       L=d_-^*T d_+=L^*,\quad
       (v,Lv)\ge c m^{-1}\|\partial v\|^2 .                       \tag{3}
$$
Here $\partial$ is the base edge difference. For the last inequality take zero lower data and upper data $d_+v$. Each radial column alone costs at least $|\partial_e v|^2/(u_e-l_e)$. The kernel of $S_B$ consists exactly of joint gradients, since a curl-free field in the box is a gradient. The kernel of $L$ consists of the constants.

For boundary arrays $a,b$ of one colour put
$$
 \begin{split}
  \phi_- &= L^+d_+^* T^*a,\qquad \phi_+=L^+d_-^* T b,\\
  T_\perp&=T-T d_+ L^+ d_-^*T,\\
  J_B(a,b)&=\min_v (a+d_-v,T(b+d_+v))\\
     &=(a,T_\perp b)-\tfrac14\|\phi_--\phi_+\|_L^2 .              \tag{4}
 \end{split}
$$
The inverse is on the mean-zero space and $\|v\|_L^2=(v,Lv)$. These identities follow by completing the square. In particular $T_\perp$ kills the gradients separately, on the corresponding sides. All the quadratic matrices in (4) act only on incident levels and have operator norm at most $P_K$, since (3) bounds $d_\pm (L^+)^{1/2}$ there. The formula for a change of the top alone will also be useful,
$$
 J_B(a,b)-J_B(a,b-d_+h)
       =\tfrac12\{(a,T d_+h)-(d_-h,T b)\}
                         +\tfrac14(h,Lh).                          \tag{5}
$$
In particular the change does not involve a long-range inverse.

### Trace on the finite box

Write $\mathcal P_B$ for the orthogonal projection onto curls of the full rectangular complex. The following are traces of quadratic forms against this projection. They will be used in the Wilson moment identity. When a tangential pair $a,b$ is read from the two banks of a radial primitive of the curl, (4) does not depend on its common gradient. Denote by $\tau_B$ the trace for $(a,T_\perp b)$ per base site and per colour. The trace for $J_B$ per base site and colour is
$$
                 \tau_B-\tfrac14(1-|B|^{-1}),\qquad
                  \tau_B\ge c(1+m)^{-C}.                          \tag{6}
$$

For the first equality the inverse of the curl form on one-forms modulo gradients pushes forward under curl to $\mathcal P_B$. In the tangential gauge its boundary contraction is the inverse Schur form modulo the joint gradients. Split the bank variables into their components orthogonal to the respective gradient spaces and gradient coordinates. The gradient difference after completing squares is $\phi_--\phi_+$ with form $L$ and is orthogonal in this energy to the remaining variables. Thus the trace of its squared $L$ norm is the number of base sites minus one. In the orthogonal representatives the remaining form has diagonal blocks $A_-,A_+$ and mixed block $-T_\perp$, by eliminating the relative gradient in (3). It is strictly positive and its diagonal blocks have norms at most $C$ by minimisation. The inverse block formula gives
$$
 |B|\tau_B=
 \operatorname{Tr}\left(T_\perp A_+^{-1} T_\perp^*
    (A_- -T_\perp A_+^{-1}T_\perp^*)^{-1}\right)
                        \ge c\|T_\perp\|_{\rm HS}^2 .              \tag{7}
$$
The Hilbert–Schmidt norm can be taken on the full boundary lists, since the omitted gradient directions are null on each side of this mixed block.

### A lower bound using the time direction

In this paragraph $P(m)$ denotes fixed powers of $1+m$ only. Use the singular vectors of the time difference on the free base interval, with singular values $p=2\sin(\pi k/(2s))$, $0\le k<s$. Vertex modes are the discrete cosines and edge modes the corresponding sines, omitting the edge mode for $k=0$. All restrictions to the banks respect the splitting because the heights are time independent. For $k>0$ identify the coefficient spaces across $k$ and evaluate their matrices continuously down to $p=0$, retaining the time edge coordinates in this evaluation. This is just substitution in the difference form, in which the time difference is multiplication by $p$ between the two types. The internal Dirichlet lower bound is uniform down to zero, so the matrices $T(p)$ and their first derivatives in $p$ have norms at most $P(m)$ by the inverse rule. The same holds for either gradient map restricted to the incident levels.

At zero the time edge block is decoupled from the other variables and is the mixed boundary matrix for the scalar difference energy in the two spatial base coordinates and $r$. Call this block $T_{00}(0)$. The constant lower and upper scalar data both one have zero energy. Taking them zero and one instead therefore gives energy
$\mathbf1^* T_{00}(0)\mathbf1\ge c s^2/m$
by the radial differences. Only $O(s^2)$ rows occur and the row tails beyond base distance $q$ are bounded by $P(m)e^{-c q/m^2}$. Keep $q$ a sufficiently large fixed power of $1+m$ so at least half the sum remains in absolute value. Cauchy–Schwarz on the at most $C s^2(1+q)^2$ retained entries gives
$$
                       \|T_{00}(0)\|_{\rm HS}\ge s/P(m).
$$
The time-to-time block of $T(p)$ differs by at most $P(m)s p$ in Hilbert–Schmidt norm.

For the correction in $T_\perp$ each factor $T(p)d_+(p)$ and $d_-^*(p)T(p)$, restricted to the exterior time edge argument, costs $P(m)p$ in operator norm, by decoupling at zero and the derivative bound. Also
$$
         \|L(p)^{-1}\|_{\rm HS}^2
              \le C m^2\sum_{i,j=0}^{s-1}
                   (p^2+c(i^2+j^2)/s^2)^{-2}
              \le C' m^2 s^2/p^2 ,
$$
by (3), the spatial cosine eigenvalues and $p\ge c/s$. Thus the correction costs at most $P(m) s p$ in this block. For $0<p\le c/P_1(m)$ with a sufficiently large fixed power $P_1$, half the lower bound persists. There are at least $c s/P_1(m)$ such modes at late cutoffs. Equations (7) and this sum prove (6). This argument does not use a normal translation symmetry of the two faces.

## Using the trace in the interacting Wilson integral

Work with the oriented logarithms $F$ of the plaquettes, scaled by $\sqrt\beta$ and transported to one root as in [the curvature estimate (3)–(5)](../04-Wilson-RG/YM4_RG_Curvature.md#concentration-for-a-family-of-quadratic-readings). We use its improved Hilbert–Schmidt estimate. The coefficient there is the infinite-lattice projection $\mathcal P=d_4\Delta_1^{-1}d_4^*$, restricted to the list of plaquettes. We first justify replacing this coefficient by $\mathcal P_B$ in (6). All the following comparisons are of deterministic trace coefficients.

### The boundary error of the rectangular box

Let $\Delta_{1,B}=d_4^*d_4+d_0d_0^*$ be the one-form Laplacian in the free rectangle, where $d_0$ is the site differential. For a plaquette array use the primitive $A=\Delta_{1,B}^{-1}d_4^* F$. Its curl is $\mathcal P_B F$. Put $E=\mathcal P_B-\mathcal P|_{\rm box}$. Then $0\le E\le1$: restrictions of full curls are curls in the box, and the restricted operator is a positive contraction.

For a plaquette $j$ at distance $L$ from the rectangular boundary,
$$
                 E_{jj}\le C(1+L)^{-4}.                          \tag{8}
$$
Here is a direct proof. On the cover the orthogonal part of a unit plaquette off the curls is $d_2^* \Delta_3^{-1}d_2 e_j$, where $d_2$ is the next differential and the subscript on the Laplacian denotes form degree. Cut the three-form primitive off between distances $L/3$ and $2L/3$, with differences bounded by $C/L$. The cost in norm of the resulting change in its codifferential is at most $C L^{-2}$. Indeed the primitive is bounded by $C(1+r)^{-3}$ and its differences by $C(1+r)^{-4}$ by the lattice Green estimates used in the curvature argument. The cut codifferential is supported in the box and is orthogonal to its curls. For vectors supported in the box, viewed by zero extension, the orthogonal complement of the box curls is a subspace of the orthogonal complement of the full curls. The loss of squared projection onto the smaller complement is consequently bounded by the squared approximation error. Use the trivial bound at bounded distances.

The rows of $\Delta_{1,B}^{-1} d_4^*$ have second norm bounded by $C$ and the operator norm is at most $C s$. In fact the square of a row norm is bounded by the corresponding diagonal of $\Delta_{1,B}^{-1}$. The product interval eigenvectors have supremum at most $C s^{-2}$, and the eigenvalues are bounded below by $c|k|^2/s^2$ with the zero vector omitted. This follows by using the vertex basis in the remaining directions and the edge basis in the direction of a one-form. After replacing the inverse by the first $n$ terms of its geometric series with constant upper spectral bound, the squared row error is bounded by
$$
          C s^{-4}\sum_{k\ne0}\frac{s^2}{|k|^2}
                          e^{-cn |k|^2/s^2}\le C/(1+n)
                \quad(1\le n\le s).
$$
The truncated row has range $O(n)$ and first norm at most $C(1+n)^2$. For an edge at distance $L$ from the rectangular boundary choose $n$ comparable to $\sqrt L$ with small constant, using the trivial bound for bounded $L$. By (8), the squared row norm of $\Delta_{1,B}^{-1}d_4^*E^{1/2}$ is bounded by $C(1+L)^{-1/2}$: the local part costs at most $C(1+n)^2(1+L)^{-2}$ in norm, and the tail uses $E\le1$.

Restore the radial primitive based at $l_y$ by adding a gradient using the normal sums from that level. On incident links this involves at most $C(1+m)$ terms in neighbouring columns. Call the resulting linear map to the two incident lists $J$. Each input occurs at most $P_K$ times. Hence
$$
 \|J\|\le P_K s,\quad \|J\|_{\rm HS}\le P_K s^{3/2},\qquad
                  \|J E^{1/2}\|_{\rm HS}^2\le P_K s^{5/2}.
$$
For the last inequality sum the preceding estimate in the three base coordinates. The normal ends have a spare distance $s$. The distance to the base boundary changes by at most a constant on the column terms. The trace error divided by $|B|$ for each matrix of (4) is at most $P_K s^{-1/2}$. The same argument works for the individual colour contractions of $T_\perp$.

### The common frame and the regular readings

One can use the linear lists $J F$ to estimate the true boundary logarithms in an adjusted frame. Initially choose a tree on the lower side, with paths of length $O(s)$ to the lower ends of the columns. For instance first go to a common normal level below all the lower heights in the rectangle, then use coordinate paths there. Extend along columns. This gives a radial gauge with common lower frames determined by observed data. Any edge loop of these paths fills with $O(s^2)$ plaquettes. Thus on the microscopic small-plaquette event every group link in this gauge is within $P_Ks^2/\sqrt\beta$ of identity, by multiplication of the transported plaquettes. The scaled logs $Z$ have zero normal component and satisfy
$$
       d_4 Z=F+O_\infty(P_K s^4/\sqrt\beta).
$$
Transport conventions for the plaquettes use these same paths. Since $J$ on the incident links has operator norm at most $P_K s$, applying $J$ to this error costs at most $P_K s^7/\sqrt\beta$ in second norm on the list. The radial primitives of $d_4 Z$ differ from $Z$ by a common base gradient. For the bound on its scalar primitive one can work on the whole rectangle: the one-form inverse has norm $C s$, the normal sums cost at most $C s$ in operator norm, and the final base primitive costs a further polynomial in $s$. More explicitly $\|Z\|_2\le P_K s^4$, the unrestricted pre-radial primitive on $d_4 Z$ has norm at most $P_Ks^5$, and the radial one at most $P_Ks^6$. Fix one base vertex and integrate the difference on paths of length $C s$, giving supremum bound $P_Ks^7$. Apply its site exponential divided by $\sqrt\beta$, with the sign matching the gradient. Its Taylor errors in the scaled logs are at most $P_Ks^{14}/\sqrt\beta$. Thus the actual adjusted boundary arrays agree with $J F$ up to an error negligible compared to $s^{-2}$. This adjustment will be used on the reference sample and then held fixed.

Denote the scaled adjusted boundary arrays by $a,b$ and use separate colour indices on them. On every specified cube except with probability $O_D(K^{-D})$ for every fixed $D$,
$$
 \begin{split}
 \|a\|_\infty+\|b\|_\infty&\le P_Ks^{1/500},\\
 |B|^{-1}(a^\alpha,T_\perp b^\gamma)
          &=\tau_B\delta_{\alpha\gamma}+O(s^{-1/5}),\\
 |B|^{-1}J_B([a,v],[b,v])
          &=c_{\rm ad}\big(\tau_B-\tfrac14(1-|B|^{-1})\big)|v|^2
                                 +O(s^{-1/5})|v|^2 .               \tag{9}
 \end{split}
$$
Sum colours for the last quadratic form. The Lie metric is the fixed Wilson metric, so the displayed Casimir is the one for the Ricci term. To check concentration, each normalised matrix on plaquettes has Hilbert–Schmidt norm at most $P_K s^{-1/2}$ by the two bounds on $J$ and the operator bounds in (4). Its entrywise first norm is at most $P_Ks^{7/2}$ by the $O(s^4)$ plaquette count and Cauchy–Schwarz. The error $\epsilon_K$ of (3) of the curvature estimate is at most $s^{-23}$ at late cutoffs. The improved (4) there, with fixed moments as high as needed, gives the two quadratic estimates by (6)–(8). For scalar constant directions it suffices to use a basis and its pairwise sums. Use (5) there for the individual rows. This is where the interacting measure and its multiscale control enter.

For simultaneous versions include the small-plaquette and frame bounds on fixed enlargements, all cubes needed there, and radial telescoping within the bank levels. The event that any particular required cube is irregular is a function of a fixed multiple of its box of size $s$. Rotations of the root preserve the conditions when stated in invariant norms. The [simultaneous patch estimate following (4)](../08-Currents-and-forces/YM4_Thin_Strip.md#local-readings-and-the-third-sample) applies to these events. Indeed translated or reflected lists of the deterministic heights satisfy the same estimates. The small comparison-cell proof uses the same $K^{1/80}$ box and the paths have length $O(s)$. A polynomial number of specified readings is allowed at a position, by increasing the moment orders. Thus for $k$ specified positions separated by more than $C K$, simultaneous irregularity costs at most $K^{-Dk}$ before bounded selection, with any prescribed $D$. The bound is on the initial Wilson law. For three samples conditionally independent given any of the observations below, assign each failure to a witnessing sample and retain the most frequent one as in the flat proof. Each one-sample marginal is unchanged.

## Conditional integrations on a chart

Allow, besides the two fully observed banks, a set $P$ of base vertices on which entire columns are observed. On edges with both endpoints in $P$ all intermediate tangential links are then observed as well. Within the working chart these pins are unions of coordinate half-spaces in the two spatial base directions. The time ranges extend beyond the working shells. We also allow arbitrary prescribed **quotient** column products on other sites. These latter pins fix no additional tangential variables.

Use a third sample, denoted by a star, with the same observations as the two samples being compared. For two regular samples on a patch, in the initial common frames the ratios $U_y U_y^{*-1}$ are constant up to $P_Ks^3/\sqrt\beta$: use a common fixed upper link on each edge, the two small upper logarithms and paths of length $C s$. Write $L_0$ for one of the ratios. The upper arrays in their original frames, in scaled logs, differ by action of $\operatorname{Ad} L_0$ plus a base gradient to error $P_K s^6/\sqrt\beta$. To see this, write the ratios as small left exponentials times $L_0$ and expand the upper-link relation. The logarithm of the small exponential gives the same site value at every incident height. Independent adjustments of the two frames likewise add only gradients to the stated accuracy, with the larger error $P_Ks^{14}/\sqrt\beta$ allowed. The lower links before adjustment are identical. Thus the middle line of (9), which kills the two gradients separately, gives
$$
                 \|\operatorname{Ad} L_0-1\|\le P_K s^{-1/5}.
$$
Here (6) supplies the inverse bound. The nearest central element is unique and agrees on overlapping regular patches. This applies on connected shells and their fixed buffers. At pins of full columns the ratio is identity.

Use the star adjustment in each cube as the fixed frame for both samples. After central alignment write the relative rotations in the chart as $\exp h_y$. Use the constants
$$
   \delta=s^{-1/6},\quad \lambda=s^{-1/8},\quad
   \rho=s^{1/100}/\sqrt\beta,\quad \xi=s^{-1/25}.
$$
On a regular pair $|h_y|=o(\delta)$ and $|\partial h|=o(\rho)$. For the latter, every incident upper link differs from its lower reference $V_{l_e}(e)$ by at most $P_K/\sqrt\beta$ by the normal plaquette telescoping. The scaled lower reference is bounded by $P_K s^{1/500}$ in the star frame. Expansion at equal rotations then gives the gradient bound and
$$
           b^{\rm sample}
              =b^*+\sqrt\beta\,d_+ h
                          +O_\infty(P_Ks^{-1/6+1/100}).           \tag{10}
$$
The plus sign uses initial minus terminal difference. More generally (10) holds on the chart wherever $|\partial h|\le C\rho$. Its Taylor error follows from $C\delta(\sqrt\beta\,|\partial h|+|b^*|)$ and the quadratic link error. No new rotation of the star bottom field is made.

For a unit Lie vector $v$ put
$$
   R_{B,v}(h)=|B|^{-1}\left(
    J_B([a^*,v],[b^*,v])-
    J_B([a^*,v],[b^*+\sqrt\beta\,d_+h,v])\right).
$$
For a regular pair $|R_{B,v}(h)|=o(\xi)$ by (9)–(10) and invariance of $J_B$ under a common gradient. In this comparison the adjusted frame of the sample and the fixed star frame differ by small site rotations of size at most $P_Ks^7/\sqrt\beta$ in the original common lower frame. The scaled Taylor error of their gradient replacement has already been allowed in (9). By (5), $R_{B,v}$ is convex quadratic plus linear in the differences of $h$ in the star frame. Its quadratic matrix on the scaled differences has absolute row and column sums at most $P_K/|B|$, and its linear coefficient per scaled difference is at most $P_Ks^{1/500}/|B|$ by the row and column bounds on $T$.

Use **all translates** of the base cubes, rather than differentiating a weighted gradient identity. Use the [success penalty (7)](../08-Currents-and-forces/YM4_Thin_Strip.md#smooth-restrictions-of-the-angular-density) with the following precise replacements. In the smooth maximum use
$$
     R_{B,v}(h)+\frac{s^{-1/10}\beta}{|B|}
                 \sum_{e\in E_B}|\partial h(e)|^2
                   +\frac{s^{7/50}}{|B|}\sum_{y\in I_B}|h_y|^2 .
$$
Here $I_B$ is a fixed enlargement containing $B$ with an $s$ margin, $E_B$ its edges. Include the corresponding edge penalties and use the same further enlargement for their site average. The angular integration uses product geodesic balls of radius $\delta$ about the aligned star, the pinned quotients taking their common lift there. The smooth maximum uses the same $s^{-1/3}$ net and parameter $s^{1/5}$. Call a cube accurate under the two conditions of that proof, edge parameters at most one throughout the enlargement and smooth maximum at most $2\xi$. The penalty is zero on regular samples by (10) and the preceding bound on $R_{B,v}$.

For clarity the differentiated bounds (8)–(11) of that calculation continue to apply. The Hessian in linear coordinates of the quadratic part of $R$ is nonnegative by (3),(5). Where the edge conditions hold, its whole first derivative per scaled edge, including the linear part, is at most $P_Ks^{1/100}/|B|$. In the product group metric the possible negative term therefore costs
$$
  \frac{P_Ks^{1/100}\sqrt\beta}{|B|}
     \sum_{ij\in E_B}\big(\rho(|w_i|^2+|w_j|^2)
             +\delta|\dot h_i-\dot h_j|(|w_i|+|w_j|)\big)
$$
for geodesic velocity $w$. The edge square term absorbs the derivative differences, and the remaining site coefficient is at most $P_Ks^{2/100}(1+\delta^2 s^{1/10})$, smaller than $s^{7/50}/2$. Thus on accurate cubes the penalty has nonnegative Hessian. On inaccurate ones the penalty of that cube has Hessian at least $K^4\sum_{I_B}|w|^2$ by the same edge bound (9) and smooth maximum argument. On the full balls the absolute row bound with a distance moment is still at most $K^{18}$ for the summed penalties. The estimates there before summing over cubes allow $P_K K^{15}$ even charging $O(s^3)$ edges, $O(s^3)$ sites per row and range $O(s)$, and the additional multiplicity is $O(s^3)$. We use unweighted penalties for the success probabilities.

### The tangential variables and angular Hessian

Integrate the free tangential variables on a region containing the angular middle and all required fixed buffers, on the balls
$V_r(e)=\exp(z_r(e)) V_{l_e}(e)$, $|z_r(e)|\le\lambda$.
Require fixed neighbours in the buffers to be within $\delta$ of their references, with the same aligned angular conditions there. The fixed columns in $P$ use their common values. The tangential Hessian is bounded below by $c\beta/m^2$, including under interpolation of the two separated ends. Indeed its leading term is $\beta D$ with the principal restriction on held variables, and the perturbation has row sums $O(\beta\lambda+1)$ in the local frames. All fields in these balls are within $C\lambda$ of the identity in such frames, and the tangential gradient at zero has components bounded by $C\beta\delta$.

Let $W$ denote minus the log of this integral. Use the [tangential integration and boundary flux proof](../08-Currents-and-forces/YM4_Thin_Strip.md#tangential-integration-uniformly-in-the-angular-chart). The weighted moment estimate there uses only the Dirichlet bound, the force at zero and finite range. The sum of weights with exponent a small constant times $m^{-2}$ is bounded by $P_K$. Its arbitrary moment estimate and $\delta/\lambda=s^{-1/24}$ make all the one-ball boundary fluxes negligible to arbitrary inverse power. In the mixed Ward identity the rotations are now applied on every incident level in each bank. The simultaneous site change leaves every held tangential edge fixed since the velocity vanishes on $P$. With $D_\pm w=w_y-\operatorname{Ad}_{V_r(e)}w_z$ on the corresponding lists this gives
$$
              \nabla^2 W(w,w)= (D_-w,K_{\rm mix}D_+w)
                                      +O_D(K^{-D})\|w\|^2 .       \tag{11}
$$
On the right $K_{\rm mix}$ is the covariance of the two endpoint forces. No plaquette meets both banks, and interior rotation produces only the negligible flux in the mixed derivative as in (12) of the flat proof.

For use away from the base boundary of a cube, in the local frame $K_{\rm mix}/\beta$ agrees with the free-cube $T$ up to $O(P_K\lambda)$ in row and column sums, provided the cube uses the corresponding principal restriction and a boundary margin of $\lfloor\sqrt s\rfloor$. More explicitly, the comparison is on rows this far inside with columns in the working frame and on the transposed list. To verify it let $D_{i-},D_{i+}$ be the two interior-to-bank blocks of the full flat quadratic matrix. The analogue of the conditional integration by parts in (13) of the flat proof for the centred scaled link variables and the scaled upper force has interior operator $D$ and right side the incident block $D_{i+}$ up to force sign. Each nonlinear centred force remainder paired with the other scaled force costs $O(P_K\lambda)$ by the derivative bound $C\sqrt\beta\,\lambda$ in unscaled coordinates and the tangential Poincaré estimate. Integrating the differentiated force gives the same error and the preceding boundary flux. Frozen variables give constants in the linearised force, removed by centring. Solve on an enlarged patch by exponential inverse decay and apply the lower force block. The resulting leading matrix is $D_{i-}^*D^{-1}D_{i+}=T$ with **all** incident levels. Restricting the inverse to the cube costs $K^C e^{-c\sqrt s/m^2}$ on interior entries by its inverse identity. Exponential covariance decay as in (13) there gives absolute row and column sums at most $P_K$ after division by $\beta$. Truncate at distance $C m^2(1+\log K)^2$ for the entrywise error. This proves the stated summed comparison. All these estimates use the finite Wilson Hessian and normalized integral.

### Averaging the cubes

In (11) assign each first-index contribution to the base starting vertex. For each translate of $B$ meeting the angular middle sum the contributions starting in $B$, then average these **sums** with weight $s^{-3}$. All velocities outside the middle vanish. Write $G_J^2=\beta\sum_{e\in J}|D_{\rm ref}w(e)|^2$ using the actual lower link at $l_e$, and $V_J^2=\sum_{y\in J}|w_y|^2$ in site norms. Use subscripts $*$ for the fixed enlargement and $\partial B$ for a $C\sqrt s$-thickened base boundary on both sides.

In each accurate cube replace the sum by the free-cube form on its internal base edges. The cost in absolute value is at most
$$
       P_K\{\lambda(G_*^2+s^{2/100}V_*^2)
                  +G_{\partial B}^2+s^{2/100}V_{\partial B}^2\}
                       +O_D(K^{-D})\|w\|^2 .                     \tag{12}
$$
This follows from (11), the summed comparison, and the bound on both endpoint differences by the reference difference plus $P_Ks^{1/100}\beta^{-1/2}$ times the terminal site norm. For first indices near a cube side keep the row and column bounds, extending the boundary strip by another $\sqrt s$ and using the exponential tail outside it. This includes edges whose terminal point is outside. All counts of working cubes in a shell are polynomial.

For an accurate cube away from the held columns, in its common star frame set $X=\sqrt\beta\,\partial w$ on the base edges. Let $R_\pm X$ copy that edge array onto the two incident lists. In the two scaled endpoint differences the linear terms besides $R_\pm X$ are, up to a common sign,
$$
                  [a^*,\bar w],\qquad
                  [b^*+\sqrt\beta\,d_+h,\bar w] ,
$$
where $\bar w$ is the base average of $w$ on $B$. The squared error from replacement of $w$ by this average is at most $P_K s^{2+2/100}\beta^{-1}\|X\|^2$, by the cube Poincaré bound. The other errors have norm at most $P_Ks^{-1/6+1/100}V_*$ by (10) and the link Taylor expansion. By the row and column bounds their pairing errors cost at most $P_K s^{-1/8}(G_*^2+s^{2/100}V_*^2)$. Here $\|X\|^2\le C G_*^2+P_Ks^{2/500} V_*^2$ and conversely on the internal edges.

Minimise the principal expression over this **true base gradient** by (4). By (9) and accuracy, its lower bound is
$$
   \big(c_{\rm ad}(\tau_B-\tfrac14(1-|B|^{-1}))-C\xi\big)
                                               |B|\,|\bar w|^2.
$$
Indeed the penalty bounds the decrease of $J_B$ by $3\xi |B|$ on the whole unit sphere after interpolation from the net, since the interpolation loss is $P_Ks^{-1/3+2/100}$. Replacing $|B||\bar w|^2$ by $V_B^2$ costs at most $P_K s^2\beta^{-1}\|X\|^2$. Keep also a fraction $s^{-1/12}$ of the principal expression before minimising. For that fraction use (3) and Young's inequality, giving a retained $c s^{-1/12}m^{-1}\|X\|^2$ at cost at most $P_K s^{-1/12+2/100}V_B^2$ before the preceding approximation errors. Consequently up to (12) and the Taylor errors, the lower bound includes a positive gradient term $c s^{-1/12}m^{-1}G_B^2$ on internal edges and a site term
$$
                      (-c_{\rm ad}/4+c/P(m)-C\xi
                         -P_Ks^{-1/12+2/100}) V_B^2 .            \tag{13}
$$
No derivative of a partition function has been applied to a gradient of size $\sqrt\beta$.

For accurate cubes within $C s$ of a held column use just (3) on the principal restriction with velocities zero at the held sites. Indeed the joint gradient still gives zero energy on the held edges and the same one-dimensional bound applies to every remaining edge. This gives $c m^{-1}G_B^2-P_Ks^{2/100}V_*^2$ up to (12). The total of these negative site terms after averaging is bounded by $P_Ks^{2/100+4}\beta^{-1}G_{\rm all}^2$. To see it, every contributing site is within $C's$ steps of a pinned vertex and one can sum the transported reference differences to that pin, stopping at a zero velocity if met earlier. Each edge can be used by at most $C s^3$ starting sites. This also pays for any missing site lower bound there.

On inaccurate cubes the row and column bounds give crude cost $P_K\beta V_*^2$ up to negligible tails. Their penalties dominate this and the omitted gradient and site contributions. To sum, each internal edge belongs to $s^3-O(s^2)$ cubes and each site to $s^3$. The enlarged sets have bounded multiplicity after division by $s^3$, and the boundary strips cost $O(s^{-1/2})$ by counting translates. Thus (12), the Taylor errors and the pin loss are absorbed by the retained gradients and an $o(1/P(m))$ site loss. All the negative powers used here dominate the fixed $P_K$ losses. The group Ricci form is $c_{\rm ad}/4$ at every free site. We obtain uniformly on the whole product of angular balls, for the negative log integral plus the penalty,
$$
                 \operatorname{Ric}+\nabla^2(W+P_{\rm pen})
                                      \ge c(1+m)^{-C}\,1 .         \tag{14}
$$
This lower bound is pointwise on the success integration. An averaged lower bound on the unrestricted Hessian would not have sufficed.

## Conditional exchange with the two stepped faces

We give the passage from (14) to the observation, including the handling of hard pins. The estimates use only the chart about the changing variable. Suppose a base cube of radius $2K^{24}$ and its margins is available about that variable. All bank data used in it are held. The base time range in the cube is disjoint from the distant packet and the selectors. Write $\pi$ for the centre quotient.

With any subset of the other $\pi U$ fixed, and the prescribed full columns on $P$, the conditional joint law of $\pi U_y$ and $F$ differs from their conditional product in averaged total variation by $O_D(e^{-D K})$ for every fixed $D$. Use [the exchange integral at (17)–(18)](../08-Currents-and-forces/YM4_Thin_Strip.md#exchange-of-two-samples) with the following bounds and domains.

* Take $K$ disjoint cubical shells in the base with thickness and gaps $10K^{22}$ and angular middle of thickness $2K^{22}$. Include the fixed multiples of $s$ for all cubes, the wider tangential integration, and the remaining margins in the shells. All normal transports are inside the available chart. The normal positions of the faces can vary in the base. Crossing from one base edge to a neighbour changes an incident height by a bounded amount and no interaction crosses a gap of more than a fixed number of base sites.
* Use exactly the success probabilities of that proof with the present regularity, common star, lower references and penalties. In particular choose the constant central alignments on fixed buffers. Test the balls through the middle and multiply by $\exp(-P_{\rm pen}^{(1)}-P_{\rm pen}^{(2)})$. On the three regular events throughout the enlargements the success probability is one. The simultaneous estimate following (9), summed over at most a polynomial number of witnesses per shell, bounds the all-failure probability by $O_D(e^{-DK})$ for every $D$. The number of overlapping cubes does not affect this conclusion since the witnesses for different shells are separated.
* Fix the star and the two choices at each end on success. Each of the four effective potentials has (14) on the same product of balls. Interpolation by bilinear weights preserves the bound. The weighted Neumann argument of (17) there with site weights $\exp(K^{-20}d_y)$ loses at most $C K^{-2}$ by the penalty row estimate and the exponentially summable angular Hessian rows from the tangential covariance estimate. These use the bounded number of incident levels at each edge for differentiating the endpoint. The loss is $o((1+m)^{-C})$. Thus the interpolated angular covariances between the two separated end changes cost $K^C e^{-cK^2}$. The changes of the gradients have exponential tails of range $O(m^2)$ beyond the buffers, by the same tangential covariance applied to the local endpoint derivatives. The direct mixed difference of the four tangential log integrals costs $K^C e^{-c K^{22}/m^2}$ by interpolating the two changes before tangential integration. The penalties have no direct mixed change. Integrating the log derivative twice gives the bound $K^C e^{-cK^2}$ on the log ratio of the two products of middle masses.
* A full column pin in the interior to be exchanged has a path of such pins through the aligning shell. Indeed locally these pins are unions of base coordinate half-spaces extending beyond the cube. A full pin on the shell forces identity alignment because the star has that same value. If no such pin occurs in the shell, none can be affected in its interior. Multiplying every inner $U$ by the one chosen central element preserves the quotient pins and all inner action terms, since every fixed upper link uses just $U_y$ and $U_z^{-1}$. This applies at every incident upper height. All lower data stay fixed. On exchanging the inner data in aligned coordinates and restoring the conventions, previous failure factors are interchanged or unchanged in product. Their conditions and penalties depend on the alignments relative to the star and are invariant under this constant change. The radial Haar factors and the counting masses on quotient fibres are preserved. These are the only global uses of the orientation of the banks.

Apply the resulting comparison to an arbitrary bounded table of the held data, $F$ and $\pi U_y$. The first sample keeps its $F$ and gets the other sample's quotient product. Use first-success weights, conditional on the common observations, and the all-failure estimate just proved. This gives the stated conditional variation bound without any conditioning on a prescribed regularity event of either sample.

For a set of target columns first include the quotient products in a base enlargement by $2K^6$, in arbitrary order. Use the conditional estimate with all earlier quotient pins. Then include the intermediate $V_r(e)$ needed in the target with arbitrary predecessors from that list. For these additions one uses the tangential integration alone, as in [the full-section argument](../08-Currents-and-forces/YM4_Thin_Strip.md#the-full-section). Here are the changes for the nonconstant endpoints. On a passing tangential shell the two copies of any upper $V_r(e)$ are equal. They can differ only by a central factor at the two sites; at each incident height both are close to the common lower reference. Thus the central factors agree along base edges and are constant on the connected shell. The full pin convention is the one above. Arbitrary additional fixed tangential coordinates leave the radial Dirichlet estimate valid by principal restriction. Use $K$ separated shells of thickness of order $K^{3/2}$ within the quotient buffer. For example require each intermediate tangential field and each incident upper field to be within $c/m^4$ of its common lower reference on the shell and its fixed margins, with $c$ sufficiently small. These conditions follow from all the original relevant plaquette distances to identity being at most $c'/m^5$ by radial telescoping. The fixed step in their heights changes only the constant. The microscopic simultaneous plaquette bound of the tangential exchange gives all-failure probability at most $\exp(-c K^2/m^{10}+O(K\log K))$; the choices of witness, heights and samples cost at most $O(K\log K)$ in the exponent. The Hessian lower bound on the tangential balls persists and the mixed end cost is $K^C e^{-cK^{3/2}/m^2}$. Both errors are $O_D(e^{-DK})$ at the allowed $m$. Thus the same conditional variation bound holds at every addition. This argument allows the quotient pins in the buffer to be present throughout the second order.

The chain rule in variation, replacing the last conditional first, now gives an $o(1)$ error for the joint observation of all these quantities with $F$, compared with independence at the original held data. The count is at most $\exp(C K)$ at fixed period. Recover the quotient of every target link from these variables and the independent site frames on unheld vertices. The frames have product Haar law given the radial invariants by the triangular change of variables, since rotations of these vertices fix all the original held data and do not act on the remote packet or selectors. The original upper and lower bank transports are already known. Only the quotient of $U$ is needed to restore original quotient links. This proves the chart assertion for arbitrary joint functions of the new data.

## Joining the charts

Use signed directions in the order
$$
                e_1,\ e_2,\ e_3,\ -e_1,\ -e_2,\ -e_3 .
$$
In a direction $n$ call $n\cdot x\ge a$ the corresponding cap, used only in a fixed neighbourhood of the sphere. Use thresholds near $R/2$. The signed coordinate at the final cover can always be chosen at least $|x|/\sqrt3$, so the strict covering margin is positive. In each new cap use $r$ in its signed coordinate direction. On a neighbourhood where the relevant sphere height exceeds $R/3$ the lower and upper spatial radii give integer graph heights (2) by rounding, since the derivative of the normal coordinate of the radial distance is bounded below. The chart extends by much more than $K^{24}$ sites in the required base directions. Only the chosen branch of the sphere occurs in this integration.

We specify the margins to avoid assuming a simultaneous pin prescription in different coordinate systems. Take $b_0$ a sufficiently large **fixed** integer, covering the local fillings of [the centre exchange](../06-Spatial-reconstruction/YM4_Centre_Exchange.md#exchange-at-fixed-cutoff), the minimal thickness required in (2), and a spare cubical margin. At stage $j=0,\ldots,6$ use a raw observation $D_j$ induced on the vertices of both banks of half-width
$m_j h=(m+(j+1)C_0 b_0)h$
together with the first $j$ caps through the missing region, all at threshold
$a_j=R/2+(j+1)C_0 b_0 h$. Use a common time width in lattice units
$\lfloor K^{26}/2\rfloor-4j K^{25}$, rounded down. Here $C_0$ is a sufficiently large fixed constant. At each step the old banks and caps are shrunk slightly, in addition to including the new cap. This will allow passage back to raw links without retaining an unknown relative rotation.

At the step from $j-1$ to $j$ first keep $D_{j-1}$ entire. Attach the quotient of the new cap, with the old bank widths, threshold $a_{j-1}$, and time width that of $D_{j-1}$ minus $2K^{25}$. Include all incident edges required for the induced graph of the union, using a bounded extra margin in the new chart. Denote the combined **quotient** observation, including the quotient of the old data, by $Q_j$. The chart argument gives
$$
       \|P_{D_{j-1},Q_j} F-P_{D_{j-1}}F\|_2=o(1).                \tag{15}
$$
Indeed, on the new chart every previous cap with a different axis is a coordinate half-space in the base. A previous opposite cap on this axis is absent from the neighbourhood. An old cap therefore holds whole columns, and holds every intermediate tangential coordinate precisely when both base vertices are in the previously included union. For edges incident to a free column the old banks already prescribe the coordinates outside the intermediate lists. If only part of a column is needed for the new observation, include its whole quotient first and then forget the excess. The angular buffer and its $2K^{24}$ safety distance fit in the old time range. Formula (15) follows by testing the variation estimate against bounded tables and then the bounded conditional difference itself.

### The central lifts between stages

Raw $D_j$ with its fixed filling margins lies in the domain of $Q_j$. This follows from the successive spatial and time margins and the bounded change of the defining functions across one lattice cell. All flat central changes needed on $D_j$ after the exchange extend from the ambient torus and site gauges. For clarity it suffices that the relative cochain be closed on a **fixed enlargement** of the induced graph. This avoids making a topological assertion about a particular digitisation.

Indeed take an open continuous enlargement of the banks and caps by several lattice units, still inside the fixed filling margins. Take the product with its enlarged time interval. In the spatial chart the union is the exterior of a slightly larger closed ball together with the inner open ball and the selected open caps, each truncated at a radius a little beyond the exterior threshold. For the inner ball and truncated caps use the cover by these convex sets. Every nonempty intersection of caps meets the inner ball: there is no opposite pair in it, and $\sqrt3(R/2+o(1))<R-o(1)$. Hence this union is simply connected, for example by adjoining each convex cap with connected intersection with the previous union. The intersection with the exterior is connected as soon as a cap occurs. Each outer cap part is connected and two caps in different axes overlap there. The chosen order keeps their adjacency graph connected. Thus the first homology of the joined region is generated by the three ambient spatial periods of the exterior. With no cap, the two components instead have the inner ball and exterior homologies separately. A time interval adds no period. These statements are made on a period containing the entire construction strictly in the spatial chart near the sphere. Every lattice path in the target and every continuous homology used for it lies in the complex of closed mesh cells meeting the chosen open region, which fits in the spare enlargement. A closed cochain there has zero periods after subtracting an ambient flat change matching the three coordinate periods. On the target graph what remains is a site coboundary, using independent constants on different components if needed.

Now apply [the two-copy argument (2)](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides) at fixed $Q_j$, **without holding the old raw lifts**. On the simultaneous sparseness event exchange all relative defect components incident to the target and its topological enlargement. Their fillings fit by the choice of $b_0$. After this exchange the residual difference on $D_j$ is flat on the required enlargement. The preceding paragraph allows the same averaging over flat twists and site gauges as in (2). They preserve $F$, the selectors and the quotient observations. The exceptional probability tends to zero at fixed period and selection bounds. Hence
$$
              \|P_{Q_j,D_j}F-P_{Q_j}F\|_2=o(1).
$$
Use the same argument for $D_0$ and the original quotient observation $S$. The projection norm comparison and (15) give
$$
       \|P_{D_j}F\|_2\le\|P_{D_{j-1}}F\|_2+o(1),\qquad
       \|P_{D_0}F\|_2\le\|P_S F\|_2+o(1).
$$
After the sixth step $D_6$ includes the whole zero row. Consequently $\|f_K\|_2\le\|P_S F\|_2+o(1)$. The [short interval comparison on the original transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) gives $\|P_S F-P_S f_K\|_2=o(1)$ since the time width $K^{26}h$ tends to zero. Pythagoras proves (1). The proof does not remove the time margin or identify $S$ with the physical sharp measurements.
