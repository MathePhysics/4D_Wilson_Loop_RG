# A single polynomial probe for a finite family of nearby fields

The question here is whether one polynomial at a point just beyond an insertion can prescribe the product with that insertion. We ask for a **single choice of the probe**, common to every row of a fixed finite family of fields. The target is separately prescribed for each row.

The free interpolation in Sections 2–3 uses the Maxwell covariance and the full invariant jet spaces of [P](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L190). The transfer to Yang–Mills in Sections 4–6 is conditional on the fixed-order estimates specified in Section 1. In particular it uses the proposed longer-period comparison of [the margin argument](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval). It does not assume the four-point saturation identity. The application at **fixed distinct positions** is in [the separation note](OPE_FINITE_SEPARATION.md).

## 1. Statement and inputs

Use a common periodic infinite-volume limit, $u=1$, time direction $e=e_0$, reflection at zero and the positive half. Let $\mathscr P_a$ denote the full finite space through engineering weight $a$, including the constant. Use the simultaneous continuum fields of P with its equation convention, keeping total derivatives. Write $V_a(t)$ for the span of their single-field vectors at $te$ and $P_a(t)$ for its orthogonal projection. A vector of $I$ states has the direct sum Hilbert norm, and the projections and time translations act componentwise. Let $T(h)=e^{-hH}$ denote the positive time translation.

**Proposed conclusion.** Fix $b>0$, a basis $A_1,\ldots,A_I$ of $\mathscr P_a$, a target bound $d$ and a required power $P>0$. For any tuple $w=(w_1,\ldots,w_I)\in V_d(b)^I$, there is a finite weight bound $c$ and for every sufficiently large $q$ a polynomial $C_q(w)\in\mathscr P_c$, linear in $w$, such that for $r=L^{-q}$,
$$
 \boxed{\displaystyle
 \left\|\left([A_i(be) C_q(w)((b+r)e)]-w_i\right)_{i=1}^I\right\|
                 \leq C r^P\|w\|\; .}
 \tag{1}
$$
The constant, starting scale and bound $c$ may depend on $a,d,b,P$. The probe coefficients need not be bounded in a microscopic stencil norm. The product always has a positive point separation. The assertion also holds for an independent subfamily by completing it to a basis and prescribing zero in the other rows.

For example, if $A_1=1$ one may prescribe $w_1=0$ and a nonzero vector in another row. Then the probe alone tends to zero in the reflected norm while its product at gap $r$ has a nonzero limit. This is consistent with bounded interval operators at **fixed** positive margins. The margin between the two insertions is being removed.

The inputs to the transfer are as follows.

* Use the joint limit for **aligned pure points** and the rows $Z_q^{[d]}$ of [the short-distance calculation](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). For a time varying through a compact interval in scaling units use its [two-point continuity argument](OPE_UV_MOMENTS.md#7-removing-the-rounding-for-point-fields). The argument below can also use the single-vector semigroup bound for this interpolation. No moving mixed contour calculation enters.
* For each **fixed finite** list of input pairs and output rows use the comparison of squared reflected norms with the exact finite-grid Gaussian expressions to $O(p^{-\eta})$ at integers $1\leq s\leq p^{\delta_1}$, where $p=q+O(\log\log q)$. This is [Section 2 of the margin argument](OPE_MARGIN_TRANSFER.md#2-comparing-with-the-last-gaussian-on-a-longer-time-interval). Its positive exponents may depend on the finite list.
* Use [equation (11) of the same argument](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) for the individual input pairs. The power of $q$ there must be independent of the later auxiliary output bound. The constants and the starting index at that auxiliary bound can depend arbitrarily on it. This is the point at which the fixed-order fusion estimates are required.

We use no lower bound for arbitrary linear combinations in the ultraviolet projection note. We will prove the required one for the particular probe columns below.

## 2. Prescribing the two readings of a single free leg

Use one colour for the spacetime calculation. Work at the two points $0,e$ in scaling coordinates. Denote the linear forms on independent Maxwell jets of weight through $a$ at zero by $J_a$. A curvature component followed by $j$ derivatives has weight $2+j$. The spaces are taken after imposing the linear Maxwell relations. For the zero and unit weight bounds the space of linear forms is zero. Write $J_\infty(e)$ for the union of these spaces at the probe point.

Let $U_d$ be the space of polynomial Maxwell curvatures about zero through weight $d$. Thus $J_d=U_d^*$ in the coefficient convention of P. For $l\in J_\infty(e)$ there are two linear readings,
$$
 k_l(v)=\langle v(0)\,l(e)\rangle_{\rm f}\quad(v\in J_a)\;,\qquad
 h_l(F)=l(F)(e)\quad(F\in U_d)\; .
 \tag{2}
$$
The first is the separated bilinear contraction using [the curvature covariance](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1483). The second evaluates a regular polynomial field, including its derivatives at $e$. In particular it includes the translation of the background.

**Lemma.** The map $l\mapsto(k_l,h_l)$ onto $J_a^*\oplus J_d$ is surjective. For fixed $a,d$ a finite maximum derivative order suffices.

**Proof.** A real functional annihilating the image is given by $v\in J_a$ and $F\in U_d$. Define the two-form $K_v(x)$ by contracting the leg $v$ at zero with an undifferentiated curvature at $x$. The annihilation says that every jet of $K_v+F$ vanishes at $e$. Both terms solve Maxwell's equations away from zero, so the quotient by the linear equations has removed no derivative test needed in this assertion. Real analyticity implies $K_v(x)+F(x)=0$ on $\mathbb R^4\setminus\{0\}$. The differentiated covariance decays at infinity. A polynomial with that decay is zero, so $F=0$ and $K_v=0$ off zero. Differentiate the second argument against the reflected label of $v$ at a positive separation. The resulting free norm is zero, whence $v=0$ by [P, lines 1919–1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1919). The target is finite dimensional. A finite list of preimages of a basis proves the last assertion. $\square$

There is an explicit crude order bound. For a derivative of order $j$ at zero, $K_v$ has denominator $(x\cdot x)^{3+j}$ with homogeneous numerator of degree $2+j$. This follows by differentiating the Newton kernel twice and then $j$ more times. Put $u=\max(0,a-2)$ and $v_0=\max(0,d-2)$. After multiplication by $(x\cdot x)^{3+u}$ the numerator of $K_v+F$ has degree at most $6+2u+v_0$. Vanishing through this many derivatives at $e$ makes the polynomial identically zero. The multiplier does not vanish at $e$. It suffices therefore to use probe legs of weight at most
$$
 c_1=8+2\max(0,a-2)+\max(0,d-2)\; .
 \tag{3}
$$
This is an upper bound on the free leg order only, without a bound on the inverse matrix norm. Extend each choice to all colours by the same spacetime map and the invariant metric. These choices commute with the simultaneous colour action.

## 3. The free map onto all the rows

For invariant normal polynomials $A$ at zero and $C$ at $e$ define $\mathcal F_d(A,C)$ by performing all partial contractions between the two vertices, evaluating the remaining legs on the **same** regular polynomial Maxwell field at their own positions, and keeping total weight through $d$ about zero. There are no contractions within either normal product. This is a linear map of $C$ into $\operatorname{Hom}(\mathscr P_a,\mathscr P_d)$ using the two sets of free coordinates. The reading is a Taylor reading on polynomial solutions. It differs from orthogonal projection at finite reflection margin.

**Proposition.** As $C$ runs through a finite space of invariant normal polynomials the map $C\mapsto\mathcal F_d(\,\cdot\,,C)$ is onto. A sufficient bound on the probe weight is
$$
 c=\big(\lfloor a/2\rfloor+\lfloor d/2\rfloor\big)c_1\; .
 \tag{4}
$$

**Proof.** Choose a basis of $\mathscr P_a$ homogeneous in ordinary degree. For each elementary variable of its jet space first choose a probe leg whose cross contraction is the corresponding dual coordinate and whose regular reading is zero, by (2). Independently choose probe legs with zero cross contractions and assigned regular readings spanning $J_d$. Use those two choices in different places of **one** normal product.

Write $u$ for the vector of jet coordinates at zero. For a dual symmetric tensor $\lambda$ of order $k$ in those coordinates and $B\in\mathscr P_d$, take the product of the first kind of probe legs contracted by $\lambda$ and the second kind combined according to $B$. The first $k$ legs must contract with $A$, since their regular readings vanish through $d$. The second kind cannot contract with $A$. Consequently the resulting map is
$$
       A\longmapsto R_{\leq d}\big((\lambda\cdot\partial_u^k A)(u)\,
                                                    B(u)\big)\; .
 \tag{5}
$$
Here the $k$ labelled derivatives count ordered choices of the contracted legs. If the desired functional on degree $k$ uses the Taylor convention, include the factor $1/k!$ in $\lambda$. This avoids a second multiplicity from Wick symmetrisation.

Every functional on the invariant degree-$k$ subspace extends to an invariant dual tensor by extending linearly and averaging over the compact colour group. The two lift maps are equivariant. Thus the entire probe is an invariant polynomial and (5) is an identity of invariant readings. It is zero on degrees below $k$ and prescribes an arbitrary functional times $B$ on degree $k$. Use linear combinations of such probes first for degree zero, then degree one, then successive ordinary degrees. Corrections at the current degree do not affect the earlier ones. This gives every map, including the independent assignment of all rows. There are at most $\lfloor a/2\rfloor$ contracted and $\lfloor d/2\rfloor$ regular legs in any summand. Equation (3) gives (4). $\square$

For the lower weights the empty product serves as the constant. Terms vanishing by the Yang–Mills equation convention have already been removed in passing to P's independent coordinate polynomials. The nonlinear relation to the physical stencils is used only through their scale-dependent bases in Section 4.

## 4. Constructing the comparison at a growing margin

Let $m\geq d$ be a fixed integer, to be chosen at the end. In (3)–(5) use $m$ for the target bound in place of $d$. Choose the basis $A_i^0$ of the free coordinate polynomials through $a$ homogeneous in both grades, and a basis $B_j^0$ through $m$. Write $J=\dim\mathscr P_m$. By Section 3 choose $IJ$ probe polynomials $C_\alpha^0$ with
$$
 \mathcal F_m(A_i^0,C_{(k,j)}^0)=\delta_{ik} B_j^0\; .
 \tag{6}
$$
Write $A_{i,q},B_{j,q},C_{\alpha,q}$ for their scaling rows in the three fixed full columns of bounds $a,m,c$ with $c$ from (4) at $m$. Use one column per bound, including its lower-weight elements, as in [the definition of the scaling rows](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop). An inhomogeneous probe is taken linearly in that column. These are genuine finite linear combinations of the physical fields at each $q$.

For $s\geq1$ define maps from $\mathbb C^{IJ}$ into $\mathcal H^I$ by
$$
 \begin{aligned}
 (\mathcal B_q(s)z)_i
    &=\sum_\alpha z_\alpha
                 [A_{i,q}(sr e)\,C_{\alpha,q}((s+1)r e)]\;,\\
 (\mathcal U_q(s)z)_i&=\sum_j z_{ij}[B_{j,q}(sr e)]\; .
 \end{aligned}
$$
Both maps are translated by the same heat semigroup as $s$ increases, with heat time $r$ times the increment.

We claim that at an integer $s_*=\lfloor q^\delta\rfloor$, for some $\delta>0$, there is a square numerical matrix $L_q\to I$ such that
$$
 \|\mathcal B_q(s_*)-\mathcal U_q(s_*)L_q\|\leq C s_*^{-m-1}\;,\qquad
 \|\mathcal U_q(s_*)z\|\geq c_m s_*^{-m}\|z\|\; .
 \tag{7}
$$
We explain both estimates because convergence of moments at a fixed multiple of the input separation alone is insufficient here.

**The trial matrix.** In [the construction of the Gaussian reading](OPE_MARGIN_TRANSFER.md#4-a-fixed-number-of-output-fields-at-the-intermediate-scales) perform the partial pairings on the fine comparison grid for each of the finitely many pairs $A_{i,q},C_{\alpha,q}$. Substitute the sampled polynomial Maxwell background through $m$. The resulting rows tend to (6). Indeed first make the internal Wick subtractions at each individual vertex. For a remaining cross edge expand the separated kernel about the two centres. For an external polynomial leg expand its potential about the centre on which that leg is evaluated. A homogeneous curvature of order $j$ costs $R^{-2-j}$ in grid units, with $R=L^{p-q}$. The sampled directions at a vertex, including both types of leg, enter the same polarised Wick tensor of P. The normalisation $R^w$ at that vertex leaves its prescribed reading of weight $w$ and suppresses every omitted weight by at least $R^{-1}$. This is the argument of [the joint calculation, Section 2](OPE_UV_MOMENTS.md#2-the-polynomial-basis-and-the-grid-at-which-to-stop), with finitely many legs held as polynomial arguments. At the probe the polynomial to insert is the translate to $e$ of the background about zero. This gives exactly the second reading of (2).

The comparison readings through $m$ of the output columns themselves form the identity matrix up to superpolynomially small tree tails. Solve with the actual finite matrix as in the proof of (9) of the margin note. Stacking the solutions gives $L_q$. The convergence $L_q\to I$ needs no power rate. The residual for each such **exactly matched** comparison column is bounded in reflected norm by
$$
 C_m\big(s^{-m-1}+p^{-\eta/2}\big)
$$
on the integer range of that estimate. This holds for the finitely many columns even if some are inhomogeneous, by linearity and the triangle inequality. Multiplying by the fixed column counts bounds the operator norm. We have not replaced $L_q$ by its limit in this error term.

**Lower bound for $\mathcal U_q$.** For the single fields at $s r e$ the same comparison gives a simple direct verification. Write $w_j$ for the weight of $B_j^0$. Multiply the $j$th column by $s^{w_j}$. The exact comparison Gaussian Gram matrix of these rescaled columns tends to the free unit-margin Gram matrix when $s=s_*$ grows. To see this, expand the inter-half covariance in inverse distance $1/s$ as in [the analytic comparison](OPE_MARGIN_TRANSFER.md#3-a-lower-bound-at-an-intermediate-margin). Up to negligible truncation errors the first possible weight on each side is precisely $w_j$ for its column. The leading term is the free pairing of the prescribed readings at distance two. The remaining terms after rescaling are $O_m(1/s)$, by the uniform disc bound and Taylor's formula to order $2m$. Equivalently one may first correct the superpolynomially small error in the output readings by their finite inverse. The physical squared-norm comparison costs at most $C_m s^{2m}p^{-\eta}$ after rescaling. The limiting Gram matrix is strictly positive by [P, line 1923](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1923). Take $\delta<\delta_1$ small enough that $\delta(m+1)<\eta/2$ using the smallest positive exponents for this finite list. This proves both assertions of (7).

Put $t_*=s_*r$. Since $\mathcal U_q(s_*)$ maps onto $V_m(t_*)^I$, equation (7) implies that $P_m(t_*)\mathcal B_q(s_*)$ is an isomorphism onto that space, with inverse norm at most $C s_*^m$. On the image of $\mathcal B_q(s_*)$ the complementary norm is at most $C/s_*$ times the low norm. This last assertion involves every linear combination of the selected columns, including those in which the individual product norms nearly cancel.

## 5. Transport of the projected matrix

Here is the needed estimate for arbitrary translates of the same finite set of probes. In this section write $V(t)=\mathcal B_q(t/r)$ for the map, suppressing $q$, and keep $V_m(t)$ for the single-field space. Its ambient space when used for the tuple is $V_m(t)^I$. Put
$$
 L(t)=P_m(t)V(t)\;,\qquad R(t)=(1-P_m(t))V(t)\; .
$$
Here $L(t)$ is a vector-valued map, distinct from the numerical matrix $L_q$ of (7). We prove that $L(b)$ is invertible onto $V_m(b)^I$ for large $q$, and that for $w\in V_d(b)^I$,
$$
 \begin{aligned}
 \|L(b)^{-1}w\|&\leq C s_*^m(b/t_*)^{d+\epsilon}\|w\|\;,\\
 \|R(b)L(b)^{-1}w\|&\leq C s_*^{-1}(t_*/b)^{m+1-d-2\epsilon}\|w\|\; .
 \end{aligned}
 \tag{8}
$$
We can use $\epsilon=1/8$. The power in the second line is large when $d$ is fixed and $m$ increases.

**Two estimates for the heat map.** Choose an auxiliary integer $H_*>m+1$ below as a weight bound, unrelated to the Hamiltonian $H$. For a sufficiently large fixed $A=L^l$ and sufficiently small $t$, the restriction $S_t=T((A-1)t)$ has the following properties,
$$
 \begin{aligned}
 \|(S_t|_{V_j(t)})^{-1}\|&\leq A^{j+\epsilon}
                                      \quad (j=d,m)\;,\\
 \|(1-P_m(At))S_t u\|&\leq A^{-m-1+\epsilon}\|u\|
           \quad (u\in V_{H_*}(t)\ominus V_m(t))\; .
 \end{aligned}
 \tag{9}
$$
The first assertion is [the lower dilation estimate](OPE_MARGIN_TRANSFER.md#6-propagating-a-lower-bound-outwards). For the second use a nested basis at every exact weight through $H_*$ as in [the finite Gram transfer](OPE_UV_PROJECTION.md#4-transfer-to-the-wilson-measure). For $t=a_j x$ with $1\leq x\leq L$, use these same rows at $t,At$. Write a vector in that basis and remove the coefficients through $m$ after translation. This gives an upper bound on the distance to $V_m(At)$. In the free Gram limit the higher columns at $Ax$ acquire factors $A^{-w}$ with $w\geq m+1$, and the coefficients at $x$ cost at most a fixed constant times the norm. Thus the bound is $C_{H_*} A^{-m-1}$, with this constant independent of $A$. Choose $A$ large first, then use fixed-window Gram convergence for that $A$. This proves the second assertion. The same argument works on direct sums. We have not assumed that $S_t$ preserves the orthogonal complement of $V_m(t)$.

**The high remainder.** Apply [the fixed-order estimate (11)](OPE_MARGIN_TRANSFER.md#5-an-output-independent-power-of-the-scale-index) to the finite list of probe inputs. In particular for $t_*\leq t\leq b$,
$$
 \|(1-P_{H_*}(t))V(t)\|
        \leq C_{H_*} q^{P_0}(r/t)^{H_*+1/4}\; .
 \tag{10}
$$
Their individual factors have bounded norm at the original scaled positions. The exponent $P_0$ depends on the already selected probes but not on $H_*$. Choose $H_*$ large enough that
$$
 \delta(H_*+1/4-m-1)>P_0+1\; .
$$
We use no extended-period Gram comparison at this auxiliary weight. In particular $\delta$ was chosen **before** $H_*$. The constants and small-time threshold in (9) may now depend on $H_*$.

**Forward bound on the complementary coordinates.** Set $t_i=A^i t_*$, stopping at the last such time in a fixed small interval below $b$ on which the estimates apply. Write $S_i=S_{t_i}$, $L_i=L(t_i)$ and $R_i=R(t_i)$. The final step from the last such time to $b$ has compact positive margins and costs a fixed constant in all finite-space inverse bounds. Since $S_i$ maps $V_m(t_i)$ onto $V_m(t_{i+1})$, equations (9) and (10) yield
$$
 R_{i+1}=(1-P_m(t_{i+1}))S_iR_i\;,\qquad
 \|R_{i+1}\|\leq\mu\|R_i\|
                     +C_{H_*}q^{P_0}(r/t_i)^{H_*+1/4}\; ,
 \quad \mu=A^{-m-1+\epsilon}\; .
$$
For the second inequality split $R_i$ at $H_*$, using contractivity on the higher part. From (7) the initial bound is $C s_*^{-m-1}$. The geometric sum after division by $\mu^{i+1}$ converges since $H_*+1/4>m+1-\epsilon$. The choice of $H_*$ absorbs the initial size of the forcing. Thus including the final step with a changed constant, for all these times and for $b$,
$$
 \|R(t)\|\leq C s_*^{-m-1}(t_*/t)^{m+1-\epsilon}\; .
 \tag{11}
$$

**Backward bound for the low coordinates.** Use the exact maps between single-field spaces. Denote by $J(t_2,t_1)$ the restriction of $T(t_2-t_1)$ to $V_m(t_1)^I$, viewed as a bijection to $V_m(t_2)^I$. The same maps restrict to the lower flag through $d$. The low equation is
$$
 L_{i+1}=J(t_{i+1},t_i)L_i+P_m(t_{i+1}) S_i R_i\; .
$$
Use also the analogous last step ending at $b$. Pull back to $t_*$ with the inverses of the unperturbed restrictions. The difference between $J(b,t_*)^{-1}L(b)$ and $L(t_*)$ has norm at most
$$
 C s_*^{-m-1}\sum_{i\geq0} A^{(i+1)(m+\epsilon)}
                                     A^{-i(m+1-\epsilon)}
                 \leq C' s_*^{-m-1}\; .
 \tag{12}
$$
For the final incomplete step the inverse is uniformly bounded by the two-point rank and continuity on a compact positive range, with the last full time bounded below independently of $q$. This is why it can be included in the same geometric estimate. Since $\|L(t_*)^{-1}\|\leq C s_*^m$, (12) is a relative perturbation $O(1/s_*)$ on the initial coefficient space. Thus $J(b,t_*)^{-1}L(b)$ has inverse norm at most $2C s_*^m$ for large $q$. It is essential to pull the **errors** back to $t_*$ before inverting the perturbed matrix.

For a prescribed $w\in V_d(b)^I$, $J(b,t_*)^{-1}w$ costs only $C(b/t_*)^{d+\epsilon}\|w\|$ by the first bound of (9) on the lower flag. The first line of (8) follows. Multiplication by (11) at time $b$ proves its second line. No inverse at weight $m$ over the entire long interval was charged to a target of weight $d$.

## 6. Returning to the original fields

Let $M_q$ be the finite matrix taking the prescribed basis $A_i$ to the scaling rows $A_{i,q}$. It is independent of the translation. At each fixed $b>0$ one has, for any fixed $\eta_0>0$,
$$
 \|M_q\|\leq C_b\;,\qquad
 \|M_q^{-1}\|\leq C_{\eta_0}r^{-a-\eta_0}\; .
 \tag{13}
$$
Indeed the scaling rows have bounded norm at $r e$ by the single-point Gram limit. Translating them to $be$ is contractive, and the fixed physical Gram matrix there is positive definite. This bounds $\|M_q\|$. Conversely the original labels have norm at most $C r^{-a-\eta_0}$ at $r e$ by [P, Section 15.4](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2152), and the scaling columns have a Gram lower bound there. This proves the inverse estimate.

Prescribe the low tuple $M_q w$ in the scaling input rows. Use the probe coefficients $z=L(b)^{-1}M_q w$ of (8) and form $C_q=\sum_\alpha z_\alpha C_{\alpha,q}$. Returning to the original input rows multiplies the vector error by at most $\|M_q^{-1}\|$. Consequently the low projection through $m$ is exactly $w$ and the full error is at most
$$
 C r^{-a-\eta_0}s_*^{-1}
            (t_*/b)^{m+1-d-2\epsilon}\|w\|\; .
 \tag{14}
$$
Choose $m$ first so that $m+1-d-2\epsilon-a-\eta_0>P$. Then select the finite probe list by (4), the comparison exponents at those bounds, $H_*$, $A$ and finally the starting index for $q$. Since $s_*$ is a power of $q$ and $r=L^{-q}$, (14) proves (1). The coefficient norm in the scaling probe basis is at most $C s_*^m(b/t_*)^{d+\epsilon}\|w\|$. This last estimate is in the continuum scaling basis, with no claim about the size of individual bare polynomials.

Only fixed finite orders occur in this construction for each $a,d,P$. In particular it gives no uniform approximation of an operator on the entire reflection space. It uses the physical norm on the particular products $A_i C_q$. The high-order obstruction for arbitrary analytic records in [the RG notes](OPE_RG_RANK_OBSTRUCTION.md) neither proves nor disproves the three inputs in Section 1.

## 7. Bounded physical coefficients and exact dual probes for a pair

Take the basis to include $A_1=1$. This gives additional information about the physical size of the probe. In a fixed simultaneous physical basis of $\mathscr P_c$ let $|C|_{\rm phys}$ denote the Euclidean norm of the coefficient column. At fixed $b>0$ the Gram matrices on this finite space for positions $(b+r)e$ have least eigenvalue bounded below as $r\downarrow0$. This follows from continuity and the strict rank at $b$. Hence (1) in the identity row implies
$$
 |C_q(w)|_{\rm phys}\leq C_b(\|w_1\|+r^P\|w\|)\; .
 \tag{15}
$$
This bound concerns the physical basis at a fixed weight. It need not hold for the scale-dependent $Z_q$ coordinates of the same polynomial. The constant depends on the chosen weight and the required power. In particular a probe aimed only at rows different from the identity can have **all its physical coefficients** of order $r^P$. Its singular product with the earlier field is still of order one.

More explicitly write $w_1=[W(be)]$. In a common finite basis enlarged if necessary through weight $\max(c,d+k)$, for an integer $k$ with $k+1\geq P$, the probe obeys
$$
 \left|C_q(w)-\sum_{j=0}^k\frac{(-r)^j}{j!}
           (\partial_e^{\rm phys})^j W\right|_{\rm phys}
         \leq C_{b,k}\,r^P\|w\|\; .
 \tag{16}
$$
Indeed the displayed translated Taylor polynomial evaluated at $(b+r)e$ gives $[W(be)]$ to $O(r^{k+1}\|w_1\|)$ in the reflected norm by [P, Section 14.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2042) and the analytic single-field kernel. Apply the uniform finite Gram lower bound there to the difference. If only an independent family without the identity is required and its span misses the identity, adjoin the identity and set its target to zero.

### An explicit finite dual for two fixed point positions

Place a basis $A_i$ through weight $a$ at $be$ and a basis of opposite fields $(\Theta D_j)(-be)$ with $D_j$ through weight $d$. Let $u_j=[D_j(be)]$ and choose their dual vectors $u^j$ in $V_d(b)$ with $\langle u_j,u^l\rangle=\delta_{jl}$. For each pair $(k,l)$ take as target $w_i=\delta_{ik}u^l$ in (1). The resulting probe matrix, with rows $(i,j)$ and columns $(k,l)$, differs from the identity by $O(r^P)$ in matrix norm. Since these dimensions are fixed, it is invertible for large $q$ and its inverse differs from the identity by $O(r^P)$. Recombine the probes by this inverse. The resulting fields $C^{kl}_q$ obey the **exact** separated identities
$$
 S_*\big((\Theta D_j)(-be)\,A_i(be)\,C_q^{kl}((b+r)e)\big)
                         =\delta_{ik}\delta_{jl}\; .
 \tag{17}
$$
The recombination preserves the bounds (15)–(16) for the original targets, by the boundedness of the finite matrix of physical coefficient columns. This is a statement about continuum correlations at each sufficiently small positive $r$ in the progression. There is no coincidence product.

For a concrete bound in (17), take $\epsilon=\eta_0=1/8$, $P=1$ and $m=a+d+1$ in (14). Then $m+1-d-2\epsilon-a-\eta_0=13/8>1$. By (3)–(4) all these probes can be taken through weight
$$
 c=\big(\lfloor a/2\rfloor+\lfloor m/2\rfloor\big)
                  \big(8+2\max(0,a-2)+\max(0,m-2)\big)\; .
 \tag{18}
$$
For instance $a=d=4$ gives $m=9$ and $c=(2+4)(8+4+14)=156$. The bound is deliberately crude. It controls the weight of the probing polynomial near the first insertion. It gives no uniform bound on the smallness of $r$ required, or on the weight of a probe moved to an arbitrary different point by analytic continuation. Translation and rotation give the corresponding pair test on any oriented line, using P's tensor convention.
