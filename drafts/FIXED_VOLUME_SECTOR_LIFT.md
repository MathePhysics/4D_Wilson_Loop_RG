# Lifting the periodic Wilson integral with the flux retained

[Plan](FIXED_VOLUME_FLUX_PLAN.md) · [Magnetic projections](FIXED_VOLUME_FLUX.md) · [Filling on the cover](FIXED_VOLUME_COVER_FILLING.md)

Write $K=\widetilde G$, $\pi:K\to G$, $\Gamma=\ker\pi$ and use the plaquette action $s(V)=1-\operatorname{Re}\operatorname{tr}\pi(V)$ of the original unitary realisation. In this note $K$ denotes the covering group. Let $n$ be the side in lattice units and $\beta=g_0^{-2}$. All Haar factors are probabilities. Cochains have coefficients in $\Gamma$.

## 1. A local rule on all four dimensions

For lifted links $V$, take the nearest-centre cochain $z$ of [the magnetic construction](FIXED_VOLUME_FLUX.md#1-lifting-the-plaquettes). Set $j=dz$ and identify it with a dual one-cycle. Fix a sufficiently large constant $k$ independent of $n$ and discard fields having a connected component of the nonzero dual edges of more than $k$ edges. Call the retained event $\mathcal E$. Its complement has probability $o(1)$ by (M1)–(M2). Indeed every such edge has an incident marked face, each face is incident to a bounded number of three-cells, and the first $k+1$ edges of a connected exploration fit in a bounded box. Choose $k$ after the sparseness count. At fixed $k$ assume $n$ sufficiently large.

For each retained component fill inside a lifted box of radius $O(k)$, using a deterministic rule in translated coordinates. One can choose the lexicographically first vertex in a common lift and a fixed ordering of the bounded filling problem. The lift is unique up to periods. Add the fillings to get $c(j)$, with $dc=j$. To test for oversize or determine the correction on one face it suffices to examine a fixed neighbourhood of radius $O(k)$. In particular the test need not query the flux globally. On the good event of Section 3 of the magnetic construction, $[z-c(j)]$ has the same spatial restriction as the time-face label. This follows from the same separated-box argument for the difference of the fillings, increasing the checking radius in (M2) after fixing $k$.

For integration use the following symmetric version. On each component independently choose uniformly among the fillings in its minimal coordinate box enlarged by two layers, including the possible translation of the lift. More precisely make the choice modulo shifts of the lifted box by periods and count each filling once. This set is nonempty by contractibility. A change of filling is a closed correction with dual cycle in that box, hence gives the same cohomology class. Signed coordinate symmetries map the uniform choices to the uniform choices, with the induced signs of the oriented cells. Equivalently attach independent auxiliary random variables to the connected candidate sets and average over the used variables. No choice beyond the fixed neighbourhood is read. Below the integrals include this average. Lift counting holds separately at each choice. For the numerical allocation of a debit to the nearby marks one may use equal fractional shares to preserve the same symmetries.

## 2. Counting lifts

For a fixed closed two-cochain $B$ on the four-torus put $W_p=B_p^{-1} V(\partial p)$, writing the central action multiplicatively. Let $\zeta_p$ be its nearest centre. Then $\zeta=z-B$ and $d\zeta=j$ almost surely. Define

$$
  I_B=\int_{K^{N_1}}1_{\mathcal E}\,1_{\{\zeta=c(j)\}}\,
              e^{-\beta\sum_p s(W_p)}\,dV ,
$$

where $N_1$ counts positive links. Given the field downstairs the lifts form a uniform torsor for $C^1$. On changing the lifts by $\xi$ the cochain $\zeta$ changes by $d\xi$. Thus the constraint has no solution unless $[z-c(j)]=[B]$, and exactly $|Z^1|$ solutions in that case. Consequently

$$
 Z_G\,\Pr_G\{\mathcal E,\ [z-c(j)]=[B]\}
                  =\frac{|C^1|}{|Z^1|} I_B .
 \tag{L1}
$$

For $V_0$ sites there are $4V_0$ links, $|B^1|=|\Gamma|^{V_0-1}$ exact one-cochains and $|H^1|=|\Gamma|^4$. Thus the factor is $|\Gamma|^{3V_0-3}$. For a specified spatial class $m$ sum over the three temporal fluxes $\tau\in\Gamma^3$. This gives

$$
 Z_G\Pr_G\{m(S_0)=m\}
 =|\Gamma|^{3V_0}\frac1{|\Gamma|^3}\sum_\tau I_{B(m,\tau)}
       +o(Z_G).
 \tag{L2}
$$

The error is absolute in units of the full mass. The formula includes the average over temporal twists even at trivial spatial flux. All choices of a representative of the same class give equal integrals by a central link change. In particular one cannot use $I_0$ alone for the trivial magnetic sector. For fixed integer powers of the original periodic contraction the same elementary estimate (M1) uses cells of side $L$ in all four directions with the corresponding even counts. The union bound changes by a fixed factor.

## 3. A lower action with only one well

Let $f(V)$ be the distance from $1$ in $K$ in a fixed bi-invariant metric. Take a small fixed $d>0$. Mark $p$ if $s(W_p)\ge d$, using the threshold in the Bianchi argument. On the support of $I_B$, any $W_p$ sufficiently far from the identity either is marked or has nonidentity nearest centre and is within a fixed radius $A$ of a mark. Indeed $c$ is supported near a nonzero $j$, and that three-cell touches a mark. Choose a small radius $\rho$ inside the identity chart, then $d$ sufficiently small that $s<d$ and $\zeta=1$ imply $f<\rho$. Write $L_p=1_{\{f(W_p)\ge\rho\}}$ and $b_p=1_{\{s(W_p)\ge d\}}$. If $J$ bounds the number of plaquettes in an $A$-neighbourhood, then

$$
                      \sum_p L_p\le J\sum_p b_p .
$$

Define the reference cost

$$
 H_*(W)=s(W)-\tfrac d2\,1_{\{s(W)\ge d\}}
                   +\tfrac d{4J}\,1_{\{f(W)\ge\rho\}} .
$$

It equals the prescribed action near identity. On all of $K$ it satisfies $c f^2\le H_*\le C f^2$. Inside the identity chart use the nondegenerate Hessian of the faithful action downstairs pulled back by the Lie algebra isomorphism. Off the chart the last term gives a positive floor. On retained configurations the total residual is at least $(d/4)\sum b_p$.

In fact this residual can be allocated **locally**. Assign each $L_p=1$ to one marked face in its neighbourhood by fixed displacement order. Let $n_b$ count assignments to a marked face $b$. The residual contributed there is $d/2-d n_b/(4J)\ge d/4$. Split this amount equally among that mark and its assigned faces, counting multiple shares at the same place additively. Thus

$$
  \sum_p s(W_p)=\sum_p H_*(W_p)+\sum_p a_p,\qquad
  a_p\ge\frac{d}{4(J+1)}\ \text{on the union of marks and large faces}.
 \tag{L3}
$$

Every $a_p$ is determined in a bounded neighbourhood. All group-dependent constants and $k$ are fixed before sending the cutoff away.

## 4. Exact local factors at a small test threshold

Choose $\delta$ so small that $f\le\delta$ implies $s<d$ and $\zeta=1$, and $\delta<\rho$. Call $f>\delta$ a failure. The oversize test, the assignments and the constraint $\zeta=c(j)$ can be evaluated using only failure locations and the values on failures. There is a local rejection if a large face lacks an assigned mark. To reject an oversize component, detect $k+1$ connected edges. A failure with nonidentity nearest centre occurs in the neighbourhood of every nonzero $j$. Therefore these rejections can all be placed at failures. More explicitly, assign every failed local check to the first failure in its fixed checking box, in the order of relative offsets. If there is none then the check has trivial input and cannot fail. A rejected configuration has zero weight.

One can avoid any issue of a rejection involving the radius of a test by lowering the reference slightly on **all** failures. Keep $H_*$ unchanged where $f\le\delta$ and replace it by $H_*/2$ elsewhere. Write $H_0$ for this reference. Let $F$ be the set of failures. For each $p\in F$ put

$$
       q_p=1_{\{\text{no rejection assigned here}\}}
              e^{-\beta(H_*(W_p)/2+a_p)} .
$$

Use nonnegative dummy allocations on neighbourhoods of malformed data. On a rejected field the product is zero. On all other fields (L3) applies. Consequently the integrand in (L1) is exactly

$$
        e^{-\beta\sum H_0(W_p)}
           [u_F]\exp\left(\sum_{p\in F}q_p u_p\right),
           \qquad u_p^2=0 ,
$$

and $0\le q_p\le e^{-c\beta\delta^2}$. At fixed $k$ and $\delta$ this has finite-range labelled incidence as small as desired at some positive price per label proportional to $\beta$, even with a fixed exponential support weight. This identity is for the modified integrand on the cover. It does not prove that all subsequent steps preserve the required norms.

## 5. The first local action comparison

The discontinuous change at $\delta$ is inconvenient when the reference saddle is comparable in size to $\delta$. Instead choose a fixed $\delta_0$ strictly inside the identity chart, with $f\le\delta_0$ implying $s<d$ and $\zeta=1$. In the preceding construction lower the reference and run the failure tests at $\delta_0$. Use a smaller weak scale for the first output. For a reference plaquette $W_*$ with $f(W_*)\le\epsilon$ and $\epsilon$ sufficiently small compared with $\delta_0$, one has

$$
 H_0(W)\ \ge\ H_0(W_*)+
    \partial s(W_*)\cdot Y +c_0 |Y|^2,\qquad W=e^Y W_*,
 \tag{L4}
$$

where $Y$ is a shortest logarithm. For $f(W)\le\delta_0$, use uniform positive Hessian in the small chart along the short geodesic. For $f(W)>\delta_0$, the lower bound $H_0(W)\ge c f(W)^2$ pays $O(\epsilon^2+\epsilon |Y|)$ for the two terms at the reference and leaves a fixed fraction of $|Y|^2$.

## 6. Elimination of the twisted integrations

Use any fixed even compatible rectangle, including the contractions of any fixed number of copies of the original cube. Let $p_B$ be the probability in (L1). Then

$$
                  p_B\le p_0+o(1),\qquad
                  p_0\ge |\Gamma|^{-6}-o(1).
 \tag{L5}
$$

Here the subscript zero specifies **all six** periods. Apply [the three-half comparison](FIXED_VOLUME_FLUX_ENERGIES.md#2-flux-addition-across-a-cut) to the whole four-dimensional field. For a cut in direction $i$ the transverse periods are the three involving $i$, and the tangential periods are the other three. The three independent conditional half samples give good pairs simultaneously with probability $1-o(1)$ by (M2). On the three pairs use the four-dimensional corrections $c(j)$ of Section 1. Subtract the reflection double of the first half of the repaired third pair from the alternating sum of the three corrected cochains. The raw parts cancel and the closed difference has support on bounded clusters of the union of four sparse sets as in (E3). Its dual two-cycles bound inside boxes. The double has zero transverse periods by orientation cancellation. On a shared half, evaluate a tangential period midway inside that half. The dual components of the correction difference meeting this two-torus stay in the interior and bound there. This proves (E3) with three entries in each list.

Consequently the transverse Fourier coefficients at each fixed tangential value are nonnegative up to $o(1)$ by the conditional square in (E4). Setting the three transverse periods to zero can only increase the probability up to $o(1)$. Repeat for the other directions and sum over all classes to prove (L5). The same reasoning with a time cut alone bounds every $p_{(0,\tau)}$ by $p_0+o(1)$. The sector-independent prefactor in (L1) therefore gives

$$
 |\Gamma|^{-3}J_X\le Z_G(X)\Pr_G\{\mathcal E,\ m_{\rm repaired}=0\}
          \le(1+o(1)) J_X,\qquad J_X=|\Gamma|^{3V_0} I_0(X).
 \tag{L6}
$$

Here the middle event selects the spatial part of the repaired four-dimensional class. Its probability differs by $o(1)$ from the slice probability. The lower bound retains just the term with temporal flux zero. The upper bound uses all $|\Gamma|^3$ terms. By (L5), $J_X/Z_G(X)=|\Gamma|^3p_0$ is bounded above and below by positive constants independent of the number of copies in the cutoff limit.

## 7. How a comparison on the cover would imply simplicity

Use $X_l=(lR,R,R,R)$ as notation for the contraction of $l$ time periods. Suppose for a fixed integer $l_0\ge1$ and each $l=2^j l_0$ the following bound holds for some common $\eta<1$,

$$
        \limsup_{\rm cutoff}\frac{I_0(X_l)^2}{I_0(X_{2l})}\le 1+\eta .
 \tag{L7}
$$

No positivity of a transfer for the locally restricted lifted measure is required. Put $d_{l,K}=J_{X_l}/\lambda_{\max,K}^{lR/h_K}$, using the original transfer eigenvalue. By (L5) the upper limits $d_l$ are bounded by $|\Gamma|^3 F(R)$ independently of $l$. Both extensive factors cancel in the ratio. Thus $d_l^2\le(1+\eta)d_{2l}$. Iterating gives $d_{l_0}\le1+\eta$. By (L6) and the sector trace limit,

$$
        1\le g_0 \le \operatorname{Tr}\big(P_0 T(l_0 R)\big)
                        \le d_{l_0}\le1+\eta<2.
$$

This would prove $g_0=1$ by integrality. Here $P_0$ denotes the trivial spatial flux. All cutoff limits are taken first at fixed replica count and the comparison concerns the original fixed spatial section. The powers do represent multiple temporal periods. Unlike the original kernel, the restricted integral $I_0$ need not itself be a positive heat trace, which is why the iteration uses only the displayed one-sided bound.
