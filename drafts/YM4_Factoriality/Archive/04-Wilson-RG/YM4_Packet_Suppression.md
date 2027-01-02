# Suppression for a whole separated packet at an intermediate scale

Use the original periodic Wilson probability with the fixed bounded positive selectors of [the row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Write $\mu$ for the unselected probability and $\nu$ for the selected one. Take the prescribed sphere of radius $R$ and the actual $w=a_j(1+j)^{65}$ with $j=K-o(K)$ in the reached mesh convention. Write $\mathcal R$ for the entire microscopic band $|t|\le 2w$ and $S$ for the two quotient sides in that band outside the layer of half-width $3w$. All limits below are at the cutoff stage at fixed period and selector parameters, with the packet away from the selectors. The group is any compact connected simple group in the construction.

Take a reached grid $V=V_i$ with $a=a_i$ and
$$
                m=w/a\asymp (1+\log K)^2
$$
with sufficiently large lower comparison constant as in [the side comparison](YM4_RG_Side_Marks.md). Put $D=\lfloor K^\delta\rfloor$ for a sufficiently small **fixed** $\delta>0$ and $d=aD$. Let $\mathcal A$ consist of the full microscopic link data in a box of side at most $C d$ with time coordinates between $c d$ and $C'd$ for fixed $c>0$, at spatial distance $O(d)$ from the sphere. The box can be centred over any prescribed point of the sphere, with uniform constants. Then
$$
   \mathbb E_\nu\left\|\mathcal L_\nu(\mathcal A\mid\mathcal R)
                   -\mathcal L_\nu(\mathcal A\mid S)\right\|_{\rm TV}
           \le \frac{C}{\sqrt{\log(D/m)}}+o(1).                    \tag{1}
$$
Variation here uses the supremum over tables of modulus one. The error terms below other than the displayed logarithm can be bounded by fixed negative powers of $K$ after fixing $\delta$. The box at this stage has diameter and clearance tending to zero in physical units. The proof allows a growing number of measured links and concerns the actual interacting probability with the entire complementary regions integrated out.

Here are the steps. We first give the local comparison to the reached grid, then the uniform derivative estimates in a box and the response construction for its whole cycle space. Finally we use a rotation of three copies at common side data. The latter avoids differentiating a bounded reading or a microscopic pin.

## Local comparison down to the reached grid

For later use, fix any $\eta>0$ small. Around a prescribed box of polynomial side in $V_i$ units take successive concentric enlargements of widths comparable to $K^\eta$ in those units. Up to changes in fixed factors, the following comparison holds. Suppose two groups of microscopic data lie respectively inside the box and outside its enlargement by $10 K^\eta a$. Given the full $V_i$, their joint conditional distribution can be replaced by a product of two kernels, in averaged variation $O_p(K^{-p})$ for each fixed $p$. The first kernel uses $V_i$ only within the $3K^\eta$ enlargement, and the second uses no $V_i$ in the $7K^\eta$ enlargement. The outside group can use the whole remaining torus.

For precision, we give the localisation argument for this smaller distance. In one reverse step denote the output by $Y$ and the incoming field by $W$, with the local choice seeds retained as in [the joint density (4)](../../Working/YM4_Local_RG.md#a-comparison-of-conditional-probabilities). Take a cubical shell of polynomial diameter with thickness $l\ge K^\eta$ in output units. Use two copies conditional on common $Y$ throughout a central portion of this shell, with $Y$ also fixed on either or both sides as needed. The conditional exchange of the interiors holds against arbitrary bounded tables of the other side, at cost smaller than every inverse power after averaging. It suffices that the common portion have thickness a fixed fraction of $l$. Here are details about the radii in this version.

* Truncate the normalised centres first at radius $K^2$ in their step units. The uniform log cost on the period is $O(e^{-cK^2})$ by [the normalised comparison](YM4_RG_Side_Marks.md#forward-law-and-constant-probability-of-copying). When $W$ is reached, use the [local scalar comparison](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison) with its original large radius on the globally sparse event. Its mandatory components cannot read the exchange if there are no fixed-threshold defects in a polynomial enlargement of the entire inner box by at least $K^{40}$ sites. If necessary enlarge the exponent for a fixed choice of step units. This regularity costs less than every inverse power by [the short-cube bound](../../Working/YM4_RG_Fixed_Defects.md), also on the initial mesh. Take the global count at a smaller fixed fraction of its allowance first, so splicing any two acceptable interiors on the regular region respects the allowance. One can require the count on the two held exteriors, since the changing interior stays below the threshold. No event involving a selector is needed in these comparisons.
* Use the coordinate forest of the step and require the links in the regular region to lie in the individual log balls about the local references of (6) of [the reverse calculation](../../Working/YM4_Local_RG.md#a-regular-separating-region), and the output plaquettes to be sufficiently small. Outside the common $Y$ portion these are separate conditions on each history. Use nested margins so that the fixed part on the inner side of the common portion includes complete reference stencils. Failures on either side cost less than every inverse power by the same local estimates and the last chord law. The restrictions are symmetric on identical copies, are interchanged in the swapped part and are product balls for the integrated input variables. In the central integration the output is fixed. The fixed small radii are chosen as in (7) there, so the input stays below the required fixed threshold throughout. Conditions on data far beyond the exchanging shell need not be applied to an unobserved output during the integration. In particular the \(K^{40}\) enlargement is for excluding scalar defects, not an assumed enlargement of the common $Y$ data.
* Shorten terms near the join to a sufficiently small fixed fraction of $l$. For the ordinary scalar terms use their exponential incidence tails and the rooted fold argument in the proof of (7) there to freeze the auxiliary arguments on the varying patch. The omitted log cost is bounded by a polynomial times $e^{-c l}$, since only terms touching the middle or connecting across it matter. The compulsory terms in the log have already been excluded from this neighbourhood. For the chord part shorten the centre computation for affected outputs to the same radius. This includes a buffer on both sides so every retained centre touching the middle has its output and needed references in the common portion. Outputs whose $K^2$ stencil misses the exchanging region see just their original configuration on their own side. The number of other outputs is polynomial, and the weighted drift contraction bounds the total log error by $K^C e^{-c l}$. Equivalently use lengths capped at $K^2$ for this latter truncation. Derivative estimates on the smaller regular chart follow from the contraction on that chart and Cauchy on distinguished slots. This argument never truncates the compulsory coefficient at the small radius.
* Integrate the central fraction of the common portion on the product balls. The uniform conditional Hessian bound (7) and [weighted Neumann estimate (8)](../../Working/YM4_Local_RG.md#integrating-the-middle-of-a-good-band) apply, with a log ratio error $K^C e^{-c l}$ for the two choices of inner data. The local rule on all the changed regular stencils is the ordinary rule, so inactive choice seeds have product law there. Exchange all held inner variables including any unfixed outputs and restore the forest gauges. The joint reference measures and the conditional normalisers agree in the paired comparison. This proves the asserted one-step exchange. The exceptional probabilities use the two individual unconditioned marginals only.

To see the product claim for a single step, first fix all $Y$. The exchange separates the inner and outer input readings in averaged variation. Then fix only the output on the enlarged interior and apply the exchange to compare the law of the inner reading with and without the exterior outputs. Conversely fix the outer outputs, including a separating region, and exchange the interior with its unfixed outputs. This compares the law of the outer reading with and without the inner outputs. These comparisons follow by applying the exchanges to the sign table of the joint-law difference; no sum over the exterior coordinates occurs. Allocate the margins of the two enlarged sets disjointly.

For propagation towards the microscopic lattice use margins $c_*K^\eta(a_i/a_k)^{1/2}$ in level-$k$ output sites at each step $k\ge i$. Their physical sum fits the stated margins by a small choice of $c_*$. Reduce $\eta$ slightly in the one-step proof to absorb constants. While $a_i/a_k\le K^{160}$ the regions still have polynomial diameter at the corresponding steps. Beyond this range the margins contain the full sampling radii $C a_k K^{60}$ of [the global reverse comparison](../../Working/YM4_Local_RG.md#sampling-with-independent-spatially-located-variables), which already gives the same product property. Replace the reverse transitions starting at the microscopic end so each new error is integrated against the true output marginal. This is a telescoping of probability kernels, using contraction for the already replaced operations. There are $O(K)$ steps. The claimed comparison follows. This argument is before selection. Including all selector arguments on the outer side and applying their fixed bounds gives the selected comparison where needed.

Two consequences will be used.

1. An arbitrary packet $\mathcal A$ as in (1) can be generated, up to joint variation smaller than every inverse power with $(\mathcal R,V)$, by a kernel from a rectangular box of $V$ with the same size and clearance up to fixed factors. Take $0<\eta<\delta/4$, and include the selectors with the exterior. One may use the true unselected conditional kernel given that smaller list of $V$ variables, by disintegration. In particular the replacement is a probability kernel.
2. At a specified link $e$ of $V$ at distance at least $C K^\eta a$ from the band and the selectors,
$$
 \mathbb E_\nu\left|\partial_e\log p_\nu(V\mid\mathcal R)
                      -\partial_e\log p_\mu(V)\right|^2=O_p(K^{-p})
                                                                    \tag{2}
$$
for every fixed $p$. This is also true simultaneously after a polynomial sum over such links. Indeed take a small inner box about $e$ in the localisation assertion and put the entire observation $\mathcal R$ and selectors in the outside group. The joint likelihood of that group given $V$ is within $O_p(K^{-p})$ in integrated first norm of a kernel independent of $V_e$. One can use the true regression on the outside coordinates by disintegration. Relative to $p_\mu(v)\,dv$ times the selected marginal of $\mathcal R$ this gives the same approximation for the ratio $\ell=p_\nu(v\mid\mathcal R)/p_\mu(v)$. The first two derivatives of both log densities have polynomial bounds by the last normalised chord, including after fixing the fine data. For $g=\partial_e\log\ell$ integrate $\int p_\mu(\partial_e\ell)g$ by parts after subtracting the approximating ratio independent of $v_e$ as in [the score comparison](YM4_Conditioned_Scale_Iteration.md#locating-the-changes-in-the-coarse-action). This proves (2). The fixed side values need not have a regular conditional density in their own coordinates.


## A moment estimate in the actual reached law

Use $X=X_i\asymp K$, initial units now those of $V$, $d_4$ the unscaled cochain difference, $Q$ the flat unscaled classical Hessian in the regular branch at this depth, and $G=(Q+d_4d_4^*)^{-1}$ on the four-dimensional cover in the link variables. Thus the added term uses the site differential. By [IV's flat bound and jet](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) and gauge invariance, $Q$ annihilates gradients, is comparable with the curl square on their complement, has exponentially summable rows and zero constant and first moments. All estimates are uniform in the depth. Dyadic Fourier annuli as in [the retained equation](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#inverting-only-the-linear-part-of-the-equation) give
$$
     |\nabla^k G(x)|\le C_k(1+|x|)^{-2-k},\qquad
       \mathcal K_Q=d_4Gd_4^*,\qquad
       0\le\mathcal K_Q\le C\Pi_{\rm curl},
$$
where $\Pi_{\rm curl}=d_4\Delta_4^{-1}d_4^*$ in degree two on the infinite lattice. The symbol derivative bounds for $G$ at frequency $p$ are $C_k |p|^{-2-k}$, using reduced frequencies. The last inequality follows by inversion on the transverse space. Tensor the matrices with the colour identity.

Take a box with radius a fixed multiple of $R_0=\lfloor K^{1/80}\rfloor$, and choose deterministic short paths of length at most $C R_0$ from a common root to compare fine colours on this grid. Write $F_p$ for the rooted, smoothly clipped, $\sqrt X$-scaled plaquette logarithms and $a_e$ for the similarly scaled link logarithms in the rooted frames. For any real array $q$ on the central part of this box,
$$
       \mathbb E_\mu |(q,F)|^2
          \le C\|\Pi_{\rm curl}q\|_2^2+
                                        C K^{-1/300}\|q\|_1^2.     \tag{3}
$$
The same upper bound with a fixed factor holds after selection. Norms are unscaled. We verify the low frequency part rather than dropping the mean curvature on the box.

On the event with superpolynomially small complement, the plaquettes in polynomial enlargements through the next mesh ratios of order $R_0$ and the final chord displacements there are bounded by $P_K/\sqrt X$, where $P_K$ throughout denotes a fixed increasing power of $1+\log K$. This uses the true forward joint probability and the shrinking threshold estimate. The averaged plaquette bound (1) of [the curvature calculation](YM4_RG_Curvature.md#averaged-plaquettes-without-subtraction) applies starting at $V$ with these very transitions. Indeed its proof uses only the relation of each output to each fixed translated segment with connectors, the drift comparison and the reached plaquette and noise costs. The strengths stay comparable with $K$ through these additional $O(\log K)$ steps. In particular for smooth convolution averages at radius $s=\lfloor\sqrt{R_0}\rfloor$,
$$
       |\chi_s*F|\le C(P_K/s+s^4 P_K^2/\sqrt X+R_0^2 P_K^2/\sqrt X).
$$
Use unit mass and a smooth compact convolution. The last allowance changes the local coordinate frame to the common one by filling returns of area $O(R_0^2)$. On the box $|a|\le C R_0^2 P_K$ and $d_4 a=F+O(R_0^4P_K^2/\sqrt X)$.

Consequently on a slightly smaller box one may subtract an ordinary additive gradient $d_4\phi$ from $a$ to achieve
$$
                       |a-d_4\phi|\le C P_K^2\sqrt{R_0}.           \tag{4}
$$
For $a-\chi_s*a$ use the translated link comparison along a path of length $O(s)$ and sum over translations. Apart from the gradient of the path sum this costs at most $C s\|d_4a\|_\infty$. For $\chi_s*a$ subtract a coordinate-tree primitive. Each edge return uses $O(R_0)$ plaquettes, giving (4) by the improved curl estimate. Both primitives have polynomial bounds. This subtraction is only in a linear pairing and never changes the Wilson field.

For a plaquette component $j$ on the smaller box use $k=Gd_4^* e_j$ with a smooth cutoff on scale $R_0$ retaining all readings in the list. The infinite solution has $k=O((1+|x|)^{-3})$ about its centre with a further power per difference. Since $Q k=d_4^*e_j$, the commutator calculation of (5a) in the retained equation, now with one fewer difference in $k$, gives
$$
                 \|Q(\chi k)-d_4^*e_j\|_1\le C/R_0 .
$$
The error is exponentially small off the enlarged cutoff region, and the whole error annihilates gradients. Extend $\phi$ by zero beyond the spare margin of (4). The pairing error against $a$ is thus at most $C P_K^2/\sqrt{R_0}$.

Use the invariant derivative with coefficients $\chi k$ in the rooted frames. The [retained score expansion (2)](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#local-equation-for-the-retained-wilson-density) gives the derivative of the exact negative log density divided by $\sqrt X$ as $(\chi k,Qa)$ up to $C P_K^2 R_0^5/\sqrt X+O(K^{-1})$, since $\|\chi k\|_1\le C R_0$. The same proof applies to the given frames with the cruder $R_0^2$ link bound. In this use the full density includes the mandatory coefficient and the score is recovered by the finite-difference argument there. The divergence of the rooted derivative is $O(R_0^2)$ by the path lengths. The derivative of $F_l$ divided by $\sqrt X$ is $(\mathcal K_Q)_{jl}$ up to $C R_0^3 P_K/\sqrt X$ by the product rule including the transported frame. All discrepancies are polynomially bounded on failure by the last chord formula and the clips. Thus Haar integration by parts with multiplier $F_l$ gives
$$
       \big|\mathbb E_\mu F_j F_l-(\mathcal K_Q)_{jl}\big|
                                                     \le K^{-1/300}
$$
at late cutoffs. The good-event indicator is never differentiated. Summing with $q_j q_l$ proves (3).

## Deterministic response for an entire packet

Work in a rectangular box of the reached grid encompassing the smaller kernel of the first comparison, with side at most $C D$ and clearance $c D$ from the zero row. The constants can change by fixed factors. Choose a spanning tree in the box, a vertex of it and the based cycles through the remaining edges. Let $l_\alpha$ be their signed link arrays, a basis of the closed currents on that graph. At first suppress colour. There are at most $C D^4$ of them. For a linear combination $l$ solve the constrained energy equation with zero spatial trace on the plane $t=0$ on the infinite cover,
$$
             Q u=l-\delta_0 J,\qquad u_{\rm spatial}(0)=0,
                    \qquad d_x^*J=0.                              \tag{5}
$$
Here $\delta_0$ inserts the spatial current on the plane. We give explicit representatives below. On these sources use the norm $\|l\|_*^2=(u,Qu)=(l,u)$. By completing the square, this is the squared dual norm against cochains of zero spatial trace with energy $(z,Qz)$. Let $C_{\alpha\beta}=(l_\alpha,u_\beta)$ for the corresponding solutions. This matrix is positive definite, has least eigenvalue at least a fixed constant, and has polynomial upper bound in $D$. For the lower bound take arbitrary variations on the nontree edges, zero elsewhere, using $Q\le C1$. The upper bound follows by the local fillings below or by filling the individual cycles with a polynomial number of plaquettes. Use the currents $\ell_\alpha=\sum_\gamma(C^{-1/2})_{\alpha\gamma}l_\gamma$ from now on. Their combinations with Euclidean unit coefficients have norm one.

We use this elementary local fact. For each such combination $\ell$ one can take
$$
        \ell=d_4^*p,\qquad \|p\|_2\le C,\qquad
               \operatorname{supp}p\subset\text{an enlarged box}
                                                                    \tag{6}
$$
with the enlargement of side $O(D)$ at clearance at least $c' D$. The choice can be made linearly. To see it, for a cochain $z$ on the enlarged box subtract a gradient there so the remaining norm is bounded by $C D\|d_4z\|$ on that box. Indeed orthogonal projection off the gradients gives a cochain of zero divergence with the free rectangular boundary. The Hodge Laplacian on the tensor product of the four interval complexes has nonzero spectrum at least $c/D^2$ by the interval Poincaré bound, and on one-forms there is no kernel. Explicitly the one-dimensional vertex difference and its transpose have identical nonzero squared singular values, the edge space has no harmonic component, and the cross terms of the different directions cancel in $d^*d+dd^*$. Multiply the subtracted field by a cutoff equal to one on the packet, vanishing before the edge of the enlargement, with first differences $C/D$. Its extension by zero has zero trace and curl norm bounded by $C\|d_4 z\|$. Closed currents do not see the subtracted gradient. The claimed bound on $(\ell,z)$ follows by the dual norm and the upper bound on $Q$. Use the representing vector on the space of curls and extend orthogonally to obtain (6).

For a nonzero spatial momentum $k$ put $r=|k|$ in the reduced cube. Write $P_x$ for spatial transverse projection and $\tau_0$ for the spatial trace. Define
$$
 K_0(k)=P_x\left(\int_{-\pi}^{\pi}G_{xx}(\theta,k)\,
                                        \frac{d\theta}{2\pi}\right)P_x,\qquad
 J=K_0^{-1}P_x\tau_0 G\ell,\qquad
                     u'=G(\ell-\delta_0 J).
$$
Use the inverse on the spatial transverse space. There $K_0$ is comparable to $1/r$ by integration of ellipticity. $P_x\tau_0u'=0$, so $\tau_0 u'=d_x\phi_0$ for a scalar. Correct it by a four-dimensional gradient to get (5). All identities can be read in square summable cochains. The zero frequency has measure zero. Orthogonality and the variational identity for (5) follow by the usual inner-product equality on the zero trace space.

The following bounds are simultaneous **sums of squares over the normalised currents**, including the fixed finite colour multiplicity. Write $|\cdot|_*$ for this Euclidean array norm on values of a linear map on the normalised family. At a single scalar component it equals the supremum over combinations of norm one. At a site there are only a fixed number of link or plaquette components. Thus pointwise bounds on (6) acting through a linear functional of $p$ yield the indicated sums, with no factor equal to the number of measured edges. Set $B_J=d_x\Delta_x^{-1}J$, so $d_x^*B_J=J$. For distance $s$ in the plane from the packet centre projected to that plane,
$$
       |\nabla^k J(x)|_*\le\frac{C_kD^2}{(D+s)^{4+k}},\qquad
       |\nabla^k B_J(x)|_*\le\frac{C_kD^2}{(D+s)^{3+k}} .          \tag{7}
$$

Here are details of the symbol estimates. The partial temporal transform of $Gd_4^*$ at lag $t$ has derivatives of spatial order $k'$ bounded by
$$
                   C_{k',N} r^{-k'}(1+r|t|)^{-N}.
$$
For positive derivative order integrate the bound $C(r+|\theta|)^{-1-k'}$. For order zero and $r|t|\le1$, the integral over $|\theta|\le r$ is bounded. From $r$ to $\min(1,1/(1+|t|))$ subtract the homogeneous order $-1$ symbol at spatial momentum zero, which is odd in $\theta$ by the quadratic leading jet. The error is bounded by $C(1+r/\theta^2)$; multiplying the odd part by the difference from the constant phase costs $C |t|$ in that interval. The remaining oscillatory part is bounded by one integration by parts, or directly when $t$ is bounded. For $r|t|\ge1$ integrate by parts $N$ times, using the differentiated symbol bounds. The same estimate holds for any one difference of $G$. Differentiation of the spatial projection and inversion on its range give order $1$ for $K_0^{-1}P_x$, by adjoining $r^{-1}$ on the gradient line near zero before inversion. Hence the spatial kernel from each plaquette of $p$ to $J$ has order $1$ with the lag factor, and to $B_J$ has order zero. Dyadic Fourier summation in three dimensions with $|t|\ge c'D$ gives the pointwise bounds per source site without the factor $D^2$. Use Cauchy–Schwarz and (6) on $O(D^4)$ sites to prove (7).


## The response away from the observed band

Write $\|\cdot\|_{2,*}$ for the counting second norm including the sum just described. Choose $h_0=\lfloor D^{1/3}\rfloor$ and $N=\lceil D^{10}\rceil$. We construct compact variations $v_\alpha$ supported within distance $2N$ of the projection of the packet, zero on $|t|\le 2 h_0$, and row currents $J^B_\alpha$ on the two separate banks such that
$$
 \begin{split}
   (\ell_\alpha,v_\gamma)&=\delta_{\alpha\gamma},\\
   \sum_\alpha \|r_\alpha\|_{-1}^2&\le C/\log(D/m),\qquad
        r_\alpha=\ell_\alpha-Qv_\alpha-\delta_0 J_\alpha^B .
 \end{split}                                                       \tag{8}
$$
The norm in the second line is the supremum against cochains with squared curl sum at most one (with absolute value before taking the supremum), taken separately for each $\alpha$. These variations will not move any measured small-scale variables of $V$ near the plane.

First, the solution $u'$ above satisfies
$$
       \|1_{|t|\le 6 h_0}d_4u'\|_{2,*}^2\le C h_0/D .
$$
For the $G\ell$ term use (6) and the second differences of $G$ at separation at least $c'D/2$, giving $C D^2/(D+s)^4$ pointwise in the array norm. For the other term the one-difference bound in temporal transform, uniformly in lag, gives the squared spatial norm $C\|J\|_{2,*}^2\le C/D$ by (7) on each row. The scalar $\phi_0$ solving the trace equation satisfies $\|\phi_0\|_{2,*}^2\le C D^3$. Indeed $|\widehat{\tau_0 u'}(k)|_*\le C_N D^2(1+D r)^{-N}$ by (6) and the same transform estimates for $J$, using $O(r^{-1})$ for the integral of $G_{xx}$. Divide by $r$ and sum squares. Also $\|u'\|_{2,*}\le C D^2$: for $G\ell$ use $\|\nabla G\|_2\le C$ per plaquette and the squared kernel sum over the supporting sites of (6). For the other term integrate $C(r+|\theta|)^{-4}$ in $\theta$ and use $|\widehat J(k)|_*\le C_N D^2 r(1+Dr)^{-N}$.

Extend $\phi_0$ on $|t|\le 6h_0$ by taking its temporal difference equal to the temporal component of $u'$, and set it zero outside. Now $z=u'-d_4\phi$ has zero spatial trace and zero temporal components there except at the extension ends. It has the same curl as $u'$. The spatial components on the inner rows are partial sums of temporal curls. Multiply $z$ by a time cutoff zero through $2h_0$, one beyond $4h_0$, with first differences bounded by $C/h_0$. By Cauchy–Schwarz on those partial sums the change in curl has squared norm at most $C h_0/D$ including the full array sum. The resulting field has norm at most $C D^4$ in $\|\cdot\|_{2,*}$ by the extension estimates. Finally cut off at radius $N$ with an additional margin $N$. The cost from the derivative of this cutoff is at most $C D^4/N$ in norm. For the tail of the curl of $u'$ itself the $G\ell$ part costs at most $C D^2/N^2$ by the derivative kernel and (6). For the other part use $\|1_{|x|>N/3}\nabla G\|_2\le C/N$ with the first norm of the array lengths of $J$ bounded by $C D$. Use the full kernel second norm with the tail of $J$ beyond $N/3$, of first norm at most $C D^2/N$ by (7). This proves
$$
        \sum_\alpha\|Qv_\alpha-\ell_\alpha+\delta_0 J_\alpha\|_{-1}^2
                     \le C (h_0/D+D^8/N^2)
$$
by comparison of $Q$ with the curl square. In this argument the cutoff decomposition gives for each member a dual bound by its own error curl norm. The variations agree with $u'$ modulo gradients on the support of the sources, proving the first line of (8).

Let $\lambda$ be a spatial cutoff one through radius $N/2$ about the projected centre, zero after radius $N$. Set $\widetilde B=\lambda B_J$. To discard $(1-\lambda)B_J$ in the trace pairing use the following exact Bianchi inequality. For any finitely supported two-form family $\psi_t$ in three dimensions at nonnegative times, and any four-dimensional cochain $z$,
$$
 |(d_x^*\psi_0,\tau_0z)|\le \|d_4z\|_2
     \left(\sum_{t\ge0}\big(\|\psi_{t+1}-\psi_t\|^2+
                                  \|d_x^*\psi_{t+1}\|^2\big)\right)^{1/2}.
                                                                    \tag{9}
$$
Telescope the spatial curl pairing in time and move the spatial difference of the temporal curls onto $\psi_{t+1}$. The formula extends by approximation in the norms on the right. Extend the discarded part to times of order $N$ by a linear taper. Its squared cost including all components is bounded by $C D^4/N^4$ by (7), using the squared spatial bounds $C D^4/N^3$ on the tail primitive and $C D^4/N^5$ on its first differences.

For the part near the opening let $\chi$ be one through space-time distance $20m$ from the sphere in the zero plane, zero after distance $D$, and affine in the logarithm of distance between these radii. Take
$$
                   J^B=d_x^*((1-\chi_0)\widetilde B).
$$
The retained plaquette positions are in the two banks at radial distance at least $15m$, with spare rounding margins. Use (9) with $\psi_t=\chi_t\widetilde B$. For $m\le l\le D$ the sum over the spatial tube of width $C l$ of the squared array lengths of $\widetilde B$ is at most $C l$, and that of its first differences at most $C l/D^2$. Indeed the area in a ball of radius $s\ge l$ of the spatial sphere is at most $C s^2$, and the lattice count in the tube is at most $C l s^2$ there. Sum (7) on dyadic spatial balls beginning at $D$. Thus each dyadic shell of space-time distance $l$ costs at most $C/\log^2(D/m)$ for derivatives of $\chi$. The other terms cost in total $C(m/D)^2+C/\log^2(D/m)$ by summing $C l^2/D^2$ times the squared cutoff. This proves the second line of (8).

We record precisely how (8) is used for the true random field. Work in a box of side $C N$ with spare margins. The residuals $r$ outside a central part of this box are exponentially small in $N$ up to a polynomial by the exponential rows of $Q$. For a cochain on the box, subtract its ordinary gradient part as in the proof of (6) and extend the remaining cochain by a cutoff. The pairing of $r$ with this extension is a linear functional on the local curls with norm at most $C\|r\|_{-1}$, so it is represented by a local plaquette array of that norm. Its difference from pairing $r$ with the original cochain extended by zero is at most $D^C e^{-cN}$ times the cochain norm. Indeed $r$ annihilates exact gradients, the subtracted primitive has polynomial norm by the box Poincaré inequality after centring, and all differences left after extending that gradient occur in the tail. Apply this to $a$, using the link logs in the common frame and the notation of (3), then replace $d_4a$ by $F$ by Taylor's formula. The arrays have $\ell^1$ norms bounded by a polynomial in $D$ times their second norms. For $\delta$ sufficiently small, (3) gives
$$
     \mathbb E_\nu\sum_\alpha |(r_\alpha,a)|^2
                    \le C/\log(D/m)+O(K^{-c_1})                   \tag{10}
$$
for some $c_1>0$. This is a bound on a linear reading of the singular data, after using the actual equation for the moments. No projection has been applied to the probability density.


## The side reading in a common colour frame

Let $\mathcal O$ consist of the reached links at time zero needed below, all within the two sides at radial distance at least $6m$. Its size and its spatial radius in reached units are bounded by fixed powers of $K$. Choose one local root in each bank. For the rooted curvature readings in the calculation choose paths inside their own bank to all the plaquettes of $(1-\chi_0)\widetilde B$, preceded for the outer bank by a single common connector $P$ from the inner root to the outer one. Other paths to the packet can be arbitrary fixed coordinate paths. Use these as a frame system on the entire analysis box. Paths inside each bank exist with lengths $O(N+m)$ up to the size of the alignment array below. Indeed represent the surface near the projection as a bounded-slope graph in a signed coordinate transverse direction. Travel farther into a bank and then parallel to the parameter plane. Polynomial boxes are within the chart, with ample room for the fixed enlargements. No assumption on a continuous representative at zero mesh is used.

There is an $\mathcal O$-measurable matrix $\widehat U$ of bounded norm with
$$
                 \mathbb E_\nu\|\widehat U-\operatorname{Ad}_P\|^2
                                                     \le K^{-c_2} \tag{11}
$$
for some fixed $c_2>0$ independent of the sufficiently small $\delta$. We give the estimate. Use $N_0=\lfloor K^{1/1000}\rfloor$ pairs of spatial plaquettes, both in the two coordinate directions perpendicular to the transverse axis, with bases separated across that axis by the same integer $d_m\asymp m$. Choose them in a parameter line with unit separation in one of the two directions, taking one common rounded graph height for each pair and offsets of order $m$ on either side, large enough for all the plaquettes and paths to be in the banks. In their separate frames the scaled logs are $F_j^-,F_j^+$. In the common frame they are $F_j^-,\operatorname{Ad}_P F_j^+$. The coefficient of their common-frame second moment in (3) is a scalar $\tau_m$ times the colour identity with
$$
                \tau_m=\frac{4}{4\pi^2\kappa_i}\, d_m^{-4}
                                  + O(d_m^{-5}).
$$
Indeed the straight Hessian jet is $\kappa_i(|p|^2 1-pp^{\rm t})$ with $\kappa_i$ bounded above and below as in [the retained symbol calculation](../06-Spatial-reconstruction/YM4_Frame_Synchronisation.md#inverting-only-the-linear-part-of-the-equation). The degree-zero symbol on these plaquettes is $(p_1^2+p_2^2)/(\kappa_i |p|^2)$ with the parameter directions labelled $1,2$. The inverse transform off the origin is $-(\partial_1^2+\partial_2^2)(4\pi^2\kappa_i |x|^2)^{-1}$, and the order-one remainder has transform $O((1+|x|)^{-5})$ by the annulus bound. The same bound at order zero gives decay $C(1+|x|)^{-4}$ of all the plaquette coefficients.

The fourth moments of four specified components are the sum of the three paired products of $\mathcal K_Q$ up to $O(K^{-1/300})$. To see it repeat the integration by parts for (3) with the product of the other three components. Differentiating each factor gives its corresponding entry and the remaining two-point function. The logarithmic bounds on undifferentiated factors fit the spare power between $P_K^C/\sqrt{R_0}$ and $K^{-1/300}$. Thus the common-frame matrix of averaged products has squared error from $\tau_m1$ at most $C(N_0^{-1}+K^{-1/300})$ by summation of the two cross pairings along the parameter line. Rotate back only **after** forming this error. The separate-frame matrix $N_0^{-1}\sum F_j^-(F_j^+)^{\rm t}$ therefore estimates $\tau_m\operatorname{Ad}_P$ with the same squared error on the actual configurations. Divide by $\tau_m$ and clip in a fixed matrix ball. This gives (11), first in $\mu$ and then by the bounded density comparison. The small-box estimates allow these paths since $N_0\ll R_0$, and we take $D$ so small a power of $K$ that $N\ll N_0$.

For each $\alpha$ define $M_\alpha(\mathcal O)$ by pairing the retained spatial primitive $(1-\chi_0)\widetilde B_\alpha$ with the rooted scaled plaquette readings in their respective bank frames, using $\widehat U$ to transport the outer readings. The exact rotated pairing differs from $(J_\alpha^B,a)$ only by the Taylor error of the plaquette curl. All sums of absolute coefficients and counts involved are fixed powers of $D$ by (7). The ordinary bounds on the scaled plaquette readings on success, (11) and the exceptional probabilities therefore give
$$
         \mathbb E_\nu\sum_\alpha |M_\alpha-(J_\alpha^B,a)|^2
                                                   \le K^{-c_3}.   \tag{12}
$$
Choose $\delta$ small compared with $c_2$ and the fixed counting exponents. The links in the alignment array and in the bank paths are included in $\mathcal O$. The increase in their path length costs at most powers of $R_0$ in the comparison of frames and at most $C N_0$ in differentiating a fixed path.

## An exact variation of the packet coordinates

On the reached box let $\Xi_\alpha$ be the normalised cycle coordinates. Take the scaled logarithms of the independent based loop products, conjugate by the same path from the inner root to the packet root, and multiply the list by $C^{-1/2}$ from (5)–(6). Use equivariant smooth log clips. Use all colour components, extending the scalar arrays above by the basis vectors. On a regular patch these coordinates determine the box modulo site gauges. Indeed in a tree gauge all free links are recovered by the cycle products and the common conjugation. The conditional law for a bounded table of the packet can use its gauge average. A gauge transformation at these reached sites comes from the same site transformation on the nested grids and is the identity at all observed microscopic sites. The selected insertions can be kept disjoint as well. The same holds at fixed $\mathcal O$. The discrepancy between the clipped and true recovery costs the exceptional probability only, since clipped tables can be defined arbitrarily with the same bound outside the chart.

More explicitly the following construction is on the group product of $V$, differentiating at fixed $\mathcal R,\mathcal O$. The observation $\mathcal O$ is a coordinate restriction disjoint from the links being varied, so the score there in a varied slot is precisely $\partial_e\log p_\nu(V\mid\mathcal R)$. For each $\alpha$ start with the left velocity $X^{-1/2}v_\alpha$ transported back from the rooted frames of its starting sites. It is supported outside $|t|\le2h_0$. On the regular chart,
$$
       \Xi_\alpha=(\ell_\alpha,a)+\text{small error},\qquad
       D_{X^{-1/2}v_\gamma}\Xi_\alpha
                                   =\delta_{\alpha\gamma}+\text{small error}.
$$
The first relation denotes the scaled loop expansion in the common frames. In the second the leading coefficient uses (8). To make the second relation exact invert this square derivative matrix on the chart. Denote the resulting velocities by $w_\alpha$. Take a common smooth product cutoff $\zeta$ supported where the plaquette defects in the needed frame box are at most $2K^{-1/4}$, one up to $K^{-1/4}$. Define $\zeta w_\alpha$ by zero beyond this support. We thus have the exact relations
$$
   D_{\zeta w_\alpha}\Xi_\gamma=\zeta\delta_{\alpha\gamma},\qquad
   Z_\alpha=-\operatorname{div}_{p_\nu(V\mid\mathcal R)}(\zeta w_\alpha)
          =\zeta(\Xi_\alpha-M_\alpha)+E_\alpha,\qquad
       \mathbb E_\nu\sum_\alpha |E_\alpha|^2
                                    \le C/\log(D/m)+O(K^{-c_4}).   \tag{13}
$$
For clarity on the errors, all numbers of cycle edges, entries, response coefficients and sums over the $O(N)$ box are bounded by $D^C$ with fixed exponents. The paths in a coordinate gauge of the larger $O(R_0)$ box put links within $C R_0^2 K^{-1/4}$ of identity throughout the cutoff support, including at the chosen rooted returns. A differentiated transport contributes a bracket with the unscaled log holonomy, and one differentiated path has at most $C R_0$ terms. Thus the derivative error in operator norm is at most $C D^C R_0^3 K^{-1/4}$ there. The inverse is bounded by two at late cutoffs. On the event of the sharper plaquette bounds the loop Taylor errors, the matrix errors and the change of the leading scaled potential derivative upon correcting the velocities cost at most $D^C R_0^6 P_K^C/\sqrt X$ in total second norm. For the last assertion use the local score expansion used in (3), with $a$ bounded by $C R_0^2P_K$. Entries of $Qa$ beyond the local box are needed only through an exponential tail at the margins. The ordinary Haar divergence, including a derivative of the matrix inverse, costs at most $D^C R_0^3/\sqrt X$ on the support apart from cutoff derivatives. This follows by differentiating the link products and the smooth log twice, with the derivative on the inverse given by the product of two bounded inverses and one derivative of the matrix. The cutoff derivatives have polynomial size and occur only on the exceptional set. All resulting fixed powers of $D$ fit after decreasing $\delta$.

The conditional score error from (2) is negligible by Cauchy–Schwarz as all varying links are farther than $h_0$ from the band for the chosen $\eta$ and large $K$. Thus the leading score contraction is $\zeta (Qv_\alpha,a)$. The first formula of (8), (10) and (12) give (13). One can compute the linear pairing by extending $a$ by zero on a still larger box; the tails are negligible as in (10). These are estimates on actual log derivatives, including the effects of the previous steps on the unmarked law. We use the identity only inside the true integration, with no assumption that an arbitrary conditioning is regular.


## Cycling three conditional copies

We use the slightly stronger integrated error
$$
      \mathbb E_\nu \frac{|E|^2}{\zeta}\le C/\log(D/m)+O(K^{-c_4}),
                    \qquad |E|^2=\sum_\alpha|E_\alpha|^2,           \tag{14}
$$
with zero quotient when $\zeta=0$. Take $\zeta$ to be the square of the product cutoff in (13). In the proof of (13) every error has a factor $\zeta$ except the term differentiating the cutoff. Its square divided by $\zeta$ is bounded by four times the squared derivative of the unsquared cutoff times the squared velocity bounds, on the same exceptional set. This proves (14).

Fix just $\mathcal O$, write $\mathbb E_o$ for its conditional expectation and let $p_o=\mathbb E_o\zeta$, $e_o^2=\mathbb E_o(|E|^2/\zeta)$. For $p_o>0$ let $m_o=\mathbb E_o(\zeta\Xi)/p_o$ and set it to zero otherwise. We claim
$$
          \|\mathbb E_o[\zeta(\Xi-m_o)(\Xi-m_o)^{\rm t}]\|
                                                  \le (1+e_o)^2 .  \tag{15}
$$
For any unit real vector $u$, integrate by parts with $(u,\Xi-m_o)$ and the velocity $\sum u_\alpha\zeta w_\alpha$, first at fixed fine $\mathcal R$ and $\mathcal O$, then at fixed $\mathcal O$. The left derivative is $p_o$ by (13). On the other side the term $m_o-M$ drops out by weighted centring, so $V_u=\mathbb E_o[\zeta |(u,\Xi-m_o)|^2]$ satisfies $V_u\le p_o+e_o\sqrt{V_u}$. This proves (15) as a matrix inequality by a countable dense set. No lower bound for $p_o$ is needed.

Take three independent copies of the pair $(\mathcal R,V)$ conditional on their common $\mathcal O$. Let $A$ be a fixed real skew $3\times3$ matrix killing $(1,1,1)$ whose exponential at time one is the cyclic permutation moving the second entry to the first. For example rotate by the appropriate signed $2\pi/3$ about the diagonal. Write $\Xi^{(r)}$ for the readings in copy $r$ and use $\Xi(t)=e^{tA}\Xi$ on the copy index. Let $\Phi$ be a table bounded by one, smooth in a vector argument, depending in addition on $\mathcal O$ and the entire first microscopic observation $\mathcal R^{(1)}$. Differentiate
$$
    \mathbb E_o\!\left[\prod_{r=1}^3\zeta_r\,
                      \Phi(\Xi^{(1)}(t),\mathcal O,\mathcal R^{(1)})\right].
$$
Since $e^{tA}$ commutes with $A$, the derivative in the original coordinates has velocity $\sum_s A_{rs}\Xi^{(s)}$ in copy $r$. It is independent of the differentiated copy at fixed $\mathcal O$ since $A_{rr}=0$. Apply (13) by parts in each copy before averaging its microscopic data. The leading score contribution is zero pointwise:
$$
             \sum_{r,s} A_{rs}\,
                       (\Xi^{(r)}-M)\cdot\Xi^{(s)}=0.
$$
The same $M$ occurs in every copy. This is why even a small undetermined rotation between the two banks had to be estimated. In the error terms replace $\Xi^{(s)}$ by $\Xi^{(s)}-m_o$ by the zero row sums of $A$. Conditional independence, Cauchy–Schwarz in copy $s$, and (15) show that each term in absolute value is bounded by
$$
           C(1+e_o)\mathbb E_o |E|\le C(1+e_o)e_o .
$$
Here the weight $\zeta_s$ is present, as only $\zeta_r$ was used up by the divergence. Taking the norm of the full vector $\Xi$ before this step would incorrectly introduce a count of the links. Integrate in $t$ and then in the common observation, using (14). Dropping the product of cutoffs at the two endpoints costs less than every inverse power by the single-copy marginals. This proves
$$
 \mathbb E_\nu\|\mathcal L_\nu(\Xi\mid\mathcal R,\mathcal O)
                         -\mathcal L_\nu(\Xi\mid\mathcal O)\|_{\rm TV}
                   \le C/\sqrt{\log(D/m)}+O(K^{-c_5}).             \tag{16}
$$
The integrated derivatives at each fixed cutoff are legitimate first for smooth functions with bounded derivatives. To obtain all bounded tables, approximate in first norm for the sum of the two endpoint laws. One can use finite measurable partitions of the other arguments and smooth bounded functions of the vector by regularity in finite dimensions. The bounds have no derivative constants. The two endpoint laws in this comparison use the first and the independent second copy with the same $\mathcal R^{(1)},\mathcal O$, establishing (16) by disintegration.

## Returning to the original quotient observation

First replace $\Xi$ in (16) by the reached packet box. The tree reconstruction followed by independent Haar restoration of its site frames gives a common kernel for both endpoints, up to the previously bounded clipping event. This uses only the gauge symmetry at sites in the packet. Apply consequence 1 of the local comparison with a slightly enlarged packet box to get (16) for $\mathcal A$ itself, with $\mathcal R,\mathcal O$ retained. All conditional distribution replacements here follow by marginal contraction and the triangle inequality: a joint error $\epsilon$ changes the conditional kernels by at most $2\epsilon$ when integrated with the original base law.

The reached observation $\mathcal O$ on the banks has a simulation from the raw microscopic sides $L_0$ at radial distance at least $5w$ in $|t|\le w$. For a polynomial number of specified reached links use the [local normalised coupling](YM4_RG_Side_Marks.md#forward-law-and-constant-probability-of-copying). The backward reach fits by the choice of the lower constant in $m$. The weighted first mismatch probabilities are smaller than every inverse power by the logarithmic-square margin and the geometric subdivision. The count of possible finer ancestors at a ratio $s$ costs at most a polynomial times $s^4$, absorbed by $e^{-c(1+\log K)^2\sqrt s}$ before the large-radius truncation, or use the full untruncated comparison of the centres. The resulting output kernel given the microscopic field uses $L_0$ alone. This replacement works jointly with the actual microscopic $\mathcal A,\mathcal R$.

In particular the law of $\mathcal A$ given $\mathcal R$ is approximated in integrated variation by a kernel of $L_0$: generate the simulated $\mathcal O$ and use the true law of $\mathcal A$ given $\mathcal O$. Indeed integrate (16) for the packet over the actual conditional $\mathcal O$ given $\mathcal R$, then change this last kernel by the joint simulation estimate. Since $S,L_0$ are both in $\mathcal R$, conditioning this comparison on them adds at most the same error. Finally
$$
         \mathbb E_\nu\|\mathcal L_\nu(\mathcal A\mid S,L_0)
                              -\mathcal L_\nu(\mathcal A\mid S)\|_{\rm TV}
                                     \le C h_K^2
$$
by [the central exchange at the sides](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides). For the joint table version, first average the packet argument by gauges in its own box. This leaves both relevant joint laws unchanged. It makes the table invariant under restriction of a flat twist to the packet, since the box is contractible. The two-component flat changes on $L_0$ extend as in that proof. In two copies given $S$ the exchange acts on the components meeting $L_0$, leaves the packet fixed, and exchanges the aligned readings of $L_0$ with failure probability at most $C h_K^2$. The packet has the required margin since $D/m\to\infty$. This concludes (1) by the triangle inequality.

In particular, for every bounded reading $H$ of this entire microscopic box the integrated square of the prediction gain from $S$ to $\mathcal R$ is at most $C\|H\|_\infty^2/\sqrt{\log(D/m)}+o(1)\|H\|_\infty^2$. If the packet is on the positive side and a prediction on the single spatial row is wanted, one also has the first-norm comparison of the predictions given $\mathcal R$ and $S$ directly from (1). No fixed positive time clearance was used at the last step. The theorem does not sum this bound over separate boxes covering a macroscopic surface.
