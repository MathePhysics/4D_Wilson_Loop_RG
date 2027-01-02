# Recovering the common orientation from the two sides

Use the straight Wilson RG and the [near-width columns](YM4_Relative_Orientation.md). All estimates before selection below are in the actual unselected law of $V_i$ on a fixed periodic cube. In particular the input to the integrations by parts is its positive, normalised, interacting density. We use the local action and chord-noise estimates of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2191) and the [local scalar comparison](../../Working/YM4_Local_RG.md). The statements below are conditional on those construction estimates. We need no independence among different angular positions.

In the notation of the orientation calculation let $a_i=uL^{-i}$, $w/a_i\asymp(\log i)^2$, and let $U_x$ transport from the inner end to the outer end in the coordinate direction $n$ transverse to a patch. Use $G$ compact connected simple and the adjoint representation in an orthonormal real basis. The goal here is the orientation in $G/Z(G)$.

There are side measurements $T_*$ extending $T$ of that calculation, made with the same rule of local completions and common proposals, and matrices $\widehat B_x$ determined by $T_*$, such that
$$
 \begin{split}
     \|P_{T_*} f-P_S f\|_2&=o(1),\\
     \sup_x\mathbb E_\nu\|\operatorname{Ad} U_x-\widehat B_x\|_{\rm HS}^2
                  &\longrightarrow0 .                              \tag{1}
 \end{split}
$$
Here $f$ is a fixed physical prediction in the sense of the [row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md). Work on a closed parameter square with spare margin in the transverse chart. The supremum is over the locations of individual columns and is outside the expectation. One can take values in $\operatorname{Ad}G$ by projection in a fixed tubular neighbourhood and use zero elsewhere, with the zero case of vanishing probability. The estimate also controls the average squared error over the whole square. The side data include simulation randomness coupled to the true history, as specified below.

The input missing from the nearest-neighbour estimate is a colour correlation across a distance of order $(\log i)^2$ in retained units. A **difference** of two parallel plaquette readings has a useful property: the inverse of the actual flat Hessian applied to its linear part decays fast enough to remove the outer boundary of a local calculation. We prove the correlation and the necessary fourth moment estimate first.

## Local equation for the retained Wilson density

Write $X=X_i$ for its strength, $c i^{1/4}\le X\le C i$, and set
$$
          R_i=\lfloor i^{1/64}\rfloor,\qquad b_i=(\log i)^6.
$$
On any box of fixed polynomial side in $i$ all plaquette defects are at most $b_i/\sqrt X$ except on an event of probability smaller than every power of $1/i$. For this version of [the small-cube bound](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect), take the compatible comparison cell count of order $(\log i)^2$. On passing fields the action cost for a specified larger defect is at least $c b_i^2$, and a failure costs $c X$ in the labelled bound. The volume allowance is $O((\log i)^8(1+\log i))$ for the absolute upper and lower estimates together. The local copying error is at most $C\exp(-c(\log i)^2)$, using the geometric margin allocation through the finer grids. Shortening costs $\exp(O(1+\log i))$ by stopping both periods at a sufficiently large bounded count on the shorter cube. The sixteenth root in the one-cell chessboard estimate and any fixed polynomial union preserve the claim. This uses exactly the argument for (2) in the orientation calculation with the smaller cell count and threshold specified here.

Let $\rho$ be the density of $V_i$ and $I=-\log\rho$. Use a root and coordinate paths $P_z$ from it to the sites of a box of radius $10R_i$ in the cover. For a positive link $e=(z,z+\hat\mu)$ use the directional derivative $\mathcal D_e^a$ by left multiplication at $e$ in the direction $\operatorname{Ad}_{P_z^{-1}}T_a$. The derivative varies just that link. The field specifying the direction is evaluated at the original configuration. Its Haar divergence is bounded by $C R_i$ by differentiating the path. The root frame at every site is obtained by $P_z$. On the preceding good event, links in this frame are $\exp(A_e/\sqrt X)$ with
$$
                          |A_e|\le C R_i^2 b_i .
$$
This follows by filling each return to the root, using at most $C R_i^2$ plaquettes. Extend $A$ by zero off the box. Let $Q$ denote the Hessian of the leading action on the cover at identity in this metric, acting on one colour. For $e$ in the box of radius $3R_i$,
$$
 \left| X^{-1/2}\mathcal D_e^a I-(Q A^a)_e\right|
 \le C\left((1+R_i^4 b_i^2)/\sqrt X +i^{-2}\right).                 \tag{2}
$$
The good event used here also requires absence of fixed-threshold defects throughout an $i^{40}$ enlargement and the global sparseness for the scalar comparison. These exclusions still cost less than every power of $1/i$.

Here are details of the local use of the density formula. In [IV, the scalar density](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2206), the log of the mandatory coefficient has the [local approximation (3)](../../Working/YM4_Local_RG.md#removing-a-group-of-failures-in-an-auxiliary-comparison). Its local terms cannot read $e$ on this event. For each short ordinary correction meeting $e$ freeze the active auxiliary argument at the base, using the rooted fold identity in [the proof of (7)](../../Working/YM4_Local_RG.md#a-regular-separating-region). The ordinary local derivative sum is then $O(1)$. Both comparisons hold for the base field and changes along the link of size at most $i^{-10}$: use the global sparseness at a smaller fixed threshold and the absence of defects on the enlarged patch. The changed plaquettes there remain below the fixed comparison threshold. There is no need to differentiate the variation error. In fact the exact log density has one-link second derivative bounded by $C(1+i)^2$ from its last normalised chord mixture. Take the first difference at $i^{-10}$ in a **fixed** direction at the base. This pays at most $C(1+i)^2 i^{-10}$ plus $C i^{10}e^{-c i^{24}}$ in recovering the derivative of the locally compared action, using its regular derivative bounds as well. For the leading action, first transform by the fixed site frames at the base. Records reaching outside the $10R_i$ box cost $C X e^{-cR_i}$ by the weighted derivative bound. Inside, Taylor expansion with the uniform third derivative sums in the regular chart gives (2), since the first derivative at identity vanishes and the linear part is the flat Hessian. The straight action is gauge invariant and the colour metric is invariant, so the Hessian has the stated colour-diagonal form. This argument does not treat $A$ as independent integration coordinates.

## A local curvature difference

Take two grid directions $1,2$ perpendicular to $n$ in the spatial plane of parameters. Let $P_{12}(z)$ now denote the plaquette holonomy, and let $\psi$ be a smooth conjugation-equivariant Lie algebra reading agreeing with the logarithm near identity and cut off inside its injectivity neighbourhood. Use
$$
 \begin{split}
  C_z&=\sqrt X\,\operatorname{Ad}_{P_z}\psi(P_{12}(z)),\\
  L_z&=C_{z+\hat n}-C_z,\qquad
  D=(\tau_{\hat n}-1)d_{12}.
 \end{split}
$$
Here $d_{12}$ is the ordinary oriented lattice curl on the 12 plaquette and the convention for $\tau$ is evaluation at the translated site. On the good box,
$$
     |L_z|\le C b_i,\qquad |L_z-(DA)_z|\le C R_i^4 b_i^2/\sqrt X.   \tag{3}
$$
For root paths of length $O(R_i)$ within the box (including paths not in the coordinate tree),
$$
  X^{-1/2}\mathcal D_e^a L_z^b
       ={\bf1}_{a=b}D_{ze}+O(C R_i^3(1+b_i)/\sqrt X) .              \tag{4}
$$
For (3) use the same bounded fillings to compare the reading in a different root path with the coordinate tree frame. In (4) a derivative of a transport acts by a bracket on a curvature of norm $O(b_i)$, whereas a derivative of the plaquette itself gives the signed incidence times the basis vector up to $O(R_i^2 b_i/\sqrt X)$ in this frame. The use of bounded smooth clips provides polynomial bounds on the exceptional event, including for all first derivatives. All paths used below are deterministic.

## Inverting only the linear part of the equation

The symbol $Q(p)$ vanishes on lattice gradients. On the orthogonal complement it is comparable to $\lambda(p)=\sum_\mu|e^{ip_\mu}-1|^2$, and its leading jet is $\kappa_i(|p|^2{\bf1}-pp^{\rm t})$ with $0<c\le\kappa_i\le C$. These are the [plaquette comparison and constant-flux jet of IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) with the [straight embedding](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2186) and a single physical coefficient. Derivative estimates at all fixed orders follow from the exponential support norm of the classical readings. In particular the symbol and every first derivative vanish at zero. Write $Q^\dagger$ for the inverse on the gradient complement and zero on gradients. On the infinite cover define
$$
        k_z=Q^\dagger D_z^*,\qquad
        K_i(z-z')=(D Q^\dagger D^*)_{zz'} .
$$
The Fourier multiplier of $k_0$ has symbol order zero at the origin because $D$ has a double zero. Thus in four dimensions
$$
  |k_z(e)|\le C(1+|e-z|)^{-4},\qquad
  |\nabla_{\rm lat} k_z(e)|\le C(1+|e-z|)^{-5}.
$$
Here the difference acts on positions of equally directed links. To check this, add the lattice gradient outer product to $Q$ to invert on the whole link space away from zero; this has no effect on $D^*$. On momentum annuli of radius $s$, derivatives of order $l$ of the inverse are bounded by $C_l s^{-2-l}$, by differentiation of the inverse and ellipticity. A dyadic annulus of the product with $D^*$ gives a Fourier coefficient bounded by $C_N s^4(1+s|e-z|)^{-N}$ by rescaling and integration by parts. A first lattice difference gives one more factor $s$. Sum the annuli.

In particular $Qk_z=D_z^*$. For $z$ in the central quarter of the box use a smooth cutoff $\chi$ equal to one up to radius $R_i$ and zero beyond $2R_i$, with derivatives on the scale $R_i$. We have
$$
           \|Q(\chi k_z)-D_z^*\|_{\ell^1}\le C R_i^{-2}.             \tag{5a}
$$
Indeed, in the transition annulus subtract the constant and the first moment of each row of $Q$. In the commutator the term with one derivative of $\chi$ and constant $k_z$ sums to zero. The second derivative times $k_z$ and the first derivative times a lattice difference of $k_z$ are $O(R_i^{-6})$ per link, using exponential row moments. Outside the enlarged annulus the error is exponentially small. The estimate (5a) by itself would allow an error of order $b_i$ when multiplied by the crude bound $R_i^2 b_i$ on $A$. Use the sharper **coordinate-tree bound** here:
$$
                         \|A\|_\infty\le C R_i b_i.                 \tag{5b}
$$
For a link in a coordinate tree gauge the paths to its endpoints have identical earlier coordinate segments. Move the single additional step through the subsequent segments. This sweeps at most $C R_i$ unit plaquettes, including negative coordinate steps by cancellation of consecutive inverses. This gives (5b) for every link of the box. Hence the pairing error is $O(b_i/R_i)$.

Finally $|K_i(z)|\le C(1+|z|)^{-6}$, and along the normal axis
$$
 K_i(d\hat n)=-\frac{80}{4\pi^2\kappa_i}|d|^{-6}+O(|d|^{-7}).      \tag{6}
$$
The symbol has leading homogeneous part $p_n^2(p_1^2+p_2^2)/(\kappa_i|p|^2)$ and remainder of order three with the corresponding differentiated estimates. The annulus argument bounds the latter by $O(|d|^{-7})$. The leading transform is $\partial_n^2(\partial_1^2+\partial_2^2)(4\pi^2\kappa_i|x|^2)^{-1}$ away from the origin, giving (6). A smooth low-frequency cutoff changes this expression by a rapidly decreasing error at infinity, by integration by parts on the complementary symbol after sufficiently many derivatives. These estimates concern the inverse in a finite-cutoff integration identity; no replacement of the probability law has been made.

## Second and fourth moments under the interacting law

Let $\Phi=\prod_{b=1}^p L_{z_b}^{c_b}$, $0\le p\le3$, with all points in the central quarter and the specified short root paths. In the unselected law one has
$$
 \mathbb E[L_z^a\Phi]
    =\sum_{b=1}^p{\bf1}_{a=c_b}K_i(z-z_b)
                 \mathbb E\!\prod_{d\ne b}L_{z_d}^{c_d}
                     +O(\eta_i),\qquad
        \eta_i=C i^{-1/64}(1+\log i)^{C_0}.                       \tag{7}
$$
Use (3), (5a) and (5b) to replace $L_z^a$ by $\sum_e \chi k_z(e)(Q A^a)_e$, using the same orientation index for link and kernel. Replace this by the corresponding derivatives of $I$ using (2). In these replacements take $A$ to be zero if the good event fails. All errors on its complement are negligible by the polynomial bounds on the clipped variables, the exact one-link scores and the path derivatives. The $\ell^1$ cost of the truncated $k_z$ is $O(\log(2+R_i))$. In particular the errors on the event are bounded by a constant times
$$
 (1+b_i)^5\log(2+R_i)\left(R_i^{-1}+R_i^4/\sqrt X+i^{-2}\right),
$$
which fits $\eta_i$ by the strength lower bound. Next use the exact identity
$$
 \mathbb E[(\mathcal D_e^a I)\Phi]
            =\mathbb E[\mathcal D_e^a\Phi+
                        (\operatorname{div}_{\rm Haar}\mathcal D_e^a)\Phi].
$$
There is no good-event indicator in this identity. After dividing by $\sqrt X$ the divergence cost is absorbed by the displayed error. Formula (4) and the product rule give (7), since $\chi=1$ on the incidences of the other plaquettes. No invertibility on gauge directions, boundary condition at infinity on a sampled connection or estimate of a macroscopic field norm is used.

## A side measurement of the adjoint transport

For each $x$, take $N_i=\lfloor i^{1/128}\rfloor$ consecutive parameter sites in a coordinate line starting at $x$. The resulting points and their two ends are in the central quarter of the preceding box for all sufficiently large $i$, centring it at the inner end of $x$. A spare chart margin allows the same rule at the boundary of the chosen parameter square. For each site $k$ in this line take the pair of curvature differences at its two end sites $z_k^\pm$, with the same oriented spatial 12 plaquette and the same forward normal difference. Both end readings, including their one extra normal step, are well within the observed spatial sides.

First use true coarse links. Let $C_k^-$ denote this difference transported to the inner end of $x$ along the inner end paths of [the orientation calculation](YM4_Relative_Orientation.md), and $C_k^+$ the one transported to the outer end of $x$ along the outer end paths. Here the difference itself uses the single normal link to return its second plaquette to its first site. They are column vectors in the real Lie algebra basis. To apply (7) choose paths to the outer readings which first cross on $U_x$ and then follow just these outer paths. All paths have length $O(N_i+(\log i)^2)=O(R_i)$. Thus $L_k^-=C_k^-$ and $L_k^+=\operatorname{Ad}U_x\,C_k^+$ are the two readings in a common root frame in (7).

Let
$$
 c_x=N_i^{-1}\sum_k K_i(z_k^--z_k^+),\qquad
 B_x^0=(N_i c_x)^{-1}\sum_k C_k^-(C_k^+)^{\rm t}.
$$
No unobserved transport is used in the formula for $B_x^0$. The displacement in each pair is exactly in direction $n$, of length between positive constants times $(\log i)^2$. Hence (6) gives $-c_x\asymp(\log i)^{-12}$ uniformly. The sign is relevant in using this estimator.

In the unselected expectation, (7) gives
$$
 \mathbb E[L_k^-(L_k^+)^{\rm t}]
                          = K_i(z_k^--z_k^+){\bf1}+O(\eta_i).
$$
For two such products at $k,l$ apply (7) with $p=3$ and then $p=1$. The within-pair term cancels the product of the two means up to $O(\eta_i)$. Each remaining product contains two kernels across $k,l$, whose point separations are at least $|k-l|$ in parameter units. The covariance of any two matrix entries is therefore bounded by $C(1+|k-l|)^{-12}+C\eta_i$. This includes the diagonal. Consequently
$$
 \mathbb E\|B_x^0-\operatorname{Ad}U_x\|_{\rm HS}^2
   =\mathbb E\|B_x^0(\operatorname{Ad}U_x)^{\rm t}-{\bf1}\|_{\rm HS}^2
      \le C(\log i)^{24}(N_i^{-1}+\eta_i).                        \tag{8}
$$
The equality is pointwise orthogonality, so the estimate passes to the selected expectation with the fixed density bound. This uses no selected integration by parts.

Finally replace the end readings and their transports by the local side copies using the common seeds of the orientation calculation. Include those copies in $T_*$. The paths along the end surfaces consist of bounded segments; each copied link is computed in its own $cw$ neighbourhood inside $L_0$. The probability of any error for one estimator is bounded by $C N_i e^{-c'(\log i)^2}$ by a union bound over its needed links. All matrices before projection have at most polynomial norm in $i$ by the global clip on the plaquette logarithm. Thus this replacement preserves (8) with a negligible additive error. The copies use no fine input other than $L_0$, so the first assertion of (1) follows by exactly the [side lift comparison](../03-Conditional-prediction/YM4_Missing_Link_Response.md#the-extra-observation-on-the-sides). Equivariance of the simultaneous coupling under site gauges is obtained by common gauge randomisation as in the orientation calculation. The matrix $B_x^0$ transforms at its two end sites, as does $\operatorname{Ad}U_x$. All norms in (8) are invariant.

## Scope for the conditional covariance

In particular, two copies drawn independently given $T_*$ have relative transport converging to the identity in the adjoint representation, in expected squared distance at each column uniformly in its location. This follows by the triangle inequality through the common estimator. An undetermined order-one rotation common to a patch in $G/Z(G)$ is excluded in this sense. The adjoint cannot see a central multiplier.

For any uniformly bounded scalar function of the orientation array and $T_*$ with a common Lipschitz constant in the root mean square adjoint distance, its value can be replaced in second norm by a function of $T_*$ alone. Apply (8) and average over the array, using nearest projection to the compact matrix group on its fixed tubular neighbourhood and a bounded choice elsewhere. In particular the pairing of that scalar with $f-P_S f$ vanishes by (1) and the uniform second-norm bound on $f$. For an invariant scalar the estimator may be averaged over the gauge frames. This is a statement about these response functions. The estimate gives neither total variation concentration of a continuous matrix at a point nor approximation of an arbitrary sequence of bounded tables on the array. It does not yet bound the response to fluctuations magnified with the cutoff or to the other variables in the aperture.
