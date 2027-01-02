# Distinct time steps in the signed Wilson comparison

Use the selected Wilson functional, with the cutoff, period, selector separation and selector index limits in that order. Here the microscopic mesh is $\epsilon$, and $h$ always denotes the width in [the spherical problem](../Archive/09-Boundary-inequalities/YM4_Spherical_Means.md). The construction below uses the gauge-invariant transfer for the compact groups of the Wilson construction.

The two-row insertion of a matrix $A$ against a positive Wilson transfer $S$ is the kernel ratio $(AS)(x,y)/S(x,y)$, as in [the local insertion identity](../../LATTICE_MASS_GAP.md#L5661). We use the difference of the two endpoint actions. There are two issues for the spherical comparison. A selected vacuum need not be a Perron eigenvector at the initial cutoff, and a two-row ratio need not have a uniformly bounded second moment. We give the selected normalisation and eliminate the same-step second moment from the full optimised signed expression.

## A reversible transition with the selected vacuum equal to one

Use the stationary transition $\mathsf P$ and marginal $p$ of [the one-face construction, (13)–(15)](../Archive/10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup). Here $p$ also denotes the probability measure. In $L^2(p)$ let $w$ be the normalised conditional mean of the positive upper selector, so that the representative of the vacuum is $w$. At fixed selector stage use $0<\delta\le g\le M$ and denote by $b$ an empty time margin before the selector. Thus $c_g\le w\le C_g$ with constants depending only on those bounds, and
$$
   \|(\mathsf P-1)w\|_2\le C_g\epsilon/b .
$$
Indeed $w=\mathsf P^k v$, $k\ge b/(2\epsilon)$, $\|v\|_2\le M/\delta$, and $(1-x)x^k\le 1/(k+1)$ on $[0,1]$. The margin tends to infinity before the selector bounds are removed.

At this very cutoff put
$$
  c=(w,\mathsf P w),\qquad d\pi=c^{-1} w(\mathsf P w)\,dp,\qquad
  Q f=\frac{\mathsf P(w f)}{\mathsf P w}.
$$
This is a reversible Markov transition. The unitary $U:L^2(\pi)\to L^2(p)$ given by multiplication by $\sqrt{d\pi/dp}$ satisfies
$$
 U Q U^{-1}=M_l\mathsf P M_l,\qquad l=\sqrt{w/\mathsf P w}.
$$
In particular $0\le Q\le1$ and $Q1=1$. The two-row law is the original stationary law multiplied by $w(x)w(y)/c$. The conditional Wilson history between the ends at this step is unchanged. The extra weights can depend on the whole row.

We have $\|l-1\|_2+\|U1-w\|_2\le C_g\epsilon/b$. For any uniformly bounded family $f$, telescoping against the powers of the Markov contraction $\mathsf P$ gives
$$
   \|(U Q^m U^{-1}-\mathsf P^m) f\|_2
                \le C_g m\epsilon\,\|f\|_\infty/b .               \tag{1}
$$
Indeed expand $M_l\mathsf P M_l-\mathsf P$ with one factor $M_{l-1}$ at a time, and use the uniform bound on $l$. Use this first on the normalised conditional means of bounded upper readings. Initial representatives for divided lists are obtained by the [fixed-depth Wilson restarts](../Archive/10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions). The bound in (1) is taken through selector separation at fixed reading bound and fixed selector bounds. Differences of the restarts are then controlled in the initial norm by the reflected estimates there, and both powers are contractions. This gives on the selected completion the isometry $j_*=U^{-1}j$ in the ordered Hilbert limit with
$$
          j_*1=1,\qquad (Q^{\lfloor t/\epsilon\rfloor})_{\mathcal U} j_*
                          = j_* T_t,\qquad t>0 .                 \tag{2}
$$
The $U^{-1}$ here acts along the sequence. The bounds used for a fixed bounded reading may depend on the lower selector bound since the separation limit comes first. This proof uses [the divided correlations](../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129) and [the selected limits](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625) in the construction of $j$. It makes no comparison in supremum norm on undamped Wilson insertions.

## The difference of the two endpoint actions

Use the symmetric kernel $q(x,y)$ of $Q$ relative to $\pi$ and the stationary process $(X_m)$ with this transition. At each cutoff $q$ is bounded above and below by positive constants which need not be uniform. Use the site-averaged transfer and gauge-invariant columns. For any bounded Hermitian matrix or operator $A$ on this row space put $a=A1$ and
$$
       D_A(x,y)=\frac{(AQ-QA)(x,y)}{q(x,y)} .
$$
The numerator is Hilbert–Schmidt at any fixed cutoff, so the ratio exists almost everywhere and is square integrable there. All operators on invariant vectors can be extended by zero on their orthogonal complement. This gives gauge-invariant scalar readings. Since $D_A(y,x)=-\overline{D_A(x,y)}$, the two conditional expectations are $(1-Q)a$ at the starting row and $-\overline{(1-Q)a}$ at the final row.

Write $D_A(m)=D_A(X_m,X_{m+1})$. For Hermitian $A,B$ and every $m\ge1$ the exact formula is
$$
  -\mathbb E[D_A(0)D_B(m)]
       =\langle(1-Q)a,Q^{m-1}(1-Q)b\rangle_\pi,\qquad b=B1 .   \tag{3}
$$
There is **no conjugation** in the product on the left. Condition on the two intervening rows, using just one row at $m=1$, then use the Markov property. The endpoint reversal gives the conjugation on the right. In particular the matrix of the negatives of these products is positive for each $m\ge1$, for either time parity together. The diagonal kernel of a general Hermitian operator need not be specified.

Equation (3) removes the part of each reading orthogonal to the two endpoint spaces. Concretely if the vacuum column is real and the operator real, then
$$
      D_A(x,y)=a(x)-a(y)+C_A(x,y),\qquad
      \mathbb E[C_A\mid X_0]=\mathbb E[C_A\mid X_1]=0 .
$$
Either occurrence of $C_A$ in (3) is zero after expectation. This need not hold on a common step. For complex columns (3) uses the two conditional expectations directly.

For $k\ge0$ summation gives
$$
   -\frac1\epsilon\sum_{m>k}\mathbb E[D_A(0)D_B(m)]
          =\left\langle a,\frac{1-Q}{\epsilon} Q^k b\right\rangle_\pi .
                                                                  \tag{4}
$$
The sum is absolutely convergent by positivity on the diagonal and Cauchy–Schwarz. No inverse power or spectral gap is needed. The entire expression is independent of the actions of $A,B$ on the complement of $1$ once $a,b$ have been fixed.

## Removing the cutoff and summing in radius

For centred $a,b\in\operatorname{Dom}H^{1/2}$ choose row representatives of $j_*a,j_*b$, subtracting their means, and first apply $\lfloor v/\epsilon\rfloor$ powers of $Q$ to both, with $v>0$. Any such centred column $u$ is the column of a bounded Hermitian operator, for instance $|u\rangle\langle1|+|1\rangle\langle u|$. This realisation only serves to evaluate (4). Membership in a ball is always imposed on the original Wilson kernel. The rank-two formula has no spatial locality assertion.

For $k=\lfloor t/\epsilon\rfloor$ the ordered limit of (4) is
$$
            \langle H^{1/2}a,T_{t+2v}H^{1/2}b\rangle .             \tag{5}
$$
Indeed on $x=e^{-\epsilon E}$ the scalar multiplier $(1-x)x^{k+2\lfloor v/\epsilon\rfloor}/\epsilon$ tends uniformly to $E e^{-(t+2v)E}$. The high-energy tail is bounded by $E e^{-vE}$ for small $\epsilon$, including the zero spectral value of $Q$ by continuity. Apply (2) and polynomial approximation in the heat. Remove $v$ after these limits by the half-energy hypothesis. For fixed $t>0$ one can instead take $v=0$ from the start, even on arbitrary centred columns. Thus coincident steps never have to be used, including for the full initial energy.

This applies simultaneously to the actual optimal columns. For clarity let $F$ be off the vacuum with a lower spectral cutoff, put $a=H^{-1/2}F$, and let $P_r$ be the unrestricted projection from the spherical question. Put
$$
    B_h(r)=P_r-\frac1{2h}\int_{-h}^h P_{r+t}\,dt,\qquad
    b(r)=H^{-1/2}B_h(r)F .
$$
These inverse powers exist. For any physical real energy column $z\in\operatorname{ran}P_{2R}$, the symmetrised spatial autocorrelation vanishes beyond distance $4R$ by differentiated locality. Fourier inversion and the translation spectrum give $\|\mathbf1_{[0,l]}(H)z\|^2\le C(Rl)^3\|z\|^2$, hence $\|H^{-1/2}z\|\le C\sqrt R\|z\|$. The bound passes to the closure. In (5) for $b(r)$ one may therefore use genuine near-maximisers for $P_r F$ and the neighbouring projections in energy norm, centring the corresponding kernels. They approximate the ordinary columns as well.

For any bounded measurable real $\alpha$ on the radius interval $I$, $|\alpha|\le1$, form the signed pairing with $a$ and $b(r)$ integrated against $\alpha(r)\,dr$. Its contribution from the first $\lfloor h/\epsilon\rfloor$ **distinct** step separations, in the limits above, is exactly
$$
                  \int_I\alpha(r)((1-T_h)F,B_h(r)F)\,dr .          \tag{6}
$$
The parentheses denote the real scalar product. In fact take the difference of (4) at $k=0$ and $k=\lfloor h/\epsilon\rfloor$ before taking limits. Take finite simple approximations in $r$ to the limiting columns first, using (5) for each finite sum. For example replace each increasing projection by step functions on intervals of mesh $\eta$. The integrated squared error on $F$ is at most $\eta\|F\|^2$ for one endpoint choice by orthogonality of the increments, with the same bound after radial averaging. This gives the limit for every $\alpha$ uniformly in its bound. There is no exchange of a limiting supremum with a cutoff integral.

Because $B_h(r)$ is contractive and supported on $P_{r+h}-P_{r-h}$, the absolute value of (6) is bounded by
$$
                     2h\|F\|\|(1-T_h)F\| .                       \tag{7}
$$
This follows by integrating the squared action of the supporting projection on each argument. Remove the lower energy cutoff on $F$ by the same bound for mixed pairings with arbitrary arguments, and drop any vacuum component of the original input. This removal is made in the integrated form, without asserting $H^{-1/2}F$ exists for an arbitrary input. Taking the spatially averaged difference instead of $B_h$ uses the same support and contraction bounds.

Thus all distinct separations through the comparison width have the required bound for the full physical signed optimisation. The longer separations still give $\int_I\alpha(r)(T_h F,B_h(r)F)\,dr$. The bound (7) for the shorter ones also follows from the elementary heat replacement in [the spherical note](../Archive/09-Boundary-inequalities/YM4_Spherical_Means.md#what-follows-from-translation-covariance). The microscopic result here is removal of both the coincident-step norm and all terms invisible at the two endpoints. No bound on the remaining longer-separation integral follows from the sign in (3), since its two arguments differ.

## Keeping a joint insertion between the two differences

There is a distinction between a third insertion and changing one of the two endpoint representatives. For a bounded kernel $X$ on the row put $J_X=(XQ)(x,y)/q(x,y)$. For integers $m,n\ge1$,
$$
 -\mathbb E[D_A(0)J_X(m)D_B(m+n)]
             =\langle (1-Q)a,Q^{m-1}XQ^n(1-Q)b\rangle .          \tag{8}
$$
This follows by conditioning to the middle step from each end. In contrast with (3) it retains the action of $X$ beyond its vacuum column. Summing over $m>k$, $n>l$ gives $\langle a,Q^k X Q^{l+1} b\rangle$ for centred $a,b$. Use rectangular partial sums. The powers of $Q$ converge strongly to the projection on constants at fixed cutoff by strict positivity and reversibility. The formula also follows by keeping the finite geometric differences at both ends and taking the two limits separately.

For a fixed bounded Wilson kernel $X$ the ordered limit of this last sum, with $k=\lfloor s/\epsilon\rfloor$ and $l=\lfloor t/\epsilon\rfloor$, is
$$
                   \langle a,T_s X T_t b\rangle ,
                   \qquad s,t\ge0 .                              \tag{9}
$$
Here one can use representatives of $X$ of norm at most $\|X\|$. On a countable dense family, take an orthonormal basis of its closed span enlarged by all the stated images and adjoint images, including all desired heat displacements and $1$. Use finite compressions in this basis. At any fixed dimension orthonormalise the representatives in (2) by the inverse square root of their Gram matrix on the indices where it is invertible, starting with $1$. These changes tend to zero at fixed dimension. Increase dimension sufficiently slowly along the ordered extraction. This gives the stated bound and convergence of matrix elements, in fact convergence on the chosen vectors by the converging compressed norms. At $t=0$, $Q$ itself converges to the identity on representatives of $j_*$ by comparison of $1-Q$ with $1-Q^{\lfloor u/\epsilon\rfloor}$ at any fixed $u>0$, then $u\downarrow0$. This proves (9), without any regularity of the microscopic ratios in probability norm. In a fixed finite product use the same construction for its intermediate vectors. This argument does not assert spatial support for these matrices.

The following order identity concerns the **physical** assignments. Let $0<r<2R$, let $A=A^*$ and $X$ be strictly interior kernels, with $A1$ centred and of finite half-energy. Take $X$ differentiable in time in operator norm, as holds for a bounded kernel averaged with a smooth compact time density inside its clearance. For $z\perp_{\mathbb R}\operatorname{ran}P_r$ in the half-energy domain, put $\eta=H^{1/2}z$. Then
$$
                \langle\eta,A X1\rangle
                    =-\langle X^* A1,\eta\rangle .               \tag{10}
$$
Indeed both Hermitian parts of $A X$ are available after small common real time averages. Apply orthogonality and remove that average in ordinary norm, putting the half power on $z$. The complex equation follows by combining the two parts. With $a=H^{1/2}A1$ this gives
$$
  |\langle\eta,A X1\rangle|
          \le C\big(\|X\|+\sqrt{R\|X\|\|[H,X]\|}\big)\|a\|\|z\| .
                                                                  \tag{11}
$$
To see this use the integral of $\|(e^{iuH}-1)X^*A1\|^2/u^2$ in $u$ for the squared half-energy, up to a numerical factor. Split off $X^*(e^{iuH}-1)A1$. The other term is bounded in norm by $\min(2\|X\|,|u|\|[H,X]\|)\|A1\|$. Integrate and use the inverse half-energy bound above. The right side of (10) therefore extends in the energy norm of $a$ and the ordinary norm of $z$. This controls the order with $A$ acting on $X1$ even for a sequence of near-maximisers with unbounded kernel norms.

For instance for $I=(R/2,3R/2)$ take $a=(P_r-P_{r-h})F$, $z=(P_{r+h}-P_r)G$ in the extended pairing. For any measurable family $X_r$ of strict interior kernels satisfying the preceding smoothness with $\|X_r\|+\sqrt{R\|X_r\|\|[H,X_r]\|}\le1$, its integrated absolute value is bounded by $Ch\|F\|\|G\|$ by Cauchy–Schwarz on the two radial increments. If $G$ is replaced by $(1-T_h)G$ the corresponding heat difference appears on the right. The extension uses the right side of (10), without specifying an operator product for a limiting optimiser.

In (9), replacing the zero time in a product by a positive intervening heat does not preserve the argument of (10). In particular $A T_t X1$ does not result from a product of the two interior kernels by the Gram rule. The identity does not allow its two factors to be reversed across $T_t$.

## Moving a positive interval past the bounded insertion

There is one change of order which does have the full rate, integrated over the whole radius range. Let $Y_r=P_r-P_{r-h}$, $Z_r=P_{r+h}-P_r$. Use an arbitrary measurable family of bounded kernels $X_r$ with two norm derivatives in time and
$$
       R\|[H,X_r]\|+R^2\|[H,[H,X_r]]\|\le1 .
$$
For example compact smooth averages of bounded measurements at a fixed fraction of $R$ have this bound up to a fixed constant. For every $0\le b\le h$,
$$
 \int_I\left|\left\langle Z_r G,\
        H^{1/2}[T_b,X_r]H^{-1/2}Y_r F\right\rangle\right|\,dr
       \le C h\|G\|\|(1-T_h)F\| .                               \tag{12}
$$
Here both increments retain all their competitors. The integrand compares two placements of heat with the insertion in between, with the kernel producing the inner trial still acting on the vacuum.

Indeed use $[T_b,X_r]=-\int_0^b T_{b-u}[H,X_r]T_u\,du$ by differentiating on the generator domain. The estimate used in (11) for $[H,X_r]$ gives
$$
    \|H^{1/2}[T_b,X_r]H^{-1/2}Y_r F\|
                          \le C(b/R)\|Y_r F\|.
$$
In applying the estimate, $T_uH^{-1/2}Y_r F$ has ordinary norm at most $C\sqrt R\|Y_r F\|$ and half-energy norm at most $\|Y_r F\|$. Thus the integral converges also in the form norm. Cauchy–Schwarz in $r$ bounds the integral in (12) by $C h(b/R)\|G\|\|P_{2R}F\|$. Finally $\|P_{2R} F\|\le C(R/h)\|(1-T_h)F\|$ by [the local inverse-energy bound](../Archive/09-Boundary-inequalities/YM4_Spherical_Means.md#where-an-excess-can-come-from-in-the-full-wilson-optimum).

This estimate controls a change in the heat placements in (9) for the same operator order. It gives no estimate for interchanging $A$ and $X$ in (10) at positive intervening heat.

## Failure of a norm bound for the reversed order even with two positive heats

Fix any open double cone in the selected nontrivial Wilson vacuum. For all sufficiently small **fixed** $s>0$ there is no finite constant in
$$
        \|H^{1/2}T_s A T_s X1\|
                        \le C_s\|H^{1/2}A1\| .                    \tag{13}
$$
One may take $A$ centred Hermitian and $X$ Hermitian, both smooth in time and strictly assigned in this cone. The counterexample has uniformly bounded operator norms of $X$ and of its first two time derivatives. In fact one fixed smooth $X$ suffices. The same failure holds without the leftmost half power. The assertion concerns the order in (13), before any exterior projection.

Take a bounded centred Hermitian $B$ in a smaller cone with $w=B1\ne0$. Such a $B$ exists by [nontriviality in the selected construction](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1473) and vacuum separation. It can first be smoothed by a compact real time average, keeping $w\ne0$. In particular $\|H^{-1/2}w\|<\infty$ by the spatial estimate applied to $H^{1/2}w$ with the inverse energy power one. The exponent $3$ in that estimate suffices.

No $e^{cH}w$ exists in Hilbert norm for $c>0$. Otherwise the scalar time correlation with any fixed spatial translate would be real analytic through the whole real axis. At every sufficiently large spatial displacement it is real on an open time interval by locality, hence real for all real times. Its Fourier measure has positive frequencies and no vacuum atom, so vanishes. At positive heat the spatial correlation is real analytic by the forward spectrum, hence also vanishes at zero displacement, contradicting $w\ne0$. Consequently there are integers $L\to\infty$ along which
$$
            \|\mathbf1_{[L,L+1]}(H)w\|^2\ge e^{-o(L)} .           \tag{14}
$$
Indeed a uniform exponential upper bound on all sufficiently late unit intervals would give an exponential moment.

Choose $b>0$ so small that time shifts through $2b$ preserve the strict assignment. Take a real even smooth probability density $g$ in $(-b,b)$ with $\widehat g\ge 1/2$ on $[-1,1]$. For $m=\lfloor bL\rfloor$ let $k_L$ be its convolution with $m$ copies of the uniform probability density on $[-b/m,b/m]$. Set
$$
       S_L=\int e^{-iLt} k_L(t)\,\alpha_t(B)\,dt,\qquad u_L=S_L1 .
$$
All fixed orders $j$ of time derivatives have norm at most $C_j(1+L)^j$ by differentiating the weight and placing derivatives of $k_L$ on $g$. The multiplier on $w$ is
$$
             \widehat g(E-L)\operatorname{sinc}(b(E-L)/m)^m .
$$
It is bounded below by $1/4$ on $[L,L+1]$ for large $L$. The adjoint multiplier has $E+L$ in place of $E-L$. For $E\ge0$ the sinc has modulus at most $\sup_{v\ge1}|\operatorname{sinc}v|<1$, and $\widehat g$ is rapidly decreasing. Thus for some $c>0$ independent of $L$,
$$
      \|S_L^*1\|+\|H S_L^*1\|\le C e^{-cL},\qquad
      \|H^{-1/2}u_L\|\le\|H^{-1/2}w\| .
$$
These are scalar transforms of fixed selected correlations for each $L$. No frequency limit is taken at the lattice cutoff.

Use $A_L=S_L S_L^*-\|S_L^*1\|^2\,1$. The product rule gives $\|A_L1\|\le Ce^{-cL}$ and $\|H A_L1\|\le C(1+L)e^{-cL}$. Thus $\|H^{1/2}A_L1\|\le C(1+L)^{1/2}e^{-cL}$. Yet
$$
\begin{split}
 \langle u_L,T_s A_L T_s u_L\rangle
    &=\|S_L^*T_s u_L\|^2-\|S_L^*1\|^2\|T_s u_L\|^2\\
    &\ge |\langle u_L,T_s u_L\rangle|^2-Ce^{-2cL}\\
    &\ge 4^{-4}e^{-2s(L+1)-o(L)}-Ce^{-2cL}.
\end{split}
$$
In the second line keep just the vacuum component. For $0<2s<c$ use $H^{-1/2}u_L$ in the first slot to bound the norm in (13) from below with $X=S_L$, or $u_L$ if the half power is omitted. Division of $S_L$ by any fixed power of $1+L$ leaves the exponential contradiction. At least one Hermitian part gives at least half the lower bound for the norm. The operators can also be simultaneously rescaled to have the derivative bounds used in (12).

For the fixed-$X$ assertion use the real Fréchet space of Hermitian kernels in a fixed slightly larger interior cone which are smooth in norm under time translations, with the sup norms of the operator and all its successive derivatives at zero as seminorms. Completeness follows from the fundamental theorem of calculus on the orbits, since translations act isometrically. Apply uniform boundedness to the continuous linear maps $X\mapsto H^{1/2}T_s A_L T_s X1/\|H^{1/2}A_L1\|$ there. The denominators are nonzero for large $L$ by the lower bound and separation. Equicontinuity would bound the maps by finitely many seminorms, contradicted by the polynomial derivative costs just proved. The same argument works for the version without the half power.

The vector in the first slot of the lower bound has no prescribed exterior condition. Thus this obstruction does not contradict (10) and does not disprove (S).

## One microscopic step at a prescribed radius

The following projection estimate keeps the time step equal to the original Wilson mesh through the ordered limits. In particular it concerns the same-step second moment, which (3) discarded. We use the reversible normalisation at the start of this note. Keep the intervening temporal links with their original conditional distribution, independently from step to step given the rows. Time reversal reverses them as well as exchanging the two spatial rows.

For a spatial set $S$ let $P_{\epsilon,S}$ be conditional expectation on the links of **one step** in $S$, including both ends and the temporal links there. Allow arbitrary joint functions changing with the cutoff. Let
$$
  Z_\epsilon(f)=\frac{f_\epsilon(X_1)-f_\epsilon(X_0)}{\sqrt{2\epsilon}}.
$$
For $f$ of finite energy use representatives of $j_* f$ with
$$
      \lim_{\rm ord}\|Z_\epsilon(f)\|^2=e(f)=\|H^{1/2}f\|^2 .    \tag{15}
$$
Such representatives exist. In particular if $f=g(H)u$ for a continuous bounded $g$ vanishing at infinity with $E|g(E)|^2\to0$, apply $g(-\epsilon^{-1}\log Q)$ to any representative of $j_*u$, using zero on the kernel. Indeed the scaled squared multiplier is $(1-e^{-\epsilon E})|g(E)|^2/\epsilon$ and has uniformly negligible tail. Use (2) by continuous approximation in a positive heat, then approximate form vectors by heat regularisation. Two choices in (15) differ by a term tending to zero in the increment norm. To see this truncate at bounded energy first with continuous cutoffs. The low parts agree there and (15) bounds the remaining squared norms by the corresponding tails of the limiting energy. These facts avoid dividing an ordinary convergence error by $\epsilon$.

For $S=\{x:\big||x|-R\big|\le d\}$ and a column with energies at most $\lambda$,
$$
 \limsup_{\rm ord}\|P_{\epsilon,S}Z_\epsilon(f)\|^2
                       \le C\min(1,d\lambda)e(f).                \tag{16}
$$
Here $f$ need not be measurable on $S$. For the exterior take $f=A\Omega$ real on the selected row with $e(f)<\infty$ and $A=A^*\in M_{R+d}$. With the single-cut hypotheses of [the exterior calculation](../Archive/10-Time-faces/YM4_Exterior_Histories.md), for each of its allowed joint exterior sets $E$,
$$
                 \lim_{\rm ord}\|P_{\epsilon,E}Z_\epsilon(f)\|^2=0.         \tag{17}
$$
This includes a compact part of a strictly separated half-space. It also includes the six groups $\pm x_j>b+\eta$, $|x_i|<b-\eta$ for $i<j$ in any fixed compact box, with $b>R+d$ and $0<\eta<b-R-d$. Both (16) and (17) concern the selected limits, with $d$ and the spatial geometry fixed first.

### From a single step to a physical interval

Here is the point that permits a microscopic supremum in these statements. For an antisymmetric step reading $I$ of norm one write $I_k$ for the same reading on successive steps. Put $r(X_0)=\mathbb E[I_0\mid X_0]$. Reversibility and time reversal of the auxiliary links give
$$
     \mathbb E[\overline{I_0}I_j]=-\langle r,Q^{j-1}r\rangle
                \le0\quad(j\ge1),\qquad
        \left\|m^{-1/2}\sum_{k<m} I_k\right\|\le1.              \tag{18}
$$
In this identity antisymmetry means a minus sign under reversal, also for complex variables. Use (18) for the normalised projection of $Z_\epsilon(f)$ itself, omitting zero projections. The projection is antisymmetric since the observed sigma field is preserved by reversal. With $L_m=m^{-1}\sum_{j<m}Q^j$ the exact pairing of that sum with $(f_\epsilon(X_m)-f_\epsilon(X_0))/\sqrt{2m\epsilon}$ is the pairing of $I_0$ with the normalised one-step difference of $L_m f_\epsilon$. In fact the two endpoint terms at index $j$ involve $Q^j$ and $Q^{m-1-j}$ respectively, with opposite signs before subtraction.

Let $t>0$ be fixed on the compatible mesh and take $m=t/\epsilon$. The difference from the desired one-step pairing is therefore at most
$$
    \|\epsilon^{-1/2}(1-Q)^{1/2}(1-L_m)f_\epsilon\|.
$$
Its squared ordered limit is
$$
          \int E\,\left|1-\frac{1-e^{-tE}}{tE}\right|^2 d\mu_f(E),
                                                                    \tag{19}
$$
by (15) and the bounded energy truncation just used. This tends to zero with $t$. The summation cost in (18) is independent of the mesh, the operator rank and the shapes of the observed sets.

At the fixed $t$ the grouped reading is a function of the whole history in $S$ during $[0,t]$. Write $P_{S,t}$ for the projection on the closed space of bounded families of such readings in the selected probability. Then
$$
 \limsup_{\rm ord}\|P_{\epsilon,S} Z_\epsilon(f)\|
       \le \frac{\|P_{S,t}(V_t j_*f-j_*f)\|}{\sqrt{2t}}
                   +\text{the square root of (19)} .            \tag{20}
$$
Here $V$ denotes the path translations, with the usual identification of the selected row. We detail this identification for changing observations.

On $m$ steps the stationary $Q$ probability has density relative to the $\mathsf P$ chain
$$
      \frac{w(X_0)w(X_m)}{c}
                 \prod_{j=1}^{m-1}\frac{w(X_j)}{\mathsf P w(X_j)} .
$$
Its first-norm distance to the same expression without the product is $O_g(t/b_{\rm sel})$, where $b_{\rm sel}$ denotes the initial empty selector margin. Telescope one factor at a time, using the full initial $Q$ segment. More explicitly for the product through $j-1$ the initial weight $w(X_0)$ times this product, after multiplication by $w(X_j)/c$, is exactly the density of the $j$-step stationary $Q$ law. The remaining endpoint ratio is bounded at fixed selector bounds. Apply the bound on $(\mathsf P-1)w$ above to the removed factor, using stationarity and the bounded marginal density. The two endpoint weights without the product are supplied by the two outside selector halves in the original chain. Displacing a half by a fixed $t$ costs $o(1)$ before concentration by the [one-face argument](../Archive/10-Time-faces/YM4_Remote_Face.md#passage-to-the-selected-heat-semigroup). For clarity, two bounded upper readings at fixed selector parameters may first be put outside the interval by shifting the selector only. The conditional expectations of each selector at the two ends differ in second norm by $o(1)$, by $\langle w,(1-\mathsf P^m)w\rangle=O_g(t/b_{\rm sel})$. Mixed pairings with a row column at either end follow first for the conditional means of bounded restarts. Undo the conditioning on the side of that endpoint away from the interval for an exteriorly oriented restart. For the other orientation reflect the restart at its own row, which has the same conditional mean. Then use [the local total variation comparison through the joins](../Archive/10-Time-faces/YM4_Remote_Face.md#two-independent-histories-from-a-single-time-face) on bounded readings, followed by selector separation, concentration and removal of the restart error in second norm. This is the row and history realisation of (2).

No total variation comparison is applied to the unbounded sum in (18). At fixed $t$ first approximate the endpoint difference by a bounded variable of bound $B$, with arbitrarily small second-norm error, by the row construction. The part of a unit second-norm reading above height $K$ pairs with this bounded approximation at cost at most $B/K$. Its radial clip is an allowed bounded family on the history with second norm at most one. Pass to the ordered limits with this clip, then increase $K$ and remove the approximation. This proves (20).

### Application in space

Equation (17) follows from (20) and [the full history bound and its clipping argument](../Archive/10-Time-faces/YM4_Exterior_Histories.md#removing-the-bound-on-the-number-of-labels). For the six groups use the extension to [edges and corners](../Archive/10-Time-faces/YM4_Exterior_Histories.md#including-edges-and-corners). Stationarity divides the summed squares there by the number of intervals. Only after taking the ordered limits send $t$ to zero through subdivisions of a fixed interval.

For (16) take $t=B_0/n$ and put all $n$ successive increments of $j_*f$ in one vector $Z$. Use the same spatial cells, walls $W$, two time faces and translations $u$ as in [the energy bound for the connected layer](../Archive/07-Grids-and-energy/YM4_Grid_Energy.md#energy-for-a-connected-spherical-layer) with displacement length $1/\lambda$. For $d\lambda\ge1$ contraction suffices. Write $P_{S+u}$ for projection on all the histories on the translated layer over the whole interval. The $N$ projections satisfy, for every vector $Y$ of readings,
$$
   N^{-1}\sum_u \|P_{S+u}Y\|^2
            \le C d\lambda \|Y\|^2+\|P_WY\|^2 .
$$
Indeed enlarge each region to all cells it meets together with the walls. Conditional on the walls, the commuting projections integrating out individual cells split the space orthogonally. The empty component is $P_W$. Each nonempty component occurs at most $C N d\lambda$ times by fixing any required cell. This argument first uses the original plaquette law and passes by the cell projection argument cited above.

By covariance $\|P_S Z\|$ equals the normalised direct-sum norm of $(P_{S+u}U_u Z)_u$. Expand $U_u$ on the input column in its three spatial momenta. On a term of multi-degree $\alpha$ the energy norm of the differentiated column is at most $\lambda^{|\alpha|}\sqrt{e(f)}$, and the absolute translation coefficient is at most $(C/\lambda)^{|\alpha|}/\alpha!$. For every such fixed column the empty contribution tends to zero by [the wall estimate (1)](../Archive/07-Grids-and-energy/YM4_Grid_Energy.md#arbitrary-intersections-of-spatial-walls-and-time-faces), taking the width of the walls to zero after the mesh of the increments. The norm of the increment vector itself is at most $\sqrt{2B_0}$ times the energy norm. Absolute summability permits passage through the series. This bounds $\limsup_n\|P_S Z\|^2$ by $C B_0 d\lambda e(f)$. Projection on each separate time interval only decreases this sum of squares. Stationarity and (20) prove (16).

In particular dyadic summation using the heat gives
$$
     \limsup_{\rm ord}\|P_{\epsilon,S} Z_\epsilon(T_s f)\|
                       \le C \sqrt d\,s^{-1}\|f\|,\quad s>0,    \tag{21}
$$
where now $f$ is arbitrary. Sum the band estimates with factors $C\sqrt d\, \lambda e^{-s\lambda/2}$ and use (15) to remove the high tail. These estimates concern all information on a specified set of links during a single transition. They do not assert that the increment is the sum of its conditional expectations on separate regions.

## A singular exterior coefficient on a microscopic transition

Use the [joint interior and exterior geometry and hypothesis (3)](../Archive/10-Time-faces/YM4_Exterior_Histories.md#joint-readings-with-interior-measurements) for the real column $a=A_\chi1$. Use bounded interior row readings $g_\epsilon,f_\epsilon$ with actual representatives of fixed limiting sharp functions $g,f$. They are supported in a common compact set a strictly positive distance from the exterior set $E$. In particular one can use any fixed finite continuity partitions of the sharp variables, or bounded continuous functions of finitely many such variables. Then
$$
 \lim_{\rm ord}
 \left\|P_{\epsilon,E}\big[
    g_\epsilon(X_0) f_\epsilon(X_1)\,Z_\epsilon(a)\big]\right\|_2=0. \tag{22}
$$
In particular an arbitrary bounded table on a fixed finite set of labels at the two ends can be used in the bracket. The exterior coefficient in the dual pairing can be **any** one-step reading of second norm at most one, with no bound on the supremum or on the uniform integrability of its square. This uses neither finite energy of the interior measurements nor an estimate on their rate of convergence. All occupations, including temporal links, use the original step size.

Here is the proof. Work with real functions by taking parts. Write $B=g_\epsilon(X_0)f_\epsilon(X_1)$, $J$ for the exterior coefficient, and use superscripts $+,-$ for even and odd parts under step reversal. Omit the subscript on $g,f$ within the calculation. The part pairing with $Z_\epsilon(a)$ is
$$
                   I=B^+J^-+B^-J^+ .
$$
Its second norm is bounded uniformly in the true stationary $Q$ law. Fix a time length $T$ and take $n$ successive blocks of length $h=T/n$, each with $m=h/\epsilon$ steps. Use compatible subdivisions. For the block beginning at $l=jm$ set
$$
 V_j=(nm)^{-1/2}\sum_{k=l}^{l+m-1} I_k,\qquad
 R_j=(nm)^{-1/2}(gf)(X_l)\sum_{k=l}^{l+m-1}J_k^-,
 \qquad W_j=\frac{a_\epsilon(X_{l+m})-a_\epsilon(X_l)}{\sqrt{2T}} .
$$
The expected squared vector norms of $V,R$ are bounded by (18), for $R$ taking out the supremum bound on $gf$ first. By (18)–(19) the desired pairing differs from $\mathbb E\sum_j V_j W_j$ by a quantity tending to zero when first taking the ordered limits and then $h\downarrow0$.

We claim $\|V-R\|\to0$ **in probability** in this order. First work in the product of the two marginal laws on the *entire trajectories* over $[0,T]$. For any odd reading $L$ the covariance matrix of the successive $L_k$ has operator norm at most $2\mathbb E L^2$. Indeed its off-diagonal entries are nonpositive by (18). Positivity on long constant lists gives $\sum_{j\ge1}|\mathbb E L_0 L_j|\le\mathbb E L^2/2$, by monotone convergence of the triangular weights. Use the absolute row sums. This calculation is within a single marginal, which is an observation of the original stationary chain.

Condition on the interior trajectory for the term $(B_k^+-(gf)(X_l))J_k^-$. The covariance estimate bounds its expected squared vector norm under the product by
$$
 C\sup_{0\le k\le m}
       \mathbb E\big[|g(X_k)-g(X_0)|^2+|f(X_k)-f(X_0)|^2\big].
$$
For $B_k^- J_k^+$ condition instead on the exterior trajectory and use the covariance estimate on $B^-$. The bound is $2\mathbb E|B^-|^2$ since $\mathbb E|J^+|^2\le1$. Both bounds go to zero. For the supremum use positivity of $Q$ to take the largest time in each squared difference, then the ordinary row convergence and time continuity of the limiting measurements. The same argument bounds the one-step changes. It also works for finite sums of products.

The [comparison of separated histories (12)](YM4_History_RG.md#separated-sets-of-arbitrary-shape) takes convergence in probability under this product to convergence in probability under the true law. Indeed the event uses only the two histories in the fixed enclosure of length $T$. The comparison constants are independent of $n,m$ and the readings. The total variation passage following (20) applies to this event and both marginals, without applying a probability comparison to an unbounded integrand. This proves the claim.

The squared norm of $W$ is uniformly integrable in the iterated limit by [the summed-increment estimate after (27)](../Archive/07-Grids-and-energy/YM4_Meeting_Regions.md#keeping-the-exterior-as-one-more-cell). At fixed $n$ use the ordinary second-norm representation at each end, as in (20). Thus
$$
                     \mathbb E\sum_j(V_j-R_j)W_j\longrightarrow0 .
$$
Indeed split at $\|V-R\|>\delta$, use Cauchy–Schwarz and the bounded expected squared norms on that event, and then send $\delta$ to zero. Finally each $R_j$ uses just the initial interior coefficient and the whole exterior history in its own block. The [vanishing of the joint prediction (3)](../Archive/10-Time-faces/YM4_Exterior_Histories.md#joint-readings-with-interior-measurements) and Cauchy–Schwarz give $\mathbb E\sum_j R_jW_j\to0$. At each fixed $h$ clip the grouped reading as in (20) before using the ordered comparison. The interior coefficient at the starting end is represented in ordinary second norm, so it can be identified after this clipping. This proves (22) uniformly over $J$ by taking the normalised conditional expectation for the dual reading.

The same proof shows that an interior factor in (22) which is uniformly bounded and tends to zero in ordinary second norm can be discarded for **every** finite-energy $a$, without either localisation condition. For this use $R=0$ and the two covariance bounds directly. Thus microscopic changes of bounded representatives which disappear in ordinary probability do not affect (22). The estimate does not divide by conditional probabilities of rare interior labels.

## Two separated sets and the norm of the table between the marginals

Let $G,E$ be any two compact spatial sets a positive distance apart. Use the entire link observations of a step in each and denote their marginal laws by $\mu_G,\mu_E$. For an odd joint reading $I$ assume
$$
    \|I\|_{L^2(\nu_{\rm step})}+\|I\|_{L^2(\mu_G\otimes\mu_E)}\le C .
$$
Here $\nu_{\rm step}$ denotes the actual stationary $Q$ law. Let $b(I)$ be the norm of its integral operator from $L^2(\mu_E)$ to $L^2(\mu_G)$ in the product law. Then for every finite-energy physical column $v$,
$$
             b(I)\to0\quad\Longrightarrow\quad
          \mathbb E_{\nu_{\rm step}}[I Z_\epsilon(v)]\to0 .       \tag{23}
$$
There is no assumption that either observation algebra is generated by Wilson multipliers. All statements hold along further ordered extractions.

For a fixed compatible $T>0$ put $m=T/\epsilon$ and $S=m^{-1/2}\sum_{k<m}I_k$. Its second norm is at most $C$ in both laws on the two trajectories. In the product law use (18) on the product of two independent copies of the whole stationary chain. We first show for arbitrary functions $U,V$ of the respective entire trajectories that
$$
   |\mathbb E_{\rm prod} [S U V]|
             \le 2\sqrt2\, b(I)\|U\|_2\|V\|_2 .                 \tag{24}
$$

In a single chain the projections $P_k^-$ onto odd readings of the specified step at location $k$ satisfy $\sum_k\|P_k^-U\|^2\le2\|U\|^2$. Here the readings need not be common translates. In fact for odd $J_k$ let $r_k$ be the starting-row means brought to the same row. The off-diagonal part of the squared norm of $\sum_k J_k$ is
$$
                 -2\operatorname{Re}\sum_{k<l}
                              \langle r_k,Q^{l-k-1}r_l\rangle .
$$
At a spectral value $0\le x<1$ the scalar convolution with these coefficients has multiplier $-2\operatorname{Re}(e^{i\theta}/(1-xe^{i\theta}))\le2/(1+x)$. Use continuity for a finite list at $x=1$. Moreover $2\|r_k\|^2\le\|J_k\|^2$ by pairing $J_k$ with $r_k(X_k)-r_k(X_{k+1})$ and using positivity of $Q$. This proves the projection inequality by duality. Now the two parity blocks of $I$ have norms at most $b(I)$. In each term use the odd projection inequality on one side and the trivial bound $m\|V\|^2$ for the sum of the squared even projections on the other, or the reverse. This proves (24).

To pair $S$ with the two endpoints of $v$, first use bounded restart approximations with strict clearance outside $[0,T]$, on opposite sides for the two endpoints as in (20). The errors are bounded in the true law by second-norm approximation times $C$. At fixed approximation the replacements of the conditional means by the readings themselves follow by the Markov identity. For clarity one may clip $S$ first, apply the fixed-window probability comparison in (20), and retain the bounded reading as the spectator. For each such bounded spectator $F$ of norm at most one the marginal signed measure on the two histories weighted by $F$ is approximable in variation by finite sums of product densities bounded by constants depending only on the accuracy and geometry. This follows from (12) of the history comparison, dropping the small weights. The references can be the two stationary marginals. Indeed the compact windows under the stationary and selected laws differ in variation by $o(1)$, so replacing the references for bounded densities costs $o(1)$ at fixed accuracy. One may equivalently use the bounded conditional restart on the stationary chain in this signed measure, by the same clipped comparison. Its variation is dominated by the actual law of the two histories.

Here is a detail about unbounded $S$. For each fixed accuracy the approximating product density may first be replaced by a bounded rectangular step function $d$. The approximations of the finitely many individual density factors in first norm use only bounded ranges, so their counts are uniform. On $|d|>B$ discard the rectangles. Their product probability is at most $2/B$ for small accuracy. Their true probability is uniformly small with $1/B$ by the uniform absolute continuity after (12). Therefore the discarded first norm is bounded by that true probability plus the approximation error. Thus for any desired error one may first fix $B$, then approximate to arbitrary smaller error on the remaining rectangles. More explicitly, project the true signed density on the rectangular partition itself by conditional averaging in the product measure. Its first-norm error is at most twice the step-approximation error. On the retained rectangles the approximating density is bounded by $B$ and on the discarded set use the true-law second-norm bound on $S$. On the retained part apply (24) to the bounded rectangular density, with the following truncation to restore the original signed measure. Clip $S$ at $K$. The true tail costs $C^2/K$ and the bounded-density tail costs $B C^2/K$ by the product second moment. The clipped variation error costs $K$ times the original accuracy. Choose $B$ first for the discarded true probability, then $K$, then that accuracy. This justifies passing (24) to the signed pairing. No rate of variation convergence is being multiplied by an inverse time mesh. For the auxiliary spectator passage one may likewise use a fixed clip larger than $K$ and the same uniform bounds on both laws.

This gives zero for the fixed-$T$ pairing in the ordered limits. Remove the restart errors, then let $T$ decrease using (19). This proves (23).

In particular for **uniformly bounded** joint readings any nonvanishing limiting pairing is detected by a product of a bounded even step reading on one side and a bounded odd step reading on the other. To see this approximate the table in operator norm by its product conditional average on finite rectangular partitions. For any fixed accuracy the counts can be bounded in terms of that accuracy and the common supremum bound. Retain the singular directions above a small threshold. There are at most the squared Hilbert–Schmidt bound divided by the squared threshold. The singular vector equations bound each retained function in supremum norm by the table bound divided by the threshold. Partition their ranges into small intervals and use the resulting two orthogonal projections. This preserves the retained part in operator norm to arbitrary accuracy and costs at most twice the threshold on the omitted part. Refine by reversal so the conditional average remains odd. Both the average and the residual have uniform bounds in the two second norms. If every indicated product had vanishing pairing, the fixed finite approximants would have vanishing pairing. The residuals then contradict (23) by decreasing the accuracy along a diagonal, or by using the uniform fixed-accuracy estimates in its proof.

### The continuous part of the even reading

For $B$ uniformly bounded and even on the first set and $J$ odd of second norm at most one on the second, there is the further implication
$$
       C B=0\quad\Longrightarrow\quad
             \mathbb E[BJ Z_\epsilon(v)]\to0                     \tag{25}
$$
for **every** finite-energy $v$. Here $C$ is the [continuous projection of a germ](YM4_History_RG.md#the-continuous-part-of-a-joint-germ) on the ordered sequence. Thus in (22) the entire interior coefficient may in particular be a varying even one-step reading whose continuous projection is represented by an admitted fixed sharp function. Subtract the symmetric average of that function on the two rows and apply (25). Ordinary second-norm convergence of the unprojected reading to that function is unnecessary.

Indeed take $I=BJ$ in the fixed-$T$ argument of (23). In (24) the estimates on the two factors are now
$$
 \sum_{k<m}|\mathbb E[U B_k]|^2
       \le \left(\mathbb E|B|^2+
             2\sum_{l=1}^{m-1}\langle r_B,Q^{l-1}r_B\rangle\right)\|U\|^2,
 \qquad
 \sum_{k<m}|\mathbb E[V J_k]|^2\le 2\|V\|^2 .
$$
The first estimate uses the absolute row sums of the Gram matrix. For an even reading the covariance has a plus sign. The bracket divided by $m$ tends to zero. At every fixed positive compatible separation the entry converges to zero by the germ calculation and the bounded trajectory comparison. The entries are decreasing and uniformly bounded, so the initial fraction can then be made arbitrarily small. This gives the replacement for (24), and $BJ$ has a uniform second-norm bound in both laws. The rest of the proof of (23) applies.

The same reasoning works if the continuous projection is only approximable in ordinary second norm by uniformly bounded admitted sharp functions. For the difference the limiting bracket divided by $m$ is at most twice the squared norm of the difference of the continuous projections. Keep the common supremum bound in the signed-measure argument, letting this last error decrease at fixed $T$ before decreasing $T$.

## Rare joint events at a physical step, with only the true second norm

The following estimate uses conditional independence on the separating Wilson links and entropy on the **entire trajectories**. In this section the time $h$ is physical, with the ordered Wilson limits taken before $h\downarrow0$. Let $G,E$ be any two compact spatial sets at positive distance. On each set retain all the links in $[0,h]$. Write $\mathcal D_h$ for the resulting joint observations. Let $D_h$ be an event on these two records. Suppose it has vanishingly small sections in **both** directions. Precisely, under the product of the actual marginal laws of the records,
$$
 \mathbb E_{\rm prod}[1_{D_h}\mid G]\le\delta_h,\qquad
 \mathbb E_{\rm prod}[1_{D_h}\mid E]\le\delta_h,\qquad\delta_h\to0 .
$$
Here the conditioning is on the respective full record. This includes cutoff-dependent events satisfying the section bounds in the completed product probability. For every finite-energy physical column $v$,
$$
       \lim_{h\downarrow0}\frac1h
       \mathbb E_\nu\!\left[1_{D_h}\,
         \left|\mathbb E_\nu[v_h-v_0\mid\mathcal D_h]\right|^2\right]=0 .
                                                                    \tag{26}
$$
There is no product second-norm bound in (26). For example, the event may be a union of arbitrarily many matched rectangles with disjoint first labels and disjoint second labels, all marginal probabilities tending uniformly to zero. It may also be the occurrence of two changes of fixed sharp labels, one at each site. For this last example each change probability tends to zero by ordinary time continuity.

### The time-reversal estimate for a tilted trajectory

Write $\lambda$ for either marginal on a fixed whole interval $[0,T]$. Divide into $n$ blocks of length $h=T/n$. For a nonnegative integrable density $f$ write $f_j$ for its conditional mean on the $j$th observed block, transported to the common block, and $\theta$ for time reversal of that block. With $\lambda_h$ its law,
$$
  \sum_{j=0}^{n-1}\int(\sqrt{f_j}-\sqrt{f_j\circ\theta})^2\,d\lambda_h
       \le C\,\operatorname{Ent}_\lambda(f),\qquad
  \operatorname{Ent}_\lambda(f)=\int f\log(f/\textstyle\int f)\,d\lambda .
                                                                    \tag{27}
$$
The zero density costs zero. In particular a trajectory event of probability $q$ costs at most $Cq\log(1/q)$.

First work on the stationary chain with the auxiliary links. By homogeneity normalise $\int f=1$. Put $p_j=\mathbb E[f\mid\text{full block }j]$, $u_j=\mathbb E[f\mid X_{jm}]$, with $m=h/\epsilon$. Then
$$
  \sum_j\mathbb E[p_j\log(p_j/u_j)]\le\operatorname{Ent}(f),\qquad
  \sum_j\mathbb E[p_j\log(p_j/u_{j+1})]\le\operatorname{Ent}(f).
$$
In the fractions the row functions are evaluated at their respective ends. In fact in the forward entropy chain rule replace the whole preceding history in each conditional law by its endpoint. Conditional convexity decreases the cost since the reference is Markov. Use the reverse chain for the second bound. Relative entropy bounds the integral of the squared difference of square roots. Hence $\sqrt{p_j}$ is close to each of the two endpoint square roots in the indicated summed norm. The squared distance between $\sqrt{u_j}$ evaluated at the two ends is bounded by twice the squared distance between $\sqrt{u_j}$ at the start and $\sqrt{u_{j+1}}$ at the end. Indeed $Q^m\ge0$ bounds their cross expectation by half the sum of the two corresponding diagonal expectations. Compare $\sqrt{p_j}$ with the starting square root, switch its end and reverse the first comparison. This proves (27) for full blocks. Hellinger distance contracts on projecting to any observed block preserved by reversal, by conditional Cauchy–Schwarz.

For bounded $f$ the estimate passes to the ordered probability at fixed $n$. Conditional expectations of bounded families onto observed link histories are themselves bounded families and give the completed conditional expectations. The stationary comparison applies before taking an arbitrary bounded approximation. The passage by first-norm approximation uses $\|\sqrt{a}-\sqrt{b}\|_2^2\le\|a-b\|_1$. Truncate to treat finite entropy. The same bound holds on smaller record fields stable under the reversal in question.

### Keeping the separating data

At the fixed $T$ first take a bounded spectator $0\le F\le1$ beyond either time end with strictly positive clearance. In the original selected Wilson probability enclose $[0,T]\times G$ by a finite union of grid boxes whose walls $W$ stay a positive distance from this set, from $[0,T]\times E$ and from the spectator. One can take a sufficiently fine fixed cubical grid, adding a positive collar of cells about the first set. Include the two time faces. Retain all separating links. Given $W$ the interior and exterior are independent by plaquette integration, with the selectors outside the enclosure. This assertion passes on bounded separate readings since their conditional means at the cutoff are bounded wall readings.

Let $\lambda,\kappa,\tau$ be the two full trajectory laws and the wall law. The signed weighting by $F$ here is nonnegative. The weighted joint law of the two trajectories has density, relative to their independent product,
$$
                \int a_w(x)b_w(y)\,d\tau(w),                     \tag{28}
$$
where $a_w$ is the conditional density of the first trajectory given the walls and $b_w$ is that of the second weighted by $F$ given the walls. Their masses are one and at most one. Moreover
$$
       \int \big(\operatorname{Ent}_\lambda(a_w)
                    +\operatorname{Ent}_\kappa(b_w)\big)\,d\tau(w)<\infty .
$$
Indeed [the separated-trajectory comparison (12), (17)](YM4_History_RG.md#entropy-of-separated-histories) applies between either group and the walls. The weighted second density is bounded by the unweighted one, and $-x\log x\le1/e$ on $[0,1]$. Use the original marginals, without normalising by a small event probability.

For precision about joint observations in the limiting probability, (12) gives first-norm approximations of these densities by finite sums of bounded product densities. This includes the full probability limit of the independent product arrays, even when the internal tables are not in the closed span of separate products. Indeed apply the uniform variation approximation to arbitrary bounded tables and discard weights below a fixed threshold before taking the ordered limits. The resulting sums are Cauchy in first norm by duality against those same tables. Their limits belong to the ordinary product sigma field. The same argument applies to the two trajectories together with the weight $F$, which has strict spacetime separation. Conditional independence identifies the latter density with (28) on separate functions, hence everywhere by the product measurability of both densities. Thus (28) can be used against arbitrary joint tables. All integrals of products in $w$ can equivalently be obtained first on finite partitions and then in first norm using the two marginal mass bounds.

### Pairing with the observed increments

Enlarge $D_h$ by its reversal if necessary, doubling the section bounds. Take an odd reading $I$ supported there with **true** second norm at most one and set $S=n^{-1/2}\sum_j I_j$ on the successive blocks. Its second norm is at most one by (18) applied at block size $h$. For $a=a_w,b=b_w$ use subscripts $j$ as in (27) and primes for reversal. Then
$$
 \mathbb E_\nu [F S]=\frac1{2\sqrt n}
       \sum_j \int I(x,y)\,(a_j b_j-a'_j b'_j)
                         \,d\lambda_h\,d\kappa_h\,d\tau .
$$
The projected density formula follows by independence in the auxiliary product. First take bounded $I$, then use true second-norm approximation. Factoring the difference of the two densities through their square roots and using Cauchy–Schwarz bounds the squared pairing by
$$
            \sum_j\int_{D_h}
            |\sqrt{a_jb_j}-\sqrt{a'_j b'_j}|^2
                                   \,d\lambda_h\,d\kappa_h\,d\tau .
$$
Indeed the factor with $|I|^2$ uses $F\le1$ and the same true law in the reversed term by reversal invariance.

Split the difference at $\sqrt{a'_j b_j}$. For the first term the integral in the second record of $1_{D_h}b_j$ costs at most
$$
        \beta_h(w)=\inf_{K>0}
                \left(2K\delta_h+\int b_w1_{\{b_w>K\}}\,d\kappa\right).
$$
One can use a countable sequence of thresholds. Split the original $b_w$ before conditioning, so the tail bound is independent of $j$. For internal tables the same estimate results on integrating against any nonnegative first-record function by the section hypothesis and independence. The second term has the corresponding bound $\alpha_h(w)$ from $a_w$. Both tend to zero almost everywhere and can be bounded by one. Consequently (27) bounds the squared pairing by
$$
  C\int\left(\beta_h(w)\operatorname{Ent}_\lambda(a_w)
                  +\alpha_h(w)\operatorname{Ent}_\kappa(b_w)\right)d\tau
                           \longrightarrow0 .                    \tag{29}
$$

Use bounded restart approximations on the outer sides of the two time ends to replace $F$ by $(v_T-v_0)/\sqrt{2T}$, taking real and imaginary parts and positive and negative parts. At each fixed approximation the spectator clearance is positive. Undo the conditioning at the nearer time end before applying (29). The cost of the endpoint approximations in the original pairing is bounded by their second-norm error times $\|S\|_2\le1$. Thus the assertion holds for the two actual columns.

Finally (18)–(20) at block size $h$ compare the last pairing with $\mathbb E[I(v_h-v_0)]/\sqrt{2h}$. Explicitly the multiplier averaged before differencing is $n^{-1}\sum_{j<n} e^{-jhH}$. Its error in the normalised difference norm is bounded by $\|(1-e^{-TH})H^{1/2}v\|$. This tends to zero after $T\downarrow0$. For arbitrary compatible $h\downarrow0$ one may take $n=\lfloor T/h\rfloor$ and the enclosing walls on the fixed longer interval, replacing the final endpoint by $v_T$ with vanishing error. Apply the result to the normalised projection restricted to the enlarged event. Reversal makes this reading odd. This proves (26).

## The response to every joint reading of separated regions

There is a stronger consequence with no small-section restriction and **only the actual norm**. Take a fixed finite family of compact spatial sets $G_i$ at positive mutual distances. Let $\mathcal D_j$ read all their histories in block $j$ of length $h=T/n$. Denote by $P_j^-$ projection onto readings in $\mathcal D_j$ odd under simultaneous reversal of that block. For any finite-energy $v$ put
$$
          Z_j=(v_{(j+1)h}-v_{jh})/\sqrt{2T}.
$$
Its conditional prediction on $\mathcal D_j$ is already odd. Given any $\eta>0$, for sufficiently small fixed $T>0$ there are separating walls $W$, a bounded scalar $c(W)$, deterministic sets $L_n\subset\{0,\ldots,n-1\}$ with $|L_n|/n\to0$, and real functions $d_{ij}$ of **only** the walls and the $i$th record on block $j$, such that
$$
 \begin{split}
 |d_{ij}|&\le1,\qquad \sup_n\sum_{i,j}\mathbb E|d_{ij}|^2<\infty,\\
 \limsup_{n\to\infty}
 \sum_j\left\|P_j^- Z_j-
          1_{\{j\notin L_n\}}P_j^-\left(c(W)\sum_i d_{ij}\right)
                 \right\|_2^2&\le\eta^2.                          \tag{30}
 \end{split}
$$
The walls are finitely many compact portions of coordinate hyperplanes including end faces, at positive distances from the whole records. The same walls and scalar work for all observation tables and all $n$. There is no price for the number of labels within a block. The $d_{ij}$ are explicit functions of the ordinary Wilson probabilities conditional on the walls.

First note that the Bessel estimate in (24) holds for the consecutive physical blocks of any size. Use the stationary chain with the entire interval between its two specified endpoints taken as the auxiliary observation. Pass from bounded families at fixed $n$ by the ordered comparison and second-norm completion. Thus for arbitrary odd $I_j$ on the joint records with $\sum_j\|I_j\|^2\le1$ one has $\|\sum_j I_j\|_2\le\sqrt2$. Moreover
$$
 \left|\mathbb E\sum_j I_j Z_j-
       \mathbb E\left[\frac{v_T-v_0}{\sqrt{2T}}\sum_j I_j\right]\right|
       \le \|(1-e^{-TH})H^{1/2}v\|.
$$
Indeed on the $j$th block the two endpoint columns in the second pairing become $T_{jh}v$ and $T_{(n-1-j)h}v$ by conditioning on the intervening rows. Against an odd reading this is the difference of the two rows for the **average** of those columns. Use the energy bound on a single increment and Cauchy–Schwarz in $j$. This proves the displayed estimate without making the $I_j$ common translates.

Choose $T$ so this costs less than $\eta/3$. Use a bounded spectator $F$ from restarts beyond the two time ends to approximate the remaining pairing with error less than $\eta/3$ uniformly in the $I_j$, using the Bessel estimate. Enclose each full trajectory separately with the walls as in (28), keeping $F$ outside them all. Thus $F$ and the groups are conditionally independent given the walls, in the sense of factorisation between these groups. Put $c(W)=\mathbb E[F\mid W]$. For each group write $a_i(w,x)$ for the conditional density of the whole trajectory against its original marginal, and $a_{ij}$ for its conditional mean on the specified block. Use primes for reversal in that record alone. Define, with value zero on a zero denominator,
$$
       d_{ij}=\frac{a_{ij}-a'_{ij}}{a_{ij}+a'_{ij}} .
$$
These are functions of $w$ and of the single record as asserted. On identifying the full product as in (28), the joint density at $w$ is $p=\prod_i a_{ij}$ and its simultaneous reverse is $p'=\prod_i a'_{ij}$. Within the pairing with $F I_j$ one may insert
$$
                 d=\frac{p-p'}{p+p'} .
$$
Indeed $1-d$ times $p$ is symmetric and $I_j$ is odd. The same argument applies when only the joint table of all the raw observations, rather than a sum of separate products, is given. The bounded product-density approximations in (28) apply including the wall group, and conditionally integrated functions of individual records are obtained by approximation on that product. In particular the projection to a whole block of a product of densities uses the corresponding product of the one-record conditional densities. This follows also by factoring at each cutoff on the independent product, then passing by first-norm approximation. No separate reversal has been applied to $I_j$ in its true norm.

At $p>0$ one has, for a fixed number of groups,
$$
                   |d-\textstyle\sum_i d_{ij}|
                    \le C\sum_{i<l}|d_{ij}d_{lj}| .              \tag{31}
$$
For two variables use $d=(d_1+d_2)/(1+d_1d_2)$ and $|d|\le1$. Iterate, using $|d|\le\sum_i |d_i|$ at each stage, which follows by distinguishing like and unlike signs. Conditional on $W$, the squared norm of each product in (31) is the product of
$$
 R_{ij}(w)=\int a_{ij}|d_{ij}|^2\,d\lambda_{i,h}
       \le\int|\sqrt{a_{ij}}-\sqrt{a'_{ij}}|^2\,d\lambda_{i,h} .
$$
Here symmetrise the integral first. The latter integrals sum in $j$ to at most $C\operatorname{Ent}_{\lambda_i}(a_i(w,\cdot))$ by (27), integrable in $w$. This proves the first bound on sums in (30).

We detail why the mixed products disappear, even if individual trajectory densities concentrate at particular times. At fixed accuracy and outside a wall event of arbitrarily small probability, each $a_i(w,\cdot)$ is approximable to that accuracy in first norm by one of finitely many fixed densities of finite entropy. This follows by finite rectangular approximation of the density on the wall and trajectory product, followed by normalisation. Conditional averaging is first-norm contractive. The distances of the block square roots, with and without reversal, therefore change in second norm by at most the square root of that accuracy. For each fixed finite list, (27) bounds the number of blocks where one of its Hellinger distances exceeds a fixed threshold, independently of $n$. Put those indices in $L_n$. Outside them all $R_{ij}$ are uniformly small on the good wall event. For a pair $i,l$ bound the sum of $R_{ij}R_{lj}$ there by this small bound times the entropy bound for $l$. On the omitted wall event use $R_{ij}\le1$ and integrability of the same entropy. Decrease the errors and the threshold along a diagonal slow enough that $|L_n|/n\to0$. This proves
$$
           \sum_{j\notin L_n}\mathbb E|d-\textstyle\sum_i d_{ij}|^2
                                    \longrightarrow0 .
$$
Use only $I_j$ on these good blocks in the endpoint comparison. On $L_n$ itself the original sum of squared norms of $Z_j$ is at most $e(v)|L_n|/n$. Duality for the direct sum gives (30).

For example one can apply (30) to the smoothed relative column from (3) of the exterior history calculation. The estimate is for projections on records of the separated regions. The projection in the second line still averages over the common walls, and the densities at a single site depend on those walls. Neither conditional independence of the unconditioned records nor a spatial support assertion for $v$ follows.

### Removing the wall variables

In fact in (30) one may replace $c(W)\sum_i d_{ij}$ by
$$
                         \sum_{\ell=1}^N c_\ell\sum_i d^\ell_{ij} ,
                                                                    \tag{32}
$$
where $N$ and the bounded $c_\ell$ are fixed before $n$ varies, each $c_\ell$ uses just the separate trajectories on $[0,T]$, and $d^\ell_{ij}$ is an odd function of the $i$th block record **alone**, of modulus at most one. The expected sums of squares of $c_\ell d^\ell_{ij}$ are bounded uniformly in $n$. The estimate concerns arbitrary spatial shapes with the same positive separations as in (30).

Here it is essential to approximate the trajectory density **from below**. Let $L$ be that density on the independent product of the full marginal trajectories. By (28) with the common walls,
$$
 L=\int\prod_i a_i(w,x_i)\,d\tau(w),\qquad
 L_F=\int c(w)\prod_i a_i(w,x_i)\,d\tau(w) .
$$
The second expression is the density with the spectator. Thus $f=L_F/L$, set to zero on the null denominator, is bounded by $\|F\|_\infty$. These identities hold against the whole joint record.

There are finite sums $0\le L_*\le L$ of nonnegative multiples of indicators of rectangles in the whole trajectories with $\int(L-L_*)$ arbitrarily small. First truncate each $a_i$ at $K$ under the integral. This increases to $L$ as $K$ increases. At fixed $K$ consider $x_i\mapsto a_i(\cdot,x_i)\wedge K$ as a map into the probability first-norm space on the walls. Its essential range is separable by product measurability and approximation by finite sums. The truncated integral changes by at most $K^{m-1}$ times the sum of changes in first norm, for $m$ groups. Cover each essential range by countably many disjoint measurable pieces of small diameter and take the infimum on the corresponding products of pieces. Keeping sufficiently many rectangles gives the assertion. This construction uses only ordinary product densities of the separate trajectory and wall groups. It applies on the completed independent product because the density there is the same.

Consequently one can approximate $f$ in actual second norm by a finite sum
$$
                  \sum_\ell c_\ell,\qquad
          c_\ell=f_\ell\,\frac{b_\ell\prod_i1_{A_{\ell i}}}{L},
       \qquad b_\ell\ge0,\quad
                  \sum_\ell b_\ell\prod_i1_{A_{\ell i}}\le L .
$$
Approximate $f$ by a bounded rectangular step function in actual second norm, multiply by $L_*/L$ and refine. The extra squared error is at most $\|F\|_\infty^2\int(L-L_*)$. The Bessel bound on $\sum I_j$ makes this one approximation sufficient for all the block meshes at once.

For each term use the independent product weighted by $\prod_i1_{A_{\ell i}}$. Use (27) on each trajectory with just this indicator as density. Define $d^\ell_{ij}$ exactly as before, now from the conditional means of $1_{A_{\ell i}}$ on that single block. The proof of (31) applies separately to this term. Its pairing errors are estimated in the weighted product, using $b_\ell\prod_i1_{A_{\ell i}}\le L$ to bound $\sum_j\|I_j\|^2$ there. Omit the indices on which any of the finitely many individual squared Hellinger distances exceeds $n^{-1/2}$. There are $O(\sqrt n)$ such indices by (27). The summed mixed squares on the others tend to zero by (31), pairing each small factor with a summable one. This also proves the bound on the expected sum of squares in (32), since $|c_\ell|^2\le |f_\ell|^2 b_\ell\prod_i1_{A_{\ell i}}/L$. Reserve part of the approximation allowance in (30) for the single rectangular approximation. The proof retains $P_j^-$ on the right of (30). In particular the coefficients in (32) are fixed scalar functions of the trajectories, and need not be functions of the current block.

## The replacement before the block projection has no mixed spatial component

Use the site spaces $\mathcal K_i$ of [the increment result (13)](../Archive/07-Grids-and-energy/YM4_Independent_Increments.md#increments-of-an-arbitrary-joint-reading-on-separated-sets), allowing each site all of its own raw trajectory observations rather than only its continuous germs. In (30) the array **before** applying $P_j^-$ can be taken in $\overline{\sum_i\mathcal K_i}$, with the same error allowance. Thus if $I_j$ are arbitrary odd joint block readings of bounded total second moment, orthogonal in the Hilbert limit to every such single-site space, their pairing with $Z$ costs at most
$$
              \|(1-e^{-TH})H^{1/2}v\|\,\limsup\|I\|_2 .         \tag{33}
$$
Here the error is made arbitrarily small at fixed $T$ in all the approximations after the first spectral estimate. No uniform integrability of the squared norms of the $I$ arrays is required.

The issue is that the coordinate bound $|d^\ell_{ij}|\le1$ in (32) does not bound the pointwise Euclidean length of the vector over the time index. We prove the needed control using independent full Markov copies, retaining the observations inside the individual blocks.

### Uniform integrability under a bounded trajectory weight

On a stationary reversible Markov chain with positive transition $Q$ between block ends, let $C$ be a path probability density bounded by $M$. Write $\mathcal B_j$ for a **full** block including its two end states and any intermediate history, with its true reversal. Use
$$
        u_j=\mathbb E[C\mid X_j],\qquad p_j=\mathbb E[C\mid\mathcal B_j],
       \qquad d_j=\frac{p_j-p'_j}{p_j+p'_j}.
$$
Here $X_j$ labels the block end, primes denote reversal, and zero denominators give zero. Uniformly in the length of the list, the chain and the bounded density, we have
$$
          \textstyle\sum_j d_j^2
       \quad\text{uniformly integrable under }C\,d\mathbb P .    \tag{34}
$$

First, under the tilted law the probability of $\min_j u_j(X_j)<\delta$ tends to zero uniformly. Use the auxiliary probability density
$$
      D=u_0\prod_{j<n}\frac{p_j}{u_j}
       =u_n\prod_{j<n}\frac{p_j}{u_{j+1}} .
$$
Evaluate each $u$ at its own state. This law starts with the given tilted marginal and uses the tilted block conditional on its starting state at every step. These transitions have mass one there, and all its block marginals are the tilted ones, by induction. Choose the original transition off the support of a marginal. The reverse description follows by cancellation on the positive set. In particular $\mathbb E[C\log D]=\mathbb E[D\log D]\ge0$ by equality of the block marginals, with finite terms by the entropy chain rule. Thus the relative entropy of $C$ against $D$ is at most $\log M$.

Let $D_j^+,D_j^-$ be the corresponding prefix and suffix likelihoods through the common state $X_j$. Then $D_j^+D_j^-=D\,u_j$. Under $D$ either family ever falling below $s$ has probability at most $s$ by stopping its likelihood in the reference law. Binary relative entropy therefore makes this probability at most $(\log M+\log 2)/\log(1/s)$ under $C$. Also $\mathbb P_C(D>B)\le M/B$. Outside these events $u_j\ge s^2/B$ for every $j$, as claimed.

We next have, for $\lambda\downarrow0$,
$$
 \sum_j\mathbb E\left[1_{\{u_j<\lambda\}}
            (\sqrt{p_j}-\sqrt{u_j})^2\right]\longrightarrow0     \tag{35}
$$
uniformly, and the corresponding result holds with $u_{j+1}$. Indeed write $C_j$ for the forward likelihood conditioned on all blocks through $X_j$. Project the distance between $\sqrt{C_{j+1}}$ and $\sqrt{C_j}$ onto block $j$ by conditional Hellinger contraction. The second density projects to $u_j$ by the Markov property. Stop at the first index $\tau$ with $u_\tau<\lambda$. The sum after stopping is bounded by the remaining entropy
$$
       \mathbb E[1_{\{\tau\le n\}} C_\tau\log(M/C_\tau)]
                  \le q\log(M/q),\qquad q=\mathbb P_C(\tau\le n) .
$$
This follows by summing conditional relative entropies of successive likelihoods and by concavity. Use the preceding bound on $q$. The backward proof gives the other end.

In (35) replace the two square roots by their respective minima with $\sqrt{\lambda}$ and omit the indicator. The sum still tends to zero. For $u_j<\sqrt{\lambda}$ use (35) with the larger threshold. For $u_j\ge\sqrt{\lambda}$ a difference is possible only if $p_j<\lambda$ and the squared ratio to the original difference is $O(\sqrt\lambda)$. Use the uniform entropy bound for the original sum. Apply this at both ends. The positive-transfer comparison used in (27) applies also to these truncated endpoint functions, regardless of their norms. Indeed for functions $f,g$ the expected squared distance from $f(X_j)$ to $f(X_{j+1})$ is at most twice that from $f(X_j)$ to $g(X_{j+1})$, by positivity and contractivity of $Q$. Compare the truncated block square root to the truncated starting one, switch ends and reverse the comparison. This proves
$$
    \lim_{\lambda\downarrow0}\ \sup\sum_j
        \mathbb E[1_{\{p_j+p'_j<\lambda\}}\,C d_j^2]=0 .         \tag{36}
$$
For the last step symmetrise the denominator as in (31).

### The numerator in the original probability

We prove that $\sum_j|p_j-p'_j|^2$ is uniformly integrable under the reference probability. For an event $A$ in the full trajectory the maximal functions of the projections of $1_A$ onto the full blocks have second norms bounded by $4\sqrt{\mathbb P(A)}$. Indeed each projection is the composition of the projection onto the past through the end and that onto the future from the start by the Markov property. Apply the martingale maximal inequality twice. The reversed block projections have the same estimate with a larger constant by subtracting twice the odd projection and using its Bessel inequality. Projections onto the individual states have the first estimate as well.

The squares of the martingale differences $C_{j+1}-C_j$ sum to a variable of bounded second norm. The conditional expected sum of future squares is at most $M^2$, so expand the square, condition the later terms, and use boundedness on the repeated terms. Projection of each difference onto its own block gives $p_j-u_j(X_j)$. These projected differences and their block reverses still have uniformly integrable summed squares. Indeed on the event $A$ use conditional Jensen, bring $1_A$ inside the sum by the adjoint projection (including the reversal if present), and bound by its maximal function times the original summed squares. Use Cauchy–Schwarz. The same holds for $p_j-u_{j+1}(X_{j+1})$ and its reverse by the backward martingale. In particular
$$
                       v_j=u_j(X_j)-u_{j+1}(X_{j+1})
$$
has uniformly integrable summed squares.

This property is preserved by projecting each component on either of its end states. Use the same maximal argument, now clipping the input sum of squares and using the bound one on the conditional probabilities for the clipped tail. Put the two projections of $v_j$ in common row coordinates and add them. Their sum is $(1+Q)(u_j-u_{j+1})$. Translating a whole array by one time step preserves the distribution of its norm. For arrays $g_j(X_j)$ the same uniform integrability is preserved under $g_j\mapsto Q^k g_j$ for each fixed integer $k\ge0$. Translate all arguments by $k$ steps and project back onto their respective states, extending the stationary trajectory as needed. Uniform polynomial approximation of $(1+x)^{-1}$ on $[0,1]$ now gives the property for $(u_j-u_{j+1})(X_j)$ and also at $X_{j+1}$. The approximation error in vector second norm is bounded by the uniform polynomial error times the common input norm bound. Subtraction from $v_j$ gives the result for $u_j(X_j)-u_j(X_{j+1})$, and adding the two block errors gives it for $p_j-p'_j$. Above the threshold in (36) divide by the fixed threshold and use $C\le M$. Together with (36) this proves (34).

### Full copies and projection to the observed paths

Apply (32) to each retained rectangle using independent **full** copies of the stationary chain, observing one region in each. Take as density on copy $i$ the corresponding whole-trajectory indicator normalised by its mass, discarding null rectangles. For each $n$ condition on full blocks in these copies when forming $d^\ell_{ij}$. The factorisation and (31) still apply because the actual reading uses only the observed part of each full block and is odd under their joint reversal. The estimates on the number of discarded indices are the same. The bound (34) is uniform before the ordered limits. For ordinary limiting trajectory events take bounded representatives or second-norm approximations at each fixed subdivision. The finite block conditional means belong to the completed block fields in the enlarged independent copies. Equivalently one can carry out the independent-copy projection at the cutoff and then pass to the probability limit. Positive masses stay bounded away from zero for a fixed retained rectangle. All changes by the probability comparison at fixed $n$ can be made with bounded readings first.

The vectors $c_\ell(d^\ell_{ij})_j$ now have uniformly integrable squared norms under the law with density $L$ on the independent copies, since $|c_\ell|^2 L$ is bounded by a fixed multiple of the rectangle density and $c_\ell$ is bounded. Clip the length of $(d^\ell_{ij})_j$ first and then multiply by $c_\ell$. The response error after clipping tends to zero by (34) and Cauchy–Schwarz. Remove the hidden variables by conditioning on the observed trajectories. For a clipped vector on one full copy the conditional mean depends on that site's trajectory only, since the density $L$ is already observed. The factor $c_\ell$ is an observed scalar. For joint tables outside the separate span, the same pairing identity holds by conditioning at the cutoff on the separate copies before passing to the limit. In detail one first replaces the bounded weight $L c_\ell$ by its rectangular expression, already a product of the separate indicators, and uses independence. For bounded simple joint tables this is exact, without summing errors per entry. The identity extends to bounded families and then to true second norm by the density bound on the rectangle. This proves the asserted replacement and (33).

In fact the left side of (33) vanishes at **every fixed** $T$. Divide $[0,T]$ into $N$ consecutive smaller intervals and apply the estimate on each, using the same orthogonality. A site vector on a smaller interval extends by zero and its coefficients are allowed in the original space. The factors from normalisation are the square roots of the length fractions. Cauchy–Schwarz bounds their weighted sum of the restricted norms by the full norm of $I$. If necessary take lengths differing by one mesh interval, or use fixed endpoints with the last crossing block omitted. The finitely many omitted terms cost $o(1)$ by the original energy bound. The estimates on the retained intervals are uniform for lengths tending to $T/N$ by stationarity, fixed slightly extended enclosures and continuity of the terminal column. Let $N\to\infty$ and use the spectral theorem on the right of (33). Equivalently the projected increment belongs to the closed span of the block-odd projections of the single-site spaces.

## The two orders of a bounded operator on a single Wilson step

Use an exterior region $E$ in one coordinate half-space with strictly positive margin. Let $A=A^*$ be on the opposite side with a common time margin at that cut. Use a smooth real time average within that margin, retaining the name $A$ for the result. More generally the argument uses a bounded first time commutator on $\mathcal H_c$ for its common extension. Take any $u,v$ in the form domain in the physical sector. Choose representatives as in (15) separately for $u,v,Au,Av$. Then
$$
 \lim_{\rm ord}\left\|P_{\epsilon,E}
      \frac{R_\epsilon-R_\epsilon^\theta}{\sqrt{2\epsilon}}\right\|_1=0,
 \quad
 R_\epsilon=
       \overline{(Au)_\epsilon(X_0)}v_\epsilon(X_1)
                -\overline{u_\epsilon(X_0)}(Av)_\epsilon(X_1).   \tag{37}
$$
The superscript reverses the step, without conjugating the expression. The result permits arbitrary dependence of the bounded exterior probe on the original links in the step. It does not require a microscopic operator representing $A$ with any prescribed rate.

For example take $A$ to be the smooth real time average of a central projection in the prescribed cone, with a real vacuum column $a$. Take a bounded Hermitian interior $B$ of strict clearance with $b=B1$ real and of finite energy. The time support is small enough for $[A,B]=0$. Then
$$
 \lim_{\rm ord}\left\|P_{\epsilon,E}
    \frac{ b_\epsilon(X_0)a_\epsilon(X_1)
                    -b_\epsilon(X_1)a_\epsilon(X_0)}{\sqrt{2\epsilon}}
                    \right\|_1=0.                              \tag{38}
$$
In fact $A b=B a$ is a finite-energy column, and it is the column of the Hermitian product $AB$ in the larger cone. It is real when the two operators are time-reflection invariant, as is automatic from the real columns in a common separating time-reflection invariant cone. Apply (37) to $u=b,v=1$ and (17) to $AB$. The two memberships supply respectively the exterior order and the commutation with $B$. In (38) neither of the two operators has been assumed to act by multiplication on the row. The conclusion is in first norm. There is no multiplication of two energy approximations on the same row in (38).

### From the original step to a pair of restarts

It suffices to pair with every varying odd reading $J$ of the exterior step, $|J|\le1$. For two columns $f,g$ use
$$
 D_\epsilon(f,g)=\frac1{\sqrt{2\epsilon}}\,
       \mathbb E[J\,\overline{f_\epsilon(X_0)}g_\epsilon(X_1)] .
$$
By reversal and subtracting the two diagonal products in the antisymmetric difference,
$$
 |D_\epsilon(f,g)|\le\tfrac12
       \big(\|f_\epsilon\|\|Z_\epsilon(g)\|
                          +\|g_\epsilon\|\|Z_\epsilon(f)\|\big).   \tag{39}
$$
Thus in (37) the two terms define continuous forms on the common form domain, uniformly in ordered upper limit. The estimate holds also on $\mathcal H_c$ with its actual row embedding. Indeed (2) and (15) there use bounded compact positive-clearance restarts directly. A bounded first time commutator gives continuity of $\widetilde A$ in the form norm, by the graph estimate in the generator domain and interpolation, or by the integrated squared real-time differences. For a smooth average this commutator bound on the enlarged space follows from [time covariance there](../Archive/10-Time-faces/YM4_Exterior_Histories.md#time-covariance-on-the-additional-columns).

For $m=h/\epsilon$ use $J^{(m)}=m^{-1/2}\sum_{k<m}J_k$. The exact Markov identity gives
$$
 \frac{\mathbb E[J^{(m)}\overline{f_\epsilon(X_0)}g_\epsilon(X_m)]}{\sqrt{2h}}
     =\frac1m\sum_{k<m}
            D_\epsilon(Q^k f_\epsilon,Q^{m-1-k}g_\epsilon),       \tag{40}
$$
where the arguments on the right specify the row representatives themselves. This differs from $D_\epsilon(f,g)$ by $o(1)$ in the order of the Wilson limits followed by $h\downarrow0$. Indeed apply (39) to the two telescoped differences. The ordinary and increment norms of $(1-Q^k)f_\epsilon$ are bounded by those at $m$, tending to zero in this order by (15) and spectral truncation. The same holds for $g$. No bound is needed on an increment of $f_\epsilon g_\epsilon$.

It now suffices to prove the limiting equality of $D_\epsilon(\widetilde A u,v)$ and $D_\epsilon(u,\widetilde A v)$ when $u,v$ come from bounded compact upper readings strictly on the left with positive time margins. These columns are bounded as row functions and form a core. Indeed the left columns are total by the spatial analyticity of clear upper readings, and applying arbitrarily small fixed heats gives a graph core. For their representatives in (15) one can take the conditional row means before the positive spare heat, followed by the corresponding power of $Q$. This preserves the bound by Markov contraction and gives energy convergence by the positive heat. In (40) at least one factor of each term is now uniformly bounded. At fixed $h$ the stationary calculation (18) bounds the second norm of $J^{(m)}$ by one, so the other row may be approximated in second norm. After this approximation clip $J^{(m)}$ in the fixed-$h$ comparison as in (20), then remove the errors. Equivalently the bounded approximants see the same limiting pairings with the weak second-norm representative of this exterior history, of norm at most one. To check the latter formulation, the first-norm tail of the original $J^{(m)}$ above a fixed height $K$ is at most $1/K$. Transfer the clipped readings, use weak compactness and let $K$ increase. The resulting odd reading is common to the two pairings. All divisions in (40) at this stage are by the fixed $\sqrt{2h}$.

### Crossing a single packet between two external rows

For any such odd exterior history $D$ of second norm at most one on $[0,h]$, write $Y_D$ for its interval insertion, used as a pairing with one bounded row argument. Use the two-cut functional for $\widetilde A$ with the two fixed upper left readings for $u,v$ each shifted further up by $h$. The two values as the right packet moves from displacement zero to $-h$ are
$$
                \langle\widetilde A T_h^c u,Y_D v\rangle,\qquad
                \langle u,Y_D\widetilde A T_h^c v\rangle ,
                                                                    \tag{41}
$$
where $T_h^c=e^{-hH_c}$. This uses conditioning on the two ends of the right packet, with the lower left observation reflected. Both orders use only one lift. At a coincident end one may use a strict time displacement first and then continuity of the heated external columns. The argument for square-integrable $D$ follows by odd clipping as one external row is bounded in each order.

The spatial derivative bound for this displacement is $C_{u,v,A}\sqrt h$. To see this use [the summation in (6)](../Archive/10-Time-faces/YM4_Exterior_Histories.md#the-displacement-estimate-after-summing) with the two fixed external readings. The two-cut functional has norm bounded by their two supremum bounds times $\|A\|$, by the squared-kernel calculation. Each normalised sum of successive translates of $D$ has second norm at most one by (18). The spatial margin gives the uniform analytic disc estimate for this sum. Taking the finite differences of sums and then Cauchy's bound gives the stated factor. Hence (41) differs by $O_{u,v,A}(h^{3/2})$. Removing the two extra heats costs $o(\sqrt h)$ by $\|(1-T_h^c)u\|=o(\sqrt h)$ and the corresponding bound for $v$, using the bounded opposite argument. This proves the desired equality by (40). Finally use the form-core approximation and (39), then take the supremum over the odd readings. Real and imaginary parts or the bounded polar sign give the first norm in (37).

### A second-norm version with a choice of representatives

For (38) fix **any** representatives of $a$ satisfying (15). One can choose representatives of $b$ satisfying (15) so that
$$
 \lim_{\rm ord}\left\|P_{\epsilon,E}
    \frac{ b_\epsilon(X_0)a_\epsilon(X_1)
                    -b_\epsilon(X_1)a_\epsilon(X_0)}{\sqrt{2\epsilon}}
                    \right\|_2=0 .                              \tag{42}
$$
The same choice works simultaneously for all exterior probes on the step. For (37) one may likewise choose the two input representatives and compatible output representatives with second-norm convergence of the displayed prediction. These are statements on the original steps. They do not assert a second-norm bound on the row products for every possible choice of representatives in (15).

Here is the extra bound. At a fixed cutoff write $L=(1-Q)/\epsilon$, $e_\epsilon(f)=\|Z_\epsilon(f)\|^2$ and $K=\|w\|_\infty$, $D=\|Lw\|_\infty$. For any row $f$ set $\Lambda=(2\epsilon)^{-1}\mathbb E[|f(X_0)|^2|w(X_1)-w(X_0)|^2]$. Then
$$
 \begin{split}
 \Lambda
    &=\operatorname{Re}\langle |f|^2w,Lw\rangle
                         -\tfrac12\langle |f|^2,L|w|^2\rangle\\
    &\le K D\|f\|^2+2K\sqrt{e_\epsilon(f)\Lambda},\\
 \left\|\frac{\bar f(X_0)w(X_1)-\bar f(X_1)w(X_0)}
                    {\sqrt{2\epsilon}}\right\|_2
    &\le \sqrt{K D}\|f\|+3K\sqrt{e_\epsilon(f)} .                \tag{43}
 \end{split}
$$
Use the increment pairing for the second term of the first equality, $|\Delta |f|^2|\le|\Delta f|(|f(X_0)|+|f(X_1)|)$, and reversal. Truncation at this fixed cutoff suffices for unbounded $f$. The last line follows by solving the quadratic inequality and taking the two differences. The estimate also holds with the roles exchanged.

Use the smaller core of time averages over a fixed positive interval $[\alpha,\alpha+\beta]$ of positive-clearance bounded left packets. This is still a form core. First choose a fixed positive heat on the total set, approximate the heat by such averages, then decrease the heat. Each member has uniformly bounded representatives with uniformly bounded $Lw$. Indeed average the corresponding consecutive powers of $Q$ applied to a bounded representative of the initial packet's prediction. The generator telescopes and costs at most $2/\beta$ times the initial supremum bound, up to rounding. Energy convergence follows from the spare heat. In (41) one may take the actual averages by bounded approximation of the interval integrals.

For either term of (37) on this core, choose the argument without $\widetilde A$ as $w$. Now take **any** odd exterior reading with second norm at most one in (39)–(40). The last line of (43) replaces (39) by duality. In telescoping (40) the changes to $f$ tend to zero in the two norms there as before, while $Q^k w$ retains both bounds. For the change $w'=(Q^k-1)w$ one has $\|w'\|_\infty\le hD$ and $\|Lw'\|_\infty\le2D$. Hence (43) also makes this change vanish. The normalised grouped readings still have second norm at most one by (18), so (41) proves the second-norm assertion on the smaller core by the same limiting argument. This uses only one bounded row factor per term.

For (42) take real core columns $b^{(j)}$ tending to $b$ in form norm on $\mathcal H_c$, with the cut held fixed, and use $v=1$. The term involving $a$ uses its already fixed representatives throughout. For the other term,
$$
 \limsup_{\rm ord}\|P_{\epsilon,E} Z_\epsilon(\widetilde A b^{(j)})\|_2
       \le\|H_c^{1/2}\widetilde A(b^{(j)}-b)\| .
$$
Indeed (17) applies to $Ab$ from (38) and the error has its true increment norm by (15) and polarisation. The right side tends to zero by form continuity. The array $b_\epsilon$ can now be chosen by a diagonal in $j$, requiring ordinary row convergence, energy convergence, and the bound on the already projected second norm at that stage. Concretely use nested sets of indices in the ordered extraction where the three errors at stage $j$ are within $1/j$ of their limiting bounds, also requiring $\epsilon\le1/j$. Use the last reached stage at each index. Ordinary convergence here is measured against any fixed representatives of $b$ in the row isometry. This selects one array after the supremum over exterior unit readings. There is no multiplication of an approximation error for $b$ by an inverse mesh size. For (37) make the same diagonal for the two input and two output columns using form convergence of the images. For an input already on the smaller core one may keep its specified bounded-generator representatives.

### Several exterior directions for the two orders

Equations (37), (38) and (42) also hold for the **joint** one-step reading in the six groups of [the exterior construction](../Archive/10-Time-faces/YM4_Exterior_Histories.md#including-edges-and-corners), including the indicated edges and corners. Keep all the positive spatial gaps in that description. Use its common extension of $A$ and its time translates, with the larger cone strictly on the inner side of the cuts. Here we use the tiny-polygon and fixed-tube estimates specified below. In (42) the representative is chosen once for the whole joint observation.

First, the external core readings in (41) can be required to have spatial supports in one small open box inside all the cuts. Only a form approximation to **physical** columns is needed, although the approximants may lie in $\mathcal H_c$. By [the argument for cyclicity using tiny polygons](../Archive/02-Reconstruction/YM4_Polygon_Lengths.md#cyclicity-for-bounded-double-cones), the closed span of positive-time lists of arbitrarily small marks with small Euclidean tilts and separated time windows contains the physical sector. For each fixed list leave spare heat between its letters and at the bottom. Its vector is real analytic in the independent spatial displacements, since each displacement occurs in the two neighbouring translation factors with spare heat. Orthogonality to all placements in the small open box therefore implies orthogonality to that list at every placement. Take the individual marks small enough for this use. The [fixed-tube version of the microscopic averaging estimate](../../MICROSCOPIC_WILSON_LOCALISATION.md#a-version-independent-of-the-pressure-rate) supplies bounded compact readings in this same box. Use [the selected two-interval bound](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#L52) for the difference in a cell having the time face as lower wall, with the other walls distant and a fixed positive time clearance. Trace Hölder at exponents $S/b,S/(S/2-b)$ bounds the selected upper vector norm by a fixed constant times the sixteenth root for this difference in the first cell. In the fixed-tube comparison place the spatial centres far from the spatial faces. The fixed-tube proof only needs strict separation of the reflected copies in that cell. The upper and lower list are separated by the spare heat and the other temporal copies by the large cell. The lattice paths, scalar divisions and error bounds of that result remain in force. Thus the approximation is in the enlarged space before any physical compression. Taking fixed positive heat averages then gives the required form core with bounded-generator representatives as in (43).

For fixed external packets in that box the two values in (41) still have a common analytic continuation in the displacement of the entire joint right history, bounded by $C\|D\|_\infty$. In the proof for [several boxes](../Archive/10-Time-faces/YM4_Exterior_Histories.md#several-boxes) retain the two external packets in each two-cut functional. The change in its bound is their two fixed supremum bounds. Restrict all displacements to a neighbourhood small compared with their time margins. The tangential restorations keep them to the left of the relevant planes and retain the margins. For arbitrary joint tables it suffices to approximate finitely many strictly upper and lower values within these margins. In each pairing approximate the vector on which $\widetilde A$ has acted by a bounded positive-clearance packet and leave the other fixed external packet in place. The two extra packets in the ordinary integral lie beyond the ends of the joint window with strict time clearance. Thus the [separated-history comparison (13)](YM4_History_RG.md#separated-sets-of-arbitrary-shape) applies, using the extra packets as spectators. For several placements take a common refinement of the step-density approximations in the product marginals and the same rectangular averages. Use a dense set of displacements in the two open intervals and normal families. This gives the common continuation and bound. Its real values on those intervals are bounded by $C\|D\|_2$ by conditional Cauchy–Schwarz using the bounded external reading on the packet side. These bounds hold up to the corresponding ends.

We detail the second-norm passage since (18) alone gives no fixed clipping rate on the grouped exterior readings. Take any odd $D$ of second norm at most one. Clip at $K=h^{-3/4}$. The clipped analytic function has second derivative bounded by $C K$ near zero and values bounded by $C$ on a real segment starting at zero. A forward difference of length $c K^{-1/2}$ therefore bounds its first derivative there by $C'\sqrt K$. The change to $-h$ costs $O(h\sqrt K+h^2 K)=o(\sqrt h)$.

For the omitted part remove the spare heats on the external arguments first, at cost $o(\sqrt h)$ using their second norms and the bounded opposite reading. Each pairing with the odd remainder uses an antisymmetric difference $\bar f_0 w_h-\bar f_h w_0$ up to a factor of two, where $f$ has finite energy and $w,H_c w$ are bounded on the row. The sum of the squared moduli of these differences over subdivisions of a fixed interval is uniformly integrable. For bounded form $f$ this follows by the two product differences and the usual summed-increment estimate. For general $f$ approximate in form norm by bounded form functions. Apply (43) to the error at the actual physical step $h$ with $Q$ replaced by the stationary heat, using $\|(1-T_h^c)w/h\|_\infty\le\|H_c w\|_\infty$. The resulting vector second-norm error is uniform in $h$. This proves the asserted uniform integrability. On the same subdivision the probability of **any** discarded event is at most $C/(hK^2)=o(1)$. Hence by stationarity the squared difference restricted to the discarded event on one block is $o(h)$ in expectation. Pairing with the remainder costs $o(\sqrt h)$ by Cauchy–Schwarz. This proves the small change in (41) also for the original $D$. The one-step argument and the diagonal above now go through without any additional factor for the number of outcomes.

### Both restrictions in the operator identity

Take $A$ to be a fixed smooth time average of a Hermitian operator satisfying the two spherical conditions, with strict margins at the chosen exterior groups and at the admitted inner measurements. Equation (37) remains valid with the conditioning enlarged by **any fixed finite collection of the inner sharp labels on both rows**, using continuity partitions. In particular now both memberships are used for the identity on arbitrary pairs of form vectors. Also, with $g_\epsilon,f_\epsilon$ as in (22), one can choose the representatives in (37) to give
$$
 \lim_{\rm ord}\left\|P_{\epsilon,E}
      \left[g_\epsilon(X_0)f_\epsilon(X_1)
             \frac{R_\epsilon-R_\epsilon^\theta}{\sqrt{2\epsilon}}\right]
                                                    \right\|_2=0 . \tag{44}
$$
The projection in (44) conditions on the exterior only. The choice can be made simultaneously for any fixed finite collection of the bounded interior coefficients. In particular there is no norm bound on the original exterior dual reading other than its second norm. A second norm after conditioning on both sets of labels would additionally involve inverse conditional probabilities and is not asserted here.

Here is the argument. Work first on the smaller core of (43) with $u,v$ both bounded-generator packets. At a fixed physical $h$ write
$$
 D_h^0=\overline{(\widetilde A u)_0}v_h
                      -\bar u_0(\widetilde A v)_h .
$$
For $D$ any odd exterior history of second norm at most one and $g$ any **fixed** bounded real interior sharp coefficient,
$$
       \mathbb E[g(X_0)D (D_h^0-(D_h^0)^\theta)]=o(\sqrt h).
                                                                    \tag{45}
$$
For the first product it suffices to compare the following two orders:
$$
       \langle\widetilde A (gu),Y_D v\rangle,\qquad
       \langle gu,Y_D\widetilde A v\rangle .
$$
Indeed multiplication reduces the enlarged space and commutes with the common extension by the [vacuum and single-cut argument](../Archive/10-Time-faces/YM4_Exterior_Histories.md#time-covariance-on-the-additional-columns). Keep the label at the **initial time** in both orders. Move only the exterior packet by $h$ to $[h,2h]$. Write $v^{(-h)}$ for the original upper reading moved back by $h$ within its spare clearance. The two resulting pairings are
$$
    \langle T_h^c\widetilde A(gu),\,Y_D v^{(-h)}\rangle,\qquad
    \langle \widetilde A T_h^c(gu),\,Y_D v^{(-h)}\rangle .
$$
The first placement is the ordinary positive displacement on the upper side of the insertion at zero. In the second use the continuation through the insertion at $h$, with the interior label on the lower side. Their difference costs $O(h)\|D\|_2$ by the bounded time commutator and the fixed supremum bound on $v^{(-h)}$. In particular one does not estimate $(1-T_h^c)(gu)$ divided by $\sqrt h$. The movement cost is $O(h)\|D\|_2$ at a single plane by the spatial margin. For several exterior directions the same analytic identification holds with the fixed left label in the external packet. First use bounded $D$ as above and then the clipping at $h^{-3/4}$. For the unbounded tail at the **original** placement one uses the antisymmetric difference, multiplied by the bounded $g(X_0)$, with the same uniform integrability as after (43). Equivalently make the comparison of the two orders for the clipped $D$ and make the reflected comparison before restoring the discarded part. In the reflected comparison $g$ is at the terminal time. Move the exterior packet backwards by $h$, or take the adjoint-order calculation with the two external vectors interchanged. This proves (45).

On the original microscopic step apply the grouping argument in (22) with $B=g_\epsilon(X_0)f_\epsilon(X_1)$, an exterior reading $J$ of norm at most one, and the odd part $I$ of $BJ$. Formula (40) is applied with $I$ to each of the two orders, using (43) as before. The new array paired against the grouped readings is the antisymmetric difference of $D_h^0$ on the successive blocks, divided by $\sqrt{2T}$ for the total length $T$. Its squared vector norm is uniformly integrable by the bounded-generator calculation after (43). At fixed subdivision the ungrouped factors converge in the required product second norm since one row factor is uniformly bounded and the other is second-norm convergent. Thus the convergence in probability replacing $V$ by $R$ in (22) suffices for the pairing here as well. The grouped exterior reading in $R$ is odd and its normalised second norm is at most one. Use (45) with the fixed product $gf$ at the initial row. Summing uses stationarity exactly as in (22). This proves (44) on the core.

The diagonal argument following (43) gives (44) for the stated choice of representatives. For arbitrary form representatives, duality against bounded exterior readings and (39) give first-norm convergence. Any bounded table on the enlarged observation at the start of this paragraph is a finite sum of these products times bounded exterior readings, with a fixed number of terms. Taking the supremum gives the enlarged version of (37).

## The small-section bound at one original step

For this result use the following choice of the stationary comparison on the same Wilson sequence. In [the concatenation inequality (11)](../Archive/10-Time-faces/YM4_Remote_Face.md#a-stationary-one-face-transfer-for-the-whole-limiting-sequence) take $q_1$ to be the **actual periodic one-step marginal**, including the temporal links. Use its transition as $\mathsf P$ at the start of this note, and the same reweighting $Q$ by the two selector means there. Indeed, with $K$ the unselected Wilson transfer and $N$ the temporal period in steps, the two-end density before reweighting is
$$
                    K(x,y)K^{N-1}(y,x)/\operatorname{Tr}K^N .
$$
The entrywise product of these positive kernels is positive as an operator, by the Gram representation or the Schur product theorem on finite point sets. The same holds after Markov normalisation. The conditional law of the intermediate temporal links is unchanged. This choice meets (11) by the single-segment bound there. The proof of (1)–(2) above and the history comparison following (20) use just that concatenation estimate, stationarity, positivity and the selected reweighting. Thus the full heat and row conclusions used in (15)–(20) hold for this choice. No tensor factorisation of this new one-step kernel has been used.

Take two compact spatial groups $G,E$ with strictly positive mutual distance. Let $D_\epsilon$ be an event on their two complete microscopic step records whose sections in both directions have probability at most $\delta_\epsilon\to0$ in the ordered limits. The references are the **stationary $Q$ marginals** on each step. For every finite-energy physical $v$ with (15),
$$
       \lim_{\rm ord}\mathbb E_Q\!\left[
             1_{D_\epsilon}
            |P_{\epsilon,G\cup E} Z_\epsilon(v)|^2\right]=0.     \tag{46}
$$
Thus even an unbounded detector normalised only on the actual joint step cannot draw a nonzero part of this energy from events rare in both sections. All link groups and events may vary with the mesh inside the fixed separated enclosures. The event can first be enlarged by its reversal at a cost of at most doubling the section bound.

### Moving the summed reading to the genuine plaquette law

Use an odd reading $I$ supported on this event with $\mathbb E_Q|I|^2\le1$ and $S=m^{-1/2}\sum_{k<m}I_k$, $m=T/\epsilon$ for fixed compatible $T>0$. Its second norm is at most one in the stationary chain. It is also bounded in the original selected periodic probability $P$ by a constant $C_g$ at **fixed selector bounds**. In fact the unselected periodic step and the reweighted step have density ratio bounded in both directions at those bounds. In the unselected periodic law the covariance of $I$ and each later translate up to $m-1$ is nonpositive. In the transfer trace the kernel of the marked step has transpose its negative by reversal. Pair its adjoint with the other copy across the two nonnegative empty powers to get the negative of a squared Hilbert–Schmidt norm. The powers have exponents $k-1$ and $N-k-1$ for separation $k$. For complex readings apply this with conjugation in the correlation, or work on the two real parts. Truncate first at fixed cutoff. The selected weight relative to the periodic law is bounded at fixed selector bounds, proving the assertion.

Consequently in a pairing with a bounded compact spectator $0\le F\le1$ beyond the interval at strict clearance, the expectation of $F S$ can be moved to $P$ with vanishing error before removing the selector bounds. Use the local variation comparison in (20) on clipped $S$ and then the two second norms just proved. The projections on a step have not been transferred by this argument.

### The entropy bound without a selector loss

Use the separating walls in (28) in the actual periodic law. At **finite cutoff**, the $F$-weighted law can be written exactly as
$$
        d\tau(w)\,a_w(x)\,d\lambda(x)\,b_w(y)\,d\kappa(y).
$$
Here $\tau$ is the actual wall law and $\lambda,\kappa$ are the respective **stationary** trajectory marginals over $[0,T]$. The densities are those of the two conditional laws, the second weighted by $F$, relative to these references. All these finite-volume reference changes are legal by strict positivity. The masses of $a_w,b_w$ are one and at most one. The factorisation is the original conditional plaquette identity, since the selectors and $F$ are outside the first enclosure.

At fixed selector bounds first truncate the two densities from above at $K_g<\infty$. One can make the discarded mass as small as desired in the preceding limits. Moreover for any fixed exponent $p$, the retained densities $a,b$ satisfy, in upper limit at fixed selector bounds through selector separation,
$$
   \int a(1+\log^+a)^p\,d\lambda\,d\tau
        +\int b(1+\log^+b)^p\,d\kappa\,d\tau\le C_p              \tag{47}
$$
independently of the chosen truncation and of the selector bounds. Here the truncation is fixed before the preceding limits. To see this apply the [mixture estimate with its count (17)–(18)](YM4_History_RG.md#entropy-of-separated-histories) to the wall and either record in $P$. Its event estimate $P(D)\le A_r\,(\tau\otimes\lambda)(D)+C\epsilon_r+o(1)$ uses the true marginal first. Replacing that marginal by the stationary one costs $o(1)$ at fixed $r$ by the same total variation comparison. The estimate is uniform over events. For the event where the density exceeds $2A_r$, the product term costs at most half the actual mass. The same holds for the weighted law by domination. This proves the asserted tail bound. Sum over levels only up to the fixed truncation as in (17) there, using $\epsilon_r=C\exp(-c r^{3/2})$ and $\log(2A_r)\le C\exp(Cr)$. The constants persist through selector separation at each fixed level by [the cancellation with the selector denominator](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#L52). This proves (47) without asserting uniform integrability of the untruncated logarithms before those limits.

One may also discard walls for which the product of the two remaining masses is less than $\kappa_g>0$. All discards at this stage are from below the actual $F$-weighted measure. Choose $K_g$ large and $\kappa_g$ small enough that their pairing costs at most a prescribed $\eta$ by the bound $C_g$ on the periodic second norm. These choices precede the continuum and separation limits at the fixed selector bounds. Call the remaining subprobability $\rho$.

Lift $\rho$ to independent full stationary copies with the two densities on their observed trajectories. At each wall use the two full-block conditional densities $a_j,b_j$ of these weights on one step. Write $d_j$ for the simultaneous odd likelihood ratio of their product as in (31). Then
$$
     \mathbb E_\rho S
      =\mathbb E_\rho\frac1{\sqrt m}\sum_{j<m} I_j d_j .
$$
The squared likelihood sum $\sum_j |d_j|^2$ is uniformly integrable in this lifted measure at the fixed choices, by (34) on the independent product chain. Normalising the conditional densities costs at most $K_g^2/\kappa_g$ in supremum bound, and normalisation does not change $d_j$.

The next step removes the factor $C_g$ from the important estimate. The marginal of $\rho$ on the two observed trajectories is bounded above by the actual periodic marginal. Its excess over the stationary **joint** trajectory law has mass $o(1)$ through the comparison at fixed selector bounds. Split off that excess, lifting the split by the observed trajectories alone. On the excess the last pairing costs $o(1)$ by (34) and the bound $\mathbb E_\rho[m^{-1}\sum_j|I_j|^2]\le C_g^2$ from the original periodic step comparison. On the rest the same bound is **one** by the stationary joint law. Consequently
$$
   |\mathbb E_P[F S]|\le \eta+o(1)
             +\left(\mathbb E_\rho\sum_{j<m}
                    1_{D_\epsilon,j}|d_j|^2\right)^{1/2}.         \tag{48}
$$
This argument uses the absolute continuity of the integrated likelihood cost on small sets of trajectories, not a comparison of probabilities divided by $\epsilon$.

Symmetrise the expression under the square root and use (29) for the two independent copies. The sections are unchanged when all hidden variables are retained, since the event itself uses only the observed part of each step. With a **new** threshold $K$ the squared cost is at most a constant times
$$
 \int\!\left[
 \left(2 K\delta_\epsilon+\int b1_{\{b>K\}}\,d\kappa\right)
                           \operatorname{Ent}_\lambda(a)
 +\left(2 K\delta_\epsilon+\int a1_{\{a>K\}}\,d\lambda\right)
                           \operatorname{Ent}_\kappa(b)
       \right]d\tau .
$$
The integrated squared entropies are bounded uniformly by (47) and Jensen, since both masses are at most one. The integrated tails tend to zero uniformly as $K$ increases, again by (47). Thus first take the ordered limits at fixed $K$, then increase $K$ and remove $\eta$. This proves vanishing of the fixed-spectator pairing. The two endpoint restarts and (19)–(20) now prove (46) by the same argument as for (26), using the stationary chain for the endpoint errors. This time the measured step has remained the original Wilson step throughout.
