# The contribution of the intersection of two translated spheres

Use one Hermitian observation $A$ satisfying the two [Wilson conditions (3)](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) at $(R,d)$ and write $v=A1-\omega(A)1$. Set
$$
    \delta=K_0(v,v)-K_d(v,v),\qquad B(l)=K_l(v,v)-K_{2l}(v,v).
$$
All estimates below hold in the selected completion. In particular they apply after the [divided insertions](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L129) and the [limits choosing the ergodic vacuum](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1625). There is no assumption that $A$ is generated in the thin region or has a bounded presentation there.

The calculation gives a bound at the scale of [(S₀)](../09-Boundary-inequalities/YM4_Spherical_Means.md#two-fixed-proportions-at-each-scale) for the part of a spatially averaged correlation carried by joint measurements in each of three pieces of the intersection. It also removes joint measurements on the two sides away from the intersection. The displacement average uses a positive Fourier multiplier, so it majorises the desired heat difference. The residual in (6) below is retained.

## A displacement average on the original observation

Use the real Hilbert scalar product. Let $k$ be an even real smooth probability density in $(-1/32,1/32)$, let $0<b\le d$, and set
$$
  z_b=H^{1/2}\widehat k(bH)v,\qquad
  m_d(E)=\int_0^d E|\widehat k(bE)|^2\,db.
$$
The integral is comparable to $\min(dE,1)$ by changing variables to $bE$. Thus $\int_0^d\|z_b\|^2db\le C\delta$. The common real time average preserves the two inclusions at width $d+b/32$. These facts use the spectral calculus on the selected columns, with no moment assumption on $v$.

Let $d\le l\le R$, $L=l/64$, and let $w_l$ be the probability density of the difference of two independent points in $[0,L]^3$ with independent coordinates of density $e^{-t/L}/(L(1-e^{-1}))$ on $[0,L]$. Then $w_l\le C l^{-3}$, it is supported in $[-L,L]^3$, and
$$
      \widehat w_l(p)\ge (1+L^2|p|^2)^{-3}.
$$
Indeed in each coordinate the squared numerator of the normalised transform is $|1-e^{-1+iLp_j}|^2/(1-e^{-1})^2\ge1$. With $U_y$ the spatial displacement, define
$$
  I_l=\int_0^d\int w_l(y)(z_b,U_y z_b)\,d^3y\,db .
$$
The comparison with the two positive heat times is
$$
       0\le B(l)\le C(l/d) I_l .                                \tag{1}
$$
In the joint spectrum the multiplier for $I_l$ is $m_d(E)\widehat w_l(p)$. Since $|p|\le E$, the bound follows from $\min(dE,1)\ge(d/l)\min(lE,1)$ and the exponential decrease of $e^{-lE}$. All displacement and $b$ integrals are absolutely convergent before using positivity.

**A single time average.** One may instead use the one-sided truncated exponential $p(t)=e^{-t}\mathbf1_{(0,1)}(t)/(1-e^{-1})$ from [the frequency calculation](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#sharpening-the-initial-norm) and the single vector
$$
             Z_p=\sqrt{dH}\,\widehat p(dH/32)v .
$$
In (1), (4), (6) below replace all integrated pairings $\int_0^d(z_b,Dz_b)\,db$ by $(Z_p,DZ_p)$ and $\delta$ on the right by $q_d(v)$. Indeed $\|Z_p\|^2\asymp q_d(v)$, and the time support still fits. For (1) the multiplier after multiplication by $l/d$ dominates
$$
      \frac{lE}{(1+(lE)^2)^4}\ge c e^{-lE}(1-e^{-lE})
$$
for a numerical $c>0$. In this version only one frequency of the [distinct-step Wilson sum (3)](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#the-frequency-on-the-actual-wilson-sequence) is needed for the initial norm.

## Resolving the region where both spheres meet

It suffices to consider $d\le R/128$ since otherwise (1) is bounded at the required order directly. Put
$$
  S_c=\{(t,x): |t|+\big||x-c|-R\big|<2d\}.
$$
Let $e_i$, $1\le i\le3$, be the coordinate axes. Split the meeting region into the following disjoint open parts, with the separating faces omitted:
$$
   D_i(y)=S_0\cap S_y\cap
         \{|x_i|>R/3+|t|,\quad |x_j|<R/3-|t|\ (j<i)\}.
$$
At time zero, off the separating faces every point belongs to some part because $|x|>R-2d$. The two signs for $x_i$ are taken **together**. The time margins keep the sectors mutually spacelike.

For an open region $D$ use any finite join of the algebras of double cones compactly inside $D$, with all bounded Hermitian kernels in that join. Let $P(D)$ project onto the closed real span, over all such joins, of $H^{1/2}C1$ for kernels with finite half-energy. Put $P_i(y)=P(D_i(y))$. Orthogonality for strictly spacelike separated observations follows by differentiating the imaginary part of the vacuum time correlation as in [the local energy form](../09-Boundary-inequalities/YM4_Scalar_Cancellation.md#the-local-energy-form). Thus the three ranges are pairwise orthogonal at fixed $y$.

For **every** vector $Z$ one has
$$
 \int w_l(y)\sum_i\big(\|P_i(y)Z\|^2+\|P_i(y)U_y Z\|^2\big)\,d^3y
                         \le C(d/l)\|Z\|^2 .                     \tag{2}
$$
In particular the constant is uniform as $l/R$ decreases.

For the first term fix $i$ and $y_\perp$, and compare $y,y'$ differing only in coordinate $i$. At any base position $x$ used for the first measurement,
$$
      \big||x-y'|-|x-y|\big|
           \ge \tfrac14 |y'_i-y_i| .                            \tag{3}
$$
Indeed along the line the derivative of the distance has one sign, and absolute value at least $(R/3-L)/(R+2d+\sqrt3 L)>1/4$. At any second position $x'$ in the other region, the reverse triangle inequality gives
$$
      |x-x'| \ge \tfrac14 |y_i-y'_i|-4d+|t|+|t'| .
$$
Consequently the two complete measurement families are spacelike separated with a positive time margin for $|y_i-y'_i|\ge24d$. This proof permits arbitrary joint operations inside each family.

For the second term translate back by $-y$ in each projection. The supporting regions now lie in $S_0\cap S_{-y}$ and $|x_i|>R/3-L$ in the new coordinates. The same calculation with derivative lower bound $(R/3-2L)/(R+2d+\sqrt3 L)>1/4$ applies, even though the sectors themselves now depend on the displacement.

On each line, at a fixed offset modulo $24d$, Bessel's inequality bounds the sum of squared projections by $\|Z\|^2$. Integrating the offset costs $24d$. Integrating the two remaining coordinates costs $(2L)^2$, and the density bound proves (2). Measurability follows since any finite collection of assignments satisfying the strict conditions remains available for all nearby parameters, so the squared projection of a fixed vector is lower semicontinuous. This also works for the continuous input $U_yZ$.

By Cauchy–Schwarz at the two ends of the pairing, (2) gives
$$
  \int_0^d\!\!\int w_l(y)\sum_i
    |(P_i(y)z_b,P_i(y)U_yz_b)|\,d^3y\,db
                         \le C(d/l)\delta .                     \tag{4}
$$
Thus after the factor $l/d$ in (1) the entire contribution in (4) costs $C\delta$. No signs of the separate correlations were used.

## The two bulk contributions

Write $M_r(c)$ for the ball algebra and put
$$
       N_c(a)=M_{R-a}(c)\vee M_{R+a}(c)' ,\qquad 0<a<R .
$$
For fixed $y$ take the real energy projections $Q_0,Q_1(y)$ of the two families
$$
       \bigcup_{a>2d}N_0(a),\qquad
       \bigcup_{a>2d}\big(N_0(2d)'\cap N_y(a)\big) ,             \tag{5}
$$
respectively, using $a<R$ and taking bounded Hermitian kernels of finite half-energy as above. The first family includes arbitrary joint operations on the two bulk regions at zero centre. The second includes operations in the original layer that are joint on the two bulk regions at the displaced centre. No assertion about generation of relative commutants is needed. In (5) measurability again follows from strictness in the moving parameter, since $N_y(a)\subseteq N_{y'}(a-|y-y'|)$ when $|y-y'|<a$.

These two ranges and all three ranges in (4) are pairwise orthogonal. In fact the first family commutes under small time displacements with $N_0(2d)'$ by the strict margin in $a$. Every finite join defining $P_i(y)$ is contained in $N_0(2d)'\cap N_y(2d)'$. The second family therefore commutes with it for a time interval by the same argument at centre $y$. The real energy identity applies to these intervals, however small. Also $Q_0z_b=0$ and $Q_1(y)U_yz_b=0$ by the two memberships of the time averages of $A$ and of its translate.

Consequently, with the orthogonal projection
$$
           L_y=1-Q_0-Q_1(y)-\sum_iP_i(y),
$$
we obtain for the actual translated pair
$$
 \left| I_l-\int_0^d\!\!\int w_l(y)
                (L_y z_b,L_y U_y z_b)\,d^3y\,db\right|
                         \le C(d/l)\delta .                     \tag{6}
$$
The roles of the two centres in (5) can be interchanged. This follows by interchanging their bulk conditions throughout the proof, with strictness in both variable radii if needed for measurability, or by translating back and changing $y$ to $-y$.

Only the correlation on the remaining subspace is uncontrolled by (4)–(6). For example the linear sum of the three sector spaces need not include a joint operation across different sectors. Nothing in the orthogonality argument makes $L_y$ preserve a prescribed energy band. The projections here resolve components of one pair of vectors. The proof does not require an optimum as a function of the radius.

## The whole meeting region for macroscopic displacements

There is also a bound on $P_*(y)=P(S_0\cap S_y)$ which allows joint operations on the entire intersection. For $d\le R/128$,
$$
 \int w_l(y)\big(\|P_*(y)Z\|^2+\|P_*(y)U_y Z\|^2\big)\,d^3 y
      \le C\min(1,Rd/l^2)\|Z\|^2.                              \tag{7}
$$
To see this write $y=t n$ with $t>0$. The difference of the two squared spatial radii shows that every point $(\tau,x)$ of the intersection satisfies
$$
                     |x\cdot n-t/2|\le 4Rd/t .
$$
Indeed the squared radii are both between $(R-2d)^2$ and $(R+2d)^2$. For the translated-back region the axial centre is $-t/2$. On $a<t\le2a$ with $a\le\sqrt3 L$, at fixed $n$, either set of projections has mutually orthogonal ranges at spacings $32Rd/a$ in $t$. The axial gaps exceed $4d$, and $|\tau|<2d$. This argument separates the two entire regions before forming their respective joins. Bessel and integration of the offset, as in (2), bound each unweighted $dt$ integral by $32(Rd/a)\|Z\|^2$. Multiply by $4a^2$ for the polar Jacobian, sum over the dyadic intervals up to $\sqrt3 L$, and use $w_l\le C l^{-3}$. Contractivity gives the other bound.

Thus in (6) one may replace $\sum_iP_i(y)$ by $P_*(y)$ and the error by $C\min(1,Rd/l^2)\delta$. This costs $C(R/l)\delta$ after (1), in particular the full order for $l$ comparable with $R$. The orthogonal sum with the bulk in (5) still leaves a residual even with $P_*(y)$.

## Keeping the heat scale on one copy

The average $I_l$ in (1) may also see high invariant masses with small spatial momentum. They can be suppressed without assuming any spectral localisation of an optimiser. For $8d\le l\le R$ define
$$
 \begin{split}
   p(t)&=e^{-t}\mathbf1_{(0,1)}(t)/(1-e^{-1}),\qquad
   k=p*\check p,\quad \check p(t)=p(-t),\\
   Z&=\sqrt{dH}\,\widehat k(dH/32)v,\qquad
   Y=\sqrt{lH}\,\widehat k(lH/32)v,\\
   M&=\max\left(q_d(v),\max_{d\le 2^{-j}R\le R} B(2^{-j}R)\right).
 \end{split}
$$
Here $q_d$ is the [frequency norm squared](../09-Boundary-inequalities/YM4_Frequency_Pairing.md#the-frequency-on-the-actual-wilson-sequence). The transform $\widehat k(x)$ is positive and comparable to $(1+x^2)^{-1}$. In particular
$$
 \|Z\|^2\le C q_d(v),\qquad \|Y\|^2\le C q_l(v)\le C' M .
$$
For the last estimate, below $1/R$ use $B(R)$, on each band $[1/r,2/r]$ with $r$ in the displayed grid use $B(r)$ times $C\min(l/r,r/l)$, and above $1/d$ use $2(d/l)q_d(v)$. These intervals cover the spectrum with no dependence on their number.

There are two-sided bounds on the actual mixed correlation
$$
   c\sqrt{d/l}\, B(l)
       \le J_l:=\int w_l(y)(Y,U_y Z)\,d^3y
       \le C\sqrt{d/l}\,M .                                    \tag{8}
$$
After removing $\sqrt{d/l}$, the multiplier is
$$
        lE\,\widehat k(lE/32)\widehat k(dE/32)\widehat w_l(p).
$$
It dominates $c\,e^{-lE}(1-e^{-lE})$ by the forward cone and is bounded above by $C lE/(1+(lE)^2)$. This proves (8). In particular on a sequence with $B(l)=M\gg q_d(v)$ the mixed measurement has exactly the order $\sqrt{d/l}\,M$.

For each $y$ take **any** real energy vector $V_y$ of norm at most $\|Z\|$ from measurements on the thin displaced region $S_y$ subject only to the following geometric restriction. There is a unit direction $e$ with $|(x-y)\cdot e|>\kappa R$ at all assigned points, where $0<\kappa<1$ is fixed. The direction, the observation and all its joint dependencies may change with $y$. For any measurable choice,
$$
              \int w_l(y)|(Y,V_y)|\,d^3y
                      \le C_\kappa\sqrt{d/l}\sqrt{M q_d(v)} .     \tag{9}
$$
There is no restriction from the original sphere on these measurements. They can extend arbitrarily far along the two permitted parts of the displaced region.

Here is the uniformity in the choices. Reduce to finitely many directions within $\kappa/8$ of every direction by compactness, replacing $\kappa$ by $\kappa/2$. For one such direction split each line of centres parallel to it into intervals of length at most $\kappa R/8$. At a point of the permitted region the derivative of distance with respect to this coordinate has fixed sign and magnitude at least $c\kappa$ throughout that interval. Thus the first half of the Bessel proof of (2) applies with spacing $Cd/\kappa$. Integrating over the perpendicular coordinates costs at most $Cl^2$, and the number of intervals per line is bounded in terms of $\kappa$. This bounds the integral of the squared norm of the permitted projection of $Y$ by $C_\kappa(d/l)\|Y\|^2$. Sum over the finite directions before applying Cauchy–Schwarz. The argument applies for $d\le R/128$, and for larger $d$ the norm estimate suffices.

In (9) one can add to $V_y$ **any** vector $W_y$ from the real energy space of $N_0(l/4)$, without a norm bound on $W_y$. Indeed $Y$ comes from the first observation with width $d+l/32<l/4$ and is orthogonal to that entire space. Thus the integrand is unchanged. In particular with $V_y$ the component of $U_y Z$ in any one of the indicated measurement spaces, and $W_y$ any such bulk term, the part of (8) involving $V_y+W_y$ can be absorbed into half the lower bound at a largest scale $B(l)=M$ once $M/q_d(v)$ is sufficiently large in terms of $\kappa$. This controls the contribution at the heat scale itself. It leaves the term with $U_yZ-V_y-W_y$.

## Uniform control of the entire thin intersection on the mixed correlation

The loss $R/l$ in (7) can be removed in the mixed calculation. We use a motion related to [the two motions in (DF)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#L1234), with a different rotation speed dictated by the angle of the two spheres. We can rotate by a fixed angle at no cost by choosing a rotation component first.

Fix a spatial axis $e$ and suppose $A$ is invariant under rotations around $e$. In (8) use the **two-dimensional** displacement law $w_l^\perp$ in the plane perpendicular to $e$, defined by the same independent coordinate differences as $w_l$, now in two orthogonal coordinates. Write $J_l^\perp$ for that integral with $d^2 y$. Both bounds in (8) hold unchanged up to numerical constants, since the lower Fourier bound is now $(1+L^2|p_\perp|^2)^{-2}$. No upper bound on the momentum along $e$ is needed in this comparison.

For $y\perp e$, $r=|y|$, $0<r\le\sqrt2 L$, we claim
$$
        \|P_*(y)Y\|^2
           \le C\min(1,d/r)\big(\|Y\|+r\|H Y\|\big)^2 .          \tag{10}
$$
Here $P_*(y)$ includes arbitrary joint measurements on the whole of $S_0\cap S_y$, with no angular partition. Use $n=y/r$ and the spatial isometries
$$
          g_t x=R_e(t/r)x+t e,\qquad 0\le t\le r/8 ,
$$
where $R_e$ rotates about $e$. Two images of the entire region are strictly spacelike separated if their parameters differ by at least $K d$ for a numerical $K$.

To verify this, compose with the inverse first motion, and let $q$ be the positive parameter difference. If two spatial points of the images have distance at most $4d$, one of them, denoted $x$, is within $6d$ in radial distance of radius $R$ about **all four** centres
$$
                  0,\quad r n,\quad q e,\quad q e+r n',
                   \qquad n'=R_e(q/r)n .
$$
Subtracting squared distances gives
$$
 \begin{split}
    |x\cdot e-q/2|&\le 12Rd/q,\\
    |x\cdot n-r/2|+|x\cdot n'-r/2|&\le 24Rd/r .
 \end{split}
$$
In the last bound $e\cdot n'=0$ is essential. Since $n'=\cos(q/r)n+\sin(q/r)(e\times n)$, the remaining coordinate satisfies
$$
    |x\cdot(e\times n)|\le 48Rd/q+\tan(q/(2r))|x\cdot n|.
$$
For example $K=10^4$, $q\le r/8$, $r\le\sqrt2 R/64$ imply each coordinate is less than $R/4$ in modulus, contradicting $|x|\ge R-6d$. The time coordinates have modulus less than $2d$. This proves the separation. In particular we have not treated the meeting region as a tube of uniform width $Rd/r$ in every normal direction.

Take the grid $t_j=j Kd$ in $[0,r/8]$ and write $P_j=U(g_{t_j})P_*(y)U(g_{t_j})^{-1}$. The $P_j$ are mutually orthogonal. The point of keeping one smoothed argument is that it is in the time generator domain. Since $Y$ is axially invariant, $U(g_t)Y=U_{te}Y$. Thus, with $N$ the grid size,
$$
 \begin{split}
 \sqrt N\|P_*(y)Y\|
   &=\left(\sum_j\|P_j U_{t_j e}Y\|^2\right)^{1/2}\\
   &\le \|Y\|+\int_0^{r/8}
       \left(\sum_{j:t_j\ge t}\|P_j\partial_t U_{te}Y\|^2\right)^{1/2}dt
    \le \|Y\|+(r/8)\|HY\|.
 \end{split}
$$
This proves (10). Since $x^3|\widehat k(x/32)|^2\le C x/(1+x^2)$, we have $l^2\|HY\|^2\le C M$. Integrate (10) with the two-dimensional density, using $\int w_l^\perp(y)\min(1,d/|y|)\,d^2y\le C d/l$. Cauchy–Schwarz now yields
$$
 \boxed{\displaystyle
   \int w_l^\perp(y)\, |(P_*(y)Y,U_y Z)|\,d^2y
                     \le C\sqrt{d/l}\sqrt{M q_d(v)} .}           \tag{11}
$$
This is the same order as (9), for the entire thin intersection at every scale.

The axial restriction in the proof does not restrict the input needed for (S₀). At any fixed $l$, it suffices to bound $B(l)$ by $C q_d(v)$ on axially invariant Hermitian observations with a constant independent of rotation type. Indeed the rotation projection $E_j$ on total integer type $j$ is a real character average and preserves both memberships. Let $E^e$ average rotations fixing $e$. For each rotation $g$ apply the bound to $E^e U(g) E_j v$, using the corresponding real averages of the kernel. On the irreducible rotation factor $E^e$ has rank one, so Haar integration gives $1/(2j+1)$ times the original quantity for **both** quadratic forms, by Schur orthogonality. The factor cancels before summing over $j$. This is a reduction for the desired bound on $B(l)$, not a claim that (10) holds on arbitrary rotation vectors.

For precision define the orthogonal projections $Q^{\rm thick}$ and $Q^{\rm thin}_y$ on the real energy spaces of the two families
$$
   \bigcup_{a>l/4}N_0(a),\qquad
   \bigcup_{a>2d}(N_0(l/4)'\cap N_y(a)),\qquad a<R .
$$
The first kills $Y$, the second kills $U_y Z$. They and $P_*(y)$ are mutually orthogonal by the proof of (5), using $2d\le l/4$. Write $L_y^*=1-Q^{\rm thick}-Q^{\rm thin}_y-P_*(y)$, where the star just labels the choice of the full meeting region. Then
$$
 \left| J_l^\perp-\int w_l^\perp(y)(L_y^*Y,L_y^*U_yZ)\,d^2y\right|
           \le C\sqrt{d/l}\sqrt{M q_d(v)} .                      \tag{12}
$$
At a scale with $B(l)=M\gg q_d(v)$ this error is a vanishing fraction of the actual lower bound in (8). The missing part now includes measurements in the displaced thin region which also use points of the original **thicker** region outside its thin part. A rotation through $q/r$ separates copies of the thin intersection in (10). It need not separate the intersection with this thicker region at the same parameter spacing. The full bound remains open.

## Directly at the displacement and heat times of (S₀)

The time average on the smooth copy in (8) can be eliminated. In this version the larger spatial region in (12) is unnecessary. Keep $k,Z,M$ from (8), assume axial invariance around $e$ as above, take **any** unit vector $n\perp e$, and fix $y=l n$. Put
$$
       G=\frac{e^{-lH}(1-e^{-lH})}
                   {\sqrt{lH}\,\widehat k(dH/32)}v ,
$$
assigning value zero at $H=0$. This is a bounded spectral multiplier. Then the signed quantity in (S₀) is **exactly**
$$
    B_n(l)=\sqrt{l/d}\,(G,U_y Z),\qquad
             \|G\|+l\|H G\|\le C\sqrt M .                        \tag{13}
$$
Indeed at $x=lE$ the squared multiplier times $1+x^2$ is bounded by $C x/(1+x^2)$ uniformly in $d\le l$, since $\widehat k(dE/32)^{-1}\le 1+x^2$. Use $q_l(v)\le C M$. The identity uses the cancellation of the two opposite factors of $\widehat k$ on the same spectral measure, before taking the real part.

Let $\Pi$ be the real energy projection of the **whole** meeting region $S_0\cap S_y$. The proof of (10) applies unchanged with $Y$ replaced by $G$ and $r=l$ throughout $0<l\le R$. In the geometric contradiction for $r\le R$ the respective bounds become $|x\cdot n|<0.51R$, $|x\cdot e|<0.07R$ and $|x\cdot(e\times n)|<0.04R$, still incompatible with $|x|\ge R-6d$ for $d\le R/128$. Hence
$$
               \|\Pi G\|\le C\sqrt{d/l}\sqrt M.                   \tag{14}
$$

Divide the rest of $S_y$ into three disjoint open parts
$$
 E_i(y)=S_y\ \cap\ \{\,\big||x|-R\big|>2d+|t|\,\}
 \ \cap\ \{\ |(x-y)_i|>R/3+|t|,\quad |(x-y)_j|<R/3-|t|\ (j<i)\}.
$$
At time zero the four parts cover the displaced thin region apart from their dividing surfaces. Each $E_i(y)$ includes the two signs and both sides of the first sphere. For each $i$ let $\Pi_i=P(E_i(y))$. All four ranges are mutually orthogonal by spacelike separation. We have
$$
              \|\Pi_i G\|\le C\sqrt{d/l}\sqrt M.                  \tag{15}
$$
For (15) simply use the translates by $t e_i$ with $0\le t\le l/16$ at spacing $32d$. At any of the undisplaced points the change in distance to $y$ is at least $|t|/5$ by the coordinate lower bound. This proves the spatial separation of the translated measurement regions as in (3). Apply the same derivative and Bessel argument as in (10), with no rotation needed.

Let $Q$ be the real energy projection of $\bigcup_{a>2d}N_y(a)$, $a<R$. It is orthogonal to all four projections by strict clearance. Also $Q U_y Z=0$ by the two memberships of $A$. Write
$$
            L=1-Q-\Pi-\sum_{i=1}^3\Pi_i .
$$
We have therefore proved for the original two-point quantity
$$
       \boxed{\displaystyle
       \left|B_n(l)-\sqrt{l/d}\,(LG,L U_y Z)\right|
                        \le C\sqrt{M q_d(v)} .}                  \tag{16}
$$
This includes arbitrary joint measurements within each of the four parts. All constants here are independent of $l/R$. One may take $d\le R/128$ since on the remaining range $B(l)\le C q_d(v)$ follows by scalar comparison.

For example if $M=B(l)\gg q_d(v)$, this scale satisfies $l\ge8d$ since $B(l)\le C q_d(v)$ for $d\le l<8d$. The pointwise lower bound from [the proof of (S₀)](../09-Boundary-inequalities/YM4_Spherical_Means.md#two-fixed-proportions-at-each-scale) gives $B_n(l)\ge (1-12/(5\mathrm e))M$ at every such direction. Thus the residual in (16) has to carry a positive fraction of the full signal. For the reduction to axial inputs one first selects an axial observation with large $B(l)/q_d(v)$ by the rotation argument above, then maximises $B$ over its own dyadic scales.

The gap in (16) is about the last scalar. Covering the base by the four open parts up to dividing surfaces does not give a real linear decomposition of a general two-sided kernel into those four energy spaces. In particular a product using two different parts need not be a sum of observations from those parts.

## Including a joint action across the boundary of the intersection

The contribution of the thin intersection can include a large part of its complement **in the same operation**. Keep (13) and put
$$
        b=e\times n,\qquad u=(e+b)/\sqrt2,\qquad w=(e-b)/\sqrt2.
$$
The three vectors $u,w,n$ are orthonormal. For $0<\kappa<1/4$ set
$$
  D^+= (S_0\cap S_y)\ \cup\
         \{(t,x)\in S_y: |(x-y)\cdot u|>\kappa R+|t|\}.
$$
For the real energy projection on this whole open set,
$$
           \|P(D^+)G\|\le C\kappa^{-1}\sqrt{d/l}\sqrt M .         \tag{17}
$$
In particular both opposite polar parts can be coupled to the whole meeting region. There is no cost for expressing the operation in terms of the factors.

For the proof use the same motion $g_q$ with $r=l$. Two points both from the first member of the union are handled by (10). If one point is from the second member, take it as the point being moved, inverting the relative motion if necessary. With $p=x-y$, the distance $\rho(q)=|g_q x-y|$ equals
$$
                  |p+ y-R_e(-q/l)y+q e|.
$$
We have $|\rho'(0)|=\sqrt2|p\cdot u|/|p|>\kappa$. For $|q|\le\kappa l/64$, the vector added to $p$ has length at most $2|q|$, first derivative of length at most two and second derivative of length at most $1/l$. Since $|p|>R-2d$ and $d\le R/128$, this gives $|\rho''(q)|\le 6/l$. Hence $|\rho(q)-\rho(0)|\ge\kappa|q|/2$ throughout that range. For $|q|\ge 10^4d/\kappa$ the moved point is separated from the entire second sphere region $S_y$, with time clearance. This treats the mixed pairs, including points from different components of the union. The grid now has spacing $10^4d/\kappa$ and maximum parameter $\kappa l/64$. The derivative and Bessel estimate gives (17) since $1/N\le C d/(\kappa^2 l)$.

In (16) the four projections can therefore be replaced by three. Take $P(D^+)$ first. In the remaining open part of the displaced shell impose
$$
       \big||x|-R\big|>2d+|t|,\qquad |p\cdot u|<\kappa R-|t| .
$$
Take one joint region there with $|p\cdot w|>R/3+|t|$ and the other with $|p\cdot w|<R/3-|t|$. In the latter $|p\cdot n|>R/2$ by the two coordinate bounds and $|p|>R-2d$. The three regions are mutually spacelike by the strict margins, and the last two obey (15) by translation along $w$ and $n$, respectively. Thus the error in (16) is bounded by $C\kappa^{-1}\sqrt{M q_d(v)}$ with this enlarged first measurement space. The sign of $b$ may be reversed throughout by reversing the direction of rotation.

In particular along any putative divergence $B(l)=M$ with $\eta=q_d(v)/M\to0$, taking $\kappa=\eta^{1/4}$ gives an error $O(\eta^{1/4}M)$. Since $B(l)\le C(l/d)q_d(v)$, also $d/R\le d/l\le C\eta$. The first measurement space then includes the full thin intersection and everything in $S_y$ outside a band of relative width tending to zero. This concerns a real projection on that space. An operation involving both the band and its complement can still contribute to the residual.

## A translation grid with unrestricted joint observations in the bulk

The following calculation uses no rotation reduction. It controls part of $B(l)$ itself, with the same estimate for its translates, for every admissible input. Keep $G,Z,M$ from (13) and write $Q$ for the real energy projection of $\bigcup_{2d<a<R}N_0(a)$ at centre zero. Both memberships give $QZ=0$. Fix **any** unit direction $a$ and any step $h>0$. On the real Hilbert space put
$$
   S=U_{ha},\qquad
   F=\bigcap_{j\ge1} S^{-j}\operatorname{ran}Q,\qquad
   W=P_F Z .
$$
This is an intersection of closed real spaces. At each shift one allows the whole joint bulk, and the representation in that bulk may be different at each shift. In particular a single observation using an arbitrary number of regions can be admitted.

The translates $S^k W$, $k\in\mathbb Z$, are mutually orthogonal. Indeed $S F=F\cap\operatorname{ran} Q$. Hence $S^kW\in F\cap\operatorname{ran}Q$ for $k\ge1$, so that
$$
                   (W,S^kW)=(Z,S^k W)=0 .                       \tag{18}
$$
In particular the symmetrised spectral measure of $W$ for $h\,a\cdot\mathbf P$ modulo $2\pi$ is constant with total mass $\|W\|^2$. By the cone condition
$$
              \|\mathbf1_{[0,\lambda]}(H)W\|^2
                     \le \min(1,h\lambda/\pi)\|W\|^2 .
$$
For $h\le l$, applying Bessel to $S^j W$ with $0\le j\le l/h$ and using the translation derivative of $U_{-y}G$ as in (10) gives, **uniformly in $y$**,
$$
 \left|\operatorname{Re}\big[K_l(v,U_yv)-K_{2l}(v,U_yv)\big]
              -\sqrt{l/d}\,(G,U_y(Z-W))\right|
             \le C\sqrt{h/d}\sqrt{M q_d(v)} .                    \tag{19}
$$
The argument uses $\|W\|\le\|Z\|$, without a bound on an observable giving $W$. The second vector left in (19) belongs to
$$
          F^\perp=\overline{\sum_{j\ge1}S^{-j}\ker Q}.
$$
There is no cost estimate for a decomposition in that sum.

Here is the extent of the joint bulk in this argument. For instance all cones compactly contained in
$$
    \{(t,x):\ \big||x+jha|-R\big|>2d+|t|\ \text{ for every } j\ge1\}
                                                                  \tag{20}
$$
can be used together in any finite join. For each fixed $j$ the cones lie strictly to one side or the other, and the join lies inside a single $N_{-jha}(a_j)$ with $a_j>2d$ by isotony and locality. The energy column of **any** finite half-energy Hermitian kernel of this join therefore lies in $F$. This includes dependencies between the displaced thin region and the territory far away from it. More generally only membership of the column at each shift is required.

For $16d\le h\le R$ the fraction of angular directions $\theta$ excluded from (20) anywhere along $|t|+|r-R|<d$, $x=r\theta$, is at most
$$
                    C(d/h)(1+\log(h/d)).                        \tag{21}
$$
Indeed exclusion requires $\big||R\theta+jha|-R\big|\le 3d$ for some $j\le 3R/h$. Squaring gives
$$
          |\theta\cdot a+jh/(2R)|\le 4d/(jh).
$$
With $\beta=d/h$, terms $jh\le\beta R$ exclude only $|\theta\cdot a|\le5\beta$. On the rest sum the lengths $8\beta/j$ from $\max(1,\beta R/h)$ to $3R/h$. Use uniformity of $\theta\cdot a$ on $[-1,1]$ to obtain (21). The logarithm is independent of $R/h$.

Thus at a maximum $M=B(l)$ with $\eta=q_d(v)/M\to0$, choose $h=d\eta^{-1/2}$. This satisfies $16d\le h\le l$ eventually. The error in (19) is $O(\eta^{1/4}M)$ and (21) is $O(\sqrt\eta(1+|\log\eta|))$. The estimate holds for every axis with the same input and with $y=0$ as well as $y=ln$. Small angular area alone gives no bound for the remaining term in (19).

## Controlling the sum and its individual columns at the same time

The earlier translates can be chosen in **any** order, without a line or a grid. A regularisation gives a bound for the coefficients lost in the closed sum after (19). In this argument take the one-sided average $p$ and $Z_p$ defined above and put
$$
       G_p=\frac{e^{-lH}(1-e^{-lH})}
                   {\sqrt{lH}\,\overline{\widehat p(dH/32)}}v
$$
with value zero on the vacuum. Then $\|Z_p\|^2\asymp q_d(v)$ and for every integer $k\ge0$,
$$
          \|(lH)^k G_p\|\le C_k\sqrt M,\qquad
          B_y(l)=\sqrt{l/d}\,(U_{-y}G_p,Z_p).
$$
Here $B_y(l)$ denotes the real heat difference at displacement $y$, including $B_0(l)=B(l)$. These claims follow by the same multiplier comparison as (13), using the complex conjugate to cancel the one-sided average.

Let $\mathcal V$ be the closed real space of $Z_p$ from all admissible kernels at $(R,d)$. For arbitrary $x_1,\ldots,x_N$ in a cube of side $l$ let $P_i$ project onto $U_{x_i}\mathcal V$. Take $\lambda>0$. There are columns $V_{ij}\in U_{x_j}\mathcal V$ for $j<i$, with $V_i=\sum_{j<i}V_{ij}$, such that
$$
  \|V_i\|\le\|Z_p\|,\qquad
       \sum_{j<i}\|V_{ij}\|^2\le\frac{\|Z_p\|^2}{4\lambda},         \tag{22}
$$
and
$$
 \frac1N\sum_{i=1}^N
 \left|B_y(l)-\sqrt{l/d}\,(U_{x_i-y}G_p,V_i)\right|^2
        \le C\,\frac{(1+\lambda)l}{N d}\,M q_d(v).                \tag{23}
$$
The columns in (22) do not depend on $y$. One can also put the supremum over $|y|\le l$ inside the sum at the cost of a numerical constant. The only earlier columns needed are real limits of the original two-sided class, with the **same** radius and thickness at their respective centres.

To prove this set $L_i=(1+\lambda^{-1}\sum_{j\le i}P_j)^{-1}$ with $L_0=1$. Put $Z_i=U_{x_i}Z_p$ and take
$$
             V_{ij}=\lambda^{-1}P_j L_{i-1} Z_i,\qquad
             V_i=(1-L_{i-1})Z_i .
$$
Indeed the squared norms sum to $\lambda^{-1}(Z_i,L_{i-1}(1-L_{i-1})Z_i)$. The scalar bound $t(1-t)\le1/4$ on $[0,1]$ proves (22). The resolvent formula gives
$$
  L_{i-1}-L_i
     =L_{i-1}P_i(\lambda+P_i L_{i-1}P_i)^{-1}P_i L_{i-1}
     \ \ge\ (1+\lambda)^{-1} L_{i-1}P_i L_{i-1}.                  \tag{24}
$$
For every fixed column $X$ this yields $\sum_i\|P_i L_{i-1}X\|^2\le(1+\lambda)\|X\|^2$. For the variable arguments apply the rescaled Sobolev bound on a cube of side $3l$ containing all $x_i-y$, $|y|\le l$, to the functions $x\mapsto P_i L_{i-1}U_xG_p$. The sum of their squared suprema is bounded by
$$
  C l^{-3}\sum_{|\alpha|\le2} l^{2|\alpha|}
      \int\sum_i\|P_i L_{i-1}U_x(i\mathbf P)^\alpha G_p\|^2\,d^3x
            \le C'(1+\lambda) M
$$
by (24) and the forward spectrum. Here $i\mathbf P$ inside the derivative denotes the skew generator. The error in (23) equals $\sqrt{l/d}\,(P_i L_{i-1} U_{x_i-y}G_p,Z_i)$, proving the assertion. At fixed finite $N$ all the columns can be approximated by actual admissible columns with arbitrarily small errors in (22)–(23) by real linearity. No convergence rate or bound in kernel norm is used.

For example take $M=B(l)$, $\eta=q_d(v)/M\to0$, $N=\lceil (l/d)\eta^{1/3}\rceil$ and $\lambda=\eta^{-1/3}$. This gives simultaneous root mean square error $O(\eta^{1/6}M)$ on the entire displacement ball, with total squared initial norm of the summands at most $C\eta^{1/3}q_d(v)$ for **each** $i$. The sum still has norm at most $\|Z_p\|$.

One can choose such centres on a cubic mesh of separation at least $c l N^{-1/3}$. Alternatively take one uniformly distributed point per cell of an $m^3$ division of a cube of side $l$, using $N=m^3$ rounded up on this scale. Then for every prescribed spatial point the expected number of spheres reaching within $4d$ of it is at most $C N d/l=O(\eta^{1/3})$. Indeed the portion of the layer of thickness $8d$ in the cube has volume at most $C d l^2$ by integration over the six parts on which one radial coordinate has derivative of fixed sign and absolute value at least $1/\sqrt3$. The same estimate holds with independent points in the middle halves of the cells by the density bound, retaining the separation. Equation (23) is deterministic for every placement. This probability bound concerns a prescribed point. It cannot be used to discard all products involving any of the displaced spheres.

## The mixed pairing on the conditioned Wilson histories

Here the column is unrestricted. The calculation obtains a bound for parts of its actual temporal increment even when the data required for those parts extend outside the layer. Use the [selected probability realisation](YM4_Euclidean_Planes.md#selection-and-the-probability-space) and fix the increment time window $[0,b]$. On the orthogonal complement of zero energy there is an isometry
$$
      \mathcal J(H^{1/2}f)
           =(2b)^{-1/2}\big(Z_{b/n}(jf)\big)_{\mathcal U}
$$
into the increment Hilbert limit of [the grid construction](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted). Here $j$ is the selected row embedding and the $Z_{b/n}$ on the right is the vector of successive temporal differences. The cutoff, period and selector limits come first at fixed $n$. The norm identity follows from $(n/b)(f,(1-T_{b/n})f)\to\|H^{1/2}f\|^2$, then completion. In particular all the translated arguments below use the same isometry.

Use one compact box covering all spheres being moved and one physical grid with cell diameters at most $d$. Let $E_J$ be the orthogonal projections for the nonempty minimal sets $J$ of required cells in [the commuting system (11)](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted). The coefficients allowed in this system can use the whole configuration. The use of commuting projections is on histories only. At fixed geometry the conditional independence is that of the original plaquette law with walls and time ends retained. The zero-cell part of an increment vanishes by the [conditional matrix estimate (1a)](YM4_Grid_Energy.md#the-matrix-and-weighted-products). No inclusion of a physical column in the space of observations of the box is needed.

Take the $N$ displacements $x$ in a cubic mesh of step comparable to $d$ and at most $d$ in a cube of side $l$. For a cell $C$ write $C\sim x$ if it meets the region $\big||z-x|-R\big|\le 2d$. For $|y|\le l$ put
$$
  b_J(x,y)=\sqrt{l/d}\,
        (E_J\mathcal J U_{x-y}G_p,E_J\mathcal J U_x Z_p).
$$
Then
$$
   \boxed{\displaystyle
    \sum_{J\ne\varnothing}\max_{C\in J}
      \frac1N\sum_{x:\, C\sim x}\ \sup_{|y|\le l}|b_J(x,y)|
              \le C_0\sqrt{M q_d(v)}.}                           \tag{25}
$$
Each maximum is taken after seeing all the mixed correlations. In particular if at a displacement $x$ at least a fraction $\theta>0$ of the cells of $J$ meet the region, the sum of the absolute contributions of all such pairs $(J,x)$, averaged over $x$, is at most $C_0\theta^{-1/2}\sqrt{M q_d(v)}$.

Indeed for each cell the fraction of permitted $x$ is at most $C d/l$ by the same volume estimate as after (24), enlarging the thickness by a constant times $d$ for the mesh. For any selection of one cell per $J$ the squared smooth factors thus sum, after averaging on the indicated pairs, to at most
$$
     C(d/l)\sum_J \sup_{z\in\text{enlarged cube}}
                     \|E_J\mathcal J U_z G_p\|^2\le C'(d/l) M .
$$
The last step is the Sobolev argument of (24) with orthogonality of the $E_J$ and the isometry in place of the resolvent estimate. The other factors cost at most $\|Z_p\|^2$ in averaged square by the same orthogonality. Cauchy–Schwarz proves (25). For the fractional assertion count the allowed $x$ at each $J$ by averaging over $C\in J$ and dividing by $\theta$ before taking the square root.

For fixed $y$ the sum over **all** $J$ at any $x$, plus the term on the orthogonal complement of their ranges, gives precisely $B_y(l)$. Thus (25) bounds a part of the original signed scalar on the true interacting histories. It also covers all components with at most $m$ required cells of which at least one meets the layer, at a cost $C_0\sqrt m$. It leaves the components with few or no required cells there and the orthogonal complement of the box. No commutation of projections on the reconstructed local spaces has been inferred from the conditional independence of histories.

## Keeping the exterior as one more cell

There is a version of (25) with an exact sum on **all** the links, with no unrepresented orthogonal complement. This needs a change of the probability representation. The [symmetric transition (13)](../10-Time-faces/YM4_Remote_Face.md#choice-of-a-transition) has intermediate multipliers depending on a whole row. Its agreement on compact readings would not by itself prove spatial conditional independence with the entire exterior retained.

Use the original periodic Wilson measure with the two positive selecting factors, averaged over bounded displacements as in [the selected law](YM4_Euclidean_Planes.md#selection-and-the-probability-space). Denote it by $\nu$. Take the period $S$ large, the compatible increment interval $[0,b]$, and **one common remote face** at $D=S/2+2b$. Here times denote the corresponding mesh positions. For a bounded reading $F$ of the fixed compact upper window, translated by $t$, put
$$
    V_t(F)=\mathbb E_\nu[\tau_t F\mid X_t,X_D],\qquad
    \mathcal F_t=\sigma(\text{the arc from }D\text{ to }t
                                      \text{ including its end rows}).
$$
Use $0\le t\le b$ with a small extra interval allowed at each end. For any two such times $t\le u$ the **finite-cutoff** identity is
$$
            \mathbb E_\nu[V_u(F)\mid\mathcal F_t]
                                = V_t(\tau_{u-t}F).               \tag{26}
$$
In fact the selectors are in the two respective open arcs for all sufficiently distant placements at fixed geometry. The nearest-row plaquette factors give $V_t(F)=\mathbb E_\nu[\tau_t F\mid\mathcal F_t]$. Now use the nested histories. In temporal gauge the same identity follows by invariant integration at the endpoints.

The [remote-face calculation (8)](../10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions) applies because $D-t\ge S/2$. Thus at each fixed time these predictors agree in limiting second norm with the predictors using the near row alone and also with those using their own opposite face. This includes fixed bounded changes of the remote face within the spare margin. Bounded simultaneous translations of the selectors cost a vanishing error in the selector averages at fixed selector bounds. Consequently $V_t$ is a translate of $V_0$ in the ordered probability space, and at a single time its Gram matrix is the selected reflected Gram matrix. Using (26) before taking any limits gives, on the physical space,
$$
        (V_t(f),V_u(g))_{L^2(\nu)}=\langle f,T_{u-t}g\rangle
                         \quad (t\le u).                          \tag{27}
$$
To pass to physical columns first use the [bounded restarts](../10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions) at fixed depth on sufficiently positive translates. Their Gram errors tend to zero after the ordered limits by the reflected estimates. Take their closure by density and contraction, first with the finite set of times fixed. No supremum of a divided microscopic word is used.

Here are details ensuring that the increments of (27) have uniformly integrable squared norms, which is needed when the vector dimension increases. Include the Gram space of bounded compact upper readings temporarily. Positive mesh shifts of such readings act on that space by commuting symmetric contractions, by reflection and (26), and are positive by taking half shifts. On the subdivisions $h=b/L^m$ they are the positive roots of the shift by $b$. Thus off the kernel of that shift they are $e^{-h H_*}$ for a positive generator $H_*$. The physical subspace intertwines these shifts and has no component in the kernel. For a bounded reading $F$ first average its positive shifts over a fixed interval $[a,c]$, $0<a<c$, with $V_t$ applied to the resulting vector $f$. These averages can be taken by mesh Riemann sums, since the shifted vectors are continuous at positive times by the root formula. Then
$$
    |V_t(f)|\le\|F\|_\infty,\qquad
    \left|\mathbb E_\nu[V_{t+h}(f)-V_t(f)\mid\mathcal F_t]\right|
                     \le 2h\|F\|_\infty/(c-a)
$$
in the ordered limit, by cancelling the common interval in (26). The martingale differences after subtracting this drift have all partial sums bounded by a fixed constant. Their sum of squares has bounded second moment. Indeed the conditional expectation of the sum of all later squares is bounded by the squared bound for the remaining partial sum, by orthogonality. Expand the square of the sum, using this estimate on the cross terms and the bounded individual differences on the diagonal. The drift squares are harmless. These arguments use only finitely many conditional identities at each fixed mesh.

Such averages approximate every physical half-energy column in form norm. First choose the averaging interval close to zero on the physical column. At this fixed interval approximate the column in ordinary norm by bounded readings, using boundedness of $H_*^{1/2}e^{-aH_*}$. The second norm squared of the error in the full increment vector is bounded by $2b$ times the squared form error by (27) and the same formula on the enlarged space. This proves uniform integrability.

The [wall matrix estimate (1a)](YM4_Grid_Energy.md#the-matrix-and-weighted-products) therefore applies in this representation. Specifically, covariance (27) gives the increment matrix operator bound $4h\|H^{1/2}f\|^2$, the spatial continuity in form norm and the bound on wrapped time indices in (3) of that proof. Together with uniform integrability these are its only inputs on the increment. The compact wall readings use the original selected probability, so the comparison-cube estimate, sampling and last noise bound apply unchanged. In particular the compact walls and the two **compact portions** of the time ends have zero contribution in the empty component.

Now include the rest of the entire periodic configuration as one additional cell, with the selectors and $X_D$ in it. Given the indicated walls, at the cutoff every plaquette uses free links from only one cell and every selector belongs to the exterior. This gives conditional independence of all cells including the exterior. The bounded conditional projections and [the proof of (11)](YM4_Grid_Energy.md#leaving-the-undifferentiated-variables-unrestricted) apply to this finite set of cells. Its full set includes the actual increment vectors by radial clipping and uniform integrability. Thus the isometry in (25) may use the differences of (27), and the sum over nonempty $J$, now possibly containing the exterior index, equals $B_y(l)$ exactly. The exterior index is declared never to meet the moving layer. The estimate for the other indices is unchanged. This accounts for the exterior in the decomposition, without claiming that its contribution vanishes.

## Contacts of the coefficients as well as of the increments

There is an estimate of the signed scalar for the time-even input using [both orders in the endpoint argument](../10-Time-faces/YM4_Endpoint_Cancellation.md#both-sides-in-the-same-prediction). In contrast to (25) the entire operation may contribute through cells **none** of which meet the moving sphere. Use $G,Z$ of (13), the periodic $\mathcal J$ of (27), and the displacement grid of (25). Suppose that $v$ is real under time reflection. The real even time average defining $Z$ preserves this property. It has bounded variation and finite half-energy on the vacuum.

For a group $i$ allow arbitrary joint readings of the [sharp physical multipliers](../02-Reconstruction/YM4_Sharp_Multiplication.md) assigned in at most $m$ double cones of radius $C_0d$ based at time zero at arbitrary spatial positions. The number of multipliers within a cone is unrestricted. At $h=b/n$ a vector of readings uses the two successive rows $kh,(k+1)h$ in coordinate $k$, allowing a different joint function in each coordinate. Work in the increment Hilbert limit and let $\mathcal W_i$ be the closed real span of the vectors of uniformly bounded pointwise Euclidean norm. One can also include intermediate rows as in [the time partition (7)](../10-Time-faces/YM4_Endpoint_Cancellation.md#intermediate-observation-times).

Write $P_\varnothing$ for the empty-cell projection in (11) of the grid calculation. Allow any positive real contractions $D_i$ with
$$
   \operatorname{ran}D_i\subset
             \overline{(1-P_\varnothing)\mathcal W_i},\qquad
                  \sum_i D_i\le1 .
$$
In particular use all the orthogonal projections onto the indicated closed spaces when different groups are in disjoint sets of grid cells. This follows from the commuting projections with the walls retained. Those grid cells may be taken as fine as needed for fixed positive spatial clearances between groups. There is no need to split a joint measurement within a group.

Put $L=(1-\sum_i D_i)^{1/2}$. Then
$$
 \boxed{\displaystyle
 \frac1N\sum_x\sup_{|y|\le l}
 \left|B_y(l)-\sqrt{l/d}\,(L\mathcal J U_{x-y}G,L\mathcal J U_xZ)\right|
                         \le C_{C_0}\sqrt{m M q_d(v)} .}           \tag{28}
$$
In fact the same bound holds for the sum of the absolute contributions of the $D_i$. There is no loss in the number of groups, their internal coefficients or the number of time increments.

To prove this, $D_i\mathcal J U_x Z=0$ if all its cone centres $p$ satisfy $\big||p-x|-R\big|>(C_0+3)d$. Each sharp multiplier is then strictly inside the smaller ball or in the exterior of the larger ball, with clearance for the time average and a fixed additional positive interval. This is spherical clearance using physical locality, with no coordinate cube replacing the ball. Apply the endpoint estimate to the **joint** table in each increment. The first terms in (1) there sum to $O(\sqrt h)$ by Cauchy–Schwarz, and the exponentially decreasing terms tend to zero after summing. Here all geometric and operator constants are fixed while $h\downarrow0$ after the Wilson limits. The empty-cell part pairs to zero by (1a) as above. This proves the claimed exact zero on the full closed range.

For each $i$ the remaining fraction of $x$ is at most $C_{C_0}\min(1,md/l)$ by the spherical volume calculation. Use $D_i^{1/2}$ on each side. The averaged square sum on the $Z$ side costs $\|Z\|^2$. On the other side the sum of the squared suprema over the enlarged cube costs $C M$ by the Sobolev argument of (24) and $\sum_iD_i\le1$. Count the permitted $x$ before taking the square root. This proves (28). For a sequence at the largest scale, even groups with $m=o(M/q_d(v))$ have vanishing relative contribution in this estimate.

For the time-odd part one has a different, ordinary-row statement. Write $v=i f$, $f$ real, $\delta=K_0(v,v)-K_d(v,v)$. On the common row probability space let $D_i$ be positive contractions summing to at most one, with ranges in the real second-norm spaces of functions of the same groups at a single time. Orthogonality between disjoint groups is **not** assumed for row values. Then for $d\le l\le R$,
$$
       \left(\sum_i\|D_i^{1/2}jf\|^2\right)^{1/2}
         \le C_{C_0}\big(\sqrt{md/l}\|f\|+\sqrt{l/d}\sqrt\delta\big).
                                                                    \tag{29}
$$
For every $x$ off the indicated contacts, the column $jU_x f$ pairs to zero with all real functions of group $i$. Indeed the imaginary pairing of $U_x v$ with a bounded real multiplier is zero by commutation on both sides. Use the physical multiplication identity and then second-norm closure. For the translation term the cone gives $\|(1-U_x)f\|^2\le C(l/d)\delta$ over a cube of side $l$ at zero, by $|1-e^{ip\cdot x}|^2\le C\min(1,l^2E^2)$. On the off-contact pairs use this difference after applying $D_i^{1/2}$ and sum first in $i$. On the contact pairs use the fixed vector $jf$ and count first in $x$. This proves (29).

Equations (28) and (29) apply to the corresponding real and imaginary parts of a general Hermitian kernel by the [time reflection decomposition](YM4_Parity_Pairing.md). They do not make the real energy of a general admissible kernel an orthogonal sum of measurements using bounded numbers of sites.

## Counting changes of side, with no bound on the number of cells

Use the complete periodic decomposition after (27). For each nonempty $J$ mark each of its ordinary cells either inside or outside. The marking can be different for every $J$. Write $p_C$ for a point of cell $C$, and put
$$
 \begin{split}
    n_J(x)={}&\#\{C\text{ marked inside}: |p_C-x|>R+3d\}\\
             &+\#\{C\text{ marked outside}: |p_C-x|<R-3d\}.
 \end{split}
$$
Ignore the extra exterior index in both counts. Say that $J$ touches at $x$ if $\big||p_C-x|-R\big|\le3d$ for at least one ordinary cell. This includes the contacts of (25). For every integer $k\ge0$,
$$
 \boxed{\displaystyle
 \sum_J\ \max_{\rm markings}\frac1N
   \sum_{\substack{x:\ J\ {\rm touches\ at}\ x\\ n_J(x)\le k}}
                     \ \sup_{|y|\le l}|b_J(x,y)|
       \le C\sqrt{(k+1)M q_d(v)} .}                             \tag{30}
$$
The maxima are after all the correlations have been evaluated. In particular one may couple any number of interior and exterior cells, including many on the sphere, if the side assignments can be kept consistent outside the indicated width. Marking everything inside covers contributions with at most $k$ cells beyond the outer sphere. The converse choice covers those with at most $k$ in the inner ball.

Here is the count behind (30). Subdivide the cube of centres into a bounded number of boxes of side at most $l/100$, with $l\le R$. In one box consider only those sites $p_C$ that can touch there. Split these into six groups by a largest signed coordinate of $p_C$ minus the box centre, breaking ties in a fixed order. For $d\le R/64$, the distance to each site has derivative of fixed sign and magnitude at least $1/4$ in the chosen coordinate throughout the box. The sign is common in one group. Larger $d$ is immediate by increasing the constant.

Restrict a group to its inside markings and run along a grid line in that coordinate, in the direction of increasing distance. If there is a touching inside site and at most $k$ errors, at least one of the largest $k+1$ distances in this group lies in $[R-3d,R+3d]$. Indeed at most $k$ can exceed the upper endpoint. Each order statistic increases at speed at least $1/4$ in the difference-quotient sense, since that inequality holds simultaneously for every site. Hence each uses length at most $24d$ and a bounded number of grid points. For the outside markings use the smallest $k+1$ distances instead. Empty ranks may be omitted. Summing the lines, directions and boxes bounds the fraction by $C(k+1)d/l$, independently of the collection and the marking. This proof also applies to arbitrarily many coincident site positions.

Now use exactly the two square sums of (25). For the smooth argument the last fraction multiplies the sum of the squared spatial suprema, at most $CM$. On the other argument restore all terms, at cost at most $Cq_d(v)$. The prefactor $\sqrt{l/d}$ proves (30).

For example, fix a common $y$, write $w_J(x)=|b_J(x,y)|/N$ on touching pairs and zero elsewhere, $w_J=\sum_x w_J(x)$ and $w=\sum_J w_J$. For $w_J>0$ use the probability $w_J(x)/w_J$ and let $p_{J,C}^-,p_{J,C}^+$ be its probabilities of lying strictly inside and strictly outside the width $3d$, respectively, for site $C$. Then
$$
       \sum_J w_J\sum_{C\in J}\min(p_{J,C}^-,p_{J,C}^+)
            \ \ge\ k\big(w-C\sqrt{(k+1)M q_d(v)}\big).          \tag{31}
$$
Choose independently the more frequent side of each cell. The left side is the weighted sum of the numbers of errors, and by (30) the weight on at most $k$ errors has the stated upper bound. If touching pairs carry weight at least $c M$ and $M/q_d(v)$ is large, the mean number of errors therefore has to be at least $c' M/q_d(v)$. This is a restriction on the actual correlations even when every individual $J$ has unbounded cardinality.

For (28) take any number of sharp sites per group and use the corresponding width $(C_0+3)d$ about each site. Retain, for each group, all centres making at most $k$ errors for its best fixed marking. On the omitted-contact pairs the endpoint cancellation already gives zero. On the others the preceding count and the positive contraction argument in (28) give $C_{C_0}\sqrt{(k+1)M q_d(v)}$ on the retained absolute contributions, with no restriction on the total number of sites or on their joint use. For the full periodic decomposition (30) alone does not delete the components without contact.
