# A lower bound at shorter Euclidean times with constant one

Use [the selected Wilson kernels](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data) and the [direct sums for arrays](../09-Boundary-inequalities/YM4_Rescaled_Arrays.md). Let $v_n$ be centred admissible Hermitian columns of width $d_n$ about the prescribed sphere, with
$$
    \sup_n D(v_n)<\infty,\qquad
    D(v)=\sup_{l>0}\|\mathbf1_{[l,2l)}(H)v\|.
$$
Take lengths $s_n,h_n$ with
$$
       h_n/s_n\to0,\qquad d_n/h_n\to0,\qquad s_n^2/(Rh_n)\to0.     \tag{1}
$$
Write $\mathsf M^2=H^2-|\mathbf P|^2$. Use the same ultralimit throughout. We compare the full spectral measure at $h_n$ to the part measured by arrays at $s_n$. In particular for any finite number of [the arrays of arbitrary Hermitian kernels](../09-Boundary-inequalities/YM4_Rescaled_Arrays.md#the-array-estimate), this part can include all their band projections simultaneously.

Let $V_0$ be the direct-sum isometry at $s_n$ as constructed below, with chart energy $H_*$, first momentum $P_*$ and invariant mass $\mathsf M_*$. Let $v_0$ denote the projection of the original sequence by $V_0^*$ on compact positive $H_*$ bands. For $f$ continuous nonnegative with compact support in $(0,\infty)$ and $0\le g\le1$ continuous on the compactified positive half line including zero,
$$
 \begin{split}
  \lim_{\mathcal U}\langle v_n,f(h_nH)g(s_n\mathsf M)v_n\rangle
   &\ \ge\
   \sum_{\eta=\pm1}\int_{\{Q_\eta>0\}} f(Q_\eta)g(\mathsf M_*)\,d\mu_{v_0},\\
                    Q_\eta&=(H_*-\eta P_*)/2 .                    \tag{2}
 \end{split}
$$
Here $\mu_{v_0}$ uses the joint chart translation spectrum. The two terms arise from orthogonal isometries even though they count the same massive part twice in logarithmic energy. The same result holds for $f(u)=u e^{-u}$.

The measure of $(H_*,P_*,\mathsf M_*)$ on $v_0$ is invariant under first-axis boosts. Consequently the right side of (2) is
$$
 \left(\int_0^\infty f(u)\frac{du}{u}\right)
       \left(c_0g(0)+2\int g(M)\,d\rho(m,M)\right).                \tag{3}
$$
On $H_*^2-P_*^2=m^2>0$ the joint measure in $m$, physical chart mass $M$ and rapidity is $d\rho(m,M)\,d\theta$. On the two null rays the measure is a constant on each times $dH_*/H_*$, and the sum of the constants is $c_0$. In particular for $f(u)=u e^{-u}$ and $g=1$ this lower bound dominates the entire projected signal at $s_n$, strictly if $\rho\ne0$. The projection used at $s_n$ need not contain every vector on that band.

## Geometry and the three isometries

Omit $n$ in $s,h,d$ and put $\lambda=s/h$, $t_n=\log\lambda$, $N=R/s$. Choose the grid side $L=L_n$ of [the array construction](../09-Boundary-inequalities/YM4_Rescaled_Arrays.md#filling-the-gaps-between-the-groups) so slowly increasing that
$$
                         L^2\lambda/N\longrightarrow0 .
$$
Discard its strips of width $\sqrt L$ in scaled units as there. Each group has a centre $p_j=R n_j$ and a transverse set of diameter $O(L)$ in scaled units. The groups have mutual distances diverging in those units. Use the closed Hilbert space of the direct sums of smoothed chart arrays $y=(y_{n,j})$, with $\sum_j\|y_{n,j}\|^2$ bounded. The bounded time and normal positions, the transverse sets with any fixed enlargement, and arbitrary fixed compact smooth joint averages of translations and first-axis boosts are as in that construction. In particular the smooth arrays have bounded sums of squared scaled derivatives to every fixed order. Common translations in the chosen transverse chart axes are included. The resulting four generators commute spectrally and satisfy the cone inequality by their joint spectral measures. Write $B_*(t)$ for the common first-axis boost and use $B_*(t)(H_*\pm P_*)B_*(-t)=e^{\pm t}(H_*\pm P_*)$.

For the unboosted array we have $V_0$ intertwining $H_*$ with $sH$ on $H_*>0$ by (3) of the array proof. For $\eta=\pm1$ define
$$
 V_\eta Q_\eta^{1/2}y
   =\left((hH)^{1/2}\sum_j B_j(\eta t_n)y_{n,j}\right)_{\mathcal U}.        \tag{4}
$$
This gives an isometry on $Q_\eta>0$ intertwining that generator with $hH$. Crucially the boosts act on the **measuring arrays** in the original Gram space. They do not change the assignment of $v_n$.

To check separation, let $q=p_i-p_j+s(u_i-u_j)$ be a difference of transverse locations in the two charts, $u_k\perp n_k$ and $|u_k|\le CL$. We have
$$
 |n_i-n_j|\le (|q|+CsL)/R,\qquad
      |q\cdot n_i|+|q\cdot n_j|\le C(|q|^2+s^2 L^2)/R .
$$
The second estimate follows by taking dot products and using the tangency of both offsets. If the boosted normal and temporal coordinates are $l_i,l_j$ and $\tau_i,\tau_j$, their moduli are $O(s\lambda)$. The squared spatial distance minus squared time difference, even allowing an extra bounded multiple of $h$ in the time difference, is
$$
    |q|^2+(l_i-l_j)^2-(\tau_i-\tau_j)^2+
                         o(|q|^2)+O(s^2).
$$
Indeed the cross terms with $q$ use $L^2\lambda/N\to0$, and the extra angular term is $l_i l_j|n_i-n_j|^2$. The two-dimensional difference is bounded below by $-Cs^2$ for boosts of the same sign by invariance. The retained transverse locations of different groups have $|q|/s\to\infty$ uniformly. Passing to the transverse planes from the grid changes the normal positions by at most $CsL^2/N$ and fixed enlargements are harmless. Hence distinct groups are separated also after the boosts.

Before summing the groups, the pullback of $hH$ in a boosted summand is exactly
$$
       Q_{\eta,n,j}+\lambda^{-2}Q_{-\eta,n,j},\qquad
       Q_{\eta,n,j}=\tfrac{s}2(H-\eta n_j\cdot\mathbf P).
$$
It converges in the direct-sum spectral calculus on the smoothed arrays to $Q_\eta$. For real energy pairings the separated groups have zero cross terms by time differentiation, including at all fixed relative shifts in units $h$. The upper tails of the sums in (4) are bounded by applying this calculation to the differentiated columns. The lower tail below $l$ has squared norm at most $Cl\sum_j\|y_{n,j}\|^2$ in the limit, by an additional real time smoothing of width $O(h/l)$ with multiplier bounded below on that interval. For fixed $l>0$ it preserves separation eventually. Thus real pairings give the complex ones on positive bands by a real time convolution with multiplier $i$ on the band and $-i$ on its negative, then removal of the two tails. Equivalently these are the estimates of (3)–(4) of the array proof with $hH$ on output. They prove (4), time intertwining and the isometry on the closure. The range of $Q_\eta^{1/2}$ on smooth arrays spans densely on $Q_\eta>0$ by translation smoothing.

For orthogonality of the two images take initially the right wedge $x_1>|\tau|+c$ for the positive boost and the left wedge $x_1<-|\tau|-c$ for the negative boost in chart units, with any fixed $c>0$. The leading light coordinates have opposite spatial signs, with $l_i-\tau_i=O(s/\lambda)$ for the first and $l_j+\tau_j=O(s/\lambda)$ for the second. Hence
$$
                (l_i-l_j)^2-(\tau_i-\tau_j)^2
                             \ge c' s^2\lambda^2
$$
eventually. This applies even within a single group and with arbitrary fixed relative time shifts in units $h$. The real energy argument and the tail removal give zero complex pairing. Each of the two choices of wedge generates a complex dense span in the corresponding source space. For any smooth array an open set of common time and normal translations puts it there. Orthogonality to its $Q_\eta^{1/2}$ times these translates implies orthogonality at every translation by continuation along two independent future timelike directions, using the forward cone. This proves orthogonality on the entire two domains.

The three isometries also intertwine $g(\mathsf M_*)$ with $g(s\mathsf M)$. Indeed the square of the mass is a translation polynomial on a smoothed array, and $s^2\mathsf M^2$ commutes with every physical boost. Apply the formulas for each isometry to $y$ and $\mathsf M_*^2 y$, using the corresponding polynomial before passage to the limit. Multiplication by $(1+s^2\mathsf M^2)^{-1}$ then gives intertwining of the resolvent on the range of $(1+\mathsf M_*^2)Q_\eta^{1/2}$, or with $H_*$ in place of $Q_\eta$. This range is dense on the indicated subspace. To see this first restrict the desired vectors to compact energy and to $Q_\eta$ bounded below, then invert the multiplier there. For graph approximation of the inverse images use an additional compact smooth time average of the generating arrays, whose transform times the polynomial growth bound is bounded, then remove that average. Continuous functional calculus proves the assertion about $g$.

## Crossing on the growing groups

Here the transverse extent may grow and each group column can be a joint Hermitian kernel. We check the bounds needed from [the transfer calculation](../09-Boundary-inequalities/YM4_Boost_Transfer.md) with this geometry. For a smooth group array assigned strictly within the right wedge, let
$$
     F_{\eta,n}(z)=\left\langle v_n,\sum_j B_j(z)iQ_{\eta,n,j}y_{n,j}\right\rangle .
$$
In this paragraph use $A=sH$. We claim for the vector in the second slot that on the whole closed strip its $A^{-1/2}$ norm is bounded by $C e^{-\eta t/2}$ and its $A^{1/2}$ norm by $C e^{|t|/2}$, with $t=\operatorname{Re}z$.

On either edge, when $e^{|t|}\le c_1N$ for a sufficiently small fixed $c_1$, colour the centres so that those of each colour are separated by at least $C'Ls$ with $C'$ sufficiently large. A bounded number of colours suffices since there is at most one centre per grid cube. The displayed distance calculation now gives separation within a colour. In fact $|q|$ is bounded below by a large multiple of $Ls$, so the errors are at most $C c_1|q|^2+Cs^2$. Use (5) of the finite boost argument for the inverse bound and real energy orthogonality for the positive one.

At larger rapidities replace the cap bound in that proof by a bound with factor $\min(1,L^2\theta^2)$ for a cap of angle $\theta$, in place of $\theta^2$. For each original column the real spatial energy correlation is supported in a box of volume $O(L^2)$ in scaled units. This follows by separation of a translate whose displacement is larger than a fixed constant in the normal variable or larger than $C L$ in the transverse variables. Fourier inversion and radial integration with the additional squared time derivative as in (6) of that proof give the factor $L^2\theta^2$. Use total energy for the other bound. The same applies to the time derivative.

In the notation $\kappa=e^{-|t|}$, $a\le r\le 2a$ of the transfer calculation, overlap costs at most $C(1+N^2a/L^2)$, since a cap of spatial diameter $C R\sqrt a$ meets at most this many occupied cubes. This count follows by thickening the cap by a cube diameter within a neighbourhood of thickness $O(Ls)$ of the sphere. The range $r\le\kappa^2$ has bounded overlap. For the remaining dyadic ranges the two inverse bounds after extraction of their exponentials, and the positive bound after extraction of its exponential, are bounded in norm by the sum of terms of the two types
$$
  C(1+N\sqrt a/L)\min(1,L\kappa/\sqrt a)
                  \sqrt a,\qquad
  C(1+N\sqrt a/L)\min(1,L\kappa/\sqrt a)
                  \kappa/\sqrt a .
$$
Indeed the pulled-back inverse weights are $r L_+^{\rm in}$ and $(2-r)L_-^{\rm in}$ for positive $t$, with $L_-^{\rm in}\le 2(\kappa^2/a)L_+^{\rm in}$, interchanging the signs for negative $t$. The positive weight uses $\kappa A^{\rm out}\le2(\kappa^2/a)A^{\rm in}$. The common factor in both bounds is uniformly bounded because $N\kappa\le c_1^{-1}$. Both geometric series converge uniformly. Strip continuation gives the claimed vector estimates.

Consequently throughout the strip
$$
               |F_{\eta,n}(t+i\theta)|
                       \le C \exp((|t|-\eta t)/4) .              \tag{6}
$$
To see this, on $l\le A<2l$ use $D(v_n)$ times the smaller of $C\sqrt l e^{-\eta t/2}$ and $C l^{-1/2} e^{|t|/2}$, then sum dyadically. In particular the bound is constant along the direction $\eta t>0$.

We can take $b_n=t_n+c_n$ with $c_n\to\infty$ slowly enough that
$$
        e^{c_n}d/h\to0,\qquad e^{c_n}L^2\lambda/N\to0 .
$$
The two edges are real up to $|t|\le b_n$ by the two original crossing conditions. The small light coordinate has magnitude at least $c s e^{-b_n}$, which dominates $d$ and the transverse correction $O(L^2s^2/R)$. The large coordinate remains $o(R)$. Reflect and take the Laurent series as in (2) of the transfer proof. In the variable $e^{\eta z}$ the coefficient of order $k>0$ costs $C e^{-k b_n}$ and that of order $-k$ costs $C e^{-(k-1/2)b_n}$. It follows that
$$
            F_{\eta,n}(\eta t_n)-F_{\eta,n}(0)\to0,\qquad
            F_{\eta,n}(u)-F_{\eta,n}(0)\to0                       \tag{7}
$$
for every fixed real $u$. The constants depend on the smoothed family. No bound on the original kernel norms was used.

## Identification on the two positive light spectra

For each isometry define a band vector $v_i$ for $i=0,+,-$ by projecting $\chi(sH)v_n$ for $i=0$ and $\chi(hH)v_n$ for $i=\pm$ in the Hilbert limit. Here $\chi$ is continuous, compactly supported in the positive axis, equal to one on the band, and after applying $V_i^*$ restrict to that band of $H_*$ or $Q_\eta$, respectively. Intertwining gives compatible vectors independent of the choice. They have uniformly bounded norm on dyadic bands of the respective generator.

The two equalities (7) give
$$
  \langle v_\eta,iQ_\eta y\rangle
       =\langle v_0,iQ_\eta y\rangle,\qquad
  \langle v_0,B_*(u)i Q_\eta y\rangle
       =\langle v_0,i Q_\eta y\rangle .                          \tag{8}
$$
Indeed between compact continuous cutoffs the passages use (4) and its unboosted version, with an inverse square root on the band. At the moving boost $t=\eta t_n$ the positive and inverse bounds just proved become uniform for the two half-powers of $hH$ in place of $A$. Thus the omitted contributions on dyadic bands of $hH$ cost $C\min(\sqrt l,1/\sqrt l)$ at band size $l$. For fixed boosts the same is true with $sH$. The direct sums have the same convergent tails, using smoothness and $0\le Q_\eta\le H_*$. These arguments prove (8) for the stated right wedge arrays, with no assumption that $v_n$ is bounded in full norm.

They also prove (8) on all smooth generating arrays. For such an array use its common chart time and first-axis translates. Each pairing in (8) with the translated $y$ extends in those two parameters to the forward tube, continuously to real values, by the absolutely summable band bounds and the spectrum condition. For the term with fixed $B_*(u)$ the energies before and after the boost are comparable. For the first term sum on $Q_\eta$ bands, using that the time and spatial translations commute with them. The equalities on the open set of translates lying in the right wedge extend to all translates by uniqueness along two independent timelike lines.

Adding the two equations with fixed $u$ for the two signs gives the identity with $iH_*y$ in place of $iQ_\eta y$. Integrate time translates against integrable inverse Fourier transforms to insert any smooth compact energy multiplier away from zero and divide by $iH_*$ there. Density yields boost invariance of $v_0$ on positive energy bands. For the first equality of (8) insert smooth compact multipliers of both $H_*$ and $Q_\eta$ away from zero by integrating translations. Divide by $iQ_\eta$ on their joint support. This proves equality of $v_\eta$ and $v_0$ on all such joint spectral sets. Exhausting the $H_*$ bands at fixed positive $Q_\eta$ band now identifies $v_\eta$ with $v_0$ on that band. In particular this proves finiteness in that restriction, even at arbitrarily large $H_*$.

## Summing the two contributions

Project the Hilbert limit of $f(hH)^{1/2}g(s\mathsf M)^{1/2}v_n$ onto the two orthogonal images in (4). By intertwining and (8) these projections give exactly the two terms on the right of (2) after squaring norms. This proves (2). Uniform dyadic control permits $f(u)=u e^{-u}$ by cutting off the two tails.

Boost invariance gives the measure stated above (3) by translation in rapidity, including with the invariant mass retained. The measure $\rho$ is finite since each $m\le l$ contributes at least $2\log 2$ of rapidity in the energy band $[l,2l]$. On a massive orbit $Q_\eta=m e^{-\eta\theta}/2$, so each sign contributes $\int f(u)\,du/u$. On a null orbit exactly one term contributes. This proves (3). At $s_n$ the contribution of $v_0$ for $f(u)=u e^{-u}$ is
$$
          c_0+2\int\int_0^\infty
                         e^{-\sqrt{r^2+m^2}}\,dr\,d\rho(m,M),
$$
by $r=m\sinh\theta$ on the positive half of the orbit. Comparison gives the asserted strictness.

## Resolving the same lower bound in total angular momentum

One can retain $\mathcal J$, the square root of the rotation Casimir, in all three isometries. In (2) replace $g(s\mathsf M)$ by any nonnegative continuous $g(s\mathsf M,s\mathcal J/R)$ on the product of the two compactified half lines. On the right replace $g(\mathsf M_*)$ by $g(\mathsf M_*,|\mathbf P_{\perp,*}|)$. Thus (3) uses $g(0,0)$ and $g(M,\sqrt{m^2-M^2})$. In particular the second label uses $s$ **even when the energy label uses $h$**.

Here is the argument. Rotate the output of (4) about the laboratory origin through angle $u/N$ around a unit axis $e$ for fixed $u$, writing the rotation as $D$. The same calculation applies to $V_0$ by omitting the boosts. On each term, after pulling back the boost around $p_j$, the change agrees up to a vanishing error with input translation by
$$
                        s u(e\times n_j) .
$$
In fact $Dp_j-p_j$ equals this translation plus $O(s/N)$, and the leading translation is transverse. Conjugation by the inverse boost magnifies the remaining error by at most $C\lambda$. In coordinates based at $p_j$ the Lorentz part $B^{-1} D B$ differs from the identity by $O(\lambda/N)$. To check the power of $\lambda$, conjugate the infinitesimal rotation first. The rotation about $n_j$ stays fixed and the other two generators acquire only $\cosh(t_n)$ and $\sinh(t_n)$ coefficients. Exponentiate afterwards.

We verify convergence on the actual sum. A Hermitian smoothed array with the stated uniform bounds has uniform continuity for boosts about its own centres at rapidities $o(1/L)$, in direct-sum norm. Indeed put the columns in the two opposite translated wedges at distances $C sL$ in the chosen boost direction. The two generators have opposite controlled spectral tails by (82). For small $\theta>0$ their characteristic functions differ by at most $CL\theta$ at rapidities of absolute value at most $\theta$, by the translation bound on $sH$. Integrating the difference of their imaginary parts over $[0,\theta]$ and dividing by $\theta$ gives the multiplier $(1-\cos(\theta k))/(\theta k)$. The uncontrolled half-lines enter with the same sign, and the controlled parts cost $C\theta$ by their first moments. Thus each spectral mass on $1/\theta\le |k|\le2/\theta$ is at most $C L\theta$. The tail beyond $K$ is at most $CL/K$. This proves the continuity by taking $L\ll K\ll1/|\text{rapidity}|$ and undoing the translations. Directions can vary by summand.

A spatial rotation of angle $\gamma$ about the centre is a product of boundedly many boosts there of rapidity $O(\sqrt{|\gamma|})$. For instance multiply two boosts of equal rapidity $r$ in perpendicular directions in the plane of the rotation and undo the boost carrying the time axis to its image. The remaining rotation angle is $\pm r^2/2+O(r^3)$ by the boost brackets, with the sign changed by exchanging the axes. Continuity yields the exact small angle. Factoring a general near-identity Lorentz matrix first by the boost of its time axis then gives the required norm continuity here because $L^2\lambda/N\to0$. These estimates are uniform in $e$ and $u$ on compact sets. The residual spatial and time translations are $o(s)$ and the transformed scaled first energy norms stay bounded. Interpolation gives convergence also in the scaled square-root energy norm.

The inverse-transformed supports gain at most a bounded enlargement in the original charts, since $(\lambda/N)L=o(1)$. Real energy orthogonality thus holds for the differences between distinct groups after reapplying the boosts. The pullback of $hH$ is bounded by $sH$ in each group. This proves the asserted error bound for the physical sums. No uniform restriction on internal rotation types of the kernels is used.

Average in $e$ with normalised area. The input translations have uniformly bounded derivatives with respect to their parameters by the scaled energy bounds. Hence finite angular sums approximate the averages uniformly on the arrays, also after (4) by the same energy calculation. The averaged input multiplier is $\operatorname{sinc}(u|\mathbf P_{\perp,*}|)$, where $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. On the physical side the rotation average on type $l$ is
$$
             \frac{\sin((l+1/2)u/N)}{(2l+1)\sin(u/(2N))}.
$$
This is the normalised rotation character, by averaging the conjugates and taking the trace. It differs uniformly in $l$ by $o(1)$ from $\operatorname{sinc}(u\sqrt{l(l+1)}/N)$. These multipliers for nonzero $u$, together with the constant, separate points including infinity. Uniform approximation by their algebra and the previous mass intertwining prove the joint assertion.

## Consequence at several different comparison lengths

Suppose the same columns have a fixed finite family of lengths $s_{i,n}$ with successive ratios tending to infinity and a common $h_n$ satisfying (1) for each. Perform the array constructions separately, using the same ultralimit. Then for the measures of (3)
$$
        2\sum_i \rho_i(\{m>0\})
          \le \lim_{\mathcal U}\langle v_n,h_n H e^{-h_nH}v_n\rangle .       \tag{9}
$$
Indeed insert a continuous cutoff in $s_{i,n}(\mathsf M^2+\mathcal J^2/R^2)^{1/2}$ supported on a compact positive interval and bounded by one. For all large indices these cutoffs have mutually disjoint supports in the same physical spectral variable. Add (2) and then exhaust $m>0$. No orthogonality assumption between measured arrays at different lengths is needed.

For columns divided by the square root of the global maximum described in [the maximal normalisation](../09-Boundary-inequalities/YM4_Rescaled_Boosts.md#why-1-applies-to-the-ratio-problem), the right side of (9) is at most one. In fact replacing $hH$ by $(h/d)(1-e^{-dH})$ in that pairing changes it by $O(d/h)$ by the dyadic estimate. At a single maximising length with $s\mathcal J/R$ fixed in one rotation type and tending to $\ell>0$, one gets the explicit upper bound
$$
     \int H_* e^{-H_*}\,d\mu_{v_0}
        \le \int_0^\infty e^{-\sqrt{r^2+\ell^2}}\,dr <1.         \tag{10}
$$
The joint intertwining at the initial length puts $|\mathbf P_{\perp,*}|=\ell$ on $v_0$, hence $m\ge\ell$. The null contribution is absent. Use (2)–(3) to bound $2\rho(\{m>0\})$ by one and apply the formula for the initial length. When $\ell=0$ the same reasoning does not exclude a measure entirely on the normal null rays.
