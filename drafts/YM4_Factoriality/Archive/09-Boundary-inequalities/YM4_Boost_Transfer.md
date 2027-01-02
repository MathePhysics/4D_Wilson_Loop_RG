# Following a Wilson pairing to shorter lengths

Use the Hermitian column $v=a1-\omega(a)1$ of [(3)](AL_Euclidean.md#specifying-the-predictors-from-euclidean-data), without any bound on the kernel, and the arrays of [the finite boost argument](YM4_Finite_Boost.md). The result transfers a pairing at length $s$ to an energy interval at **any** length $h$ satisfying
$$
                C_0\max(d,s^2/R)\le h\le s/e.                    \tag{1}
$$
It keeps track of the invariant mass of the signal even when $s^2/(Rd)$ is arbitrarily large. All spectral multipliers use the translation transforms of the divided Wilson correlations in the selected vacuum.

Put $A=sH$, $L_{j,\pm}=s(H\pm n_j\cdot\mathbf P)$ in the sign convention of the finite boost proof, $\mathsf M^2=H^2-|\mathbf P|^2$ and $C_s=s^2\mathsf M^2$. For $p=0,1$ set
$$
 \psi_{s,p}=\frac{C_s^p}{1+C_s^2},\qquad
 B_{s,h,p}(v)=\sum_{k\in\mathbb Z}2^{-|k|/2}
        \|\mathbf1_{[2^k,2^{k+1})}(hH)\psi_{s,p} v\|,\qquad
 D(v)=\sup_{l>0}\|\mathbf1_{[l,2l)}(H)v\|.
$$
Use the outer geometry with strictly positive scaled margins and a bounded number of points in each ball of radius $s$. For Hermitian columns smoothed by compact real translation averages write
$$
 \mathcal A_s^2=\sum_j(\|A^{1/2}y_j\|^2+\|A^{15/2}y_j\|^2),\qquad
 G_{s,p,\pm}(z)=\sum_j B_j(z)iL_{j,\pm} C_s^p y_j .
$$
We prove, uniformly for $0\le\theta\le\pi$,
$$
 \boxed{\displaystyle
 |\langle v,G_{s,p,\pm}(i\theta)\rangle|
       \le C\mathcal A_s
        \left[B_{s,h,p}(v)+\sqrt{h/s}\, B_{s,s,p}(v)\right].}      \tag{2}
$$
The upper edge gives the inner measurements, and $\theta=\pi/2$ gives positive Euclidean time as in [(7a)](YM4_Finite_Boost.md#the-positive-euclidean-time-value). The $C_s$ on the probe is a difference of ordinary translation derivatives. A smooth time average with fixed scaled support and fixed smooth weight gives $\mathcal A_s^2\le C\sum_j\|y_j^{\rm initial}\|^2$ by the spectral cone. Spatial derivatives can then be taken by difference quotients with arbitrarily small extra margins.

## Both energy bounds on the boost strip

Write $Y_j=(1+C_s^2)y_j$, and $\mathcal G_\pm(z)=\sum_j B_j(z)iL_{j,\pm}Y_j$. The polynomial on $y_j$ is a real spacetime differential expression preserving the assignment and Hermitian character. It commutes with the real boosts and wedge reflections. The bounded $\psi_{s,p}$ commutes with these boosts, so
$$
                  G_{s,p,\pm}(z)=\psi_{s,p}\mathcal G_\pm(z).
$$
This follows on the strip by the spectral theorem for each boost. Crossing is used for the original $v$ against the differentiated probes. We never assert that an invariant mass restriction of $v$ obeys the inner crossing.

For $z=t+i\theta$ on the closed strip we have
$$
 \|A^{-1/2}\mathcal G_\pm(z)\|\le C e^{\pm t/2}\mathcal A_s,\qquad
 \|A^{1/2}\mathcal G_\pm(z)\|\le C e^{|t|/2}\mathcal A_s .            \tag{3}
$$
The first inequality is (4) of the finite boost proof in scaled units and strip continuation. For the second use the separation colouring of that proof when $s e^{|t|}\le c_1 R$. Real energy orthogonality applies directly to the boosted Hermitian derivative columns on each edge. The output energy is at most $e^{|t|}$ times the input energy. The single-site cost before this factor is bounded by $4\|A^{3/2}Y_j\|^2$.

For the other rapidities use the momentum decomposition of (6) there. Take $t\ge0$, $\kappa=e^{-t}$, $N=R/s$ with $N\kappa\le c_1^{-1}$. Apply the cap bound (6) to $iA Y_j$, so the input angular measure with weight $A^3$ in a cap of radius $\eta$ costs
$$
           C\eta^2(\|A^{3/2}Y_j\|^2+\|A^{7/2}Y_j\|^2).
$$
These costs without $\eta^2$ sum to at most $C\mathcal A_s^2$ since $0\le C_s\le A^2$. The $r\le\kappa^2$ ranges of $r=L_{j,+}^{\rm out}/A^{\rm out}$ have bounded overlap, and $\kappa A^{\rm out}\le A^{\rm in}$. When $a\le r\le 2a$ with $a\ge\kappa^2$, we have
$$
             \kappa A^{\rm out}\le 2(\kappa^2/a) A^{\rm in}.
$$
Moreover the input direction is in a cap of radius $C\kappa/\sqrt a$, with the full sphere allowed if this is large. The overlap on output momenta is at most $C(1+N^2a)$. Hence at this range the norm of $\kappa^{1/2}A^{1/2}\mathcal G_\pm$ costs at most
$$
              C(\kappa^2/a+N\kappa^2/\sqrt a)\mathcal A_s .
$$
The sum over those dyadic ranges is bounded. For $t<0$ exchange the labels, and on the upper edge use the reflected initial columns. To pass inside the strip first truncate $A^{1/2}$, multiply by $\exp(-(z-t_0)^2)$ and apply the maximum principle at real part $t_0$. The edge factor $e^{|t|/2}$ costs at most a numerical multiple of $e^{|t_0|/2}$ after this multiplication. Remove the truncation by spectral convergence. This proves (3).

## Transport by the Laurent coefficients

For $F(z)=\langle v,G_{s,p,-}(z)\rangle$, set $b=\log(s/h)\ge1$. The two edges are real up to and slightly beyond $|t|=b$ by (1), taking $C_0$ large compared with the fixed probe geometry. Reflection gives a period $2\pi$ in imaginary part. At $t=b$ restrict $\mathcal G_-$ to $2^k\le hH<2^{k+1}$. The inverse energy bound in (3) costs $C2^{k/2}\mathcal A_s$ there, and the positive energy bound costs $C2^{-k/2}\mathcal A_s$. Thus throughout that vertical period
$$
                      |F|\le C\mathcal A_s B_{s,h,p}(v).
$$
At $t=-b$ use the bands for $sH$. Both estimates now cost an additional factor $e^{b/2}$, giving $|F|\le C e^{b/2}\mathcal A_s B_{s,s,p}(v)$. Bound the coefficients of $e^{mz}$ with $m\ge0$ on the positive line and those with $m<0$ on the negative line. The latter cost an extra factor at most $e^{-b}$ after summation at real part zero. This proves (2). The other sign exchanges the lines. In particular this works with **one** light derivative even when the other light component tends to zero.

## A sum over observation lengths using the same physical column

Take a family of lengths $s$ with consecutive ratios at least two, all satisfying (1) with the same $h$. We may choose a different array, sign and strip height at each length. Then
$$
 \boxed{\displaystyle
    \sum_s\ \sup_{\mathcal A_s\le1,\ \pm,\ \theta}
              |\langle v,G_{s,1,\pm}(i\theta)\rangle|^2
                       \le C D(v)^2 .}                           \tag{4}
$$
Indeed $\sum_s\psi_{s,1}^2\le C$ pointwise in invariant mass by the geometric series on each side of $s\mathsf M=1$. For the first term in (2) use Cauchy–Schwarz in $k$ with the summable weights, then sum in $s$ on each common band of $hH$. The second term costs at most $CD(v)^2\sum_s h/s$. This proves (4) with the same constants even for the supremum over all allowed arrays at each length. The geometry and density bounds are kept fixed.

There is also a consequence **without** the extra derivative, for $p=0$. Suppose $D(v)\le1$, $\mathcal A_s\le1$ and the absolute pairing at real part zero is at least $\epsilon>0$. For every $h$ in (1) with $h/s\le c_\epsilon$,
$$
      \|\mathbf1_{\{c_\epsilon\le hH\le C_\epsilon,\
                               s\mathsf M\le C_\epsilon\}}v\|
                          \ge c_\epsilon .                        \tag{5}
$$
First make the second term of (2) small, then remove the tails of the sum in $k$ by their geometric bound. On the remaining bands remove $s\mathsf M>C_\epsilon$ by the decay of $\psi_{s,0}$. For $p=1$ the same argument also permits $s\mathsf M\ge c_\epsilon$ in (5). These estimates use just the joint translation spectral measure and apply at each finite $d,s,R$. The constants are independent of the number of sites, the kernel norms and the ratio $s^2/(Rd)$.
