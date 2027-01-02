# A plaquette–energy correlation inequality for the one-box estimate

The later [one-torus comparison](WILSON_SQUARE_COMPARISON.md) and [force criterion](FORCE_CORRELATION.md) avoid following an entropy contour. The small spectral model below only checks consistency of the calculation. Its increasing dimensionless energies already fix the sign at the tested entropy.

28 December 2026

**Conjecture for pure periodic $SU(2)$ Wilson theory.** At a fixed small thermal entropy, the connected correlation of the energy with the plaquette sum on one time step has a positive lower bound relative to the energy variance, as specified in (1) below. The bound may decay inversely with the number of physical RG steps. I can deduce [(601)](CONTINUUM_BUBBLE.md#L10014) from (1) using the fixed-volume inputs. I do not have a proof of (1).

The intended extension is to pure simply connected $SU(N_c)$. The ordinary trace for a nontrivial quotient is excluded because of [the flux obstruction](CONTINUUM_BUBBLE.md#L9886). An extension to the constrained lift would need control of its transfer along the coupling interpolation.

## A correlation on one torus

Let $N$ be the number of sites along each spatial side, $b$ the inverse bare coupling in the [Wilson convention](FINITE_VOLUME_MASS_GAP.tex#L40), $T=T_{N,b}$ the positive one-step transfer, and $h=-\log T$ on its positive spectrum. Use dimensionless time $x$ in units of the spatial period. Put
$$
 n=Nx,\qquad \rho=\frac{T^n}{\operatorname{Tr}T^n},\qquad
 S=-\operatorname{Tr}\rho\log\rho,\qquad
 s_*=-0.9\log 0.9-0.1\log 0.1=0.32508297\ldots .
$$
Use spectral powers for noninteger $n$. The required range is $x\ge1/4$ on sufficiently fine lattices. For a function $f$ of the energy define the insertion $P$ by
$$
 \langle f(h)P\rangle
 =\frac{\operatorname{Tr}\big(f(h)T^{n-1}\partial_b T\big)}
         {\operatorname{Tr}T^n}.
$$
For the Wilson kernel, this inserts the sum of normalised real plaquette traces on the slab, with half weight on each spatial face, up to a constant. Indeed differentiating $\exp[-b\sum_p(1-\Re\operatorname{tr}U_p)]$ inserts the negative action without $b$. The constant drops out of the connected correlation. No inverse transfer operator is required. In particular,
$$
 \operatorname{Cov}(h,P)=-\partial_n\langle P\rangle,\qquad
 \operatorname{Var}(h)=\partial_n^2\log\operatorname{Tr}T^n.
$$
Thus one can test the two sides using a variation of the time period at fixed spatial lattice and coupling. The first is a mixed response. The sign-changing [difference of action variances (68an.288)](LATTICE_MASS_GAP.md#L9214) does not give its sign.

## Precise candidate

Use $R_j=2uL^j$, lattice spacing $a_K=uL^{-K}$, tuned inverse coupling $\beta_K$, and $N=R_j/a_K=2L^{K+j}$. Write $b_->0$ for the lower linear coefficient in the [coupling window](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L962). Take the infinitely many $K$ for which $\beta_K-\beta_{K-1}\ge b_-/2$. Otherwise telescoping would contradict $\beta_K\ge b_-K-O(1)$.

Fix the reference coupling and start at $j_0=0$. I propose that there exists $\eta>0$ such that for every fixed $j\ge j_0$, all sufficiently large such $K$, and $\beta_{K-1}\le b\le\beta_K$,
$$
 \boxed{\quad
 \langle hP\rangle-\langle h\rangle\langle P\rangle
 \ \ge\ \frac{\eta}{1+j}
       \big(\langle h^2\rangle-\langle h\rangle^2\big)
 \quad\text{whenever }S=s_*,\quad n\ge4 .
 }\tag{1}
$$
The cutoff threshold may depend on $j$. The constant $\eta$ may depend on the group, reference coupling and blocking factor, and cannot depend on $j$ or $K$. One may replace $\eta/(1+j)$ by any positive sequence with divergent sum. The harmonic choice allows a margin as small as inverse logarithmic in physical length. Only one temperature per spatial lattice and coupling is tested. The stated version keeps testing the theory after the desired purity is reached. The deduction only uses $x\ge1/4$, where $n\ge4$ for large $K$, and would work starting at any prescribed finite $j_0$.

## Why it suffices

**Entropy threshold.** Let $p_0$ be the largest thermal probability. If $S\le s_*$, then $p_0\ge e^{-S}>1/2$. Grouping all other probabilities gives $S\ge -p_0\log p_0-(1-p_0)\log(1-p_0)$. Hence $p_0\ge0.9$, so $\operatorname{Tr}\rho^2\ge0.81$.

**Exact response.** At fixed $N$,
$$
 \partial_{\log x} S=-n^2\operatorname{Var}(h),\qquad
 \partial_b S=n^2\operatorname{Cov}(h,P).
 \tag{2}
$$
Apply $1-n\partial_n$ to $\log\operatorname{Tr}T^n$ and use $\partial_b\log\operatorname{Tr}T^n=n\langle P\rangle$. Cyclicity handles noncommuting insertions. For the second identity one can differentiate the spectral trace with $n>2$ using the smooth Hilbert–Schmidt kernel and the derivative of the trace of a power. The extra logarithm from $\partial_n$ is harmless in this range.

Let $X(N,b)$ be the unique $x>1/4$ giving $S=s_*$ if $S(1/4)>s_*$, and $1/4$ otherwise. This uses simplicity of the finite lattice vacuum and strict positivity of the variance. On the part above $1/4$,
$$
 \frac{d\log X}{db}=\frac{\operatorname{Cov}(h,P)}{\operatorname{Var}(h)} .
 \tag{3}
$$
Decreasing $b$ moves $X$ down. Once it reaches $1/4$ it cannot rise back above it while decreasing $b$, since on every component above the threshold (3) is positive. Consequently
$$
 X(N,\beta_{K-1})\le
 \max\left\{\tfrac14,\ X(N,\beta_K)
          \exp\left[-\frac{\eta b_-}{2(1+j)}\right]\right\}.
 \tag{4}
$$

**RG matching.** The two endpoints are exactly the tuned theories on the same number of spatial sites,
$$
 N a_K=R_j,\qquad N a_{K-1}=R_{j+1}.
$$
For each fixed $j$ take $K\to\infty$ in (4). The [fixed-volume spectrum](FINITE_VOLUME_MASS_GAP.tex#L57) and [shorter-time trace bound](FINITE_VOLUME_MASS_GAP.tex#L81) give convergence of the entropy at every fixed $x>0$. In vacuum units the factor $y e^{-y}$ is bounded by a constant times $e^{-y/2}$, and the shorter-time traces have uniformly small tails by the ordered eigenvalue bound. Strict decrease then gives convergence of the clipped roots, including when the limiting root is $1/4$. The continuum root $X_j$ is finite by the simple fixed-volume vacuum. This argument uses no scale derivative of a continuum limit.

Iteration yields
$$
 X_m\le\max\left\{\tfrac14,\ X_{j_0}
  \exp\left[-\frac{\eta b_-}{2}\sum_{j=j_0}^{m-1}\frac{1}{1+j}\right]\right\}.
$$
The second entry falls below $1/4$ at a finite $m$. At $t=R_m/4$ the continuum state has $S\le s_*$, so
$$
 r_0(t)=\frac{Z(2t,4t,4t,4t)}{Z(t,4t,4t,4t)^2}
       =\operatorname{Tr}\rho^2\ge0.81.
$$
This deduction takes the fixed-volume results as inputs. A uniform estimate on the first energy at every spatial size was never used.

## What the sign measures

Write $e_i=h_i-h_0$, with vacuum index zero, $p_i=e^{-ne_i}/\sum_k e^{-ne_k}$ and $\bar e=\sum_i p_i e_i$. Where the levels are differentiable, the quotient in (3) is exactly
$$
 \sum_{i>0} w_i(-\partial_b\log e_i),\qquad
 w_i=\frac{p_i e_i(e_i-\bar e)}{\operatorname{Var}(h)},\qquad
 \sum_{i>0}w_i=1.
 \tag{5}
$$
At $S=s_*$ these are **positive weights**. Indeed $ne_i\ge\log 9$ for every excitation, whereas $n\bar e=S+\log p_0\le s_*$. This is a reason to test the covariance at low entropy. Individual slopes can have either sign, and the trace definition continues through crossings. A condition imposed separately on every eigenstate would be much stronger.

For a smooth continuum family put $K_R=RH_R$, $D_R=\partial_{\log R}K_R$ at fixed physical theory. In thermal traces the corresponding ratio is
$$
 \frac{\operatorname{Cov}(K_R,D_R)}{\operatorname{Var}(K_R)}
       =-\frac{d\log x_*}{d\log R}
       \quad (S=s_*,\ x_*>1/4).
 \tag{6}
$$
The diagonal dilation response in physical units is $H_R-3V\mathcal P_R$ with $V=R^3$ and pressure $\mathcal P_R=-\partial_V H_R$. When a stress tensor is available this is the spatial integral of the trace anomaly in the energy-minus-three-pressure convention. On a smooth RG trajectory with $-\partial_b\log a=\gamma>0$, (3) measures $\gamma$ times (6) in the scaling limit. This interpretation is optional. Equations (1)–(4) are phrased entirely in terms of the Wilson transfer. Related measurements include [Michael's lattice action sum rules](https://cds.cern.ch/record/169894/files/198608015.pdf) and [Kitazawa et al. on energy–momentum correlations](https://arxiv.org/abs/1708.01415).

## Attempts to falsify the inequality

**Free Maxwell theory.** On the cubic torus all dimensionless photon energies are independent of $R$. Equation (6) vanishes. One transverse oscillator of frequency $2\pi/R$ alone gives purity $\tanh(\pi/4)=0.65579\ldots$ at $x=1/4$, and additional independent modes only decrease it.

For compact Maxwell theory with action $b\int F^2/4$, the constant modes give a more stringent check. A holonomy angle has kinetic term $bR\dot\theta^2/2$, hence integer electric momentum gives $R E_{\rm el}=|\mathbf n|^2/(2b)$. Magnetic flux $2\pi\mathbf m$ gives $R E_{\rm mag}=2\pi^2 b|\mathbf m|^2$. The oscillator spectrum is independent of $b$. Every nonzero excitation therefore obeys $|\partial_b\log e_i|\le1/b$ at fixed geometry. Positivity of the weights in (5) bounds the absolute ratio in (3) by $1/b$. This rules out the proposed cutoff-independent margin at fixed $j$ as $b\to\infty$, even if the electric contribution has the right sign. Maxwell theory also has no positive asymptotically free step $b_-$. These are separate distinctions. This test is for the free continuum theory, with no claim about a compact abelian lattice theory in its confining phase.

**Non-Abelian ultraviolet limit.** For a small periodic $SU(2)$ box the [semiclassical estimates reviewed by van Baal](https://www.actaphys.uj.edu.pl/fulltext?page=295&series=Reg&vol=20#page=13) give a dimensionless tunnelling splitting of order $\exp(-A/g_R)$ and zero-mode excitations of order $g_R^{2/3}$. With $d g_R/d\log R\simeq b_0g_R^3$, the corresponding leading logarithmic slopes are $A b_0 g_R$ and $2b_0 g_R^2/3$. Both have the desired sign. They approach zero as the physical reference coupling goes to zero. A strictly positive margin uniform over all reference couplings would be suspect. In (1) the reference coupling is fixed as the cutoff is removed. This calculation is a consistency test and gives no uniform lower bound.

**Crossings.** In a model with a winding flux tube, a scalar and a tensor glueball, I tested (6) across the crossing between the two lowest branches. Set $r=R\sqrt{\sigma}$. For the winding state I used $K^2=r^4-2\pi r^2/3+4\pi^2|\mathbf n_\perp|^2$, with three choices of direction. For the particles I used $K^2=(mR)^2+4\pi^2|\mathbf n|^2$, multiplicities one and five, and $m/\sqrt{\sigma}=3.55,5.2$. These are illustrative scales based on [Athenodorou and Teper, Eq. (8), Tables 10 and 17](https://arxiv.org/pdf/2106.00364#page=66). The transverse dispersion and restriction to one excitation at a time are model choices. The coexistence of branches with different slopes can in principle spoil a covariance bound.

With each momentum component cut off at eight, the smallest ratio in (6) was $0.687$ over 145 equally spaced values of $r$ from 2.8 to 6.4. Independent mass changes by factors $0.9,1,1.1$ gave a minimum of $0.648$ on a coarser grid. Removing the nonzero momenta changed the predictions appreciably. The model assumes massive particles and a string tension, and omits multiparticle states and interactions. It tests the effect of the crossing and cannot serve as evidence that the full theory generates those masses. In particular these numbers are **not** estimates of $\eta$.

All the branches in this model have positive scale derivatives. Thus (5) already guarantees the sign at $s_*$. The numerical test measures how far the response drops when additional states with small slopes become thermally accessible.

**Failure modes.** A collapsing splitting with $R E_1\propto R^{-p}$ gives (6) equal to $-p$ if it alone carries the entropy. A dimensionless gap approaching a positive constant from below can give a positive but summable response. Both defeat the proposed argument. For example a two-level spectrum with $R E_1=1-1/R$ for $R>1$ has strictly positive response $1/(R-1)$ but never reaches $0.81$ at $x=1/4$. This is why a strict sign alone is insufficient. Also, at high entropy even increasing excitation energies can give a negative covariance if the fastest growing levels lie below the mean. The positivity in (5) rules out this particular cancellation at the chosen entropy.

The [reproducible checks](check_thermal_covariance.py) include a transfer whose eigenvectors vary with $b$, a Maxwell mode truncation, the crossing model, and independent finite differences of the entropy contour. The decisive open test is the connected Wilson plaquette–energy response at fixed entropy as the cutoff is removed. Neither reflection positivity nor the first beta-function coefficient controls the weighted slopes in (5) throughout the crossover.
