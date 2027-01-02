# Conditional Wilson correlations on a shrinking region

Use the selected law, $S$, $w_r=a_r(1+r)^{65}$ and reached meshes from [the quotient observations](../04-Wilson-RG/YM4_Quotient_Collar.md). The spatial region missing from $S$ contains the entire $w_r$ neighbourhood of the sphere at time zero. Keep the period and positive selector parameters fixed during the cutoff limit. All observations may be restricted to gauge-invariant functions. Keeping open transports in the proof only enlarges the observations.

## One link and a path

For a unitary irreducible representation $\sigma\ne1$ of $G$ and a probability density $p$ on $G$ with $\|D_j^2\log p\|_\infty\le C b$ in each orthonormal invariant direction, $b\ge1$, one has
$$
             \left\|\int\sigma(u)p(u)\,du\right\|\le e^{-c/b}.
$$
Indeed for a unit vector $v$, write $Y=\sigma(u)v$, $m=\mathbb E Y$. Using left multiplication for the variations, integration by parts gives
$$
  d\sigma(e_j)m=-\mathbb E[(Y-m)D_j\log p],\qquad
  \mathbb E|D_j\log p|^2=-\mathbb E D_j^2\log p .
$$
Thus $C_2(\sigma)\|m\|^2\le C b\dim(G)(1-\|m\|^2)$. The smallest nonzero Casimir is positive by compactness and connectedness. Also $\|p\|_\infty\le C b^{\dim(G)/2}$ by integrating on a ball of radius $b^{-1/2}$ at a maximum, using the Hessian bound in all unit directions as available below.

Consequently an ordered product of $m\ge2$ such independent links, with arbitrary deterministic factors between them and either orientation, has Haar density $p_*$ satisfying
$$
                  \|p_*-1\|_\infty\le C b^{\dim(G)/2}e^{-c(m-2)/b}.       \tag{1}
$$
Use the two outermost densities in second norm and the other factors as convolution operators on mean-zero functions by Peter–Weyl. Inversion preserves the Fourier norm. All constants in this argument are uniform in the centres of the densities.

There are two applications.

* At mesh $h_K$ condition on all links except selected spatial links not sharing a plaquette, away from the selectors. The [Wilson density](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89) leaves independent one-link densities with the bound above for $b=1+K$, by the six incident plaquettes and the bare coupling window.
* In the straight forward history condition on the finer input and all preparations up to the final link draws at mesh $a_i$. The [independent chord densities](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1556) have the same bound with $b=1+i$ by the strength estimate. The centres may be arbitrary. This applies to the actual noisy outputs before the next step.

## A joint prediction bound

At each reached level $r\le i<K$ take a deterministic family of paths. On each choose at least $(1+i)^3$ links in the missing $w_r$ neighbourhood at time zero, each traversed once by this path and by no other path at the same level. The rest of the paths can overlap. Let $W$ record every ordered path product at all these levels. Optionally include paths on the original row $i=K$ with the same rule and with the chosen links mutually sharing no plaquette. These conditions allow a growing graph of straight segments, with all loop functions on the graph read together. At a fixed period there are at most $C_P a_i^{-4}$ paths per level.

Write $B$ for the microscopic field except the chosen raw links, taking the whole field if there are no raw paths. In particular $S$ is a function of $B$. Then
$$
    1-\epsilon_r\le
      \frac{d\mathcal L(W\mid B)}{d\mathrm{Haar}^{\otimes}} \le 1+\epsilon_r,
          \qquad \epsilon_r\le C_P e^{-c r^2}.                       \tag{2}
$$
First apply (1) conditionally on $B$ at the raw level. At each following level reveal the full finer history, preparations and all other final link draws there. The chosen draws for different paths are independent. The conditional joint density of that level's products is bounded between products of $1\pm C(1+i)^{\dim(G)/2}e^{-c i^2}$. Averaging over the extra conditioning keeps both bounds given just $B$ and earlier products. Multiply these bounds down the history. The sum of errors with the path counts is bounded by $C_P e^{-c' r^2}$. This argument allows the coarse centres to depend on every preceding product.

For any scalar $G_0\in L^2(B)$ and any $A=A(S,W)$, subtract the two conditional means given $S$ and integrate against the product measure of $B\mid S$ and independent Haar products. The integral of the centred product there is zero. The error in (2) and Cauchy–Schwarz give
$$
 |\operatorname{Cov}(G_0,A\mid S)|\le
 \frac{\epsilon_r}{\sqrt{1-\epsilon_r}}
        \sqrt{\operatorname{Var}(G_0\mid S)\operatorname{Var}(A\mid S)} .  \tag{3}
$$
This also holds after gauge averaging and for any measured functions of the transports. No independence of different levels of the original field is assumed.

For $f=\mathbb E_\nu[F\mid X_0]$, $|F|\le M$ at fixed positive clearance, without raw paths apply (3) to $G_0=f$. With raw paths take $G_0=f(X_{h_K})$ and use the [one-step estimate (9)](../04-Wilson-RG/YM4_Regular_Tube_Coupling.md#a-cutoff-bound-for-the-whole-prediction-law). Taking $A$ equal to the difference of the two predictions gives
$$
 0\le\mathbb E\operatorname{Var}(f\mid S)-
           \mathbb E\operatorname{Var}(f\mid S,W)
     \le C M^2\big(\epsilon_r^2+h_K{\bf1}_{\rm raw}\big).           \tag{4}
$$
For a fixed physical vector the difference tends to zero by bounded restart approximation and contraction at both observations, with the cutoff limit before increasing the restart depth. Equation (3) uses ordinary conditional second norms. It gives no uniform bound on the second norm of a divided Wilson insertion. Equation (4) bounds the variance explained by the path products. Short plaquettes or an array of overlapping paths with no private links are outside its scope.

## Failure of conditional positive association

There are two simple spatial loops for which the conditional covariance is negative by a fixed amount with probability bounded below in the cutoff limit. Take two different paths $A_1,A_2$ between the same two points strictly inside the observed inner region. Take a common return path $B_0$ going out across the sphere and back, meeting the first two only at the endpoints. One may take two opposite sides of a rectangular detour for the first two choices and route the return in the third spatial direction, with straight transverse crossings. Choose a fixed positive length on the first detour disjoint from the second and use lattice approximations with these margins. Write the same letters for their holonomies.

In the real adjoint representation $D$ of dimension $n$ put $W_j=\operatorname{Tr}D(A_jB_0)/n$. Both $D(A_j)$ are observed in $S$. The return has at least $(1+K)^3$ available separated links since $w_r/h_K=L^{K-r}(1+r)^{65}$ eventually dominates this number. By (1) its conditional distribution given $S$ is uniformly close to Haar. Schur orthogonality for the absolutely irreducible real adjoint representation gives
$$
 \operatorname{Cov}(W_1,W_2\mid S)
     =n^{-3}\operatorname{Tr}D(A_1 A_2^{-1})+O(e^{-cK^2}).
$$
The relative holonomy converges in distribution to Haar by (1) on the first detour, now without conditioning on $S$. The character has mean zero and is positive at the identity, so it is strictly negative on an open set of positive Haar measure. This gives the claimed sign with uniform positive probability. All expressions are gauge invariant. The shared path is used only in a microscopic conditional expectation. No continuum product of intersecting renormalised loops is invoked.
