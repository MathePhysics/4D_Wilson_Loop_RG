# A local contraction representing a short Euclidean history at bounded energy

Use the selected Wilson space and the [actual joint probability law of the sharp measurements](../08-Currents-and-forces/YM4_Local_Current.md#arbitrary-functions-of-the-observed-labels). Let $\mathcal N$ be a von Neumann algebra and suppose all projections in the measurements belong to $\mathcal N$ together with their real time translates through $|t|<g$. We can use an arbitrary join of the physical assignments enlarged by this time margin. No pairwise spatial separation among the measurements is required. Assume they have a common compact link enclosure.

Take a finite string of measurements over $[0,h]$ with gaps $u_j>0$, minimal gap $\sigma$, and a complex table $D$ of modulus at most one. Put
$$
          W_D=\sum_{\mathbf i}D_{\mathbf i}\,
              P_{0,i_0} T_{u_1} P_{1,i_1}
                    \cdots T_{u_m}P_{m,i_m}.
$$
The operator is contractive by conditioning at the two ends of the selected probability. Let $Q_\lambda=1_{[0,\lambda]}(H)$. For $0<g\le1$, $h\le c g$ assume
$$
                   (1+m \sigma^{-6})e^{-c_1 g/h}\le1              \tag{1}
$$
with a sufficiently small numerical $c_1>0$. For example, at fixed clearance any fixed number of power-separated times in a shrinking window is allowed. For a single row take the operator itself. There exists **one** contraction $B\in\mathcal N$ such that
$$
   \boxed{\displaystyle
       \|Q_\lambda(W_D-B)Q_\lambda\|
                        \le C\big(h(\lambda+1/g)\big)^{2/7}.}     \tag{2}
$$
The same holds at every matrix level, with the same constants. The choice of $B$ may depend on the cutoff $\lambda$. The bound has no label-count dependence, and in particular introduces no expansion norm for the table. On symmetrising one obtains a Hermitian contraction for the Hermitian part. This is an estimate in the actual norm of the compressed operation, not a selection of different scalar approximants for different incoming states.

## The operator bound inside the time window

Let $Z\in\mathcal N'$ be any contraction, $Z_a$ its real time average with a smooth probability density of width $a<g/4$. We need
$$
                      \|[W_D,Z_a]\|\le C h/a .                  \tag{3}
$$
It holds also with the measurements and propagators tensored with any identity, allowing arbitrary $Z$ in the resulting commutant.

The two-level assertion is [the operator estimate (12)](YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors). Here are the modifications for the full table. Insert $X=Z_a$ at complex position $z=r+i y$ in the window. If $t_k<y<t_{k+1}$ and $t_0=0,t_m=h$, replace the gap there by
$$
              U(z-i t_k) X U(i t_{k+1}-z) ,
                 \qquad U(z)=e^{izH}.
$$
The adjacent expressions agree at the common horizontal edge for $|r|<g/2$: the conjugated $X$ commutes with every projection there. Morera's theorem on scalar matrix elements gives one holomorphic function on the rectangle, continuous at the two horizontal extremes in the weak topology. At $y=0,h$ the values are respectively $\alpha_r X\, W_D$ and $W_D\,\alpha_r X$. Differentiating in $r$ at each position just replaces $X$ by its real time derivative, of norm at most $C/a$, since both adjacent imaginary lengths are fixed in this differentiation.

On the vertical edges at $\pm g/3$ the derivative norm is at most
$$
                     (C/a)\exp(C m\sigma^{-6}) .
$$
To see this retain as the unsummed central operation the measurement whose time is nearest to $y$. Fix all other labels. Summing the nearest projection against its row of the table costs one. Any $X$ between it and the nearest other projection can be attached on the central side of a free heat of width at least $\sigma/2$ on that other projection. More explicitly, when $y$ is in the first half of a gap, sum its left projection with the other labels fixed, leaving the right projection with heat at least half a gap towards the centre. All earlier projections also have a full heat towards the centre. The other case interchanges left and right. On each side, acting from the two incoming vectors towards the centre, use the [incoming-vector sum (10)](YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors) successively. Each enlarged real translation adjoining a heat is unitary. For amplification that same sum follows from the sandwich bound by Cauchy–Schwarz with the projection probabilities on the incoming vector. For matrix-valued tables the nearest sum is a block diagonal contraction on the auxiliary space. When considering such a table with an additional amplification, take $Z$ in the commutant of $\mathcal N$ tensored with the full bounded-operator algebra of the table indices, so it commutes with every constant coefficient as well. The proof involves no multiplication of the derivative norm by the number of labels.

On the long horizontal edges the derivative norm is at most $C/a$. At the central imaginary segment the harmonic measure of the vertical edges is at most $C e^{-c_2 g/h}$. Interpolate logarithms and use (1). Integration along that segment gives (3). The same argument gives $\|[W_D,Z_a]\|\le C(h/a)\|Z\|$ without the contraction restriction. All the operations on the measurement side are at fixed sharp partitions and times before passing to any further limit. Scalar and matrix versions of the probability bound on $W_D$ follow by Cauchy–Schwarz in the end-point row isometries with the matrix contraction inserted.

## A dual formula for the whole unit ball

For any von Neumann algebra $M$ on a Hilbert space with vectors $u,v$,
$$
  \sup_{B\in M,\ \|B\|\le1}|\langle u,Bv\rangle|
    =\inf_{X\in M',\ X>0}
       \tfrac12\big(\langle u,Xu\rangle+\langle v,X^{-1}v\rangle\big).
                                                                    \tag{4}
$$
Here the infimum uses bounded strictly positive invertible elements. We give a proof to retain control at all matrix levels. The upper bound follows by moving $X^{1/2}$ through $B$. Write $N=M'$. For $Y\in N$ put
$$
    p(Y)=\inf\left\{\tfrac12(\omega_u(C)+\omega_v(D)):
           \begin{pmatrix} C&Y\\Y^*&D\end{pmatrix}\ge0
                  \text{ in }M_2(N)\right\}.
$$
This is a seminorm by positivity and addition, and $p(1)$ is the right side of (4) by the Schur complement, adding an arbitrarily small positive scalar to $C$ first. Choose a complex functional $f$ dominated by $p$ with $f(1)=p(1)$. The positive rank-one block formed from $B,C\in N$ has entries $B^*B,B^*C,C^*B,C^*C$. Reciprocal rescaling gives
$$
                    |f(B^*C)|\le\|Bu\|\,\|Cv\| .
$$
It therefore defines a contraction from $\overline{Nv}$ to $\overline{Nu}$ with pairing $f(B^*C)$. This contraction intertwines $N$ by moving left multiplication to the other entry. Extending by zero on the reducing complement gives a contraction of $M$ attaining $f(1)$. This proves (4). If $u,v$ are unit vectors the infimum can be taken up to an additive $O(\epsilon)$ with $\epsilon\le X\le\epsilon^{-1}$, by spectral clipping at these two levels. The upward change of either of the two expectations is at most $\epsilon$.

## Proof of the compression estimate

By weak compactness of the image of the unit ball under compression and separation by trace-class functionals, it is enough to bound the excess over that ball on every functional of trace norm one supported in $Q_\lambda$. Write it as $\langle u,(\cdot\otimes1)v\rangle$ with unit $u,v$ on the amplification, both in the amplified energy interval. This follows by the singular decomposition with square roots of the singular values. Use (4) on the amplified algebra and choose $X$ as in its clipping assertion. Put $Y=X_a$ by averaging with a fixed rescaled **even** probability density.

We have $Y^{-1}\le (X^{-1})_a$ by averaging the positive blocks in the proof of (4). For either endpoint vector the change of its expectation under the averaging of $X$ or $X^{-1}$ costs at most $C(a\lambda)^2/\epsilon$ by Taylor expansion of the two translated cut-off vectors. Therefore
$$
  \tfrac12(\langle u,Yu\rangle+\langle v,Y^{-1}v\rangle)
       \le \sup_{B\in M_1}|\langle u,Bv\rangle|
                        + C\big(\epsilon+(a\lambda)^2/\epsilon\big) ,
$$
where $M_1$ denotes the amplified original unit ball. In particular $\|Y^{-1/2}v\|$ is bounded by a numerical constant when $a\lambda\le\epsilon\le1$. Write $W$ for the amplified history. By (3),
$$
       \|[W,Y^{1/2}]\|
                   \le (2\sqrt\epsilon)^{-1}\|[W,Y]\|
                   \le C h/(a\epsilon^{3/2}).
$$
For the first inequality solve $Y^{1/2}D+D Y^{1/2}=[W,Y]$ by integration against the two decaying exponential factors. In the pairing with $W$ insert $Y^{1/2}Y^{-1/2}$ at the right and move the first factor across. The contractive term costs at most the preceding half sum, and the commutator term at most $C h/(a\epsilon^{3/2})$. Take
$$
          \epsilon=\big(h(\lambda+1/g)\big)^{2/7},
                          \qquad a=\epsilon/(8(\lambda+1/g)).
$$
This proves the required dual bound when $\epsilon\le1$ and the larger case is immediate. The separation argument gives (2) with a single contraction. The argument at an initial table matrix level uses another Hilbert amplification for the trace-class functional, with the constant coefficient algebra included in $M$.

## A common approximation on inputs, including the adjoint

Taking $\lambda=1/\sqrt{h g}$ in (2) and averaging both operators by the same smooth real time density of width $\rho\le g/4$ gives, for every fixed integer $j>0$,
$$
 \|(W_D-B)_\rho Q_{\lambda/2}\|+
       \|(W_D^*-B^*)_\rho Q_{\lambda/2}\|
       \le C(h/g)^{1/7}+C_j(\rho\lambda)^{-j}.                   \tag{5}
$$
Indeed keep the compression supplied by (2) on the output up to $\lambda$. Higher outputs require energy transfer at least $\lambda/2$. To see the operator norm bound without summing spectral entries, approximate the averaging density in first norm by convolution with a Schwartz approximate identity of frequency support $(-\lambda/3,\lambda/3)$, equal to one near zero in Fourier variables. All nonconstant moments of its kernel vanish, so Taylor integration gives the indicated first-norm error. The retained convolution has zero transfer between the indicated bands by spectral resolution. The local comparison operator after averaging belongs to the join of the real time translates of $\mathcal N$ through $\rho$. For example $\rho=g(h/g)^{1/4}$ gives vanishing error as $h/g\to0$ under (1). This uses a single operation for the two actions on a growing input space when $\lambda\to\infty$.

For a real table one can remove the final smoothing on the **history** side at a cost controlled by the observation's own time differences. For a common displacement $r$ in ordinary Euclidean time put $Z_D$ for the scalar reading of the history and $b=W_D1$. If $u>0$ then $b$ is its prediction at the first row, and the prediction of the history shifted forward by $u$ at that same row is $T_u b$. Hence
$$
            \|(1-T_u)b\|\le \|Z_D-\tau_u Z_D\|_{2,\nu}.
$$
The same assertion holds for the reversed history at its first row. Use $|1-e^{itE}|\le C(1-e^{-\rho E})$ for $|t|\le\rho$ in (5). In particular
$$
       \|W_D1-B_\rho1\|
          \le C\left(\|Z_D-\tau_\rho Z_D\|_{2,\nu}
                         +(h/g)^{1/7}\right)+C_j(\rho\lambda)^{-j}. \tag{6}
$$
All norms of ordinary observations in (6) are on the selected Wilson law. The calculation needs the genuine sharp representation of the elementary measurements. It does not presume that a raw spacetime event in a box is an observation of those measurements.

### Direct consequence for the two allowed regions

Take $\mathcal N=M_{R-d-g'}\vee M_{R+d+g'}'$ for $g'>0$, with $g'>2g$ and $R-d-g'>0$, and measurements on either side with the spare margin required at the start. Use one joint table, also when occupations on the two sides alternate in time. The Hermitian part of $B_\rho$ commutes with every admissible kernel at $(R,d)$. This follows from both memberships for the admissible input, since the time enlargement still has a positive clearance. For $a=A1$ of such a Hermitian input, $W_+=(W_D+W_D^*)/2$, it follows for example that
$$
  |\operatorname{Im}\langle a,W_+1\rangle|
    \le C\|a\|\left(\|Z_D-\tau_\rho Z_D\|_2+
        \|Z_{D^{\rm rev}}-\tau_\rho Z_{D^{\rm rev}}\|_2+
        (h/g)^{1/7}+C_j(\rho\lambda)^{-j}\right).
$$
The stronger statement here is (2) on **all** bounded-energy input and output pairs and (5) on one-sided actions. In particular for a sequence of such histories with $h/g\to0$ and the stated mesh control, every uniformly time-continuous limit of their first columns and adjoints is implemented on the vacuum by actual two-sided contractions at the indicated enlarged clearances. No equality of arbitrary admissible columns with such histories has been used.

## Removing the smallest time gap

For (2), (5) and (6) we can replace (1) by
$$
     \sum_{j=1}^m u_j\log(3h/u_j)\le c g,\qquad
                         (1+h^{-6})e^{-c_1 g/h}\le 1 .           \tag{7}
$$
This allows arbitrarily short additional gaps. For example $h\log(3m)\le c g$ suffices in the first inequality regardless of the smallest gap. We only use the commutator of an auxiliary operator on finite energy bands in this version.

### An incoming bound for an entire history

For every table of events $i$ of sharp readings in a fixed compact box over a bounded time interval, let $Y_i$ be the corresponding interval operators with that duration. Then for $0<s\le1$,
$$
                 \sum_i \|T_s Y_i v\|\le e^{C s^{-5}}\|v\| .      \tag{8}
$$
This also holds for adjoints and after any Hilbert amplification. To see this let $\|v_i\|\le1$ be arbitrary. Then
$$
      \left\|\sum_i Y_i^*T_s v_i\right\|^2
           \le \sum_{i,j}\|T_s Y_i Y_j^* T_s\| \le e^{C s^{-5}} .
$$
The operators $Y_iY_j^*$ use the histories in the two consecutive reflected intervals. Their pairs are exactly one partition of the combined history. There can be a shared time, where the projection factors are multiplied on the common sharp row. The commutation at that row and true multiplication keep precisely the joint indicators, with impossible events zero. Thus [the interval variation estimate (27)](../08-Currents-and-forces/YM4_Local_Current.md#a-whole-interval-of-measurements-between-two-heat-factors) applies to the entire sum. Pair with $v$ and choose the $v_i$ separately. The proof on the other end uses the other reflected order. Tensoring with an identity does not change any sandwich norm. This is why no minimum gap within the history is needed in (8).

### Moving the insertion in the interior of the interval

Use an arbitrary norm-differentiable $X$ for which all $\alpha_r X$ commute with the labels at $|r|<g/2$. Write $\dot X$ for the real derivation. For $M=h^{-3}$, under (7) we have
$$
                    \|Q_M[W_D,X]Q_M\|\le C h\|\dot X\| .          \tag{9}
$$
In the strip proof of (3) use external unit vectors in $Q_M$ and independent upper lengths $z_j$ in place of $i u_j$. In the interval whose preceding and following cumulative lengths are $l,l+z_j$, insert $U(t-l)XU(l+z_j-t)$. For $\operatorname{Im}t<0$ use $U(t)X U(-t)W_D(\mathbf z)$ and for $\operatorname{Im}t>\operatorname{Im}l_*$ use
$W_D(\mathbf z)U(t-l_*)X U(l_*-t)$, where $l_*=\sum z_j$. The inverse powers in these two outer expressions act on the external bounded-energy vectors only. The functions glue by real commutation, for $|t|+\sum |z_j|<c' g$. On holomorphic curves this follows directly from the continuous pieces by Morera across the finitely many level interfaces. Their real-time derivative uses $\dot X$ in place of $X$. Indeed one can differentiate the real translation of the middle factor before continuing. The derivative has the same commutation in the open interval.

For clarity, [the deformation (30)–(32)](../08-Currents-and-forces/YM4_Local_Current.md#a-bound-using-the-entropy-of-the-time-intervals) works here in **operator norm** on $W_D(\mathbf z)$. When only one gap is changed, use (8) on the suffix with the other labels integrated on the prefix at fixed suffix, of norm at most one. For several designated complex gaps, group the unchanged subintervals into whole history labels. Use (8) for the last group on the incoming vector, reserve part of each adjacent heat for the intervening sums in (27), and sum the first label against the fixed other indices at cost one. This gives (31) there. The cosine interpolation proving (32) gives exactly the same bound with arbitrary unit vectors at both ends. For a matrix table the argument sums the first block as a matrix contraction, using the amplified (8) at the last end.

Use the lengths $z_j(w)$ and logarithmic displacement of that proof, with external insertion position
$$
            t=r_0+A\sum_j u_j
                \log\frac{1+u_j/h+w}{1+u_j/h-w}
                         +\alpha\sum_j z_j(w),\qquad 0\le\alpha\le1 .
$$
At the centre this is $r_0+i\alpha h$. On one pair of edges the insertion is outside the last level, on the other outside the first level, by the inequalities after (32) there. The whole curve lies within the commutation margins by (7). Both end-vector estimates cost at most $\exp(C M g)$ over the history bound. The seventh-power suppressor gives a bound $C\|\dot X\|\exp(C M g+C h^{-6})$ throughout the rectangle of real widths $|r_0|\le c'' g$, $0\le\operatorname{Im}t\le h$. On its two horizontal boundaries at the original gaps the exact norm bound is $\|\dot X\|$. The harmonic measure of the vertical sides on the central segment is at most $C e^{-c_2g/h}$ and $M g\le h^{-3}$. This proves (9) by interpolation and integration, choosing the constants in (7) sufficiently small.

### Back to the dual formula

In the proof of (2) take $X=Y^{1/2}$ in (9), where $Y$ is the positive average in the dual argument. The spectrum is in $[\epsilon,\epsilon^{-1}]$ and
$$
       \|\dot X\|\le C/(a\epsilon^{3/2}),\qquad
       \|\partial_t\alpha_t(Y^{-1/2})|_{t=0}\|
                                      \le C/(a\epsilon^{5/2}).
$$
Use the exponential solution for the derivative of the square root, then differentiate its inverse. Only the vector $Y^{-1/2}v$ at the right of the commutator need be truncated, since the left one already lies in $Q_\lambda$. Its norm tail is at most
$$
      M^{-1}\left(\lambda/\sqrt\epsilon+C/(a\epsilon^{5/2})\right).
$$
Multiplication by the crude commutator norm $2/\sqrt\epsilon$ makes this at most $C(h^2/\epsilon^4)$ for the original choice of $a$, using $h(\lambda+1/g)\le1$. This is $O(\epsilon)$ since $\epsilon\ge h^{2/7}$. Thus (9) gives the same dual bound as before. This proves (2) under (7), and hence (5) and (6). At a fixed window it also applies to limits of finite observations whenever (7) holds over the finite subsets, by conditional approximation in the selected probability and weak compactness of the local unit ball.
