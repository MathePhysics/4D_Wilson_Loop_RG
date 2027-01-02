# One event on a time slice and one plaquette away from a cut

28 December 2026 · A correlation inequality for the Wilson law

**Proposal (S).** Compare one reflected two-point function with the change in the action when two identical cylinders are closed in the two possible ways. Use the response over one RG step. The conjecture below needs neither a prescribed sign nor a lower bound on the response at each intervening coupling. I have not proved the inequality for pure $SU(2)$.

The comparison can be made by a bare shift or directly on two lattices at the same coupling. The direct version only uses the [native cube pressure bounds](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3475) from the project, in addition to the elementary properties of Wilson transfer. The sign of the scale change follows from continuity and the small-box limit. The [half-translation argument](HALF_TRANSLATIONS.md) verifies the proposed bound once the half-period purity reaches $0.856$. The unresolved part is getting to that range.

A [different version](WILSON_CORRELATION_INEQUALITY.md) uses the fixed-volume inputs and the coupling window, at the cost of testing whole probability tables and prescribing a sign.

## 1. Statement in terms of correlations

Fix an even time period $n=N/2$ and a periodic spatial lattice of side $N$, with $4\mid N$. Write $S=\sum_p(1-s_p)$ with $s_p$ the normalised real plaquette trace and Wilson weight $e^{-bS}$.

**Slice event.** On the ordinary short torus choose a gauge-invariant event $E$ determined by the spatial links on a single time slice. Use the same event on the opposite slice. Set
$$
 c_E(b)=\operatorname{Cov}_{n,b}
       (\mathbf1_E(U_0),\mathbf1_E(U_{n/2})).
$$
The event is allowed to change with the cutoff and the spatial size. There is no sum over events.

**Closure experiment.** Take two cylinders of length $n$. Sum the two Wilson integrals with the same product Haar measure and the same bare coefficient. In one, close each cylinder on itself. In the other, join them into a circle of length $2n$. Let $I$ be the indicator of the joined choice. Normalise the sum once, so that the two probabilities are proportional to the two masses. Denote the law by $\nu_b$. Take a plaquette strictly inside the first cylinder, with its plane averaged over the six possibilities, and put $Y=1-s_p$. The plaquette may be placed halfway along that cylinder.

Use the tuned bare coefficients $\beta_K$ at spacings $a_K=uL^{-K}$. For a fixed physical spatial side $R$, $N a_K\to R$. One can use the dense compatible sizes $R/u\in4\mathbb Z[1/L]$ with $N=R/a_K$. Let $\gamma>0$ be the change of logarithmic length per unit bare shift in [(68an.267)](LATTICE_MASS_GAP.md#L8831). Set $M=2$, $\Delta=(\log 2)/\gamma$. This uses the real-shift version of the project RG comparison. Alternatively one may take an ordinary blocking factor $M=L^h$ and its decrement $\Delta=(\log M)/\gamma$ throughout.

For every such $R>0$ and every $E$, I propose
$$
 \boxed{\displaystyle
     c_E(\beta_K)^2
       \ \le\ C(R)
        \left|\,6N^4\int_{\beta_K-\Delta}^{\beta_K}
                  \operatorname{Cov}_{\nu_b}(I,Y)\,db\,\right|
               +o_R(1).
 }\tag{S}
$$
The error must vanish at fixed $R$ uniformly in $E$. The positive $C(R)$ is locally bounded on $0<R<\infty$ and obeys
$$
       C(R)\le C_*(1+\log(R/u)) \qquad(R\ge u).
$$
There is no uniformity requirement as $R\downarrow0$. The absolute value is **outside** the integral. Taking it inside would lose the following deduction.

The indicator can be replaced by a bounded function of the closing faces. Integrate the links across the cut in the two possible completions and write the positive resulting weights as $W_0,W_1$. Conditional on the interiors, the mean of $I$ is $W_1/(W_0+W_1)$. This substitution in the covariance is exact since $Y$ lies inside. The right side thus tests the sensitivity of a local plaquette to a distant closure.

## 2. What the response measures

Write $Z_l=\operatorname{Tr}T^l$ for the ordinary Wilson integral and put
$$
        r=\frac{Z_{2n}}{Z_n^2},\qquad
        q=\nu_b(I=1)=\frac{r}{1+r}.
$$
Each closure has $6N^4$ plaquettes. Conditional on the closure, the mean of the full action is $6N^4$ times the mean of $Y$ by translation symmetry and averaging over planes. Thus
$$
 -\partial_b q=6N^4\operatorname{Cov}_{\nu_b}(I,Y)
       =6N^4q(1-q)\big(\langle\bar s\rangle_n-
                                \langle\bar s\rangle_{2n}\big).  \tag{1}
$$
The integrated response is $q(\beta_K-\Delta)-q(\beta_K)$. The factor $q(1-q)$ is essential. In particular a positive plaquette difference by itself would not be enough. An absolute response bounded below amounts to ruling out a stationary value of the closure probability over one scale step.

**Direct comparison at the same coupling.** Write $q_N$ for the joined probability on spatial side $N$, and $C_N(b)=\operatorname{Cov}_{\nu_b}(I,Y)$ there. Since $q_N(0)=1/2$ for every $N$, the following expression can be used in place of the response inside the absolute value in (S):
$$
 6N^4\int_0^{\beta_K}\big(C_N(b)-16C_{2N}(b)\big)\,db
                   =q_{2N}(\beta_K)-q_N(\beta_K).                \tag{1a}
$$
This formulation needs no comparison between an RG step and a shift of the bare coefficient. It also applies if the doubled geometry is evaluated directly. In either version the response has a finite limit on any common extraction. The comparison of the two versions uses (68an.287) at just one bare shift.

## 3. An individual event detects a thermal level

Let $p_0\ge p_1\ge\cdots$ be the probabilities for $T^n/Z_n$, including multiplicities. At each finite cutoff,
$$
                       \sup_E c_E(b)\ge p_1/8 .                  \tag{2}
$$
Indeed take real orthonormal transfer eigenfunctions $\psi_i$. The positive-eigenvalue space consists of gauge-invariant functions. For $f=\mathbf1_E$ let $f_{ij}=\langle\psi_i,f\psi_j\rangle$. Expansion of the two-insertion trace gives
$$
 c_E=\operatorname{Var}_{p}(f_{ii})+
                  \sum_{i\ne j}\sqrt{p_i p_j}\,|f_{ij}|^2 .
$$
Put $a=\int|\psi_0\psi_1|$. If $a\ge1/2$, choose $E=\{\psi_0\psi_1>0\}$. Orthogonality gives $f_{01}=a/2$, so $c_E\ge\sqrt{p_0p_1}/8$. If $a<1/2$, take $E=\{\psi_0^2>\psi_1^2\}$. Then $f_{00}-f_{11}=\tfrac12\int|\psi_0^2-\psi_1^2|\ge1-a>1/2$. Minimising the two diagonal contributions about their common mean gives $c_E\ge p_0 p_1/(4(p_0+p_1))\ge p_1/8$. These choices establish the implication of a uniform inequality. They are not required as input to (S).

An upper bound for a single event need not control the total excited weight on an isolated box, as shown by [a product of weak sign correlations](COLOUR_FACE_CORRELATION.md#L207). The bound at an earlier scale in §5 is what excludes dilution over increasingly many states.

## 4. Why no sign is required

On a common continuum rectangular extraction write $r(R)$ for the purity at time $R/2$ on spatial side $R$ and $q(R)=r(R)/(1+r(R))$. In particular $r(R)$ uses **twice** the time of $r_0(R/4)$. Use the following inputs from the working manuscripts.

* Ordinary thermal traces in vacuum units at every fixed positive time are finite, with local bounds on compact ranges of sizes. The pressure differences are continuous in the lengths by [(68an.270)](LATTICE_MASS_GAP.md#L8898). The same inputs give positive discrete weights with integer multiplicities by the shorter-time bound.
* The integrated response in (1) converges to $q(MR)-q(R)$. For (1a) this follows at once with $M=2$. For the bare shift at $M=2$ use the fixed shift $-\Delta$ in [(68an.287)](LATTICE_MASS_GAP.md#L9180). For an ordinary blocking factor use [(68an.268)](LATTICE_MASS_GAP.md#L8839) with the same alignment. Start the smaller box at $\beta_K-\Delta$ and the $M$-times larger box at $\beta_K$. Rounding to the common stop and then removing the rounding gives the stated comparison. No derivative of the RG map is used.
* $q(R)$ has limit inferior zero as $R\downarrow0$. The [native pressure divergence](../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3475) and the comparison in [(68an.165)](LATTICE_MASS_GAP.md#L6800) imply this. A direct argument is given in §5.

Here are details of the compactness input for the direct version. On a compact length range, enlarge it slightly and bracket all lengths by two native sides differing by a power of $L^2$. Subtract the pressure of the larger cube from all pressures at that cutoff. Monotonicity in each length and the fixed-size part of the native pressure bound, summed through the finitely many intervening steps, bound the subtracted log masses above and below. Separate convexity of the log mass on the lattice follows by transfer. Secants on the enlarged range give a common local modulus in every coordinate. Extracting on countably many lengths and then extending by continuity produces all the ordinary ratios on the same subsequence. A trace in vacuum units at time $t$ has log at most $2\log Z_t-\log Z_{2t}$ on its section. To see convergence, approximate its log by $\log Z_t-m^{-1}\log Z_{mt}$, whose error is at most $m^{-1}\log F(t)$ for $m\ge1$. These arguments give bounds independent of the extraction and permit rounding of the spatial counts to multiples of four.

Suppose first that the desired estimate never holds on this extraction. Then $q(R)<1/2$ at every $R$. Indeed a pure trace has no excited weights and would also give purity one at a quarter period. We have $q(R)>0$ by finiteness of the heat trace.

On every compact interval of $R>0$ the second probability is bounded away from zero. To see this write $F_R$ for the trace in vacuum units and $v_i=e^{-(R/4)E_i}$ with $E_0=0$. Since $r(R)\ge F_R(R/2)^{-2}$, the hypothesis $r(R)\le1-\delta$ gives
$$
 F_R(R/2)-1=\sum_{i>0} v_i^2\ge(1-\delta)^{-1/2}-1.
$$
If $F_R(R/4)\le B$, then the sum on the left is at most $v_1 B$, so
$$
            p_1=\frac{v_1^2}{F_R(R/2)}
               \ge \frac{((1-\delta)^{-1/2}-1)^2}{B^3}.         \tag{3}
$$
The same argument before passage to the limit gives the corresponding lower limit. On a compact interval continuity supplies a common $\delta>0$ and the shorter-time bound supplies $B$.

Equations (2), (3) and (S) now imply that $|q(MR)-q(R)|$ is bounded below by a positive number on each compact interval, first at compatible sizes and then everywhere by continuity. The difference therefore has one sign on the entire positive axis. A negative sign would imply $q(R)\ge\min_{[u,Mu]} q>0$ for $0<R<u$, by repeatedly multiplying $R$ by $M$. This contradicts the ultraviolet input. Thus
$$
                  q(MR)>q(R)\qquad(R>0).                        \tag{4}
$$

## 5. Preventing dilution and closing the implication

Here are the two elementary pressure comparisons needed above. Let $p$ be the log mass per physical four-volume after subtraction of the infinite-volume pressure and write $J_c(s)=s^4 p(s,s,s,s)$. Put $D(s)=-\log r(s)$. Then
$$
         J_c(s)\le15 D(s),\qquad
         \log F_R(R/4)\le64 D(R/2).                             \tag{5}
$$
For the first inequality lengthen the sides from $s$ to a common large length in succession. At fixed transverse lengths the pressure drop on lengthening from $s$ to infinity is at most the drop from $s/2$ to $s$ because the log trace in vacuum units is nonnegative and decreasing. If the drop so far multiplied by $s^4$ is $d$, monotonicity in the other lengths bounds the next drop in these units by $D(s)+d$. Four steps and the large-length limit give $15D(s)$ as in [(235)](CONTINUUM_BUBBLE.md#L4110). For the second bound put $s=R/2$. The vacuum multiplier is at least one in bulk units. Pressure monotonicity gives
$$
 \log F_R(R/4)\le J(s/2,2s,2s,2s)
       \le8J(s/2,s,s,s)=4(D(s)+J_c(s)).
$$
The first argument also applies at finite cutoff with the pressure of any sufficiently large cube as the final pressure. Taking the final side to be $L^2s$ bounds the native pressure drop by $15D(s)$. If $D(s)$ stayed bounded as $s\downarrow0$ on the native sequence, diagonal approximation there would contradict the stated native divergence. The ordinary rectangular modulus permits compatible approximations whenever required.

By (4) there is a positive lower bound on $q(R)$ for $R\ge u$, obtained from the compact interval $[u,Mu]$. Hence $D$ stays bounded above in that range. By (5) a **common** $B$ in (3) is available for $R\ge2u$.

If the target failed, then by the [half-translation estimate](HALF_TRANSLATIONS.md) we would have $F_R(R/2)-1>0.0854$ at every side $R$. In particular $p_1\ge0.0854^2/B^3$ for all $R\ge2u$. Now (2), (S) and the positive sign in (4) give
$$
    q(MR)-q(R)\ \ge\
       \frac{0.0854^4}{64 B^6 C_*(1+\log(R/u))}.
$$
The sum along $R=R_0 M^j$ diverges. This contradicts $q\le1/2$ and proves the implication to $r_0(t)\ge0.81$ at a finite size. The constants can be very small. No physical estimate of the required box size is claimed.

For $M=2$ there is also a partial verification of the conjecture itself. At any size with $r(R)\ge0.856$, [(T8)](HALF_TRANSLATIONS.md) gives (S) with $C(R)=2000$ and a uniformly vanishing error, using the scale comparison in §4. The finite-lattice bound compares the sizes directly. The error only replaces the doubled size by its coupling shift, independently of the event. This covers the region *after* the main difficulty. It does not supply an initial box.

The numerical threshold from the half translations is optional. Without it, (4) implies that $q(R_0M^j)$ has a limit. If the limit is below $1/2$, (3) with some fixed $\delta>0$ gives the same contradiction. If the limit equals $1/2$, then $D(R_0M^j)\to0$ and (5) at twice the side gives the requested purity. In the latter argument one uses (S) on compatible sizes or extends the bound on compact intervals by continuity as in §4.

## 6. A uniform consequence for doubling

In fact, for $M=2$, (S) or its direct version (1a) gives a common physical size beyond which the full transfer has a positive lower spectral edge above its first state. This refinement uses [(T6)–(T8)](HALF_TRANSLATIONS.md). The assumption in §4 that the target fails can be dropped.

Indeed (2), (3) and the local bounds for $C(R)$ show that a zero of $q(2R)-q(R)$ requires $r(R)=1$. In a neighbourhood of every such zero we have $r>0.856$, where (T7) gives $q(2R)\ge q(R)$. Thus the open set on which the difference is negative has no boundary point in $(0,\infty)$. It cannot be the whole axis by the ultraviolet input. This proves $q(2R)\ge q(R)$ everywhere, including the possibility of equality at purity one.

Fix $D_*$ bounding $D$ on $[u,2u]$ for all extractions, available by the compactness estimate in §4. The same bound now holds for all $R\ge u$. Use $B=\exp(64D_*)$ in (3) for $R\ge2u$. When $r(R)<0.856$, the numerator before squaring in (3) is at least $0.08$. Consequently the increment in (4) is at least $a/(1+\log(R/u))$, where $a=0.08^4/(64B^6 C_*)$. These estimates apply off the dense set too, by continuity and the strict inequality $r(R)<0.856$.

Choose an integer $J$ with
$$
        a\sum_{j=0}^{J-1}\frac1{1+\log4+j\log2}>\frac12.
$$
Starting at any $R_0\in[2u,4u]$, the threshold $0.856$ must be reached by $2^J R_0$, and it persists there by monotonicity under doubling. Hence for $R_\star=2^{J+1}u$ it holds throughout $[R_\star,\infty)$ for all extractions. By (T6), for $\lambda=\log(0.0854/0.0813)>0$,
$$
 s_R=F_R(R/2)-1\le0.0854\,e^\lambda
       \exp\left(-\frac{\lambda R}{2R_\star}\right)
                 \qquad(R\ge R_\star).
$$
To check the exponent, start in $[R_\star,2R_\star)$ and double $k$ times. The bound for $s_R/0.0854$ is $\exp[-\lambda(2^k-1)]$ and $2^k\ge R/(2R_\star)$. Since $0.0854e^\lambda<1$, the first excited energy where the spectrum exists obeys $m_R\ge\lambda/R_\star$. In particular the estimate applies to the native spatial periods in [the finite-volume manuscript](FINITE_VOLUME_MASS_GAP.tex#L57). The quarter-period purity exceeds $0.82$ for $R\ge32 R_\star$ by (T1) in its version starting from $s_R\le0.0854$. These conclusions are conditional, and $C_*$ is unknown.

## 7. Abelian obstruction and the open issue

At fixed $R$ both $\beta_K$ and $\beta_K-\Delta$ grow at least as $c_0\log N$. For compact $U(1)$ the [Wilson flux calculation](U1_WILSON_FLUX.md) makes $q$ tend to zero at both endpoints, including the two sizes in (1a). Thus the right side of (S) vanishes. But the [spatial observable $W_i$](U1_WILSON_FLUX.md#L234) has modulus one with probability tending to one, uniform phase there by the exact electric shifts, and mean square difference between opposite slices tending to zero. Take $E=\{\operatorname{Re} W_i>0\}$. Its probability tends to $1/2$ and the opposite signs disagree with probability tending to zero, by first excluding a small neighbourhood of the imaginary axis. Hence $c_E\to1/4$ and its square tends to $1/16$. **The same inequality therefore fails for the Abelian Wilson action**, without inserting a vanishing group factor into (S).

For $SU(2)$ the open issue is a quantitative comparison of the ability to predict a slice event with the sensitivity of a remote plaquette to joining the two cylinders. The closure covariance has an exact thermodynamic interpretation. The inequality rules out a scale step with unchanged closure probability and a detectable event. Its magnitude in the intermediate regime remains conjectural.
