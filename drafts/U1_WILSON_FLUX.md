# Electric flux and purity for the compact Abelian Wilson action

28 December 2026 · Proof draft for the Abelian test of [the correlation inequalities](COLOUR_FACE_CORRELATION.md)

## Result and regime of the estimate

Take the periodic four-dimensional compact $U(1)$ Wilson law on a torus of sides $(n,N,N,N)$, with $n/N$ bounded above and bounded away from zero. Use product Haar probability on links $A_e\in\mathbb R/2\pi\mathbb Z$, the oriented plaquette angles $\theta_p=(dA)_p\bmod 2\pi$ in $(-\pi,\pi]$, and the density proportional to
$$
       \prod_p w_b(\theta_p),\qquad w_b(t)=\exp[b(\cos t-1)].
$$
There is one plaquette for each site and each of the six ordered choices $\mu<\nu$. Write $V=nN^3$ and $Z_n$ for the mass. Assume
$$
                    N\longrightarrow\infty,\qquad
                    b\ge c_0\log N,\qquad c_0>0.                 \tag{A1}
$$
The constant $c_0$ can be arbitrarily small but is fixed. This tests the growth of the bare coefficient along the non-Abelian tuning at fixed physical size. It makes no assertion about the limit at **fixed** $b$.

Let $k$ be the integer electric flux in spatial direction one under the thermal law of the transfer at time $n$. Equivalently $k$ is the character index for shifts of all direction-one links on a spatial slice by $\alpha/N$. On gauge-invariant states a shift by $2\pi/N$ is a gauge transformation. I obtain
$$
 k\sqrt{\frac{n}{bN}}\ \Longrightarrow\ {\cal N}(0,1),
 \qquad \frac{Z_{2n}}{Z_n^2}\longrightarrow0.                    \tag{A2}
$$
For even $n$, the distance $d_{n,N}$ of the joint law of the opposite spatial slices from the product of its marginals tends to **one**. In particular the Abelian failure of the proposed inequalities persists even with an additive error tending to zero. Sections 5–6 give a single gauge-invariant measurement on each slice with correlation tending to one, and the quantitative upper bound
$$
        \frac{Z_{2n}}{Z_n^2}\le
           (1+o(1))\left(\frac{n}{4\pi bN}\right)^{3/2}.
$$
This constant is for the collision probability of the three electric fluxes. Other degrees of freedom may decrease the full purity.

The issue in (A1) is that the total number of plaquettes with a large angle need not tend to zero. We use a local correction and estimate the **variance of its sum**. The large constants below can depend on $c_0$.

## 1. An odd local function on a Wilson torus

The integer Fourier coefficients of $w_b$ are denoted by $u_b(k)$. They are positive by the two exponential series in $e^{it}$ and $e^{-it}$. Set
$$
 \phi_b(k)=-\log(u_b(k)/u_b(0)),\qquad
 \psi_b(x)=\int_0^{|x|}\operatorname{arsinh}(v/b)\,dv .
$$
For $b\ge1$ we use
$$
 \psi_b(k)\le\phi_b(k)\le8\psi_b(k),\quad
 u_b(0)\asymp b^{-1/2},\quad
 \sum_{k\in\mathbb Z}e^{-\phi_b(k)/4}\le C\sqrt b .               \tag{A3}
$$
For the lower bound shift the Fourier contour by $-i\operatorname{arsinh}(k/b)$. Taking absolute values bounds the coefficient by $e^{-\psi_b(k)}u_{\sqrt{b^2+k^2}}(0)$. The last factor is at most $u_b(0)$. For the upper bound the coefficients decrease for $k\ge0$. Indeed approximate $e^{b\cos t}$ by $(1+b\cos(t)/m)^m$ for $m\to\infty$. The coefficients of the base are symmetric unimodal for large $m$, and convolution preserves this by writing each sequence as a positive combination of centred interval indicators. Integration by parts gives $u_b(k-1)-u_b(k+1)=2ku_b(k)/b$. Hence $\phi_b(k)\le k\log(1+2k/b)$ for $k\ge0$, whereas $\psi_b(k)\ge(k/2)\log(1+k/(2b))$. This proves the comparison. The remaining estimates follow from $1-\cos t\asymp t^2$ on $[-\pi,\pi]$ and $\psi_b(k)\ge c\min(k^2/b,|k|)$. The even convex function $\psi_b$ satisfies $\psi_b(\lambda x)\le\lambda^2\psi_b(x)$ for $\lambda\ge1$ by concavity of $\operatorname{arsinh}$ on the positive axis.

**Variance estimate.** Fix a cube $A=[-a,a]^4$ of the unit grid, with its internal links and plaquettes. Write $S_A=\sum_{p\subset A}(1-\cos\theta_p)$. For each translate let $h_z$ be a real gauge-invariant function of the links there, odd under $A_e\mapsto-A_e$ almost everywhere. It can depend on $b$. Suppose $|h_z|\exp(-bS_{A+z}/2)\le\epsilon_b$. Then, for some finite exponent $P$ depending only on $a$, on all sufficiently large tori,
$$
 \mathbb E\left|\sum_z t_z h_z\right|^2
        \le C_a b^P\epsilon_b^2\sum_z |t_z|^2.                  \tag{A4}
$$
Here $t_z$ are real. We give the proof since discarding the signs of the separate correlations would lose a factor of volume.

### 1.1 Filling the currents at a cut

For a real or integer chain write $\Psi(B)=\sum_e\psi_b(B_e)$, with the sum over cells in its degree. In a cube $D_s=[-s,s]^4$, every integer one-cycle $J$ on the boundary has an integer two-chain $H$ inside the cube satisfying
$$
       \partial H=J,\qquad
       \Psi(H)\le C s\,\Psi(J)+C s^4/b .                       \tag{A5}
$$
The constants in (A5) are independent of $s$. To see this, first use a real linear filling with absolute column sums at most $Cs$ and absolute row sums at most $C$ in the bases of oriented edges and plaquettes.

Choose a grid point $w$ uniformly in $D_{\lfloor s/2\rfloor}$. Move a boundary vertex $v$ at step $l=0,\ldots,s$ to the coordinatewise rounded point
$$
          f_l(v)=\operatorname{round}((1-l/s)v+(l/s)w).
$$
Use a fixed tie convention. Adjacent vertices map to equal or adjacent vertices. Connect successive images of each vertex by a coordinate path of bounded length in fixed axis order. For each boundary edge the two images at $l,l+1$ and the two connecting paths form a closed path in a cube of bounded size. Fill by a bounded number of plaquettes in its coordinate bounding box, choosing the opposite filling for the reversed edge. Such a filling follows by commuting successive coordinate steps and cancelling inverse steps, or by coning to one corner in that bounded box. For a cycle the connecting paths cancel, and summing the fillings over the steps fills the original cycle. Each column has absolute sum at most $Cs$.

Average over $w$. If the plaquette based at $y$ occurs at step $l$ in the column of an edge starting at $v$, then $\|y-(1-l/s)v-(l/s)w\|_\infty\le C$. There are at most $C(l+1)^3$ possible boundary edges since $\|y-v\|_\infty\le C(l+1)$. For each such edge the fraction of admissible $w$ is at most $C/(l+1)^4$, by counting points in a cube of side $O(s/l)$ when $l>0$. Also
$$
 l/2-C\le s-\|y\|_\infty\le 3l/2+C .
$$
The sum of $1/(l+1)$ over allowed $l$ is bounded independently of $s,y$. This proves the claimed row bound. Jensen's inequality on each row, with the scaling bound for $\psi_b$, followed by the column bound proves the estimate $Cs\Psi(J)$ for the averaged real filling.

Subtract any one of the integer fillings before averaging from that real filling. The difference is a real two-cycle, hence the boundary of a real three-chain because the cube is contractible. Round the coefficients of the three-chain and add its boundary to the integer filling. At most four three-cells meet any plaquette, so the rounding changes each coefficient of the averaged filling by at most two. Convexity, $\psi_b(2)\le2/b$, and the scaling bound give (A5).

### 1.2 A Fourier bound in a fixed larger cube

Take $D=D_L$ with $L$ a sufficiently large fixed integer depending only on $a$. A boundary link lies in the boundary of the cube. Every plaquette incident to a nonboundary link lies in the cube. Write $P$ for the number of plaquettes in $D$. Integrate the product of weights in $D$ over all nonboundary links. Denote the resulting boundary function by $M$ and its version with an insertion of $h=h_0$ by $M_h$. Their boundary Fourier coefficients are $m(J)$ and $m_h(J)$, supported on integer one-cycles $J$ on the boundary by gauge invariance. In particular
$$
 m(J)=u_b(0)^P\sum_{\partial q=J}e^{-\Phi(q)},\qquad
 \Phi(q)=\sum_p\phi_b(q_p).
$$
Here $q$ is an integer plaquette chain in $D$, and $J$ is extended by zero on the other links. Every such cycle bounds in $D$, so $m(J)>0$. The coefficients $m_h(J)$ are purely imaginary by oddness.

Expand only the $P_o$ plaquettes of $D$ outside the plaquette set of $A$. The remaining integrand $h e^{-bS_A}$ is bounded by $\epsilon_b$. Integration on all links outside $A$ gives
$$
 |m_h(J)|\le \epsilon_b u_b(0)^{P_o}
   \sum_{q:\,\partial q-J\ \mathrm{supported\ on\ links\ of}\ A} e^{-\Phi(q)} ,
                                                                    \tag{A6}
$$
where $q$ uses just the $P_o$ plaquettes.

For each $q$ in (A6) there is an integer $q'$ in $D$ with
$$
             \partial q'=J,\qquad
             \Phi(q')\le\tfrac32\Phi(q)+C_L.                    \tag{A7}
$$
For $a+1\le s<L$ keep only plaquettes of $q$ outside the plaquette set of $D_s$. The new boundary is $J+J_s$, where $J_s$ is a one-cycle on the boundary of $D_s$. Only plaquettes reaching radius exactly $s+1$ enter $J_s$. Bounded incidence and (A3) imply $\sum_s\Psi(J_s)\le C\Phi(q)$. There is therefore a cut with $s\Psi(J_s)\le C\Phi(q)/\sum_{l=a+1}^{L-1}(1/l)$. Subtract the filling (A5) of $J_s$ inside $D_s$. Its plaquettes and the retained plaquettes are disjoint. Taking $L$ large enough and using (A3) gives (A7). The constant in front of $s\Psi(J_s)$ in (A5) being independent of $s$ is important here.

Use the single term $q'$ in $m(J)$ separately for each summand of (A6). Every $q$ in that display determines $J$ uniquely. Consequently
$$
 \sum_J \frac{|m_h(J)|}{\sqrt{m(J)}}
 \le C_L\epsilon_b u_b(0)^{P_o-P/2}
         \left(\sum_k e^{-\phi_b(k)/4}\right)^{P_o}
 \le C_L\epsilon_b b^{P/4}.                                     \tag{A8}
$$
Nothing requires the fillings for different $q$ to be distinct.

### 1.3 Summation over separated blocks

Colour the translates with a bounded number of colours so that the larger cubes of one colour have disjoint vertex sets, also across the periodic boundary. It suffices by Cauchy–Schwarz to prove (A4) for one colour. After integrating all remaining links except the block boundaries, the outside weight is nonnegative with nonnegative Fourier coefficients. This follows by expanding every outside plaquette in its absolutely convergent positive Fourier series. In the partition sum the outside coefficients at $(-J_z)_z$ times $\prod_z m(J_z)$ thus give positive weights. Normalise these to a probability law $\nu$. Put $r_z(J)=m_{h_z}(J)/(i m(J))$, a real number. For distinct blocks
$$
       \mathbb E h_z h_w=-\mathbb E_\nu r_z(J_z)r_w(J_w).
$$
For a single block the outside coefficient, now including all other blocks, is bounded above by its zero coefficient since the outside weight is nonnegative. The latter times $m(0)$ is a lower bound on the full mass. Since $m(0)\ge u_b(0)^P$, (A8) yields
$$
 \mathbb E_\nu r_z^2\le\frac{1}{m(0)}
      \sum_J\frac{|m_{h_z}(J)|^2}{m(J)}\le C_L b^P\epsilon_b^2.
$$
Also $\mathbb E h_z^2\le\epsilon_b^2/m(0)$ by bounding its entire local integrand. The expansion of the square in (A4) now gives the diagonal sum $\sum_z t_z^2(\mathbb E h_z^2+\mathbb E_\nu r_z^2)$ minus the nonnegative $\mathbb E_\nu(\sum_z t_z r_z)^2$. This proves (A4).

## 2. Passing from sine to angle

For each fixed odd $l\ge1$ and real coefficients $t_p$,
$$
 \mathbb E\left(\sum_p t_p\sin^l\theta_p\right)^2
                       \le C_l b^{-l}\sum_p t_p^2.               \tag{A9}
$$
Here the Fourier argument of §1.3 uses a separate factor for each plaquette. There is no need to separate plaquettes since $\sin^l\theta_p$ is a function of the one variable of that factor. The dual law is the product of the $u_b(k_p)$ restricted to $\partial k=0$ and normalised. Put
$$
 z_l(k)=\widehat{w_b\sin^l}(k)/u_b(k).
$$
For two distinct plaquettes the expectation of the product is the dual expectation of $z_l(k_p)z_l(k_{p'})$. For odd $l$ these are products of purely imaginary factors. The same negative-square argument bounds the left side of (A9) by $\sum_p t_p^2(\mathbb E\sin^{2l}\theta_p+\mathbb E_{\rm dual}|z_l(k_p)|^2)$.

The sine satisfies a joint moment bound for every real array $v$,
$$
 \mathbb E\exp\left(\sum_p v_p\sin\theta_p\right)
            \le\exp\left(\frac1{2b}\sum_p v_p^2\right).         \tag{A10}
$$
Combine $b\cos\theta_p+v_p\sin\theta_p$ into a shifted cosine of amplitude $\sqrt{b^2+v_p^2}$. Removing the shifts can only increase the integral by positivity of the Fourier coefficients. The remaining integrand costs at most $\exp(\sum_p(\sqrt{b^2+v_p^2}-b))$ relative to the original one. This proves the bound for the sine moments. For an individual dual coefficient,
$$
 \mathbb E_{\rm dual} e^{s k_p}\le \exp\big(b(\cosh s-1)\big).
$$
Indeed replace $\theta_p$ by $\theta_p-is$ in its plaquette factor and bound the modulus. Taking $s=\pm b^{-1/2}$ bounds every fixed moment of $|k_p|/\sqrt b$. Finally $z_0=1$, $z_1=-ik/b$ and integration by parts yields
$$
 z_{l+1}(k)=-\frac{ik}{b}z_l(k)+
     \frac{l}{2b}\sum_{\pm}\frac{u_b(k\pm1)}{u_b(k)}z_{l-1}(k\pm1).
$$
The ratios are at most $1+2|k|/b$ by §1. Thus $|z_l(k)|\le C_l b^{-l/2}(1+|k|/\sqrt b)^l$. This completes (A9).

For any fixed orientation, with the sum over any subset of its translates,
$$
 \mathbb E\left(\sum_p(\theta_p-\sin\theta_p)\right)^2
                                      \le C V b^{-3}.           \tag{A11}
$$
To verify this take the Taylor polynomial of $\arcsin v$ through an odd degree $d$ and set $v=\sin\theta$. The nonlinear monomials satisfy (A9). The difference from $\theta$ is bounded by $C_d|\theta|^{d+2}$ on $[-\pi,\pi]$, by Taylor's theorem near zero and boundedness away from zero. Hence in (A4) for this difference we can take $\epsilon_b=C_d b^{-(d+2)/2}$. The exponent $P$ in (A4) depends only on the fixed support of a plaquette. Choose $d$ after $P$, with $d+2\ge P+3$. Cauchy–Schwarz for this fixed finite sum proves (A11).

## 3. Integer correction of the defects

Call a plaquette marked when $|\theta_p|\ge\pi/4$. For any specified $j$ distinct plaquettes the probability they are all marked is at most
$$
              \big(C\sqrt b\,e^{-b(1-\cos(\pi/4))}\big)^j.      \tag{A12}
$$
Delete those weights for the numerator, paying their pointwise bound. Keeping their zero Fourier coefficients in the denominator costs at most $u_b(0)^{-j}$ by positivity.

The integer three-cochain $M=d\theta/(2\pi)$ is closed. On the dual grid it is an integer one-cycle. Every edge of its support requires a mark on one of the six faces of the corresponding three-cell, and each marked face belongs to at most four three-cells. Join dual edges with a common endpoint. A component of size at least $m$ contains a connected set of $m$ edges requiring at least $m/4$ distinct marked plaquettes. There are at most $VC^m$ choices for such a set and the witnesses, by traversing a spanning tree and using bounded incidence. By (A1) and (A12) we can fix $m=m(c_0)$ so large that the probability of any such component tends to zero.

Each smaller component is separately a cycle and lifts into a box of bounded size on the dual grid for sufficiently large $N$. Fill it by an integer two-chain in that box. One explicit choice is a coordinate contraction to the low corner of its lifted bounding box, linear in the oriented coefficients for fixed support. This rule is independent of a common translation of the lift. Set contributions from larger components to zero. By duality this gives an integer two-cochain $c$ with $dc=M$ if all components are small. The sign of the duality is chosen accordingly.

Each $c_p$ is bounded in terms of $m$, odd almost everywhere, gauge invariant and local. Indeed any contributing component is within $O(m)$ of $p$, and a search from an edge stopping upon collecting $m$ edges decides whether to omit its component. A nonzero $c_p$ requires a mark in this fixed neighbourhood. Thus (A4) applies with $\epsilon_b\le C_m e^{-b(1-\cos(\pi/4))/2}$. It gives, for a fixed orientation and sufficiently large $b$,
$$
                  \mathbb E\left(\sum_p c_p\right)^2
                                  \le C_m V e^{-c b}.           \tag{A13}
$$
The finite power of $b$ in (A4) has been absorbed in the exponential. This estimate holds for the local rule on the whole probability space.

## 4. The harmonic part and the twisted trace

On the event with only small components the real form $\theta-2\pi c$ is closed and has periods in $2\pi\mathbb Z$. Integrality follows from cancellation of all link factors on a coordinate torus. Closure makes the period the same on all $N^2$ parallel $01$ tori. Put
$$
 Y=\sum_{p\parallel01}\sin\theta_p,\qquad X=\sqrt{b/V}\,Y.
$$
On this event the distance from $X$ to $2\pi N^2\sqrt{b/V}\,\mathbb Z$ is bounded by
$$
  \sqrt{b/V}\left(\left|\sum_{p\parallel01}(\theta_p-\sin\theta_p)\right|
                +2\pi\left|\sum_{p\parallel01} c_p\right|\right).
$$
By (A11) and (A13) this upper bound tends to zero in mean square. The exceptional probability tends to zero. The spacing $2\pi\sqrt{bN/n}$ diverges, while $X$ is tight by (A10). Hence $X\to0$ in probability. In addition $\mathbb E e^{vX}\le e^{v^2/2}$ for every real $v$.

Let $U_\alpha$ translate each spatial direction-one link angle by $\alpha/N$. This commutes with the transfer. On the gauge-invariant subspace $U_{2\pi}=1$. The ratio $\operatorname{Tr}(T^n U_\alpha)/Z_n$ is the characteristic function of the integer flux $k$. In the Wilson integral the shift occurs on the final time layer. Translating the spatial links on layer $j$ by $j\alpha/(nN)$ distributes it equally over all layers, leaving the other plaquettes unchanged. Up to the immaterial convention for the sign of $k$, with $\delta=\alpha/(nN)$ the characteristic function is
$$
 \mathbb E \exp\left(b(\cos\delta-1)
             \sum_{p\parallel01}\cos\theta_p-b\sin\delta\,Y\right).
$$
Set $\alpha=v\sqrt{n/(bN)}$. Then $\delta=v/\sqrt{bV}$. The mean of the cosines tends to one in probability by the one-plaquette version of (A12) at any fixed positive angle threshold. The exponent therefore tends to $-v^2/2$ in probability. Its exponential is uniformly integrable by (A10) since the cosine term is nonpositive and $\sqrt{bV}|\sin\delta|\le|v|$. This proves the Gaussian limit in (A2).

The largest individual flux probability tends to zero. Otherwise tightness yields a subsequence of rescaled atoms converging to a point with positive mass, contradicting the continuous limiting law. Every transfer probability $p_i$ in a simultaneous eigenbasis is bounded above by the probability of its flux class. Therefore $\sum_i p_i^2\le\max_i p_i\to0$, proving the purity assertion.

For even $n$ write $p(x,y)$ for the opposite-slice density and $p_1,p_2$ for its marginals. The integral kernel $\sqrt{p(x,y)}$ is $T^{n/2}/\sqrt{Z_n}$, of operator norm $\sqrt{\max_i p_i}$. Consequently
$$
  1-d_{n,N}\le\int\sqrt{p(x,y)p_1(x)p_2(y)}\,dx\,dy
           \le\sqrt{\max_i p_i}\longrightarrow0 .
$$
This completes the qualitative Abelian test. It uses the compact Wilson weight throughout, with no Gaussian replacement of the local field distribution.

## 5. A charged observable constructed on a single spatial slice

We give more detail on locality since the correction in §3 can use time links. Put $F=\theta-2\pi c$. With probability at least $1-C/b$ this is closed and all six periods vanish. Indeed the exceptional probability in §3 can be made $O(e^{-c b})$ by choosing $m$ sufficiently large. For each orientation the second moment of the sum of $F$ is at most $CV/b$ by (A10), (A11), (A13). A nonzero period for a closed $F$ gives a sum of modulus at least $cN^2$ since there are at least $cN^2$ parallel tori. Use Markov's inequality and the six orientations.

On this event there is a real lift $\widetilde A$ of all the link angles with $d\widetilde A=F$. In fact, for any representatives $A^0$ of the angles, $(dA^0-F)/(2\pi)$ is an integer two-cocycle of zero periods. The coordinate tori detect integer degree-two cohomology of the cubical torus, so this cocycle is the coboundary of an integer one-cochain. Subtract $2\pi$ times that one-cochain from $A^0$.

### The spatial correction

On the slice at time $s$, let $M^s=d_s\theta^s/(2\pi)$, computed with spatial links only. The superscript denotes restriction and $d_s$ is the spatial coboundary. These are integer point charges on the dual spatial lattice. They record the oriented crossings of the slice by the time edges of the dual cycles in §3.

Join nonzero spatial charges at distance at most $2m+4$ in the periodic maximum norm. A small dual component in §3 contributes total charge zero on every time slice. This follows by summing its divergence between two time slices, one of which can be taken disjoint from the component. Its crossings of the given slice all lie in a single spatial cluster by the distance bound. Hence every spatial cluster is neutral if all the spacetime components are small.

We use the following consequence of (A12). For each fixed range $D$, with probability $1-O(e^{-c b})$ every cluster of marked plaquettes joined at distance at most $D$ has bounded size. The proof is the connected-set count of §3 with the degree bound for that range. The size cutoff can be fixed first for the required $c_0$ and range. More generally, objects within fixed distance $r$ of a mark have bounded cluster sizes at any fixed joining range, provided only a bounded number of objects can use a given mark. Indeed adjacent objects have witnesses at distance at most their joining range plus $2r$. We need this assertion at only finitely many successive fixed ranges.

In particular the spatial clusters have size below a fixed $m_1$ outside such an event. In each neutral cluster of size below $m_1$, connect the charges by coordinate paths to the low corner of its lifted bounding box. The resulting integer dual flow, with its sign chosen appropriately, gives a spatial two-cochain $c^{[s]}$ with $d_sc^{[s]}=M^s$ when all clusters have been treated. Ignore nonneutral or oversized clusters. This rule only uses the spatial slice. Each coefficient is bounded, local, odd under inversion and vanishes without a nearby mark.

The difference $c^{[s]}-c^s$ is closed on the good event. Its spatial dual is then an integer one-cycle. Its support lies within a fixed distance of spacetime marks, since this holds for both terms. Applying the same cluster estimate once more shows that all its connected components have size below a fixed $m_2$, except with probability $O(e^{-c b})$. Fill each small closed component by the same rule as in §3, omitting the others even when the event fails. This gives a spatial one-cochain $a^{[s]}$ with
$$
              c^{[s]}-c^s=d_s a^{[s]}                            \tag{A14}
$$
on the good event. The comparison cochain $a^{[s]}$ may use nearby spacetime links. Its coefficients are bounded, odd, local and supported near marks, so for each spatial direction $i$,
$$
 \mathbb E\left|\sum_{\mathbf x}a^{[s]}_i(\mathbf x)\right|^2
                                      \le C N^3 e^{-c b}         \tag{A15}
$$
by (A4) with zero coefficients off the slice. All size tests here can be made by exploring a candidate component up to its fixed cutoff. Fillings at a fixed cell need only be sought within bounded distance. In particular (A15) is an unconditional estimate.

### The observable

Using only the spatial links choose a real lift $A^{[s]}$ of them satisfying $d_s A^{[s]}=\theta^s-2\pi c^{[s]}$ if one exists. Put
$$
 W_i(s)=\exp\left(\frac{i}{N^2}\sum_{\mathbf x}
                                  A^{[s]}_i(\mathbf x)\right)   \tag{A16}
$$
and put $W_i(s)=0$ if no such lift exists. A measurable choice can be made by enumerating the integer changes of a fixed set of representatives. Two such lifts differ by $2\pi$ times a closed integer one-cochain. Its integral on each parallel circle is the same integer, so the observable is independent of the choice. A gauge transformation adds a gradient of real vertex representatives, whose sum vanishes. A shift by $\alpha/N$ of the links in direction $i$ multiplies $W_i$ by $e^{i\alpha}$ and leaves the other two observables unchanged. These transformation laws hold also when no lift exists. In particular $\mathbb E W_i=0$.

On the good event we can use $\widetilde A^s-2\pi a^{[s]}$ for this lift by (A14). For slices $0,s$ the phase difference in (A16) therefore has the representative
$$
 \frac1{N^2}\sum_{\substack{0\le t<s\\p\parallel0i}} F_p
   -\frac{2\pi}{N^2}\sum_{\mathbf x}
                     \big(a_i^{[s]}(\mathbf x)-a_i^{[0]}(\mathbf x)\big).
$$
Here the first sum is over the slab, by telescoping the temporal difference of $\widetilde A_i$ and summing the spatial gradient of $\widetilde A_0$ to zero. The second moment of this expression is $O(1/b)$ by (A10), (A11), (A13), (A15) and $V=O(N^4)$. On the exceptional set the two observables have modulus at most one. Consequently
$$
 \operatorname{Re}\mathbb E\,\overline{W_i(0)}W_i(s)
                              \ge 1-C/b \qquad (0\le s<n).      \tag{A17}
$$
In particular the dependence in the Abelian example is already visible to a single pair of bounded functions. The functions use the whole spatial slice.

## 6. The electric sector probabilities

Let $p_{\mathbf k}$ denote the thermal probability of the joint electric flux $\mathbf k\in\mathbb Z^3$. The proof in §4 applies with a simultaneous twist in the three $0i$ planes. The exponents add and (A10) gives joint uniform integrability by the sum of the squared coefficients. Thus with $\lambda=\sqrt{n/(bN)}$ the law of $\lambda\mathbf k$ converges to the standard normal law in three dimensions.

For even $n$ the correlation at $s=n/2$ in (A17) equals $\operatorname{Tr}(\sqrt\rho\,W_i^*\sqrt\rho\,W_i)$, with $\rho=T^n/Z_n$ and $W_i$ acting by multiplication. It shifts flux by one unit in direction $i$, up to the common sign convention. In each block, Hilbert–Schmidt Cauchy–Schwarz and $\|W_i\|\le1$ bound its contribution by $\sqrt{p_{\mathbf k}p_{\mathbf k+\mathbf e_i}}$. For $v_{\mathbf k}=\sqrt{p_{\mathbf k}}$ this gives
$$
 \sum_{\mathbf k,i}|v_{\mathbf k+\mathbf e_i}-v_{\mathbf k}|^2
                          \le C/b,\qquad \|v\|_2=1 .             \tag{A18}
$$
In three dimensions $\|v\|_6\le C\|\nabla v\|_2$ for counting measure. For completeness, bound $v^4$ at each site by the sum $G_i$ of $|\nabla_i(v^4)|$ along the line in direction $i$, using vanishing at infinity. Multiply the square roots of these three bounds and sum. Two applications of Cauchy–Schwarz bound the result by $\prod_i(\sum G_i)^{1/2}$, where each $G_i$ is summed over the corresponding lines. Since $\sum G_i\le C\|\nabla_i v\|_2\|v\|_6^3$, the asserted estimate follows. Already $\sum p_{\mathbf k}^2=\|v\|_4^4\le \|v\|_2\|v\|_6^3=O(b^{-3/2})$.

For the constant, set $f_b=\lambda^{-3/2}v_{\mathbf k}$ on each cube $\lambda(\mathbf k+[0,1)^3)$. These functions have unit $L^2$ norm and bounded $L^6$ norm by (A18). Their squares are tight by the joint Gaussian limit. Translating by one cell costs $O(\lambda)$ in $L^2$ by (A18), and translating a fraction of a cell in one coordinate costs the square root of the fraction times that bound. Thus the functions are relatively compact in $L^2$ by the translation compactness criterion. Every $L^2$ limit is nonnegative and has square equal to the standard Gaussian density $\varphi$. Interpolating gives $L^4$ convergence to $\sqrt\varphi$. Hence
$$
 \lambda^{-3}\sum_{\mathbf k}p_{\mathbf k}^2
        =\int f_b^4\longrightarrow\int\varphi^2=(4\pi)^{-3/2}.
$$
The sum of squared probabilities of individual transfer indices is at most that of the flux sectors. This proves the upper bound stated at the beginning.

## 7. Information in the three phases

There is a direct lower bound on the [integrated force prediction](FORCE_CORRELATION.md). Keep the three phases in (A16) at times $0,n/2$. If the lift on a slice fails, replace its triple by an independent Haar triple. Denote the resulting triples by $P,Q$. Their marginals are Haar on the three-torus by the independent flat shifts in the three directions. The replacements are separate channels on the two slices. By (A17) and the $O(1/b)$ probability of replacement, $\mathbb E|P-Q|^2\le C/b$ for the sum of the three squared chordal distances.

Let $m$ denote Haar probability on the three-torus. Data processing and the variational lower bound on relative entropy, using the test $-b|P-Q|^2$, give
$$
 I(X;Y)\ge I(P;Q)\ge
    -b\mathbb E|P-Q|^2-\log\int e^{-b|p-q|^2}\,dm(p)\,dm(q)
    \ge\tfrac32\log b-C'.
$$
The last integral is the cube of a one-dimensional integral of order $b^{-1/2}$. By (H1) the Abelian value of $3N^3J_e$ is therefore at least $\tfrac34\log b-O(1)$. This improves the estimate from the purity bound alone.
