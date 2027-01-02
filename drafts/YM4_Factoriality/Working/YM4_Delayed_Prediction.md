# Time subdivision with all earlier Wilson observations retained

Use the hypotheses and selected limits of [finite observation times, (1)](YM4_Finite_Observation_Times.md) and [the physical Markov identity, (12)](YM4_Compact_Row_Entropy.md). The conclusion concerns those same compact connected simple groups, including the hypotheses on the measured comparison. All probabilities below are on the limiting path space at fixed observation schedule. The microscopic and selector limits precede increasing the index $i$.

Write $v_t=V_t v$. Take a real column $v$ of a bounded compact packet of fixed positive clearance. In particular $v\in D(H)$ by the positive heat margin. Use a compatible $h\asymp 1/i$ and $a=a_i=uL^{-i}$. Let $w=C i^{240}a$. At every point $r$ of the mesh $a$ from 0 to $h$ (including $h$, rounding $h$ to this mesh), use the earlier table in (1) of the finite observation calculation translated to $r$. The readings occur in $[r-w,r]$, at spatial distance at least $g=c(1+\log i)^6a$ on their respective sides of the prescribed sphere. The squared error for $v_r$ is at most $C_v w$. The number of distinct positive observation times $s_1<\cdots<s_n$ in this union is at most $C(h/a)i^A$ for a fixed $A$. One may add further measurements with the same time count bound, increasing $A$ as necessary. The number of spatial positions is unrestricted.

Initially retain the whole row $\mathcal M_0$, together with all earlier observations. An arbitrary larger past up to zero is allowed. Write $P_0$ for this conditional expectation and $P_j$ for the conditional expectation after all outcomes through $s_j$. Set $Q_j=P_j-P_{j-1}$. These are mutually orthogonal projections. The conditional expectations in this argument always keep all the earlier data, even for adjacent observations on different sides.

Choose compatible lengths
$$
 d\asymp a i^{-A-4},\qquad b\asymp i^{243}a .
$$
For $s_j\ge 2b$ form the earlier average $B_j$ of $v_r$ over mesh points $r\in[s_j-2b,s_j-b]$. For $s_j<2b$ put $B_j=v_0$. Put $u_j=(s_j-d)_+$ and $L_j=v_{u_j}-B_j$. Then
$$
 \left(\sum_j\|Q_j v_h-Q_j L_j\|_2^2\right)^{1/2}
 \le h\|Hv\|+C_v\big(\sqrt{nd}+\sqrt{hw/b}\big)=O_v(h).
 \tag{1}
$$
The entire array from the final $d$ of each step satisfies
$$
 \sum_j\|Q_j(v_{s_j}-v_{u_j})\|_2^2
 \le 2nd\,\|H^{1/2}v\|^2=o(h^2).                              \tag{2}
$$
Thus even at a time resolution much shorter than the common spatial clearance, the response to older increments can carry the whole first-order pairing.

## Proof

By Markov prediction, $Q_j v_h=Q_j V_{s_j}T_{h-s_j}v$. For the difference from $Q_j v_{s_j}$ use
$$
 Q_j(v_h-v_{s_j})=-\int_{s_j}^h Q_j V_t Hv\,dt .
$$
Indeed projection of $V_t Hv$ onto the full past at $s_j$ gives $V_{s_j}T_{t-s_j}Hv$. The integral uses second-norm continuity, or compatible Riemann sums. At each $t$ the squared norms of the integrands sum to at most $\|Hv\|^2$ by orthogonality. Minkowski gives the first term of (1), without a factor counting the observation times. Equation (2) follows by the row Gram identity.

For a fixed mesh point $r$ let $P(r)$ retain observations through $r$. For all $j$ with $s_j>r$ the projections $Q_j$ annihilate the range of $P(r)$. Consequently
$$
 \sum_{j:s_j>r}\|Q_j v_r\|_2^2
 \le \|(1-P(r))v_r\|_2^2\le C_v w .
$$
Each weight in $B_j$ for $s_j\ge 2b$ is at most $Ca/b$. Jensen and interchange of the two finite sums give $\sum_j\|Q_j B_j\|^2\le C_v hw/b$. For the early indices $Q_j v_0=0$. This proves (1). The use of a moving average allows observations to occur arbitrarily close together.

## Mixed pairing without regularity of the other column

For every fixed $f$ on the physical row, with no energy moment, one has
$$
 \lim_{i\to\infty}\frac1{2h}\sum_j
          \langle Q_j f_h,Q_j L_j\rangle
             =\langle f,Hv\rangle,\qquad
 \lim_{i\to\infty}\frac1{2h}\sum_j\|Q_j L_j\|^2
             =\|H^{1/2}v\|^2 .                                  \tag{3}
$$
Indeed $\sum_j\|Q_j f_h\|^2\le\langle f,(1-T_{2h})f\rangle=o(1)$ by the initial row and strong continuity. This pays for the $O(h)$ error in (1). The pairing with $Q_j v_h$ summed over the observations is exactly
$$
 \langle f,(1-T_{2h})v\rangle-
                  \langle(1-P_n) f_h,(1-P_n) v_h\rangle.
$$
The last term has modulus at most $C_v\|f\|\sqrt w=o(h)$ by recovery at $h$. The same calculation with $f=v$, followed by (1), gives the norm assertion. In particular the first formula applies to the real part of the centred column of $p$ in the row representation. No commutator estimate is used in this identity.

At each time $s_j$, $L_j$ is made of differences ending before that observation and starting at most $2b$ earlier. If $s_j\le d$ it vanishes. Both $d/g$ and $g/b$ go to zero with only powers of the logarithm of the inverse mesh lost. The predictions $Q_j L_j$ can still depend on the entire earlier record. For every $v$ of positive energy (2) and (3) rule out bounding the accumulated gain by the immediate increments alone, even with an $o(h)$ remainder in squared norm.

## Removing the full starting row

It suffices that $P_0$ use only past Wilson measurements, including the earlier table for $v_0$ and earlier approximations to $f_0$ with error $o(1)$. Allow any further past information. Such approximations use the same clearance up to a fixed factor. Indeed take a sequence of finite linear combinations of fixed positive-clearance packets converging to $f$, and use their earlier tables, increasing the sequence index sufficiently slowly. Equivalently use the entire field of the admitted measurements on the two sides at distance greater than $g/2$ in $[-i^{241}a,0]$. For each fixed approximant all its tables eventually fit, and there is no counting expense at negative times.

The integral and fresh increment estimates are unchanged. For the early $B_j=v_0$ the squared cost summed over those indices is at most $\|(1-P_0)v_0\|^2\le C_v w$ by orthogonality. Further,
$$
 \sum_j\|Q_j f_h\|^2\le\|(1-P_0)f_h\|^2=o(1)
$$
by time continuity. The pairing in (3) acquires an additional term
$$
 \langle(1-P_0)V_0T_h f,(1-P_0)V_0T_h v\rangle
$$
because $P_0$ lies in the full past. Its first factor has norm $o(1)$, and the second at most $C_v\sqrt w+h\|Hv\|$. Thus (1)–(3) still hold, including the mixed limit. Initial approximation in energy is unnecessary.

There is a direct consequence for the expected products of conditional errors. Put $r_j=(s_j-2b)_+$. For any $r\le s_j$ and any full row function $z$,
$$
 Q_j V_r z
 =\mathbb E[V_r z-\mathbb E[V_r z\mid\mathscr G_{j-1}]
                                      \mid\mathscr G_j],
$$
where $\mathscr G_j$ is the field of $P_j$. Thus, with initial data from the preceding paragraph, the second factor in (3) is the updated prediction of a difference of past errors. All the random coefficients defining these updates are computed from the two measured regions. This retains the possible dependence on observations before $r_j$.

## Removing all observations before each short block

Here is a stronger time restriction for the mixed response. Take the same scales, rounding $b$ up to a compatible multiple of $a$ and $h$ to $m b$ with $m$ an integer. Use the same timetable independently of the outcomes in each block. The paths in different blocks still have their original joint law. Work on $[0,b]$ first. Include a later table for $v_0$ in $[0,w]$ and an earlier table for $v_b$ in $[b-w,b]$. Include the earlier tables at the mesh points whose windows fit in this block. One can add any further physical measurements within the block with the indicated clearance and at most $n_b\le C(b/a)i^A$ distinct times in total.

Here $P_0$ retains just the outcomes through $w$ in this block. Denote the remaining times in increasing order by $s_j$, with $P_j,Q_j$ defined as above using only this block. Put
$$
 A=\sum_j Q_j v_{s_j-d}.
$$
Then
$$
 \|A-(v_b-v_0)\|_2
 \le 2C_v\sqrt w+2b\|Hv\|+\sqrt{2n_b d}\,\|H^{1/2}v\|.         \tag{4}
$$
Indeed $\|(1-P_{n_b})v_b\|\le C_v\sqrt w$, using $n_b$ for the number of remaining times. The full prediction of $v_b-v_0$ at $w$ equals $V_w T_{b-w}v-v_0$, whose norm is bounded by $b\|Hv\|+\sqrt{2w}\|H^{1/2}v\|$. Together with prediction of $v_0$ this bounds $\|P_0 v_b-v_0\|$ by $C_v\sqrt w+b\|Hv\|$, increasing $C_v$ if necessary. Now sum $Q_j v_b$ and use the integrated drift estimate and (2) in this block.

All the targets in $A$ can themselves be made finite Wilson tables. Use a further index $k=i+O(\log i)$ with $w'=C k^{240} a_k\le d/4$. Take an earlier table $C_j$ for $v_{s_j-d}$ supported in $[s_j-d-w',s_j-d]$. This lies entirely in the block. Do not add these targets to the conditioning schedule. Let
$$
 \widehat A=\sum_j Q_j C_j,\qquad
 D=(\widehat A-\theta_b\widehat A)/2
$$
with $\theta_b$ the path reversal in this block. By orthogonality $\|\widehat A-A\|^2\le C_v n_b w'$. Each conditional difference is a function of the observed outcomes. Its evaluation only needs the joint law with the earlier target. No unobserved full row is used to define $D$. Reversal includes the reflected schedule. The resulting $D$ is a function of the measurements at the original spatial clearance $g$ even though the estimation targets can have smaller clearance.

The error $E=D-(v_b-v_0)$ is odd under reversal. Its translates $E_l$ on the consecutive blocks satisfy
$$
 \langle E_0,E_l\rangle
 =-\langle r,T_{(l-1)b}r\rangle\le0,\qquad
 V_0r=\mathbb E[E\mid\mathcal M_0],\quad l\ge1 .
$$
Indeed the conditional mean at the right endpoint is $-V_b r$ by reversal. Apply the row Markov identity between the two blocks, as in [the negative correlation formula (18)](YM4_Two_Row_Currents.md). The row functions here are real. The path reversal acts by time reflection on the scalar row measurements and fixes the continuous row at its reflecting time. Hence for the translates $D_l$,
$$
 \left\|\sum_{l=0}^{m-1}D_l-(v_h-v_0)\right\|_2^2
 \le C_v\,\frac h b (w+b^2+n_b d)=o(h^2).                     \tag{5}
$$
In fact $w/b=O(i^{-3})$, $n_b d/b=O(i^{-4})$, and $b=o(h)$. This gives, for **any** fixed real $f$ in the physical row space,
$$
 \lim_i\frac1{2h}\sum_{l=0}^{m-1}
         \mathbb E[(f_h-f_0)D_l]=\langle f,Hv\rangle.           \tag{6}
$$
The original observations before the left end of each block have disappeared altogether. The scale $b$ can be much smaller than $\sqrt w$, since (5) charges the number of blocks only once in squared norm. The same estimate on the antisymmetrised sum of $Q_j(v_{s_j}-v_{s_j-d})$ has just $C_v m n_b d=o(h^2)$ on the right. Thus the immediate part vanishes even on the scale of (6).

In (6) the first factor is the increment over the **whole** interval. For example the equivalent one-block formula by conditioning on the two ends and using reversal is
$$
 \frac1{2h}\sum_l\mathbb E[(f_h-f_0)D_l]
 =\frac1{2b}\mathbb E[((L_m f)_b-(L_m f)_0)D],
 \qquad L_m=m^{-1}\sum_{l=0}^{m-1} T_{lb}.
$$
In particular one cannot silently use commutation for $p$ on a short interval as if it held for the column $L_m f$. The response left in (6) is to a delayed measurement with an earlier record of length at most $b$. No gain estimate for this response follows from (2).

## Spatial subtraction inside each short block

Take now
$$
 h\asymp i^{-6},\qquad b\asymp i^{249} a,\qquad
 d\asymp a i^{-A-9},\qquad G=h^{2/3}.
$$
Use the same compatible rounding and the common time grid in [the proof of the finite schedules](YM4_Finite_Observation_Times.md). Take just those schedules and their translates and reversals, so all their positions have enclosure at most $\exp(Ci)$ and the union lies on a mesh of spacing at least $ca i^{-C}$. Formulae (4)–(6) apply since $w/b+n_bd/b=O(i^{-9})=o(h)$ and $b=o(h)$.

In each block use the union of the timetable and its reversal. Let $\mathscr E$ on the reference block retain all outcomes at distance greater than $2G$ on their respective sides, with the support allowances of [the finite time estimate (5)](YM4_Finite_Observation_Times.md#removing-the-terms-that-use-no-measurements-close-to-the-sphere). Define the odd variable
$$
 R=D-\mathbb E[D\mid\mathscr E].
$$
Then for the real part $f$ of the centred column of any central projection, in the physical row representation,
$$
 \boxed{\displaystyle
 \langle f,Hv\rangle
       =\lim_i\frac1{2h}\,
         \mathbb E\left[(f_h-f_0)\sum_{l=0}^{m-1}R_l\right].}     \tag{7}
$$
Each $R_l$ uses **only its own block** of duration $b$. The far prediction includes the whole far record of that block, including its later times. In particular it is not made separately at the spatial position of the new observation.

Indeed $\mathscr E$ is reversal invariant. By (4) and the table replacement $\|D\|_2\le C_v\sqrt b$. Thus for $Z=\sum_l(\mathbb E[D\mid\mathscr E])_l$ the same negative correlations give $\|Z\|_2\le C_v\sqrt h$. Also $\|Z\|_\infty\le 2m n_b\sup_j\|C_j\|_\infty\le\exp(Ci)$, by boundedness of the original packet. This is one bounded table for the far observations over $[0,h]$. The proof of the cited (5) applies on this schedule. Indeed the enclosure and sum of inverse sixth powers of positive time gaps have logarithms $O(i)$, and $G/h\asymp i^2$ absorbs this cost. The finer estimation targets used for computing the table are absent from its input list. Both memberships of $p$ enter the crossing for the retained projections. Consequently for $\xi=(p-\omega(p))\Omega$ and $0<\theta\le C e^{-cG/h}$,
$$
 \frac{|\mathbb E[(f_h-f_0) Z]|}{h}
 \le C_v\frac{(h/G)^{3/2}}h\sqrt{q_G(\xi)}
               h^{(1-\theta)/2} e^{Ci\theta}
 \le C'_v \sqrt{q_G(\xi)}\longrightarrow0.
$$
Here $q_G(\xi)=\langle \xi,GH(1+G^2H^2)^{-1}\xi\rangle$ tends to zero by bounded convergence. Subtraction proves (7). No estimate on an imaginary-time translate of $p$ as a local operator has been used.

In particular any retained-history contribution in (7) can be computed from records of length at most $O(a(1+|\log a|)^{249})$. Only the lagged targets in (4) are needed. Replacing $D$ by the odd part of the sum from the immediate increments in (2), even after subtracting its own far prediction, costs $o(h)$ in second norm for the sum over blocks by (5) and conditional contraction. Formula (7) does not show that the lagged term vanishes. The difference from a far prediction can depend jointly on all positions within its block.

## A single update separated in time from its target

One can even choose the observation schedule with an empty interval between just two windows. Keep the scales in (7), let $\ell\asymp i^{242}a$ be compatible, and use the following three tables of the **same** mesh index $i$.

* Let $\mathscr S$ be the outcome record for the later approximation to $v_0$ in $[0,w]$.
* Let $\mathscr T$ be its time reflection in $[b-w,b]$.
* Let $C$ be the earlier table for $v_{b-\ell}$ in $[b-\ell-w,b-\ell]$.

In this paragraph the two observed windows are $\mathscr S,\mathscr T$ only. Use the joint law with $C$ to construct the function
$$
 U=\mathbb E[C\mid\mathscr S\vee\mathscr T]-
                                  \mathbb E[C\mid\mathscr S].
$$
All the observations used for $C$ are separated from either window by at least $\ell-w$ for large $i$. This distance divided by $w$ tends to infinity. No smaller spatial clearance or finer observation grid is needed. Use the reflected time common mesh and set
$$
 R_*=(1-P_{\mathscr E})\frac{U-\theta_b U}{2},
$$
where $\mathscr E$ now contains the far observations from just the two windows. Then (7) holds with $R_*$.

In fact $\|C-v_b\|\le C_v(\sqrt w+\sqrt\ell)$ by recovery and the row Gram identity. The difference of the nested projections has norm at most one. On input $v_b$ it differs from $v_b-v_0$ by at most $C_v(\sqrt w+b)$ by the two endpoint estimates in (4). Thus the odd error before spatial subtraction has squared norm $O_v(w+\ell+b^2)$. By reversal the sum over blocks has squared norm at most $C_v(h/b)(w+\ell+b^2)=o(h^2)$ since $\ell/b=O(i^{-7})$. The proof of spatial subtraction applies verbatim, with bounded individual updates and $\|U\|_2=O_v(\sqrt b)$.

For comparison, the very same update of the immediate increment $v_b-v_{b-w}$ has squared norm at most $2w\|H^{1/2}v\|^2$. Odd symmetrisation and far subtraction are contractions and the translated sum has squared norm $O_v(hw/b)=o(h^2)$. Thus an estimate on the new increment during the second window, even with the entire first window retained, misses the response in (7). The latter can be realised entirely by updating a prediction of an earlier target across a gap many times longer than the measurement window.
