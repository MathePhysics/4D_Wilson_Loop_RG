# From a small rectangle to a pair winding in the short direction

**Latest draft.** [The same charged test in both directions](FIXED_VOLUME_CHARGED_TESTS.md) gives an exact version of (W3) with a common local indicator, derives the estimates for the divided products and applies them to strict magnetic ordering.

**Update.** [Explicit normalisation and a revised repair](FIXED_VOLUME_WINDING_RENORMALISATION.md) addresses the additive error in (W3). The limitation at the end of this note describes the original fixed-radius rule.

[Magnetic comparison](FIXED_VOLUME_MAGNETIC_COMPARISON.md) · [Length comparison](FIXED_VOLUME_FLUX_LENGTHS.md)

This is an attempt to prove strictness for $m_{12}$ using a centre-sensitive pair. In the exchanged geometry denote direction 1 by $x$ and direction 2 by $y$. Both have length $R$. Direction 0 has length $lR$. The order of estimates needed is first cutoff removal at fixed $l$, then a bound independent of $l$.

## An exact finite-cutoff inequality

Cut in $y$, dividing the period into $N=R/a$ equal intervals with $N$ even, $a$ fixed in physical units and endpoints on the grid. Denote the ordinary unnormalised transfer for one interval by $T$, and $Z=\operatorname{Tr} T^N$. Take a unitary representation of the covering group of dimension $d$ on which the covering kernel acts by a prescribed character $\chi$. Pick two sites of the cut at the same transverse coordinates except for separation $b$ in $x$. At these sites use a colour and its dual. The matrix space of the pair has the Hilbert–Schmidt inner product.

To specify the observable without a new action, choose link lifts once and use the relative corrections in [(B5)](FIXED_VOLUME_MAGNETIC_COMPARISON.md#8-an-exponential-estimate-for-the-temporal-characters), with $y$ in place of time. One can sum over matching endpoint classes. In one interval use the transports along the two straight $y$ edges of the $a$ by $b$ rectangle in the representation and its dual. Multiply the tensor product by the inverse character of the integral of $z-c$ over this rectangle, oriented consistently with its boundary. Set the insertion to zero if correction fails. Reversing the convention conjugates the scalar phase. Integrate this matrix against the actual fixed-end Wilson weight to obtain $S$ from the face space with the two colour indices to itself. Use the adjoint on alternate intervals. Equivalently fix the orientation by stipulating that tracing with the two closing transverse paths gives the corrected Wilson trace. A change of link lifts at internal edges cancels by the cochain boundary identity.

The multiplier $M$ attaching the transverse path to a scalar face function is its lifted transport matrix divided by $\sqrt d$. It is an isometry on the full Haar space. The tensor product in $S$ is a contraction at every field. Thus $S$ is Hilbert–Schmidt by pointwise domination in operator norm by the scalar kernel $T$ and finite colour dimension. This step requires no trace bound for an isolated sharp continuum line.

Put $D=(S^*S)^{1/2}$. Take integers $s,h,p$ such that $0<s<p$, $w=s+h$, $k=N/(2w)$ is integral, and $N>2p+2h$. Set

$$
 A=D^s M T^h,\qquad
 F=\frac{\operatorname{Tr}(M^*D^{2p}M T^{N-2p})}{Z},\qquad
 H=\frac{\operatorname{Tr}[(A^*A)^k]}{Z},\qquad
 P=\frac{\operatorname{Tr} D^N}{Z}.
$$

Here $F$ inserts a normalised rectangle of length $2pa$ in $y$, $H$ inserts $k$ rectangles of length $2sa$ separated by gaps $2ha$, and $P$ inserts the two traces winding in $y$ with the ribbon phase, **without** the $d^{-2}$ trace normalisation. For each observable use precisely the indicated successful interval factors. In particular $H$ is not the $k$-th power of the expectation of one rectangle. Only even powers of $D$ are needed to evaluate these three traces. Choose for example $N=2L^j$ with $j\ge2$, $s=1$, $p=2$ and $h=L-1$.

Move the outer heat factors by cyclicity to write

$$
 ZF=\operatorname{Tr}\big(A^* D^{2(p-s)} A T^{N-2p-2h}\big).
$$

Use Schatten Hölder with exponents $2k,N/[2(p-s)],2k,N/(N-2p-2h)$. Their reciprocals sum to one. The powers of $Z$ on the two sides cancel. Hence

$$
 F\le H^{1/k} P^{2(p-s)/N},\qquad
 \boxed{\quad P\ge (F/H^{1/k})^{N/(2(p-s))}\quad}\qquad(H>0).
 \tag{W1}
$$

The formula is homogeneous. For any positive scalar $u$ per interval of a single long side and any positive scalar $v$ for a closing transverse path with its two turns, use

$$
 \widehat F=F/(u^{4p}v^2),\qquad
 \widehat H=H/(u^{4s}v^2)^k,\qquad
 \widehat P=P/u^{2N}.
$$

Then (W1) holds with hats by direct cancellation. This is useful because the spatial closing factors are absent in the winding test. It does not assert that the original paper supplies these particular factors for the repaired observables.

## The second direction

Now use $x$ as time and choose $b=2pa$ so the pair separation fits the same integers. Use the scalar interval operator of (B5)–(B6) for the ribbon in the $xy$ plane, summing over the spatial classes at its ends with the same label on both ends. Write $D_x$ for its absolute value and $T_x$ for the ordinary $x$ transfer over $a$. Use as $M_x$ the unnormalised trace of the lifted $y$ circuit on the $x$ face, with the orientation giving that same pair. The bound $\|M_x\|\le d$ suffices. The proof of (W1) did not require the isometry after the traces were defined. Put

$$
 \begin{aligned}
 P_x&=\operatorname{Tr}(M_x^*D_x^{2p}M_x T_x^{N-2p})/Z,\\
 A_x&=D_x^s M_x T_x^h,\qquad
 H_x=\operatorname{Tr}[(A_x^*A_x)^k]/Z,\qquad
 C_x=\operatorname{Tr}(D_x^N)/Z.
 \end{aligned}
$$

The same calculation gives

$$
                 C_x\ge(P_x/H_x^{1/k})^{N/(2(p-s))}.
 \tag{W2}
$$

The ratio in (W2) is invariant under any common scalar renormalisation of $M_x$. At each fixed $l$ the cutoff limit of $C_x$ is the ordinary expectation of $\chi(m_{12})$ by the gluing proof of (B6). In particular it uses no postulated character transfer on a different action. If $H$ in (E5) is nontrivial, choose $\chi$ nontrivial on $H$. In this paragraph $H$ denotes the subgroup only. The sum of $\chi(m_{12})$ over $H^3$ is zero. Therefore the limiting $C_x$ is $O(e^{-c l})$ on the chosen extraction, by the positive gap above the ground cluster. In fact, in common vacuum units the absolute contribution of the remaining levels is bounded by $F(R)e^{-(l-1)Rm_R}$.

This gives a direct consequence of a tie. For these characters the ratio $P_x/H_x^{1/k}$ must have cutoff upper limit at most $F(R)^{2(p-s)/N}e^{-2(p-s)(l-1)Rm_R/N}$, with the ratio set to zero when $H_x=0$. All the tests in this assertion are defined at finite cutoff.

## Checking the overlap of the two constructions

There is a boundary term even on configurations for which all the local repairs succeed. Let $\Sigma$ be the ribbon of width $b$ and circumference $R$ in $y$. For the $y$ calculation glue its corrections on the whole torus. For the $x$ calculation one can complete the chosen corrections on the remaining $x$ intervals on the global good event, using the same end-face choices. Both completed cochains are closed and realise the same six periods by the bounded-cluster argument. Therefore the **difference of the two corrections** is $d\alpha$. The two phase conventions on $\Sigma$ differ by

$$
                     \chi\big(\langle\alpha,\partial\Sigma\rangle\big)
$$

up to reversing the sign of $\alpha$. The two boundary circles do not coincide. Equality of all closed periods does not make this factor one. Even a one-cochain supported on a single edge of just one boundary circle can change it. Appending the complementary ribbon would cancel the factor, but would also change the two-point observable. Thus $P$ in (W1) has not been shown equal to $P_x$ in (W2). The finite-cutoff inequalities stand separately.

## Putting the boundary terms inside time intervals

One can remove the discrepancy for bounded observations up to an additive $o(1)$ in the ordered cutoff limit. Here are the modified kernels. Use a fixed positive buffer on each side of both winding paths. For definiteness let each path lie at the centre of an $x$ interval of width $2a$, let the intervening gap have width $2pa$, and now use $b=(2p+2)a$ in the $y$ calculation. The other gap has width $(N-2p-4)a$. Take $h=L-3$, $s=1$, $p=2$, $N=2L^j$, $j\ge2$. In particular $k'=N/(2(s+h+2))$ is integral. Use $h=L-1$ in (W1) as before.

Use deterministic componentwise choices in the correction problems. On the good event each connected neighbourhood of the fixed-radius enlarged mark sets has bounded microscopic diameter. This follows by taking the checking radius in (M2) last. Solve the finite linear equations on each neighbourhood separately, joining variables that enter the same equation. The endpoint prescriptions in (B5) are computed first, by the same rule on the faces. Each solution then depends only on the data within a bounded microscopic distance of its support. For example order the variables by the original coordinates and choose the first solution on each connected set. If a local exploration exceeds the fixed bound, define the corresponding local reading arbitrarily. No assertion of locality of a global success indicator is needed.

Call the full corrections in the two directions $c^x,c^y$. Use the alternating orientation of the corresponding kernels, with the middle gap in $x$ filled by $(S_x^* S_x)^p$ and a compatible continuation to the remainder. Choose a transition plane strictly **inside** each end interval between the winding path and the middle gap. Use $z-c^x$ in the middle portion of the ribbon between the two transition planes. Its parts within the end intervals transfer with the respective end kernels. Outside that middle portion, use $z-c^y$. Their raw phase sum must be corrected by the integral of $c^x-c^y$ on the middle portion. This difference is closed on the full lattice and supported near bounded clusters. On each such cluster choose a primitive in its bounding box by dual filling. The sum of the primitives has bounded local dependence by the same exploration rule. Stokes' formula expresses the requisite correction as the two **signed** circulations on the transition planes. Both are computable inside their own end interval since the distances to its boundaries are positive in physical units. Corrections at an interface between two $x$ intervals share the prescribed face values, so the inner edges introduce no residual boundary terms.

Let $M_1,M_2^*$ denote the resulting interval operators with the appropriate orientations. The two choices need not be adjoints of one another. Each has kernel bounded in modulus by $d$ times the empty kernel for its width. Define

$$
 P_{\rm buf}=Z^{-1}\operatorname{Tr}
       (M_2^*D_x^{2p} M_1 T_x^{N-2p-4}),\qquad
 A_i=D_x^s M_i T_x^h,\quad
 H_i=Z^{-1}\operatorname{Tr}[(A_i^*A_i)^{k'}].
$$

The glued observations agree on the good event. On its complement the absolute error is at most $2d^2$ times the bad probability. Thus $|P-P_{\rm buf}|\le 2d^2\Pr(\mathrm{bad})$. Hölder as above uses the residual neutral power $N-2p-4-2h$ and gives

$$
 (F/H^{1/k})^{N/(2(p-s))}
       \le P\le
    (H_1H_2)^{1/(2k')} C_x^{\,2(p-s)/N}
                +2d^2\Pr(\mathrm{bad}).
 \tag{W3}
$$

Here $H_i\le d^{2k'}$ by domination by the corresponding empty intervals. The two pairs of end intervals in a repeated word account for the four additional time units per pair. Each unit is $a$. A transition plane can be rounded to an interior lattice plane since $a$ is fixed as the cutoff is removed.

## Normalisation limitation

[The Paper's nonvanishing estimate](../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L4446) uses characters of $G$ on the given links. Their pullbacks have trivial character on $\Gamma$. A nontrivial $\chi$ in (W2) instead requires a covering representation which does not descend to $G$. The corrected trace contains the surface-dependent phase. For fixed $l$ and fixed physical geometry the bad probability can be made smaller than any prescribed inverse power of the lattice side by choosing the checking count sufficiently large. This is an additive estimate on bounded traces. It gives no control relative to an exponentially small line factor. After division by $u^{2N}$ in (W3), one must also control the resulting normalised $H_i$. The short-loop estimate does not establish these assertions. Thus (W3) has not yet ruled out a tie.
