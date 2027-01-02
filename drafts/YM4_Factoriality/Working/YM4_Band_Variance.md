# The variance rate for an omitted band

**Status.** The implication in the second section is conditional on the variance bound (V). **The analogue of (V) fails in free Maxwell theory**, as shown in [the section on its failure](#failure-of-the-bound-in-maxwell-theory). It should not be pursued for the Wilson measure in this form. The free-field calculation is a comparison and proves nothing about the Wilson measure. The two-sphere step at the end uses an extension of the recovery theorem that has not been written out.

Use the notation of [the two-window calculation](YM4_Delayed_Prediction.md#a-single-update-separated-in-time-from-its-target). Thus $v$ is the real column of a bounded packet of positive clearance, $D$ is the odd update on a block of duration $b$, and $\mathscr E(g)$ consists of the measurements in the two windows at distance greater than $2g$ from the sphere, on their respective sides. Put
$$
 \beta(g)=\|D-\mathbb E[D\mid\mathscr E(g)]\|_2^2 .
$$
The earlier notes take $h\asymp i^{-6}$, $G=h^{2/3}$ and ask for $\beta(G)=o(bh)$.

Four points are made here.

* In free field theory the omitted band alone contributes at least $c\,bG$, which is much larger than $bh$. The rate $o(bh)$ should not be expected.
* At fixed scales $O(bh)$ would already suffice. A lower bound of order $bh$ therefore would not close this route.
* On a geometric sequence of $h$ the bound $\beta(g)\le C_v\,bg$ suffices. It has the right order for the free scalar field.
* It has the wrong order for the free Maxwell field. There the variance is of order $b$ for the two end windows, and at least of order $b/i$ for every record inside $[0,h]$.

## The free-field value

### Scalar field

Let $\phi$ be the free scalar field in four Euclidean dimensions, $X_t=\phi_t(f)$ with $f$ smooth and compactly supported, and let $B$ be the shell of width $G$ about the sphere of radius $R$. Condition on the field outside $\mathbb R\times B$ at **all** times. This is more than any far record contains, so it gives a lower bound for the variance given such a record. The conditional field is the Dirichlet field on $\mathbb R\times B$. With $\omega_B$ the square root of the Dirichlet operator on $B$,
$$
 \operatorname{Var}(X_b-X_0\mid B^c)
   =\left\langle f_B,\frac{1-e^{-b\omega_B}}{\omega_B}f_B\right\rangle
   \ \ge\ b\,\langle f_B,(1+b\omega_B)^{-1}f_B\rangle .              \tag{1}
$$
Let $\chi$ be a cutoff equal to one on the middle half of $B$ with $|\nabla\chi|\le C/G$, and put $u=\chi f$. Then $\|u\|^2\le CG$ and $\langle u,\omega_B u\rangle\le\|u\|\,\|\omega_B u\|\le C$. By Cauchy–Schwarz the right side of (1) is at least
$$
  b\,\frac{\langle f,u\rangle^2}{\|u\|^2+b\langle u,\omega_B u\rangle}
     \ \ge\ c\,\frac{bG^2}{G+b}\ \ge\ c'\,bG\qquad(b\le G),
$$
with $c'>0$ whenever $f$ does not vanish identically on the sphere. The upper bound $b\|f_B\|^2\le CbG$ follows from (1) too.

A numerical check used one periodic spatial line, transverse momentum $1$, $f(x)=e^{-x^2}$, spacing $1/400$ and $b=G/20$. The second column conditions on the two time slices outside the band, the third on all times.

| $h$ | given two slices | given all times | third column$/(bG)$ | third column$/(bh)$ |
|---:|---:|---:|---:|---:|
| 0.3 | 8.84e-3 | 8.52e-3 | 0.849 | 1.27 |
| 0.1 | 2.13e-3 | 2.05e-3 | 0.884 | 1.90 |
| 0.03 | 4.32e-4 | 4.19e-4 | 0.898 | 2.89 |
| 0.01 | 1.02e-4 | 9.96e-5 | 0.924 | 4.29 |

### Maxwell field

A lower bound of the same order holds with gauge-invariant data at all times. Let $J$ be a smooth divergence-free current whose radial component does not vanish identically on the sphere, and let $X_t=A_t(J)$. Take $\varphi$ equal to that radial component, extended constantly along rays, and a radial function $\chi$ rising from zero to one across the shell. Put
$$
 \delta=\varphi\nabla\chi,\qquad
 \|\delta\|^2\le C/G,\qquad
 \|\operatorname{curl}\delta\|^2=\|\nabla\varphi\times\nabla\chi\|^2\le C/G .
$$
The variation $\alpha(t,x)=\eta(t)\delta(x)$, with zero time component, vanishes outside the band. It changes no reading there. Let $\eta$ vanish for $t\le0$, rise linearly to one on $[0,b]$ and return to zero over unit time. For a Gaussian measure the conditional variance of a linear reading is at least the square of its value on such a variation divided by twice its action. Hence
$$
 \operatorname{Var}(X_b-X_0\mid B^c)\ \ge\
 \frac{\langle\delta,J\rangle^2}
      {\int(|\eta'|^2\|\delta\|^2+|\eta|^2\|\operatorname{curl}\delta\|^2)\,dt}
      \ \ge\ c\,bG,                                                  \tag{2}
$$
because $\langle\delta,J\rangle$ tends to the integral over the sphere of the square of the radial component. This is only a lower bound. The true order for the records in use is larger, as computed [below](#failure-of-the-bound-in-maxwell-theory).

These readings are linear and unbounded. The comparison with bounded gauge-invariant packets in the Wilson law is heuristic. It rests on weak coupling at short distance. No lower bound of order $bG$ is proved here for the Wilson measure.

## What the scalar pairing needs

Let $p\in Z(M_R)$ be a projection, $\xi=(p-\omega(p))\Omega$, and let $f$ be the real part of the row column of $\xi$. Write $f_t=V_tf$ and $q_g=\langle\xi,gH(1+g^2H^2)^{-1}\xi\rangle$. Complex conjugation commutes with the heat, so the same weight for $f$ is at most $q_g$.

### At fixed scales

In [the pairing (7)](YM4_Delayed_Prediction.md#spatial-subtraction-inside-each-short-block) the summed residual has squared norm at most $(h/b)\beta(G)$ by oddness and the Markov property. Since $\|f_h-f_0\|_2\to0$, the bound $\beta(G)=O(bh)$ already makes the pairing vanish.

### On a geometric sequence

Take
$$
 h_i\asymp a_i^{1/3},\qquad b\asymp a_i^{1/2},\qquad
 \ell\asymp i^{242}a_i,\qquad w\asymp i^{240}a_i ,
$$
with compatible rounding, and write $h=h_i$. Then $b=o(h)$ and $(w+\ell+b^2)/b=o(h)$, as the two-window proof requires. Let $C_0$ be a large constant depending on the construction, $g_0=C_0ih$, $g_k=2^kg_0$, and let $K$ be the first index with $g_K\ge h^{2/3}$.

**Hypothesis (V).** For each $v$ in a total family of real packet columns there are a constant $C_v$ and a set $I$ of compatible indices with $\sum_{i\in I}1/i=\infty$ such that
$$
             \beta(g_k)\le C_v\,b\,g_k\qquad(0\le k\le K,\ i\in I).  \tag{V}
$$

**Proposition.** Assume (V) at the prescribed radius, and the inputs cited in this note. Then $f=0$ for every projection $p\in Z(M_R)$. Either $p$ is trivial, or $\omega(p)=\tfrac12$ and time reversal exchanges $p$ and $1-p$.

**Proof.** Write a subscript $l$ for translation to the block $[lb,(l+1)b]$, and let $l$ run over the $h/b$ blocks of $[0,h]$. The two-window estimate gives
$$
 \Big\|\sum_lD_l-(v_h-v_0)\Big\|_2=o(h).
$$
Pair with $\Phi=f_{2h}-f_{-h}$, so that the two times of $f$ lie outside the observation interval by $h$. The row Gram identity gives
$$
 \frac1{2h}\mathbb E[\Phi(v_h-v_0)]
     =\frac1h\langle f,(T_h-T_{2h})v\rangle\longrightarrow\langle f,Hv\rangle .
$$
The error in the sum of the $D_l$ costs $o(1)$ after division by $h$. Decompose
$$
 D=\big(D-\mathbb E[D\mid\mathscr E(g_0)]\big)+\sum_{k<K}S_k
        +\mathbb E[D\mid\mathscr E(g_K)],\qquad
 S_k=\mathbb E[D\mid\mathscr E(g_k)]-\mathbb E[D\mid\mathscr E(g_{k+1})].
$$
Every term is odd, since each $\mathscr E(g)$ is invariant under reversal of the block. By [the negative correlation formula (18)](YM4_Two_Row_Currents.md#from-a-single-step-to-a-physical-interval) and [the Markov property (12)](YM4_Compact_Row_Entropy.md#a-markov-property-on-the-physical-space), the squared norm of the sum of the translates of any one term is at most $h/b$ times the squared norm of that term.

*Innermost term.* Its sum $Z$ depends on data in $[0,h]$. Conditioning on that interval replaces $\Phi$ by $(V_h-V_0)T_hf$, and
$$
 \|(V_h-V_0)T_hf\|_2^2=2\langle f,T_{2h}(1-T_h)f\rangle\le C\,q_h .
$$
Together with $\|Z\|_2^2\le(h/b)\beta(g_0)\le C_vC_0\,i\,h^2$ this bounds the pairing, after division by $h$, by $C_v'\sqrt{i\,q_h}$.

*Shells.* The sum $Z_k$ of the translates of $S_k$ is one bounded real table of the measurements at distance greater than $2g_k$. Its squared norm is at most $(h/b)\beta(g_{k+1})\le2C_v\,hg_k$ and its supremum is at most $e^{Ci}$. Use [the odd-table bound (5)](YM4_Finite_Observation_Times.md#removing-the-terms-that-use-no-measurements-close-to-the-sphere) on the interval $[-h,2h]$. The number of observation times is at most $e^{Ci}$, so [its time condition](../Archive/03-Conditional-prediction/YM4_Conditional_Rows.md#a-relative-bound-for-the-measured-real-increment) holds for $g\ge C_0ih$ when $C_0$ is large. The same choice makes the factor from the supremum bounded. The contribution after division by $h$ is at most
$$
 \frac{C_v}{h}\Big(\frac h{g_k}\Big)^{3/2}\sqrt{q_{g_k}}\,\sqrt{hg_k}
        =C_v\,\frac h{g_k}\,\sqrt{q_{g_k}} .
$$
Since $q_g\le\tfrac12\|\xi\|^2$, the sum over $k$ is $O(h/g_0)=O(1/i)$.

*Outer term.* Its sum has squared norm at most $C_vh$. The same bound at $g_K\asymp h^{2/3}$ gives $C_v\sqrt{q_{g_K}}\to0$.

Consequently $|\langle f,Hv\rangle|\le o(1)+C_v'\sqrt{i\,q_{h_i}}$ for $i\in I$. The $h_i$ are geometric, so
$$
          \sum_iq_{h_i}\le C\|\xi\|^2 ,
$$
and divergence of $\sum_{i\in I}1/i$ gives $\liminf_{i\in I}i\,q_{h_i}=0$. Hence $\langle f,Hv\rangle=0$ for all $v$ in the family. Taking the family of all real packets of positive clearance, its complex span is dense and invariant under the heat, hence a core for $H$. So $Hf=0$, and $f=0$ because $f$ is orthogonal to the vacuum.

In the row representation complex conjugation is [the time reversal $J$](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1138). Thus $J\xi=-\xi$. With $c=\omega(p)$ the separating property of the vacuum gives $JpJ=2c-p$. The left side is a projection, so $(1-2c)(p-c)=0$. $\square$

The summation over scales is the one used for [the fixed-list criterion (P)](../Archive/09-Boundary-inequalities/AL_Euclidean.md#what-suffices-for-the-sharp-sphere). The hypothesis (V) is a version of that criterion for the conditional variance. The factor $i$ in $g_0$ plays the part of the logarithm there. The shells leave room to spare. An extra factor of $i^{2-\epsilon}$ in (V) for $k\ge1$ would be harmless.

## Failure of the bound in Maxwell theory

The relative gauge between the two sides of the sphere is not seen by the far readings. In the scalar field there is no such variable.

### Only the two end windows observed

Let $N$ be the space of divergence-free fields equal to a harmonic gradient on each side of the sphere, with continuous normal component and a jump in the potential. Their curl is carried by the sphere. A change of $A_b-A_0$ along $N$, smoothed in the band, alters no magnetic reading on either side. The far windows do not determine the electric field in the time between them. The increment of the transverse field over a short time $b$ is white noise of strength $b$ to leading order, so
$$
 \operatorname{Var}(A_b(J)-A_0(J)\mid\text{far windows})
             =(1+o(1))\,b\,\|P_NJ\|^2 .                             \tag{3}
$$
The right side is of order $b$ whenever $J$ has flux through the sphere. For a flat cut, tangential momentum $1$ and flux profile $e^{-x^2}$, about $0.80$ of the total variance remains at $G=0.02$, with no decrease in the limit. With no flux at the cut the variance is about $0.9\,bG$.

### Records of the whole block

If the full exterior history is also observed, the electric field gives the flux and the loss (3) disappears. In the flat model the variance of this linear reading is then at most $1.0\,bG$. Nonlinear readings still fail. Consider a static shift along $N$ throughout $[0,h]$, returning to zero outside. Smoothed logarithmically across the band, it has squared norm of order $\log(1/g)$ in the action and changes no far reading in $[0,h]$. Hence $A_0(J)$ keeps a conditional variance $\sigma^2\ge c/\log(1/g)$. For the static far slices alone this order is confirmed numerically down to $G=10^{-6}$. With $X_t=A_t(J)$,
$$
 \cos X_b-\cos X_0=-2\sin\tfrac{X_b+X_0}2\,\sin\tfrac{X_b-X_0}2 ,
$$
and the shift moves only the first factor. The conditional variance is therefore at least $c\sigma^2b\ge c'b/i$. This is much larger than $b\,g_0$ on the geometric schedule and than $bh$ on the earlier one.

Bounded readings with flux occur in every total family. The step that uses Cauchy–Schwarz for the innermost term therefore fails already for the free field, whatever two-sided record in $[0,h]$ is used.

## The case exchanged by time reversal

Suppose $\omega(p)=\tfrac12$ and $JpJ=1-p$. Let $s_1=2p-1$ and let $s_2$ be its translate by a spatial vector longer than $2R$, so that opposite wedges separate the two balls. Both are self-adjoint unitaries that change sign under $J$, so $A=s_1s_2$ is self-adjoint and fixed by $J$. Its centred column is real. It commutes with every measurement at positive distance from both spheres.

Suppose (V) and the finite recovery theorem hold with bands omitted about **both** spheres. The proof above then applies to $A$ and makes $A$ scalar. Hence $s_1=\pm s_2$, which lies in the algebras of two opposite wedges and therefore in the centre of one of them. By [Proposition 4](../../FACTORIALITY_4D.md#wedges-of-the-wilson-net) it is scalar, contrary to $\omega(p)=\tfrac12$. Factoriality at $R$ would follow.

The recovery theorem is written for the two sides of a single sphere. The complement of two disjoint balls is simply connected and the comparison near each sphere is local, so the extension is plausible. It has to be checked.

## Consequences for the present calculations

* **Size of the errors.** Here $g_0/h$ grows like $i$, but $h$ is exponentially small in $i$. The target $b\,g_0$ is therefore much smaller than $b\,i^{-8}$. The comparisons with error $O(b\,i^{-8})$ in [the reached action](YM4_Reached_Conditional_Action.md#a-simultaneous-choice-when-using-the-freedom-of-spatial-subtraction), [the regular windows](YM4_Normalised_Regular_Windows.md) and [the Core arrays](../Archive/05-Core/YM4_Core_Array_Correlation.md) do not carry over as stated.
* **Passage to the reached grid.** The [comparison (8)](YM4_Delayed_RG.md#putting-the-far-observations-on-the-same-grid) between $D$ and the reached predictor $Y$ does carry over at this order. Its errors are $O_v(\sqrt\ell+\sqrt w+\sqrt\rho+b)=o(\sqrt{bh})$, up to terms $e^{-cr^{5/4}}$, which are smaller than every fixed exponential in $i$. One may prove (V) with $\operatorname{Var}(Y\mid F)$ for far regions at distance of order $g$, using restrictions of one common display for the different $g$.
* **The normalised passing ensemble.** For complete passage of the whole target array, [the original weight of that event](../Archive/01-Conditional-variance/YM4_Reached_Small_Field.md#consequence-for-the-variance-with-its-original-weights) is at most $\exp(-\exp(cr))$ under the threshold or enclosure conditions stated there. Its contribution to the original variance is negligible. A bound in either direction on the separately normalised $d_S^2$ then decides nothing about $\beta$. This includes [the lower bound (8)](YM4_Marked_Overlap.md#a-strictly-positive-lower-bound-for-the-first-summand-with-the-local-sampler).
* **The signed pairing.** Vanishing of the first-order pairing on all positive-time lists in [(18)–(21)](YM4_Marked_Overlap.md#keeping-the-projected-vacuum-on-the-original-faces) says that $\langle z,Hv\rangle=0$ on a core. That is equivalent to $z=0$. It restates the problem and does not reduce it.

## What remains

The implication from (V) stands as a conditional statement, but its hypothesis fails in the free gauge field. An argument at a prescribed radius has to use more than the size of the variance of the delayed update.
