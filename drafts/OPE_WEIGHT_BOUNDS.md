# Dependence of the linear RG estimate on the output weight

The [flat dilation theorem](OPE_FLAT_DILATION.md) treats the quotient in plaquette coordinates. The actual Taylor coefficients in [P, Section 6.2](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L855) are in tree coordinates. The change from tree to plaquette coefficients over a fixed loss of exponent can cost a factorial in the ordinary degree. We show that the inverse change, **on the equation quotient**, compensates for this loss. In particular the powers on the tree quotient have only exponential dependence on the output weight for sufficiently long words.

## 1. The tree quotient

Use the coordinate-order tree based at zero, unit positive bonds, and the maximum of the $\ell^1$ distances of the bases of the $r$ bonds. Write $E_{r,\kappa}$ for the ordered coefficient space with the weight of [P, line 863](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L863). We omit the common additive one in distances. Use component norms as in [the flat note](OPE_FLAT_DILATION.md#1-objects-and-conclusion) until projecting to invariant symmetric tensors. The same estimates with changed constants hold for the Euclidean colour convention.

Write $\mathcal I_{r,\kappa}$ for the closed span of the linear equation directions of [P, lines 941–947](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L941), first in the ordered version by allowing any distinguished leg. The quotient $E_{r,\kappa}/\mathcal I_{r,\kappa}$ will be denoted by $X^{\rm tr}_{r,\kappa}$. On the dual a tensor $Z$ has finite maximum-distance growth norm $\|Z\|_\kappa^\vee$ as in (1) of the flat note, with bond indices. Extend it by zero on the tree in each argument using $\mathsf J$. Annihilating the equation directions means $K\mathsf J Z=0$ in each leg, holding the other legs fixed. This is the duality argument of [P, lines 954–958](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L954). For symmetric invariant coefficients use averaging over the compact group and the permutations, as in P. Define
$$
 Y=(d_1\mathsf J)^{\otimes r} Z\;,\qquad Z=\mathsf T^{\otimes r} Y\; .
 \tag{1}
$$
Here $\mathsf T$ is the linear primitive taking a plaquette array to the nontree coordinates. The second equality is exact since the difference between two primitives is a gradient. In particular $Y$ is a dual solution in plaquette coordinates.

We use the following elementary refinement of the rectangle count. For a positive bond in direction $\mu$ starting at $x$, the path to $x$ first follows the coordinates before $\mu$, then $\mu$, then the later coordinates. To compare with the path to $x+e_\mu$, move the last unit step across each later part of the path. This uses exactly $\sum_{\nu>\mu}|x_\nu|$ elementary plaquettes, with signs, before any cancellations. All their bases have distance at most $|x|_1+1$ from the root. The same count holds for negative coordinates, since moving a positive step past a negative one also costs one face. The count is **linear** in the distance for this tree.

For $0<\kappa'<\kappa\leq\kappa_*$, substituting these rectangles on the coefficient side maps tree tensors at exponent $\kappa$ to plaquette tensors at exponent $\kappa'$, with bound
$$
 C^r\sup_{s\geq0}(1+s)^r e^{-(\kappa-\kappa')s}
       \leq \left(\frac{C' r}{\kappa-\kappa'}\right)^r\; .
 \tag{2}
$$
Both quotient norms can only decrease under taking the infimum over the starting representatives, since the map respects the relations by (1).

The order $r^r$ in the forward comparison cannot in general be replaced by $C^r$ at fixed exponents. Take even $r$, a nontree bond in direction $\mu$ at $l e_\nu$ with $\nu>\mu$, and the invariant polynomial $\langle y_e,y_e\rangle^{r/2}$. Its tree norm is at most $C^r e^{\kappa l}$. A unit constant plaquette field in the $(\mu,\nu)$ plane, with one fixed colour direction, gives magnitude $l^r$ on this polynomial by the rectangle identity. Its tensor power is a dual null-equation array of norm at most one by [P, Section 6.3](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L871). The same test on the invariant part can be averaged without changing its evaluation. Taking $l$ near $r/\kappa$ gives a ratio at least $(c r/\kappa)^r$ for the quotient map. This is an estimate for a single change of coordinates.

## 2. A compensating estimate in the other direction

**Lemma.** For every $r\geq1$, all $0<\kappa\leq\kappa_*$ sufficiently small and every dual equation tensor $Z$ of (1),
$$
 \boxed{\displaystyle
 \|(d_1\mathsf J)^{\otimes r}Z\|_\kappa^\vee
       \leq \left(\frac{C\kappa}{r}\right)^r\|Z\|_\kappa^\vee\; .}
 \tag{3}
$$
The factor $r^{-r}$ uses the maximum-distance weight. The unweighted estimate for a difference on arbitrary lattice data would not give it.

### Harmonic interpolation of the sampled components

For fixed plaquette directions and colours, let $u$ be the continuous interpolation of the **sampled** component $Y_I$ obtained by applying the same face and cube averages as in [the interpolation lemma](OPE_FLAT_DILATION.md#2-from-exponentially-bounded-curls-to-continuum-fields), with variable real bases. Then $u(\mathbf x)=Y_I(\mathbf x)$ at lattice points. It is harmonic in each four-dimensional argument on the whole real space. We will use this interpolation also after fixing any subset of arguments to lattice sites and forming linear combinations in those sites. In the remaining slots it is the canonical one-leg extension in the flat note, without removing the sampling multiplier. This follows either by commuting the averaging with the shifts or by the uniqueness there. In particular on $j$ remaining legs its real growth bound costs at most $C^j$ times the bound for the corresponding lattice slice. The construction also applies when the slice has a fixed additional distance in the maximum weight, by the translated slice estimate of the flat note.

### Discrete averaging and the error of quadrature

Fix a smooth nonnegative radial function $\varphi$ supported in the unit ball in $\mathbb R^4$ with integral one. For $L\geq1$ put $\varphi_L(x)=L^{-4}\varphi(x/L)$. In this proof $L$ is an averaging radius, independent of the lattice blocking factor. At a lattice centre $x$ define the functionals
$$
 A_{x,L}u=\sum_{v\in\mathbb Z^4}\varphi_L(v-x)u(v)\;,
 \qquad R_{x,L}u=u(x)-A_{x,L}u\; .
$$
For a harmonic function on the ball of radius $5L$ about $x$,
$$
 |R_{x,L}u|\leq \frac{C}{L}\sup_{|y-x|_2\leq 5L}|u(y)|\; .
 \tag{4}
$$
Indeed the continuous integral against $\varphi_L$ equals $u(x)$ by radial averaging. On each unit cube centred at a lattice point compare the integrand with its value at the centre. The mean-value error is at most the cube diameter times the supremum of the derivative of the integrand. The derivative of the weight is $O(L^{-5})$, and the derivative of $u$ on the required interior region is at most $C/L$ times the displayed supremum, by differentiating the four-ball Poisson kernel. Sum over $O(L^4)$ cubes. This proves (4). The argument does not require the sampled weights to sum exactly to one.

On lattice curls the other part has a separate $L^{-1}$ gain. Write $Y_{\mu\nu}=\Delta_\mu (\mathsf J Z)_\nu-\Delta_\nu(\mathsf J Z)_\mu$ in a single leg, with $\Delta_\mu$ the unscaled forward difference. Discrete summation by parts moves each difference onto $\varphi_L$. The $\ell^1$ norm of the resulting row is at most $C/L$, and the bond bases used have distance at most $C L$ from $x$.

### Applying the two gains simultaneously

Fix a tuple of integer centres $\mathbf x$. Expand the evaluation in each variable as $A_{x_i,L}+R_{x_i,L}$. In a term with the averaging set $S\subseteq\{1,\ldots,r\}$, apply the $A$'s first with all other variables initially on the lattice. For each leg of $S$ discrete summation by parts costs $C/L$. In the remaining legs use the crude four-link curl rows of norm at most four. Thus after these averages the resulting lattice array in the remaining sites $\mathbf v$ is bounded in modulus by
$$
 C^r L^{-|S|}\|Z\|_\kappa^\vee
 \exp\!\left(\kappa\big(\max(|\mathbf x|_*,|\mathbf v|_*)+C L\big)\right)\; .
 \tag{5}
$$
It still satisfies the scalar harmonic interpolation hypotheses in each remaining argument. The bound on its interpolation on the product of the balls of radius $5L$ about the remaining centres is at most
$$
 C_1^r L^{-|S|}\|Z\|_\kappa^\vee
          e^{\kappa|\mathbf x|_*+C_2\kappa L}\; .
$$
In fact the real extension uses one bounded fractional shift in each remaining variable. At such a tuple the maximum coordinate distance has increased by at most $C L$ in total, independently of the number of variables.

Apply (4) successively in the remaining $r-|S|$ variables. Each such operation preserves harmonicity in all the others and uses just the ball for its own variable. Thus summing the $2^r$ terms gives
$$
 |Y_I(\mathbf x)|\leq
 C_3^r L^{-r}e^{\kappa|\mathbf x|_*+C_2\kappa L}
                      \|Z\|_\kappa^\vee\; .
$$
Taking $L=r/\kappa$ proves (3), after increasing the constant by $e^{C_2}$. $\square$

Dually (3) bounds the map on coefficients from the curl quotient to the tree quotient given by substituting the elementary curl on the tree. It is compatible with (2), since (2) loses exponent. In particular a large separately estimated forward cost need not occur in a full power estimate.

## 3. The power bound in tree coordinates

Write $W_k^{\rm tr}$ for the action of the word on the tree quotient. On a shifted elementary step the translation includes regauging, followed by the lift as in [P, Section 18.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2440). We bound the composition, without assuming the individual unlifted translation is bounded on the raw tree space. Let $\pi$ abbreviate the reading through $D$ in degree $r$.

For all sufficiently large fixed $k_*$, every $k\geq k_*$ and every $D,r$ one has
$$
 \boxed{\displaystyle
 \|W_k^{\rm tr}a\|_{X^{\rm tr}_{r,\kappa}}
 \leq C^{D+1} M^{-k(D+1)}\|a\|_{X^{\rm tr}_{r,\kappa}}
             \quad(a\in\ker\pi)\; .}
 \tag{6}
$$
Here $k_*$ and $C$ are independent of $r,D$ and of $0<\kappa\leq\kappa_*$. The bound holds for **all** $k\geq0$ if $r\leq D/2$. We need no assumption that $M$ can be changed with $D$.

**Proof.** Start with a unit dual tree tensor $Z$. Convert it to $Y$ by (1), using (3). For a displacement $\mathbf c$ as in [the word formula](OPE_FLAT_DILATION.md#3-the-lift-is-exactly-a-dilation) consider
$$
 V_{\mathbf c}(z)Z
     =\mathsf T^{\otimes r}
       \mathsf S_2^{\otimes r}\big[z^{2r}F(\mathbf c+z\,\cdot)\big]\; ,
$$
where $F$ interpolates $Y$. For $|z|\leq 2\rho$ with $\rho>0$ sufficiently small, retain the full gain in the distance exponent in [the proof of (7) of the flat note](OPE_FLAT_DILATION.md#4-uniform-bounds-for-words). At a tree tuple of maximum radius $s$, the needed plaquettes have maximum radius at most $s+1$. Each primitive uses at most $1+s$ terms. It follows that
$$
 \begin{aligned}
 \|V_{\mathbf c}(z)Z\|_\kappa^\vee
 &\leq C^r |z|^{2r}\left(\frac{\kappa}{r}\right)^r
            \sup_{s\geq0}(1+s)^r e^{-\kappa s/2}\\
 &\leq C_4^r |z|^{2r}\; .
 \end{aligned}
 \tag{7}
$$
In particular the factors $r^r$ and $\kappa^{-r}$ have disappeared. The Taylor coefficients are tree representatives of polynomial Maxwell tensors, just as for the curl estimate. At $z=M^{-k}$ this is the dual tree word because taking the curl commutes with each change of tree and (1) restores the final tree representative exactly.

Reduce $\rho$ to have $C_4\rho^2\leq1$. Pair with $a\in\ker\pi$ and apply the maximum principle to the zero through order $D$ at the origin. This proves (6) when $M^{-k}\leq\rho$, uniformly even if $2r>D$. At the remaining positive lengths use the real bound (3) of the flat note with the exponent $\kappa M^{-k}$ in place of $\kappa/2$ in (7). Since $M^{-k}\leq1/2$, this costs at most $C_5^r M^{-2rk}$. When $2r\leq D$ and $k<k_*$ this fits (6) by increasing $C$. The identity word is immediate. $\square$

For $\mathbf c=0$ the coefficient projections of $V_0(z)$ are adjoints of predual maps by the same finite evaluation argument as in [the flat note, Section 5](OPE_FLAT_DILATION.md#5-the-weight-projections). One uses the bounded finite curl operation on a dual tree array before evaluating a Taylor functional. In particular the weight projection through $D$ on the tree quotient has norm at most $C^{D+1}$ and kernel $\ker\pi$. This is a quotient statement in the original tree exponent. The exponent loss in (2) is internal to the estimate.

## 4. Returning to finite controls on the raw diagonal

For a fixed ordered degree $r$ write $E=E_{r,\kappa}$, $\mathcal I=\mathcal I_{r,\kappa}$ and let $\mathfrak q\colon E\to E/\mathcal I$ be the quotient. We give the finite-dimensional reading space $\mathcal P=\pi E$ the norm
$$
 |p|_{\min}=\inf\{\|a\|_E\, |\,\pi a=p\}\; .
$$
It is also the infimum in the equation quotient. Let $A_k$ be the unadjusted word on the raw diagonal, so that $\mathfrak q A_k=W_k^{\rm tr}\mathfrak q$. Here the maps $A_k$ include only the deterministic flat lift and the prescribed shifts on the Taylor degree, before any finite equation adjustment.

**Proposition.** One can choose a finite-support section $J\colon \mathcal P\to E$, $\pi J=1$, with $\|J\|\leq C^{D+1}$. For $k\geq k_*$ one can choose a finite sum $U$ of permitted linear equation directions with bounded coefficient functionals, depending on the word, such that
$$
 UJ=0\;,\qquad \pi U=0\;,\qquad
 \|(A_k+U)a\|_E\leq C^{D+1}M^{-k(D+1)}\|a\|_E
                 \quad(a\in\ker\pi)\; .
 \tag{8}
$$
The bound on the **adjusted output** has no factor depending on the dimension of a lattice truncation or on $r$. Bounds on the sizes of the polynomials implementing $U$ are separate.

**The section.** The number of independent ordered readings through weight $D$ is at most $C^{D+1}$. Indeed for a leg of weight $w\geq2$ the dimension is at most $4\dim\mathfrak g$ times the number of four-variable monomials of degree $w-1$. Bound this by $C_0^w$ and sum the products over ordered compositions of integers through $D$. There are at most $2^D$ such compositions in total up to a constant. Symmetrising and taking invariants can only lower the count. When $2r>D$ the space is zero.

Take a unit basis with dual coordinate norms one in this finite-dimensional norm, by maximising the absolute determinant of a tuple of unit vectors. Each basis vector has a finite-support lift of norm at most two. Indeed finite-support elements are dense, and one can repair an arbitrarily small discrepancy of the reading by any fixed finite-support right inverse, which exists by [P, line 939](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L939). One first approximates a lift of norm strictly below two. Combining these lifts costs at most twice the dimension. This proves the section estimate. The next argument dispenses with the preliminary right inverse.

**Radius of the section.** In fact the supporting bond radius of $J$ can be bounded by $C(D+1)/\kappa$. Here the minimum norm is important. A functional on $\mathcal P$ pulls back isometrically to a dual tree tensor $Z$ in the span of the weights through $D$. In (7) replace the output exponent by $\kappa/2$, reducing $\rho$ so that the exponential growth before taking tree primitives uses at most $\kappa/4$. The same optimisation, now with $\kappa/4$ in place of $\kappa/2$, gives
$$
 \|Z\|_{\kappa/2}^\vee\leq C^{D+1}\|Z\|_\kappa^\vee\; .
$$
Indeed $V_0(z)Z$ is a polynomial of degree at most $D$ and equals $Z$ at one. Use Cauchy's formula on the smaller circle for its coefficients, then sum those finitely many coefficients at one. Consequently the weighted supremum of this functional beyond radius $s$ is at most $C^{D+1}e^{-\kappa s/2}\|Z\|_\kappa^\vee$. Take $s=C'(D+1)/\kappa$ with $C'$ large enough to make the multiplier less than $1/2$. Every reading functional then has its full norm on the finite coordinate box through $s$. The minimum norm on the range obtained by restricting the input to this box is the original one by finite-dimensional duality. More explicitly no nonzero functional annihilates this restricted range, and its dual unit ball is unchanged. The determinant-basis construction can therefore be made inside this box. All tree paths needed for these coordinates lie within one extra unit of the box.

**The adjustment.** Write $R=1-J\pi$, so $\|R\|\leq C^{D+1}$. Let $\delta_\lambda$ denote the individual tensor coordinate vectors normalised to norm one in the weighted component sum. By (6), for every column,
$$
 \operatorname{dist}_E(A_k R\delta_\lambda,\mathcal I)
           \leq C_6^{D+1}M^{-k(D+1)}=\epsilon_k\; .
 \tag{9}
$$
Also $\|A_k R\delta_\lambda\|_E\to0$ as the largest bond radius tends to infinity for fixed $r,D,k\geq1$. For $A_k$ use [P, lines 922–931](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L922) and the shifted estimate at [line 2484](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2484). The factor polynomial in position is dominated by the spare exponential on the first smoothing step. For $J\pi$ each fixed polynomial direction is bounded by a polynomial in the radius divided by the input exponential.

For the finitely many columns with norm larger than $2\epsilon_k$, choose a finite linear combination $u_\lambda$ of the generating equation directions with
$$
 \|A_k R\delta_\lambda+u_\lambda\|_E\leq 2\epsilon_k\; .
$$
This is possible by (9) and the definition of the closed span. Set $u_\lambda=0$ for the rest. The operator $B$ with these columns has finite rank and
$$
 \|A_kR+B\|_{E\to E}\leq 2\epsilon_k\; ,
$$
since the norm of a linear operator from the weighted component sum is the supremum over its normalised columns. Take $U=B R$. Then $R J=0$ and $R$ fixes $\ker\pi$, so (8) follows. The coefficient functionals are applied at the beginning of the word. All selected directions are implemented at its last step, as in [P, lines 2486–2495](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L2486). This proof avoids the factor $(1+k)^{4r}$ from choosing a basis of the spatially truncated range.

For the colour convention of P carry out the argument first on ordered components and then average the section and the adjustment, or use the group and permutation projection in the construction of $R$. On a Euclidean colour tensor the projection is contractive under simultaneous rotation and symmetrisation is contractive after summing over bond tuples. Ordered components and the Euclidean norm differ by at most $(\dim\mathfrak g)^{r/2}$. For $2r\leq D$ these costs are bounded by $C^D$. For $2r>D$ the section is zero. In this case one should keep the stronger bound $C^r M^{-2rk}$ in (7) before the component conversion. Increasing $k_*$ absorbs any fixed exponential in $r$ into a constant to power $D+1$ times $M^{-k(D+1)}$, since $2r\geq D+1$. The averaged equation directions are permitted invariant contractions by [P, lines 954–958](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L954). Real input data admit real choices by taking the real part of the approximating directions.

### Which columns need to be corrected?

For the fixed length $l$ of Section 5 and $s$ the maximum input distance in column $\lambda$, there is a bound
$$
 \|A_l\delta_\lambda\|_E
       \leq C_l^r(1+s)^r e^{-\kappa(1-M^{-l})s}\; .
$$
To verify it, take curls of the dual tree input. These cost at most four entries per leg. Use the exponentially summable curl rows through the fixed word. The row in each leg is centred within bounded distance of the initial position divided by $M^l$ by geometric summation of the shifts. Restore the fine tree coordinates once, at the end, by the linear strip count. Taking the maximum-distance exponent costs at most the product of the exponential moments of the displacements of the individual rows. This argument uses the curl of the linear lift on arbitrary potentials, before imposing the null equation, as in [P, line 962](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L962). It proves the displayed estimate by testing the normalised column against arbitrary unit dual tree arrays. In particular $\|A_l\|\leq(C_l' r/\kappa)^r$.

The preceding radius estimate also gives $|\pi\delta_\lambda|_{\min}\leq C^{D+1}e^{-\kappa s/2}$. Combining these bounds for $R=1-J\pi$, and retaining half of the exponential on the first term, gives
$$
 \|A_l R\delta_\lambda\|_E
    \leq C_l^{D+1}(C_l r/\kappa)^r e^{-\kappa s/4}\; .
$$
Thus to achieve a column tolerance $\epsilon$ with $0<\epsilon<1$ it suffices to correct the coordinate columns through radius
$$
 \frac{C_l'}{\kappa}\left(D+1+r\log(2+r/\kappa)+\log(1/\epsilon)\right)\; .
$$
This concerns the normalised columns defining $B$ in the proof of (8). The final input $R a$ also uses the full reading $\pi a$. The estimate does not assert that the entire feedback reads only these coordinates. Nor does it bound the support of the **output** vector polynomials selected to approximate the columns modulo $\mathcal I$.

### Inverting the physical part of a word

In the minimum norm the unshifted physical inverse costs at most $C^{D+1}M^{kD}$. Indeed decompose by the weight projections of Section 3, descend to the finite reading space, and sum their norms times $M^{kw}$ for $w\leq D$. In a shifted word the translation on polynomial tests in (6) of the flat note is by a bounded vector before evaluation at the rescaled argument. Such a translation and its inverse cost at most $C^{D+1}$ on the physical space. To see this on the dual, use the real interpolation estimate of the flat note at the shifted arguments and the two conversion bounds in (7), retaining the exponent gain by first dilating by a fixed small $\rho$. Undo that dilation on the polynomial space by the preceding weight projections at cost $C^{D+1}\rho^{-D}$. This works also for the opposite displacement. Thus
$$
 \|(\pi A_k J)^{-1}\|_{\min}\leq C^{D+1}M^{kD}\; .
 \tag{10}
$$
It follows from (8) and (10) that a word length $k\geq C_7(D+1)$ suffices for a strict gap on all the flat diagonal degrees at once. More explicitly, one can make the adjusted bound at most $M^{-k(D+3/4)}$ and the physical inverse at most $M^{k(D+1/8)}$ by increasing $C_7$ once. This concerns the limiting diagonal and leaves the microscopic depth and strength thresholds open.

## 5. Fixed word length for every output weight

One can do better than taking $k$ proportional to $D$. For a gap after weight $D$ keep the finite readings through
$$
 B=2D+1
$$
inside the linear calculation. We shall use a **fixed** word length $l$ independent of $D$ and $r$. The extra readings are used only to estimate the action on the original kernel. The physical test at the end still need only retain weights through $D$.

**Proposition.** There are an integer $l\geq1$ and a constant $C$ independent of $r,D$ such that the following holds for every $r\geq1$ and $D\geq0$. For every displacement word $W$ of length $l$ there exists a finite linear equation correction $U_W$ of the type in Section 4. Write $\widetilde A_W=A_W+U_W$ for the adjusted raw tree diagonal. For every sequence of $j\geq1$ such words,
$$
 \left\|\widetilde A_{W_j}\cdots\widetilde A_{W_1}
       \big|_{\ker\pi_{r,D}}\right\|_{E_{r,\kappa}\to E_{r,\kappa}}
       \leq C^{D+1} M^{-jl(D+1)}\; .
 \tag{11}
$$
Here $\pi_{r,D}$ on a raw coefficient means composition with the quotient. The constants are uniform for $0<\kappa\leq\kappa_*$. The actual finite choices may depend on $\kappa,r,D,W$. We can also arrange $\|\widetilde A_W\|\leq C^{D+1}$ on the full coefficient space.

**Proof.** Use the minimum reading norm at bound $B$ and the section $J_B$ from Section 4. Write $R_B=1-J_B\pi_{r,B}$. Choose $l$ initially above $k_*$ in (6). By (8) there is an adjustment $U_{W,1}$, zero on the section, giving norm at most $C_8^{B+1}M^{-l(B+1)}$ on $\ker\pi_{r,B}$. There is also an adjustment $U_{W,0}$ such that
$$
 \|A_W+U_{W,0}\|\leq C_9\; .
$$
Indeed (7) at $z=M^{-l}$ gives $\|W_l^{\rm tr}\|\leq C_4^r M^{-2rl}$ on the **full quotient**. Apply the column argument of Section 4 with $R=1$, using this bound for the column distances. Taking $l$ sufficiently large pays the component conversion and symmetrisation also in this bound. The constants $C_8,C_9$ can be fixed for all larger $l$. The corrections preserve all readings because they take values in the equation subspace.

Take the correction
$$
 U_W=U_{W,1}R_B+U_{W,0}J_B\pi_{r,B}\; .
$$
It is a finite combination of the same permitted directions selected by linear functionals on the word input. On $\ker\pi_{r,B}$ the first estimate applies. On the section the second one applies, so $\|\widetilde A_W\|\leq C_{10}^{B+1}$ by the decomposition into kernel and section. If one requires the correction to vanish on a physical section at bound $D$, this can be imposed for the restricted estimate (11) by composing $U_W$ on the right with $1-J_D\pi_{r,D}$. In that version the unadjusted action on that section needs its own bound.

Put $\lambda=M^{-l(D+1)}$. Since $B+1=2(D+1)$ we may choose $l$ once so that
$$
 C_8^{B+1}M^{-l(B+1)}\leq \lambda/2\; .
$$
Let $a_0\in\ker\pi_{r,D}$ and let $a_i$ be its successive adjusted images. Write $p_i=\pi_{r,B}a_i$ and $u_i=R_B a_i$. All $a_i$ remain in $\ker\pi_{r,D}$. The equation corrections disappear on the quotient, so for $i\geq1$ the quotient class of $a_i$ is the **uninterrupted** word of length $il$ applied to the class of $a_0$. Thus by (6),
$$
 |p_i|_{\min}\leq C_{11}^{D+1}\lambda^i\|a_0\|_E\; .
$$
This holds also at $i=0$. The estimate does not multiply a norm equivalence constant once per word. In the complementary component we have
$$
 u_{i+1}=\widetilde A_{W_{i+1}} u_i
             +R_B\widetilde A_{W_{i+1}}J_B p_i\; ,
$$
since the kernel of the reading through $B$ is invariant. Hence
$$
 \|u_{i+1}\|_E\leq(\lambda/2)\|u_i\|_E
                         +C_{12}^{D+1}\lambda^i\|a_0\|_E\; .
$$
Summing the geometric convolution costs at most $2/\lambda$ after division by $\lambda^{i+1}$. Since $l$ is fixed, $1/\lambda=(M^l)^{D+1}$ is an allowed exponential. Recombining with $J_B p_i$ proves (11). $\square$

### A common norm for the linear estimates

On the raw kernel through $D$, take the supremum of the norms of all products in (11) divided by $\lambda^j$, including the identity. This is an equivalent norm between the old norm and $C^{D+1}$ times the old norm. Every adjusted word contracts it by $\lambda$.

On the reading space through $D$, let $G_W$ be the physical map of the word. The inverse of a product of $j$ such maps costs at most $C^{D+1}M^{jlD}$ by (10) applied to the entire displacement word. Taking the supremum over products of the inverses divided by $M^{jlD}$, including the empty product, gives an equivalent norm with inverse bound $M^{lD}$ per word. The ordering of the inverses is immaterial for this supremum since all sequences of words are allowed. In the two adapted norms the product of the complementary and inverse bounds is at most $M^{-l}$, with $l$ independent of the output weight. This concerns the two diagonal maps. Control of the block from physical readings into the complement, and of perturbations of these two maps, must still use compatible norms.

## 6. Consequences and limitations

The argument yields an exponential-in-$D$ estimate for the **composed flat diagonal**, with finite equation corrections, including the translations needed for displaced points. It gives no exponential bound for an individual correcting polynomial $u$ in [P, Section 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L988). Approximating a vector in the closed equation span to a specified precision only bounds the error. It need not bound the size of a preimage, its support radius or the constants in its higher Taylor terms.

There are two further issues even after choosing these corrections.

* [P, Lemma 7.1](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1022) controls the part of a marked family left after extracting a finite jet by a compactness argument. Its Taylor cutoff $N_*$ and the price of keeping the folded record in the ladder norm depend on the requested small factor. The fact that (11) is uniform in $r$ removes the need to lengthen the linear word when $N_*$ increases. It does not bound the couplings between the $N_*$ grades.
* For the interacting step, [P, lines 1010–1014](../Continuum%20Limit%20Drafts/RENORMALISED_POLYNOMIALS.tex#L1010) supply a small power of the inverse grid index for each **fixed** control. One needs the amplification of such errors after changing norms and the range of scales on which the bounds hold. The absolute rate in (11) becomes small exponentially in $D$ even though the relative gap is fixed.

For the [pair test](OPE_PAIR_CRITERION.md#4-a-criterion-using-the-finite-gram-remainders) the useful case is a separation of order $1/D$ in fixed units. The number of elementary grids available between that separation and a fixed reflection distance is only of order $\log D$. A construction requiring $C D$ elementary steps for a single controlled word would have missed that window. Section 5 removes this particular obstruction. It does not establish the subfactorial bound for the full Gram remainders.
