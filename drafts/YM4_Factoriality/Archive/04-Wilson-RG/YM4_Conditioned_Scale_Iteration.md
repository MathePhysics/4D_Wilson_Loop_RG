# Iterating the covariance with the microscopic sides retained

Use the [actual Wilson forward kernels](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1547) on a fixed compatible period, with the positive selectors of [the ergodic preparation](YM4_Fixed_Vector_RG.md#positive-preparation-of-the-ergodic-state). Use the estimates of [the local reverse construction (5), (10), (11)](../../Working/YM4_Local_RG.md). The inverse strength bound and the conditional comparison in that construction come from the constrained classical lift including its treatment of exceptional regions. Here we need their estimates in the unselected joint law only.

Write $V_N=U$ for the microscopic field, and use the reached levels with $i^+$ the next finer level and $a_i=uL^{-i}$, allowing the fixed residue shift. Let $A$ be the links in an upper packet at a fixed positive clearance. Let $C$ be the *whole* microscopic band about zero of half-width $2w_j$ in the [row transfer](../10-Time-faces/YM4_Row_Insertion_Transfer.md), with the spatial period unrestricted. Write $S$ for the observed quotient sides, a function of $C$. The argument works with any observation made from $C$. Take the support of the selector readings separated from both sets. We work at the fixed selector stages with this clearance and take the cutoff first. Constants below may depend on the fixed period, clearances and selector bounds.

## The sum of the fluctuation terms

Given the selected probability $\nu$, write
$$
 \mathcal H_i=\sigma(S,V_i),\qquad
 R_i=\mathcal L(A,C\mid\mathcal H_i)
            -\mathcal L(A\mid\mathcal H_i)\otimes\mathcal L(C\mid\mathcal H_i).
$$
Here $A,C$ also denote the arrays of links. These are signed kernels at fixed cutoff. Use variation norm with supremum over functions bounded by one. Define the signed contribution of one step by
$$
 D_i=\mathbb E_\nu\!\left[
   \big(\mathcal L(A\mid\mathcal H_{i^+})-\mathcal L(A\mid\mathcal H_i)\big)
   \otimes
   \big(\mathcal L(C\mid\mathcal H_{i^+})-\mathcal L(C\mid\mathcal H_i)\big)
                  \ \middle|\ \mathcal H_i\right].
$$
The conditional expectation integrates the true finer field given the current field **and the microscopic observation**. No assumption of a local formula for that conditional integration is needed. With $\rho_i=C_0 a_i(1+i)^{60}$ take $r$ large enough that the neighbourhoods of $A,C$ and the selector group at these radii are disjoint, uniformly in the late cutoff. Then
$$
 \boxed{\displaystyle
   \sum_{r\le i<N}\mathbb E_\nu\|D_i\|_{\rm TV}
                   \le C e^{-c r^{3/2}}.}                         \tag{1}
$$
The bound includes the sum of the absolute norms, and allows all outcome partitions together. It continues down to a sufficiently fine *fixed physical grid* $r$, independently of the starting cutoff.

To prove this, start at any $i\ge r$ and apply the local reverse construction from $V_i$ down to the microscopic field. Conditional on $V_i$ the three groups use disjoint sets of independent draws, including when the selector is a function of many distant readings. Multiplying by the selector density therefore preserves the conditional product between $A$ and $C$ in this sampling experiment. The joint law of $(V_i,A,C)$ under this experiment differs from the true selected one by at most $C e^{-c i^{3/2}}$. This follows by the whole-cube variation comparison before selection and the fixed upper and lower selector bounds. Appending any function $S(C)$ preserves the estimate.

For two joint probabilities at distance $\epsilon$, the integral of the distance of the conditional kernels under the first base marginal costs at most $2\epsilon$. Keep the second kernels and change their base marginal to the first, using marginal contraction. Apply this to the joint kernel and its two marginals, with base $(V_i,S)$. The sampled experiment has conditionally independent $A,C$ also on this base. Thus $\mathbb E\|R_i\|_{\rm TV}\le C e^{-c i^{3/2}}$. The field sequence is Markov in the forward direction even after $S$ is carried along. Consequently
$$
              D_i=R_i-\mathbb E[R_{i^+}\mid\mathcal H_i].
$$
Indeed further conditioning on the coarser $V_i$ given $S,V_{i^+}$ changes neither fine conditional kernel. Iterating gives $R_r=\sum_{i\ge r}\mathbb E[D_i\mid\mathcal H_r]$ since $R_N=0$. Taking norms in the preceding difference and summing the convergent tails proves (1). No assertion of conditional independence under the true law at a fixed blocking step was used.

For bounded $F(A),G(C)$ let $F_i=\mathbb E[F\mid V_i,S]$, $G_i=\mathbb E[G\mid V_i,S]$. The exact conditional covariance satisfies
$$
 \operatorname{Cov}(F,G\mid S)
   =\operatorname{Cov}(F_r,G_r\mid S)
       +\sum_{i\ge r}\mathbb E[D_i(\bar F\otimes G)\mid S].      \tag{2}
$$
In particular the fluctuation error in (2) is controlled in first norm without dependence on the observation alphabet.

## Locating the changes in the coarse action

Let $p_i(v)$ and $p_i(v\mid s)$ be the selected densities relative to product Haar at $V_i$, and put
$$
             \ell_i(v,s)=p_i(v\mid s)/p_i(v).
$$
The base measure in $s$ is its true marginal $\nu_S$. In particular the posterior at each step has the exact density $p_i(v)\ell_i(v,s)$. If $K_i(w,dv)$ is the forward step from $V_{i^+}$, the propagation is
$$
   p_i(v)\ell_i(v,s)\,dv
      =\int p_{i^+}(w)\ell_{i^+}(w,s)K_i(w,dv)\,dw .              \tag{3}
$$
At the very first step use the actual conditional input measure, which may be singular. The independent last noise supplies positive smooth output densities. The same recursion, with the conditional packet mean multiplying both sides, propagates the weighted numerator.

One can locate the change of action in derivatives, in addition to variation. Write $T_i$ for the links of $V_i$ in the $\rho_i$ neighbourhood of the support of $S$ and $\partial_e$ for a unit invariant coordinate derivative. Then
$$
 \boxed{\displaystyle
 \sum_{i\ge r,\ i<N}
 \left\{
 \mathbb E\|\nabla_{T_i^c}\log\ell_i\|^2+
 \mathbb E\|\nabla\nabla_{T_i^c}\log\ell_i\|_{\rm HS}^2
 \right\}\le C e^{-c r^{3/2}} .}                                 \tag{4}
$$
The second derivative includes mixed pairs with the other coordinate anywhere, including in $T_i$. This controls the change from the selected unconditioned action. Analogous estimates relative to the unselected action hold outside the union of the side and selector neighbourhoods by treating the selectors as further observations before tilting.

Here are the details. By the same reverse construction the conditional law of $S$ given $V_i$ is close in averaged variation to a kernel depending only on $V_i|_{T_i}$. In this comparison the conditional independence of the sampled selectors from the side readings given $V_i$ is important. Replacing that kernel by the true regression on the smaller field costs at most another factor two by contraction. Thus for $\ell_i^0=\mathbb E_{p_i}[\ell_i(\cdot,s)\mid V_i|_{T_i}]$,
$$
          \int p_i(v)|\ell_i-\ell_i^0|\,dv\,d\nu_S
                  \le C e^{-c i^{3/2}}.                          \tag{5}
$$
This argument also works for coarser observations or continuous readings of the sides. For a conditional kernel with a singular component in the auxiliary sampling comparison the argument is in variation first. Both true kernels in (5) have densities.

For any fixed order $k$ and any fixed choices of the $k$ link directions (including repeats), the derivatives of $\log p_i(v\mid s)$ and $\log p_i(v)$ are bounded by $C_k(1+i)^k$ for $k\ge1$. Conditional on all preparations the last chord density is an exponential of a sum of bounded smooth one-link functions times a strength $O(1+i)$. Each differentiated density is bounded in modulus by this polynomial times the original density. Average first, divide by the positive mixture afterwards and use the log derivative formulas. The preparation measure given $s$ has no dependence on $v$. In particular no derivative of a decision, gauge choice, or singular fine conditional distribution enters.

Suppress $i$ and let $b=\partial_e\log\ell$ with $e$ outside $T_i$. By Haar integration by parts,
$$
 \mathbb E b^2
 =\int p(\partial_e\ell)b
 =-\int p(\ell-\ell^0)(\partial_e b+b\,\partial_e\log p).
$$
All integrals use $dv\,d\nu_S$. The term with $\ell^0$ is legitimate because it is constant in this coordinate. The right side is bounded by $C(1+i)^2 e^{-c i^{3/2}}$ by (5). For any coordinate $d$, a second integration by parts gives
$$
 \mathbb E|\partial_d b|^2
       =-\mathbb E[b(\partial_d^2 b+
                          \partial_d b\,\partial_d\log p(v\mid s))].
$$
Use the third derivative bounds and Cauchy–Schwarz. There are only $O_P(e^{C i})$ coordinates and at most their square many ordered pairs. Summation proves (4) with decreased $c$. For the other ordering of invariant derivatives the bracket at a shared link is a bounded combination of first derivatives there. The same calculation covers the covariant Hessian for a bi-invariant metric. All derivative estimates are averaged under the actual posterior.

## The surviving conditional variance

Take $F$ a bounded upper restart with clearance and $f=\mathbb E_\nu[F\mid X_0]$. Put $W=(S,X_0)$ and $M_r(v)=\mathbb E_\nu[F\mid V_r=v]$. The independent reverse comparison also gives
$$
       \mathbb E|\mathbb E[F\mid V_r,W]-M_r(V_r)|
                   \le C\|F\|_\infty e^{-c r^{3/2}},
$$
since $W$ is a function of $C$. Average over $V_r$ with $W$ kept, and use boundedness to get the second-norm estimate, with a reduced exponent. The [short-interval prediction estimate](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row) gives $\|P_W F-f\|_2\le C\|F\|_\infty w_j^{1/4}$ by nesting $W$ between the zero row and the short arc. With $P$ denoting conditional expectation, this yields
$$
 \left|
 \mathbb E\operatorname{Var}(f\mid S)
       -\|(P_W-P_S)M_r(V_r)\|_2^2
 \right|
 \le C\|F\|_\infty^2\big(w_j^{1/4}+e^{-c r^{3/2}}\big).              \tag{6}
$$
Thus the scale iteration can be stopped on a finite grid even while the microscopic band shrinks. For the divided column use the reflected approximation by $F=H_{k,K}$ at fixed $k$ from the row transfer. First take the cutoff limit, then make the scale error small at fixed $k$ before increasing $k$. The bound in (6) is not applied to the microscopic supremum of a divided insertion.

The residual in (6) is a change of prediction when $X_0$ is revealed on top of $S$. Equation (4) controls the derivatives of the effective observed action off the indicated neighbourhood. Inside it the chord smoothness estimate alone permits second derivatives of order $(1+r)^2$. The lower bound on the Hessian of the unconstrained regular fluctuation integral does not by itself give a comparable lower bound after the observation tilt.

## The action inside the observed band

At a noninitial reached grid put $p_D(v)=p_i(v\mid D)$ and $U_D=-\log p_D$ for $D=S,W$. Write
$$
                  b=\nabla\log(p_W/p_S).
$$
These densities are relative to product Haar. For the posterior at a *fixed* $v,s$, integrate over $W$ with its law given $V_i=v,S=s$. One has
$$
 \mathbb E[b\mid V_i,S]=0,\qquad
 \mathbb E[\nabla^2 U_W-\nabla^2 U_S\mid V_i,S]
                     =\mathbb E[b\otimes b\mid V_i,S].                \tag{7}
$$
Indeed mix $p_W$ against the law of $W$ given $S$ to obtain $p_S$, differentiate twice and only then divide by $p_S$. The weights after division are the posterior weights. The chord derivative bounds justify differentiation at this fixed cutoff. In particular the mean curvature increases even on directions chosen using $V_i,S$.

There is a bound on this increase without the link count. For every smooth vector field $v=v(V_i,S)$ one has
$$
 \mathbb E\langle v,(\nabla^2 U_W-\nabla^2 U_S)v\rangle
   +\mathbb E|\operatorname{div}_{p_S}v|^2
   \ \le\ \mathbb E\big[\|\nabla v\|_{\rm HS}^2+
                          C(1+i)|v|^2\big],                           \tag{8}
$$
where $\operatorname{div}_{p}v=\operatorname{div}v+v\cdot\nabla\log p$. No restriction of support relative to $S$ is used. To see this write $k$ for the last product chord density conditional on all finer preparations. The conditional projections of $\operatorname{div}_k v$ onto $(V_i,W)$ and $(V_i,S)$ are exactly $\operatorname{div}_{p_W}v$ and $\operatorname{div}_{p_S}v$. Their difference is $v\cdot b$. By orthogonality the left side is the squared norm of the first projection. Use the [two integrations by parts for the product kernel](YM4_Fixed_Vector_RG.md#integration-by-parts-at-every-depth) before either projection. The Ricci bound is independent of the number of copies of the group, and the last log Hessian is link diagonal with operator bound $C(1+i)$. This proves (8). If a coarser output is retained as well, use its likelihood as an additional factor in both $p_W$ and $p_S$ followed by normalisation. The difference of their log Hessians at a common point is unchanged. The estimate (8) as written is averaged over coarser outputs.

The averaging in (7) cannot simply be omitted. At given $v,D$ write $s_k=\nabla\log k(v)$ and let $\mathbb E_D$ refer to the conditional distribution of the preparations given $V_i=v,D$. The exact formula is
$$
       \nabla^2 U_D(v)=
       \mathbb E_D[-\nabla^2\log k(v)]
                 -\operatorname{Cov}_D(s_k,s_k).                    \tag{9}
$$
The second term involves the same possible finer fields after imposing the observation. The one-step lower curvature bound for the integration at fixed blocking output acts on finer fluctuation variables. Equation (9) is a derivative in the retained field. Neither (7) nor (8) bounds the subtraction in (9) for each posterior. In particular (7) cannot be inserted into an inverse Hessian evaluated at the realised $W$.

## Direct bound on the response to revealing the row

For a bounded packet as in (6) let $g=f-P_S f$ and $m_i=P_{S,V_i}g$. Use $b$ of (7). One has the two exact identities
$$
 \nabla m_i=\mathbb E[(g-m_i)b\mid V_i,S]
 =\mathbb E[(m_{i^+}-m_i)\nabla\log k\mid V_i,S].
$$
The first follows by differentiating the $W$ likelihood at fixed $S$, since $g$ is $W$-measurable. For the second differentiate the last transition, which is independent of the microscopic observations conditional on the finer field and preparations. The derivative here is in the output variable. Put
$$
     \mathcal E_i(v)=\mathbb E\{\|\nabla v\|_{\rm HS}^2+
                                      C(1+i)|v|^2\}.
$$
The joint signed response, **including directions on the observed band**, satisfies
$$
 \boxed{\displaystyle
 \sum_{i\ge r,\ i<N}\ \sup_{v=v(V_i,S)}
 \frac{|\mathbb E[g\,v\cdot b]|^2}{\mathcal E_i(v)}
   \le C\|F\|_\infty^2\{a_r(1+r)^{65}+e^{-c r^{3/2}}\}.}           \tag{10}
$$
Take smooth directions of nonzero energy, allowing arbitrary measurable dependence on the sides. For complex quantities use conjugate pairings. Indeed $\mathbb E[g\,v\cdot b]=\mathbb E[v\cdot\nabla m_i]$. In the second identity add $\operatorname{div}v$ inside the pairing with $m_{i^+}-m_i$, which has conditional mean zero. Use the product-kernel divergence bound of (8) and Cauchy–Schwarz. Each quotient is at most $\|m_{i^+}-m_i\|_2^2$. Orthogonality follows by adjoining all coarser outputs to make the conditioning fields nested. Thus the sum is bounded by $\|g-m_r\|_2^2=\|f-P_{S,V_r}f\|_2^2$. This is at most the error from the full mesh alone, controlled by [the shifted-row estimate (11)](YM4_Regular_Tube_Coupling.md#repeated-sweeps).

There is a corresponding exact comparison at every fixed grid. Set $L=M_r-P_SM_r$ and take $v=v(V_r,S)$ with $-\operatorname{div}_{p_S}v=L$. For instance solve $\Delta z=-p_S L$ in mean-zero Haar space and take $v=p_S^{-1}\nabla z$. The integral of the right side is zero. At a fixed retained grid all densities here have a uniform positive lower bound and fixed derivative bounds by the final chord draw. The construction is measurable in $S$, and gauge averaging gives a covariant choice. Integration by parts gives
$$
 \mathbb E[\bar g L]=\mathbb E[\bar g\,v\cdot b].
$$
In fact the conditional mean of $\operatorname{div}_{p_W}v$ given $W$ is zero. The difference between the left side and $\|g\|_2^2$ is at most $C\|F\|_\infty^2(w_j^{1/4}+e^{-c r^{3/2}})$ by the projection comparison preceding (6). This calculation avoids solving any equation for the measure conditioned on the missing links. The Haar construction at a fixed grid does not give a uniform bound on $\mathcal E_r(v)$ as the number of retained links increases.
