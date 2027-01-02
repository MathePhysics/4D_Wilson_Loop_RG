# Finite detection can coexist with a positive OPE deficit

We check the distinction in [the fixed-separation argument](OPE_FINITE_SEPARATION.md#5-why-this-is-still-a-finite-family-statement) in a four-species version of [the flat-deficit example](OPE_FLAT_DEFICIT.md). Here every nonzero finite tensor of the chosen polynomial labels is detected by single fields. Nevertheless the smallest visible proportion in the two-point product spaces tends to zero at least geometrically. We can also compute a particular hidden component exactly.

The example has a restricted polynomial family. It is not a gauge theory and gives no counterexample to the Yang–Mills four-point identity.

## 1. Fields and the label restriction

Use $A,B$ with the positive spectral matrix and cross covariance of [the flat example, Section 1](OPE_FLAT_DEFICIT.md#1-a-flat-cross-correlation-with-a-positive-matrix-of-spectral-measures). Adjoin two independent species $C,D$ with the same diagonal spectral density on squared masses $s\geq1$, orthogonal to $A,B$ and to each other. Denote the common diagonal kernel by $K$, and the cross kernel of $A,B$ by $F$. Thus
$$
 K(r)=\frac{1}{6\pi^2}\int_1^\infty e^{-rE}(E^2-1)^{3/2}\,dE\;,\qquad
 F(r)=\frac{1}{4\pi^2}r^{-4}e^{-r-1/r}\; .
$$
The four by four spectral matrix is the earlier positive block and two identity entries. Its eigenvalues lie between $1/4$ and $7/4$. In particular a one-particle wave is zero in the physical norm exactly when each coordinate function is zero almost everywhere.

Use all Wick monomials in ordinary jets with even total count from $\{A,C\}$ and even total count from $\{B,D\}$, independently. A single scalar leg has weight two, and derivatives add one. Take linear combinations and include the identity. This is a ring for Wick multiplication. The two independent sign changes are not symmetries of the full covariance, because $F$ is nonzero. A contraction that breaks the two parities necessarily uses a cross edge $A,B$. All derivatives of that edge vanish to every order at coincidence. Therefore the [fixed-order expansion of the flat example](OPE_FLAT_DEFICIT.md#3-expansion-of-arbitrary-finite-products-at-fixed-order) applies unchanged. The Fock construction gives reflection positivity for the stated separated moments.

## 2. Every finite tensor is detected

We write $u_i(x)$ for the wave of species $i$ at $x$ and $\odot$ for the symmetric creation product as in [the flat example](OPE_FLAT_DEFICIT.md#2-reflection-space-and-the-labels). For a finite set of distinct positive-time positions the elementary waves and all their finite jet components are linearly independent. Indeed, in each species a putative finite relation is
$$
 \sum_j P_j(-E,i\mathbf k)
              e^{-t_j E+i\mathbf k\cdot\mathbf x_j}=0\; .
$$
Here the $P_j$ are ordinary polynomials of the four derivative variables. The support of $(E,\mathbf k)$ contains the open set $E>\sqrt{1+|\mathbf k|^2}$, and the relation holds there by continuity. The expression is entire, so the relation holds on every real line in these variables. Choose a direction for which the finitely many complex slopes of the exponentials are distinct. For a fixed base point, to isolate one slope apply the product over the other slopes $\lambda$ of $(d/dt-\lambda)^{l+1}$ with $l$ the largest polynomial degree. This kills those terms and acts invertibly on the polynomial multiplying the selected exponential after the exponential is factored out. Varying the base point gives $P_j=0$ for every $j$. This argument uses the continuous mass distribution, so no fixed-mass equation relates the derivative directions.

Consider a finite linear combination of products at distinct prescribed positions, collected as a nonzero tensor of the local Wick polynomials. Choose the largest total number of legs present. The corresponding component in Fock space comes solely from the terms of that number with **no** contractions. It is nonzero by the independence just proved and the polynomial algebra on a finite set of independent waves. Products using different locations are different monomials in these independent variables after collecting the local relations.

This top component belongs to the closed single-field space $\mathcal V$. Indeed its parities are allowed. The symmetric product of the elementary waves at independently variable positions is analytic throughout the positive half in every position, even at coincident arguments because there are no internal contractions in that tensor. Its Taylor coefficients about a common position are allowed single Wick products there. Applying $1-P$, with $P$ the projection onto $\mathcal V$, gives vanishing near coincidence and hence everywhere by continuation. Finally $\mathcal V$ reduces particle number, since it is spanned by the homogeneous single Wick products. Thus no lower sector can cancel the nonzero visible component. This proves finite detection at every geometry.

## 3. A missing sector with an explicit rate

Fix times $a>0$ and $a+t$ with $t>0$ at spatial zero, writing $x=ae_0$, $y=(a+t)e_0$. Use the two allowed fields $U=\mathcal N(AC)$ and $V=\mathcal N(BD)$. The only possible contraction between the two slots is $A,B$. Therefore
$$
 \begin{aligned}
 [U(x)V(y)]&=v_4+F(t)v_2\;,\\
 v_4&=u_A(x)\odot u_C(x)\odot u_B(y)\odot u_D(y)\;,\\
 v_2&=u_C(x)\odot u_D(y)\; .
 \end{aligned}
$$
By Section 2, $v_4\in\mathcal V$. The vector $v_2$ is orthogonal to the whole single-field space. Only its degree-two sector matters, and no allowed two-leg label contains both $C$ and $D$. Those two species are orthogonal to the other species, also for all derivatives. Hence
$$
 \|(1-P)[U(x)V(y)]\|^2=F(t)^2 K(2a)K(2a+2t)>0\; .
 \tag{1}
$$
This is a four-point deficit in the cyclic space of the declared family.

Let $W_m$ be the span of the products at $x,y$ with per-slot weights at most $m$, and $\alpha_m$ the smallest visible proportion in [equation (7) of the separation note](OPE_FINITE_SEPARATION.md#5-why-this-is-still-a-finite-family-statement). For $m\geq8$, approximate $v_4$ by moving its first two legs from $y$ to $x$ by the Taylor expansion about $y$. Precisely, use the analytic function
$$
 h(z)=u_A(y-z e_0)\odot u_C(y-z e_0)
                  \odot u_B(y)\odot u_D(y)\; .
$$
Choose $t<R<a+t$. On $|z|\leq R$ it is bounded in norm, and its Taylor polynomial through order $m-8$ at $z=t$ gives a single allowed field vector $s_m$ at $y$ of weight at most $m$. Include the identity at $x$ to regard $s_m$ as a member of $W_m$. Cauchy's estimate gives
$$
 \|v_4-s_m\|\leq C_{a,t,R}(t/R)^{m-7}\; .
$$
Set $w_m=[U(x)V(y)]-s_m$. Its visible norm is the last error and its invisible norm is the fixed positive square root of (1). In particular
$$
 0<\alpha_m\leq C'_{a,t,R}(t/R)^{2(m-7)}\; .
 \tag{2}
$$
In this example even a probe detecting **every** nonzero finite tensor at a suitable finite weight cannot establish the uniform inequality in [the separation note](OPE_FINITE_SEPARATION.md#5-why-this-is-still-a-finite-family-statement). In (2) the number of product positions is fixed at two. Increasing the orders of the derivatives at one position is enough to lose the lower bound.
