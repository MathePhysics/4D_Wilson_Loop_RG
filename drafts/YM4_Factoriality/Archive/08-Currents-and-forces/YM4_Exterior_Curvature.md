# Exterior time weights on the Wilson row

Use the notation and assumptions of [the endpoint current calculation](YM4_Row_Current_Endpoint.md). The estimates below are at fixed physical period $P$, with fixed positive selector bounds and $h$ the microscopic mesh. Let $I$ be a set of spatial links on a time face and put
$$
     A_I=(1+\beta)|I|h^{5/2}\sqrt{1+\log(P/h)} .
$$
For $I$ in a spherical layer of width $w=h^{1-o(1)}$, $A_I=O(h^{1/2-o(1)})$ by the bare window. The conclusions concern the original transfer; no regularity restriction on the links is imposed.

## The curvature lost on integrating the far row

For $nh$ bounded above and below by fixed positive lengths, let $B(x,r)=T^n(x,r)$, $b(x)^2=\int B(x,r)^2dr$ and $u_x(r)=B(x,r)/b(x)$. Define $E=-\log b$ and $E_r=-\log B(\cdot,r)$. Conditional expectations over $r$ in this section are with probability $u_x(r)^2dr$. Log differentiation at fixed lattice gives
$$
   \mathbb E[\nabla_I^2 E_r\mid x]-\nabla_I^2 E
     =2\operatorname{Cov}(\nabla_I E_r\mid x)
     =2\int \nabla_I u_x(r)\otimes\nabla_I u_x(r)\,dr .              \tag{1}
$$
The row law on the doubled interval is $b^2 dx/\operatorname{Tr}T^{2n}$. In this law the mean trace of (1) is at most $C A_I$ by [the single-link consequence of (6)](YM4_Row_Current_Endpoint.md#centring-the-force-product). In particular the error in the Hessian pairing with *any* direction $v(x)$ of norm at most one supported on $I$ is at most $C A_I$ in first mean. There is no dimension factor beyond $|I|$ in $A_I$. This estimates the negative covariance in the exact formula for the integrated action.

## Coupling of two ends through the long arc

Let the short interval be $l\ge1$ steps with $lh\to0$, with both selectors in its complementary arc at fixed clearance. The exterior kernel on this interval is
$$
    D(x,y)=b(x)b(y)q(x,y),\qquad q(x,y)=\langle u_x,C u_y\rangle,
$$
using $nh$ below the clearance. The middle operator $C$ includes the actual selectors and has norm bounded by their supremum by kernel domination. Use the true end law of density proportional to $T^l(y,x)D(x,y)$. The normaliser is at least the positive lower selector bound. Write $d(x)=\|\nabla_I u_x\|_{\rm HS}$. Differentiation gives
$$
         |\nabla_{x,I} q|\le C_0 d(x),\qquad
         \|\nabla_{x,I}\nabla_{y,I} q\|_{\rm HS}\le C_0 d(x)d(y).
$$
Since $0<q\le C_0$, this proves
$$
 \mathbb E|\nabla_{x,I}\log q|
 +\mathbb E\|\nabla_{x,I}\nabla_{y,I}\log D\|_{\rm HS}^{1/2}
                 \le C\sqrt{A_I}.                                 \tag{2}
$$
Indeed the square root of the mixed log derivative is at most $C\sqrt{d(x)d(y)}/q$. In both integrals the factor $q$ cancels in the end density. Apply transfer contraction to $b d,b$ in the first and $b\sqrt d,b\sqrt d$ in the second, using $\int b^2d^2\le C A_I$. The same first-derivative bound holds at $y$. This proves smallness of the mixed Hessian in probability, with no uniform lower bound on an end density. The first derivatives in (2) concern the ratio to the two *individual* weights $b$.

## Size of the one-end term

There is a separate bound for the Hessian of $E_r$ averaged under $B(x,r)^2dx\,dr/\operatorname{Tr}T^{2n}$:
$$
          \mathbb E\|\nabla_I^2 E_r\|_{\rm HS}^2
                         \le C(1+\beta)^2 |I|.                     \tag{3}
$$
For this calculation keep the first internal rows $y,z$ in the two equal arcs, in matching temporal gauges. Given $x,r$ they are independent with density proportional to $K(x,y)T^{n-1}(y,r)$ on each arc. In the joint law the conditional density at $x$ given $y,z,r$ is proportional to $K(y,x)K(x,z)$. The score of the first step is $s_y=\nabla_{x,I}\log K(x,y)$. The Hessian of $\log B(x,r)$ is the mean Hessian of $\log K(x,y)$ plus $\operatorname{Cov}(s_y\mid x,r)$. The first matrix has bounded row degree and entries of size at most $C(1+\beta)$ before averaging. The squared Hilbert–Schmidt norm of the second equals
$$
     \mathbb E\big[|a_y\cdot a_z|^2\mid x,r\big],\qquad
                a_y=s_y-\mathbb E[s_y\mid x,r].
$$
Apply the centred product identity (5) of the endpoint calculation conditional on $x,r$ and its colour estimate for $L_I$ at $p=2$. The proof there only needs the two conditional laws just specified. This yields (3). The trace bound in (1) also gives a bound $C(1+\beta)\sqrt{|I|}+C A_I$ for the mean Hilbert–Schmidt norm of the marginal Hessian of $E$ on the doubled interval.

Equation (3) is a size estimate. It supplies neither a positive lower bound on $\nabla_I^2 E_r$ nor smallness relative to the interior energy. In particular even (1) and (2) together do not justify omitting the diagonal end weights in [the nonlinear aperture inequality](YM4_Covariant_Aperture.md). The distinction is important for the transfer of the estimate to the selected conditional variance.
