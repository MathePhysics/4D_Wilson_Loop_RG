# A current bound on the actual spatial row

Fix a physical period $P$ and the positive selectors at fixed parameters. Let $h$ be the microscopic mesh, $\beta=g_0^{-2}$ and $X_0$ the full row of spatial links. Take a bounded packet $F$ with $|F|\le M$ and let $W$ denote the selector weight, $0<d\le W\le D$. All these readings have a fixed positive clearance from the row on both sides of the circle. Write $\nu$ for the selected law, $\mu$ for its unselected version and $f=\mathbb E_\nu[F\mid X_0]$. Gradients on single links are in a fixed invariant metric, in angle units. Then
$$
 \boxed{\displaystyle
      \sup_e\mathbb E_\nu|\nabla_e f|^2
       \le C_{P,d,D,\ell}\,M^2(1+\beta) h^{5/2}
                     \sqrt{1+\log(P/h)}.}                           \tag{1}
$$
Here $\ell$ is a fixed positive clearance used below. This concerns the spatial link itself. The [integrated current estimate (H)](../09-Boundary-inequalities/YM4_Boundary_Correlation.md#a-local-correlation-inequality-to-try-on-the-wilson-layer) uses an auxiliary variable during a one-layer interpolation. No pointwise differentiation of that integrated bound is used.

## Direction of the transfer row

Use the vacuum-normalised one-step kernel $T$ on spatial Haar space, with the site gauge projection. Use also its temporal-gauge kernel $K$ with the same scalar normalisation and no site projection. Up to this constant,
$$
     K(x,y)=\exp\{-V(x)/2-V(y)/2+
                 \beta\sum_e\operatorname{Re}\operatorname{tr}(x_e y_e^{-1})\},
$$
where $V$ is the spatial Wilson action. This is the [Wilson plaquette product](../../../../Continuum%20Limit%20Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex#L89) in matching frames. By a site gauge change in $y$ the two kernels act identically on invariant inputs. All powers and heat traces in the argument are those of $T$.

Take $n$ with $nh$ tending to $\ell$ strictly below the two clearances and $4\ell<P$. In the real Hilbert space of row kernels in their second argument set
$$
 \Phi_x=T^n(x,\cdot),\quad b(x)=\|\Phi_x\|,\quad u_x=\Phi_x/b(x),\qquad
 g(y)=\|T^{n-1}(y,\cdot)\|,\quad v_y=T^{n-1}(y,\cdot)/g(y).
$$
These have positive denominators. Define
$$
 H(x)=\int K(x,y)g(y)\,dy,\qquad
 q_x(dy)=K(x,y)g(y)\,dy/H(x),\qquad
 m_x=\int v_y\,q_x(dy)=\Phi_x/H(x).
$$
In particular $H=Tg$. The following is an auxiliary positive integration on three rows of this same transfer. Use $x$ with density $H(x)^2/Z$, $Z=\|H\|^2$, and take $y,z$ independently with law $q_x$. Its joint density is
$$
             Z^{-1}g(y) K(y,x)K(x,z)g(z).                          \tag{2}
$$
Write $\mathbb E_*$ for this integration. The [fixed positive heat trace estimate](../../../FACTORIALITY_4D.md#L385) gives
$$
 1\le\operatorname{Tr} T^{2n}\le Z\le\operatorname{Tr} T^{2n-2}\le C,\qquad
 Z\mathbb E_*\|v_y-m_x\|^2
      = Z-\operatorname{Tr}T^{2n}\le C h .                          \tag{3}
$$
For the last bound use $1-\lambda^2\le 2(-\log\lambda)$ on positive transfer eigenvalues and absorb the energy by a shorter fixed heat interval. The zero eigenvalues are harmless for $n\ge2$.

Let $s_y=\nabla_x\log K(x,y)$ and $a_y=s_y-\mathbb E_*[s_y\mid x]$, with the analogous notation for $z$. Put $P_x=1-u_x\otimes u_x$. In each invariant coordinate $j$,
$$
                b(x)\partial_j u_x
         =H(x)\mathbb E_*[a_{y,j}P_x(v_y-m_x)\mid x].
$$
This follows by differentiating $\Phi_x$ and projecting off its component along itself. All functions are smooth at fixed cutoff. Squaring and summing gives the identity
$$
 \int b^2\|\nabla u_x\|_{\rm HS}^2\,dx
     = Z\mathbb E_*\big[(a_y\cdot a_z)
        \langle P_x(v_y-m_x),P_x(v_z-m_x)\rangle\big].                \tag{4}
$$
The second factor has modulus at most four, with first absolute moment at most $C h$ by (3) and conditional independence. Estimating the first factor by its pointwise maximum would pay the full row volume.

## Centring the force product

Write $N$ for the number of spatial links and define
$$
  L_e=\frac{\Delta_{x_e}(K(y,x)K(x,z))}{K(y,x)K(x,z)},\qquad
  L=\sum_e L_e .
$$
Here $\Delta$ is the invariant Laplacian, the sum of squares of invariant real derivatives. Under (2), $L_e$ has mean zero conditional on $y,z$ and the other links of $x$, by Haar integration. Also $|L_e|\le C(1+\beta)^2$, since only a bounded number of plaquettes meet $e$. Colour the spatial links with a bounded number of colours so no two of the same colour occur on the same plaquette. Conditional on $y,z$ and the complementary colours, all links in one colour are independent and so are the corresponding $L_e$. The bounded independent-variable exponential moment bound within a colour, followed by the triangle inequality over colours, gives
$$
             \|L\|_{L^p(*)}\le C(1+\beta)^2\sqrt{pN},\qquad p\ge2 .
$$
In detail, for a colour of size $k$ the conditional exponential moment of its sum at real $t$ is at most $\exp(Ct^2(1+\beta)^4 k)$ by centring and boundedness. This suffices for the power of $h$. To save one factor of the strength use the sharper bound, valid also for a sum $L_I$ over any subset $I$,
$$
          \|L_I\|_{L^p(*)}\le C(1+\beta)(\sqrt{p|I|}+p).
$$
Indeed let $A$ be the conditional one-link log density and $D_0$ a unit invariant direction. Two plaquette rows give $|D_0^2 A|\le C(1+\beta)$. Haar integration by parts gives $\mathbb E[(D_0 A)e^{tD_0 A}]=-t\mathbb E[(D_0^2 A)e^{tD_0 A}]$. Integrating the bound for the log moment derivative gives $\mathbb E e^{tD_0 A}\le e^{C(1+\beta)t^2}$ for both signs of $t$. Thus $L_e$ has a bounded exponential moment of its modulus divided by $C'(1+\beta)$, uniformly in the conditioned data. Its centring removes the linear term in the moment series. A colour sum of $k$ variables has exponential moment at most $\exp(C k(1+\beta)^2t^2)$ for $|t|\le c/(1+\beta)$. Optimise the exponential tail on this interval and integrate. This proves the sharper bound after summing the fixed number of colours.

The mixed term of $L$ in the independent pair $y,z$ given $x$ is **exactly** twice the force product:
$$
 2 a_y\cdot a_z =
 L-\mathbb E_*[L\mid x,y]-\mathbb E_*[L\mid x,z]+\mathbb E_*[L\mid x].    \tag{5}
$$
Indeed the log Laplacians and the two individual score squares each depend on only one member of the pair. Only $2s_y\cdot s_z$ remains under the subtraction. In particular the $L^p$ bound for $L$ applies to the product with a factor two. This use of the divergence term avoids needing any decay estimate for the correlations of the individual score squares.

Apply Hölder in (4) with $p=\max(2,1+\log(P/h))$. The conjugate norm of the second factor is at most $C h^{1-1/p}\le C_P h$. Thus
$$
              \int b^2\|\nabla u_x\|_{\rm HS}^2\,dx
                  \le C(1+\beta) h\sqrt{pN}.                        \tag{6}
$$
Because $u$ is the *empty* transfer row, the integral for a particular spatial link is constant over all translates of its orientation. Divide (6) by $(P/h)^3$. This step is independent of the support and shape of the later packet.

## Return to the selected conditional prediction

Use $B=T^{P/h-2n}$ and let $B_F$ be the intervening kernel with weight $WF$, $B_1$ with $W$. Then
$$
         f(x)=\frac{\langle u_x,B_F u_x\rangle}{\langle u_x,B_1u_x\rangle},
       \qquad |B_F|\le MD B,\quad dB\le B_1\le DB
$$
with pointwise kernel domination. Put $q=\langle u_x,Bu_x\rangle$. The numerator derivative in a link direction is at most $2MD\sqrt q\,\|\partial u_x\|$ because $u_x\ge0$ and $\|Bu_x\|^2\le q$. The denominator derivative has the same bound without $M$. The quotient rule and $|f|\le M$ therefore give
$$
             q\,|\partial f|^2\le C_{d,D} M^2\|\partial u_x\|^2.
$$
The actual selected row density is at most $C_{d,D} b(x)^2 q$, by $\operatorname{Tr} T^{P/h}\ge1$. This cancels the denominator weight exactly. Apply the translated single-link version of (6) to obtain (1).

For a spherical strip of spatial width $O(w)$, $h\le w\ll R$, it follows that
$$
  \frac{w}{h\beta}\sum_{e\ {\rm in\ strip}}\mathbb E_\nu|\nabla_e f|^2
          \le C M^2 w^2 h^{-3/2}\sqrt{1+\log(P/h)}.                 \tag{7}
$$
Here $\beta\ge1$ at late cutoffs. The left side is the expected size of the current term in [the nonlinear trace inequality (6)](YM4_Covariant_Aperture.md) at the microscopic mesh: $J_e=h^{-2}\nabla_e f$ in that normalisation. On the slow diagonal $w=h^{1-o(1)}$ it is $O(h^{1/2-o(1)})$. Formula (7) is a current estimate, not an assertion of the Hessian comparison at this mesh. At a retained mesh the interaction and conditional density change. All statements apply to bounded restarts before removing their depth by reflected approximation.
