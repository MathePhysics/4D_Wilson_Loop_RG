# Positive-time correlations after a joint insertion

Use the [Euclidean kernel and column conventions](../09-Boundary-inequalities/AL_Euclidean.md#specifying-the-predictors-from-euclidean-data). All norms of columns are for $K_0$. Products of bounded kernels use the Gram rule. The estimate concerns the transfer to **all** outgoing energies up to a given level. It uses the two-sided hypothesis before taking these spectral projections.

## Statement for the sphere

Let $v=(a_{\rm in}-\omega(a_{\rm in}))1$ for a Hermitian admissible kernel at $(R,d)$. Take $d\le b\le a/8$, $a\le R/4$, a real even smooth $k$ supported in $(-1/4,1/4)$, and set
$$
      w=ibH\widehat k(bH)v,\qquad \delta_b=K_0(v,v)-K_b(v,v).
$$
At direction $n$ allow any joint kernels $Y_j$ from [the two displaced regions of (3)](../09-Boundary-inequalities/YM4_Angular_Average.md#the-inequality), with the additional restriction that they are assigned in $O_{C_0 R}$, $C_0$ fixed. In particular one can use both regions and any number of their bounded generators contained in that last cone. Take arbitrary finite lists with the two Gram bounds
$$
              \sum_j Y_j^*Y_j\le1,\qquad \sum_j Y_jY_j^*\le1 .
$$
For a single $Y$ this just says it is a contraction. Then with $Q_\lambda=\mathbf1_{[0,\lambda]}(H)$,
$$
 \boxed{\displaystyle
     \int_{S^2}\sup_{(Y_j)} \sum_j\|Q_\lambda Y_j w\|^2\,d\sigma(n)
       \le C\min\left(1,\frac b a (1+R\lambda)\right)\delta_b .} \tag{1}
$$
The supremum has a measurable majorant with the stated integral. In particular for $a=R/4$, $b=d\le R/32$ and $d\le s\le R$,
$$
 \boxed{\displaystyle
     \int_{S^2}\sup_{(Y_j)}\sum_j K_s(Y_j w,Y_j w)\,d\sigma(n)
                       \le C\frac d s\,\delta_d .}               \tag{2}
$$
The right hand side is independent of the norm of $a_{\rm in}$ and of the lengths of the lists. The heat in (2) acts **after** the insertions. An estimate for the vacuum matrix element alone would give just the projection to $H=0$ in (1).

## A bound for reversing the order on a positive-energy interval

If $Z_j$ are bounded kernels assigned in $O_L$, put $\xi=(Z_j1)_j$ and $\eta=(Z_j^*1)_j$. For numerical $C,c>0$ and $0<\gamma<1$ we have
$$
            \|Q_\lambda \xi\|
             \le C e^{c L\lambda}\|\xi\|^{1-\gamma}\|\eta\|^\gamma .
                                                                    \tag{3}
$$
Here and below spectral maps act componentwise. To verify this use a boost through zero along one fixed axis. Translate into the right wedge by $2L$ along that axis. The two-reflection identity [(82)](../../../FACTORIALITY_4D.md#L1656) for the translated column gives the norm bound $\|\xi\|^{1-y/\pi}\|\eta\|^{y/\pi}$ at imaginary part $0\le y\le\pi$ by spectral interpolation. Use the opposite wedge for negative imaginary parts. As in the [projected boost continuation](../09-Boundary-inequalities/YM4_Angular_Average.md#applying-the-estimate-to-a-wilson-column), apply $Q_\lambda$ and undo the transformed translation by a multiplier of norm at most $\exp(c L\lambda |y|)$ on the disc $|z|\le1/2$. The two continuations glue on the real diameter and represent $Q_\lambda B(z)\xi$ there. Apply the submean inequality to the logarithm of the norm on the circle of radius $1/4$. Equivalently pair with a fixed unit vector norming the centre first. The mean of $|y|/\pi$ on this circle is $\gamma=1/(2\pi^2)$. This proves (3), including the zero cases by continuity of the norm bound. In particular the only size needed for the adjoint is its vacuum column size.

## Frequency separation that preserves both orders

We prove a more general pointwise estimate. Let $w=B1$ where $B=B^*$ is assigned in $O_\rho$, use $G_n=\rho H-K_n$ of the angular estimate and $U(t)=e^{itG_n}$. Suppose $Y_j$ and both Gram bounds are as above, with assignments in $O_{C_1\rho}$ and
$$
                 [U(t) B U(-t),Y_j]=0,\qquad |t|\le\theta\le1 .    \tag{4}
$$
Both adjoints commute on that interval. Put
$$
     L_0=C_2(1+\rho\lambda)/\theta,\qquad
     W_L(n)=\|(1+|G_n|/L)^{-2}w\|.
$$
Then
$$
               \left(\sum_j\|Q_\lambda Y_j w\|^2\right)^{1/2}
                              \le C W_{L_0}(n) .                  \tag{5}
$$
Here $C_2$ is a sufficiently large fixed constant depending on $C_1$. This estimate works at an individual direction.

For clarity we construct the filters. For $L\ge L_0$ use $m=\lfloor\theta L/8\rfloor$ and the probability density
$$
              k_m(x)=c_m(\sin x/x)^{2m},\qquad
              p_L(g)=\int_{-\infty}^{g/L-2} k_m(x)\,dx .
$$
The fraction is defined by continuity at zero. One has $c_m\le C\sqrt m$ by integration over $|x|\le m^{-1/2}$. On $|x|\ge1$ the base is bounded by a constant strictly below one and also by $|x|^{-1}$. Hence the mass beyond $u\ge1$ on either side is at most $C e^{-c m}(1+u)^{-8}$, taking $C_2$ sufficiently large. Write $q_L=p_L-p_{2L}$, with each filter at its own order. The inverse transform of $q_L$ is integrable and supported in $[-\theta,\theta]$. Indeed its derivative in $g$ is a difference of scaled densities, each with Fourier support at most $2m/L\le\theta/4$ by the interval representation of the sine ratio. The difference $q_L$ itself is integrable, so its continuous inverse transform vanishes off the same interval.

Using the tails just proved gives
$$
   \begin{aligned}
       |q_L(g)|&\le C(1+|g|/L)^{-2},\\
       |q_L(g)|&\le C e^{-c\theta L}(1+|g|/L)^{-2}
                                                  &&(g\le L).
   \end{aligned}
$$
The [exact reflection law (5)](../09-Boundary-inequalities/YM4_Angular_Average.md#a-signed-frequency-weight) gives $d\nu_n(-g)=e^{-2\pi g}d\nu_n(g)$ at $g>0$ for the spectral measure on $w$. Consequently
$$
 \begin{split}
       \|(1-p_{L_0}(G_n))w\|&\le C W_{L_0}(n),\\
       \|q_L(G_n)w\|&\le C W_L(n),\\
       \|q_L(-G_n)w\|&\le C e^{-c\theta L}W_L(n).
 \end{split}                                                       \tag{6}
$$
In the first line use the right tail of $1-p_{L_0}$ on $g\ge3 L_0$ and use reflection on the negative half-line. In the last line the only part where the pointwise exponential bound need not hold is $g<-L$, which is exponentially suppressed by reflection.

For each $q_L$ integrate $U(t) B U(-t)$ against its inverse transform to give a bounded kernel $B_L$. Its column is $q_L(G_n)w$ and its adjoint column is $q_L(-G_n)w$ since the filter is real. The kernels $Z_j=Y_j B_L$ are all assigned in one $O_{C_3\rho}$ by the compact time interval of boosts. We have the **two** estimates
$$
  \begin{aligned}
       \sum_j \|Z_j1\|^2 &\le \|q_L(G_n)w\|^2 ,\\
       \sum_j \|Z_j^*1\|^2
          &=\sum_j\|Y_j^* B_L^*1\|^2\le\|q_L(-G_n)w\|^2.
  \end{aligned}
$$
The equality uses (4) before any spectral restriction. Applying (3) and (6) gives
$$
        \left(\sum_j \|Q_\lambda Y_j q_L(G_n)w\|^2\right)^{1/2}
                 \le C\exp(C_4\rho\lambda-c_4\theta L)\,W_L(n).   \tag{7}
$$
Thus the large positive boost frequencies cannot be converted to the indicated lower energies by choosing the joint insertions. Only the original reflected relation on $B$ was used to control their reversed order.

Take $C_2$ large enough to absorb the growing term in (7). Sum on $L=2^j L_0$ using $W_L(n)\le (L/L_0)^2 W_{L_0}(n)$. The filters telescope to $p_{L_0}$ since $p_L(g)\to0$ at every fixed $g$ and $0\le p_L\le1$. The first line of (6) and the first Gram bound control the remainder directly. This proves (5) in the ordinary joint norm without any limit in kernel norm.

## Returning to the spherical data

Dyadic summation of [(4) of the angular estimate](../09-Boundary-inequalities/YM4_Angular_Average.md#a-signed-frequency-weight) gives
$$
    \int W_{L_0}(n)^2\,d\sigma(n)
           \le C\langle w,(1+\rho H/L_0)^{-1}w\rangle .
$$
Take for $B$ the real differentiated average defining $w$, with $\rho=R+2b$ and $\theta=a/(16R)$. The two tip calculations of the angular estimate give exactly (4), including on the joint kernels. The last spectral bound and
$$
       \frac{(bE)^2|\widehat k(bE)|^2}{1+\rho E/L_0}
             \le C\min(1,bL_0/\rho)(1-e^{-bE})
$$
give (1). Finally integrate the squared output norms against $s e^{-s\lambda}\,d\lambda$ by the positive spectral formula for $e^{-sH}$. The same $Y_j$ are used throughout that integral, and (5) supplies a common majorant. This proves (2). All calculations take place on the selected Gram data after the ordered limits, including the vacuum columns of products defined by Gram multiplication. No local kernel has been replaced by a row function.

## Undifferentiated input and simultaneous shifts of the insertions

There is a separate estimate with no angular average. Let $w=B1$, $B=B^*$ and let $B,Y_j$ be assigned in $O_\rho$ with the two Gram bounds on $(Y_j)$. Suppose $Y_j$ commute with the time translates of $B$ for $|t|\le a$, $0<a\le\rho$. In particular $B$ can be the original centred admissible kernel with both allowed regions used at the indicated clearance. For $0<s\le\rho$, $p>0$,
$$
      \sum_j K_s(Y_j w,Y_j w)
          \le C_p\left\langle w,(1+(as/\rho) H)^{-p} w\right\rangle .       \tag{8}
$$
The right hand side uses only ordinary positive-time correlations, explicitly
$$
             \frac{C_p}{\Gamma(p)}
                    \int_0^\infty u^{p-1}e^{-u}K_{u as/\rho}(w,w)\,du .
$$
More generally, for $0<\nu<1$,
$$
      \sum_j K_s(Y_j w,Y_j w)
             \le C_\nu\langle w,\exp[-c_\nu((as/\rho)H)^\nu] w\rangle .
                                                                    \tag{9}
$$
The constants are numerical for fixed exponent. These estimates control suppression of **incoming high energies** even for the undifferentiated kernel.

Here is the scaling detail for (9). Use $g=aH$ as the variable in the [filters with exponential reverse tail](../09-Boundary-inequalities/YM4_Wilson_Transfer.md#a-real-time-filter-and-its-two-different-vacuum-sizes), taking support parameter one there and $\nu<\sigma<1$. Thus $q_L(aH)$ is realised by a time average with support in $[-a,a]$ and the constants in (4) there are numerical. Write $W=\|\exp[-c_0((as/\rho)H)^\nu]w\|$ and take dyadic $L\ge1$. For the product column $\xi_L=(Y_j q_L(aH)w)_j$ the two Gram bounds and (4) of that calculation give
$$
       \|\xi_L\|\le C e^{C c_0(s L/\rho)^\nu} W,\qquad
       \|\eta_L\|\le C e^{-c L} W,
$$
where $\eta_L$ is its adjoint column obtained by commuting the translated input through the other factors. Indeed the common high-energy tails absorb the weight since $s/\rho\le1$. Apply (3) in $O_{2\rho}$. With a sufficiently small fixed $c_1>0$,
$$
             \|Q_{c_1 L/\rho}\xi_L\|\le C e^{-c_2L} W .
$$
For $L\le\rho/s$ combine all the filters with the initial $1-p_1$ before taking any norms. Their single telescoped multiplier is a low cutoff with a common decaying tail, so the first Gram bound costs at most $C W$. For $L>\rho/s$ the portion above $c_1L/\rho$ costs at most $C e^{-c_1 s L/(2\rho)+C c_0(s L/\rho)^\nu}W$ after heat $s/2$. The lower portion has the exponential bound just proved. Summation in norm over those dyadic $L$ costs at most $C W$. This proves (9), after changing constants, and polynomial majorisation and the Laplace identity give (8). The same proof permits translating all $Y_j$ together in a smaller time window by retaining the remaining clearance.
