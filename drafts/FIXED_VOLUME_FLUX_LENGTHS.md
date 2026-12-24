# Varying one direction transverse to a magnetic flux

This tests a possible route to strictness in [the magnetic comparison](FIXED_VOLUME_FLUX_ENERGIES.md). Compare fixed positive lengths, with one common bare history. Use $x$ for the spatial period in direction one and hold the others fixed. Use the measurements on **one distinguished time face**. Write $u=(m_{12},m_{13})$, $v=m_{23}$ as before. Take $w=0$ and fix $u_*\ne0$. At time period $t$ put

$$
       D_t(x)=Z_t(x;0,0)-Z_t(x;u_*,0),
$$

where each sector mass is unnormalised apart from the **same** bulk subtraction proportional to the four-volume. The sign in (E4) alone is insufficient for varying $x$.

## 1. Unequal halves

Use a common subsequence of finite normalised masses at the required fixed lengths. For two positive lengths $a,b$ take spatial cylinders of these widths, with the two reflecting planes held fixed at $q$. Use half the plane weights at each end and denote the positive total masses by $A_i(q)$ for $i=a,b$, including the common bulk subtraction. Let $\mu_i^q$ be the conditional probability on one half. Then $\int A_i A_j\,dq$ is the unmarked mass at length $i+j$ by reflection. The conditional law of the distinguished face's halves is obtained by restriction. The labels use those halves only.

For a transverse character $\chi$ let $f(U,V)$ be $1_{\{v=0\}}\chi(u)$ on the face glued from $U$ and the reflected $V$. By (E3), on good triples $f(U,V)=f(U,W)\overline{f(V,W)}$. This holds for unequal widths by the same cochain calculation. Place the origins at one shared wall and identify the two parallel walls across the three gluings. The period integral divides into the two strips with opposite orientations. For precision, the repair supports at the walls require the separate check below.

Use the larger of the two layer counts $N$ for a common comparison half. For a half of $n$ layers pull back its cochains by $i\mapsto\lfloor i n/N\rfloor$ along the cut direction and the identity on the others. Collapsed cells have zero pullback value in their dimension. This is a cellular chain map in the forward direction and the pullback commutes with $d$. The induced maps on the coordinate periods have degree one. Each half is pulled back in its own outward coordinates before reflection. This operation is for the cochain identity only and changes no integration variables. Preimage diameters and counts of cells in each fibre grow by at most a fixed factor depending on the two widths. In the proof of (M2) take the fixed checking radius large enough for these factors. More directly, the pullback of each repair is near a union of bounded boxes about the pulled back marked centres. A box of checking radius maps into a box of at most that radius plus two. Thus the union of the three repairs and the reflected one still has bounded clusters by the exploration proof of (M3), increasing the radius after bounding the fibre sizes. Apply the alternating-sum and tangential arguments of (E3) on the common grid.

For arbitrary complex coefficients $c_a,c_b$ put $M(q)=\sum_i |c_i|A_i(q)$ and use $W$ from the mixture $\sum_i |c_i|A_i(q)\mu_i^q/M(q)$, ignoring $M=0$. Replace $f(U,V)$ by its factored form in

$$
   \int\sum_{i,j} c_i\bar c_j A_i(q)A_j(q)
        \mathbb E_{\mu_i^q\otimes\mu_j^q} f(U,V)\,dq .
$$

This gives the integral of the squared modulus of $\sum_i c_i A_i(q)\mathbb E_{\mu_i^q} f(U,W)$ over $q,W$. The error is bounded by six times

$$
   \sum_{i,j}|c_i c_j|\int A_i A_j
                \Pr_{\mu_i^q\otimes\mu_j^q}\{\text{bad pair}\}\,dq .
$$

Indeed for each of the three possible bad pairs the third marginal sums out in the absolute mixture. Each integral tends to zero by (M2) and the fixed-size mass bound. There is no assertion about conditional probabilities at individual wall configurations.

It follows that the matrix of limiting Fourier masses evaluated at $i+j$ is positive semidefinite. Reflection conjugates the transverse character. On a single circle the coefficient is real by reflection. Summing with the nonnegative weights $(1-\operatorname{Re}\chi(u_*))/|\Gamma|^2$ proves

$$
                 D_t(a+b)^2\le D_t(2a)D_t(2b).
 \tag{D1}
$$

The argument uses compatible integer grid halves, with $t$ fixed in this limit. A countable family of such comparisons can be made on a common extraction. The tiling used in (M1) requires an even number of cells of microscopic width $L$ in each full direction. Evenness of the layer count alone does not suffice for that proof. For a single rounded comparison one can take both half-width counts divisible by $2L$ and form the sums exactly at the cutoff. For the simultaneous conclusions below use the stated dense grid. At each fixed grid length the needed divisibilities then hold for all sufficiently late cutoffs.

## 2. Propagation near one size

For specificity use lengths $x$ in $R\mathbb Z[1/L]$ in a compact positive interval, and $t=lR$. Use the same bulk subtraction as above, for example the log pressure of a fixed compatible reference cube. Let $Z_t(x)$ be the full trace and

$$
        p(x)=\lim_{l\to\infty}(lR)^{-1}\log Z_{lR}(x).
$$

This is minus the bottom energy in the common subtraction. It exists at each of these lengths. Indeed at the cutoff write $\log Z_t=t p_K^*(x)+\log F_K(t;x)$ in vacuum units. The pressure bound and the shorter heat trace bound on compact positive lengths bound $p_K^*$ locally uniformly. Extract simultaneously with the ordered spectra. In these units $Z_t=e^{t p(x)}F(t;x)$. The [fixed-size trace argument](FIXED_VOLUME_GAP.md#1-only-a-pressure-difference-is-needed) works unchanged by sandwiching the sides between two compatible cubes. The same applies to the construction of the flux projections with the bounded aspect ratios required at each fixed $l$. Convexity of $\log Z_t$ in $x$ follows from the ordinary positive transfer in that direction. Taking $l\to\infty$ gives local convexity and continuity of $p$ on the dense length grid. For instance bounded values on an enlarged interval bound all interior secants by the two outside secants, using rational interpolation on this grid.

Assume equality of the two ground multiplicities at $x_0$. Let $m_*>0$ be a lower bound on all strictly positive excitation energies there. Then

$$
       0\le D_t(x_0)\le F(R;x_0)e^{t p(x_0)-(t-R)m_*}.
$$

For $y$ near $x_0$ put $z=2y-x_0$. Use (D1) with $2a=x_0$ and $2b=z$, and $D_t(z)\le Z_t(z)$. This gives

$$
 e^{-tp(y)}D_t(y)
 \le \sqrt{F(R;x_0)F(R;z)}\,e^{Rm_*/2}
    \exp\left[-\frac t2\big(m_* - p(x_0)-p(z)+2p(y)\big)\right].
 \tag{D2}
$$

By continuity the exponent is strictly negative in a neighbourhood on the common length grid. The normalised left side tends to the difference of the two ground multiplicities. Therefore they remain equal there along the extraction. More is true. At $y$ the signed difference of the two sector spectra has zero coefficients at every excitation energy strictly below

$$
               \frac12\big(m_* -p(x_0)-p(z)+2p(y)\big).
$$

Otherwise multiply the signed trace by the exponential of the first unmatched excitation energy, including the vacuum subtraction. The limit is the nonzero integer multiplicity difference, contradicting (D2). This argument permits repeated eigenvalues and does not assume continuity of individual labelled eigenvectors.

For a flux supported on one coordinate pair the same argument can be repeated in the second coordinate of that pair. In a sufficiently small first interval retain a common positive bound in (D2), and use this bound for the signed trace in the second application. The pressure is locally uniformly Lipschitz in the two lengths by separate convexity and the compact bounds. This proves equality on the two-dimensional grid in a neighbourhood for that coordinate pair. It does not vary the third, tangential spatial period. For a general flux with nonzero tangential component the difference used in (D1) compares transverse fluxes at fixed tangential flux. It is not in general the difference from the all-zero sector.

## 3. Limit of this argument

The right side of (D2) controls the signed trace only while the curvature loss of the unmarked pressure is below the available energy window. The proof gives no uniform window along an arbitrary path of shapes. A first unmatched level could descend to the ground at an accumulation point. The inequality alone also allows identical spectra on an interval. In particular it cannot be used to infer strict inequality at the original cube just by pointing to a smaller cube with different flux weights. A separating estimate in a connected region with a controlled continuation, or a direct nonzero contribution at the ground energy, is still needed.
