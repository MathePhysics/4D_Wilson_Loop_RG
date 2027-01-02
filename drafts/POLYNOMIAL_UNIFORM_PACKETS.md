# What F's sampling gives for a whole bounded table

This note combines [F's reverse sampling and graph lemma](YM4_Factoriality/YM4_Factoriality.tex#L387) with the [tensor measurements](POLYNOMIAL_TENSOR_MEASUREMENTS.md). It is auxiliary to [the direct comparison at Section 13](POLYNOMIAL_FACTORIALITY_REPLACEMENT.md). In particular it matters here which scale is being sent to zero.

## 1. A uniform assertion

Take a fixed closed rectangular box $D$ strictly in the positive Euclidean half-space. Work in the selected Wilson vacuum representation. With $a=a_q$ write $\mathscr B_q(D)$ for the real packets of modulus at most one on the microscopic links of $aD$. These can vary with the cutoff. Take their reflection columns with the order of limits in [F, lines 138–144](YM4_Factoriality/YM4_Factoriality.tex#L138). Private randomness, if present, is averaged first. For every $\eta>0$ the argument gives
$$
 \lim_{q\to\infty}\ \sup_{B\in\mathscr B_q(D)}
       \operatorname{dist}_{\mathbb R}
         ([B],K_N(O_{a_q q^{1+\eta}}))=0.                         \tag{1}
$$
Here $N$ is the net of all polynomial graphs, $K_N$ its real vacuum space as in [the local test](POLYNOMIAL_FACTORIALITY_LOCAL.md#5-a-local-test-involving-only-real-vacuum-vectors). We use the detecting representation and the common gauges and blocking of the tensor note. The formal statement for complex inputs uses the complex closed global polynomial sector instead. The measure of complexity in (1) is just the bound one. The packet may already include the entire output of a finite stochastic decoder with its seeds integrated out.

## 2. Two separated patches

Take the reached mesh $a_p=a_q/R$, with $R\asymp(\log q)^b$ on the common grids. Use a slightly enlarged box about each of $D$ and its reflection, still strictly separated. The same reasoning below applies to one such box against any fixed tensor probe lying strictly in the other half. Average a packet over the microscopic gauge group at the vertices of its support. This does not change its reflection column. Indeed every opposite-side bounded test is untouched by these rotations at the cutoff, and those columns are total by [F's row lemma](YM4_Factoriality/YM4_Factoriality.tex#L1427).

First take ordinary comparison probability. For bounded inputs the change from the selected law is exponentially small by [the shrinking-box comparison](POLYNOMIAL_SELECTED_MEASUREMENTS.md#1-comparison-on-a-shrinking-box). In a pairing with a tensor probe, first clip it at $q^A$ with $A$ fixed sufficiently large for this probe. Its fourth moment grows at most polynomially in both laws. The clipping error in first norm tends to zero. The variation estimate now applies to the whole joint integrand, including the packet. No clipping is needed in the limit of the separate conditional mean.

### Choice of the margin in the sampling argument

We give explicitly the minor change in [F, line 391](YM4_Factoriality/YM4_Factoriality.tex#L391) for polylogarithmic boxes. The needed accuracy in that argument is $O_D(p^{-D})$ for every fixed $D$. Write $h=\log(2+p)$ and take a margin $h^s$ in $p$ units, with $s$ fixed large and then $b>s+2$. For the steps with $a_p/a_k\le p^{160}$ take the margins $c_0 h^s(a_p/a_k)^{1/2}$ in the successive grids. Their physical sum fits the prescribed margin. All positions involved, including a fixed polynomial enlargement, are polynomially numerous in $p$, and $k=p+O(\log p)$.

Use F's regular event on that enlargement. A fixed-threshold bad plaquette or large last noise has cost $e^{-c p}$ per prescribed position by [F, lines 332–334](YM4_Factoriality/YM4_Factoriality.tex#L332). For the regular chart with logs bounded by $X_k^{-1/2}h^{C}$ one may instead use F's logarithmic cell bound in line 391. The ordinary exponential tails beyond $h^{s/3}$ cost at most a polynomial in $p$ times $\exp(-c h^{s/3})$. The exclusion of mandatory components uses the same larger polynomial enlargement as in F before making this truncation. In the exchange for one sampling block, retain a regular band of width comparable to the new margin. The cost of the covariance bound [F, lines 360–364](YM4_Factoriality/YM4_Factoriality.tex#L360) there is at most a polynomial times $\exp(-c h^s)$, before the truncation error. The polynomial factors include the size of the varied region and the strength. Thus $s>3$ large enough for the ordinary truncation and the regular band suffices even after the block count. At the still finer steps use the unchanged full ranges of F. Their physical sum in $p$ units is $O((p+\log p)^{60}p^{-160})$. The error bound at those steps is already summable including the count of cells. These are exactly the range and error sums needed for the replacement of draws in F.

The two enlarged patches therefore admit separate reverse draws given $V_p$, to negligible integrated error. In particular, write $f_q$ for the conditional mean of the packet from the first local draw, a function of the links of its enlarged reached box. It has modulus at most one. Use the reflected rule for the other patch. The error in the joint probability of the two boxes with $V_p$ retained is negligible, including after fixed polynomial clipping. In mixed tests one can restore the exact conditional mean of the probe by comparing the marginal with $V_p$ retained and disintegrating. This is the same use of the reverse law as in [F, line 2025](YM4_Factoriality/YM4_Factoriality.tex#L2025). The exact packet conditional mean is gauge invariant by equivariance. The local version can be averaged over the gauge group on its graph, extending the site transformations to the full grid. The first-norm error cannot increase under this averaging.

## 3. Using the same Gaussian in both tests

Take one tree on the two reached boxes, obtained by joining their separate trees with a path. The fundamental cycles of either box still lie in that box. Apply [F, the graph lemma](YM4_Factoriality/YM4_Factoriality.tex#L448) on the enlarged graph, which has only polylogarithmic side. In the tree frame $f_q$ becomes a bounded function of the exponentiated Gaussian chord coordinates. It is invariant under simultaneous adjoint rotations. It may depend on all of the coordinates without any continuity estimate. Call the resulting function $F_q$.

For the reflected square, the tolerance and negligible excess of the graph lemma cost $o(1)$ by boundedness. For a tensor probe $Y_q$ use (3) of [the tensor calculation](POLYNOMIAL_TENSOR_MEASUREMENTS.md#2-conditional-mean-on-the-reached-grid) before the graph comparison. The resulting polynomial has bounded second moment. The density tolerance multiplies its first norm. On the negligible excess use the polynomial bound for the clipped coordinates, then remove the Gaussian cut by its tail. Thus, writing $L_q$ for the ordinary tensor polynomial on the opposite Gaussian graph and $\Theta$ for reflected conjugation, we have
$$
  \|[B]\|^2=\mathbb E_{\rm G}[(\Theta F_q)F_q]+o(1),\qquad
  \langle y_q,[B]\rangle=\mathbb E_{\rm G}[L_q F_q]+o(1).
                                                                    \tag{2}
$$
For the second formula $L_q$ carries the reflected probe. All approximations before inserting that probe have an error independent of the packet. There is no assertion of uniformity over the order of the probe. The same $F_q$ works for the two pairings. Use the original local draw about the packet with fixed spare margin on its own side of the cut. Extra boxes on the other side do not enter its inputs. For each fixed $q$ take the inner ordered limits in (2). The Gaussian coordinate space is finite dimensional at that $q$. If the bounded functions on it depend on the cutoff, take a weak $L^2$ limit under the Gaussian law. For the reflected pairing this is legitimate since the cross contraction is strictly less than one on the finite-dimensional separated graphs. Its tensor powers have geometrically decreasing norms, hence its action on the full Gaussian function space is compact. Alternatively choose a diagonal sequence for the scalar pairings against a countable dense family of probes. For the reflected copy the reference law and the tree may be taken by exact reflection throughout.

By [the Gaussian estimate](POLYNOMIAL_GAUSSIAN_BOXES.md#4-the-reflection-vector), every sequence of packets at $q\to\infty$ has a subsequence on which (2) converges to
$$
                        \|v\|^2,\qquad \langle y,v\rangle
$$
for one invariant free vector $v$ and the corresponding free probe $y$. Use the same subsequence for the countable family. The smooth current tensors in $L_q$ have the stated limits with their internal pairings by the smooth-current covariance computation. The corresponding probe Gram matrices converge by [the two-slot argument](POLYNOMIAL_TENSOR_MEASUREMENTS.md#3-comparison-with-the-polynomial-columns).

## 4. Uniformity by contradiction

If (1) failed, take a sequence with distance at least $\delta>0$ and extract the preceding subsequence. Choose one finite real combination of the free probes at distance less than $\delta/3$ from $v$ by [their totality](POLYNOMIAL_TENSOR_MEASUREMENTS.md#4-a-total-family-using-one-spatial-time). Use these same coefficients in the measured columns. By (2) and the Gram convergence the limiting error norm is less than $\delta/3$. By (4) of the tensor note the combination is at distance tending to zero from the required polynomial real space. This contradicts the lower bound. The argument applies to arbitrarily many decision variables in the original bounded table.

One can replace the real space in (1) by the span of the vacuum and all the single polynomial columns through fixed weight $d$ at scaled time one, provided one takes $\lim_{d\to\infty}\limsup_{q\to\infty}$. Indeed the approximation of the finitely many probe columns by points uses only finitely many weights for the prescribed tolerance. Failure of the iterated assertion would provide a sequence $d\to\infty$ to which the same contradiction applies.

## 5. Where uniformity ends

For example fix a bounded function of all the measurements in a ball of radius $a_q$ and in a time window of width $a_q$ placed at time $3a_q$. The measurements may use a much finer resolution $i$ depending on $q$ and their number may increase without bound. As long as their microscopic supports stay in that window with a fixed scaled enlargement, their bounded table is covered by (1).

The prediction required at the end of [F's proof](YM4_Factoriality/YM4_Factoriality.tex#L2134) instead has a **fixed physical target** while the measurement mesh tends to zero. Taking $q$ to be the measurement index in (1) would let the rescaled target grow. Keeping $q$ fixed would remove the limiting parameter. Nor does (1) give probabilities of substituted measurement values under the same coupling with the reached links. These distinctions remain even if the distance in (1) is very small. They are why we return to the actual per-link comparison of Section 13 for the equality question.
