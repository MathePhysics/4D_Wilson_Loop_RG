# Defects at nested positions of the noisy straight history

Use the unselected periodic probability and the ordinary straight auxiliary chain of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1544) with mesh $a_j=uL^{-j}$. The initial step may be combined. Use the freedom to take the fixed positive noise time $s$ sufficiently small in the construction. All constants concern the ensuing **one** choice. We keep the actual positions of its blocks and all intermediate random choices. The input law has no dependence on this choice. Write $f_p(U)=\|1-U(\partial p)\|$ and $N_e$ for the right chord multiplier of a normalised noise draw, so that the final output is its actual drift centre times $N_e$. In particular the law of $N_e$ given all preparations is the fixed centred chord probability.

Fix $\eta>0$, an arbitrary physical point $o$ and any constant $A$. Use reached indices between $\eta K$ and $K-C_0\log K$. The constant $C_0$ may be increased depending on $A$ below. At a specified index $j$ include the grids $k$ with $|j-k|\le A\log K$ and positions within $K^A a_j$ of $o$. Let $B_j$ be the event of any of
$$
        f_p(V_k)> (\log K)^{B}/\sqrt{X_k},\qquad
        \|1-N_e\|>(\log K)^B/\sqrt{X_k}
$$
there. There are fixed $B,C_0,C_1$ and $\gamma>3$ with the following property. There are functions $0\le D_j\le1$ of the microscopic field in
$$
          K^{-C_1} a_j < |x-o|_\infty < K^{C_1}a_j                  \tag{1}
$$
such that
$$
  \mathbb P(B_j\mid U)\le D_j(U)+e^{-c(\log K)^\gamma},\qquad
  \mathbb E\prod_{j\in J}D_j\le e^{-c |J|(\log K)^\gamma}             \tag{2}
$$
when successive indices of $J$ are separated by $C_2\log K$, with $C_2$ a sufficiently large fixed constant. The same bounds apply with independent copies, or to a fixed polynomial union over choices of positions in the indicated ranges. One can increase the log exponents in (2) by increasing $B$. In particular the central parts of the relevant grid neighbourhoods need no regularity assumption on the microscopic field inside the inner boundary of (1).

## A deterministic estimate in the presence of the drift

Write $U'$ for one ordinary step's input, $W$ for the projected array just before drift and $V$ for the realised output. The fibrewise bound of [IV, pointwise contraction](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1936) gives
$$
                  f(W)\le M f(U'),\qquad \|M\|_{1\to1}\le 1/16 .
$$
The matrix is nonnegative of fixed range in output units and may depend on every realised branch. With several ordinary projections before one noise use their product, by [the positive majorants](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2625). This assertion does not use the sharp initial step.

At the start of the flow the gated gradient has the bound
$$
                |G_e(W)|\le C\sum_p e^{-c d(e,p)} f_p(W).
$$
In a passing neighbourhood use the [first derivative estimate](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1961). More precisely fold a passing cube centred at the link of radius comparable to the distance to the closest failed neighbourhood. Folding moves the defects to reflected positions and the weights give at most a constant times the same convolution with a reduced exponent. The records omitted or changed have a determining set reaching the complement, with total bound exponential in that distance. A failed neighbourhood contains a defect above the fixed decision threshold, which pays for this tail after reducing the exponent. At bounded distance use the gated bound $C\delta$ and the fixed threshold, and for an everywhere passing array use the periodised estimate. This also applies to the averaged continuation of [IV](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1761).

For the implicit and integrated equations with those masks use the weighted sup norm about a fixed link $e$ with a smaller exponent. As in [the noise transport proof](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701), the displacements obey a bound by $C s$ times the starting gradient in this norm plus $C s$ times the displacements. Absorb and use the preceding convolution bound. Each plaquette has four edges and chord discrepancies add under telescoping. Consequently
$$
     f(V)\le (1+C s\, H) M f(U') +C\left(\sum_{e\in\partial p}\|1-N_e\|\right)_p,
           \qquad 0\le H_{pq}\le C e^{-c d(p,q)}.                \tag{3}
$$
Here $1$ is the identity matrix. The constants are fixed on the allowed small interval of noise times, since the derivative bounds are on the stationary fixed charts at fixed masks. Choose $s$ so the first matrix has column sums at most $1/4$ uniformly. All distances in that kernel are in output units with the input positions scaled accordingly. The column estimate is in the counting norm on the two actual grids.

## Moving a witness away from the point

Take $b$ a compatible integer comparable to $(\log K)^6$ and $D=C_* b$ with $C_*$ large. Use the actual spatial and temporal centre $o$, independent of every auxiliary choice. Let $F_l$ be the sum of the defects at distance at most $D a_l$ from it. In (3) sum the output over this set. The part from the corresponding finer set costs at most $F_{l^+}/4$. Outside that finer set and up to $C D$ finer units, suppose every plaquette defect is at most
$$
                       t_l=(\log K)^{20}/\sqrt{X_l}.
$$
This part costs at most $C D^4 t_l$. Beyond $C D$ use the exponential tail of (3) and bounded diameter, increasing $C$ for the fixed blocking ratios. Impose also the bound $t_l$ on the chord errors at the near outputs. This gives
$$
               F_l\le F_{l^+}/4+C D^4(t_l+e^{-cD}).              \tag{4}
$$
The strengths within $O(\log K)$ steps are comparable by [the strength bounds](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect) and bounded increments. Iterate a sufficiently large fixed multiple of $\log K$ steps towards finer inputs, increasing $C_0$ to stay beyond the combined initial step throughout the iteration. At the last input use just $C D^4$. The resulting bound is below $(\log K)^B/\sqrt{X_l}$, for example for $B=60$. Thus any failure in the target range has a witness consisting of a chord error at an indicated position, or a plaquette at distance at least $D a_k$ from $o$ on some grid $k$ with $|k-j|\le C_3\log K$, above the smaller threshold (allow a fixed factor for $X_l/X_k$). All positions are within a fixed polynomial multiple of $a_j$, and there are only polynomially many possibilities. The argument does not localise a failure by claiming that its direct backward neighbourhood misses $o$.

## Probabilities of the witnesses

The noise alternative has conditional probability at most $C K^C e^{-c(\log K)^{40}}$ even given the microscopic input, by normalisation of the chord law. For a specified other witness take a cell of side $b a_k$ placing it in the central part. The conditional probability given the microscopic input is at most twice its value for a computation using only that cell, with fixed completion and the correct grid phase. This follows from [the relative comparison of local cylinders](../../Working/YM4_RG_Fixed_Defects.md#local-cylinders) since the price in the log is at most $C K b^4 e^{-c b}$. The derivation works for increasing $b$: at finer mesh ratios $q$ the cost is bounded by $C(1+k+\log q)(1+bq)^4e^{-c b\sqrt q}$, with geometric $q$. Denote the local probability by $d$. It is a bounded function of microscopic links in the cell interior. On a torus of twice that cell size use the comparison in the other direction and the [short-cube action estimate](../../Working/YM4_Local_RG.md#the-cost-of-a-fixed-defect). The probability is at most
$$
   C\exp\{C b^4(1+\log K)-c(\log K)^{40}\}.
$$
In fact the passing action costs $c X_k t_k^2$ at the indicated plaquette, and a failure costs $c X_k$. The pressure allowance is smaller since $b^4\log K=O((\log K)^{25})$. Thresholds may be decreased by a fixed factor here.

Take $D_j$ to be twice the sum of the local probabilities clipped at one. To avoid a grid-offset issue include all allowed placements of each witness in the central part of a compatible cell, using translations of the local rule in cell coordinates. Equivalently one can use a fixed family of shifted grids for each size. For the mixed count retain the following convention. In bounding a product, choose a common offset for the nested grids, in microscopic coordinates, such that a fixed fraction of the specified positions lie in cell interiors with a fixed relative margin. Such an offset exists by averaging. The local probabilities for these positions are at most a constant multiple of the ones for the corresponding new cells, by the two relative comparisons with the actual conditional probability, with the same microscopic field. Drop the other bounded factors. This argument also permits a fixed original cell choice for each witness in the definition of $D_j$.

Increase $C_1$ to contain all the cells above in (1). For separated $j$ they are disjoint with the indicated margins, since $C_*$ is large and $k-j=O(\log K)$. Apply [the mixed chessboard estimate and shortening](../06-Spatial-reconstruction/YM4_Spatial_Global.md#the-mixed-count) to the retained local probabilities. The pressure cost at each cell is $O(\log K)$, by stopping at a common spacing comparable to its side. The sixteenth root of the shortened probability still has cost $e^{-c(\log K)^{40}}$. The polynomial choice count per index is harmless. This proves (2), for instance with $\gamma=5$, with room for fixed powers of $K$ and $\exp(C\log^2 K)$. Larger deterministic log powers in (2) follow by enlarging first the cell power, then the witness threshold and then $B$.

The argument applies also if the fixed radii or the index interval are increased by any specified fixed powers or fixed multiples of $\log K$, respectively, with the constants in (1) and the separation adjusted. It is important that the witness for a near-centre failure is allowed to occur at an earlier step of the **actual** forward sequence.
