# Two physical sources at the aperture

Use the positive selected Wilson law, the two sides $S$, the coupled side data $T=T_*$ and the near-width column array $U$ of [the common-centre calculation](../06-Spatial-reconstruction/YM4_Frame_Centre.md). Put $D=(T,U)$. The two sources are real bounded restart readings $F_+=F$ and $F_-=F\circ\theta$ in disjoint cells at positive clearance. The auxiliary randomness in a restart has already been averaged. Work at fixed restart depth until the ordered comparison for the physical columns is applied. Write $|F|\le M$, $P_C$ for conditional expectation and $f=P_{X_0}F$.

## Mixed coefficient and the contribution of the orientation

For $C=T,D$ use
$$
 \Gamma_C(\lambda)=-\log P_C
          \exp(\lambda_+F_++\lambda_-F_-),\qquad
 m_{\pm,C}=-\partial_\pm\Gamma_C(0),\qquad
 h_C=-\partial_+\partial_-\Gamma_C(0).
$$
The logarithm is normalised at zero. The same coefficients are obtained with the product of two factors $1+\lambda_\pm F_\pm$ in the algebra $\lambda_+^2=\lambda_-^2=0$. In particular $h_C=P_C(F_+F_-)-m_{+,C}m_{-,C}$. A source-independent scalar factor drops out of the logarithmic derivatives at fixed data. It still determines the probability used to integrate over that data. At fixed cutoff,
$$
 \mathbb E h_T=\mathbb E h_D+
             \mathbb E\operatorname{Cov}(m_{+,D},m_{-,D}\mid T).      \tag{1}
$$
In a single Wilson integration, keep the order-zero, two linear, and mixed coefficients $Z_0,Z_+,Z_-,Z_{+-}$ of the unnormalised integral. For the actual kernel $K$ of the next step use the normalised conditional kernel
$$
              {\cal P}g(v)=\frac{K(Z_0 g)(v)}{K Z_0(v)}
$$
in density notation. Keep any fixed observations as parameters, with disintegration for singular fibres. Then the coefficient updates are exactly
$$
     m_\pm'={\cal P}m_\pm,\qquad
     h'={\cal P}h+
        {\cal P}(m_+m_-)-({\cal P}m_+)({\cal P}m_-).                \tag{2}
$$
This follows by integrating the four coefficients and forming $Z_{+-}/Z_0-Z_+Z_-/Z_0^2$ afterwards. When an observation uses auxiliary randomness, retain that randomness until its reading has been imposed. One can apply (2) on the joint history by disintegration. The controlled log contributions of the [ordinary marked recursion](../../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2093) do not alone estimate the last two terms in (2) after the hard constraints.

The two terms of (1) are separately nonnegative up to vanishing errors. More precisely, put $R_K=\|P_{X_0,X_{\rm opp}}F-f\|_2^2$. For the original, unmodified joint history,
$$
 \begin{split}
       \mathbb E h_D-R_K&=\|f-P_D f\|_2^2+o(1),\\
       \mathbb E\operatorname{Cov}(m_{+,D},m_{-,D}\mid T)
                     &=\|(P_D-P_T)f\|_2^2+o(1),\\
       \mathbb E h_T-R_K&=\mathbb E\operatorname{Var}(f\mid S)+o(1).
 \end{split}                                                       \tag{3}
$$
The $o(1)$ here can be taken already at fixed period and positive selector bounds on the indicated sequence at fixed restart depth.

Indeed both predictions $P_D F_\pm$ differ from $P_D f$ by $o(1)$ in second norm. To see this for the actual frame, replace the true column computations by those from a short microscopic time interval of half-width $t_i=C a_i(1+i)^3$ with an independent completion. Here $i$ is the retained index with $w/a_i\asymp(\log i)^2$. Use the same proposal and choice seeds as for all the side copies, keeping the latter unchanged. This is possible because the side copies use only $L_0$ and those seeds. The [local forward comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md#separate-local-draws-with-an-error-small-enough-for-divided-words) gives discrepancy at most $C e^{C'i-c t_i/a_i}$ after counting the entire retained array and summing over the finer levels by geometric margins. The first factor allows the spatial period. There is no union bound at the much smaller end-copy radius $O(w)$. The modified observation uses just the short interval and independent randomness. Its prediction of $F_\pm-f$ has second norm at most $C M t_i^{1/4}$ by the [short-interval transfer comparison](../10-Time-faces/YM4_Row_Insertion_Transfer.md#the-order-of-limits-and-the-row). The variational formula for bounded prediction gains transfers this squared estimate back with cost at most a constant times $M^2$ times the discrepancy probability. Contract again to $T$. Now use reflection at the two end rows, $\mathbb E[F_+ F_-]=\|f\|_2^2+R_K$, and $\|P_T f-P_S f\|_2=o(1)$ from the side construction. This proves (3).

In particular the orientation term cannot compensate for a positive limiting mixed coefficient at fixed orientation. Controlling one term by itself also cannot remove the other.
