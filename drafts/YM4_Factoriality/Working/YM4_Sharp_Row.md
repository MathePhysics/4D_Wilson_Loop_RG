# A sharp spatial reading in the selected one-face representation

Consider the small adjoint square and the fixed positive path spread $\delta$ in [the averaged vacuum construction](../../WILSON_VACUUM_TIME_ZERO.md). Retain its hypotheses, including the straight comparison, $\Lambda_*>2$ and the nonzero separated reference correlation. The argument here needs no choice of a defining representation for an end tile. It is for the uncut square.

Let $\gamma$ have the graph law $\rho$ of [the rectangle construction](../../AVERAGED_WILSON_PATHS.md#contractible-rectangles), $Z_K(\gamma)$ its actual rounded spatial character with the straight auxiliary division on the fixed working cube, and
$$
                      Y_K=\int Z_K(\gamma)\,d\rho(\gamma).
$$
The same scalar factors travel with each time translate. Work with the positive averaged selectors and the ordered limits of [the one-face comparison](../Archive/10-Time-faces/YM4_Remote_Face.md). Denote the selected probability by $\nu$ and its row law by $\nu_0$. Indices on these laws are suppressed. We show
$$
          \lim_{i\to\infty}\limsup_{\rm ordered}
                   \|Y_K(X_{t_i})-Y_K(X_0)\|_{L^2(\nu)}=0,
                 \qquad t_i=a_0 M^{-i}.                          \tag{1}
$$
In particular in the row realisation the vector $v_\delta=B_\delta\Omega$ of the vacuum construction is represented by $Y_K(X_0)$ in second norm. This identifies the actual functions on the row for a fixed path spread. The norm need not stay bounded when the spread goes to zero.

## Control of close pairs

For a packet $P$ in the middle of a fixed time interval around zero let $Q_K(P)$ denote the sixteenth root of the corresponding reflected array on the working cube as in the vacuum construction. We use
$$
                 |\mathbb E_\nu P|\le c_n Q_K(P),\qquad
                 \limsup_{\rm ordered}c_n<\infty ,                \tag{2}
$$
uniformly in the packet. Indeed use trace Hölder for the middle interval of length $b$ and the two remaining pieces of length $(S-b)/2$, followed by the [cell shortening bound](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L742) on the middle factor. Each of the other two factors, after division by the corresponding half normalisation, is bounded by the [selector interpolation](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md#L37) with empty length removed at the near end equal to $b/2$. The same estimate holds for a common small time shift of the packet, placing its middle at the translated position. In that case the two lengths removed are $b/2\pm t$, both positive. This uses only fixed distances in the interpolation, and the bound is uniform for $|t|\le b/4$ after the separation limit. Thus no supremum of a divided path occurs in (2).

For $s=0$ or $t_i$ let $L_s:L^2(\rho)\to L^2(\nu)$ integrate the translated $Z_K(\gamma)$ against its input. At a cutoff the number of different rounded paths is finite. The equal-time Gram kernels
$$
            k_{s,s}(\gamma,\gamma')=
                 \mathbb E_\nu[Z_K(\gamma)(X_s)Z_K(\gamma')(X_s)]
$$
are bounded in $L^2(\rho\otimes\rho)$ uniformly in the ordered upper limits. To see this, use (2) centred at $s$ and the [equal-time reflected-array estimate](../../WILSON_VACUUM_TIME_ZERO.md#the-common-bound-down-to-time-zero) before the two graph integrations. The bound on a pair is the exponential of the occupation costs in [(11) and (13)](../../AVERAGED_WILSON_PATHS.md#summing-the-reflected-estimates), with the extra corner cost there. These costs admit the same integration with twice the constant. In particular the conditional logarithmic cost at the endpoints is bounded by $C_p(1+J_0)^\nu$ for some exponent $\nu<1$ and $J_0$ has an exponential tail. This is a bound on a kernel with two independent path parameters, without a fourth moment of one sharp character.

For the mixed-time kernel the needed uniform integrability now follows from
$$
 \|k_{0,t_i}\|_{L^2(\rho^2)}^2
      =\operatorname{Tr}(L_0L_0^* L_{t_i}L_{t_i}^*)
      \le\|k_{0,0}\|_{L^2(\rho^2)}\|k_{t_i,t_i}\|_{L^2(\rho^2)}.   \tag{3}
$$
Thus for the integrated pairing a set of path pairs of probability $\epsilon$ costs at most $C\sqrt\epsilon$ at **both** time separations.

## Opening the time separation

Almost every independent pair of continuous graphs has strictly positive separation. On corresponding arms a contact would force the occupation integral at resolution $r_j$ to be at least a fixed multiple of $r_j$ at every fine level, by the slope bound. This contradicts finiteness of the weighted occupation sum since $\sum_j (1+j)^{-\sigma}=\infty$. At the corners the two heights are distinct almost surely. For two adjacent arms on different samples, coincidence would require the two distances from the corner in the longitudinal parameters each to be at most the small slope bound times the other. Thus they are both zero, which is excluded by the heights. Opposite arms have a fixed clearance. Use compactness.

For any such pair, outside the null set of rounding ties, one has
$$
 \lim_{i\to\infty}\limsup_K
 Q_K\!\left(Z_K(\gamma)(X_0)
          [Z_K(\gamma')(X_{t_i})-Z_K(\gamma')(X_0)]\right)=0.     \tag{4}
$$
Here the times inside $Q_K$ are measured relative to the aligned centre of the cell. We spell out the comparison of scalar factors in this step. At a stop fine enough for this particular pair, all sixteen copies have disjoint tubes with fixed clearance. The uniform through-interval packing of the graph construction applies. With the auxiliary divisions at the actual positions, use the [two-input restart comparison](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L656) on the fixed cube. For each fixed restart depth $k$ before this stop, the translated and untranslated time coordinates round to the same positions on the finitely many retained grids once $i$ is large. All spatial decisions agree, and the restart error is $C_{\gamma,\gamma'}\eta^k$ with $\eta<1$. The same argument applies to each of the finitely many coarser division factors between this stop and the original one, by the last-factor estimate there. It suffices for these comparisons to truncate the paths at their microscopic mesh, with their original subdivision choices, as in the [fixed positive heat comparison](../../WILSON_VACUUM_TIME_ZERO.md#a-fixed-positive-heat).

To restore the transported division, use the [separated reference pair](../../WILSON_SPHERE_RATE.md#a-uniform-estimate-between-positive-heats) consisting of the path and its conjugate displaced by a fixed aligned time gap. The actual-position divided correlations on the reference cube are bounded below for small spread and small common translations. They also differ by $o(1)$ in the order of (4). Indeed at any fixed restart depth translating **both** paths by $t_i$ leaves every retained rounding unchanged for large $i$, with the same contraction error. Their bare numerators agree exactly by translation, and the two reference divisions agree with each other within each pair by grid alignment of the fixed gap. Positivity of the factors gives convergence of the **whole** divisor ratio to one. This also applies to the reflected copies. If the reference period must first be enlarged, transfer the ratio by the summable period error for fine factors and the fixed-restart comparison for the remaining finite levels. This avoids summing unaligned changes of individual fine divisions. In the expansion of the reflected difference, identical restarted terms now cancel. Taking $k$ large proves (4).

Apply (2) and (4) first to the absolute kernel difference clipped at a finite height. For this bounded integrand the successive upper limits can be brought inside the path integral by reverse Fatou. In detail one may bound the clipped integrand by the minimum of the clipping height and $c_n Q_K$ in (4), using the uniform upper bound on $c_n$ at the indicated stages. The unclipped tail tends uniformly to zero by (3) and the equal-time bound. Hence
$$
       \lim_i\limsup_{\rm ordered}
       |\mathbb E_\nu Y_K(X_0)(Y_K(X_{t_i})-Y_K(X_0))|=0 .
$$
The squared norms at the two times have the same ordered limit for each $t_i$. The ratio of the selected densities after a bounded time shift tends uniformly to one in the selector averaging step at fixed selector bounds, and the squared norms were bounded already by (2)–(3). This proves (1).

## Identification of the vector

For fixed $t_i>0$ the two-face conditional mean of $Y_K(X_{t_i})$ represents $v_\delta(t_i)$ in the vacuum construction. Indeed compare first to a fixed native approximation $Y_p$ there. The squared difference is a reflected pair with positive time gap. The [identical-restart argument](../../WILSON_VACUUM_TIME_ZERO.md#a-fixed-positive-heat) includes the comparison with the full microscopic path, and (2) controls the selected expectation of that pair. Send the approximation index to infinity after the ordered limits. At fixed $p$ the physical and auxiliary coefficients are compared on each native polygon as in that construction.

Taking the conditional mean in (1) and using that $Y_K(X_0)$ is already measurable there gives the claimed vector identity by $v_\delta(t_i)\to v_\delta$. By the [single-face comparison](../Archive/10-Time-faces/YM4_Remote_Face.md#return-to-the-original-predictions), the two-face representation is isometric on physical columns to the one using just the near face. The same near row functions can be carried to $L^2(p)$ by multiplication by $\sqrt{d\nu_0/dp}$ as in [(15)](../Archive/10-Time-faces/YM4_Remote_Face.md#the-same-functions-of-the-row).

There is also uniform second-norm removal of clipping in the ordered upper limits. In fact the column is approximable in the very same norm by functions of the near row uniformly bounded at each fixed approximation stage. Use the bounded restarts on the dense family of sufficiently translated lists and the contraction to the near face. For an approximant bounded by $M$, the squared tail above $2M$ is at most four times its squared approximation error. This does not assume higher moments of the singular paths. It proves a statement about the vacuum column. It does not identify the spectral projections of the row functions with the graph algebra of the limiting field.
